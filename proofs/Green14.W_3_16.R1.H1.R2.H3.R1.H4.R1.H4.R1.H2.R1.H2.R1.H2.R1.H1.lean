import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 4 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1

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
    ClosedState 0 238 (0x200000000000000000000000200004804008000000000000000000000001, 0x92c9249240000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000200004004008000000000000000000000001, 0x92c9aeb240000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000004004008000000000000000000000001, 0x2092c9249240000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000004004000000000000000000000000001, 0x92c9249248000000000000000000000000) :=
  ⟨(br 133
(br 112
(k 8 28 0x1761da35a5a4549485d96b18c459461463b45e8a617e2eea194927a4fd1d0bb11d4b54d05284b25a5185f124176176524d128c5d017ca32c6b38bf19c9d88e8b09da4388e92a22a14a2152d52c58c51a5e1614744c56914a1842c9712ba3e4a688912d5248c89d5d4102b1a8a23a8380a914c468b914a2ad530ab18c718a128625c4988b2ae2a62ac95214174be9711da25c4aa324bc9e99222a88824a559433244cc9295228c10a488a94b45c8951122743251910e2ba8884e8ea454c102ac9105d24c988ed2144a83b4854744e8889821569e8b1a5e23a5e8872d4324768409252a45a8768b529419c8b1151d44689e9762544384396627a4991e136474608489a21f41528e92f11a1d46089d14a999aa16629225c969691122744788b304c998310a55c9996314318c239371562ecd7)
(k 9 27 0x9692f14629228c395e41727c9713b43b5190c22be1462f92f2742f497a8a176cf84ea76122464a68ad23a304950ab35c52454cab0962dc5293b1462ec4e8969a29e84e92d1a29485e8ed1ae8a9da4544593f2665249e9552d64d4ae89311a292688b18ad2ba5545b8238792ec9488d17a2d2549f21f22dc9e9491ce234b911904993a204468a916e2f4f94c41563552d12a39c468bd16e4f4b09291a208e8a8ea5142446a84897a2a4a68b730427a94a3a15223c4ccc112a6bb2221c28ad08b497124a6484d0ea1f2c88a5ac23b49e91d2ea192584518e710e24c3c9912523445e88d5243b5150a29a50c25d4b4b7a6448aa3212d3248a8ed3045d0548915c44bca115a042992b899129a2748a929524324b90d5302674ba97d24a624b688d26a2045294d0ea5748a9a2097855946ae8b1ada192a4a5a5345685b93a14a5d85d0a91e4302a5a8a0ad494870d14a4f908c97a2549e8a910e39c464d522a3b45b9820d12ea51a3a4484a4649631165a45d4440912ad111da24c5b860a320913b4a913d294aa8d123a10e448a11112e412f2ac910ab29423cbd0f22fc5b8bb3e4b5))
(br 131
(k 8 22 0x6485a513344af95b0bf29c2ba2d4e145459cc389b3b415c974a47087c9a25743f88b28a11256c3b4d11164f53916a146609293b44893726a574a28b51823547d12d5241f4a715a2749583e4911a223a5197612d152515292843b428489a5252c9e8c12922b5152ac13a708ad1f22ed2105d87c95b28ca993b1691534e45d92d44c4d93d4a44e9831825744ac8b16a1464f47c8b913d32423a549c226c5849d16a272609da0d10ed57c348c128a61c9695512a4dca5a724f5152dc3362263e45720c9085d97e28d33)
(br 136
(k 9 26 0x2ec9311a2847c8c90bb4e44f54f2d22045748b13f4ec24d5f17a2522e4af95309e28c2845c9a2254c19192dc27294a5e08b24cb31291a255895aea192354910ab0c91392453d16a5386a93930455439c9ca52438aa8498a69569c85ea7a4bca19530ab0f9294388bd2d42d49d09114d4e4e105daf2384b709c94e9489c8bd1c24842b8479ce13a458a725214e648c21761262ed392aa324d115d14e126688ab5a4344ae9692862dc5a98214d3445d9468f8498ab0392d4568690692ec2c8811225741d48e972176a4849966234124bd0b929d15056a724a40852d49113a7c84997210a348569391f22044891e1264547114313924d210f92a63c84e4ab3543e46a8e115c484244ab2ec2bc484ab25e688458a325e60817a979970c653539296256438a32421269e9272ae19cc293726c176688b315a4644e8690ad2e46089c96a1825585c8e23e4b7020c49a3e2bca9a722729e88a9364c42e4b52321829593727e272a18489764a4e73b41c27687693a25c5553b29220c578bb15a2ea5e8a58a615c2dd1d09d1844e4f909311a488a114a3245f82e4608f925e9c8b70623844a8c914a2843b49d0c913a3089ca2a4a4e708f29ce3)
(br 137
(k 9 24 0xb50834ec10a4181aa2b9069d82447c9aa5f85090e59c2fd2f0d525221c5fb0e0473446709790a2989d8f92d43249d91e2324545a97a2424a48e92e1a24cc7c94616625c8b24c38d4b11d0fe26c3e9211426a84948512e1ace114629e494bb0d5275292ba15b2526aa6a1923449d8929aa7c84e92914f384870142b58ae428a30932561f89d22c3241f4e11f24652f027192568384649532d28f98210a23e7c8ad2d43549497a2722d46889315a8a95611d4f49a92f1f21924ac9d8969c20468da21553050d4f54c8312e5d8549aa24a5e85c48360c4949d0ea2d69084ac8911a4e47c8bb22c1acada5e25e5ac1f54f2424ec5e9269489ea7e0c94a45995515a1845d95d0bb3e44bcb51162529d87526a3042d49d2428f8948929353e42d51d09596a9787cb0671859c2258717a2e4ab94b54c8f92f27e4f4a295d16a2b4609832aa5f446919454b708ea7208f8a6a6a4749495623539102448b50b72a45747f1721352ad21092a524e89c8568912861d42ea3e4ec8e97d266514aa8813e447ca51394646489e91d04ea5a1843c92f0fe4845488f28a554384a5a2a949362525542ce9995525a266a187d11f244458b54e44d521133474959531294f448455529274385151334649314d25e2f2284548910ba3e449841a669c87c93a60c8a93d12f2765a847d6b16a4589da4229a5551d11f2aa56d2938ce7)
(k 9 30 0x8512f4cc9a95f29a3545e88110e2ac5b8ad17722c6489994d494a78a9855a5e53811e488c90916052d16a53c2e87910e2b4408a6ac25b492896ad20932ed210d515a21c5c94d0ba325353b414624c978b9296254e10ea2344396d17a262ae85ba8a2d27388f0e2494aa8ad18217425a70a322244bc4645c82543b9930ea5b4cb92f4748f8979664ccd09c21465dabe1c24bd370e10b52668e97a1da5545eae614641876a9625e54cb896914b5d4b38a724a50c2d5550b723a238836243848d087153384e70a7ad21da969371ce52cb99452325585e97e9c9494541ce8e8872ba1d46094f1124cc4696914e133384bd2924953d0bb08709d2dc8c8439ce2b499953384388ad1022744492b24e55c53d43131644999491ce1ce8c9460358667697210e28ca48b92a6c188e94e0a128c7393f28a524b89551da4ac3a8b93451508aaa61aec1973286272598738fe47c28d4f06b5ac454c193531e2b4b596114a284969c62fc458a752c9d82f4555392564c4ed0e12844e8709665343b54514a2ac23a688a339c3b4d715a146464a72922c299a5e1e4648d527a48529))))),
(br 125
(br 97
(k 9 22 0x22a4e44fc949362d445d2113f3e4cd92d07f3044a4af153444832ee192369132ce524ba8f911322211551c8b94b4a57f0bb2945184695e0fe4544fc5f1f22bca393a0c11fd1d068ace2eca597709e20c6092107f2bc4793d14641ced50c44c23d3d20a56c8e91511566c57b1e0bb0ed1f0f90811f27694913650c1844285289fada9c9651393252912127241cb289b574344988f94dc22517050a72a382248f8294ed1e4839f2254b51050ed484508d112a3548b89bb0614a9888f94610e0be4fca514651c8fa525d84e54b12a8a8484429f241c528d512a28c8293a28e0fe829820fe4dc484b9192254508d11820fe8a8d520e28d1d57c25a7c894a8a4848292b0ad2429b832942254b88b560ca99070f94848284f1724ad391053042729b9471826484aa6228e8a8afa3a1460c122ab28a3a72cb8cd96a54c33a221f252c898a325a10e9493123a4f488a862424f44a98f08f2ec279052b68b96e11f13f17cbb05f1d44453d0ce1542244a55f27425d1703455f17c648bd15a7695b0b751c25c568671461b4a383e1762785191f29c17c4851f08e1785749d1a24843e8d716545c2e88b96e3f84847c8751848e93d26e45c2786707a64c64894a961b4af0872722ec8b94b4b535)
(br 139
(k 9 28 0x6a8c917a11e4fced12a2968a8b71561361062969489513729647898a2ac18c19962ad5f1150634a44198f04198f0f25d55f24e254bfac61da2dccb0b515c55b2e106324a48cb17a4fc4a9151aa2aca717f2be5dc439751da32cb989556c296df8908b760cd092b12a5349883e476a425748a9a750c29d3f2b62ad530a589534255c43847b2e419730be256458cb356a783b4a998f08b53ce58afb0615c53a9617aa48ab1824c5650c79062beb194329e525475fca795d26229cb695725a4dc7682dca913c2585715b2ac50cbd14f0a518d5326a14a9f8768571e44d51103e96e689490852e42a69f88f0fcbb057d290ba354608d11f25244e8a712956d4b13f4843b4bb12123c18c792cc22c554b30c91da9f831a620ba6089492d294355110bb13c3b45d54323c2ec8ea4207f116a78bb2dc5b44b04f2f41fca989b2ee1d462cc9b8e2044388f1532f450d5731e2862f9060fe65c6485728e2ec939562cac1a7a2c616e4d49e91d19252496b062425583f94b14360c9696d27ea985593a2cc538a50ae5785fcbb08f2cc56ced22251d05)
(br 83
(k 4 11 0x28a7c8cb484608c928e2c69e8d724e1664a977)
(br 91
(k 9 26 0x2424d51f2b6b184b23a4a4439672964f4d190722a6cc1f249d4b24266caaabe26a83961226418bb25a4549e96760cb987687691313d4c4af8d12421da5a81953530a5d42e94d29e22c968b53e51f0ed4e48e8a7a2a26d5313a41430627209a42a3e47495833a622bc3b4c10bb2755f3364b4296c192b23a53d0711f4542bd3d28c13917c47b06a18438ed146484968768afa222a46499b62423e9c9f223e9a88fa0a0558fe43b2e3368a93d23a5dcb31770ed0ed136278c113a4949a8230894843288390514f484a9976af8bd14f23c53c93a7a14653d31129454888c62be2223e4908cb50c9e98f1152bc2ed1f2269b88a8898c7b069493724e494968418c135454cb3a3e272ae8a9a561291a2444d54d454c21d111352746305aa52b08898632a68e88e9152f40e26483189e906689350a959c5c94b07147c2729e9827684e844c033368f896aa617aa789b26a12c7695f18318c44d67089a9ea19f218347c9593926a176af8ed41547)
(k 8 27 0x2a4894a4b084185e8ad181354969762bea58813e423e7c9421925c8648ea1f226c7f1131aa4e8574649762d5110bb2228a83f8bb47450c27e5daa62d444cbd23a458198ad32c20c4b09c97632c4ea0a0b399244482976274418c606584313622d6750c4a88fa9629e5c859ca51aa888a592768c259053667681fc8fa8e5a4358670e241c5a89d22a204b085fc41952a389724e2b44291544c4085d1da1ad2909ca6a88854a621a2908c119b20e5a44d52d23a5d4a49452724ccf912926c1da4295e0a92729a9271475d48a8c1136648a3054ace0f92a52115355ca494d19226c4a8cf888a429a828d4d2ea9389b89b94d2a615c4a95e8e8524a329e3548e89b1652550705989d2b6454a690a32c6492924e2b43e4831a23043187d06341c338d51fc444b1a8eaf84a490ada53ccb8d70ed41c9b9492722429a8570ea27493a0a5582f8830f91da4a441d2128e15e8295623c2d51127e2cd77)))))
(br 131
(br 133
(k 9 32 0x70882aba344658892aa5345c8ed2864d45b817e8e9055a4be8b4b0e2caa589eb322929b8b3abe50c2fd350e135c56982292ba892a8a1c24e854d252665a828ca18b9186214568a916a32cb089d1aaaf93529a4f52d11d4fc14e0c9624d11ae30c4a96b17a2d4658d2aca4f4c896111aa48ed16e8a91f0518a947c47cb4abe27423d15064ad2322968b913a2b4274d724e58c2597e1332a4a18b729a18ca48fe22a9f8b5093514515054a42ac2ec5f8b392216ec888f4b4cf855aea12d5554b0bb17e294790630a32665da4a11a2945e85f9561c45b95a14b276af89712645cb59532664dc28d4926a1fc9f8d397e594c901c4bb0f29687512e94865ac22ba584949494145545f94b1025854514b2d447ce13e4a91825b46599f1ae17cad96711629c528b52c64b4a597d2ee2dcb282c69e94b26e22d6b2fc9385f8b5474af896a862868f88eaa60a52fc82a521264f4948e10c649c9993751449c4995620a2d69e91d30c29a52d2d2925949b93d11e4cca997728d01)
(br 139
(k 9 27 0x8304b03f11290a865fc539532969f87d1ae0d64788308363c18c4f12a4d82422b89511a294af8468965d95320a23c5b8fe041aa64d9161431769f85f31e5fc57d530fe35c4584847f20c9d8860c620d4f08322a2f4a58a912a1fcaf0c11924cc9a98b2863845286b2765f9730418c4a42b997f20a4f44d8b6aa62fc4cca4a6a07f20d5f2ac09b0f929e1187518cb996b10255c53d8f17a385211da1768282f07e16e478909291923b4ad87f10c4a93315e2fd6305793326a418bf0ae3842dd5f29e62ccb09086088f4f457cb726c3583fb3e1923b44684f10a3845b87511e418afb1617a3845385d16a5149a92d326304bf18709d2fcae94d2924b4f90bf2ca4ccc48e125612111d5f26a829730a1ac64b8a48f92524b49982f25665823aaf96b2fa534b28ed1925748a9764b4a493f2a65d4b99af20a2554f04049b1929e8a1a564b47c8ed2e658c4b93529ea58a48f94ec674ab11d2424fc8a98f2e64144a98b0b21ac4788a97e4d4a788b2bc930af0218ba4788b08319cbf8ae847a0aaf83382e15c26a9f96d06923ca71ae27654c9494311c178ab0a715e0ce418ab1045249513d02dd0157d211214143069eb1e13f2042ea66286578be0bb202af93d2ca27a6097f13cc3)
(br 97
(k 9 29 0x29a23cd384cd2127a23a948c922a1351ae1fad622a4792e1f2a993b4fc2fa524fc9292d0794745394d26a174ba93b2ba5947682349b12a27409b4e44e83d10ac191e1214a4970ee25249a0a12ead81369c89490a235052ba50c3892d23a2d46884988f14317c23d011aa1a22e8954849d8689da5d81e52923a304b295b14e3b48322aaf8274f91c25fd130b71010ed1f29c9352b62b69f96925a4748a94357c57d211bf44c9da6e07e24c418a6a864dc4795308e5dc5b85e15f3b49087690524cab92525a4d48e89ea7608e1795b09f8c94f48092e19223d331831762d44e9571654f4b696924a4b423d3b2424749a9492b69b88ea2ac78ab070a422547c91d1774d4b3849a260fc24cb70b74544d537041a6a539052bc14a254a489d182182478f91a24844088d183384384931151365395b57cd78339562bc24c271350bc57c4d95311a1f4908811161dc9e9012b624c1796e4744145d95f22a47453a6e5184ecbb094a4214e08e478f238423d6512118c29c7709b19c3b4a31353055f15e11ed78852b64cc2b847894abe4749d93511a1b44292635e254c78bb22626c2b90611a2044d9872b64cc8089723a4ec70afe2789d9290b70754d4569631c214a6b8a715f2ed2112925a9e8b51692544b4cf95f2d68087c9052ac4d4b48909c2469150b529a4d459d3b4e51f)
(br 91
(k 9 29 0x8aa7a729e92530a63cb583f25a1ac44cb187094354caa95e4dc9a92b4741fc8983f1165acc789b1462b89c8be14b4753f3061013b49e9891422e40be80952514ad92526a5954d11e23a5950513522a46858434a3a9089d0a312153c24d0525660c8a93d26a23a9f9651890be59434b1e29eb583491e5d8a692147c454c189ca7e44c5e89d27a3128fa762425743685f15e47c9293513a4b45493b1c2414d51450c18ab14a1f4408af28c9d93f1961962ad05039514d10252f423a688da26c28d2510523a7688e9214b45acc19392ee4849a9534f44589f89b1a24e4769454ac4849d070a4260c554b9a724b46896a15e8a8a980fe70906514828cb17650d4f27623c9a84f25625d134a425c53c514a193729a26d0144c6589092922c51935139494242a9a3e15e7684f0419120fc279431da344478518c623e3b4a296529e2b45a8cb202b3abe1a21468f89caa6a582d4bd0ca60cae96529a4d47688b1a244c2797617a495050a9a022ec22d05274f9)
(br 85
(k 9 33 0x138a91c22a64d5771f24ec9b8b5a565b44a456c9c89b18222c8097e4846a85f8fa0be708689262769985fd5329a4e4af0af15f5d4ed04a55f28c8e96b1aa5149d9421613b54b13333e1262b93b4145dc8e8d39532fd3d5e463c0ed57c9d9464949e83b55f52c6a82f15324d7920a20a63c5e8d11aa3e48088b2fc5b43ea6615e5349b91d12a4144993d2024cca17042eced1c22044493533e2744982f292484a30768bb24a518934a424d1d25656c8093d1162d46fcaf34664c2fd331532b60bc218998ae2ec93afeb384749c8d58bca664a49092b2ae1f45089d20235446aee65c9b95e15caf859d33272524a59a726e68cc98539331f25f8770c620c5093667c0d65fa4ed785b51d2b64cc9589d14215c539011291c2224b28f912e1a44588d3124d4408498ce15e38880942b585795b49c24d5f0a74ec3b8318be2662187e17e2a6769152762ec809ae05f27a5b5791ae59c9d8a10862ec538708ae2b6b595f24ea789c87ca7652cc08a5ad616aa985d182256708d513b4f49986892a2528286a8ad14624c9c95f15e908a29152724845289315e80a3e2660f92ba2b83e9762748097e31e5785f87e24e358d398f176b38b5942898a98708ba1ac9386a95e4cc648af9f25342fe5390141424c3190526aa589297e2f25749291510c2a623abea4252c5294d0bf3244ccf90c62028288b15c29edf8d144c54c498431962ce4d86b0632bccf8c90fc1ac5dd051aa4744f4af06b4a454cf93b426aafa3e27a0c6a597d12124c57d9314f414385a330612754cbf69c7f)
(k 8 27 0x17a27e5f49084dabe63c9a9c22bc3853d0d141457cc91aa2768f85e8af226a788091f22c9989a89d86b234348b513316a4d88b0648a6344d50b514e28cf91331fcbf13d16a4cc5494b29e454cb14317e5d88a93d25207e8f92e15226c578578fe0a67c935054d4f28ce113d1a4c586d095354468bb13932cb99da2145184f20a708a72fa22c608a914227644cf909b1c23f8708a51f2a588a87f20aaf86709b4ac29cc91aa0a51fced0d12ecc5865a9e1394ed1f05d5dc5703e476a9653cc789711c23c708bd1921c4bf23e65c2bd352beb585dc5a8549da254c387d0d632450876a861427088eb7e4ed5333e63c4eca1a9e2264785dcaf1762842bad60e109c9d97e2269a91f0d51da25490abe32c83))))))
(br 137
(k 0 0 0x0)
(br 156
(k 0 0 0x0)
(br 92
(k 0 0 0x0)
(br 107
(br 81
(k 0 0 0x0)
(br 139
(k 8 26 0x21cc10453243088915e2745392f11a3b43388f10a15323c238bf2ec2cc8b15a1662ec768af102234568a713a4b4549aa1662d2888c925a5281fcbf11617e4393710a29c5688f2c68583244190e358a48648e115c468a5242828a585986620c9990b11e65820ca12224c41acc90af49c9a84549696608c4e84311621c509651962d4448a926e85832c831162bc2190525ea79560bf0ea2742f8a715e4194f09b13a29cab26a22c4784da162ec9790512c3042a49b8af176354214a118270876a42294354470a122a558b4a0a222182808a926a224239373244dd0b18c444708a48a1a224c53d14952c52d2916d1c213d2f0888c122a9ba0217652d211491015a50503f98252c470c92acc3)
(k 9 28 0x3b425e7090e16721d3717e4f49693b2624a46488c8c1262325251c2bf89750c538708d61dac784385d459a86aea3e23e5588f8e12024c49499f07e5dca49671674dd8315d23c59c5583853727a554808c92d64bc9893b2fc2ce59a8a16ac198f08b47c93b26076a5e5999605591115c8aa5e4dc6085f0fe23d3316715655cd798311e166bf98f2665d85387713723c4b15710ab182e8b52c20fe2922d48f17a354e12520a523c5aa022868893625cc09691662942f8a10479c215c4688114a4e84eac225a988808e213c2047f08b2324292912d3245684ba22b381e53716a2cc2589792e22c2b89d11d1fc4bd1130435447131182c3860a6a252558808989823849491127a214baa3e61825aaea8e494529292d63b45385e821cb32ac2ccd50ab1667091147c52c6088524e2589691e0ba92d292299193064a54b1564d87084d97e4649493127668c2bb0e0712ac548a511a2243c9870661fc2591d2922544389b11e5d82fc568a610c5e8a51aa55c2f9871365dc47085182ad96708724a5a4ba9832ce3b4bb95750c3053354c25204f2aa1ac80ace70ccd8ab2b64b9154bc9694310e5a415a404c3142324548bb1564cc658410d69b8ae897a6e17831e6195b09e9b8bb1962cc358fe28625c5f12d26e238514971522ec4588728632c598f211e1635752f08e1e49ba4e2ce50c5fc8767c2ba4b8ab4d41c260a0a54c63)))
(k 9 26 0x12e3445fd271da57c1fd4724a60c2a5471675348c836b364ecaa98b28a9788f09da5ebf84bd8b2e24d4b393d3b45e48091914a4a46095f25c9285f12ab19571251494bc4bd5526a26a4a4afa8a5342ba9797f55c4a8888ab4f45245f4cc59cc18259a309789657c948b327651d3305e17c2998312a4b8499a22dc59c632fe9f8ab9832fe2ac4393b14768c3199703f56c25c2f33617d170978fe12e59d3f25a464e18952be4145984bc9768cab89fa2e6cc2f98361c57c4f48c95501660c4783310e9f82f85496e4b85714718d4305aa862244f54906b4644a8ab2622dc97a6e0549354bc9390522219c708bb15a4055d0524914bc2ad012e24745d897a6e2b52d04897a384558a915a474c106aaba5a4468871c22ac968559373447685e2e24451518f49457c5f28c28e3e8948489466899f049a8e4d8a397a3e41c299983182474949311f240457055ac612c3f8670ae26ca707c9630965e96a2929289997f45c156a38be0931524646089110244415d332ce4d83711e4ec0dc6b15a28cb1a860c591964c9987093649a7e0aaa8e4a49b28a4fc9a89793f152258b514516a7c99f0be494530bfac659c889652be938a39434dc16aa191720268cc192521cbf))))))),
(br 138
(br 96
(br 115
(br 136
(k 7 23 0x5992285885a6e4ac398599de266418af11e254164a319324c4aca989511e51c7784792628d591672f25fcb994f13732c4993e057a564f429676937504871424cce325e1c68f85088f15a20cc30618a13bd3912109f42cfb09d08f12e274938af1423589f13f1d4518952dc1fc65a2e08b92a2ac4284f95e12abc8a30d22c8290ea2444e84916a7081cd0b0fe21c1d4e30fb2dc708af13e0a60ea4a89108a27c8088728c42c9311f30cc9)
(br 151
(k 7 16 0x578871c21da548b338c23d392661c63b49c99222e2cc930b724e2a4ab0a39c265864893a762dc688939665196f2dc474e122e1c27185b88e1469b83843fa3e12c8f15e316bc8709394cc3197b30c4ec9c9472568c82f5391da1c2958959521392b49597b2d651c5b12e27223ca396e4645d4ab3bcbd384670812442852b16624c224c91712b44cc4cc7793d15e5f5412ba3a84089c9c25a83e99623262501155202938aca3a2ba164a910134513)
(k 9 33 0x3b40eaa487f1961f45a851a622bc5587093e2fc4ea4a1c2418a49a229290838d251254ad1714928c5f99b0e21fc28d7110632c5591f10e44c7792b112928d11c245c910c92b2248bf85f992275191172162168c85d1495c44a91325a5681d4164ad0ca144708bd0fa17a488af16a2dc5589d11927c325594945fc4912622e16e8f9372fe3ec9390b1de2b4ae859d711a2484c98bd57c8c9121192423ec2aafe6b49696527a5749ba924cc0518e26488349415a325255244889290a1921c8950ca384385790fa1448c85d1267157550449c6912762424e47c49c57a2632c165312fe594648fb0e1282a585597e9285d12a24cc4a8e0b3385550571265484f8a924e8e854a022265c4aa88594709f205490ef2dc229650ab1c620c99ab224e9888ea020cb2665ea322164cc4851334451c2989510e1cca78b523a45c2f4cb11942d2b15523a564b308c8ac91951d132ca4ecc311d0bd2248589d1a254856d7f216bc84949f0fe05d2ad470d20fa5493b1c645c59845d4155451c95a621528e83e8ea7085e9491865642dc3f93b0d242d1d2f228e2dc2f55913a5e4408ad2ac549f610b23a3ed49266242958391493bc388a4a8e2dc4cd5914924e988909522629d890a2e1c65f8a590b5e4ed05317a214388ad1422dc4b8ed26210e518bf2264645788993e08f28c1493f29e2848b8af1f64483ed4120c8082bcb730c3ec4c4e317e4048c90b13e3f8478988a62bc4f88710630ce13255705ba2647c509470ed4ecb69330a3142164a493f2665b4348ad30c1468e93e24416c359261c64384987f15251c3894928a30ca995609f11e5b8a92f444ccb0a14ac5051917f0a954c9e8751464ec9f88f94138c959c20e11462bc9f9372fea08a13bd39)))
(br 133
(br 112
(k 8 37 0x204e320e32c5597917e26c439a925aac86528e21441c9f0bf35c5f4af94e192288958fa0a41d46b8924dc5e8b5322274b084f8438bf27a6b835a562b264864a2628c24c952a42fca99572264fcc89991c61d4b6a3a19227c538bd30e214c893716a27424a2224a488b095f15632cbc87d20e66412ca38c315638d2f0874dc899110ba3482a53d2a613e558a32242e2146979924f48b9610c923c8993f0b33bc30d4723a1928889152c564474ab136074188450922fc5e8a989f1462549f9171861a4b89313242ad471ae1925985e86a2d44ea820bd12e2ad330cb104a18b32ea38c32c9305992f5749d849ace4acd709f28c2545d4a732428e7785d25655ccb9ad12a54c5192f57d1907518506b3bc8113e2245488f28e274b9)
(br 137
(k 6 20 0xbface41c494530fb4fc4995d1c63bc569890534643ed1d09f23a5a82251d1f54111d3444744f9722822fe8391d27a3bcc312f1925849bae217a958a9)
(k 9 29 0x1252924bc7197a1f65182c8ea12452cc32b25e41c62b661b1250cb38a4ab22ac12a2f49b11214e838ab32e23cfb0a5a929286b85646b41d790fb27c55d710839255241d52725a5f48e9592a61c4719712d65192f32438c9792b14627cb70a30d2778b913f08f4bc4bcd71962ac77a3225e2d624c3e93328e9893d23a2548b8c32f25645c87558429c2984511e2e48c97113738c9f8ef1961254c4559334bcb08b50fa5f9672664c4718ad256564b593f276a499130e5f4a28838bf1c66454b2e217e9b91728e3bc6582ca5e2e4b09da13b27c4a93d05593ec79792e2292a38391261645497d25e25e778b73442f4928659da4384a841c8928c978ef32a4f43ec8e95631e4888eb421712057d13112c27e8eab220e5fc2b24f9463bc2b52f3b41071364f9125b85b89d1562484d85b9f664c4f8cb2a618655933126a389e91d1266b852cb3a923126b93d12628c5597116e4742249f0e21c650d2f27e5e850c5924a5f85fd2f081296438951462745f8932b22dc4fa3208f17e4bca30a314c5b88510724c598d70bf45c1265f93e12f45c9512f2be4cca597b16651c2b4d706345cc310722e9f8a585e9465647185d22e15c598750fe2a64a85f27e7d827c28cad1121a4598c65599204893e8385fa3a27e359470d245c438ef2e54111d0d216641c779561561869787790e9582c9460ab32c9f0619c61467d8ef2e42e44789f14630621c812dc114474c32841662c92a0ea23c4f8672f40592ad4924421cb88b95e41962fd491493bc2ad072560ab1653130e20eaf8a09f65682c9ae1863ec539250a20ea2f6509852da2542890a2824c4978bf24457cc4a5617d5051d1311a42f419c8f0fe2fd3d06312f59c5d12b2629f83a8fb0752544989f059494214c30a22454932511)))
(br 140
(k 5 15 0x1861f438c830834ac38ca312212f26d471472ac38c9d0c329c4acb30c959420c9313335c6589f)
(br 125
(k 9 28 0xab96130c204a398f55c7f2ea15a324a788f50c30ea193e32c929611411a450cbd03fa62bda2e0ae27c710630fe358a48bd49c49d3b0bd28c2769088b8ae88f955256aca42448a306b3244e8a192a1344796e2422f51302e25b91f4758908a144d12f205195913645caf91f30ca78af474939720b74dcab84d0d2144d38d729e4cc8991f306564a3831a769c8649071464ec2245189f13a2b435a825e4b8851a6232cb08475174849293911f44cab0e30d635c2c9490a2324568af0b727c518911560d654c248630e632c5187f06b554568911024fc2e8ab1a23a85597a17b1424e4479860fc134ab17a18c5c8b71464d85246b0ea4849e8ab12a4e85589f29c28c5c4c30ea4ed6d4442dc27c44a2e3444e9522e24844ecbd94313b2422ad270812e447cc350450455a6e2bab093112724214630d1d52426e90943136888abaa61124843f89b2a6ac8888c34fc28c8395329e2be9d8a910218c939490c348457d3f52c2a4449491562f5170b751ced)
(br 119
(k 8 25 0x1434e44b86747c6b89129249d1120e57ca38888c310e2542545f286284186888a738d2b1461c60e330ce12be49cb30911c628c55a261064e82e8ab2244442a44ea5657c559471125b86ba66222112a3b2a0a99772d669caf9c324e2f5114ad7d04e4c312f2cc538490d225c6b89110651c48489384a48ab1a23a830ce108528e2e47511212c5589c92235c56847cc30961c4348970fa2b4489c652430c815040888b92752b1664cc478599062bc4849b09b2b45649c8962729b888a9226e26d0703591ea084194716cc30a30691125b94915e29c4789712f69c4e54113624417a4395a12f52d830892723199511f5c44bd3338c186a387d23e55855a4e2fced)
(br 131
(k 9 28 0x6b1212b257d6b2723b4519971a25244ec5e828d5d36e28c4ea5e708a1564276aca222e49c8479412224e49513b3445056120223e4ac4ace1474475491330590cba6644869172474e12924052130c5252702e91130c564591a2276a092112118c5655f2c25245ca2e1c41a49397722e4749b9452923b4cb8fe1da474a905593b1ae4ac4bd3923a709110e149c28ced32c2ac16a29ca487d2ac689334ac23e559da4ec2089504d1968ba960be24a0d6474c316a2849b93e13e5586197965cb788f15e23ac48711411fc2f270ada1250e130c5bab250449a5e3442d501125101102618a12ce64823ce12e43843e95219293a261c232413e4d96e12e1124d8732562223587088896e178979460be1d55705f5bc1c23a9392922848b86314616ead9572bc564959da13726c8f19316e564509171468f98617927c8895911e47c9592729253d3b01751726cad97725e524959674cca5a8622624c8b9112923b427c488ad1ae404909492a63248ba6657cbf)
(k 9 34 0x13b11d0c324a16e9c9870e2474575434ec33670aa68f89d8c6276ab8574b7286a78ab8962aec587f04e9c204724d392760d6888bd2dc4455d1535ec384b505ba723e8648e14951f0e153c16e9d8c92ba2f43b53f17e2bc8887f0ec504aea8626e4ec6313b1c40d68f8472a61543f84b14e1c56d52c27e4c49096e624568a726e21ca909d852d11242618ad0c34e44749d8fa1c42b4a91111da4748709d99292a3e2d83f8af26c61c2dc66ce11866d43847d52c52d1d2ce0b7385130c623a0732dce12869d89c8c92a64d85ba7e9789789d92f10652ce156c504a589d9da2a4909312c24043195b136939c611f0b714e3b46848898b69cbd94355441841a7625c9689da7e5f4e311d4dc2b28993b27e1c488ad612f27620c4b8a76b44bca18e111f54d5512f222b58d127e4989da4e26d2b11f0d383f25e12d1f12229c4d8bf1467098315249d330e132cbb9492be51c4f84acc905689b1424ed432c219299898a560ecc302e99225864a4e17a524319960e132ca900b2648914ec4488f13a70999125286ad87112b40424c648ad9422744a9252d6384255111120ac9b96e1c22584045b26e4cc9d952142b093109e95326e12c41ab623c9996b15a908484a91daa4841a4e1263844399607d2e221c7f07e3849892112f2245b82f12a24ea488095215a4793671847c872565c8384b314e0ec2444b1722a4384870fe49c9995f29626c4f97e8b8ab)))))))
(br 159
(br 131
(br 109
(k 9 31 0x90952b096505aa222349091d0ea49476a92152d49991294e49d890b225642547312154c484485292ba59460d493325642597a24ea08c329c4f9972da5ecbf8a915a42c5d92723a286c189e8ea2dc23888a3e2fe8b88897a222c883088115247456a5210a23aca8469f613e388caa8247c5e8a096e9092d11e2521534a5391765048b8bd24eb084691715a2f48e8ed0e223c45d61322489720949675fc50d2b17660c4883a84d902664ae93d2824948fa2208f4a52117f2f4b922e475810ac97289849d4108112219d0b09b45c2495927215a388a089f74430c4b17e08126c7f0b91d49284094e15a42c538c30a724c2b58344427c27cc32ec549921121928b89115227501030a822e40c433852c8524c4a49d2d4504cb0b90fa478cb81fca90eab9a4a22242d4306b91e2fc398431221d45e8b50ba32c5549596e25ced0a18932a45c8b724a8b83589329c5542e5392564744b8d70b9164ae89515d32423cbd30ce1)
(k 9 28 0x24c99a16648a127a5849c95f202484a18998952024f4ac91f24e4e44e52124a7088b9f62b54b13e384409011a2274508b50822bc2c8b72425649c8b94442224f50b1593848e8d117252c909732024e52b0889f61f66496b2562dc8309f4a444c42c44c389721246b9212022a49c84fab24d98f0e620c9297e0fb254ed1a728a44cac92b0932549c9294ec13332492a824a45499115a216b08a10b927632511133216644b08c64e480893a564f44ecac9012f442c9d96e143254fb0a9484899760af14e494ac992172508a91114ac8b8859a235c8e9012720c942c2b285aaa444e11113b43854b2a6484b9a5e17a25225254854ab212c9c8af3842a4aca02202306709931065b9961920ad42c44d1d1744e96127a2b2888b52ba0ad1749ca42192768ac97a5242852911d13b2dc5e8c91da19c858ad2e42266493d1112845e94925257c23a949110a21a4408ad0a14ac5a91317a5049ba4210b444fb1ac3289b8852c226e9c8b915344cac85c8ca4ec4ec8592e256306afae625e194428b922635c5b38442c13e9c8812c2484d1222136564b08971ae1a4649c215aa48bd254c3))
(br 101
(k 8 30 0x5f49485e8db4bca18af17e17c5b9252b627c2025e9553527189112a548ac8ba2629da2e4ac9c8594db44c474958bb42c42c5852946426e8588d1665cc4a54b2764ac5b52123244c9c9250bab88939190e22d5411391d439c949a225211a6d90b27a2cc898950ba1d4438912827d82664e9172862d5491274049d8bd0e22dcac849252888858912724a48c9da0b71da36d1909f1764490106a494464910b204fac28b8490bb2145e89528e25a498b70aca668988ba4239c50d2708566445d01147494a90229526881fcdb4a42146650b4741b6548aca1621c5e8b328610a8c9294ac39c599591744a5110d14e4579c209312a5942489d10a18c448750929525b52916a2b42f4710ba21ca089145c595012225e49c8ed2324acd7)
(br 91
(k 9 31 0x8988ea16252504bb26248451c9094f19e2ec9ca222225aca39191528f89f14320c399863844499308350c438970fe2742b4b90e747c5e94f1da33c4e52510b4644f8a90ef44d2b10b10644d3b11f49c25e2528887d3bc679412264c42e51915a1c25e87796a09592915a6194122277a4218644c5d1294e422277a4a1de41885aa616a4a885a4e50c9b14123e6489ba2e36662c9d97b24a26e4b870b2626e8c870a7227654d83113272464c30b623a41844ce116a2a4ae9792324ed1f2be26ea596b159057a2e5144e92513e2b48c93925e6552150c50d311a93b450d2912f2629382e54342c44c5c8c39c295830d0b10a25c3993111a5e45e8712ce49c8f8830c22549d8b52a64e5111ce6d842c508444e730c30d1f2321c289888a82778a1abe1cea58c927645c93070a8239d0117122e28427aa1a422427789da2610a4c49491d27a52c738ef2567094110b09555c30d13324554b88830e144ca5ac22b28f86489b9530db282a593d2627094f17b2822e4d9ad6192768648ed20c3b4a92ee296739430a93bc39d2b2529c88c847c9f2b654cbb8ed15e26c9b9c245c9e8e72863bc9492b4944848e941272808909412c2938a584727a50c8c8649c215a778c5a7215a73854cef47419c8ea262d652c24ce70fe2cd2b1132868089886d9ce9387395e27d2f38c26c4bc9485116a24c4791f2824444084a8e122485830c899365c9de12930ca991f39c768739133243bc9713e050a166496612b3bca90c32269d885a4e45cd1)
(br 86
(k 9 26 0x9886da8619d36c57d312aa2550b2762aa8b99114317228485927352555610949da90859c6d9f6524a9ae22768f8859de44c1292a5212c25dcc18e30ed54c6785d2625ac5e8a113147c89a721612727d9272924ac8f9211de60c9d913216a389c89c89b24e6496b2423bc99913216a088595f24249ca393b0d25048f8ef2728c836ca08b51861b4579812be2f5392662968b9491394c4938ef2162548c9ce14922e4a4c92422e4b89133225051d0ed11d2e491071a3a8088e94710b4a4958a0943464898898aa9c6216ae9652b65b4959270cf5e4768a7286474c912d24444c71a721c61528b8cf1da51c9c89124298889939089a8229c989924ad0108ba424c44893923249c959ae1c64cc448911424ac9c9292023bce74bc1a43ec8311a6d94f0fe35c598e710b4bc36d270312141d5810692544382f4612fcc90730c9282525990c36043892736a2745924214257d3912747c36c7692225642cef0a49362cc768bd13e0a4439910b22545f8d71de4bc8f981242664618fb2042525097633a4849c899a82524ae95523a51c9783aa2e2164bccf15520c9d899a5622e9391f1de12b17cc312149442cb392117e3f88ba9e5c85254340511)
(br 136
(k 9 31 0x50c9b95f0a21d42e89512218cbc9531260b326c498598ef30c5d8950ba85861895a16948bf10b39c2445c99217e4f8a49da2924188592f49c3845a8811221644e9011922bc419b64ec36c52ca19925649489f14e53ca99311424ec59a2e136284ac8970621663495529e0d24f89d14e2925a850902192488db0538c936cc3887157484a797229e1791fd492c22be5d93d12a136ac821c7f2844ac6550c4a4ed3ec3ec598ef1426b85542cd5f4ac6487da5254c9d8ed23a4bd390812be5c88d2e251caa94b27a1744a8911422f427cc93ec32457cb9a2e4cc978324fb42c298812023442489d1a91922441d92f0ce13e8b8d113a2ecb916a4d87d8ee0db33c36d2b15e1dc4853320c244949da12133d4f0cca2e9384acbb13a52c858db16a738738bb0b52e4768d12765f85d8b924c45cd70909727787d8298452825749789322e124db0ea2bca788d1ce1425d8951da2164e85d8952f45f9011deac850caf9f651cc193b25e24d391c439c2e4c322e1c22b2a19b64cc9d8fb47c1862e50b1a2284a995524a51c9d82ecc92961764f4cf17a14e1cc419b6276618554b916630c438b512951c324bb13e4d9f627aac859ace53c2be9997e2be6b8aaa422162166d9c22b22a69093315e13e64838a5222e6b86d97e59c928b38a4a6254cb09294dc3ecc3166a188586da665c4a39832a62cc61a5e2aa2cc5d9de1de50d1f1594041f6afa7249c8f)
(k 9 32 0xfb32445ced0c33849c92b070a768988b9412629785496a22e6b845d710bb4c47692116a73870942282778a08bb3445046493b1ce8c8186bd9933ec739312e26445f92f1614cc958d11c24644bcef4a4495133249e870aaa232b08ed0ea2744184e93e29c9893709b22623224a648ed13e09f2a46488945c1925fa822d52f0c920c5793338c18d2709f2163b44195726245ca785e90b38c9b92733c2826d9761921728ba3e13145cfb01c25c8a916a8996b296978fb27a4b49398123e4ec8b885a62a387d93d524046a8253ca5961112244598af0a6928979861f45aa261da7d95926e9c89c91f27a584a48b8a2e51ca08928fb2e4ac95548411713ebd8b325e33cb391928e4ed252163849393929e4845fa52266554505132520a952c2d89711a24c949c620c5d9de17119225ca38934bc859292be14e9c8af23e4cc418bb1293ec909420a39293bc9ca5e68844cdb14e57c938b329680845d331062eca491925255c9c9270c93ecd723c24252423d292ca9295923244c689611654041b6acaaa25e7791f02857f2c2a589742c36d2b272a191d))))))
(br 87
(br 125
(k 9 31 0x4886196e50d1713e35c4e8ad16f4dc4a8a322619293889ace52452cb919e4b499a822826d9392c215f26e59ca19330e749d41141584105591b6768a90db22e3453115528234521028d4115a648a92e21da9085ca0e0a94857d0a72f42a45e8c95642dd31032539152584b70a26880a31416249526649c8919e1124f8652c21643e8b53444888d15a2e89086107d0ba688911d41d4b3a92159484e3474226908a32da49c548ad1ce2a64cc5191332a39c3a9272562e4cc97d324b2826e44cb74e43896d5c44792528452c2b250cb748450cdb15f5c42aa9b946524324a19392cea086d8a0a86485330a15b428d310b70a322ea19a215a59c559592b65c4688a332e495130a59132a58905b8ea33c484429253b445ca10ba5242e4a30ab19e6895958423cd71432564dc9893322e2ad4f0a191709659c55933284648a941c3b4b38d11ae56ca79490e24c4508a493e584258ab1ce45d274a42825b8d715a4e4ac8911b66580e4a9819d3939c6188f03245c8523a35c1b69088f19e3b4b90a1084328468148e72846d12108d2e4ad14b0dab894912b2aa32c369492740e4274b93445a83108d2f421c9c88d1442844c53918645c6b86b0a25b4538ed0a133c484ad12b2742841929236c5e8c21421449503f9724883a89f15633c688469ce2d42345d08d1445e8951223884f46d9391ce3a88723e2ac1fc8316611a6184c4569b62cc55a660ba36ca71332862aca33241b6234b91420ea274e70db0cc11a509562f436c4f83594228c5599211a618a18b318628cd116511)
(br 119
(k 8 26 0x1071592724a46b2962b4a491930ca795f28e2ac258888ce5649d1692243451d05d29c4e49316a2b416e708a313a53c9289316a7183097a1c4a48a492224a548618fa2e48ca56186112344489472524645c8ab3854109509d0b513a71a3e35c568911522aca39da24a12a2dcc31264645a91d17a2a4569ce2229383449527a4844788d15a29c769410662fc5192726c2b2344a48952322f4478ed30c839474cc21c929660ea2728e93d13d53c9394317a1c4a5933073a3a5188f1212b422442a82244929191412e513)
(br 107
(k 6 15 0x2a4cb1748886315a56a8688961252468e10db32c2b888956196839251428b8978658891928b89327c51919)
(br 131
(k 8 27 0x186518cf12f0959464bc908bd139254c312926ce124e1432a62869c87f2fe2342f49b2aa5845c8a92569490124289949186948b52da60c2887f11a25450c63146244ab85192633c324bd0a12ac5c8a91832ea5849093913659ce124e8e8234c32a62743b8a715a23c2d87f0ea1c4318932861565b9271362e51109b941286192224688ada825849292d20c5685b30ca496b2522e4548ad8ab4bc478a99368b89095309291d2ac5a9332aa9598322e5254b0c92fc474564a92221f4899961253845b92f22e59ced)
(k 9 33 0x548b914230c4449c8a591e24c4f9c2296a0a3e4640a59c227cc58d646452d530c34ad1f202296548b5b2661cb70ed152404508a71862f4bb8b60b73845c88d12b50c809214744749b2525242a65c52f16e30c3e8a716a226808ad076aa62263088f31e614539721729489999223247ca5a4a172086549011434749491148447c978b524a959492be064a668888883aa560ea64972484808428932e6708319332e65045f08d1c22743e89530c244569120e150ca91432dc92a2e22e464a9899a5e15ac387d16a226928a19192dc53897a56286768e123e52d4714128cdb088a3e5cca48a925226650d2f53c4ac272708b911aa59431213b44bd190ed224a48989524a422ea19531524ac50c504b744c2fc4b18605b8e68f9412be244a191a1331cc479c20678e68fa966d83b447d412527191713e192619192d62cc5b05c8ed38ca305a9b61012b533142344548ed1c215c44d2b24a444258cf23228c5993615255aae0e32a66d97f2c234498901292494a38c92e64ccb5883256464948cf13628c4789f1564bc0c22d4db44c59a4e56c4ac4ac4ac8d3243f9211c61b652480922142ac8939121925b8809561928c8a79172665482ac8d30c4944ad273449c89c96e4acac9530b21b44785b19e21c978b32661ac6189306896ec48db09f0c621c6789b464c92422744a8b512219225650856ae25551d13924a2dcbd1195b42e29491a12b4cca944c494888ab0e619c518931364e4619c27382a44787112221c3a8ad45c80911232344cb)))))
(br 150
(br 118
(k 9 32 0x2166b8e313b1591593850b23e224618c94946795525649cb498110b5044a83850b2e4216a09812c22ac618db1764ac9297129e35ca31433125c48c9472d249c95851ab21c44a9413bc1468ca9213328d2912f39c19292a6223e4ac38cb91b69c8558e728633c28d2b11f2cc948711762869c9a224a146a19f613b45c6192b19e5a4938db30247ca08fb0fb13e6887193b0e233cb48fb1b6928384a909f345390ba10627c9592f2c245c950d139c3021c69ca3e2ec565173244744fa1621627c948e727247ca793b24e50c2252f464275312dc584164644a9172979291ce3ecc09492625a8619813422ac9991f2aa53c9b94b19e93b06a497b2e656c5388311e24c8f8cf16e53cb5861a860b9504fb0a752caa995344b0828cb94a45a85b95f2a428d2f10b5643bd3905b889102254a586925e24c99959216b39374ec525170d14ac126214418c32929c9272164ac4a89d36d071432165244a8490a09293449c9432246d8b717e122389312b2464cb)
(br 112
(k 9 40 0x13b10e1b6a394f2a55930a176ae93d166928693622622490119e30ca1847a32504949812d22245c85c85a24a174d11220ba4c4808c3172204448bb16615453992036a4a204b90ba2ec5983108a614808592e24a43e9312d23a830c718d72022e459a5e4c4a10e72ac1724a46d91e10a54ac224c5643a88527410e4c4a90853246189d1952e4498ab142585750912865042b28593e2265d85d126122678779a20db14c549812d230c284d129e648648d139c808d710b4aca30ef262172b092b0ef42c5396947430c1472147511e324aa8b310624c4f8812e4ba8324e322455877917284548548fa3445a8978c91521b68b9291263443e85a0db50ca58cf0e34bd1d0e32263245d92b15224ce70ef1c60ea1de73a5e4946d94615210a8089b1a233c8c8bb0ea10a45ca128222856d1712f14f1b6ab93744c2852724a4656107d1712d22d2949422e96e0e291d28651cba9250d61944893e5484905a23a5b8931124644385d0492743a9960678e71871cea996e142ac96b0b39ce284910ea2e42a4c944ca393b14e23e5047792f172244518a914e7185a9b61de0ea73a4a1c665873a5635d39)
(k 9 27 0x28e1c44297116e2e235a584d88a3204a482508241ca098111d345290a91a24742289516a168910e740409228c5e46193b22e6c4809126888e9221c4c49690c32b46d8ba05d42c23a5b8cf1ae2b4c0ac22e46194208eac2979072765245d9471126c55907d96e41c6b8e315a36c428a90ad0fa224618a94a4739014e436c778fb0e21648091719e35c9789489123e3bc958310fa114388892929c8ab1ce0da4a9711d42e5250d14c42a4b0a321172dc939492162445fae271829a622ad0b2764ac59ae22ac6d8b71412b42fd3145c8f8a949449c61a262828e8a092511415a8ba522164948fa8624a24498a3212542c8991912f38d3310b11d50c5491f24a50885b0206d30d01129171494b48492b2146a491d302404a7175061a5209f2dcae95326245c67933166a09ce47ca4828d411222fc5c8bb0922ac53845262928a9202688478214752924a44486d2b48c8a912653c5392720228c8f9ae1533448e96d2be464a38cf2864aca48a71ae36d3908b94323e49d4129e114538204754cc9d92f15d2aa524539a22768e81331acab0ea23c154bb1262e50b3122b44d95959c50d3917314130cdb1171814cc9b94f23a4e49d9276840ad9a253d412862ec94995172624aa88f136565673022b461a2612227ca905a5134a4408712ea6545687512a52c2993d24a564539331866c4d095d2845252b11312f30d0141cc90baaf2624428b527650cb096922e36c9c9311524a4cb)))
(br 78
(br 118
(k 9 28 0x1c9256164c090713e4dc9992925e5145692511720e4acc0a9230e6f58512f584524a38c20e2188938494fb14f2ec95a4247c3ed4712625697890b22156256949de242738aa8bb41c0a238972548598870d213e39cad0fa408ac824a92858088a08e221c428a32962b43096128a254aa97111220490b3210e30c4ac558b312b42ca30aaa52978aa8c35044ad710ab16721d470712ec2e4948b31335fca393b1ce5f82488f1461c4978a925407f3ed1125e50d2134436c838bb2c220e7d90b35c2225c8a716a2cc559851025c44a94524a28c448ad24442c1c57124233c519431ae49c5c4aba3e8c839d291f635c978a32160d6448610e260ca18b31c624c4d8db16e234ac9190d26584952925e2344f9171f6484568db0d235c7191f16e1c4ac9194c445c10e61a5e1612628b8911067188f08511738d270e316e465752821069d9330950a92322cc5aa5e2e4a5a16131554b892b2f24bcac92111725694a221654c42dd5528a35ca08911062ac99a3e0a917f27cae8b0a8a6d8949562c26b855a8232c21495172838214aaa522e48c85dac24848889128ce1)
(br 112
(k 9 26 0x41c146408b70676b4558d10d2959212821072dc738e32165044b0ef23e5d8419961de6b8438b72ca478be8d14044ac9496520250422e8f97628d950a7242204438a323416e204db1ce3bc8588351c16e44959166284989012e209332c5b8e31ce3bc2dc211435644a91310625e838558d7484a9097a624f890af21028c8778b720e5c88c9012e20e44f90b172518915d4262be975252234b88d10a226620e9489221614e468871172dc4f8e32a432d991415e44cc2a529166624a995d12a38c2a579392664808914bc2a4a78cf25e27c555072e240471ab211714e14ca78332a4ae84f8d726249c719472042a4871073444886a11e2dcb90b711a41cef09f1022544888d28c25240a32b08b08539a22ecae84a4b720e4acb92e22544c521094ac25189eaf22c24cc3eab20950da14468ac228c3095932c750db13e1045d9470b942c41cd711738c104e70770e4284871de18627c188bb28e32c3b93312129c858a11d416e2ed210b717642ccb09096e6190114216e5c8a944c107554a7952084a98752ea664899591865145a541262b085c9474bc1572251322e404b09311421847791f14e4bd710db06b32c9591f126152209291ce3bca08ab0a941ca18bb10e44c508a38c2468949130fa2ac9894113e4046b8e72e242c5094613635c3a84f94640841c658962fa4994734441c5b81a4b727c32ca7146204950e71de42ca1a324281725e52155499965142256368a31062ecc394b23e54c8b8e73024849e892688124d14c4555472ea092b08719075742da654c09212f25fd29664489012e20822422628b8a7061a62b88d20d6368d115528c1463695d10e508915a41869088b9c63bc468ab1ce42c288908db2045a97503a8922e46d2e2ac85991725511)
(br 136
(k 9 28 0x45ca11262ac778bb0a6214cc92121634850a4a1210dd290778912cc6106927c28c308921565f8a48db25e484948ad10a54c418a317e564a70ab1c62cc4d8bb0d614c5190b0361b49296e10e5a8438851064845a8ad30c168ac8a789b1660d60d83116a16a5b8950a139c93a562caa397917e36cc48ad10b11a14cca8b502a1d54907f27c8101a4db1de33cbe88f2442093d14630c28d5925e06922e33d7b16a59456b3219e2b4750612fc1683916e4a41908d1562ec5685917e2882a82992223453c811c439c308a10a641c1085116a0b4ac8b71868087d851a1623c524cb22e47c8384ad2939c14e2cc2c87512555033956604a38c31465c5890bf14eb4883af22525d9010591431d49f34445c1ac2b40ed2b4841665baaa244524512ce7d92720e20e5d88b8c32be16e46ab223e9e8554e3256978678959868585a8a70a21acef17e3320fe9583f8d213b3ec6193e13b27c8d12227661c719762922ca8faaa0a6938aa8339555941d4ad2428b84396a6d830c5a9de20c5f91751c4f4288c334449c498b728cb9)
(k 9 36 0x4ecb90a92dc44c9f36c538909364cc418b31330fa2d4a794724c2ec8d17e1b6214484b72166188f36c5387d26620c4996511a42c6194117e2889d8b720429290941266c88618569b62a4429120db41c5b8bb0e22928586d9332a4468b355c1766d92b1f6c08839565c441c8994212141ca58831661d4478c310b644d70b73bc0fb11a8387d96e184c08a10a25c971102678909461594844690b2e2504d89891b6cc828c81345291170a910b2042e4db18633d2904f8ef204d14940db0b727c55b562344187f33228c438612829494917e224a799605da4232d290cb344ba8a339c0ef16e85868a8222eb88ad0a19524cc899072826d88385c8a655c438a31662acb88a11de909470859b65c47788716628c3a8cb1866ba5222e35c8d1c60db2261b4cc8a31562cc2897111a948d12161d47199e2422b4689790ea73a5e1de2166d84697620c32c9f0db35c3a8689860a19b62acc8a52204ba93d18653c4a9573ec4a4cf1c647d310a946448901))))
(br 186
(br 42
(br 101
(k 4 10 0xab3444492f0e22348085e9222b4ac919)
(br 131
(k 8 24 0x23a4492a244bc88b8fb22228c4092f27650828c958bd30ca794b17e29c9285e9565047d8ed5643450b0ed52413e2fd7f0e128cb909f2563ec3886122e3b4478910ba5243e88523a2543850136c224a49ae1122845c95a179444488d12765f8490b933c5b87f0d193326e859562aa27cfb0db266978a99862be24e9d8be21633c97a262cea7a82122b685052f5644bc2e4732862244f94f2b2ae8aa94224e52c898db25e4dcae8b491a53c999a914292859cbf2b2624b595b29e2dc8991d1b657d811375ec282518bd1862dc538a1092aa650559092ab2bd85b8db45c2449308998b1ae615410924944095b29e4dc5097b2ba558468a1444e1097a22604a1a56127504214ed2de45c3f8ad141494505592021461224fa221465e94f524c9)
(k 9 31 0x18644c858e11de4ac384cf10a8e8812e21928b88f2d6192738db1de47c9e861a4223a4844f92727645c49c908a0a6e4f4fb2aa204324e7344485592565b86488e89f1de36c7090b1c6484b70c229d310ed5243e8504fb2164c4aa9592562054322e36c73992214c89710a24f4479212923848d10b4646b83ec62413e2fd171174c4a7867a4e17c54d3b13b44cb38448c2a097910b5254314139c28919324c89712425689087d9210c21f48f8c350cc08ef112664c89a12f216433ca191f3226853b1215c44788e9a2286708b928412145c858ed282b49592923442dcb95843245c8fb0b223c3488fa321b6a494722e4887089590a11a1cea48e11724dc2fc6b8e31ce429332561ceac8489f61723895d32450446a2e0d1504438ef1f66043695d2c24f4958db1da5b85b8469469888fa4213e2448f00c4c91c622ea48db0e23bc5b8e72322ac1681d0a2a086d2c22449095a1ae45ca149438cb58448c907f49caf8532dca79472662fc8f8e70fa28c538899a223cb08d74040a117a4f9c24742f5012da1c2ae9912e24f4405410a14c44845caf21846b8913122b47685fcb94641362e45583095a1242ac531da22e61a822842dce112722651844c8baaa2e692aa65b495844d414642aa4dd4122e464959252f25c450aba15528c9111712629d31044931232569ae6485048919e4c4908a12c25e4768ef3452f121149254978db17e28c19e39c7192a36c2e94912228c254bf1ae29cc90851643257909116b1a216e2889317e39c308911c25849e92a122aa8468912922c85f9ae23d0b0a10e20e227c438771da584910e353c3f88d1534bc42d272023844797a2043ed1f04acb71462f4978e124a39ca1564164ef0250b709f3ed1f19211a48885a4e1c670870a9e1c65f85650b1462164897b2a649cae8d1242978719421da256859de1f642d472e511)))
(br 84
(k 8 28 0x38c5b8b312650cd09570c28594f27239c6886494212f36c598571262ac324b713e21d1719641cc892b23e5844c45852f2565c48f9471ce2868e8a31661b665939097afa998d14041f66891f143474978db1c6234349a12b27686490144c7787d9471de474718b3226284b9092a624bc5985711221c4f91d1262ac518b71ce194c88a125647c7791320e1f476961204e328658423cc93322aac497911f4cc5ccd729e59c555131552269b847a7a5a44a8d10e32aa4dca795729650c68a620835649896e07d24a4cc558b74dc6888312a35ca311f39c4bcef0ef12f38d3912f1b644c99a0226622e216999962545594f2024bc899392e225e5b86da3e3b477a8e2162fc738899de47c8091747457c36d691675e45098923e49465897ab224a9c8ef276839c212f4949c943149324ac91f1964c519)
(br 133
(k 8 30 0x1671460a4288b390a5e4618e108226640985362664495171992b4c08b3b76224b6853ab21ce5b436a323425e4c49192da3844a91110a664acaba10a17aa0911184204a1a92376384c38ab136376468926482925189b15618c7084d0821441e8492621c4c90da4441c8c312621c3287d10a292449a209510a6493109f524ac8bf23211e6b8930a32cc255111561564447786517a398870fa244688b20922b4cb0ae99246424d3111a1248887d10e184678ef17a5b816e188ad2b24c4b89070b32444c449171184c91c21c26592b0c9464214504ad159174b09070954445b9191569784a893104384870c944c69)
(k 9 31 0xc9214e30a741c618a495647c2727196622e7688b9ce12f38cbd1461228989ca5620e2146183d34441ca49412da3b49c8839c22145b91317e2cc9892b1ce47c254649a2308a088ba4a29cb09592622be9d9471ce4744a851a861662ac5192b23e494b08bd2dc2448b9427d80b714e64a2e41c9511a30c214db23e12a214e10db1841655d15d4ac328308e327230c958fb2f44e42e8650d210a7087a11aa4881139564284d14441a2508839222fca383096e1c4288489da0b24689510229c449593bc30c7d9252922ba4d8d113e1de538bf23e41c234709392926d8ed0590f43846104d0fb1de284912f4444329465c83ecbd18629c3e8512ba3b4c0961088a7268889102504988449c21466d8bf0a12cca485e972248448692921a29c996036c8d1174bc8e8e723e2dc28a821a4808951842f491038c71324a48913b426650d411ce5c45b9132044e4a11de172b0840a625681de4449b8852e238c95986508810fa22441cef1c656c5393b25633c888a330c4452523e59cb90831c223449870a0e214ed089972488709561c26b84e4ae97259cb892b22229c498e32661728f88f90a1f4559b617a13e244478ab146468889425c4449f62561f4488392e236cae8ed102504449ce09f38517069069384488bf14e205310e725420448941524234a190716e4bc598e708891a2f44486196e3b517181286a486d9c22ce899920a61123250712b28c4891f12a2143887d4042722ace109656c4091117130c8b85585f324324fb0b33b453844a5612a4d9490479de5c88e8fb0c341c5f8b350cd10838fb222488691122548b9961312025944aa2e14428c812c216e9c9251221c45e8a70a6192204b92921724d8ef2b46d0e11da3bc7389506d32519))))
(br 137
(k 8 29 0x1671563ec778e70b90db2726495a1b644842d254ac10e4da321422e46d91d192488549a2254499291c2ab877a8e2f6ac9452861c2a589ca9e4644a4bb07e2d6b38738fe17667873a764dc4bcab09495233d0b0e11a242d4111a1c6648a39f60fe33cdb2dc16e8e9392b236c64a020b92026d89b14225438ca90fa53c24cb51f647824c53c979562241ad7303e36c5c88d1522b424c5b12523c2a49b09b2762b89c94152d671de1a261937070a5e95a0e0db19e4ecb912a2ac508a90e241c6890115aae88e8ab15a4ec8c85f17e234cb)
(br 113
(k 8 28 0x548978bd15227cc911222eac91d25223e2d4db13d5244c49b12f404a59191714e45048cace29c52c88925186474ef0b49112152b0428b34446d8a92ce2d4a58a713e26cb91111110bb3247129e47445ced19e39c619f60464db23d3b1725dc738b514e5f95b04a8509922244985093e13e5a90a504aa91d09f2f50b0b901b47132427cb9166a184692239c45c9b12f1fc23ea1a721727786d97e19217e3691d1b62245389b10e5850b13b24a47c8b90b1422444a88d2a4a482fd671f64ac6191710b4bc20a62404ad0979de26ccb8bb2f659c54a161cccf9772f64ac7793d1362ed3713756c4bd3b11d564c582547f12626c778b613e2f85711736c45ccf06d2163248c92b52c52d3911720c4f48894b2ce4ec36c9f2727d897a9e16b4bc8589f1b67396e22e464a594f0bf39ccb)
(k 9 27 0x9e96732659877919346344aa8934bc3bc55a564e415c33c569ce7d84997623c1522ac80a5e5249ca0e18b2724652f36c2cd4f0db51c4647d8db47c9b892907272ad833cb320c39c5d82fa1625697867ace166418a59ae36d3b028eab96b31e35c6d90b52db32be56c42d3d07f45c9d82fa0e1b64ac4293e15a6787d91e1b3256b58e728e2d69b9391561dea58839b623cc58575074ed2f08f2164bcb08b314251c23cad0db45c36c889f61b6a588399e11e6b86d8fb31e9c8978fe2227391912b20e7782e4ef1c25fc2f8832be1740f5392b21fc5993b07f3ec3ec9f0db45cb705b8d6adb466188b9070e64dca594f13e3eccb252709b68388b9065dc438839ae22e6494f28e50461841c59cdb12632ca386da3e70a7619656829d4b1674eca394f44424c4a4d715647c50ada01f50736ce12021c4a394f33c4bc3851f39c1b6839760a945d5b0e729e32c2997b07545c3f9f61c2598958db26c8c8888873bd730445734ecbb92f0fe32c4d9192be3bc3bd0b28e5f859cd70a9256444679b624c8f84a4db20c42c5727210b3245c8aeab247c949851a222230d2b2722764a44e52b11eb389d8c320ca48385410fa4d85311c419111932544885da0215abd97326e0c327c5b1392a459c5736c24cb3888a1620d4b41c1526d89125e1b64d96725623c2b44349433c20c5f2dc27ccb088ad25bc5bcc913752c4895d0db4949c9311314ec6052b29e2ba45d3d0b721626cd10db276b39f61864e49e9252d64dc9d9492ce32c8fab620e2a4a38b910721443897a2223c3254927620cbd8d119647c3997e12f324aa9012924e442d2b2523845b88f29e47cb30b325e2544791f1064ac2cd410e212a5d8bf3bd43)))))))))
(br 144
(br 131
(br 153
(k 9 23 0xa095b14652caca86102272b6aee252c78d12023043e4678b917a4e43c8569f6184aa8d74d4524808c127e52ca79552728289a95265c19e559c213e384cb13f1af2ec2f5350935b4b984f9961765f832c8317e7086a89f1969b8b6a0a1964054b09f09b2ec578961aa44c7c9562da2c6a191f1c267a2e0d52ec574a09392524d4cf2aa2fea58678961f2358e1182414658fb49c15a2750513e4d42a5291a22fa6a89c9c21c27c9254bc5ac9499b09f1f45096f1ae554504b6a3e2a4a193f1f69585b4938d10f22845c8a90d74a52b27e4d44948909d3e4b187d8e133caa90117e4bc8baa60498a313652c8326e679de0851ac958bd16d2ba2567789d09f3846907919e47c7794115e9c8174e1254126504e10e23bc5e9820d63bcaaa0a06b3844fd4345c27c2aa708a51265ad3f19e0d6a191f11f4ac77ab61c25ac5dc9f91f4ad731ae4bc34a7089b25a2b46b9561f28085ac8891720c27a4e9592ac9c8cf4d426e172b6a2e4146a842a222b66889b92a25269ca09de08327420c793e46b84dccf1834fcc79171014d48f8d707c15a4193526e254808d12da9684e8a12acbb03e56b50c6890131e50445d1120a4d4ad85d91747c2ecd70b94bc414c109d2ac554e125c11e6089fa862bc9791f202224678ef2d4c3)
(br 128
(k 9 29 0x528678c3ab613624c419767c8154ac96112667a3a0c657847c3c9f22d8d111f11e02a5da2e2b655c6796f2d6458518f92f428c4598232c61c659592ce284948b728a1367c8852729787f09d25a548274934143047c95622e9f92705d44e94a2548e8ad04ea523096b1261f25e84996a176688b49820f96645296ea187f152414259272a6b18508a194a1f4a78a19a22543f8b70ca2f460827aa60a550c8b143624428ab14e49cd50b519e19e23a3c8c11492b29793930c30ca314e5741422dcc341433c61cb72ac414a9055a0a3f83450532c54c8ea4e9589484d52912e6189f0fe0cf50c9b24e1aa5b8b197a19e474a98955a4c49390cf18627e30c28d6f13ea1844b121fc2ed2716b2a69a9f223a19e5bcc31531f45eab224e4d4509561865a43555324e23a5b98229e3e4a90c326e3e42d45e8ad14a678cd95232c318a5a8a1766a89f19f32630c4b9732a656c5d96e13654c136a9a869f8ab0bea7a5a4b1b1213d6244f8d54d51744c54c5d8ad1762dca993a21430850cd70d245ca528a1fc5592f0f906122d1d09d0ae18c518930c21483908514c892f227a4dcab89a95aae8312458458ad50c8925e1154f29628a9584e9291f41e4184ad1d48284e9aa11323e5acb19862ec30c5691d1aa27c458bc94a5aca787d10aa18318721fc28a475292b24147c9531860ee2193525a2749c96e2aec489491d20a9594b1565083488e9422da524b0a525e80c22743f9392848f96b4d41b88509630cb192b2da26ca705b8ad0ae2244314e2864bca992b0fa9f85b93a52c4bc509260fa5585dd17294968f92a4db)
(br 148
(br 125
(k 9 26 0x678a913a30c2e86794a14217611a67ac622c5cca193a13ac390514630cb70cf04f9b625c9d1161748109e9362a43887f0462be8288d1e433cb991f15630c4f9372d2564be9534442aac1a6a18647c1545a99e2bc30d830ea4b44f0db28693828a5b83a9b64d4c185590a10a4f942306969492aa15e58c6789cb122b4cc88b25a8e854a4e448828afa56584969352229f96d2820a9224184cf1861242847903d1523184490247c558750aa28c5797a1b628c31846986294558cf2225389c836c9f1862564e4cf5b40a438a8a0ea968584a511e36c96a2e272ce84fc714d436c5ba4e0a533c33cb70cf30d1d08eac25e8a48429430f2b6814a722dc5aa2217610cad2e422420c4584f95e678a51962ac3a8a30c32ec2952d27e1762941c87d0fe2a43a93a49cd113f14e4dc4f8b9a3e27e6192d0ad27e27e4592d50c2dc6195e15e4d44194360c50c4193a2de60caf96d32612cc793518f27c418ab23e5d809e448bb50c8f946286939762a49f94117222cb69890f22044683593a2bc5a8bd06b1b61b62e8812724186d8e61171123189d15e528a70db32c19e5d8a72da1765288127e568af89f28c60d1f0ad312a989f85ba6e50cc358cf9)
(br 137
(k 8 23 0x18716a499871de498a92de2b4c9ad61fc8b92726e55ca783e48b0932d43f8a109d1f454849a2e6d857aaa1ac958bf34e3bc2fd8f33e4983fac629e58c77b062723189f15aad88889332c2748e92d22e6888e8f91362f4a304f98326a4b49e93a2d48b9561462567798117264c2d48f15a4749c98607f20c36d3926a1f2d887cb1223c214750a12b4558234af30c5b49f25630645d570db17a23a5a92b2a42d6619de2aa4e41f5990f958d2711734411eb186193e54c9e85d26a4ace122445ca18ef1435bc9a845a4e2ac1f26d93a173215791894b43e4d509f44436d410ad2e43bcc31a25d8c982dd431f228a5085aaf216c45d5358c285611435bcac8a9986286b38c395356c2ec359a20b530e34456ac630d6b0af0bb274ab1674accf)
(br 147
(k 7 22 0x2fa54c9d23e35422cc19421425e9110ea09d284bb14a33627c528b72e45845f8c62c654855827c55a3e0e24e90625c50c610b91d4658cd9764143193753c22c8f8a7ac6679b6106538a18b912e57c508bd1562fc5487919e29ca315e344b995b)
(br 101
(k 5 15 0x50468a56cf8a0936708d126e5849698927eb185496a68c6b9831f25e4a7917)
(k 9 27 0x344b716957c1429b8cf1aa54c24d3d312504a49452da1424186048538410d390ef04b4f5110a52222dc498832ec6242355f25c2d6ca92f23a524a293913710c4b95331257c709a20e6224225550b9126b58ada3e23acd98116958c184d711d33c10acaa560b956c60d1d25a57c88973336518679c211233ca991d28a5cccd95f4e41ac518931aa2f4678ad26c5842d6458822f4970e107160c4d96a04712e959352b65145a87933608eb089f0ad604968f91351c26b8cd96364c9d0f925a444708d135e5cc4b8ad8cf15424cb50ea2bc4f14a56d8327e5ac2951d07335c458170a11121894533a2ae1f2aaa6a33edb8d113f564474b715f1aa9584fa2211e20c4b8931162e460c792d45b49a95519e624bb94128a4ad3916919e57c688d728a445632ed4330c3844f53523a554c485fada2dc302384830b64bd6f15f55c5549fac627e4d84e5554dc6249a8fa2c60ea2c252986174cc87d0713122dc2e9992d64584d95a186a28d50bb2c64e4bd09b2c630c550c34b455c284b19864e89789f1aa54c8e93953c2843884494a2f46789309f1fcb5042942274c487f13e474810af8b70814f497ac61169689f17a2da9ca8217a30eaa89d15a4bc3a97d13e366b6a2209eac6ca85333a5143c93923a10c2e8bd0852d4e10d5146274569110712d42d5390b520427c8b9164b4a09ae1414e44189f19f116504bb0b73542dd530892b49784599e03d30c22cd728c2749f8a62fc2b45d8472e428c42a3a19e3844d96a7ca8615f12e4444e89309b20cb69861122e4e109b29c14a5a8711fc2946a8fa0e232a42a820a12145d4acdb08b185112126509692b244434444ada524afa5645cab03085b8b18b720c4b96a3549584f95a13624ca714a0c24e8218fa10a53c4d89305f29c530a728c2c68b8c616e27c5d87f1ccdb15613a968d12b62bca9)))))
(br 143
(k 9 23 0x939451a21125c93f286282554a29c2222224a30b94f454a5630e7c857d2b4e48b8448a11862d41251353516a285531571528b8c3a5e1ae8283c89d27288a6a9aaa65644286124e4bc5394f0b54fc4fc35d4316aa08afa727c82acf91524e49f8cf25a5a53d15f1c2282b793531266467afe1ae13f35c5a88b3e454d552b22829c8aaa2227235c4e9c21253847d52c2829c9170a1a72458c325a4f4b9050c8514f52d551720be549a90c2141555273022aa3998b5ac1842e4e11422a44453d16a4e44f4890c34fc96a566d822295ad657c82ac60958b530c6784b55ca79672de49cc786192b5ac22e6193d28a1fc938d515257d63135344558a2a0a5d84d58715635416d172e658c5548b1462865d84b20a20a6856b31e20aa9855a5e52d5b1390f907f57d632822a6c58bb15667c5785b8f930c2246187f27e5b42248d1522aa9ea2e1b65b44e4f92c630c12cbb1cc3e45d96313d45c8899e08354cc39390cf30c5d8b74d44144d4f949cfb)
(br 158
(k 8 24 0xea26a3e49b9110e144cc313f12c1d4fb1431aa3845c8a329e4dc9394b2262a46307c9f62a4b594b2fe24c89a2e26a5e9390931aa52cc1a3a1862e44ac5094e49c549411124749a84ea2e1522942498924a4e48e92b17e1749f9c21aa5e8b536c20c6086da3a65815ea08fb1424752b22e1829c9560ea5b8618474c1afa1a53f0954d4c350c274b717e4dc47461a26186458bba4e2be30d631132a496857c7916e6a82857d15f3e45c96926e514969b62b65156b0fb15b172619375041fc7d95611345cb59962223552b2ec36c3bc619891c28e89d2d613a2ecc496915628c6a91d50436d4908b4e435450aa627255c9394b23a116274db26e2f4b38a73e49683e51d15638410a8e96e8b8bc91d11d15629c579f22f45292b0764b4a096d1027d82a8db4d4cf)
(k 9 28 0xaf87d9f63442948520a4f84f2de55cc31062be3f8a31175fc27d2709f63c60d4f17f2be5bca795722ebb8689aa3bc498af8d74ac5f89595622e16e30cb99a12f24b8bf31e8982869f957156414c312b2756b030c893ec899351b61395e46a94912a234d088117a12a708b928a2f23ec68a822ba9a844a2e4188e8419121284189a17211d50caf88ea6e4485191314abc95724e1466d8ab2d61129597612b1e4448a307910a2ba9c8db0fb5e495942354558950b938421422c791561c4518af29447430caf156688ea08e94225a5d90a5242ad3908611e3c85289a14a3085b92725e58caf0d128c50ca490522e4bc709861423845ca562545914311736c5b8a325a28a44c4a97610a558a091752c30caf15311e1fc57850b0e2545594508d45cfb1051129595a1594ac11cb91123e4284bb292226bc85b9f615a2ec8f0ad50c4ace12742ac1ac418b492d44cbf94f61c8b88b13a30eb18e7aae272938a19762829590525e18661cb59a12925149294120a4bc4e97f29e49c7cabe2863e4b18bb4dc50d4b14308d2864b51d29e16e50d1728223a6885ba0a286af82b4794d44e97f3ed5b33c3e44f87d86b0f96d49a92711a3843eda102a1f63187dab66787d91e1b6bc895aaa3543e94e256658c1))))))
(br 125
(br 136
(br 124
(k 8 24 0x4e85723a35d435bc5b8a19764cc9f95514a2ea554ae87f47c50c4eb124e453845c23c9d2853d15908545c9b8a72da4d8bd07517a5d46793f15e5e4528a70b747cd084193a4cc658c210a2ae4e9da2863b4999392aa47cb50e714147c5d847a8613a9b8575633b44cc610bb4fcaa9391432669d917053ade2ec2745289b66caa8d70a145c658bd4f55f0a31130e74cc9d0bb2826049c9552f29f8d70e34dc53850a3e61465a6a14a1da568768a52aaa18678ed2f43b4b509f2744f4bb1551769f8b6a2611a55428c3f47c1d44f92523a4ec4685ea7a998208750572855903b0e213a568cb4d479)
(k 9 28 0xbf9572724294f09c94f2149f84695ea18298a510e30c4b9871244a49f01e4cf50c8f08529c2b51f1910e61c82984297514a2bdb317a1545383fb0e19e4789f57c38c9f8af11e2866793913e2348f84d1c466450d794d439cc394612933c3f96e25653c16e3493e20c569610b744c9f9330a614327c5ba6e26c2ba53d4316e26c9a91733c574ca8bb155584c88a71ce3a93a0ad27c4a4a510e20c1c88f10247c8e96a0a62526792b18659c528ad2145ea8614339c89aae1722bc5e91e252214bb1ae19e9f85292917a2ac4a450c2043ca6613e9f8b323a2fe9590a1ce4799e0f23993b57c4f42bd631ae27a33c3a8f28b86da3e1292b5350bb1ce47ca30bb1c6468bc8af2724f45d96e26e39c4a88d10a57426c4693d0aa3a9751431365d4458252761557909aa869f85b88d47c6b85b8579b633c7f0c311a2ec4a4b711634820d6315a176da8d72ae5d4aea2e0af30c4388d2be2947318427a4ecbe93730a4cc56a8610a8e9750218d2204b08bd2dcae91711d5640e4b92d42342ac2a90a53810e348571cea189b14f2dc8288d14e13f5a4519952fa5d49289b11a4f52b1864e94232c0293b49f2922545088117238c9d98327a5e457c9d96316a2769589f0c650c555172261c69b876a4a4743b53d2dc13a7687541439c4dada0a313676a6613e5387687513a204a48a72ac4f4bd3044fc5e4b08b68b32ba22cba8b70c626c8527a678afa3e0af50cb08948867683aa9213618c790b714a9a84291a07933c5515629250c6583c9761769a89b2aa4e89484d8f25a85b8ab09d0f2769822520ea2c64299e4144dcbb33a1868f8a316e0fe608b52e4d1))
(br 130
(k 8 23 0x1461d4172959790c32b4c155c658a123a4cca48f913e35c284bb0ad33c1da2dca90479da7389394e26a718579721342847511635c6d53f0568a90a926ced1162e4508950ea6084dcb733c684549f29c816e568bb152ab8cb2924eaf223c214b717919e318550e21424683a9362f2938bd29213427c9d17f19e4cc56d630bb6d4ac8cda6a19e5b842a720c2b88d73e449c9ab9232c4e4ad8ab8f24ec4ed1f292d084f84e95a7185d85293e13a5b8a309d32c398612b24e4a90752b22f4c109cabe504468490c21549898926a49c4e8812c25246b9da928cc9871424ac5b9453560c22a5bd0e34ec998af0cb6949f91f0aa275290ed0c32dcd1)
(k 9 28 0x2862c62ba9c88d1364fcdb2ea56c92825254d1f36c199590c6294ad8ab2a4b095713525215c598832b29993d1532ec4a51d02982856f26660cd097513a1f2614891724fca094b2c656d4324a5691f05693f27a4ccb1a865045c93931247c8f2b26789c9ce3442c69386da3e15e50ccf27619e968c3aea23ead9611632ec4dc93aae0db50c9393a1632ae4ed1f49423aa79a23062c69c89f1164943a9751390a558d1f2ae7396e25a2741832a49da869b8ab24e344b093d2ea494ab93f1766587c95f0cf23a20ca2a522d44e9a10892044a4989da0bb4fc5789b2a46bc33cf91024fce30ed19e478458c393e2f4474cf0cf2943e57515ec1860c2711627c10a9494a23c4e8419025d5130ed0c22e8509832be2bca085d226684db0948af15e2e443a5244a86306718432ba5bc285751574f42151f14f1572b49d050a524f8286b19424f44f89d2d45744e9550865845c93d2041d49e8b7a3a6886889d12e36c558b32c2184ed15723e2bc36cad15623a5989f2a457c26a8fac64a4b79760b94a4ba8bd15e33c768b50cf1daab91f22c4749a8f94b4b7013ec393f3b454a86274b78b30ed58450c4f9762ae585130ad09d2a481068a865845989d5d4539960ad15b2be2cc558831762dced0bb2946d952392508408c21da3a85393a68427427ca94d43b48fb3623e19e2bd5b13ea084f84695a194cc8833421743a84fa6a154a08b55c45c53d0ed2864f4d705295b2ec2cced0ed2b42ec9d17f20466c9f09dafe4f4409c62b6ac8af17f33c5fd1f02ac713b4ac85d5c427c67841a86b18c494324e27caf86115347c5c4ed0ed52c9e96e7c87685da7a65a4a8b894832a762b4ab91d27a1cea187c873a525846593a56c5e8bb28c15308e9dab096e2beab85714e49c65860c9f50c3b4e70bd55462454d574f455441a3e35c50cc307196e35c658e715e2ac4f8aaabea08a18b7275172664e4c1)))
(br 119
(br 130
(k 8 34 0x2220a117633c539662bd3310e51c2b45b8979412e42663e9420ea458bb38c3545d8f90ad4bc2ed3b34e0ea9c8aaae22668e84e9c23b4c30618812525248c8bf12a27e5c89d08551c2fcf94bc38cb78ed2b45d88b56c2aa978712ea584889251da51cd10499c6474928d50bb2b4579520ed4bcd713938c8f8972fa64cac9755549d8cf28e254528a7176674c58618b72b2384af93b28e53c2e8a30e26744a8ad2821851126235c3e8514b713a24cae97519b4444594215a4085c8971191f4cda5e14233c539aa0a35ad330b72a42a5250b70b72a4569da0af4a46a8950612dc549a29581d48f8569da15a3f85693a15c319862564389d9ae2565b9471026082eca3a669389584ed1f05664cc32722047c870a8e3445498325e18c504a312f2cc6791d2f225694895a4e2bcab)
(br 151
(k 6 14 0x3043f8a71ae12c35c3b5a14ac3a86193aa38ad14e15a7c8930c32e42e51d0e7284e30b19c61c6a393614e5584ac7927650d29444ad933)
(br 155
(k 6 17 0x12b2e4e33423041d49d0e353c55c4ace749c4acb5094a5660c5b9470a649cab0c62763988f0a39a10ba3851f1a14ec5a8b72be4754309d97613a7194f17e9ea22224ad933)
(br 137
(k 9 22 0x1aa1c25588f172126a08a51821564a42ad3d2aa2945a9414443846aa6a2521c29f9574ec504890b58d14a4a0a561aa5682b8708d22b42dc88a8228cbb08f8bb0a124c8b24a14a24c9e9561e45485d96a1560fc22c9f9269d9f21262a45a8a3a2215e1c24496327e5b87f0bb3451d09b182494448bf1762bc5189d1522b4468a10e128260c888a323a1d49d9f24a4459c61662de59cd79430a5342c3ad616b4e55708360c3f8ad15626a448718e12744e53d0b7a524f4449414ac354ab9394742e69d9393326bccd91f13b4fcbb038d110b5384831564a45c8a515a1c23a8d505b24c2dd1d08316a2245693a08f5bca19412ec3846aa5613a13a888611f211a44888a5602a9e87c8ea4a45682ec8350c4e4d513f4755751cc30519c24ec2b870a4a4ac30d290548a124c9d8c116628c5694b23e6a86191a12652861a3a2fc4ba6615a2cca18bb0a317651c224ad13a4acc316a25a5b8519064d4b488d0e22149c8ad3e4278a525a4ec95a4a13f2b440a8215a8c8688c327210a5a92514a4ace11392e40bb30c5b8a596a205792822945c86892e12ad0823c8516c2ec9d1592ac958ad09d1d44f4b6a520833e43e54727a34495a4a8899e2221c6142458cf156418284679069586188b1aa2ae4e88f172505291272ba8f84189d50c05624a7193920d3b0d518228c49a662222727098b15611292844a5211e3f838d2927a958b593b3e438d1d14a2224a49318725a6789488d2744ec5ad3914a59c5791d2662dca79572c64a496a8625247c53c9593a33cd51644ac9987195e62c4b8b352c55c2dc8b1861f496835a862ae948cf1434cc9d894a561c633c96a4a2e2156a39aa1a247c2bcb92664a41e46127622c46a7213b4e4a19332223551d1d4e7)
(k 8 30 0x47c5642ecb907192a16a4988d16e2745d8b914e2941e4810a7564c30419862b45d99e2722b4528cf1262ec388e75a44ec418769c69494e3044283490e2346a8e714a2dc3f89324a2d46b8a19762864e87528438c4e93d2820ea6094615e6895f0b91c239c1824a838485274304d50e227a4ec9494a6184e85d972568498b515a25cb70a197330ca309d14609d30c9d94115e5c89714e7185a8aaa5229e678c11293545b8a3284354609ae958494bb0e3284568a714a1165aca316a3552708b14a494618d509a3b430c33d272b45c93d0ad2744ecb50c355421d4f2be7c89581764ea564e45793f27a5c46095f28260cb1aaa28c768619ae256679792ce3e4554a111e4d860815a6096947d2b0714a47c892979284b38d72ac55406791615c3a92747d431ceb59752925dc30d3b29e19ec591d14b26c58d3f1ae2ecaf8ab2cd112b624a998a9)))))
(br 115
(br 137
(br 128
(k 8 28 0x17a4583915e2d4ab89712a62c1ac59a862ae95834af26083a8b2184b48a1a3216a9489a8f22524e8608ab2722d4948d113624ca90bd1565282dd1d13654c5495d2665b4939192145ac55cc33e42f460845a52294b693331652c8f0cf1362a4ab92917a26630c60a962944a4d129e2ac4749a9165182da2e16a2f45b8ab10e27c1e4a509f22c1885e8921542949d1291564292d0554741e45a8ba0392f41a45d304294d132c0ea24cc126a14f2ac2ad330b74ac4d88b28433ca5057942304a295d45c4ad191392f4d5)
(k 9 23 0x2d43545512a28c4289c9c62e42e52d12d2a45f85091627a6084991f11f0a138d1111123a608608a355d4f1dd1d0fe2944089511c1829c8e312a29446912182a185b8e14944cc8f9aa15e5983f860a3a2de2a83f14a22ca39961264a48f85512a23e608948e3474658d60a1224608a51661424b89517c24c7197e0932bc5291f0f24ec438e123c2bc27235a8628cb18ab24a2d44799e23a152a18cf17e23c8f9194b4590af0af53c5b4cf27430c21471a6645c3e8429a2093445290551fc4e4bd2ae06138cb70cf1429282bca135414c3c89516e58c2dcd122e1f4890a51462845b8ab2aa8f847c7f0a338c8b0bf1c623e5c8d517a33c1892512a1e82e5434b4142a786a9c21a2384b904596e239250f229e7c8a327444a8655c28d391022e451ca10b74448b8d50a338423e71a7658c3f8aa8b62cc28e49d1f2ac51c5c93a0a138d1d1271c2959823a86a8b182fa865ad4f0a1a9ea38b58a61ac2aec88fe2242245788b2dc0db51c931169c853d5749424c4f09d1b622c9491e0a15ac598db24a2669c8499562a46a844a760fe5b855ac68f88f925087274a30509364ec14d2b23e0a655917088a8e45cc30a323c494bd33c22c508b723a66c2bd6b067a762bc4291924e9c850a5624c4949712526c284db1252742bc53ca113636c5f88b08b28d110b713b304a938c8303c87d1522545791d5ac998a62748e91911a64c204708f917a474a322233c5a8a9075354ab0678d12fe51a761fc0e14cd6b19e58c930f91465555709309d1accb1574ac16ebc89d1726d88893613a4d47c8b523a1125e8951721168885b9427189a85d23a13a6a868a221569c8888a61524782994629e2a4b70f95042a52d1112e43848b0791aa5e85b8ab9c62bcb54a49f))
(br 139
(k 8 32 0x92286548a198725e2947916a474aa88916b5d48ca7e7c89f90216a2a8429c21f2c482193a3446a83e4bb16a2e83ca0a316969961965586aac622c17a2a44491e1432a4558630e622ccb1062d45d8b936c2f49985f1724f4418af11e5bc5f94f0b64dc5087f0ea47cb18ab30450cc309b8db29253c508b1a3e5d92f11e186aa87093622c558c12de27c384cb1da888a189b15623eb5aa617613e4e94930e5d44455520a136808219b617e1493f0a122c968598ba13e0f927c40a7e4142a87c96a3844592d1332744a91132c2ecb190624e3848c8b91526091d38c19680859aae1d4a98cf23e1969984994330455c4b09b1b62fca78a14bc4ccc310123c4056332a4b41526595f15e2acb191d3e488a9613e4f410a504ac95d36e5246d9a132e354c98ed24e5da869285f91f28623cc196313e4cc274d525e3053b)
(br 143
(k 9 32 0x5194b24a2acc493f1165d46d89f15f16e5d83843898627e5b87513e2d4712d4a124e254248e30f228e3f892afe3845b9763b449c8b0709864089797e13a1764296616e0952ecb51662fc5308526638c5d0b71724784e9561594fc20c9d27227c1c47917e23c458ab36c2144e88b0f2204a34445e45d882ab24a4a08ed3544cc1649e9391114a52b11e26a4f4aa9251d4c588b28e28c4a89f16a6884bd2b022972256b487311e4cc2e8a12f2186c587088b5ac5648112a0fe3c93916a28c4ac4ad392d23845a8a32ad1113e608891530c31b62fc598ab4442ec9d1112dc4cced1161424945f8e11722dce31120f222ca525e52c28461a7210a5a8bd3e4182959521c62ec9c870a568c82f4679462ac9584bc9c91930c2d8b8a5627cc112b51c4acb70b72ec30d0508f256948b5895a5e51cae935146554a59aa2ea11e4cd2f07d2dc4bd3929616e6a92b13f2f4db1168080ee6aa564cc22cbb28e5b4b888327250d3b)
(k 9 30 0x59a6638ca48a514626617671ac62cc47a221c24a4b708b5545a81d4b94ac494cb0fa13a2acd11521332745548730413a958db19e6a81d55d2da294518ab1492ec4e95514f36c2ad29155184658559a214a8c8b528a2c85485b85b9f24192916a4aced25e1da2844accf1c6304658bd0bb2d454a7217636c89032c6b4ccbc865a86514989552524d4508cf0fa22ca989b1121064a4db1524f8959430e35554b0ed4ec28c1824f84f93a1d4978af4cc2ed5313652c3b450876886304cf97f27e21c458d515665c5789b16e9584ac5f11e2fc578d12cc67a0a0bb4cc718c11da32c688a90ed2f27c9291124ed1d27a09f4749798319e2f431865906256458659360cb4bd4309992b2ac578bf3062846787551c32c448a1156528768491421d44188b1362f44bd4323c50c9796e11d32cbb11d1a21f43a8a11162dcbb94b1665184f8bd0f24fc558af11628c6a8a11764dd29065ae6624bf83ea9e2849888b19e2ac5d93716e355350a3a56a9826cbd2962ec4bca790e2aa9a92b02e9824585e93557430447a6616a679c629650c5f8a111e0bd38cb529e5ac5588b3e501))))
(br 104
(k 0 0 0x0)
(br 113
(br 137
(k 9 30 0x2dc4a48b94252c708951162c24e85b93616e8092b12927c38427cdb1763e495b120bb3e48ba3212745c949552b42748d07d16b1b68b84f95b20427c531172344d92b1172b4999521c24ac569291f251c1f8bf4ec2d65b94b2aa2344d8e11b61065d87508327c9f8ad0bb49c4593323c0c15e44e9c24045689f17d4a42dc948ea2348555c8e96d19e12736cb59a10fe2544989e9c24ec4a4a92b21632aa5a8750b54749395d0b51f2a083111d3042a53b11d1823e96e2768ca720c13269c8b72822043e89523a3844689f12e2a4578550b745c9689d4d42dc2fe3e93e21c4987092e22c2e8851022025a85915e13e468951352ae4e85ea8217a8e8aa8359f253c9d9410b2624b395a27236c2a48d49c474c132c4e4999570bd2663e88b28c2e426a8b90213e5e88f2f21741864b85a93527c3a8bd0c126c658a33841524d4518ad54cb494b232504618db16ac485485a91738495a4e1c22f49a91a15a4ac518bd2f26784793f0b227c21c9d16a13a9d86648533c13e478479768b84fa6a1022e8478e24e44d4cb0ea11e11e9e97a28c23c5b95a18951d4f0cf15a5c4b48b91522d48b88b1733845e98727652d1f3e52505d93e53d3516749cb4879274399392f217449ca31961273e48509d26c49d5511e6241e49dada0ea30c2dc9d2840533e53519623c5189a14245c5c9894f41425688518949cc38b74a449c5b8850852848d09d2542749c93d0ea24c5698225249c094b92b23e44684907a5d44d8b72f42662f2b792714f45c498a31972dc45c73284408cb1841761d49d13627c6585914616e4785b92a4a45f83c97a11e28c6138511)
(br 139
(k 9 27 0x4447517a0ea2e49a87d1865385c9662229788d0b911a568569522a4428970d24cc569610aa22c9d89509a445051724f8b50b70e116e5844fa221f4238a905ba0a928618db20a2dc7111117647854902172172159061062b4c116a4e85b4b90b4a0a5b9431da20c5a9a90ba20a4bc408b515a478c214927c2dc9d23e4bc998b312a0e42685d2c22e51913b2929e85685690a4d49e86114e2cc999bd16e66447a520aa9b627425cbb186174274cf25e10a4fa2217a60849c790db1552908a234c485d2e22056316a22cc597527e3040c8490b24b4ad1525084cc9d9c24b49e9292864fc5a8c115a20ccb23a22430c6d84199e29c2b4aa919176478214768aa5d4b70ed0c44d4430219dab0821ca92542b420cb72d41a55905d13f2dc6d86115a5e849d2f0bd15a50a3a0db1662ec4d96e1764f89314230c9d0c322c61cba85b89712629c479da13e5e876a66174cb05bcbd1524d47697756c56d2f11e11eb593309749c24c8b13530c1da4d92f66c4bccb2322fcc10ad16e58cac8cb4150114317e3b423c5c51127c4ec4daea13ead855cb585391611a5d87517226c88a4a56d4708509726e2fc5087eb18888ba13e9982151f2b64cc50cb195b5fc94a5e266445552024740ea3b42d92712e5043b48d13a20cb893614eb5899aae2b643807a49d433b44088322c58cb5a222862353b0852225bc9d9861065d83c84f9da0ac0a92f0ba12c8889b2f4ad16f16b2ae3588311d56c1582a8e116c4b4a90439065d88e8a192e284568a92826acaba7e2864e96e13e1765e8269552824a4ad0b517d2a45ea0215a2d51d04f20c4f52d02b23c1cc5da7613e26c3993716a4bd3332cf9)
(k 8 19 0x25236c514aea5e4949a8468b71524cca5aaa256a385c9c224a3849f09316e4ad3b13522c24a548e12ec2fc8710a2fc710db1fc15420471142568408921161e52909f1663483a92a24e0aa9497a13a186508720852849296e0ed2b45e91a07119ea18469472140e261a6a0d29389497a1165184e96e4e4b90b726a1d45689d9da49c2dcbd09a5acc102ecbd0ea1864697528428527075254348ba96e2042349d1845544acc30b94f497857a721829985c93e15e768bd13d184c28aca4a24a2ed3525270a221f23b45a85d2ea4cc4593b13b4bca58c12724ad19)))
(br 81
(k 0 0 0x0)
(br 107
(k 8 26 0x186948b497a808af24e2ccd514e2d4a131225236cbb13a21456813e52859893284a7a861764798924e0ac9784cc751664a4a095a2664e856ada7c84c4d516a254c89c213313a7c94b24e36c97a761aaa488086193a27c5e8b512636d191560bb2b48905da66404558bd2a42827c95b26a61c9396f15652c538ed2322a42c67c8a71662045a8ad25e5d46d94928227c2049d1569da4a1011265244494114e2744bd4b10a4ecc330428423ce141410e26c2954b14e7ca7e52c8e98725a3543e9352a429c810a966c3e44b15e10e204478af18c26250cf92b622c6a8e10aa4f8a1a4a0ed1264a4a54442a4ab11d08b294db0a92822f4a498926a49c4f8e11769d87090141426c5d8a71125688892a2025a844870a5e4e89e89f2e217c929411024ec4e905304cb)
(br 140
(k 6 29 0x7921c498bf15e5e4294b724ea195907d2a4408cf1961965a91717a5042b4b90a09122a5390bb3842142f2a39991845a8a94951314e2028292f02a52f50ced2621128f92b)
(br 137
(br 128
(k 7 24 0x6194245c4e94515a948f92c6214b789baba5e49f842a3a336a792d08913a2bc7d50c284a18735ac2864499628eb086588ea865486a97525a4f4355174cc50cbd05646189e4fc998279961942852d072a1865ad62525ea6a1862ec578bd1454d43f850c8b2dc548ab19e9c823a458a92b2b492b26a1f49697d1862f58905ad1f0ad45c67a860cf2b51d11f4e56d)
(k 9 27 0x174928a190218c2748d05aa5234846a7645c4a53d0948e25e94714a31230c4f88d17a56849d1f35422267a3a1394446a8bd0e62d49b1291362743f894a4e4489e8514894a4ae93b15951c515871795d496894ac22524e84e927354565251291869c8578b512e23e2ab1216a4a49c96913a2344448ea2e6796e0894a420d791aa274679250729a8554295252ec1488104ea4a2945912e1769986b05da4a22e2c96e4ac5f89b1891025689d93e22451c9a8a625aa985e8a52d42d4234ad4744945592722e47427d293122f43f8fa5489985789d4a4cb1330a135411cc32821f45289719e45c408b510a13e6588924c16f2e65d51147c1c49493e58c9e9331112bc9594709d4d44091d17a29423cad13615a548548a511e2342389b0fe448418bd23a24e6052909d1d43f8a92dc23c4292603096ea188ba4a4d43c8b51414444456f0694cc4945b33cb90494b90a149c1c4ad21433c792da0a6214678ab1369489313311624aa3814c348af17e0a688afe0e44693e5c42b4970b91865d8470bb18418494ac64e85d8ad0fe24ca50ce8bf14a5149c8ab18c308932f21fcb99550ba156888bb07211c4d96a11a2044486328a5c44b95534a4e42ec679421423f8ad15e26c30d6f266126528a1b124a48f0530c224caa9370ad2d4a91252861369389b98650414c5d95a186c484e9166a82ec870b533c3f89d0cf4f413a8f86128a4f53714714223caa97318c4945a4b9a3e55867a3a27c282a18ad1572d43899d1866c450d6108516a9c8a115e112548d54a4b70a1937164468ad27a4fccb3e48550c8f13e2043b88928e24c8b8ba92e10a3e85c93f26c5f8ab0bb0b9444b509d33c2dd890434e42152508b1744f48f85b9764a42fc5d8fe2ac1125b88d2ea2ac968ba5284b84793a3c85d96326e6849489d1265484e84e91e5746785d15612e5aade24a5e44ea6616e2a44d8ab0aa4cc498b52f451c295291332749f93d32ce1))
(k 8 28 0xaa85b888a3e2e4bb94226c52c8924e16e5496e1e43a91112626c578428ba2025e8ed14f2a4174a50cf0a11129494f26a444328bd24e978565010a93b4aa93d5dc5549796a2522b85a99b2e45fa8627a468ac8ed266524b1a760b94450511f25e22476a4a09320a349330964f4a385e9da49c5a8872762944691132c2b45aa82094a224d49989b14f0ba47c9b89b13aa18a9284658ed1764eca4854a0a6a8568a711a1fc5b9250c22224e9a128e354658ed1122925490211f444175432ea4cc5545d85d2665c42c93b14a2a49288925a429471967081962dc611432150102a99622d7f12f62c2b4bf0bf1e4404a70a14dc50cd525a2d4408e12762e51d)))))))))))
(br 150
(br 133
(br 113
(k 7 21 0x182ae9410b52949591d26a2b42969799236c4bca599e1f28b84a54b16a45cb702d9414bcd793f2fe304ed0ad16eb78404cf4dc2dcfb0b729a3242dd292628f89b99605b9924793b26a2e48e8cf27e4a42d4e12627383e45489513a978bc9da4d45c8c907e47428cc115a192458e71b65f814664a82149684768f914958ce10a5654324ad0ae1925b84798f4c44bcdb12f5342b4534751c28f86493133c51c7090e4ad25)
(br 137
(k 7 21 0x598a31072ac948b9504c906d0c91564dc8927c3252b129192528b48b727424a679c2252384cb10724a2e4a10c92b413e948ad1425a8708839723c8409610fb1aca90ab3422dc6493527e1928b8a91352d64dcad9455a45052f2a627468855a5616ea69821b62fc738fb192aa8a59452aa56cab92f0ea16e9f93515a22c739532ba19260a022da5d495955182204ae9250ea1c2c48b09523ecd5)
(br 89
(k 6 16 0x14925619e8f873a822527d8738cf11c355310b71aa7c84396a38422cd70679924a8494e74f42fe7396b2fc305011011a30fa304539ae978d183a9c239c4a96b26a2accb)
(br 81
(k 9 27 0x5685b05b17b2fc5252929a1927685741c2ecfb0a4a0e8e8a08ed2624a47088752c4bccf14d24a7388f95f25e3b4659b62524bca699514aad86488e99e2b45f8bb13a355531071da4d4b58b715639d0115b13e17cd1252cf937136204f914223d0710e182568ab9ce20e2ecb70afa0e3ec9d99b27a4dca9aea292b08a705d9a259c4d84591e26eba8ad14e284b09921923048e95f35429a73a621491acba9a326226cad93d2962b4458a726e54c43a025ac2ec2b5010b7324b599e17e26c5e4532c220e3592908a2843b47d3165ac538ad4bc33ce10ed137324709b6c18978ed23a4ecca92926a1daa68b72d655c83aaa0cf54c325312023852b1490ed5049884d2021965f92925e0cc4a47c94b2625b87c99e13e33cc9076a9a7389884b1926a8769c22c24eca092923c4d85f8cb5ac33cdb0ed2ba252689411723244592b0ba23e7c8319f6116568678fb0e11f4688ad1162294a29c14e838cb18223e27ced31e5ac9a8d514b36c4ac3316e202558a69ce16e7d8948f918229c508e12e4750851720ab17e33cf90bf29c2c8768d53124d4b093a488428921f2508cb16113a7085c8039922927c8e11e42446893116e1924a8a51422627089e2242944bc794a40f2688a49c20f27c8709922b4524d50cb4c42794d0aae484884d9922e45b8ab0fa384c11291223247c92b0ca4c4a920563)
(k 9 28 0xba4d83c90a224608d509f3ecad84f9961b64e86589f1ac3246a8b524a35cb796b22c3248f09f384354e758c27c648751c236c4f1070b3936978b513e392458e728a4dccf08f15f4f4534db0d638467820ea5ac6d1883b0666c47ce71f624a4f867a5e13e658a61b64f43588f26e3ec7089e916174658cf0fb2b4430e125236c13e3247c89d26a29c324db0c132c304d558c6316b1aa73820e59c358c6b18b59b624419b065f833c9b2dc2624d8db2542be36c6a8ad10a0f22d441cbf1962a49b58c32d5b1f64dc2c2838db11e4dc7da961361f4478fb26e2d58310124441c4789f22ca50479162dca592b6cc0d51e47098312f36c5f8c62247d88b16e3b8298f91ce404609492ce23c8702fc548c111224432c92a5eb18e70e73549b8c622ca694b3063ec8f8cf3662dc4a95720e21cab02146597e1dc558a7306174448910aa17e6a9470560bf1ae2ad631ce3ec3f03ca0e20e76a7e36c6794d18c33cad0911121f4a68a513e32c4308b55c5b89511e21cbb)))))
(k 9 37 0x8c953172584988a1192344ae9350ea5aca092b10227c5595f1c25340ea28c958e34744e95f102534cb0e333c2568096b17e4bc648810ea534a989d2cc404bb2ce36c16e8c88f2ce5ac4f8ab27236c569f2354928a727a0e32523549a96329a3b4354953ec4f84da5e2acb59531252fc66ccf0b936d170385192dd1f0e308b9b612938c8b96a5e43a8891364acb594b1162e4ad96e4bc1f44792f13627ccf0a9272928978cf28c1c6708712d647c4485ba52156a08949412b44f8a33241522b53909b4bd010b712b45cc1094aa62029789f13a8c85345b8db38ccb1a229a47caa9393ec1b6949aa26a2a6a08325531c22e45a8fb4a420c38d4145c1c29caba2a44e4aea321354e456ce324a2cca58fb25e32c8b91930429a32c64a6a6548c983252bc8709552529e92b05b8d154c4d8e315a32c6488b0d11522b4608aaa5e3253516a28295a0213a6d9ce8988c94119251c688e12ce4dc9595523a5e45b9431965849c9291829d8599ae24a12f32458cc10ab204325690cf58428d2912911656873aaa1925d86791f24a6a89493a2728ca264ec5389aa563b43854723a7789e8648ab0a6284af8b919e5d82984dd4322c20c459721d4558a90fa4945384e91f3ec1c43c8a916e664ed12a28629cc91412c24754b36c27c7d9a228626a6da5617660ca18fb25eb984eced26a4bc649821060bf345291826584f93b07c9354ec478ef29e5bc8f93d0bf3b44ed431725d8812be23e12d2b2965242e42e47c9da29c678951912b4494c936c23e959821da65867a5e5186594b40432433c16e6789d4bcd116a1d49589b1961a42d4db27a3544592544d07))
(br 156
(br 131
(k 9 39 0x13b0bb12a5b88914eb185725647c7687d142584a096f0860bc2788f23e0fa60ca49827d8128ea2945e9111c206c6593713b4a42ed77096276958ef15e29ca319e54c176678832561c2ad93f18222c65a261160f2678bb2ee32c258ed2be808a99291764748f8ed2e64ac7da860c157ca18ed19e9e81112ec468e12524145296726a3c99e4ac579531f69983253b2a644cbf06313e4cd2f014a6794644d2b2f21da3593d25263c998a996129a4cc9495737656c958a117e2a41734bc45a262fc7f1055dc608ed2bc6b8829960a799e534548c12bc949572a64f4aeb0625633c4314e57c32d3b23e1614ecfb1765585c85bc359da7083c8a619ea18a511d282318a18832ec448829422862ea768a914a7c8d38a728a9d84589f0f27d8b19434f44951307927a6483c83c9721165a88915217a29c20cb52842a4fb153585290a19164d4a295729a57cb3851a568f8418b91922a4c88a126e18c948fb256252a196127a306e58a1b3e2c6829134fcdb)
(br 107
(k 3 5 0x4acab2d64bc318db)
(br 137
(k 9 27 0x68b3656cb09333065d4a986317a38488901252a385a4a091117e66c519333e4219c60e316c5a8778b9976464a09062cc9b99e1de9586ccfb30638c9b90122c2e6679635ac2fc38c5b9f2234648d520a2ccb589f1f657827d4732c5baca889f2254528bd2d651ca08888b515a5c888a6a4142f5250fb3548c8888793241122dcfb2a43ec35529584444444bb282494bf04dd1f2a65ad110bd38cbc8891f6354910ad11117a294a29910fe464b510a11c2d99e03caf24288b384384cb36c1c633c7d17e36c998b51a22cd2f05b9c660822cbd14a15c222458a338c28c891722dc549333361c629429454a026583ea5605eaba458568c92524ad4117e5e45c8a926c142719b620222c3c9a215a295251111c632c6d9332d421c6a8b726615c9596625626c2ccd116a5049299e1221c67c87ca02282678d52661c622c7c99b28c9287d1111728c83e9920a128c948b534433c3a83190e59871952578688f93ec36c3f8a096629a719471a23bc518b1a6a8f82f48b11232cc18e1192534a092518319256ce30a151c5a85a9664f42ccef1a22a6958fb304e70ef1b6354828e12225d46082dc3f916324a385b222384359011468f844a664bc6583f81fc5b91616c3e8a33368f851d1f5e46d9331111ac3053d1524a41f24486b2bc599ce2f247c7d9762f236c5a99e13723e7388b2ae2ccb395325e5347c94108a1f447c7f252324282609de1826583e99e1ce3e46893d20a5852511f1827d8bb1d4ab)
(k 8 29 0xae90525625ea38ad1aa2cc989ce2664f8808ad33cb38b71014fc2ecb9116202608baa8629ca68c923a36c5a8f910147c19936c95a3e18c22cb31362ec608b72d62ea558d126657c4f92f1960f258c47d4316e2864197316623c36ca30a532c36c528b738c50c870cb1c6202959821962cd2f0ab3444cc558559da5ac4d8bb1f2344bf0a322ce71432661b65f96a1ce47cc79352822f4a698313633cba95f12a2cc808bf25e51c539294fc1721c63b47928e1fc3b4bb0e350438cc10212d4146719161c636caf1de7386085f9162d4b5ae64fcb389488b23a59d431a22f453aa68881463c8d12be4a45a93327e2ec5f8c11b68883b5191b62843a961252555051962253b0bb13e36cfb0cf12b2ec4588f16e1da4fcfb33e0fb4ad750a321c17c39ccf2cc4cd472ce0bb4153b1061f6658828fb27a2d4ba8af1823b51d02acfb414a71311f66d89d8a72fca18891c647d25))))
(br 162
(br 96
(k 8 25 0x26a85879152524d4a16524af8e110227c4394d28620c5599235c6a8ef0d7216838a0a2e226688859f61962cc51d6141441442d131f620c5994314945c718899a229c4151f4ac5f482a7a282aa89985e89f16e2ac4e90527e7d82cc5e9ae1666492b16e4d45e55313d38c76871a5e8581daa5a169288592f525310e314339d190cb08395626676a0a16641cb4905354a186aac21ce9883496e2922888b9c64640ba7192f1aa69cb096513e47caf905156464c910b35d01)
(br 159
(k 8 26 0x42d072d636c978a717a0a67097911313e4acb710b4c47d8cb08f0b7274b329225e71859992147355290cb20c20e4e90150c1e4a488919241c9495a2caa68658b74643e4226a09191962b46b8812564e8a70f2524c88e1179534768d120e4f4ad91f26292892844a021e4aa94925235c958504f925251ca48ed13e5d8839721c42dc70a3219e384858ed2024bc738db244404ad1965a832d3117e3b4568d129250c42d010fb4a438d2f0fb41477880a2611240453a322ea5351f06da523ec65a0e1f258498a4a20242c6b8ef26e2867d92b1961c68f9072e62cc8c88ca2610154c89a0a2d88093d22642c5956129a4145989ea4a2c24c49590b36c6a97654889889a02494658d729a282739492322169d8829f61f62548317925e41cdb0d52269e85350b38454c5d8db3b43e4534e138c41d4310b20e216808d49c62028f94714346454d054a485)
(br 78
(k 9 24 0x3c93e33c738db1662aca083c8f908541c808a19aa708810f91073223bc409aa4c4d112b2025b870a3e202898988f913540505035cd55a42ad0116e55c2dd4320a204a105b8e225e42972262345250791aa5687c9051028c87c961142414979311024642ccd708f20c084cb1073444a482aaa10a16644cd54042dcb9101232568468e23082b50b10a1f694885a0a1f28c87123e44c1a5012f214e838988949023e8719da11341c7d9a222e9295207a20eb085da823b4584850b2244a49910bb34445d310ed32c0bb5fd2926a708949071c639c4394327a44c68aaa0b73e42dcbb41438492a5616e3b48989110e33c558e72825687ca3233a808999492523ec32cb7152266708ad1661c2aa812d0b1de47c7d9ae4942fe7c9552044152b11f1f6a18409a20d12fced0bf9f22eca492b2aa47cdb0ef464d566420e10e6a854a0a708999a23ec384831c650c3449aa2626a5c87096e1a292899899a1620e8982992522e226838e71134bd7f08f2cc71844cbb28e41840a860bb5042ed611c25b9f226256812c7394305142c9f08996e152558791da348b08b718c44c870b738c106259ae808739131de38c5f5252c28cb564090128e494508928859567c88710b2dc4f4e719e3ec33ce31053b4778b4a561013b43c9125e44c5490cb24a6d898a3e14727c225013222c250a2624a6888988720a5c85b8d746575)
(k 9 27 0xb91ae2f47690710a122828d51473444bd551134ac8c8cb15a13632c56a020ed494598cf1c62e43889515a4c4808bd14e1b4829920bd4c4b09131a2594a687099647c21c65a021da838ad0b49794c4768ef2a6624b08b917a41c26cf941432d1910b20a464db11f3544c45493d24a3245c91915a354448b49da524850648769492024f9312322549493513d284bb09b14c978831c61925689294e10a5c850868a4a2e4569011c24d4b307cac247c769912624a4709b61ce2545699617694a9a6b8bb42c8f8e3065a528b8710db3546893d24a324a4885ac23b4898648bf95a2247690b4d4595a90612ca224768c93e495882a321ce20c598e32861da8386595a80952cc8f22821f25a89eb422545a4d11da2f4a6864b121b68281d9721b4b70f91c20e13e4385611b61c4c891309f10aa086d88d2e42fced10b47c98a4a22e9a89588522650d07050a0e4c52904aa0e39cd1073a1610b2ad0728635c598e34042cc89859a3e2ac4f8448c65b8184c92025688086a92532456a321a265894879089494345411da4f4988948b74043b4ad0f92cc718cb2d420e4ac8f84297e859130d539c42cbb1de2622b4839b60d65b883a7616e7d862cd50da598cb4148b))))
(br 180
(br 96
(k 9 34 0x9e8444e70fa1da8e84e9c251c73a0a4945199b2d62fc7095b29a59c4cd5f27ccb2a62dc0a63493128e2a51f0a32a6458d507d3244ac7690e15b28c630839969d8418959568b888a8610132d190cb26c4149a91f05d28e8094d24a46513092a264cc9e9de17722e5591d1aa51c4f95312a28ca70e711e0aa2ad010c621c4454309d32c39ce11013249d88e96e29cb311d13e45c7389529a584a384f94e4144f53114d2cc4c5432661aa898d13ec13e6588b9f66b84f86b20a09b26680a0e4d45184f5012ac405891070c6a994d0bd1563254104f4d522c558558a3324988ea2826884794123e4fc2ac3b4a34c46889f22e7d85e8d71561ae4f9c215624a35c558ea2fc3589d0535acb30b293524a5050710706b156275531461e44a97e17e59a2207541c404a32dc4d427511202534a3a2621c444a49630bf4dc508a3a3e2265e5012b62827d823e45a225fcd195b24a58c7d93d2ea988988e12b63ec5e92529a3588f8fb4744044dd131f61fc2fa6613e12aa9a56292256889310ba2ac2b8a0a3a21c358ab8a4a22809667384c4a491127a4d43c8454cc3f93f11e18c2acd1069504262429da2025e88724a3ec2f517055a02598584bf11321c928d72023e9968582968885397e44c548a30766486b13632c2cc4583197e50410c9509626ca68458d644c658649250fa51a16222494b093d12544c53d010a34c47096e0d64445e8a30ae3bc73a760e714b12c358bd14b32c9585ea762dcb390b44423a76a7a22240492a2624a4d47d10b202b090e2222f51914112a192255173ece3)
(br 146
(k 8 29 0x5da2221637a3a90522e2349f94317a4444fc5f9b36443c8ed2b635c33650b42414d49c12745c89f84ea1645c8990517244445ac22f4bb1615d42845495b1da13ab08cf1165d48291f2b444cd10ae913274739431f635c5c8db0a927eb08ad0a92142a5a92ea2849f3e447c5695e0f942c36d6526a44ca68b917a122528529da27a82ac60794452b107474448ae88b88e27ca78d12ca3b4c904cd5d2b633ca517a1745b8db172224d08ed46427e7d8cb1b638c7791719e39c3a8ed22298941)
(br 84
(k 9 25 0x15a948ed1aa2ac5f89112a2c29e8cb14a4145d47392b40428e3690750ca68ba9015241b51907d06920c9a8711123b4828912921aa7091d12a16e9e88eaea37a23a8094a1f2a68b086d4643d1292c24749a85096e32c5687d23458d072161da80a525d4438fb23e184405170a30c28e8a114329a568b09aa13e4a5050a14d458549070a6aae852a323c84146d0ae21c4f8a526a53442949129404ba9a207390b2ba3c8db252b58e32c22867d856aae0f22b4bd15632445cb70afa162ecd51de47c8ca620cb4049d88d1f64d47686aa5221c3e4db032d7542d0513e2525f89a87da7a35482883256898ef1311f68f880a922523bc898e73224cc769492b44c5190e10fb1c47c8ed1a22b4959492024cd070a98d52529a8ad0a75549892b0f94145c898a0226aa48949da286688b0a32cc89e8db07ca264f94f12a2fc768d12564147791f1062628c89e8cb2325250111713e5689e8509b683ac64e82350719635c4c4fb0f936c2dc83a3e20241c8c9311de2f46491d58447c83905534344d50d52cc41ced14e0f944ce32bc3ec5849aa1620c29898a863bca4885aea2c289894a3219642d0113b25632d6b11947c32ca6a3a1b6535050648569b63b5631a241432d0126a252a987dae6252a191341d3f)
(k 8 33 0x2621b60427c9aa21c26a6aa7a1f25f85928610712c88a0211141c6b93b1f638c8b91f19e36c95947262a08558aa9b64c42c9d928e59c9ea920ed1e4ad0ab0950f24f94f09f2fc7d8590e121c719130e26587094a1aa322c499d4146a8bf32254c9a88512b28c689672968899d2c262407a348915047d85f53544cd48d705f8f28086a8e22b450466c8087919e839f2091202a0a0a034a564c4778e34441c9052022c89894f23e4dc739431a24044c5171f25089aaaa0474d53d6640d236ce126242c8296e1b632c1f44f4d510e384658e72eca4854d1150c1c48309f29c42c8999e38c33cb30d110b444a509122e404ad06aa624d4a109f2824c4b74fc156808505013544d4e122426a7c8b71c25c85c8f91de54d19))))
(br 148
(k 0 0 0x0)
(br 174
(br 96
(k 9 32 0x43835cb3aca2cccc94d22654d2b10e6cca69631c608f3854b22654ccd95f5f49ba160eab593510750438cb71132745c83eb1215f384a0a2e2922ae7097529a38c8b9552864bcb58b71522e442d8939c504ef0c925632c3c93341426a83a3e0a35245b9f62163ec829a210b29238c44a8276803f524a32962746b854a5e17a9a8978ea26a8b8b2a7a2925f89eb2a175585411793b42dc5fd7953432d2b12b14b324979aa858ef2aa988858e317a2dc73857d175245189f3522ac65857d3d34658c4f8b72fa5958928626a8385850b54c2ac8916151c35d051355e44c51f13544d010cb10b17e5ccb593e554a195315538c598494e70aaa962cc80a9254ca38832d643871a761ce52d2b14b47c4d8494999ce50c5094f10651c9592f0d226c39d0127629c4f9924145e4518bf9c24143252b2aa50d0708fa1641cd509b166384d710711f52c684cb20a20c4397a25615a16a599ce4ec4d8979ae415170e32dc2dc5981ace339cb907197213a7090b20e3545ea262922f45c93b1253246a8691663445a85c8b547c539de196404958b70b992b5255f26a5ac58d3b2a651c39d2f22e2848f8ef20a44cab444146738cb16a57c39d172b61ce9989295610e7785aa5e1125e8b284211447cad0ab3244f88ba0a0a2808a709f35d19)
(br 130
(k 7 22 0x3226b8d50712445d88f504355471614d445d893e441d110e15542229a8615e41243096e01b4441aebdac21c4a789f122142c49a9322928cc9254ac4cc77a320d24f4cb1524e88c8a912220e6a91114233c5ea02344404c9)
(br 78
(br 140
(k 6 18 0x899f2644808ed29211e27d8350c3e8a516e1135055711149444d4739c3b45594b14e2e52f14757c39c5d99e2a43e5610e347c444559de1f2988d7)
(k 9 38 0x1356644bc5f9073ec8585191620c5f89894e2fe688839c225e4886bb429a8838fb6a4cd841cd510621cba96116a204688b31f6a0820c5f8b32629a92f1465d55710a23c42cb708114a27c5588f176214688fb26656c4393b29e20cba9da262678bf9c6226a38ef3e45d4388d51c60845b9071062b47d93b28e658e703ecf941d7912f1a22c8584f96241373e48987c9aa55465a822a4509121411135fcba9f28f94308587d9561b642c4c4fb58c7197f10e3bc72d13052a0e2dc718cf66c4ec98a3e226689473e473a4a0d09aa1a241d25276408ed10e24a718245253ec3454127a51cb09431de39d490d524a33c958fb1ce2546d8cb2264d444a2e09620e5b8e31963b45f8a305a18447c7c90e1da3e5990ea1f239cd50cb4c4354791355e415f41c439daa4a02058cdb41cf91de4ec66ccf1ce2c28b9432925c892833d0723e22e718c199928e898ef08f10a739720bb2e4d10b296e2944f8cb1644a8bd8b53b4558679023541e489907256124e10792663490b0cf1961726d8e10ed21c38d0b0bb344558858e31da50c438491ac32c7386b2be958b18b91deb387192b2cc28273a8ea4842c73a8257c3c8e106945c505991c647c899350e22845ba020bb10216a2cccf25ea48a0a8e1c4568a4a0247c524590d149428d35142354528b718447c42c4ad5f09136c7192f286a48a116e1c68ba6221610b36ca994f17f44cbb23e52c5fce722e2cc2ecef0750a495a42ca590e4ec679c6226122a0a8e0f20f2a481d50b344388ab1022d45b89228e50c569410b22cc488428d62dc4f8928f20f2a48a18a729257c8f8ef25e5183c96a45d6311f1de9885a87393e3545b93116638d013e42e4196af93b2864ac838db28e1b67183a9dea48a11794d4524e1073af2176248c2294898b755511))
(k 9 30 0x13e32c34a2235c95955352504c888ca920a64096117a23c911a212a5b8c89124f421c5b8e30ed2250108f245752b4b19892c27c8770ca1b43e469342554222488ab52458ca6a4a2028388c9960643e93d0f9184081464809f24f4890f92dc688aa11140471089111154b29a92c25548088127a5085d91327a2cc204348b31542dcdb20e2ace105388736c778b31c6384478fb27a41c4f9722922264949f11121c384d10d245c58ca495a15a32234470a7e13e9889791e51cb09f2026cad444872e43e4bd0ef22e8c8708ed294624710d1232658769124f442c44c9f404790ad29215a2224890109f4c4f919e0a42c9411562f45285e8ed0f233c4a94123c2224089210a508d11111a2658b70e229234880a7a1b645c898fb1c64f47097217a404890a19b63848f8cb19e3bc6b9014648b1330e32c29291726a2e44d5131de2627d91f13146442c8914d32aa48a71da34428ea1a021da5e5070cb0cb44c5687c90145c448ed292464a68989aa29c584989792329289293147c36c7d92541c45c989010f92629aa962c224abc931165404439431135348f87c913464bb1071b62028b9652923bc738c89f62027691f15f42c6a8858d510b4048ca622024c4d110d3f0e115f5258912f1964d4569071122e4809791990cb179494719492a6215312aa2929e870a0e24a568a6b222c67c8710f92843e5351314fc4489aa023550b13110e688808bca4a4bc568e744c404ed0f947c4c5191e4a9))))
(br 90
(k 8 24 0x3c9a2a0961444718929653841b68e8e35546581e440a22a68590b0af2528b7156226216609121a28b88b92a23a9e86c5894042bc7197a2c24fca90548f2404889434c458c42c5c89584ac8719680a224c42ac9f276738448999962cc558a935c42c852861568388399e11e2026b8ed20e1845c8a928639ce110720c42c21ccb36c2f42e90138c4c4ad1dea48fb01c697a1626c4bd491a228454879404b0871a864ec27cb088b444418809660ab4045f8872b416e889b611219e56867a0e16e858b305d2c24284fb4215a4cc8590714a36c2493a0a538d310b344417e52c979c62cc8f49423c494ad16e7d88584fa22222b1a9a1655f4a5a3a7c8404b71b633c4c52b1de21c4f86d9ae47d19)
(k 9 34 0x1567688713e56ca38b326654c978d715229c5e48e8bd10245cb18ad4947daca3545b96b1253b42688e91220e959912da6249fa1612542ce71075543254d1de2c28284f90511714e4dcbc85391716e3548296b4fc28d411a94acc48658fb1aa1c68b93329a504535794f50b1de9884f9252822568293a2825e4838e110650c71854a4a8f8828318e127a2a4a68e742ca1826c9f1c229cd496d312594a6aa621c598739c63bcb902acc194328ec489f27639c9fa3a21cb294d27a554a989d0a23548b92520a584539a91de2a4d11172a6534438d525e12f0bd4f498afa66c7d9c51a20ed2046484ea2e60c51ce130a2a6289950ed2f49e9612daa08494c927a52ca089d336344d2aca1315f4e299564452d8929a25e348a59aa1aa9ba16175490e489d42c828a91415e5131170813065bcad9251564146aa2635d1914915e28caa93b28e4fca98708af38c39d1d0954ac4d8a120a1425b829ce324a648bd10723a5ac7392b1425589f8438d113e41cb947c2acd508b23e8c8538c945c45cb30719ce2ac6892f19229cef14d0f247c71a2610b594d74442aa10e27c5597d06ea490b45cb58859ae10b29ca90a7a22298858c935432c7d117224196889a21471aa2ac4fa92768a48595492f507183296654afaf20e3196b0a3a0ab325190bca628291f13d44d01)))))))))),
(br 138
(br 93
(br 141
(br 109
(br 112
(k 9 32 0xf234491953126166798bf27e5842c88b858aae4cc4885f0c6548852f217a8c85891212e88825c932741267997217e2a5470b0a2e24c1b8911622f29287d08f4c423c3e93b2664fcbd13a1de76898a2217ea38892a24684b9921a23cd1f07796211a4291f1a29384e986054a2e5f87d2025448c9110ba224648911da30c5e91f13a438a98bd16221cb291d11a17e25c9988d494798290ef0dc45d470f347c345270b91622a49688fa66228a3a3211e57c8b9473b445cc32bc3cc4b85fa2e5a824a8f9e648c88877aba3b4688b525651cab04a4a90ee4f43f9472ca10a8b87524630c4491e152589272221122c49703e8da2bc588a918647c9d08f4644649496a5b83b4ef16e47c558b310e2d46185fa8e9c85949297e2dc348b4a2217c2fc3711211a48848caf3249983c92e4642353906947c344558ba2a223c5b9de1232dc8f8af2ae244559332f44048c9620ba5aa6e2e25742c87f17a0a63b48b8632a43588b8ed06e30c9391f20c3b8769561864b8b088f13a4289116614323c5f8ef0b2544c689116247c7d11f27a4483ea321529985dd231564cc5991d1862fd390bd11245c999792722445d0852d42351135c42cab868a3a3b49c877a8630cb28872fe0ef55d2910b26e2f84496e15c7983baa648c262a886ba864f4bf92521648d271574eca3)
(br 100
(k 8 22 0x5f9528b9392a215211e559a21a28889f9e60e22ac5c86e1a28f91901fcd141c530839112ac45c974dc2c44989117a2244b85326e26e45c8d1512ac3189192922e549192bc34450c2fd5f25224c5890b45c8c85323e4e4b308d21c54445d1116248c8c9310af3ccb28a910e9385792512a41c4b8839627385c85791e619373449c90124e464a18f3246474889532e24ac4393107e2cc71883a3e4cca311f2fcb9893abea988928e1e69c9491c64ac28d670a34dc2b84698648c9493f0f345c8e831a1639c11a4791f41ca7)
(br 88
(k 9 34 0x5247f24e1cc8586316620c05e949262dc568ab11a5444cd5d02989d07d24c568f22ad3109d1244b8370ef0e22dc2286ba2225c8e87f17a3484e89728624c8f8af1ce18c838b730c24c8909312e8c883823d4935c559191de2245b91d28c1c43187a2924a807f45d494450106448386b0e65e8af5a44e851092194388b311a2541e93f2467680c4695c40e6266515911e49189712a2dc449a20a30d125d2913a4740e93d25a5141c86908a4c48889311a1e40f22e87311a5e8951430f25148e88d24644501169262ae81de57c9191e4fcae8a32a28889b93b28e4fcaf90125650cc30bf0f26890723a224b8a921de4a424879246224808bf28a22e8e95a0689121943c8ad4a44e8ab2ba2fc46a4a1a21f43988d12a7683888f17e5144b83515a48c18a322a81fd291121ae1127789d28c4a4f3068a525b84aa3247cb509192909b91a398310861e44e88949499805133554494495290844a51707112a5a8948b51242743e9a23b42fc518934741f4474d12668095217d2ca2553109d444b89191122d45492212923c5991f0893bc488889e657445cad0bf464b9)
(k 9 35 0xb709997e2c23cc989372762b48f9532f4a90a95e42a5391172142fc790a28081a50108a144969391c4584750bf95f2a49d8952ca5e4988910f2514a98515f435c8b9372be47ca2ae245c499692f25ac5b95315651ca4ac2514249391662b4519910bf14cc097112e22453a520a94cc9d11d252a885e96a14e30e1725391a35c29c7f09d5c44b84691e06929c5f8ce2ca498439460b2388594a702fc9b93b11e53873234b91ce2984e92a0d22541a5492d45244dc8f8632e44e95607a14c998b5114275010791f45849997a2dd11088aaa4b4a29511111e4988b528e52412488aca0692f5711111142f50b11239d5d099877aa60a28589515a24c4b8af1ce2724c4a72f4c48b90ea8c82dc7794708a2bca98b315a2d45390717e544518e74a44e89711a92847d1115e5c48e9862222228b97d1492d4a286511230c4692917413a2ba5c9692664a5110791149c87d10a11e2448595324e39c538af2d254842c739521a5190b90c42221c44e87f1b48385d10a28c929452342225c8b22724a8c313f2725b8252584712a4465395c4988778aa9725c49285caa2514948b71864c4ad0691224a4bd3b423e23d3920e5a44b8ed0f2222498224a70f21122223c95e2d4bd0b521423c590b515e9485e96611e4884e51114e2444b9231864749b9711124a48f94608f4a43c8712744a43f91d14649c5a8631662bcb91310ef4a49c93326e59c9193b28e26e898a4a0e29c8b84797e08f0cd5f23e5582b85baa649cc89170c642c539232a4d1))))
(br 137
(k 6 25 0x16e8c8952e24b49c91d09695f2dcbe8b124a49cef127404998afa3e4ec464c925630c7193711d3ec24ccb0cb41c2ac54cb4a72689453061a4b288d1624ac3f96e2fc938b52662cc438c928e3cc7193b1f630d29)
(br 158
(k 9 30 0xb888b90b0a47393b1e647c5c595324a793318b30c5a8d4aba16ecca6222405e9525f442b12174a7a2e285690b4b12a89790b4a2e41c6b93b13b49cb692b0c12a424a921520b75a48f93f1ce42ca89492f5b10b897d0928b94f27e4dc624a990a30c3895120247cd1042d712ae30c719511825ac6b93f20e39d494941a4a49512a63cc988c158431291a721a22925a4b091f624bea8e152284858e73621c4798bd1825c4325312f22023253f13f4e429d5113f4cc45d5307396932480a562021c6649863625a8808c92c43049c87db12688808d116a284248695851d11723a2d2448bca924e47988d3bc3449c9722464e41268e8f313f48c8f8b917e5a89ca662466585ea8e4ec3bc624bd23ea9851986152324a897128e4e43bd2527653c5b9233044cd2b05b9520b493732a2d4a912254d610490dc8f0b22e47382f56117e2e49197d3cc448549923051716b10b24c578b727651c9191f1862fc649a2708558799de30c2acd122e5f4a3870a462da2e2a89f62868588b9962923ec8b9331461b459859149244d70c90ef344918cb1ae30d7913722e42c6b8ef2dc3bc3bd1739d11)
(br 179
(k 9 32 0xa492d28a25c49d1d2624dc578254c9152738649262d2b091f13135c19680a0e262a89470549ce9c848c3253b39d1914323299864a4a23a2a4b50e722e5587388d11e41c6b8c142c5c8928c11724e48f8a12c22dcfb0c910b35c208cb16629c5ca5213f39c50d172be2e4648b724e2bc1b88b9c647ca99c217a2624648b92a3842a49f9ae28450c6b10b1e439cc109541c3055f0e72bc2a45e9f62e432cb30b754ced10b2be54cbe8ab23a4dcb592316e49ca18b329e3ec9d8e30b717c8f8d728c16e7087095624c8388f10a2b44a45d0b2224388510d22523c949093464488c1050946304a491d15215c498ab42c5c9173bc39c14e6495219294835ce12a24649c8b951c1c243a7e11748cb50e154c39c930951d42e411a918c92a43a91f2a6c78718872cc405071de5f8a98474ed12e126858770fe17c3bd2711d4dc2b9462bc3a8510ed2e27d85ba8e17a9d87da461de8b854c9f96e29c8b8af11e6491f0c92fc42c5b85110a24c3b8970f215c3a93b2464fca38c922e47c579c2688928fb0ab02ead68b8b720e4fc6597d28e2fc648688579927da523042d68ba921ae9d84d8931312522e89b9a21ae8b94710e2ac3bcbf1922dd0b07da5228cbe91d2ba2f4708709ae9188b91d28e4ec918ab11a2cc4a9710e22dc838c91f635c438c11521a4ed08b9ae2fca88b91f65681c45695f15648c648b742c5fa321192f43884916a24c9885d1315a4a892907f28c959070a33bc2a4b70b725424cad05d0bd464ed0bd3ec2768b8af23e4fca89292324947d9927386b923404b1)
(br 104
(k 7 23 0x1c27788897d1da514bb9567789716e48c288a98c62a69387510724c5794727e45d830bf324618fb0ef065a924fc918b728a4ec5fb2228c4a4659491da2927d94741c4fcc319222e1de498b72862bc9992d11749ca393b24630c41c2bac796e2bca99333ec9f888877b126749392d1862bea1a161de5fb061920ca8591d2da574a48ed262384a90c0a2e42c838b92923249d8ab28e2fc918c3494b1)
(br 169
(k 7 24 0x1262fe8b92528e12a3bd7d4fd1112d5fc9c9194c456c444ef14651d550aa9de49498ae61467685faf233a4387691142d830cea32384808a126224ca907992722e254ef23c2bcb70ab29c45c45d8306e14c768b717a6488ba9e1622fd43079a2e598739861863245e9f61528f92b)
(k 9 40 0x1da2dc8888925a5547992323a4a43bd4927241c9d85f0f32521cc8389488885a8af27e2b439a2e3c8948922ac2ad731114ac515891692442bd072a2c888ba6e4eca392310e22e7d85a9121de27e79a4e22e3cc9f93738424c5583b24e3cd191962dc3bc9b9290cb4fc838fb13f45c2f48ca921e65785ea5617c889ce0930b760ca39962d6778f3035b228c91d1da10b2f4739c2549620b73121142e8bd2925f42dd472464748585baba12945c51cbd33e478ed1464ac57445d293841dcad18307da865e843a16888a48be1da42d5112b0bd42d192c42c86d0e7094a22384b9943146286be89496e146549620b14a4ab1113228e85c5692f22ac9485916e768525294649c9de24645cb335c4456515e57d4912621c2a4b72fa38c598ef0a95c45e858a32292798658ea1624685a9da3122898111922e2a4911172163cc2f93b2466c456a8a1da9682c583474b0877871544bc8590b12243c8589424e49511720e2ac9b92b14e38c2dc5fd1123a17c578e114e53c599ae808b908f2464e4498fb2764448e84b89888ba226b92b20e29226e888a339c39c532a22e2778989c20fa52488a6616e9283849d9512f45989316e5b4959492ca8c8a49190d75948891d20ea789f85ea622dcb88b31527d96229c146779da6089f8889ae8f84288b9e622e7187523a32c2e82c4e12cc24d491173bc838798cb30635c8c88742c2a4708ef39c13a3e8cf8cf966588b52ca5c4162624a18ef1c65c49da2e4a8bc9c21ce9c858a521de5c8a74443048b9291c208ba22a48930fa464949624941dca92ac1c245ca9286164d68a4a5241ca895d23224a8585d1494443a88b92a24d472fc11e22e2223ed8335c2f41fd171364a4e70e719c51851d173cc39caf13f0ee5b860d1742c4fc4aa0e5885f13b47c2c86d172618254738e30e71e638c70929114888a745c6182e9f607f2544b8c647c1622a5831da43845cf32cc518d197a4acc9)))))))
(br 147
(br 136
(k 9 26 0x73839c6795124a67c9da925a4ae943051a526b92b23e2864fd071925f4b11435842c473aa61234fd3704f88f2c4949de21641c358b507629c8f9171de144469720b93bce30648599ce29ce316a3b4c893f216192948cb1621ce4f8d119e2164fd071431c238d611231434fd3711f13e5c8ef071b222527790b2ac2acd72fc3bca3344710711a443a6e1de55877a3e48c739171370711a57d1495841a43c9e613a5b82e90a0ae9e64e8a310a7083c8a209d1e49104e9222c8519491a20d11e4e116ebc8588970a320c3685893a1de3cce10d121c1e48513b1642ccbd0bd29d290911da45c9495a1491c23c8ad0911a4948b738c38c5f879956344a1853a2e4a4c904290e2c4559071ad16a4887110b0913cc9f0912cc47c7794619e10e5389f1dec88538798d620cc282bc9f91f2ca1adad1643bc711664cc8d0850ef14e798718fe4cc8f8a89562c429ca31232cd9f1552921ac2d51f2865684385fc8750c3f8771561ac7793716628d832e4db079036ccc9173847903e8e25893a2f45a855a920f236cd10aa9e636c5585896a53c27d0711a1643684f942584ad86d9ae2b450cbd28e2a6688798b13bc50d3b4a4162778d12be254b995b2a62842dce703caa29588f1964ec9191f4dc2aa4e8a138c13a3bc558f309538c6b9071361c6664bd5247097d16e608778919e608d29c5684393a6742c49f1466d84398220e3bcd12e521)
(br 146
(k 9 26 0x2425489db1244c6d85919e24428e1147d87d16a12d212622dd412321d4b288c9ce42c2e89d8793445f439c2f5194ec5488f33c908792ba4c49693d2d24fca496513e156594db1962824e9e613b36d37055a628589095345c4c4242be8f22e86088c93a2a48596e2425c845cdb344b1199199122c488b8c12f4a398d2ca17a234a9058a92ae8a4a7617e41cd107516628453cd1141234b289f2e44f4504db1522c57d0db25632d3714117289867a3227a45ca09ce648c48514db2ca4f4f314615685855ac212151c8f0e728e9d8bc8ba17a35c8f88f9b65b89d8ab32433ca897216e2e44b4ab44c182859512a69b85788f166234778972264f4488b51823245f8e70ba71890961172514d0844b3239c64a2e21639c7188d1b61e65c851889166234579651226484497a2c41b47d0799de1628993b19635cbc8b71ce38cb28c94641f4b5504e103c8c90ca275530b11565f454d2145c59464a8e2629b8e31214ec4845ed892a43446d9720d157c9d879aa639c718ef1431e6276908c4a8a152718cb172305170249892ac2c5191723247da8ea48172898c94fc5f8a3145344274db0913bc9086491a2b43e86884ea92114778bd182244b1504ed)
(br 131
(k 8 27 0x5c85c8c11b6214aa9da1a4bc88d11226e5e93f28aa08514d14ec344ef1432f63ec9593f30a5b4b293b27a554b4a3a2a4214504c113719636cc4992515490aeb167987695a282b088e93b4044047788711a214678af3222743c97927a584508b123a5445e53f17257c5492b1b6be86082ea3a344548b90f30ea6d88eb1e137474b70895144789d4841726d85e8f335217cb38ab15e908ef1462fc3a93a2ac578a70a20e4998b51963ec8e8a914623cd10db33c12410a6d9522bc9f94933227ed886897a1a2188510d22d4ed04f87d36c7d90b1ae32c798cf0a22dd510ed1e436c769412b45042acd122459c9f8ef2842f48d05ea862d4509330f21a2518f312c44c3c8db1da1425e8891e62e86d8a1868ace524908bf10e2acad828cdb16e5acafa7609736cd707f2f4478af6241f4468790c66791d27e16a2acf316b28277885a9e4cc568fb2c43447d8bf08512e6d868a921e4248b132529)
(br 121
(k 9 30 0x55962ae9822d4509011c29e9190c629e5ac9e9173bc3847914527c504650bd2a2b286590e3525485a5172925ad910ef292518649660bd4f450945182b0860a3a23a22e649721823249e91d4fc45c538ef2744fc1751717217c8f88715e246a49191525942f53b1de7187797316e584a79431615f55314927e2745c8a115a54c4296114e164368ef19e948524558b911928c5b91712a3258319e21c9f9293b41525e83e83e9de5ec298ed1524b5191662e42f4cf2d21de9485a99617a648fb44c0bd13d45d8938445d292925e4998fb09d504438ab0ea25445c3e96217a8e85785497ad8832c711de27c55979292384b505e9c22c5190711c21d44688715e6744f8853b42a45e95a10a2e83bc9d0a912e558e30ab2f41c89f0ba15e91854a2e1c63c8fb0a93b427c58a921c68e98217a38ca89453325243a97913a16e948ef232b085e88f16a4fc8f94513a32d010349c65088e9412262d4a29792025248c99e19e384b94841564f88911a214b084697213e4a8ad14621c2624f8be0fa3b88e96648c2344a8bd38c2345494e1624745e92215a4b890919262504b18912ba4fc918a312e17a2c2558b5162778aa9313b4578b1a6623e3125ca7a1de3b5430a71564c45991f27c2d4b08772862cc5c91f27a3b5130bd1622e9c214e38cc91290bd25c588ab15a1623b8870e329c5c8b70e34fc9195f45cdb)
(br 161
(k 8 25 0x5b8cf86ba7e5ac7685bb0659c4fcaf0d62b43f8a49293122bd2309b3244fc9707f21c5ca2e3440960875fc8f0fe35e91a2e29e4a853d17475232824dc5c89113a26cd194911a2f44b8c61171c657aee2524757b25612145d3f0ad51cfb045c8738c678609da344bf09f84ba52224438af2922cc25cbf0af2e517122324db08b8632dca28c119223a9b8bd11e54c9d8e117210c598bf19e4f89194616e344449191222745c94f17e1d45e8a120213a5fce10e14fc478c1192252658b31468989d825cb713e33ce147c13e8b851ca0a666797706097ea988ba562662b8e309d0ae514b08850e12e459cd11c62d4344bd0a32a4a391736cef)
(k 9 31 0x5245188702924face2529f9330b135d0b25628c9d89f9ce1ce2f8538d11fc344fb15e3b4a89c2174568b51a24ac768b117a15ca78a70fe2bc478fb484cb2a62e448cc48af2ca54cb18fb3065fc4a8ad146474949c61465589e88ea423ec4a8891da2c424665a164ec958919ce10ec1845d615fc485531465b870937252648719530a64ec9189e9292a659ca393b246b186492a2c49689d0c908339c1567d97a0c94ac53a6654c4844d86b12e1dc5788f38c9d8719190ee2c45c9792767088b8e73b448c5795325651c9d95f21cc1073a465acaf91d16222e7d96622e16e909a209d9ce38ca08a096629cc10ee344b388f25248c5f07f0bd3ecb08d142c182858e735c3b48b8609ce123304a89692f21dc5c91911a4a48e8b516642c7d90e5682cc3fa163b49192123a3842f92910e2464ecad9632561fcbf9c622e578a296216e6b8a78fb2664ec4a8bd22e4dc719ce6587690b2565dc5696b16648c478bd1c24eca984399638c739461362524b44ed172a258c688531464dcb085711e246538b715e6593eab8958579c642c689b61960b09b63447d1da17ca78c106a1a28588f2022843044f94711e4049e90b2a442ccb0cb3ec36d190af32495885a7e5ba261da384648671312c42a55315728c5c87191e24639c488750ba29ca090b2ac31855c708b916a2c5231dc5687395351c2c4b30e71da4cc318b15fc38d1327e3446b8db2fc4a45cc525892564cc9b84790a13e709011a22b4cb10b2aca982dc4a8ad14285ac24646d9131726787189f2568f845c571492ac68844ced27c2f56b2321da958630a0a8e3b4cc979384ef))))))
(br 153
(br 96
(k 9 36 0x27a4f8fb12e8f9451da3241c2539572f44c56118b5b42428f88f9525588f8709723b4649395fcb9879a9e23e4e4929732ae5846194f2a69184e89522e3b4648c324a58453a7e59c4188f26e0a917a8b9c6222a188b8ac93e162d48a72ce13eab92509f44445cab08885d24665c539e6bc89527228638cc90ab4dcbf0bd15919229c3b8bd2ae2bc25ce33ccbc8b926e5b4b388f2723ec9b1212b22fca78934640f35b4bf232a48648bf2cc45d4707197e5cc9196d2ae59ca394f1662a48c85f0fe2bc9b88f1f6658619474ac2fc1a44999617f32c9f2a62cc558c31464ac7da161c689812a88afa484a493908f2a4b084f9174dc3b45497222e558a09491e66488584e93661a0e10a12b15957c9507f23e5e9210952a42f4890a912a45c3593d17e4283f8a91f44dc5f9491d42fca98ed24c730ac9622568593a1532c49583597a18c3b8a9a3e51c49890a726551915726e274c311f09f23a3f84e9522be8b8931393b43b45f0fb2bc2a44f97e24225654ada13e889561525f41127d94154c47d4526e494838ed0a09623a8c32f24e46502f5234642e92523a444349c616213e216928e62742fd1127215c7185895224c8e96611927471891a4a2aaa285ea6e24acc84faf22ac45d3109f47c4ad391210ab47c6594f1462fc4849f2727981dc85444e139c42c222839f66885883cd19292a39391416b45cc0724e88f2c55904b04b26e588b30b23449c8ea2824dc5d045c831ce1a43198356420d6b2ce1c6b98acabe25c505372262c44782ea162164dd472f42c45c8c312a23c3847517a5cc398329ce2722e8708b14dc28e7093a0391c22e55917e25cf327c5649894924213e518a90a92f4739370b945c55451aa62a65f8a084eab2514489622829c9da778282589212fa5e8499373842165892b23e24d190bd28a5844e8a31c261873a722728e85ea225e4d7)
(br 159
(k 9 33 0x12133c50d7d33c9ea6e2764b94742c524d70cf5e4525910bf504a986d9725cd1102f50b444c3067a164f8a71111722c4648a12bc4856d05c93d2b224c5796513e2549b947122235112da29ca98c93ec564cb86b9473ec45cdb48c3b4a904846b99e1f69b8af4445494514e36d2b14347c4a4e30af9293ec8fa4a058ab22be574c91228896d17a224a488895a404718a928a7384f88b9ce2a4719673844a42be56a867789da261f62d44e8ad1225843b8b912a2a43bcd12264f49089ea2216727a7d9361226b8c195950c564688949ae3256b0aca524448990b172324c30649ce9d90141c262588acac25e474d4915f1293eca9a222a48b95b11147c2f54512222451c88972404564e115f07747cbf88f92e51cad8e730c3b47d8a92467188889d2524b4dd8911524047da0e1534f4e2861a8a33c949251526482be4b9de51c8f857a2e6d8839170d63bc648a92a639c5e8db14523ca792360c38c5c92133a5148087512a2449189d1592c42e8a495a4a41b65c8e15045542c59d15a5a8a199e2529285ca2208a254549922865849299357c51c839170fa2d4808b10b92444a8c924cbf3cc2ba9293b24642d190e62cccf0d251c8e93b126224958a922e27cb989724629c578589ae2ce7d8650bf404b686b9c210a67456911246404799ce1434dd2110b2862c47096156439d190cf44c1ccaca0e0a94848c8ed15e33c478d10ea2b424c2f49b0712a4579620e66486b0d12fc49448c8f27c194548a39433ecf34a42fc3852127a444a49132823444a8ac9da1da388a49224642350111213b44439d192524946882d952384b127411a798485172464f9432ce5fc9e8952322bc9591338ccb)
(br 150
(k 8 20 0x1a29289334e1012a4f30db244b59430ba22450894a2619e65877a7a28638c950d723e4dca38e709d41c678929225884dd171de1a242c8ba0e2e47188392929eb08548c917240458a922cc9588f9b610b2d657ca392b1b638d6723e3cc9ea8626e48c9da4a338958648b145c688db0e254c5855f23228254c619de28e52491a4a578798798d14a445ccb2026c4718a19922ac27cb947413e9b86d86b9de4aca3a860ed0ea94a0e20ec58389292c4117324cb38ca9894885192464809493cc1626d95911e2546b86d9da41c649521de1e64f94311e33c6b8d21e646470895a1636cab1ad3224ecb4844ced464bc9311a292aae0b34a4488a115247447501156464ad)
(br 177
(br 87
(k 8 31 0xe722e27c618a38bd22e678ab2a62e650cfb0cf56445d970e72fc6d8a383a9b6af8a9a3e2da9191315f2a69286891d22e778e108538c4952154c8b96515951c3856124653ca08aca22644bc854a72242c2844a7a1644a85f9221c23bc5894240494824d21152494b90ef17e3ed831173244e45e8b11863254909b33c51c38d4319757c948cf24a29cbf9231566d9e62b247c484e73222cc6d92325250c9b8d72ce4ac89a320cf3ec799961da24a3b48d1ce244809110b933c2e84694230cad)
(br 51
(k 8 32 0x15f30c679072764749495b292214808a9222ac94f15648c48d1f16611156483a2e20e6488f94e166658b98ab196b393711119247cfb13b09545ce3058a5645c8f8ef28a22e42895a7238c9b9ce19122e254b12724644490115222ebf93709557c8f8fb15f3bcd713921623e53c9b8e74445893b1415248085ea4622264a7a17241cb392323e19e7d867956162618a726e45cd1094a0e42cab95f23e23c9b8fb1c62cc55a261a2504708b120247457c6897238c9b8d71ce4f42e867a2620e6493b1562cc8f9232fc1193bcaba1628e798b91a23243cce12726649591d2764a457d171431ae888779c61de17e8598f256b38889134dc2cd2315721635ca310b39cdb)
(br 60
(k 9 21 0xcf2e44e96117a38c4787120e2c44a45395a28e41ced11736c658709a21a26484689f2be39c32ce119e19e4d84f8be0e285a221963cc6d8e39de1c661a4a0ca0ca5f90b1ae36c8b8948e217a568138b0a2e252678c331e2fc688b31b64dc8f15f39c23d1f15910723cb09de19e41c518ad0c630c708db24a5c847d251473cc5391722239c61aa60bd3cc649252262b46d8cb17e718fe18628c92834929202569110798d28f83f99214e2742e4c314442847cb11c4178778be32c30c8584b1c632c898fb23e47873a9e21632c838c31de3ccd48688779e64d93b0b117c23d43069384cf10b0e31fc779252b22a638c918fb3cca7845cef47c658d70cf1de4785ca3219ea18a18c356c750b12fccf1de32c3e84b97a5cc2d92326e3ec768d70ef29c4a8b31520fe3bc898f319e6d83f9ce0e61dcbf2342fc5cd070853bca994710744441c8f23e22e718839961de9b9130f336c1429c911232254ad87f39c13aaf93724656c7193b22247d2527d57)
(br 42
(k 9 27 0x2325e8e124a26288848a921725a4708493b44186757d2241c48c97e0cb1a4a1a3a222648c89674a441cb38a11562f4648b09c240513125564162889531b62b49b93d2ce45c5acab22616636c77a4a2ce45c8994f23ab0b3222234409288962234488a1262292808ef0b946450cb091123e45ce10ef1b645cf3192c08a98ef12944c959591862ac8b96b0b936c45cf3047a2e8885c8d14f4850b115a38cbc94925212a164bc9422241b6b48e1674575610a3244598b09de23e41cd111f464444c90c91e6444588ad1665c847877a2641c7d8779e647c59a4a1c2344648e31e62fccb25c9c868888a9256450889232474648858bd1e6558648912343445c8f33bc584af9194c436c47a022163452905b549192888b317a252b099d143494658af8f34c4568a11172e444468b0a3bc50cb395f1de9c8a48db1ce32426cb1404162778e723e8c86224a444658f338439c444cf19247c8386da2e1c2778779721c2324bf0478ea216559a21de898daab8b93bc8b9231ce404888711262ac17249498901234db0a127c284d10fa1a2324950b9674384249121a22545d1993cc1e6cc9963224f4b09492261a48c99d2f41728895720e092c28cb2da4f47091d262554a29251994a44485e8db2922fc598ef12aac9192c41245088917256808a42992384468b12325841ac6d8a32e445ce311167438c891422524ac27d112325dc8594723e28e68a4a1de1425e95ac08688752b26443e8e12c22548c8591920e242854d110d24f4898b31594ac77942194324e30c897ace8509121922c4b90b11a236c77949494464599111c64ac808b91de56ad220249488949172344344e11962248e8838ef1b6385791410d28c92223a1de799531f61669191f12b41c245490fb20e3bcd14e47f)
(k 8 21 0xb90b14847992e679190cf39c254a11c614261858a0212a6b8a0912244444a196612e4441628ba866d8798db19e28ce10bf19e2cccb0fb21645c33d0711247c42ce134435c2fcb1156404688db23e2b43cce12a40bf4848c9651964c4859522525c8859a21a2a090107724a36c548f313e5888c8b12448f84f8cf38442c658d112236d1173c49438442ced1462b473b6e24c565072a677ac24949e9412ce6a4bc9492a62524056d0b1252c084d9252444450b1122525c895a32232778659c22b2c28b09112524941c8913442fc5646795f45c7d94f1ae4948991f129071445070f33bc2228f8d71de33ce148557)))))
(br 87
(br 204
(k 8 27 0xe12825244dd431de53cbf8d711732c3bce71f659c898aa94f14f2b29093d28252455a0e2221e6a19532d6af841c6d90a5c8a08e158447c3cd170f341ca908d282444ad0f3494584b096b2341d49b17a5f5111425fcaa857c751aea194f16132c8985097d12a2f5070b13bc41ca916d2be20ea1ace26e54c77b3a142444ad1592227189493119648caa8b12ce53ce112328692b1a1ce3bd1906d99206b1e68b8ef1da1b67197222ea486497a1748086491259c38525117344898b08d132c4a8929421c53245e8ab1ce8389e94333a224989552923bc7096222256b021e623ea98db1ae5fca18e32aa53c7d84694352445d071662e650d2b13159c54c9b0713bc1f6839a24643bd251830f330c7694119e14ca18d726e59c6892538441c95a2622e3cc6892b24665b2611e494a19191c22a45f8db1c61ce77888a3e48ca496715a1ce958cb0f32da4450718344d39)
(br 222
(k 8 26 0xdb2e5112422da36ca19624c42fa589de4048c8e10ef284658778db3443cc9c879afa5e89085ea222fc55876a264f5070768b211a9090117a4646195a0ef4a44ad392a6224d697915a262b386da92262444c916160c33c6da26292808a115f13620e778889b668888850b0a4044493a1728c8b6a7a1b670811a299721d4db1de27c790a245c6b8e71862ac8e8ed029292588598ba32c5e89c91d3448089293922428e3c9c21968ca42c08888c09121e4951670db30aa1858901254c88a3936162494ef11157c325191192724a4838ef292254bd095b0a286a48a49de46436cc9022b0aaf8554ef286324bd04c5253d0ef1864ad130db1553bc918ab2be68871917385930488489b6254234ad0f328445cc58fb12a2747197d16461a2222450c5c8db5045b4a099220e45c6da521b63b4619de2c25e84fa0217e7088891724a41cd112303567448d2512325288888abe384659621473cc484ab46557)
(k 9 25 0x141143404948c91e654c3cd1924a2527787d8ef4c43bc8396211350c8b84f9de6888f85fa8664479846a463ec95a2222e59d5f12511f22e799c220e45c9b8e3256659c639c7995f1112f48c889202384688ef20e2221e664ab2192658a10db1de3448b99d3622f4aa8cb07a588889852a61b6b692b0b92cc61525232256658d11c217a778949110cf345070b1284310c90fb2e4689010e238cb385ca4a172779191613845645994232c6d0b9292404ad0ef0d136c4a4ed44c2c49505ca2235c298890a11869485c95a1b6344ef1613b4288e11072f44a8cb20227a494b10b9465210659e61e66d8e113738c4c4e71392f43cc2f5073bc4042f4ed2322e4ad0852c24dc9ca3a54b1a15345c6d8e719e51c9596126e2469295f22617a7d88f0e716145ca09490e34dc2348f0d623e7d8cf13651d110fb2226b82fcf32825ccef0cf1863cc3bce717e3ec9b89b41c33c3bcf318626c9b9470c320c4fa8616712c2e91908d39c618cf14256aae44455a0e4dc6b93d17e1de738a38c92a4b595f1b610739c6b8db0bf2bea18a1a6e1ceb5a2e156898b699654c7191f12920e929191213848e89085f9293bc324ab17a1da7193d1b62a653d5f0ef1cea49e619e4ac6b8ab2a647c73865952474fb0ed1e6524988cf17a30c80890a824648885d2b569)))
(br 78
(k 9 30 0x44581284b3524388690b26b4aa95d27a504719790a4a52339651211dc1865c9b6694a2b6e1112e47912228a19d310ed18b2fa594b10b28c8515490ce4a8949120ce8081b9192427082c52128a1c42344d9114a48c8891421624a8db17940432ce11070f33b4ef25c29ea19071253bc6041e46722e5850b12938428d7910b19e26c70996224d11792523b46889b0db1a2778524d142c584ae9c2252594a09112da44c9d901136384bcb520963b8618ef0cb3844a50b2026159d12b2926b8859492ac4a4469120b1524558ed25412a768e12522ad1955c5ac6794332e30c38d371361da77894a4a1e64dd4f2ce23e1de7094e24a6b8344cf1c629c7389b93e659130771de42c768d141c33a5c8ed0b9564af8858d22a42e4e11124649486d8ed3bc4a52505c93e13723cb110624c3b8cf1ce2b24a8ab0b92342c4a91431e630ca114e35c32d190a94044a4890a9222344b09c2bd8989192022e4688e15145545f8cf0ef5844a92b2923442fd7f146146a18a48e73b46b8888859a2838469961c28087388b91a588b39371a217c3b89b1de39c988a11ae32c808950f2388498db1112e4ad11246441c36d110b132c798d70b16048c8799c22b5291371a23bc8fa4a0fb3e1072c45395922e13641c45c5599e8891f1ce15a7789895235c39c768db2922b5550d148c1e561068a522623495923e1654111222e33cb9143464524aca021422c4549291de46833c73996444e111717736ca79e6338254cf1de1ce4982fcb92524684b15638445cc31ae2cc53ccb12140427c890ef1f668823d1717e30c738d7226494db25d99)
(k 9 30 0xe723e3987115a6dcbf9112ce2fc27c232c22ce5c873b2e17f3cd171f622e2d65fcad8e67185fa862bebb85f99617c45c9c85f33c8989b11117e2c4659ae25235c8f0d7125272778fb0e147c6586d8950fa73894afe14680877ac245d370bf1ce2fa778b3aaa2e4554fb0a1a22b9a0e2221728b885a8a48c738919622fc6d8689de1941da5942c5175149c9113842fc589ae22e8e88e91124a8f8494e11924049e8cb2224e48f85f9ce3ec83a6e09527c5e87997e29c8b8c311e26c8c8799de7191302ea221e66d95f29e6742fcac9191c2778acb2a14641d670ef29292877a721c22c4548ca9b6958468851121487790744d2919c4448b9252aa4f42f91f11e2fc28c8d1b652414c5e99222e448d70bd1de839450ca46428c4447090745c778b32e442c7192a1113248e8934042fc5e8e112a6585e8c934428c739071de092798e12322345c8652c416b4a4b122238c5c95a4b82a44f8b34a442c918ca44c778c31b625253cf323e0d720e88a2e2461ce0e2588a11922a5290ca3cc8f94626e39cae8db22e1262f45f86522e3cc6d97d1ce3891328a47d5f1111e6b0842cbd24629c5f8c31ae26e8b89092a222b081dd0b22e6886796636c8f8589de4787d91325236c7391f22e5651d0e723e3cc3bc8f0ae2fc67861a2e11eb0aa614619e8396124a3846d9172e423c2cd111725683cc4b14626c2f8ad11e59c47d4f08d2fc6591338c7f)))))))
(br 159
(br 144
(br 96
(k 8 29 0xf357d5b17e2ae91873af21f6579252b27d9c91064f4c296d2a25e44ba8632c3b5490e74ec48d2b0f32dc1e657a3e0fb45d8b0a99da89845ca49621a488a0e23e41c8895323c5f4bc9ae292564bc97d15e2dc898d711e41d611111732866652b2f21e6a09de11e9c91d0a49513ec3ece70e72a4be89196e47c4acef2269b8a08bd24a23c77a321f61de7087523a4946893b2e41ce5e8a911e2dc39d1d12e1ce9592522617a768fb1661e639d1f1de2fce3)
(br 60
(k 8 29 0x15c4688517e2b23893d17236c1c4d12f21864da224945f4a90cf4acb6888aa24e45651f2320cf17e8888895a24cac88f3bc52456a3a4ec3bd130fb25627c30d5917e10a0b550cb91a21c4b192536c36d47226838779c61112c46d96b2464f4bc99d17a4c49c93b2925147196d2322a4809ce155214bc87f23235ca29372764a48e9c52462528b91338422e4f8419ce41c808d12263eccb1172fa11a5c858a4a1727d82e51730c22e5e93d2f251c5889d17224c9484f936508bc959544564ed0a11629188395f39c4750111128a4a4928e33843b47091d44c2e48e9291c23b4ef19e2a69d82e51147cf3)
(br 78
(k 8 26 0xf32e4c30b93ec30c9b0fb1c4198b312a5048987997e32c5483bcc32dc718d74444793b23e48c898f32821c45699d0c31d48b87d16a5c46b9b60fb444948298e207a1b6348391f43283b96a222a488d1490fb2a5252c416a6d8cf1861648885387d45c511594040db50c588c3444a093b22621c3bc9b34407d4a57d16a29c618950ee5e432a5896d29e45c538a9564438850a9234a48588ea404929ce4641c49291208936c738cf0ee35c4f51108932c8c85b9522d43bcd11627082a5172463bc9487115f3cc6185696239c889411a20d26588b96e3623cd590ad26e3bd130ef46444479917384ed)
(br 87
(k 7 22 0x569da53c50d170db29c738ef12935c234cb2a42e5411174443cc928cb3ec384970db1c21887192a30c2151904fa72234b08b915233c22e61a5250854a021422a45c8bd3441c438cf314e4442e4a11291745b8930db23c164c32321c6448479ae23a5048895a1864a8b88e10a949471941252444bd0e132c80828511226494659173446d11117a0d14a46b9424045ca0e117246b8959252524b1)
(br 33
(k 8 25 0x1251073cc53870a3e26e5cc8d1a21da3ccfb07687111eb894908711eaca2e0e145c5e8fb256988949253bc27a8b92a1233cc41cbf12a3447d8cb1ae3bd610ed129474ad0919171865b8cf09c952474f31a21a245c108491f63a9190694044e4cb08f2e42dce10e10f32a468a4a0b9385410bd0bd2a4738db0f32fc3e8b314e4e4688cb3b430c6892a11220c4a8870d123c719490b20e428901282494658711c22e85e90111d2a4ad1b454c284948b930c388d719636c4f8bd1292b470a2225c23c23cf30a927c49834a0e2546784e4bd0e227c9b89325233ca109c94261892a3232ca086d9a21535c50112e45c6d8fb12620cc58cb25648c8e8a16c42b9070fa22e41c798fb6744948caa60d4a496216e41cd88cb12e1c43bc9c8d221ca49251c22e8398499b611e1cca11de30c6889724a464808cb58454c67941186174ad02b9420a11a44a8e61440e4d12a23847794915a888348ad2e4b5)
(k 9 34 0x1173cc45d2525624a8f94f1a229c658389f624a6b87d9ce0e24a5070e71251f4689071f63b45e87da529c8929290e2778688839624a83592328e44c5f8d719641c77ac2053a4a8b90723e3bc3b4f31f62a6498468525684786d97e262708708b247c475070e239c3b87d23235c4d8fb1262243a94118611a4747983928208a4388912626c7d97225c30ca10ef0ed2844ed171ae3ed11046952598318b9166678548678b21c4109410a2224708872321a46d93e11136c9d9230ba54c768b713e2a4839a20a71f6548738d2174679192823b4598d132c1c4548ad1591748e9191124a82ea02429e623cbc8b30ee3bc6b8831b621c838a70e1494678c313b09897a5b85b9c60e292a72174498348949e6494499620822c5490a91072c45e9291c61485892e2868c838854a3a6583b4a92a633c619992f25045e9491c625c8c96110a4a86d8712b41a41a47314e25ce084d3225e4209610a22b442a221862f43485e8e217aa281ccc35e4498b112e17a948cf03923ca10ed09f384590bd162465010b716241c6d8a93442a42c89f11e4944b9110e2284b906910e24a41c8e9624496a077a523b4a12220db30c8993b2463ec4f9721713bc469552f2504ac86511e47c73913276144a99111b6464b70d7139234891112523886796610a2d45c9a20d111e368491c25e8444a99234e42c8ed1f635c738692322f44492a1422f44a8bf2922525045fa721728c9c604fa522241a86189214c478b912958492942142388512821a4234e1246174564b097a1728885e9661725f8db12a7986899623a568ac9392c2345011252c431))))))
(br 171
(br 137
(k 7 23 0xbd5043bd6114f4e44e97d28a1e61e6a09721592a44ea76282588ad5147793d1724e44189517a27c6191f3043bc62d1f2bc958a08b947430d370bf32c4e479a0e16e4e423cbf1da4749b8ad19641c5896a1b616aac8e340457c2f4ef24a4ec648cb18248cd10ef26e2dca8a161de2f4af943272324659370e348c9d88746421cfb)
(br 109
(k 8 37 0x494bc8b912a33c9e9311222a4a89012aaa191d1432b49696b2ce5cc08c438b34ac23caf13e256538a1a3e2fca0820cef54c4449497325659ca9a461869b84dd0b13e3981c5111921924a45490a7382a5232c223ca1a721862344a517262524ac9412da544958e71de244809c61371de38d2927a3848b9432aa1c6988ac8a939c48d790e740451471a3e252c0838d2954447d392dc4a4a3963246504b088f2026b8cb9394ec0fe8f894a2e38c2fd630af1cc2fced32e2fabf87196e15e2989499e3bc9d9e607d26e5e4538ad0764388f31614c3bc7316126e39cb994130caa88d20226e11e94a721626b93d1614b450d6714347c9d8bca4a0754a420cb90b92c4548910b95141fcbd0733246b8b1a762aa9b9014ad07)
(k 9 35 0x39cc11923ecb187397a38c4796117250c1965849d0f33245c85d16a20e618798ee216c586597a3ec4a8a1aa618241d451312724a47089f2762548591e262404a09392a250c8c89f3622bc9488d079584e310717f3042b91128638c5ca56ac84a9492be4b4ae945316464a0a161a44688717a4e55910b3cc488c91da1968b95305ca227d84395a1ce9299e1721963ece74dc45c6593911a21c6188599e5b82525250b33cd1094a464647094316e4ec7d9ae0f34a4444fb1c64ec5b8d724a4ac8c9371ac17930cc10e13cc4392515a41cc587da221f66793723a35d1f0839111112f4a993123e5048c84a92b3055909560c9b8e33bc5545b51f2fa5246b8799de2928593920e2229b86197d216958aca8a23e3bcbe84391711e6787999222e358a92e42fa17517202524e34f44dc2165b868a0e48c8b88d2da948919671e44888393a3ec3ecb91293cc3cc91952306988948ef2163cca88c328247cc58fb0ef3445c90764439ce10a922e808648ef2ca27ca889517a2d49887926e4a5111231e662c9ba9226ea9888a7a292254a9888a525145482a99232d590a49531a4988090320a41c8950ed4dc2f4a920209f54c9b8a932440454877a625f4a89412223e8a39492221c2474918ef20257c8397d222525591923c87d8e715252464912292489820674a429917112244609011f654cb38b317256842c4b19e1dc5c9532861ce6591f464b10609c65447095f28e23c568514948e316a9183ea62544f3054a523cc8704f85691a919961c645d3b2ce0f360d5b27a12345ccd91d2be2c5433160a94a4b295528257ca388f31613e9d94541c2347192a11e4c4a18e72e6a98719171524747704d93e9b83cd5924620c9c98b26e464838719928f8799191724dca191f1da494cf054a466b8949de344bf)))
(br 162
(k 8 28 0xcb0b8996595172b22b250d2328e2621c691ac22d6a089194135c5c85f9594a4344a09f628239c45cbf2a2404555311175845650b0b54f4504fb12333cf307197ece8769292b41993847997d15a919296440e742cb0996b38678919e62e4688c928239cdb0e11722c4ef0cf1c636c73a322624a4709911372fca8879a8259cac9472c246477afe14348d130899e69d8ac894a861ae9199d2fe51c9d9131f6958809412da3bc508369c22e4689193162c51f0e715a2545f8f314e45c3b8fb1da5e42fcb9152564488d10ed2148f85898244cb093727a8382e54148caf8e71525c4c8a5228648ce30b74ecae894af224448ca10db58456d370b1304504bda0e20e688ef15d4ac5e4afaa22822e51f0e723e1527197326e50c77a6210758c8face2867d8114689923049d95f17a58457cb9152898778919ce4a5191514f525)
(br 189
(br 90
(k 8 23 0x4f96e41cfb2162525490e10a618cf1262842dc95034a6e898bf1295642f4cb0659c680870861a463eca393b1964048390b252478709da4d89716e524b894114224c488951de2a441c8f1254c4809592c445c5f8db1de2b28f8cf1ce42c7daa616e4047087127436c348970ee2cc3190b1a224c678ef2e48c8b98bd07339ca389d22e4a44b8a8a0e2544a4b10fb5242c5013cc30c4e847d5920e48c9599923a3c9012e224441d490490d2545370a48f26889b8e720e4ec798914e42f44b8f321624c4f89d0211e44283c9420e42885f9c2142738ed0d25c41e46d8da2cd2907f17e1dc778a49b62cc384d12e51112917210e2e5111c64042e88914230cad)
(br 63
(k 8 27 0xf345caf94916656c5388b95f2fc928db2ce5cc4a4e70cf17e39c5ba461e66086d8679f65cc4b98b29221cb3a8619e8c85b8e747c6b89488f3bc4a4859114745844a4e712a32c6b8b31a262c77a722be3ec678c310a2dc85a560bd0cb27c2c88916e1b4428a92f25b49c8ed10b0e66896109f1b62fc5b86d10a162738891daa88a715a1a250a524f48fa0e08754c8391f23a8987d85ba2e5fc6591f2864ac8e8ef13d42c898b991341d370ef10e2cca988f12648ca18ad22e2fc1a27d90b33c6186da4a304899721da16e3985f07526c4acc31722cc26c6193e14c25c8f14e1e67791311d39a9b85052359c2a4778b32fc1da5f95a32ce3)
(br 45
(k 8 24 0x5648088b9c2444a09390ed2fcf31b61b68599b2e630c918799f633c9c867a261b673aa619647c23d134642a425436ca94c4899230da0ed2a4738b12263048f9c21c250d2d09313e36c4690119e3cc591a223ebc854a4a21647d191124e832d594ac61c8ba3a1e6a485ad6141c42c39d1122e32c4f4fb09744c3bc5f91f22e44c9c839a3a464c106da463bc8596e27283a6e24617a50c649673ec445071e6464708a915a20e5386596e1ac1947999d2464949b8a715a2dcc19862cc41c589de15141c9c8bd19e20e8892311142c41cef0c32b4a98b336c2c45690b152292798bf2ce2a2839191c273a521865f4aa88f2325cc5f84fa8656ca993b28219e8f92322620e928ac8cf3ec494b3182252494a48631c2504aa9771f608a8f90b2461863b8b9a8e2cc779e61473cc778fb15a5497213b0e64f4a491e09cb389b1f64dc3a87725639c2a45f16615c77826d171f64dc7397a0be6191317e18ce3)
(k 9 32 0x958fb1b6224768a90a92e4928659a20fa8f86891f2265f8a98cb39c3ec768d141c3cc5c81b1824c4889253241f6649431a2be85c8738fa8c8649012228b86593d1b6538839112264749591f24a4ec584bb9e65f47d8d714c3bc5f9131b67181e4509f657c779412aa8890714e1c260c9186530c19e2f511174448851072a48c9011921924aab2222324b594123a62c708cf16660ca991f2761f65c8d603ca5238559316674b59ce139254b724a35c274cb1252169b85b8344ef1ae2cd110d13ec659430d149441cb91232923ec599e638a564da96d1525c5611111f64e4d88d11de4941cd1d32a5ea7a1921e4e31412b447c9197f2c263caf89713a3b49d8b09e62e45e52519641c56868a024651311f1ae2dc6189714e2543849d08f344488ad12546480868917444648929ce28639d2907993a51c2f91d1ae27c5b8ad2264ec538e741c4a4888ad28248c8c9672622cc5b91342cdb12913e35c858e7292564988c92322b2658a70c941c4b9410ea1e6384948971c64643cc7910a1c6549723bc2a4b314726c2a4950799724e879a0210745c649a210e27c5d0d133c498ad2fc6d))))
(br 90
(br 207
(k 8 23 0xcf584a94947790b1ce44ca0876a724f4b70f22a24e50715a2a25089116115242c489250fb1c48c9720a94a45090a09d12a5891932c162389412aa38cb09172264f44a8b32a23bc8f89117a162509e625232c5b8f3332564d88ba1e64dc564e32c24650110b2721254a49ca0e3bca496110a5e44e8b934450c718db1ae25cb98a72b64ec8c8ef04b9e6898719592be62c779ce2a68f89193913e3b47791908f47c8995b4dc23ccf12322645c6797216e4e92b2167085f85f85ea525c42c4692b662c9591f5648e85887936c1e494af23326887d91f20e2fd3912b2163ec918c30d2285370f320e8089c9222521626889125636cac8631de404c593b27aa4842c2449f2fc42ccf28e2843b8a714147c4d8ef12e19e9e8c31732b657d370cf3ecb90db1592e44789126e4f4988ef58511)
(k 9 31 0x36c619c222e13a27c619723324a44e9492fc60445ce13445e45d1491f42e47144417525196186474ad1311c21a2a49221c2b38a492a27a2e4a11491a2808b71122f40f29297d2da5ac42d4927a58892a261c228292a321e639c678c313d3bc5e8a08d144c1c4429251e620c318b71de51c618bd36c2e4708d1226598444d1254444ad09522411e709111724a4a10e14642f488a029c8e3152274479652b2cc917142144d28912921c4448cb0a9404688928ed2e42e4ad20e42c3445c89b9c2245112761a22a444afa1e6504859650e22b4659072920d25f5111a24641c27197a131495370bd40444aba27244c6d9591e638d1d02f5995c4a08219813848892d34a5842ea522222223cc8585ba4a948911c2404ce9192c42dc2dce11de3cc678549221a24f89514224c282b092923c344590a130c0d65495d1de24c50895122524ce9622223bc5b829142564708ad2c24e873a022021a48910b4643b42444e9b62b48c86da1629c9b8fb09f30c3b8b31a226e779721525646d89496e224cb90b196136689191de4c4808a11223cc4a93d2225e89e8a7a3a3b4ac8fb106224a49411414645c92938d9300daa49728885b8913846887197a0ba1486892a1c4809190249a22f48889112a1f48c96217a44961545b1))
(k 9 29 0x2522524f45ba2e29c33d9130612a62c92923152738798b315c152a997e18b42d671292866d8678970ee47879ae61ce9c95b0a391e898739291e64e4ef0db1f63bc739ae14e39c919171f644d1f0852222b2589472b632d2b2b6564b294f16e5b48595f14e45ca48bd1a250c2841548b96251d110d13ecb099510a2b4142b09529493d23e44d070bf28648c2a4fb0e749459c9f0e72dc4445b90b1f68b87dac228683865a269b83c92520e21c918850d610e618a90ef2fc8983888393e2a4428af0e149450d1707148c619b617e33cad0ef1da6097213e1e6494e71f629cc595b0c14ac4e53713758436ced30659c47d130f33bc4ad290b723c5689299622e44c5688f1b625c5397e7185c8798a635a9c83b46d29c29d711f64748b853a9225459cbd09d1f4688891171f644c8398b27a4ac8f93926239c9d89311a474589521f664867850d5d48cb989ca2636c8384fa22286778838ed47450d174dc39c5f8db22e4f4e30fb0ad1826d4be96110e768952620a688829af22224e9010b9464232299620a6a487d92523c4ecbf0b12a64e43bd130732fc4e89329236c8884eaf23e8838b92a66483ccef17e718a487d2223851710b196324738db15a23c7d90729c32c6790724a36cd167c91))))))
(br 171
(br 96
(br 119
(k 8 26 0x22e989e64c4aa9492864f43cc732f226271a8258447d390bd39c538514b1272b88d111749444d7d1171ce1cc478d12f2524b093941c9689e8b897a95937145058a8ea08851a22dc3c9793121444a85d03e9569592d42c5c8348bd27a17a4a8a98ab4e42f4791ce0f2a48b915927c26e92a160753ccbf03e93a5889096e8881069291911947d53172514b084bafa5aca78ac88ca8e514b58b942c4e45650b29c1f4a9a562fa42d1114122639ce314109d242ac8b915c9b8799114c42569295e282112a289d0f32a4565312c2162d48398ba4441e4b917e8b9c213a262588c5a4260cb385715e3cc7192d0b12fc2a5130795e48384855950427c504752e44ad370f34e4ed)
(k 9 28 0x2bcf354c9114648cb893928a325412f43ed2b0f357454c3b8b74445c84e4558b93cca705597a3cd1d14525c385670bd2cc2ccbf038c7f11f20cb715624a47caa91d25c38d8f29e2869188fabe12e5c829ce10ba25c4e87113657c4a8a19625f8a992d24653ca285497e2acaf97d23a12a58847ace648af8950a92f438d4352423e558709725789e96709747d2b0648a738c5587313a26c2acaf09523c5c83495215e2a45e94f12e588b33ed1708f16e1c22ba7617a04a96e9ca2214e7085ba3a3b45c85497e4eca4a6e14145c79a161921c27190b32c23e48c5e861a6232c598ed29e29e9690b13129cf32924dc9c885a7659c8994724a4ac9f0b715628c898571da29c438bf13e6889e93922627c9696520222e23d4113a2fc9d84e9963b43ecd108f30c3ccb90fb1a242d1118b32427c61a5613e30d3741c3ec8e895a163845991f35c12a7d94107326e8583f8ab45c4ad4507d92a328504730b23b4708ab17c41ca31961522bce313a2569d825a4c4559528b97e0858fe2fd170762a4f30bf152a38384e30952fc7d87197a28451a462f61f69589d8be44451a9e09548c5488727a4448e9512fa1a47d90b14f4ac5e8708a92bc4e96614213aa48598ca32c9d8e12fa3b4af8919e613a888859562469b839a3a2bc3589b83541c484a327ce7))
(br 150
(k 9 25 0x254f309133c2dce719616e719922a441c718959ce3cc59a721a25094909c8d154d010ca1a25a8ad0369925c836a3258436c9c87d16e2848c9311665843289f15a3a8a088b8e71e63ed5316a564a488b8c49e61567d8cb4c4325b11722b42b5192c41b6a98a09a24ec739232024e88993919e39c7d90b2a24c48ca6e0b94e43a9de159654798872c22143cc2b64f9522a62a4870b09b6464ab1142ad1d0b31743a88c92222433c958d728447c77a6e152174b10e332c16e8e92322e21c678c31624dc858cb3440b4368d13241b61b6b0ad22249d15d10a1de51972708958d10b93ecb093727648c36c9b8b71925646b8ef42c658839e62827185650b0b345c719232723cce110b1de4dd190b721641c59ca09de899da2760714ec85a8630cad9530c32dc6b97129e48c3bce71c6246798b30f32aa8b853d1732c11221cd15241a28593b2a638c798b31ce1a2779715442466d8890fa1de688cb2a638d39036cef16253ca9186139284b98c329e2fc5889d1366885bae21a2518b3196898368a92b529)
(br 177
(br 79
(k 8 24 0x2ce484485432524ec42ce70e732c1de8b9114c42cc154cb48c28c6594327638d391232fc4ad1f05ca2e262a28c1aa64a41552327232c8593b3cc246798c31c2464b39472722145b8a319642d610ef162484619732b62e68f92917353cb398328e2fc9d9231969286898323e9b84954723e50ca792b216324659372464a51304e9c2444738a3192474558b914e4c4949372462cc44ce31132fc9d8f336c3bc6d82e54144c9c871a3e61c5f93724632c8f39c778532824945f96b2c26449c9832420e26d850d292727994f14651c8f89595f4dc18936ca094322e398f34ec51c858ef1e68987794522e4ec7995925211a5c90b19226cc31370766589d86da52252898ef22e53c8f90b23d07)
(br 58
(k 9 24 0x2548ba62798e32924f41c267a220b33ed2512b4e422e4aa86256be85f8e74ec464be92b48c2fc45ccf5848986791742c1224aa0e32c484599ae1434848c8ad1929b83844ba2e2bc9b8e71ae26e678a8ae21c212252511274324951121f441c8b953262254799620fe6185896e1da162889312b4db061892464709431c61e436870ac22143887088a1864a859079284254891412b44453727223a47c9589b99e2fc898b322e5c9de0db4945893d12541c19d2b26247441d3715622e9181997e2569c91f2262e21fc859f61121f6648b10ca5b82a8b91222747110732cd1019c8f28e504a7a2e1a25f8e31ce15a469370d12ac344b71961666b85f4a419e1125b8911464e465b1e41ca1819621922a0833a6e1dead84646d3cc1ce3bd171f6718348e20c94a43d0e112923c284d10792443885b8d2252588cf2320fe6485895a2a84a5172264ac838e315a5791f08d0a311e5891f1921125396108f1623cc8f92e1625589495a1a23e895124bd)
(br 52
(k 9 32 0x2021929891d18633c778ed1561de44c4b8cb384a09192221744f4a107a22425436cc92ce404a491915a2724484a9312a441d131b42f5290649b611147c6d88f2323bc898ed2c24a844a7a142569491541dc1564a8b48ef23cc28b328a5245504520c1544b8620f45245496a1f44496219233c709110a936c7788095a2cc5a90a15636c7193d292584899221c24049c8f32523bc3bd190b14448f8c954c90a7642c9192928644cb39492562cc6d8911521e65e854a0e11e588c78cf16229c718e62228f82352935c9287091d1f625c1f87f222244948b108c30c71ab61524288f88f32447c7788527648ca387999e23d5315f4dc1c2679961c63bc399071b62b4e71e436c2c4478f2234488ca0a736c5994f23e3cc908fb0a73bc0ef29c493362426783c8d60f25085927a25c8c98622e5583895244c114b12e42e4798cf09b172568ab15f11c1dc7137e1de33ce707735c36d290f31de4b83cc92962328739c60be4a4858972322b4898db0732c48086d9523242a4bd2dc658328ef0ce4ac5686790b1cc33d0704b9de5c88599620e2f5290b944c71b5e19e50c9d92326e4ac1dd130cf41c6585e1172dc568509ce2cc7986b06726c3c85e9521de4888b94e2566b877a0e22e4b87e1315047d94923a54c5685f27a4ec9593915348c36d1308341c36d29196c78738839de2dcad8b31963cc2dcfb0ef50c6b9371c644d7f0ab17216e908a90f22cc468bd27a44d4f0ab0bd38c484ef1173242accf0f21943ccb915a31683839a2635c9ba3e21830d2b2b654c50d411834dc5486da7653c2351f09d986719012324a40ee4451723e59c9e961166708a49191c28588ba461de8982925899e0b48f9790d64f4898510f2224548b911a42cfb0cf1b6738618cf0ee4f4469011c26b88b88ba3e4ec8592325244ca78a93cc4446d8f315a46446949122214948a92ac41c2cccf32c9d)
(br 70
(k 8 27 0x19e5e97319635cb394f25263cad85e880a922a45250b48c4850717e0ee79890a762cea18a494f2cc7189ba26262242888e128653c929071ae59c91a3e36e2467390713b1c232888a162745c88f9c62b6599134ac1622566492a1e48389d10a28441cb90b242c709610f32a4948588a919e928a19212be2dc9494f444484398e30a92c48390b2525e8c491115a598a99292224ece745c23ce32861c4b695f0e615f494bf20e8b8a31313cc50d3d0cf42c495390b3474559531434dc45d2309d156444398e318629d2b0a92dc42cd70bf39c1fc4dd2b2bc899b612b5245c91d2165c42e53929e2dc4452519e2fc2e5071521c622295892a2e53c4e4bf4841e49c97a24a4488ba822fa2e45092224a89828ed4a4a0f2888a39433ccbc9411124e44acb917e1622e871a2670836d2b4dcef)
(br 46
(k 9 29 0xfb28a3cc5b9370cf444344e1079284448850951b4899390479f644c798e11ae39d210b7226778649c616e4ec67a56226b0873966164136688798f29483bcb126e0f23884a95e26e61864a8a3849c8909125845386d10a38cdb0b1079524449290b238cad04792a48844c2a91e1cc284950fa1c4284cf095324404ad0492c454c3996126e1fc910cf4841f644c3891e41c888b10fa2544895e19e35c738ef1962dcce93905a1f4569611621884e48f2525149b86d1621c41496a12225c1c48b8e11253bc8991e31e738090714dcad8f219248cf30db12a28c9093d29e0e745d552765cc5793708344c7d9c62425a49b93914641c30d110e33cc488b147cbd0af22641c9b89123a4a4889010be20e6b87d9a248c3ccbf0731130ef41c918bf23c9584795e202719b61de23cbc9491f617c6b89527248c9b9071366184288f1221c4838d117e35c9b91d47c3b0838cb1223c90b2e23448e99d1e62244a96127230c2c90110a329371de45c8f23a30c678e70be1cc6b88314e1248884308511e17c888c91c25087d16a2264890b064ab21453d17e14233876879a222246b8970fa19c738bd10a2443250b2922fc950a116e19c719131e62fc649291b62f4384b510a5189495a1925885b9391b63cc7783e9c25243bc4ac7d8e14e49e87f0e2244be8bf344324b10bd4a416e384d125239c6b88f16245c89139044962688c9494224ad154ab)
(k 8 29 0x1892dc710c49523885515a4f42dd312021f42b47907995aa48a2a0e0b72b53713732c512c4232769220a29124c455949624d11131e639d390f32142c525023cd11625597d44426e549172822b4259115840a91065596e39c85949232214798839364946590114e4745189722222845cbd149444e31390b23b4a109c86da22288a920e2cc908d12e445c1523445a8a736c449611c61147989b196474344c30b211e368cf1724e4428a2444508b34a427441844c799b62fc588a324a558cb3840512ac7196e12a44c478a324a21471a3e2cc2c488a2e0965f8e720e1e4c9))))))
(br 168
(br 149
(k 8 28 0x3ec41ca313127aa990b077aa6a182a6779364f4b71076cc50c5590e2b264885a8eb4a524448582c5296449e9de3245c8acaa61465e8908d11c242c6493e25c344fb30c4f428a6e10b3453b14359c3841dcb727a4e43f8ad594b48672b25ccb58ad1cc1fc8754cc58910e267c648ab1722b54705bb16af8cf111614d99672620833bd4309f4ecdb10732c474948b728e2249893923211a508e12861433bd0b35c1228388398627c5e8c921617a30cfb1967387790b53c344214c329e12ea19310b7384a4888a72464648b919e35cb98ad0b1286286b993741c6595e1ce53c9d89f1b62b48e8b927250caf97315e54cb30ef0929de24a1deb4b3a32c5695551cb382dcdb4dc32d4f27a4e427d3b1668989d91116659cb58db2b21c226e509de4948c8b928632ce309ba22808c486196b2a68895b28a38d1f)
(k 9 35 0x58a421b61b6239433bc30cd716a29cc888320e5650b15e2fc62d8f28a9495f11d54c306252a18bfaa641d0b1925e4ac8bf242525251ce1214dca09f62863bd4f10b177344cb0cf2e23845e8ab2be39c61ae65ac4855b090972244808e12ca474a293d16e3247d95317a524f30c1a525cc708c91965ec5f8ab28a2dcb58e706da527995930a63c3b89524a2f4b88fb2a6a38948bf30a54d3b0a1a0e2869493b4e41434a50b2a639c6890117e4e49096638c59c0d14944a4bd312585530a0aa6584a29552faa18b49796142fe70a722b44a4f31292e44a9de1621473bcc31072d45596128a234bc8a39da1da928bd2a69089c8a9a3a9e8a097127238468a6e1b680859d073240ad4a4b74ec3b45b9392ca4dc6493b2b2a78a9876a6e2544888d192404e31963ed1304f9de2bc5f93b1e6324678b9242405192622221c29895529e2b45b9251722020b710a70a42a09372324e42745c94526e4e48ca862a638cb30909e64dc989692324e5c114533c3cd6513716228479939202464a7b0a0a99e6495415c43ccb5ab61b6504c90b759c1921b65c8b1202a093929e89828a7089f2d624a3cd532aa32488a821b698a8e1c64a8a19ae17283888867a422ccfb0db34459c2b5534751f))
(br 87
(br 195
(k 9 26 0x2222442acdb2824a450d671862dd171ae4644a45994f2624e49e888a2e1cca49ce11e3c84e99614271848a3e23e9b836c688e260cad8ed1ce284b38539252b6474738a128260cb38ed2146189596e186589de1b638c738b7142174ad0d723e36c4acef12338c2c4e72a4186524a0a7a59c929372525cc4fa0e15253c4890723e79836d171e638c8385f2fc1562e4371da60c4394f1e61628c9011923ec9e92326e32c83a2622611a584778769727988b9c247c95889aa659c2f89126e26e658779c620e1067786d9e61f43245f07d38c324cb1c4344508c91c24e4a488917244c7d90749422e919131f641c8f11f11e8c84a4b113a21c5e87792a4f48c96e0ef1c6958c91ce1927d8bf0a12467991323e1928385b9da23e23e8b8fb20e479521522e45f8c32321745095a2d850d171de1de7988b9722fc3cccf15a22e8388f1961b648ce31231568f877a6e1e636d1311325647c9b8e315a618c5917286254b097d1c64dc899f61de3ec4a87911e51c8f8bf26e44c83891196688fe27a3bc5651115a33c3bd2527235c658a1a0e246a78aca8e2ce8f8a99294ac59c77a6e17a4f4e31290b75044acef2d63cc4ad3927a25648d370f332445ccf1ae39c344678f354c809b61293cc8397e1a230c9b8ed172324808cb1e646430d0744c6d)
(br 213
(k 9 29 0x16945cf30f341c21d2b12b2466d8919f62628f813a6889b17e27c798b3286949191f669ca790124647d13050a2650c918d72624048c8e1584384509c60e33bcb39132869b84e4f30d751ca79431c63ec32d2b14359c2f4a191f44c495371312b4a91111ae474648b915636c898cb1e69e83cd531173ec7393720e1926587d9a222e778b3a5605d48c479b626e41d13087077234ad2447394127a2ac6788f15a62c8fa2e41cb38db17229c9294f0b938c8c9390a9a5247c6594f306405130ef4dc45c8f93722653c6ba4622245c839a222e7d8799232a63bc6d8e3232a488b88b96e38ca797314e3ec568972322a6b38cb22641d2b16c2f42ad3d17233c7187192a35cb38ad1961727d8c5a0e2ceb089e8fb4dc45c35d231962b4bf12b24650c779a223e4ac23c3ea222b4b38f312945c4b9b614220e689192e230c7d94f20247c9b92344c6d03c8a13cc94923202344a78a911e5f41b6949de2467382dcef4ac45ccb0ef35c48cfb0e31424447691d1ae5f49494919e39c988a992345cab06b2e6464568532e445cad92b05b9e68f8e719635d471292824944a4ed29e48c5e95344c50d6114716722ea18a91ce4acb5a0e20e3bc7691f0e73ec709314dd21)
(br 222
(k 9 23 0x1290d11c49593927a1e6839130711a2658e10779da3244d97e16145cdb0871073bd250e31ae2267790723c3cd1905ea52324b71171133bc718fb11f3cc388e720e32444c838f31f64c4bd2a444498919202284ad04299210a5c8ad1422249e89523224a4f42e962838c9222524809311420769488993e17144c890b96443453d12a464284b30292f438444cf327a2545e90715a1728885d165810db062584718b30871b6429010d12843453d0ca1f44748892a252404ad17a9c84a9471673bcc893927a1de8988b9f6162738479ae32c4953708d41c569521b850c67a2e22e50cf30893ec36ce31ae47c9e89e8e31f6b0895a0e44c256b3a6e25610a8b91323241c568a13bc0db4a47912a4f44a4bd192a485b8b114e30c388fb20e5043a85d1da32c2a8ca11336c7d8e314e5c820cef16e2acad8a917e5cc9b8cf10144c838cb3447f0ad0db45c45cfb1ae39c2e4830ca32c50d070b93cc20cc19671b6558a18fb27247c8c9371ce9188c93720e8983e8bf1963b47d91338c910b90838b72f4a92321f6388b084a30c5087d8ea0c42a49d0ad16e1943a9313b46885d0712c49e8e124a2522b5410ad9723842748f12a2842e8ab1ae2f4588778fb25638d4908d2b45ba2213a3cc838e332d21)
(k 9 33 0x12350c988cb19e56c53c5f82c4373bca39e65cc3cc91aa64649c8798b39228f8619c606da2e51cbf9730dc47ce332e2b4af8b72d633c8c8cb2b6928d715329245c7793128e53cb59ce2222c42527791736d2b07190e53c538c31a22c418671a3e23c658b74dc2dc48873ace50c678d72564dc3c84c51760cfb04a9f632c798e31ce2dc6ba7a1f64acb387330625279a0e1292acc79192be244a78a9a464ac5f93720232c2450744ca71ce1dc598d728e3bc9596727a1945488b96e16e8f8a11171e447c910db22e2845b956122b0877891a2e478548ab2c27d8b908b8db1ae39d111de62c9e92b1124048c8a92ce38d490ef1b638c50c7d94f1c64e52b0a0aa62e51f27a1c63bc95a929285ea6e1ce568959961624ac9293d11e4dd070bd26e284658fb20e898888b1112284950b727a59c6d92517e1de898afa6e24467889a0e32cd11fc22e5cca093736c6186da4632445ce71f62842a68b87da6e9e8769ae1c63c83bcd1254324918db26e4784395a117494bf11732c4c4a1853156254da98b1861f47d93d1424649c8cf0be38cf304a9863449b8a92024645c8c919e35c564fb0e35c43ed670c32b45f8a98f345d1f1432ce4ac7da0e17e2825b9071e64648f90144c6d11308f90711e50ca113a1fc6d98653c5394123214e5c84e9f640433c658b71de474d111326e4ac8f8cb2a41e44797a0d13bc928f338459c53d133b42a4508fb2ce2b432cb720e23c5c8cf1de39c6d86dad6495171170cf39c6d8e30a92f44454f1864dc659730e32b445c8f1ae91850cfb22239c8c96b2b62e4779291ae2526d87994138c1e68fae61dea385b8a1a5254ca391d15a958cb0d11b656454ac21c645c284e728e3cc45cdb11e35d230db26e494658f32322e5130f32862f447937226839011b521))))
(br 195
(br 51
(br 84
(k 7 17 0x39cf345c42d2526e1e6778fb0f3202494c8a0e20e5388392a1373bc9d92b0db48c7d8cb4e43bc838e30aeb38768fb1966b8479074f43cc870f323e4ecbf08ea0e3bd131172561cc91891abe1b6798558d61927d89da7a1a28987190e5b8b0895142404ad)
(br 60
(k 8 25 0x3cd233ccef2d6ac95b27a1727d891b1e4e45694f1ae1593cd070bd2468f90b0bd4ec49428a929c246480871a6267456961574246c88a71f63b46188520e958444a2ab217a8c91d0f34e4b0864a924ad8509d2024a86b9070cb38c779730e648c7dace24642cd109f28621c418f316629c4a88b92e28a8588fa8e19e9d849543246478589012b4db11f0c341ca18d74dc3244f86d2324c4808e128e1dc7395b12a2cc718d12fc4748c90111e4ec719232524dd13)
(k 9 30 0x23436c5596253c8f93120212a718589c2117444a10b11a24045096a2824a5370bd64417a94ac21623449d1132866249e91f2623cc7189513a1a2509de2b4624890d1112bc853d114ac5cc7d991246222688ad2564dcb909515d21d191111112e4559371c64048c88952438c3449d2324c4888429c22dc59ccb0db2b42e8a111d19232c5b8ad2324a8429313123bc708d10e32dd3d0d126e20ea49622b2444fb0db276798a191f2fc384778779a253ca38951664648fa262f40db45d4328e1b6959372761b6858aeb2235c738189664f4324589371a2658889f62fc4aca78b91c651c598ab1f62b48fa262c24a4678e717a2ad070ef28651d7312b2924749b89f10e4f4c31293cc5508ba821922dc50cd12e223cb0a5247c2545fa621da92894ab2524275190b92b43ccb0a021921a42c8ad142888dab485048532244c5f8b11de5e4b484ea4a5b48e8b52aa4ac4954927a5841b65c89d2e26449ea220929884e8854a45e889a3213d45cbc8ef26233a94889089a52929850b8a52958ce9a24645696112b2e42c4569611a2a486224a514688a2b125f49e91f26e2b4b085c85ca4a4ac4a9694445082a93732446531574bd1a215c5589f23a3b48386b0821448888d0e2222344c92c2524988852262fc8c8b50ef0db3cc838bf2ce3ec41d132e4344a48891de4acb091923a4a87193713a4450115a252254a11b58102acb98ad1ce6ec719b6644a78a127abd891ace246b5891a6e1dead80c52363c38c39d235c43cc9b8e31de39ca3a92167344fb1674ec172188891422d4438b5a7a958325712f659c9593b2468982d4929b63242e4a71a220e4d829cb916a5f8689f624689844c8e9a24a8ad1670b93bca11b539)))
(k 9 29 0x36c6b89da520974a4cf23219e9886da6e10a9589ba3e1b6b986d8d71f691850d0711142cc31072569c84292b39c4447daa620e22e9d9532fc47c25c4f8e7232928a116a14ca793926e30c918a71f6718948bd2924c48c8e31c210a36c4f959162888618e323c41da92b62a65f9de2a65247691d31e33ca78bf0db19ea195b1394ec8f873a4638c7dace2721724445888f36c45c8897a252598a91292843ed3111125428685a3256827d172fe4f438cbf19e2628093926e464324fb256256858d120e6583989f1422f49185316a51c2f4c317f0ee404ae8c321c4c59113125445cdb05c97e8e91914e53c67898a3e23e9c81d4a2a528388f9f642c48caea767983bcd115a1a4a497127a1e4ac89108b9b6286778e31e61b6918fb1ce2ba3bc48a1688838a622244f4a11962dc235012321612ba6d81b5594442dd3d1967085b8ef1a24a8658799b65488b8d10db41c36c4395232c5b86d9c21b6858b0ab21c2988911422624a9191f67684f839a5235c8094915a47c1794f0be1b6438cb26246432d3d4ac392ba20c3b8b31a2384549012621b69585b9ae48c2a5072922865688397227a2a4fb041c8f344b895912a5245b85c95ac084dd2546448c858fb1862a4791192d42dc928db15620c468ad15221c3b8d716620e2a53b1c248c2b44aa162484f8c316612a3988739c4c49d88fa227988b949256658524cb1de4acc48b913e36c838f3244b12741de948bd23a54c4a54712924a4f49d9410ae858c91561625b94f10e38c23a6da6e48c3cd1f1963ed13))
(br 222
(k 8 23 0xe10e148414347c9193b5e48b8bca822ad110709212e5851411c63ec4ac92a2e51c17234a46a4888868af2b28a48a99624a85c9211a228c658e715a494559650ea1c4508b21115249d9654c45f44448d40414e709522422fab096e16e32c568b28e24442b4915c45a8c310a494b093716645d7d2921362a4b904fa223a8548b21665093e39ca993b1662c4519ad2821d49891126e4ace108b9b6b288b8851c22fc518cb10e5944d8a93442a41d4b10a73450b0671c21d45b92344c39c7990b1de28e8391130614c89871235291291211462146589f1a2709120e14a4a091f46434428a4dca09a21b61da924ec989850d138459821cd14a4b883bcb91645086892a1b620e689520b348c95a32262464911171a228cc8937282284345230cf3ec658f31495e42c51911938521061a524dc918912162c4b28e11475044657944ced)
(k 9 29 0x25446823485a224ac9b88514632c9f13e8895931647c7195326e67461861a525c44a8ea19e1a4688e21de988d71112444a447c9b8959de54c4ad3128222eb893b12e888909e66d84a8678ea594a1048941444e71290d13bc489492b255846a022221231c4d109127c3b8248721a24384d8a2172568a992a25648c5c9490e223c8984d9f62228588b93e172838771ae3484b0989de18694971282594db15d29232c1c8712b21dc3bd212ca48c42cb928610b2cc4b10e9288b85c8ee39c3c8d72e22e2298ef1f64696225225208f0ea6b4248730776544f8d2705212c42c44b0690e44284a90e25227c5104f9172c501129234bc96e24a202469120cf42c9b8d725239c1a49f122594449014643bca18872263cc2f88b97e41c85836c1a4b70ee20c7110e16e42d2520e5888b95a11ab08a10bf1441f5011313ec538d12a45046d88b93d15616e959de23c9d847a4653c3bd3712b27648ccf0c32c47390b0e735c4ac8b8678922c4cb047a226885983e9de38c799711a25185b8ef44c34477891a26b09c2113344738c310e2dc468389b61425c8953222a69d8b6ab21a43c8b10779722c45989511a1de6d93b0692dd11189162564b0889ae2a288b9230d13ec3eccf0a138c9d8779e644d21069172a08479712c22a49b945226284ac92342c4ac910718f31f68ba621a226e6d8cf1963cc858d73844945c8ef12a3cc2dca9464ed))))))))
(br 177
(br 87
(br 144
(k 9 27 0x464b10b24040e245cdb1a22fc718d713939c3b4590b72543445ea0e549110798b7274a11190c436c5e90119e444a08c32321d4ad0f319e464b90f33842c4ce88ba4a4e43a8312242e82750719e38ccb222949312da5549e91d29217a235611171cc7388baa653c26279a3e1b61b69497239e2a653d292c22e8478af9e6918e31114ac4444ad0722630c91a6e39e3ec618ed24a5680684adcf41c9b8d732c2c4888b91b63442c5251c23b45684991e30c2464797a15a41c478ea1742b0ad20e29c618771ae39c2e89f0e2344928cb4e4790a913d3cca19110ed2522a4a1125464174950c3113494d10ed2861b67085d1c6284959232520e28888892a068709962221d430c8d1612a45ea0e17a808388a70e114cb91111725042e8512b43ec4a8d10a248c4991917e2f4539592022a43e9411c249476a723689493703993e50893079952708d71ce0630e4b70791524a85089517e33c71a3a1c2658712821da3ec229132722dc658a914268829c51222084ad0e1464344658a12243bc8f9370db33c7d8d12e44a45c8679a22a4ce8d712a8382acef28644c8383c9a2142478e325236c658650a2504708ba1528090a1112dcb58a99e648c5f86522e2729887da4a316282719de23e4947191e24654492a8e22e3ed4303ca2eb08cb0b111718c499ae26e8989b9412fa838708ab2e4c1)
(k 9 29 0x3ec6d8712f25c4b0855a62444918ad19620e3bc8f1c24647086712627c958bd1a21ac808c319e35c88a2e39c2fd070b90e23c8778a622e3ccb715a32c2625f88b9b64dc6593d15941c8f125079564fb1192546d0fb38c27a3694f2024649189eb224ac9b96747c4a49b90144c1ce9194f11729e56c9e9192be2fcf314f4acbf894a0e2aa8f87d9721ce71883a261313ec739072ce44d3711f2be4948392b11736c9e91350c7f0f32a622e7d94129e0dca49371962ce5893d13d3442863bc559e647c1b8b127a59c689372fc2cce31592a645c5884892a958b09292222528bb221594ac57c5f84726ea18d709139c9e9391c66d8368b71c63cc598ef23e4741b8fb1628988391728638c41d1f0db2226b8cb1a22a660c8b91f2264e45c8b32562a4fb137292474b08e315a4e4a38b09e64645c94f23e4f48388b97e59c899de2d819e9495323e8b8a4b2235c738ad2c260cb38e32721869b93d20e1de898cb06d5173ec6d93123e3849e9a20b1444a48ab26e214928db13941c8991d27a32d2b1fd69))
(br 63
(br 96
(k 8 28 0x15147c9e97f1491e6a48a716e5452117f4f4a3aa659c3cd4f1475f445d0b0e346447d1d0bd19228c9e8bf50c47c8b8a7ab61c4329674ac3bc8e8f34e428279a2623e918484e32724f49590b22648c5f9474940c33ed3922e50c918689431474851f0e32fc89a6e26e6588b8ef27a32c8e88e9f61de799230ab42c3cca317eb084a8fb16e38c5051311357c9c9430b74dc525231962fc4991e1c20e67384488f45c859ae15f1cc47a0e15648c7197d2ca20c7d9491ae5049c8d12ce0a94c4a49651ae59cad94f17e48d170fb4dc3cccb0e34ac505131931f6858799132163ec5fac20f345d430b10b145d070b71f639c57d5921632c5f8909e644c839daa28889591173848990b28247428d5f0d61868f92317e24cb9)
(br 51
(k 9 36 0x15635c838a1a9e4f43ccc891e5fc5c8fb13939c51cef23e22e718950e115f36c9191f256898619671de41c73a6e2fc57d0714e42c8c8c331e2dd950ee35c658fb1ce3ccad8ef11738c50d3115647c4aca195f53c664bf2461114a54712a28689845d994dc0b544465b323847994f22626e9190b28e9e8ac94912a404989191ae4dc348db22e48d61095a8647ca39711663bc8b8952322c2a48468a14c41c22a97d2224a4b11312524f54f6044ac3cc4a48f50c4a53127a38c738799f62265f88bab625250d0b14347c142a3a461ce59d371e413e3aa8b98f1e6948769724f4494ef1ce47c45c5ba6e22e558b08f338ca963422e8581e8a912b2e50714323cad8ac9f635c3459112a4f433ca395f44c45d711173cc2fe8394f5845f87d96152445c7d9561567389892b3bc3cd1f0fb1ce44d370db2ce4dc658bf29e23e7991338d6907d97224c618cb2822dc79879a264c44a93d0a314e4f4928b31de4649898f2be6d8a7a162fc3bca78a1a2eb086d95635c35d231492463bc9e98b39c3cd1f0d11de2fca190722645d371772562b28b9131b671af624623c4951f29e23e5b97f1f64ac47d432724dc15270a7a1e6324850cf0f3324951492fc51ccb1390b7495670b12842c4ad11918f45d6113744c45d010fb2264f4659a21b63ecb90fb12936c95858a161627391f27a4dc7990141d45)
(br 42
(br 180
(k 7 27 0x2e694a8e0799b6949672822e4ce8ad12a5245f8ef50ca79611432ce3ec4f8d72be56c659911072be54d4f49445c94a3a1b651898a7a1b69c91915322e2e4689251253ed1f11726236c9c9c60b396e8b91f27a9b850cf327a4e46b8cf1f636cb30db2a62dc8c93744c948ad50c77925232444aa95b1c663c559710e352441d512a6286a78d710b32c8f8889ce2be9c91326e222708aca3a4f52b)
(k 9 23 0x3bc8f8e71590cb0ed2928625441c27cfb1ae39c658859e650cb08e62525989190b1f635c8391e2466d88992b38c4c4ae9892321a294818aa60e350d2b131222584d4889a523bd3715d4f4444b08e311232494a921c63240d232511284389190a12549288915a36826e588a1444a789ba7a4944dcc92262264f46da862b2839611253859963423226cac91d202c689533a38cb0885272328838519de38c618689133ec5989492b36c30cad2e44a4709190da2542c8892022b23cc6d88d193494c912528408a94a0e584494d10b10d41c23697211a1625e95a1834a4919492b2464808e11561629296108d2e4584a11192b4490ac9922b44a90a2be2569b91f20e44c8c8ad2022e53904699220e5c8bd10a2b4ed0bd162174768e12454520ea88ef083aa26d91f08f962a99131254dc4953d12515a5f85f92958423c798b715a35c6587619254c951250ba2f48e9071924888894329236c8388b9e6474918d725632c739371e41da5f8cb22636ce30929621a45c8ca28622e7991d22615ab091924647c1c53d1294ac4a488a6e23a4a4cb0b71e62843488f1962b4e30ad2e41c4650799361643691114e1624f88d1422e4348ad4940d0798afa4a8b8e3232524a78e723e5149b85ca7a17eb092b2ac44c2dcc91b64643444f5111265c86d966156798cb0bf2b4850619373ec658959c644cb0892a823cc495230cb2cc47d431b651a2e33c618ab2622dc4ad431111c6a795328e47c9b84451760c38495a2620e6d8bf1173cc2dc9ba4617229d3d25cc288d0fa2142c86d29e5249b92b14e2e4718ef14235c658ad49447cb31242248987d94220e4a8e117e35c798b312b3bc3bce312b142488651232ac444ad095a0e3bc569721924ad1f4e57b))
(k 8 32 0xe31074e49b842a52254988a19674ac44d1f11f256c88bd9291f642c36d07256ac8494bd16629c688db4f44a4214b91a2384798bd232156448e7162908509591722ac14919162224b509b174518cb2867642c87533a4749b893272104494a9194125190a958428833c6516a4749c96126e0cc3e84b0a238858a022444a8d12222345e8a11922b428a29d4729e1b65f85f051a52838fb1ae22e67883a7a32c51494a720cf51476859a528987991748c44c679392462fd5302309624c838ad1a2444779432268f8a982586b45cc30ef4dc8f06d11a18c3a9430a61942fc7d94619e1a46195a494b905e9e62b2648ad2ce2565187997e32c898db38c79))))
(br 51
(br 162
(k 7 21 0x4a436d2b11748c9b8e312b3165850b0db3bc48d4716950d231e6384ad98f1965849c8bf0b141c56d4712b3bca0901147465591512927d842d231c632c7d939256a78286ac8ad1ae41d172563ecae8d147c1cc4d8a72fe0e6658d714323cd786d9565cc20e6d97e1b6598a19de4dc45ce31372527d91f59c57495891a921de98898afa3ec839011a29e841d2b1293448c8f326e2349c91f19240513)
(br 189
(k 9 29 0x11e42c678838db274644d719619e738af8cf3cc2acfb0bd1663447927a19e36d130ab2fc7789c92b2e462c95a3e52441d610b71b630c319112269b9073ccef4a50736c198a49f656cc88cb0bd4ac41d3d16e1deb08c597e1928589514748c41d130bf19ea785f85b9de18c3b1172ac45c4e9ae31636ce70ab22e3cd1f1072be2267d8d723e45c738619de9b8da2ce4f436c6d2763ecbb86495947c2549f17e1b6899c60c32ac5f8e71c63ec50c952264ac778b707d174598730bf26c318c90478bf2262547713a4a48d06917c23c778e117a448558f30e23245089520e32c738b30d629c5b89b11218ca90e31728f841c858c91566d8b3186524658fb2262dc2f91f256344830dc5fc8384acef3224949dafa2523cd4f12b1ac2a4fb12b4f43bc9516758453c23cdb4dc3ccab10b1073bcbf24634e89889a3e28651c9d94116669cdf91925648c3cd1f26e3ec4ed7f2e445c12e8ba864eca793d25617c7d8c317e44ce316c5dc7699714e24c5b96711e2ac50cfb1ae504ad85ea7658471888a3e1f641d3716629e7992314926e3bce709f16647cbf0cf23e42c839a220e50c919b62823449493744ca30bd09d139444b089509d28c8f8cb5645b96713d1a4a089ba022b28c8348e22aca483cd2905ea52a491926e3bcb10d71c64a42f5371965489491220e3ec799721de5f8858ef13d3ecd11372ce4ac83a2613720ea18a8863262464709a716e9d88b9c62ac44d2310714345c918e30be2ac98b3a2cc7390b36cb5)
(br 180
(k 8 25 0x584838bf10751c59d3b1ae39c718ef27256cc888594353c8f8a388ba8647c9493b3cc1de8ba6e1de47c68966192564fb1394f42e46885592a1a24e8cb15a164a493727a9581f68b90b4a49b8f30ef38c9e877a3a0fc38d1f0f32ac505492f43bc2c52527a3249b8e71564e4658d11f60bd23d070c647c524bf0d654885895a52474768ab1e63ed131311072e41b654a2e4f44a8798cb27a4e48999253c4ad491134644dd1f1492fc284ef0b70ea2e25e91f1923ec659a208f36c899391964f4689c209f2844a8e32c24dc68a223688b86bace167565073762e4254fb23e27242c8f86611e718588fb1ac344bf13d3cc45c9b90719e20ed788597e30cdb1471a28981c26d97f29e4b5432ce6449c8bf27a584898799724643cd1f0db2b295851c9d22666c8e92d292504a19a717e859de2d88985ca564a4558b72b64ec36d3709f3ec4ac9d9ae1922e4bf0db38c798e713b47ca3)
(k 9 27 0x14128e224809191522cc798cb2461c26893b1f642c558d71115242acbd18b47c504e31ce45c464b10d72ce3bc5c8cb1869b8344cf1863ec718f31ce2be8b8851669484acef0ef41c58858a162ac9d8f3246156525170d1224384e30e12a427c7794e1c23bcd7166162739b62ce0ba838ef21647c48c632fc33c839492624f441cbd0db1268883896211127d37024c654a4b716132c4445c8cb12a3182895a1de13e70a4a0398c6948920e24944f8a92ac50c5b9c61b60e12149f136106588549262244a8d23121c6cc842a523125e88cac23443286d9561a2928125252e44948991d2b241c39d2923e2fc38c6509f2e44dc8f956548ad13b0db1c624c478e74f5111012b22224f4b911228e8c8950c94c44c5490b94a43444a4b92fc4f425a9ec0822423cdb27c5e89520239c1d8479863243cc2e5112342f4ad08094e3bc8f8e71a233c4a8a115a11e5f89218639c8b8db38c30c930e332c494651e46d18217a5747d9372ce1b6918f305e9c68f8a19a226e222959de15620ea788f42c42c91ac21e63451328d8d))))
(br 75
(k 9 32 0x4dc898fb0495843ecb915f3cc41d3b12922232c8e99d0c92e4808ad4ac7389ba3e22615a8f8ef38c2f435a2e1f4538fb1663447694f1074ec12c51a161de6d9111174a433c83079a523a88ba6e0f31dcc323c33c6312627c344708cf0ea28c8e861a5227c499190fa584488852023288b8cf1de3445184f9f6192599721b634464868929124a788f23e0ea778388d71de9b8be10b23ccb0b91671b644c79992284e31e42dc798632ac4848991918653c6b8e708f3243cd1f1464ac8390122211e195371965840f2328c92c2444d10e30ba2cc248630fa27ca10912f433c5e95a242464648e107a134418692222b4b90cb14638c478712d451c9b90722e3244694f13e2e4688bd0b323d290f31925848c8e111212285879a2e5585e8a11a227c618e12dc4313708897a9488d1e62fc5586492a26e808ad05b07923c4949491326e18c9588095a14c768fb1a224847879956344449461044451d1292dcb104a8b323c284bd252345611431e64441d8d106952444879192514910c92ce2fca48db1de2b4e312b2166584448b8d123c8091f41c0d2478769463cc1c42d23a4643e88d202584658851263284f8a31de34430d070ef3cc3ccb315a5c8aa1211725086b29224c778ab28a5044f8b32262fc6d9190793442920d226d2113e24c0dc5b29e4ed170f224a444530fb27644c6d9a22caa291918611e5b96208f2c5010751a23684646911e20c5c96a22422e6d8c31a235c7393d16244c2ccf33841b692858a224a45c89f1071de688478da19e5b8679c2242798b53b4384a38db13e24c2e4710b3214b885911240430d1116e468709964e830d11050d7d484a2a0e44c8c9611561de7985ea8e1e65f84fa3a28a2e51f0bf2f647c3bd134942c43ccab2443cd3b09d0e139ccb14f1ce5188b8ef23c17c77a6e05d194d70e716e3cc6191338cc1)
(br 195
(br 27
(k 9 26 0x7785fa7a23a48cdb12a39c658f318b41c36c9591f20e358b3a2611e26c8990123227c98a6e0e347c4750727650494847a462fa38c6596739ca99d711f3cc41cbf0bf29e51d0b15916e27c8e84c45b26e2e4ef31e47c6799120e57d1708f26e24c2453b1e639c45d4731e57c8c95324627cdb09326e33d135ec248b38d69da4a3cc4f91d2928b9611ae53c9c89494f41cc8868a3e4dc6442495a0b10922a8ba4ac4ec2c47093a4dc2e8ab12538c3bcad0692a43bce72a62828594711728e798a392627cdb0a1a0e4dc17d4744c49477a7a22e11ea193b29e4ac274449191c2324398234db2a46885d08f1a22a85497a2488b93e5b87989b9a26584acdb26e4f4a38cb1ce2acbe95312538c708f3141232385131bb444915a42e4154c910a19280867942156688658db0a1214e106d8aa5e8548c98aa4a821a7a0ac0688387990744c9b91f18619242889a46202738e108d17e9e86d9da255390798551ae32d2529e41c9491f26e33c5b9990320862e84895a2860864dc911a20e2548cb23eb483887a034b10398d70be29c3e8db12a2191f0a92fc9b8cf136174524324db27a2548512411a2cca187d16e32c838711a21e65e8aa4f442d610e6a88548d10a2244a08a12c244c2c5192624042a4e10b712936c598ef25647c7082d1a2358a192a4f49d10b15345c5f8b91921927d8e313939c1dcac9e6162838588b3afe7688c91f17e4dd131071da4ac6b3054503492a1c44d8889251e64f85b8388b727c4d8ab2c42541a5111c24a4588ba08f174549371b6062558b344c0733cc9f2fc3cc678691ce54c858ce9b614c4b4ab0cf2e493055952174428db0ee1a4490398b727c6189b1a22ac498658e11dc2c88927422e5b8a71c632c9d8fb0ef41c6b855a6e47c0ba478b333c2e44a8db30c5f8d61621c23988517a1c4539511962fc4e88f20cb5)
(br 15
(br 90
(k 8 23 0x194498ed1252c47705632c568e112a11c718ba1da598299362241da4f8db23e33c710e31b602e798ad19630c448851363587d88b9e626c8383b8e232c738891265e82e8bf0ee6b82fc730a653841c6d8e717a3bc730822544e85d2dc1523448f1c22144489d15a32c5905d16e11c4289113a29c8309305d2c43c8be09d1525888310a2488884993146441c888cb0e63cc4f962162678418851e624c8f9c20ee5c86d89f29c690b593a2a4428f315a2dc3cd1307359c45c274b736cab)
(br 72
(k 7 20 0x24a3cc67867a260fa5f8a72862169e8b0996113494d10ed36c276585391ce42ca88b113a405071627794922e5aca992b12a2b47d93917d59c9e9431b644c838498ab345450951de36d1110b1e641c768ab22236c444159620e23cc538cb10a2fd250ed14e568c18bf23e35c5310744d7b)
(k 9 34 0xa191f3160bcbf94f3ae1265f84d99e2cc1544e8a909d1e45f93e17c3ec7991e162d09531072566445fa921073bcbf91f20c4f4688f316641cb388d19626e6182e19e27c6b09b99ec1854947112254558e31661cc498e70be30c968a713e6bc85885ace464a99372466d867a260b13bc5e8e10a63246884789d2545983b9ae02723c7097e0d23842e8b31ac4048f85f0fa2fca71ce13a4ac778ad2ac2b44e9520a741c8b89612a4749b92b1de3844685588a4f42184b1b62b458853043106548bd2dc2a4598d117a4d8df9431173bc2f89f2ee5fcc8856a3e31633d6729e4f49c8a3a261f66b92b0ad4dc23ca70bface50c9585e9de4048f94f41c36c7093d0cf4046487996260cb716c1b62d88b8ee42c5382519e35c4a495a7627c73894a8e2a6c1824a6e53c16d1f4444dc95996b48769232563ec8585f90b45c29cc30db2523b4648c32469c85f0ab35c274e726e1c220ccf10b172345071251233cc839360f3152254568e62142a4b12f45f8d71ce30c678a733a104289071a220c2f539202224508b912a1da428c91262b4790942ac9c8931e60ba778289a22f471092a464c48c93d2ce4dc5690758433c4f86791e2fccb0cf1de54c538951e641c739312164ac41d3d272b584955909f59c898bf06920c4689327a35c2fa86152124958549a22f46d85d19e5443246890a27cb7091a925fc5f9392a6344958839b620e7994712526e33d1710727215a8c8e13bc1564789b09633c3483f16629c144bf19628ea78921628f8074cf0ee17c154691962fc830d128e45c5892319213e738cb10733c6b883a3e19e4185f07093e254bf11724c790c91c21965892337e60c36ccf27a6bcb716d45)))
(br 162
(k 8 25 0x858539e63ec8f86b91e4ac9b9432ce4e41250727a29e33c8397f32c11e5896e12289827ca936c44c51c648d12fc2e8899421e64a85f8d136c4a4ad1b44943b85323e17c4f92b11e3bc4a4ad16e2f480892942282838899073443453d022a4a24a8b9430732244948f1da1f4625071a2244b10bf29e658aa4f9ce9485d0d233ca48b120e6744a8910799c29c8929421e69886da3240441cd1079a2e39c9b9922726189588522e4987990b2fe658ac917584172768b12b4790989651da5494112216e8c8839a25846590111738445c778db20279832cb16742527695a4e8708bf16232259c8392323e2d86b1f62fa174c902d8ee4e49505b4ac3ec76a2612a44c910859de4953d1a222e2c45649f11e3ec8996720e5e848c8f14e1e42e8a11363445647d0b1254648bf124c1)
(br 180
(k 9 22 0x16e77a861965f8ab17238c678b3aa629c41c5f1f6286a78558a74dc41c50d1727629c9b8fb17e5485489dafe53c739472a69c89d91e1c64dd1f1251a734459a266d9b6468552c48f0961047385896e4f4539130a11123248c89d1a24a8948bd1de3846483bc5523e2acd1174f319e0bc1f91708e0ee4184b0ca35c738711e423c16c3f0e62925582195212cbf01f477234858e716454c42c8f9373bc898a61ae2fc0fa36c8b8aa5583f13a1643bc951662f4548478f20bc6b0791562f84e8c314e252548b31f61868f8a1a2e12a418618b71da39c3e8a710c2ac5f0f31ce36c8591327a59c4285f2923c8d22488589ba0e3ccc891f10723a8986da224f4524cb24424a6d93920e3ec36d1717e25230cd113b29c41d1f0f34444445f14727620e9b91f1ae3ec36cd123c41c1e48f2f43245e8fb2263447107096e9e86d8ef22e39c388a1ac22ac719372a6b38779112b459ccb0649e63ec88a923683bcdb2be38c7d91723e0ef36d912624dc9c858a9e23a9e885a2632d2b)
(br 45
(k 8 21 0x14348d3d2621cc2a8b71822c49d8aeafa1229b8aca521824a82fc6d4b4218a4956182494650c138c248dd8244bf3cc1e51111111e4a84985e08f27d6715a26e6584a96e22e3222494f23e4dcb38cb2c417e428cb0cb59c9e877a221265686796e13820d171ae29c5b88f0ab47c5996705c27c618b32a632c7d8d619ec1845cef17f41ca992336d7b0931251b4bd90715689827ab38f248c8b86592a3cc5fc4dcef36c2751f0a711e0b8618db1ac2758313d1262ac3589f0cb2c4798159b660c2e9932442f667a2626250c8f8e327a4dcb08e10454947394123a32c5597e32624a588931e638c9483a95a30c558389921752d07713e44c5f8951a26082e58d27a33c32c7989223c2f5070c32542e89ba261e66d88613a3bcb709e8f20566d86d93e0f2c18919963cc21483a260f25f8ab0ba2dcc98431b5d5)
(k 9 27 0x4893d14744ca48cb08b972a188ba461de958bea7611733d290ef38c45d671110bf3cce70e729c50c44d4714e48d4f12911e6b89e9432b244cb3a3e1b644c8f8b11114f48093b41c34423d112022dc2ad2914e0da8c89e9869b823c431dc138e714e1f63582308f0bc47c9f4e41ccbf13a27a05e478bf12a36c2b5672321f55104311a27ca90b70a20d630c8f1662b42e8ab0ac1dc9309496e29c5691102e36c5f9430431b64790614e47c5f8c32861e644c498692464787611e324388be2c24dccb09193e1a4858c31b60ec418931ae39c798ad0c30fa2f8418ba32c7905b9422a24a8ad0d1584328b921423c918cb08f41c1f5110772b429cf308f3ec27c538cb1ac910ab14e2fc1ac9f0e21964d8679260e22f86d95a06b36cb707d2c44b0770d1142238a913a06c23c271ce2cc20ca709526c16e478d608e5f85b8ef1ae59c738a717e1d85392316633ca18c316e2583bc8f1a21c4658c916635c538e71e44445f1244f45f98320e44c54c238509531522544ecd117e274a48ee16e178888be2766b89b94e36842cef0be958b314d7b))))))
(br 144
(k 8 21 0x711944a95238c1c4ed1c21ac1de45c6d8b70e254a4a2b42e8248d20d232c5f94124639c499061d4128948429a2464348e117a2c4310929524acab2221172344f8a31621d4b907a0f345c9d892a261da7192b19648c3b4fb17a1c26b8798e339c1643bd4944411e3485122e2d6589231864445f85d0ea26c4a89211e8385f84990a5c8448b9474c113719e1e60d6a18bf1b638c9188345cb3835a8e1e68984dd4323230c5c9490ee2247394f27a7786d8cf1ce1dc778f341c5fd3b1071492864dd112769589e846a4a2227093b0b91d47193747c9d)
(br 162
(k 7 20 0x14e644851a227c5b8a112a32c214ad16a1c236c4a9522f42a4478831422342e95115a5882fa218929e82b0b9214448a11622545b8cb22e344838ad38a10a7693d17a2a96103459c948929b62b4449132b224a8c88cb3a5844a4850b92348086d9c24f49d05d16b2c49d92326e3245e9131a2254959531f60d22b2708b14f4c1)
(br 180
(k 8 21 0x12a44c2e92522e644498929561e69e8384851922542851d13741c32c549620b4214b90852b445c89a52968558e32525b83d0b905d3246591923a384254b117a1a2838588ca2dc2ccbfa522a832491444f33cd1321639c8b99117e10a6d864a0e2d65884795a2ac73d110b12e4ac92916e1882b1311a21b69490117e15a15a48962252658689c22b236c68a2216259c9595925245c8986b17e1264286d91a388158a92dc58492a7a4ea2e929de41c2e9732a618c679671ce22e558948e315654cbf0ee4dc2ac419251a28989b94e3227d8898a19b64f52b15324a3cc83a3e2262cc5c8db27a2fca485b9522ac274b11122f89226e19e4ad0709d29c4ecb714135c7189b9f639c4751f0ef14f20e9595b26e26e7d8e32a64ec73888a3e2a85f91f3cca3)
(k 9 30 0xd720e47864956386778688ca1ae39d192b226e8f83251f1de36ce311f0ab3bc8928c2d46892525248c7d8f31b62cc36ca717e51c679720bf24a428c319641c5b88917a1a45886245c564948ed4b41625c849252384358c310a0ef524750b524c288a48d21191249514920c4485a93d1644693a06b96a2185112229c3b8a78c61de2d88d13e1b6739170e316a4748393747c11a1dc431225f92d04796a24c5593d2fa3244690a274a90ef26e3ec6b9072c20aa9485596e39c2328f8e71b67182a8bd2524ac6d8b719e35c7796120e0aa3287792b166164418631265c87a0d612b3bc7716e4044d88d11f20ca18630b117c2ccbf1242465593722250ca4907252112689611130ca7085592928447c839922561de9b8fb23e33cb90e718636ce316c679a247ca38a71ae39cac8311362dc4686b9660ea3b4469491642cca1202384608a9a3222433d2b0a323e51c898b73bc2c4690ef1ac28c5892a4e8a99472524ec9b94f1bf36d17117246146858e3123146ad98f15a25448cbf19639c45ca794729279842c5b36c2745c92941c4f513063124a90a115235c678c317a2ac124b103e8c62ac298c316e218588a917c5c83b8b724c23c5589310a4488308512a3496a256162be88faa638c9b8950e336ca196719141c6448392358441d132457b)))))))))
(br 195
(br 150
(k 8 27 0x35c3388f19221677a4a26e659432b23ec3b5070ef22e504609722ce2e49da3a1ce1b45f9c62769489495a10e324689292dc2a65b8a91822cc5692b24a38c658fb17e21c34467a6e47c91a2628247a4a42c778a702d1c4678c323a14401cb70ea24c4a85d1924044885c95a07c1f437125464db1290db19e30cc90db40442c2acdb11f45c8993b2467088c88b9c2324609da17ea49e60ea24a47c3bc6da8e4ac6b96126e7089299220e4956710b0c33853d10733c21cb70752b42fccb1411252c24645594326e7091f13e3ec8f0c90a94a4bf9011824ac47ce11663489d8e32a6c186491f0c92acb092a2524ec7396b2b238cad94128e42c565532922cc7d9232567689d91f256a785f8679de2cc68a262d83bc6b8cf23e4ac8b9c25243888fa32224464910bf41c988ad1072e43446d8a913e4645ca4a4046596a079a2ea98d705d50c33d372d626e8386d8b74a42b4b911332cb1)
(br 168
(k 8 30 0x2a67989b9252262445e8c913725c3f89cabe4043cca716e59c7685c95f1e6949192a62a68591d36c41cc311f39c19f47cdb306a38cb1372ce41c8f9f62fa9d93715630d070fe56c7d9772ba57ca989b2e23849e941216252a789ba4a2169889d91e2768f8c128e6886d90b35c23a23a6d9791723cc6b95950c9293915f1e6a78c114f444738ab2e64649b9531292a657d0b139286a38a79c64c4ef0c326e4c49da922e642c444c30ef38c38d131112764e49f28651d2b)
(br 96
(k 8 34 0x929432aa644325c9332286c4879a8e684b59671722fe9b91f0f34ec504b32f22868091909f48c6b891a1612547c47d23316404e715d2867d892a56189316685171174948592b32c28a48d172a622e98895202464c594f1173bd61077a3e1de2b6316a98fe645172562e447d8911f57c4884faf288856c71a2e48c8f8bf0b332c4c5430bd05d1628b9f624a4452b20c445070b89114aca09534e48e89d9231e638c9b8ef17ea4842cef1862227d89310e45cd10fb1de41d13)
(br 51
(k 9 30 0x3251138cbe9190e71de2fe8b91f4942a52b159292428af8bf19e3bc8f9130a9494a4b12246b08a09710cb585370a9286568448a92928386790717e47c8c8959da324a0892a6e5c8be9230e347c959192922568391317d42c1524e9792922e436a762161c2b0a6e3c89d87791f494385370bf32c57471123344a792b15a286988898b3b323cc6d959246594af93b4a416291a920f356491a8e252172cc96b342584aca0e2564c49ba02a18b31865ccbc8d72b63ec9194f22633c8f87991323e8c88ba7a4dc2fd3115a13145ccb0cb4ac4a4988b12264f49b92b2ce289490ad40427ca10b141c45c919a23c821d170b93bc6da82a287390719e3b45c91d0ef4a436c61a6e384599192624f46895b1f623ea38444e31ae41c4949892928e0db4a55508f4dc5696150c659b30ef28e1dc4a89b196584c79e657c0d677ab62b250cfb143276b389db228b894888901262464c596726e53caf8b32b68f8ef2fc2cc8b93742c093276a7a524749b8cb44c51d4916715a41c8894723e50d2b14128a22ea18a2b2259c59d071432fca48aca8e25224c559b624a9e8329961ae3bc839732265246591e17e44d611431c69b8feb48689671071ce53c94a562fc8995909da0e2dc2dcad2ce11e718e72be51cdb11f18f44c959473bc1c2a288389f2e4c893118633cad96129e28e77877a2639c5b877a52284718fb3cd39)
(br 60
(br 156
(k 6 28 0x11d384499311423247692918656c4a8ad2ce2768896110e60c4452329e22232498a921b63bce31074f43bcd11f632ca9857d234ac23e79961262464779530db4a4bf0bf1de54c498cb25648d13)
(k 9 31 0x27a8b93b1b657cb38532921dc53888a8e35c45d2312539c5250723e24a9b898a322322168895a2fa4c47196132c444a981cea9979444958cb3222e471a4a28e8c9012922b4b08385614dc4ec7d9791ae464a492b23e2fc71a62038768c9117444584e122647c3890b23256497067a8635c8c9470a62e438d2323e39c8394919642c95898a6e3f84389f14e11e6b865876a2236c910e12224284899e2629e86493d3ec4c5011ce1114dd07125524174388b390a948779614642767988547427423cc30e22c4658e71ae12c7d8b30be1ac45c871362487d9251728f8618ef1a28986491f28e24c88a560bf16c488b91864648094925639cad1550ef13e8b9191ae59cae8a71ce57ca793b058a2e41d250c93ec494d119622236c689222ce8e9010bf1962b48e8cf0ee59caa93b14e57c2f88f29e98845d372fa39cac93b11e4648ea8e13b53ca39372d641d0b0e7524494989074f42168391128e50d2b07d931232719251728f80e2521b4779672765f51750c6b95f1ce17aa39010b11b69b86da26216a78659134ac4c49ba7a2b44dd190f347423d1f0949623247391f2324f49b89f494404688ca08f50c9109f11736c7793d15a718778d12e441c95a924b8286478e31868b93d2023848c91d29e14c85883a6e2166588e93744c8f849a560ed23c8895a0e223c9b8cb2564f4b08b314e162328ad1742c4af8d710e2344a8a71ce53c7d9372264748591f16638c6592b27a1c45689224a5c883a923fad21c22b22ba429292fa2244e9691222c42c53149436c8f8a62468c89495a1dea48b0aca117384588ad2e427ca10cb2fa68901129092a2e6448c94f27629e85877a3e708cf1171c45687097d12a325310db244a4870ac240447d133cc4042c52941d45))
(k 8 25 0xc48ac8892e232c2c91317e254a0a8a0b2a8a988e12c432d192921e64a4918751ce5246d8892823b5250b8a4a5249109528436c77972162675011232524c48cac217224a8c9012b43bcd11450d13b480a0e23e1c4655592928880b68b9622e48c88fa561daa490108b8b65249586d44442c948911722a4db0a913668842d372622c4ad95f29e44c8c93b28e39c9591f3841961a45b0ea22e4692b0db4444445c9221e67d86d2322dc713845b4a4358e31ae57c7391329e3ec345071662841d51f0d1444809311112548c9491134ac9e90a0ac952588b911f196709131860ec1d4709a206936ccf0a11722a45906193745c9516653c1a44a4a912a4c4599da1a23845f2325242dc88a56248588d7034a526d8e10ed44c5391f2562869e82c5294943ccbf2921e68c8d13bd69))))))
(br 96
(br 107
(k 6 23 0x4ed43246404a889516630ca091919622e858ef0ba5e4a489da7226e7d87520e0eeb08908b1023d2151495b125243bd19272242838919ce2468f8972f44e4254e722e125110af8fe45d1d)
(br 63
(k 9 32 0x5e9928b8971f67989f04d8ca5888304b9568896715b494195431663441465592528627cef14322295892a2652447c8b91113e50c89a0e14638c7994122654ced15310e9185493914741d1d0f31de10e55ac208715641c9c9e60cc898a19c624cbf11d1f6344908ef17a2c4475a913e464a495f0a341c3b5134dc1c612e5593745c89986071a863cc3cca1a422fd1714144c2cd230a34742a4689072dc5708b9564dc7d888a0e4742627785fa4a44c8e8ae24c91a1620e20e8599609c8ef47cf312345c769251f61522f85ba164ac12a718559de888719961e63ec95a0e21645c918ae738518af81dd171527d88729e26c5f90b32e798548c923248c7d91d2a253ccb8c327220c92ab62cc6888b9de38c2991314541ca48908e31862f4768d122e1c65b8531de9b848ce723e41d6710732c38c739071de32d2b0bf26e48c9597323e59c8e8831f641c65a86398a384aa2e5cca78b70e350cb095f14e52450d070fb4e48c8718ab47c54ce10b124c898bf1962929191e0ed15630c7510a1445691f10e24cb9)
(br 72
(k 7 21 0x1e64c4a39371670dc3bca32864ec2fccb11738c45cfb16647439d2b0ef47c24a9594522e3bcb0b221de968b38ef4e4574b39171de8385e81b8bf1725f48096145c3ed0723a4e42548e94e9e8779071da898838ef22e2fcd1)
(br 51
(k 7 20 0x2ad2b1de42c3bcf3514478b90ef30c4accb2c229e7184a9f62822823cd4509ea8a9884f5455f439cab1312bab08988e3404384b0a5a1c62ad111728b83bd392469b88b8ef05b4ac58a0e262504a19232761929b871a72518858b0a0e50c9b92328e29d490e71373bc658e323e5f8558bd1f66888b90723e2e4558b105e2cc708e317e1f6a485f10b3bd6711f10b3bd13)
(br 75
(k 7 18 0x2c4f31dc858591da47492972348b93b4588a10c32248e8ab27c1648e92a0fb23c6190b19639cb08f32f438c38cab1725182f51f11e6485c8e34dc42c62c838fb47d790ef23e8c8858859de29c5e96621641c7794311e2fd490c316e3bcd1)
(k 9 31 0x3ec3bc4ed2b47c8584194948c25458a5a1de3588711f2fc3bd130ef23e8385b8859de6889b88f9f632c8f0bf0bf134c291d26e8b87691328651c7096b2c221c27c5048745c50c950e71de2269290b2c42f50751450c9591f0b722e718cb1f621c5388b97e48c54d371115e4a488895941c2d6ac8a32764f4448cb29241c9b97939c3cc45cef20e3ecb91174743168f93729e585194840bf276908718f34c49ba2e48c2f885a9224248d5f0ef28ca8873a7226e53877a5647442d471f62be1e61f6d0a2e1261c4588950ac57c8714552448ca30ef5842fc50cef1969b8508872ac3845591216e8e8499721e61d4778ae4f88f12344c39ca18fb2263ccb28c91da2f44791d41c20c9c8a72823eca39110873cc4987093a23c8385f91962c3bd370872e48ea3e1173bc20d1f1925249191319651c3bd0b0b110e51cf310b12a584a70b73ec3845513725647c438571ce518718f32465249b94719232c7d8e72a48e83cd1112b28c8f9611723b44791d41c49073a2e48c4d883079a2e47453d0716620c538b7136124fb0f31ce504649112861244e91d20e8f853b161f68984c54542d1f2b6524c190b16622e919af2865cc4195f05e17c6894716e43848cf31da1e6a997e12123e41c4d9e613e859de0fb53ca192123ab083852127642c959491a23bcb91310e742c3bd132724745c92315c3bc4848c96b1de41d1f0874ac9193b2ac27c23e599ce3bc5c9492862269596128c27c28ce70fb2dc4ed1f17e3bd371371c259ca78a72765245f98b21641c8f08f1174ac8990b0e73ec8e92315f11e20e7d9372924648089321651c9d93e61841cf321644c9b94308f3ec2f89d96628c214d109f2f4cb0b71172fc2fcef1170ae9b8928a63ec618ed14e2a6c59672921461cc77883286a788f153474e307d9f))))))
(br 150
(k 9 23 0xa9966344a1868a0e3bc324db17e1a24c4ac94120254c5592a1a2b08ae91d1da1ac7791f27a0ac2fc92922254498cb2a441c778cf22e5c88b9012322844893113138445ccb0e11ac5649897e2523454127a2549d0a11072a44a9492024c4448b91a24946596a05b1ae32ca90ba2546482d9a21a2508958db4044496e0d2404ad11731648c6893b226524858fb1174a49b89b9ae2e26788b99641cb11130a13445f8711e61da3845591f26e54879a321c2809411121c233ccb0db232224750d12541ce45c853242cc508a91de718bb9471f64ac9194f23e33cb91010ba5687787096e45c4a9070e14043bd1906d952388838ab3444dc891431c641c6796132c344ca8ca1c22867693735a41cca949282344658892024e8708ac8ed29251c4e8ab0e2284689529284a49f23a3bc7186925647c9d91924645ca08e12e4474b395a369a22a45093113a1c4768b911e152798892b24648083495a2549e8719372322a45ca4a20e5f8cb2d457cb597710750cad92b19626e9d8e31e635c7d89b9ce48c4dc91a3e518838f31072be35c5d24a62c41d1f0db2fc254ad2860ba678b92c467)
(br 168
(br 51
(k 8 22 0x4c55d14323e5c49296b1c22c4619a21a28588f96611f2f53b0d16443ccbf15f44c76a8e57c4451f0ed4ec4a51d2c22cc57d131254dc9888fa321125b8a293b2fa584949373844a4c799b34e2ac5e9711c228ca08b72be5acd113959c286929112523b46189714e5ace311f39c6b89487323239c498a71065acb08d11c21fc5f8b319e859b628e42c4a4d38d144c5e879a3e23e16742d294dc44d5b12a1624a489a322529888f9c677a8676a0e4f4538a39861de428b31a26448f94533a4e4568708e72324445ca4a27a6b86b99614f57ca38a397235cfb07da8e42d6710b44c4449d9134dc47c708cb38d2b)
(br 63
(k 8 22 0x8885c8bd1a22cd8b11f23c39c61a6e2dcfb1e62225587113e39c224b71362b4678c3272a997d14332c42ca1ac214236d291251f64ace30b72520da8395923e2fc7797d1622a66d85d44c27c485071b62dc5f85fa160ba898649961b6798890752b44dc9521417a948b91862dc14919162224b50838a79e642c898e74a450c65a6e13742c4991d28644c738db1e6518ad107051a6e859131b64788592b35c51c9b8679f6a981dd5326e39d1f0db226384688ef18620e678650db2c4468ad2e444cb394f38c7902dd112ce38d2b24a2fc1f4d11ce23e38cdb10b32c59d131370bd47c95a86292162a395b24a39c9b8bf27a26e8591314336c36d1f12a83850d4f2ba3bc6250758416e6d94f28e23e5e9290db41ca48c313142c7d9e62ce33cd38d72cc55)
(br 75
(k 8 27 0x2cc9f11e56cb593b20250c8995f11232413a948b11226d8a71ae464708a393b3cc4ac6d8f322277865855a0e4046b8f34741b68384e9de32c808c91c24644892519e4c46b94f2fc3ece309d22620e958bf16624d0b04fa0e256858ef1c624ce70d10d15145e9371c68f8449370db0d12c43189f0b21b4468ad1662f52917e1de322958bf216a488ea021c248836c9f1e639c5f8cf32449464a321de4dc68a3e142b088991f1f6718688b323e2c4469722a8858d71a229c35cef2262fc3444f8ef242838688c92dc494619611ae27c6789115642c569b638c57cf30db13e3bc489ce1123245c8fb11d3451f12923230c4984d2022448887d13e1125e8590ba3845c96a2185e8db1de3ec285072024648e82b891146958649490a653c448e11de2cc539190fa404b08ad1f62845e8921663287d91d3448f8778cf1e62b4b90c31ce47c898889f629c3e8899c21728e8cb20234444ced48447c7d8c338c79)
(br 27
(k 9 24 0x1a2284808865848e876a6e4445c8509c21de29c3bc4756141ca38b09ae12b10ce70ef2563446d9074dc91070946444478bf24236c8c8f316e51cab09117a2ac7d85196e30c47ce738c3443447310636ca3a522721422c91908722449850a221445c8399c251c0d03987d10e4645c886194448511241e85084889f324164b516e19d485290c94444a45f91a4645687791211a5c90a1de2864ec4f8bd4a46b95b2a62fc8c88393b2a6898899f64c41728591114341c5e8fb1ae9b844d072ce35d2b2021b64ace70a71a25ac9d8cf28e35c7d9071262dc7388323a8f83b96611a1da494b12023287388ea3e718aa27a2229591f0b95049d8778d12d25c5370ab06521c36cb113727c5389316e51c7388d4a409258a6225644d191291725090111f222708689124e842c92a6e226518b714e4ec4dce72d624a44489a561dea18509ae5dc4a4648429a236c5ca0e10a39c4f8cb2163cc499531f621c58a8e1c22e4648d720e5142da3e0f424c345372c25aca29491b623ea194723a1e69d99111f44c47477a0e28e36c8e9432329888596528e39cb3a5648815c9117e1da478589722f441d493221c2b389bac21de13e8f8e738c615590db4a4085325852e2524568d12c22c45ea8a1b620e3b89f22224a688e71f64ac4a8839921925b8cb11f3cc2ac4a84115a2c86b9672cc35c778cf2f45b0a1a0e2cc8895313b47c4ed0b1374f44a855a3a17a71885a62216a488f9493ec17c5accf23e959462a972484498ab276284678b29e632c23476a222dc6b8e70cf5049885110726e1dc4393d24a0eaa49651261664687d2764c44a9620b14451f0769724882c4ed4648085c91f38434489275b7)
(k 9 28 0x809190ba164739310a2262769110ed2e4284e128e0e21728887d19228c768a19f623a858cb1b52ba8396110744c27c6d9074dc47c8c9014c41de5f9071ae39d2513b216494325073449101f4a31622e4568862245f8db28e94836c689221c22c9190522245c90a0b1224214688b115a9491f2924642d501222384214b90329080e23244d8ad172428890c4288b30851b6254630ea21c384a31621de39cbd1243444dd252fa4ec3b52b0a2504b88d141c5c88707629c27cfb21624c41ccf16e162888e70a223529094a8616695ab217248894a620e742d191071da2dd1311147c3bcac8950ee2dc468d72848088f91138450450ce12249d13b0953ec9587391942c33c7d0fb3443ecd715f3bc32c7da6e17256873a022163bcbf2c223ea18618fb38c47ca18f328e6d91311109f2e4589470ee59428ea19b63cc448910db3243249529e1da6889489f4ec5151f2021922e51d41c790db2e656c5f85713e53c949491c6344af9671961f6738d721628e32d2b2c218623e6d8539e634477a0e1b635c5f8fb50c11a9490b0ee8988f97305b30c8989d9c632c404e74dc284948892ba2c45e96e0a193b292948ab0ee4f4808952223cc6da0e20e538bf0b947c47ce30fb39cb084f4d7a3e524949391865cd5314135c41cb393d17e36d3728c55)))))
(br 78
(k 9 27 0xd48a0a523a8bfab62c5212764f46b94511738c45c8d12928a644d68e323e4ec9eb1215f4849b93b28238c589da242b89652624044a8908a29724ec859655242c432ce10e25c491925090a4a41cb88e13b4569521c2448348948d12225888915d3843a83bc38a223b46b9250db524738b7202224658889793852125c4a49899511228441cb12fa6b4b89132821452c4b91071d44690108b996708282a29313b4bf0ef26e47c838890ea51842cdb444524238e32625e44a8591525c45aa7a338678ef1ce4a465a320e1113514a906216444c7914625457c7d92319e39cec87535247d2112e2423857927a12e448a7a0223ea088fa221125089086d8ef1669492321628231688a3e5c88f91346426c6793d1b62cc54aa67981d5111b6344449651313b4910445311a2b483451113e36d2924a0d226e5888d2be35c7391f20e0db2a657c50a52a296127a5490129228a959232322244dcb91691e632c889c22463cc30cb70918d28885b9da2524d888ae658439c799960e41e6779420d21d4590b12349289e93729e56c8992b246246679721da8c8d720222457ca19a12623446b883232224e1484256a2898a9e54cb0846a4a44c9e9431651a21d4598a92848f8b89114042dc34a821a2524549da48c8c889172152246a18d1031444a09c212b1490eca0a2232c6d9591894c44dced15f5cc4dd231113125b88886db4ece87091222232c39d551173ccb88590d1285290799625cc509012b46b8b8ac21b61365ca4a9083e2c2464252a19524047d8b92be5044951f10b4ac83845c7d2c4918548b20b2888444b59625843a925246688a29414f4444a292a28a4ad49125232584a488ba1648c799112b2504ed19c45c5246199e41c778e317e57c222678ef53c6b8619ce1c68f8689961b6708588ed1968988f850cbf11e57d171de7984ad111963cd0b25d99)
(k 9 31 0x50caf97d26e2fc648af9b659caa88f8f319e39c9491319642ce10e3644444b110b24641d490b12728c9611392568089b91f4c452438d2b4f43cca78c91422c49e9011728b89888f9621173cc9590b3848c9372be152838a9a721928089513752430d235142fc8e8db22623c9192521632cd105c93e28a588838a61e6768892b62cc6b85697a1de53895067a223cc5e9421ae45d230e132c80841c8ba2232cd1232908a1883a724dcb391d0aca2e718bf13736c2ca9cabe1966889ba1626e9e86890b5244dc70ac20fb1a29c8c9162384ce9252264dc4e4ed17e464b90b1129162ac95f15a2b2738989e63b46d89517e42c9b93d12944d4511126e51479a4633856cfb256174be861a523b46485f2d62fcaf8e11ce13e719191ae1ae778569b60db4dd0b0a19b68987da3e28641c948e347418626cafa2e23e9e9e6256256688e319240479a924ba52a2a9e554d39973225f48c91d23e5cc7d88ca4633c6b8e72be44cb38798db23a47c77a0e23e5188996122246491a6e24aa48565114ac9e84c48f9e65cc8c90b30648caf93d2ce28c8990729247495b121a2444cb0e12e444c14251a5648c8f88f0fb34459cdb11354c65a722862269b9392b453c798fb0fb28647d5314f49454d610e138c808a29a22229b87d9072e424d2b0ef1ce47ca98a9a263cca313722e9188b8b12b44a4cb4847f))))))))))))
(br 70
(k 0 0 0x0)
(br 96
(br 87
(br 113
(br 119
(k 8 22 0x55c7927a5552b10e2328f85553944ca186334e2e24ad5b13615347c16e47d573cc242799ce1da569432aa226b1825afe14955d5b0999e64da821532ac95a9e23e4cc4cd3959c2965049e8632c250c928ed2cea9aee14b30c47d2112259c2b89712b2dc2d82c88f12e18cab2921e6738b7ab629255d4f1212e44da220994cc5b890a265dcb592b11f1ad3f11914329628ca98e734e9c9491364cd371112fa44c3cc4c85e9da5849294322218c43a822b4aa86b1114acada4e2e20a3264264ed39d1b0ed0b756c5388f0619412a666d6f25629c7688f1fc2dcb509627e2b45589126c28253cb59ce20c3b82594e3b467d772a62d450cc308f2ac9589096e0664da96256c98798a7a9626d331412a666cad943136938444768e116e20ce746d23)
(k 9 27 0x3b4b7061a4663c4b96726e4cc8f88f87649c4456b22623a738a99da03190a769252661c43289626e4d8cb1530ba7da420973cc3e9012324c88989c96529e1c4ba97d27e474808b71524644fcb58a32ce55ca793305d39d591111c2a88489f62729b92d2924a84aa4e9587084c91915212a709271729594105ba3a47c8887917216480a4212c1e64a89923a4387097e52477097a4624230cb793129e25e4989722258c519334ac8f86b1213b44c93112330ce112e59c439112a227ecb83b0d62ae8f8ed12f2aea18499332a41d47f05d13230ca89432321fc359972663b46352c59c4b87690e5f89191f46c4d8fb0a09112645493f49c44449ce70aa3ec359710fe46c768c3136a49661e64ac419011ce5584c82dc909e648ca485ba3a24654a4e1461129087927221c919da24e1e5112b207d8773cd530994441328ea56266918b3091a962cc998fb1224653f2368f88c888aa623a958fb1e646c9304a9373848d8ab1266188d85b1514aca184496e18646ca0b12282186919322464d83fa26236938709522025951902d92b2b624cbb8ba16a1c8bb9da48c26d8b12b29ca191f14b46cf303ea564849283ea322a461956978979574c45b95529623cc39330724ac5394f54c464b312f59c9f949167256b581ca3a24e258ac9f625e5484a8910d621c4791d1522dcb59c24945f451a3624e768a989ea5652c8d841a4e3ed2339cbd))
(br 92
(k 7 20 0x51a2246c28c993cc4484f8fe51c1149b0d6149264ab1e54921c9393708745c4d91f20e1ac8d9da156688194d11e689876a5e13e499650b31731d49391f15622438a3a10a494389170fe27c3296e1127d81fc852a426cad)
(br 141
(k 9 28 0x24e17a2ccd725e1e6448e12f24e48c85f4508b30be6b92527a1acab8bf2a41d49913f12612c3991f1623245491921c4bc9c9da03fa2e6b96e0b12921aace14b45c45c9b10e4dc3585890624d2b0b132c558a8a0e1514f445d2f2724fc5994b222524919372866188b86b97a2dc548910d632c49cb3266166b39f617a28e9792526659c768fb44c4744ad11112464588c91c248c8996726e41c6b8bf1da5188b8b717d1314f4aa91116e25ea893911f60ca59493cc51cbf0b72a430c9ea6659c53d2713944c83aa62861c44d8a917a2fc5b88fa7268895830c731fc4983fa3a192474fb09997ac6817a648fe8b80ecbd0dc4ac8b9c21ac2f51313307f2a4498372ac3cc4c84c9c25a8464ab292488a996714948c23d2f28c2465e9da15f24ea4a221391392dd1d15516e8883a8e22aa5e93f22e49c4e45ba6223a3b49892322245cc309924ea484c952689ce08926279827e3f9c21c2798739673b4385334e41d4d108945ca48b10919c28c84c8a759c7693116a50c8f93f25649c568d726e2cc5e99514e344a7832aee20c54c9b09945c7f0a9a7239ca4821244265570990ea2442cc5709939c689171061ac7689b1e44aca896d2864fc20931352554be8ab0620e44a82f479664b1444ef)
(br 85
(k 9 27 0x6530cf31122e86526e1ac464cb1342f4b112f0dc498991221c43e89b14224e8b828cbd2dc54c4d8fb11927c488a11328988bace196a484f8c60b73cca911e1866882a4f31a25f83b4bd0938ed224fb0fb2a48c8990959532f47d08c97a2a5371071068b845041a26318a98e12221f497af21062a531054927484a116f24a4bc318afa8e2a29b93324e45c2248ea5628498843a2252444c939da22659c3192f20e405791526882f47687544c808992923848892f1a247818c7f2562844c91930c54cbf39c49ca38ed2a230c3b93d12d564958769464dcb09312421461d5110992fc2f5490a145c09f484892225885895208f51c989374640e6618519da45c2b94703aa229087696a26e3f890a262fc58cb10ed49c5ba460911fc938ed08f5848395722227c989c21320991dcb0a724f4988e119f1123329c8331114843b55116a1222688f9c22c8909620b28c8bc8451222c44c81f465084b0a9202e8fa284988b22c4e70429da2c4a905913625c8b93d1863b45a83ea72106164a30910e45497a7987391911312b2644791112b20cc196351c9b823d4730c444b723e2e2584505273b4708a91acef)
(br 43
(k 7 21 0x166918618734e55322e51c0ea478b126eaa86193e7782d8761864dc6b25e49c3bc47a260d656ca30a59de44cb709f2425b93f1922ccc32465848b9432662f42cd270e27d83597e1ce61c7d9e60e74e4a396b1524bc8b9432c256c799260ef1cc8984b23a404489471263243592f24e28c328fb17e2264793613645c3b96b0d61d45494725e47cb08e11de39c598f316e24cd70fb0d74dccb)
(br 190
(k 8 24 0x478cb0f24bc5b89b1c220e3eca79e604f8a99322dc9193f30c734ac41d7909e87945cc908f44c30cf30f253ca389314648c8993754c3589b20e324bd232242549271230c945cd70fb16e688b30959862621e66188f2f24dc8c94712220c12a24c7309659ca791326e2f43b192a992715306b18ca312b48c20c545130d630c5b079aa64f83592b2cc4ac52cb32a4264ac88f19213e5b8bd166242549f6186ad9ce08884f49892a21cf354c5984aca8931166a996a2dc4ac8905b3b420d411591ac908e623c23d470ad8e623c689192425ad2315344c05b4dc5ea465648c86b2a255c9892720e4cc898f31111e644ce71533b4a302649f8892324947354c8992729648c3184b28e2dcbb8b126e4d9de04f87f10752ca1aa62dcef2421213cca923251c939010d64dc65861a2624c45cfb14135c2f52f1da47561)
(br 101
(k 4 5 0x15245c8989b9921867d8f3)
(br 176
(k 6 23 0x3cc9998f1da5248c94128649ca396b0e148c45c549432263cc76966a99373bc9788ba3a3ec09545c9b92120e3988f1133ec3bd6b0764bc2dd1d2023b4c312625e4746b0f32fc23cd7)
(br 218
(k 9 22 0x47c2dd2b14b41c5f8ed15b2a430d331cc49923226344359371130d127e4854b1c24ac9192722e1464f8a91133ccad9ce12b39c6b9660bf3cc6889926c2a4f316e5dca391752c4f8e12b64dc12c4dd2b2b60ec5ba7e23ca183b33656ca386713e4855930c18647ad60d63cced0f325630c48d371431aca38b70655ac5b02fa5616a7086528e2dc768632d64189b9622a630c79a2611e11e3f9661321accc86509627cbb94722e2c49b8b326cef09ba2e39c2f4b70b12a4bc9391273b439c9911113913e739312a22c45e87911732455ca90c95655f0e715f1cc618a124a91873a3a0992462f4e70b12a439c549da49c2644f8a32dc35d1d0e712d99095152799f629617a25648c48d2514226e769863cc4acb712b1e619c768958d62449908f2c423cb3226778931131134ac918518ad24e44c489de146418a908f152598f32b6738478f326e324548bd41c6b83ccef2ee41c5f94328e4fc9392f1ae4dc9b09c9321a2768c91661865e84c8962a6498498c344439cf33ed8b)
(br 204
(k 9 26 0x53895a3e52c54c8b8c39e60a730c93a225ac5b8ed24211e5182862d82da2261a6e22235823cc30a589892a50cc31461ac549192cea99c22c4ef13311e4dc45c47ad666ca584523a4bd070c92fc5bc83a262b6598930798798799de958bf1cc4788314660c498a58d6146598a986b44c93814c95aa69196f15107312323c9789316e4fca8a9623a83859a2e20c958999e62d861ab6738518f32ee2dcb28c90961148e92f0f32fc9389326e4d89b9ae16e23c4184c92a45c5e89c9521263888b95f3cc2dc89a8649c4d84796624624cd709f256518739331e6259f61e62823cc5193f26641cad92107612ca1aa61acb58e661877936266228399f644c4989996b16e1ac8992720e26c8f08f2cc52d2f17e1266b835854ca719264cb58344c34cc7306b2f4c393f24e186b788991e0d6418a59520969182a47f2667d84cc4b0d62a4938f31f659826e70a964ac548b70fe2227d90716c23c45d071e64995b39d8b)
(k 9 28 0x16cc312b2e214130c8893f18756c52c6495b07d2dc45d3f117554f32ce2469b895937296838919333455308f96e28d6b1cc59821c5197748c6191e26e242838a32960e6959271ac0871cd530d648c9b97e0ed3cd13126089889ade4dc7091130c8f27e27c4bc838e645c798a917f0a905a61cb195713113e2a46524e2dd532ce44c489474ac226478a320c23c9312b48c1ac4792b2cc22622677a9627c5492b0a917a8391708f0ea244b308992b54c549062de4ccf316c30d5b39c284f325610c2387714e1ac5194b0965ad5324651c9391d25e32445cb116e24c5993726c4dcd709f1921643b8d11da54c5e844c6517a20cb702d4744e4711372a41cc4b15324c57cb31e649c07f27c4c8c3246564648169522dd5302212a9b854c832f459ca31511527992708f2cce73ec39c1cea98998c64785048f3bc4dd471922867092f23a45c3ec4b04798691844ce724c5487d8932cc5f84646b0598fe2f4889170e241c519f650c5b8889de398899333cc48cd712311f058cef48d5b2269b839b364bc1cd4b0ef5bc1cd171522b6798a19f623c21cbf070a963cc7d96611e3ec9307335c5b1130fb35c4ccf325e2fc5989326da70c32961230622dc3cdd52422a43b8d127e56d531cc30c32ad62865985991e0965f84788ca6e35877a261190e65ac35e47a2661895a462a41ac959272cc45c52d2328e4bcb58830b31ac5b04aa967995b39c296479261792b2738a324e50c648a91375bc5f94b04b3cd07079a2e4ac8394b2864fc9394725e48c4993726c1ccd705b98655c30d111da49c5986195116e2a45989339c2a4f33ed8b)))))))))))
(br 81
(br 119
(br 136
(k 8 25 0x3cc859731662864bc5597338c50c2e4c34dc98855abe26ea489ba0e25e5f8e707526e2565c8590752ac478bf0c30f2568b30ab0992dce30b924425eaa9492b2738719061715250b28209a0baa992127a25cb58e728242cf30b316e59caf96f17e18c3b52312339c4acc312b3cca19414e43cd0752c6b84f92b12b52c30d372f257c5bc9893d28253c4795f2cea490706742c42c911062463a8970ab1867981ac8113e20c4b8ab13a2549b9312dc14e398ab15326e619570ce2e447a7221656c47a8606748c4d9662926b88584bd551ce2ac991390ab4ac8f8bd07e2e4590e71e44ad491e671ac6075524262a49c62c44f96b09b2649192f15a2923c93717e50c958d749c10e4c87f4e45a86b902254e72ae4c4ae89c9c23445b8a497a2925c89c9da53c4c50b0531a22d53724e4ac14e488489324ac6b8ad4bc49c6b8ed50c4dc9892b1564bc5b9432c51b)
(br 133
(k 8 24 0x4887683f0ce5f89991b1c22929894b39c3184b90711223cab9192fa5ac5e93e13e52c338b92864bcd089d1c6acac64dc438ab92d0bc9c29793117a4dc46d490893b452c8d952b884884894e5882f49904cac254c9f23621c538a9172464b313310758cc30e31575644b54b14b56c4cd8f15953c4bd711332c45e91b1792663857d0bd15329e5ec7552f2364089f4c4504988a0a0e76898839d3350459a922f241c7689744c4f4a4941073902274a989f1c6989132de5dc43ad6284f3097186266738870ab41ca792f26e464548a72b446421ce11ce50caca4626e50c999494ad532ce5bc1d543086134a7840912102718bd1315f45395113a2e452caca322625885ea362829192f26e3b49596e16e2ae2acb88618b92649f26e29c95895a622925e84492221cd1)
(br 145
(k 8 28 0x752a63e8b11b74bca489f14212c8117a0ced3977156254568a113e61821d550fa7682ad6f67c02f5bcc31642dd4311e32e204978650b250c3e88f156218a1b0602b292618fe0439c25b9491da27d4f03e96e096a595313e1fcb314b47c13612d4b13e2dc55ace1862b45893911e1365994104b3b479a66095112618a111e2fc1fc9b15a244318870ab27c4e86196250d37023d4b4e42589d159494799ce2c217a4cd3914e3b4aa8d11625251b08126e52479850ce130c2251b0e12c44f92b13a6b80fe708e709b504b30b135c5f8a115627d27)
(br 151
(k 9 27 0x1c6488a9a2621c4e4ab18635c8d8ad069c73899aaea996d17b47c4e951162ac8a780ad535653111946c56455b1e13a63db314f4ac54d5d14b186574a8ae20b15f5410b1484f30ad0664812ba2c4aaa825f44a8792a62a45044d91f1522545386b2668c9393cca191b256162b8b420ab1861565543190724e4c95d25621c5c54b31e2724c5533cc4f91b12c5542f5390ce2b46b8c3266484549595ac68863d4b2661024f899b421e64b49e95627a4d8b5a32504204910874e45ac71a564d9570ce1c69585b0ee23c4e47995614e5995f12b44ca187992e59c838798a714b38ca197e2c64f82e4a722654c598e34cc12c4cc5b2721acb38ab10e4ac479435ec2ac54ca59c64e44784093a59c9296b39d5915712b205370b59322d51b12b1e646cd7035aaa4b48c89d2b65044b51b49ce104392b554549131ae6548d9191562f4275311a22c6a087088712a9c8c193e25cbe96e1952be29c688f310e46c958e31225c8891ce2dc589590e34843448d8b313e9c84e4e3102584a097a24a344991590b94e44f8d12a439c588b713e274b09414c4ed)
(k 8 35 0xb094b26244cb893d3425cc5ed551555dc5752d1575fcca94f2be1774c57d0811191364b5592fa13e988b796e2ae4f4a5a5621c39d4f131296bb9c20811525391b3b43b4a8a3e25652ca48b741c2c2708719614c4d089f1625244c4b349c4e4384e74e44788716227c5c93d12558c2dcbd15a204909552fe07f2ad4f0833b48fa265bc0568e738d6354d270915242ae738872fe584aa8b760c49d770b750c47d5f0719ce52d331131ce54d5b1ae2661ce8f8ab2ee58c6b9862aa2ac73a0e1864d81c6999ce0ee4f89704ba665f899abe2cc5584b4ab2dc38c99a42035b5e56c4b8730be27c3f8b155c598a898639d1f03f8b94cc5b8962aebf8418ab5dc438d715725a83869d331ae57c9b076a5aa78204b58719062444b9561144a8b513e2b415673912524224ed2aa0664d84b88313e524b31a14b4338228b3262b08769724cc6ba4e79839ce34dd41)))))
(br 104
(k 8 33 0x1860b727cfb0a495646c4783c97e30cb88812a62cc5ba161f62fd2309c93e2a86325a24c259125e46188716a2363e86709f27414931202104508452222f40fe3395d07d20c4f96d10e4c88da9223a23aa48ab93e494979311494044944ca229387692223a24a1fc5e8932365c4992424e45914927227c809111e413e4485049f2643e84c97e2ae4948d9221da4784c9371e45045251d5441e5310992f50b15113903fa3a32cb690b2ca49c8d9712a63b4ab6245a8950ab274149010fa164228bd0f2389ce0fa1ce7695210241cb9)
(br 144
(k 9 24 0x12b3cd071f68e8e11724dc958a12864ec7196b11e49488a5e3b444d1f0989551fc6593929e23c3a8aaa3e2749d93729226e7d83fa027387196625e4dcd70c323a404a08d72563844e5132c232c97839c813cc2ac4753723e50c5b92b41d6f07f0559c2838972fa7381c93e2844d84e9ae7984d99650c3cc6b95211f2f4559c61e61ae14c1ca329d87393b2be898739da16244cb308f9e695879a3a0a91024445e8972ee53ce71394eca19f6998a58fb2a64bc618d726e2e45589b2c250caf8559e644d231072fc5b8ab1fc7696726e44c7f2d613e919530ab3cc9d9ce2e49582b20dc3aabe2fabf9ce7d8b312f09f1fcc30898fb2462fce72764ac4987e1e63ec5f0798fe2f44983fa267189790753c4449790723c39caf94b25644c57cfb2861869d83fa6e2fd1f11f25e23e718a4a6e25e8c85f8ad2e49704ea5e4dc4dc549f64ac48d4f23e282839ae3cd1f2a62c4a09332ce4bc05e61a0e26e6b88391e23e5588e97e0c341ce10f33b44bc6b96632c4751329e48c13927cfb08f41c8f8559232be9787d9ae2b22dd11097aa2658a08cb15670848d391e69d841ce12b22f4c30fb52419629a3273adeb182c4d71865ac8985f04e9ae4f93711e53c658bd009f2dd6f262798bf09d2c4a59022f48394315235c9ba3e0bf3cd3b1132cc07d29e4949894326e52c9596e15d1f11e71830c589e64ac274d71562f49288f2d6444658b74bc27ca08549f64ec8e88129248c659da24632c32d372be16f27ca993716f23c3fa26266c58798cb18683859afe4c41963f85491e48c3cc9d08f2cc9b8b752c4ecb394f4bc54c5f92f11e3b4888b338c1c43f855ace7d9ceab8718769f635c4ac29d1f0e34bc838fb0b527c1f44f8fb17c5885b956106998409da2826b9013cc1e64094911e2fc48c9f1492cc27ccb07d2f40d71f5411e64bc5ea3207d2243b471a927d82c8630ca5486b9114944750139d27)
(br 107
(k 5 13 0x1e68d92f06b2cc9da5624c5248893e2924e96b0a91391fce70c923ca0961)
(br 95
(k 6 22 0x8e885a9288a664bc274a9a9625e8f85b0961ccb19131534e412d5739c44c54d6312e79847cf346c3cd611365983e9561ce9b83ea0e0fa65893)
(br 149
(k 7 23 0x1c62f55352c41a3e4b48582cd112a2939012325b83b9c257c918950f22ea4f80cc7187190668c76a4e24e7d89723665c102aa84c97a5645493909f65cb70a74bc52c9511916e4eca497b2966187194b29e4e485a6679847d972ac46c57c4b8fb2dcb19332ce48c558c612716254c9c93313b30ca49e642c979235ac46493a26119272444b7266474919492be27d371960be52c27d632662aa6591f2021969789b95246d07)
(k 9 38 0x13b2cc8c9652b22d47d85d09d966504b59650bab7885abe2544c9392223cce723a50c3cc738e346c49d230e324c4e9611720fa2e44d94323a17c0a739d2f1571633cd1f26616e1c24784723a59c89a4e50c1c255c3285510e44455d712b2464e71061f44c94323a3cc5ba1609642d2312753c0fd5b1360be8d84f4f325e3f966a987387d23a9b849c9988f892ab26ac3a9012da8995d2a260c8895526247ce70e14ccad9492e653c42c5310b48c3f8ed2c64e5532ccb08fb28632c9793727c19265a0e0ca558c303a8fa0fc2dc7f1c20992dc7190625e4d84651b53c2d82dc832ac47c931222322d4a08b721c46d2308d8b59af3cd1f1665cc4988724656ca789b28639847ce30e349c549012c224c1dd1b13650c46d232224784bd1312346c4bcf32ee1cebf89b0e757ca1897a9e585390e722648d3703f96e29c9b91b41c3249993d26e50c838f342c0d65388d9e62cc9b88c899222584a0a164ec5594313624642c9788744c58d4f13716623d2718c0a74c49385b2967989b11f1c68d94324a38499880a262c42cd0b2460ab23e164488ad0b64cce34bc2dd3712718c47c9711e2466585b9f625e4dc7d88f1528388c8799232b24a8830a71c6478b108f2ac324ad0ad21c4643e8ea2961f49192210723c4395907d1fc5b8b51daa08ac8912aa2326493220e48d011271192ac7d8ed2961529d92520e2e25451b0f34044652347ce75744ec54c9788d8ab3cc8e9391420fe4c9ce41c4d9432163ecc30ab0e715642c47aa615cb08fb2864bc9b8769961f66193e0e31233cc9c8fb29c498ab18627c49c204988719928583f971494808619e61564f89989f2024f4549771863cd6b27202d324b5a764744ed590c7a6e3ec8d8b348c49c9994b20e3ec809591c64ec9c8f323a48d4f39c41d61524bd)))))))
(br 75
(br 141
(br 90
(k 7 20 0x404328813ec798e70f357c71a9217e2c8499125b4388b714942c4045f8b71cea8835cf346430d7911129239c5990b2fa58471859112778c492f2324ec3bd111ce474a89c21ae39c5583497a24c5f9792fa4f4978b71c2988889793b41de59855a2e5c84748b901224d1)
(br 153
(k 6 23 0x57cf315632c6189e92a988799471c28c913166192718cca563b44489e93227e808b922226e1529d9175242e5070b325ebc857ce73447d87686b9c24bcef)
(br 171
(k 9 25 0x284a89923ec928a914545cc927639c559510495e47d91d1ae2f5311de24a3b45e8ad0ea30ca891d58428ac49252aa704508593424ac5e979264448889720922f412d0b2768c88bae211f3cc6b8bf1665e49d94f2ce4bc31264a2e32c8e90740415626c598925ac858a79de264549191925c54914923a4eca38a91725c44d83a99630c4c8bf20268827e64aa20c362497a22202c88fb0ee5842ccb91112c2408889de1ce2fcd11671174f5490f30ef45c3bce71f627a71a622ce2fc6b8872022cc6190b131524649655e42a29790b464370539e635c738ef0b34444a8bd0b2224928e10fa14e495190cb264544ed0b31dc7d8296859661ac508e712a2b48f91310e71879877a2e32c7197e1666882ace117e25468843a2232480965292bc84c972488809891ce22e548989ae32c35d6128644c838e31f6152858c4a22112778558cb17e2567990b12b51c77a921613bd79061a226246493d29e5e45b91323a4947690b1962e26b8e31f6598a392f15f5e4618ed1f6a88718fb2e44ac3252f4640f2618ab3447f)
(k 9 30 0x27a474b2a6257c8f88fa221929b88ba8e2227d8888ee17a20e95932132b088b9725e44dd1913129235caa943232779131791c24c4649194bc5e4a49012be6885e8a892724a3ecb30e26448993d0ee3bc2c8b28798e326235c7d9910fa408409ce0b12042c822a4829c8f9921f47d92a224264e12025844c4c4a321a94c4a393723e5b4838fb2563bc65838c7983f9ce3bc81524c89611c22244ac98a321de21c739ae22280b1a1ce6887985f93247c55825e9e951262889493bc3bd251f61de768951a2595791112e49115224e26e859772ca3bc5b97d25e079902284be8cb45c6b8e316e42c4bd172e2524a89e659c55879a16156658599c635cc911753c624e11174953112f5e43e83253122e7683e9172f2524771f62e445c9b93222e3b45e8799322b4d48b92a2525611171c2d08a493f15245c3b8b916e5f476a760bd42c958499ce44d190bd256a3839ced3442fc22e799862dc3487729e44c3e89915632c838d140545))))
(br 147
(k 9 29 0x324cb0484753cc83ac21327d85988f29c808890fb3b44383ecb32c43ec9f0d71963592b0d71e64d87388c96e3446b92b2ca51c12ccb0f341c5f4549f61524d8bea222927684c94e4e828229c813ccef05988f8d67992b17a5946587391e4042dc958a9266524648bd216448808cb41c42c5896510641ca70cb1662ca4c93a16e4d8524f30f32f44f87d24a1e68398328639c4785f4812d623c3585d28e9992b1966b8be873a827785e899292594fb0448c91523bc4093e29ced5143bcb59662a48587713e4bcf327651c8b8d111e4ccb287091732c4cced24a2fa8881fd6f0b3484a59450b74ac23d8b23e2ae7d88e90e3bc27c57c4ad334643bc991f645c5bd492227985995230a4ac8594744ce70a09de524a391758444c59c5b8fe2045491f11e27cc9065a425246491f11e344588ef23a21d0704ca2251c8e899a5e26c538fb1925acb090718cab0a715635d370ed216324274d72fc13e7988f96629c4087f1da2ac688599de5c85b89b0950a199259859a7e3f83ec5b8a7956a09ce16ebb87719617f5dc9f94e2824745b93f0fc0fe3cd7d27e9584452147c29c3c8e71c2478859172fc2fca90bf23a4c4299792221ac319511962dca09da0d627e4acb722e256a19572223b423ca713f2fc2a4cb0e7216438ab4ec22e1f4ab2964fc3c89093d29615ccd8a124a73855a22254568871520ec418632b619c4787993650cbf95514e2fcef095152102538c91360ee5f8ab594e3)
(br 165
(k 9 34 0xea2586b3524ecf307f1dc649372fc5e88b8cb2ce2c44e9c226c3ec3ed4319661840a321923848b93d1f64744d9131da2045c95222e5589587da2e3b4338751321e6889132765842051d17a26c558c92324949894f26e4bcb709fa5e1729794316e62c5f87093a7989112f514b783b0f31524745b15f4ac50c5495f19221c5c8fe8b8979561cc4d9190fb4ec9289f9964cca79132cc2cc5f85f9c23244c52f2222f45594f24a4dc5b9192ce858658b126e47828242d3f2fc959c61552dc5395f1562f48e9072564bca391747c2662a4f313630c598c9216266a48b7a561627d88591e4749b91f35c17a619a212b16f2ac398cb15f4cc7f27620ea79491074fc4848f1664449884e9f61e613a9596e09d41c898ab38459d1d0bfa565042ad1311332cc78fb26252423d331474945993f29ec587995f1564c461870895192a88659a22dc88a5e1c21c23b49d0fe14e2a4ab1951c4888fb45c30caf91324a4447d8c91c22dc6b8979668f88b8fb42c524908b39c220ea092512f4c4b6890a3e2428987112542c47cfb0c92dc41c4bd5d1323ec9293329e594a49174ac2a4d15144947d91d0e21fc708a8a562a43cd3312147ce339c1ce21c5e9491565998927e2647691712f5c43b8b917e5fca19072425645695504b098ac251455a5e50ca0949151464b7885a7e1562fd071214f42fc6b8a14cc1ac769727985f4f31065bc4c92f4441ae99897a624448b8b9156564909072aa4d812d0b15a6548b9412225fc4c959494242799ab2fe4f44c8b91364649292f2dc2dcb19c64dc1ce504e347c38c3cc719ce5242acbd22e5cca18d126620c589191ae26d2b0e12c62acb88ed1a22f44c8912aa4ac8f92544cef)
(br 153
(k 9 33 0x16608f50c539365ec324bf15a2e4768991574ec484a938c25854a16216498ab45c3242ad0b27c5881f5072f48f8908ab4acaf8978a4a4229c28a588a71612fc1dccb45c50cb915b47c45cab0cb17e5bc8087119229c9e9492629d8aa93f1962ace30811c62ac2fd070ca254a911f3325f45587557c286554af947172619492424fc555071969585f55914532c8397a7982e4ca97e5f4b29672565251911f10732c8c8ed2be51c4f88b97e42c58a6e17a48485a261865088f9f60548bd3cd4511e282a48479f61c227e4f93a1e6465211492cc30d1114547c5152b0bf1869b854a3a6b8d109d16a25e45c859661a23f90716f29c8f84e9f60d6798ab93e232594989070bd3cc7d93d2f21f64649f2162a442d171322be17d2b1133445bc8ca925587d8859026b8385590e15e42be5591f46488879192524c30b30b32260b3194a92ac27ce10ab62c6891f27e1fc5313d1175ac5ac8cbae704385250a62f28389e95942c768fb51414e708709562cc548ed2223ece309f26211eaf90b284e70b3058a16464449ae2e4908ed0859c235949145172a08102799ae4d8504b31721dd5909b1e68b8798aca8a274768b931e1ac9b97e0ad42cad8e744c504e30a74acef)
(br 171
(br 177
(k 8 30 0x45d2f23e5e4a793f13e2424acb72862649d8a191e44c5f8cb21641c2aa9f9c227e6b9011a21255044ec2750725e45c45cab4843cc55a3a4ac2b24ea02be844d2f1414945653d29e1e6a18d113d4c48f92b0ee7785892b2c235c5f89f27e50c85a922929b83b8a392f3cc9d9492168c8be99222e262524ad89ea0e2648c9e61ae418799964dc8f84dd411414bd130ac9e6a188f841a82264b29f6125256d593d42d45095ab23cc3c9491ae8882ccef2563ec8b8c320e1f63c8bf26e5c82dd4112b4ec6487da622649e8cb2161de8c84792149445cab0d62825f93712b16e8988b8fb47ce3)
(br 189
(k 9 34 0x352989711962249292f286644b092145c45ca1a3e27c4ad1317a4dc44cef12510450438cc92641e65f5a927a50c8993725e3bc324b319654897a3a22e3bd0b2be226324c88ed2ca42c929512824448e9ce1723250714719242c9b9ae0ef5041e69e883a564ec7052f14544d2113d5844bca09322ba6488e9722b64ad1f08f4043bc73a220a9514b0a621434c49588ba222ce9d8b913244c859c6c48548485412562e5891664c442cbd11347c4c91129e7d8484a11674ec88871a6227e7789da8209538c4d9732223bc8f16f3066544d8a70fe1dcc58ab2c22e4719312222fc9f91d2cc28a9594f27e7d8c585c9f64c5471411f64aca399716627c898f311d4fc77a8632a3bc29c1dd9717e584a28a13cc478b937e51d2f0f32e650c958799f68f89598511e59cc596128a3248b9251c61dea0888a3a60c89a16ac84d8c324a2ccb089923a4dc8f90127641c5f8cb2624445c9a244cf33162a47389f32a5acb788329e5fc55889a763444c98d1c6554569252ca4c444c5f8e32d68f90115b35c4f4c911350c47d111133ec838a08d742d7912b1611f68e83fa220b94450b1c621677885a822424793117ea482fc779e64dc704d70e730c594e329242d19)
(br 57
(k 9 30 0x1922a45e8a912c4f8c91362187996e192a189132a196478c4a1623a16e9ea260962ddc912b1a242c899560c94f4e30c912f4845e9512165044887923a1c63a86a11e29c55907196384b58e31453249912f0f312f484a958430c23c719923b8a088b92b0e34c48e99247cb08ef0f24845d0859c625e1de35ca1a424ac9885f9921c28391d12f42c3c84849591d2255112f584688618e72764cb12408988bf2762f48594f20e4bc8f93f2423444089d1de35d1104091247c549f607f62c8e8811c645c5f89f0ab22eb3873a622562ad1f17d12f2dcef0e123a2fe899661c647961125121256be8ef23aa183cc4fa22504504c90ab4750b0e71de38d730b11562de8b94f17a23c8f9f6ac87991114e2fc9d8e711f38c9289d9861de5587699640468879a622767d8c914327a85af218619271a6e28638c5050b1ae1568e87da6e2b2778af8ef3b4324bf0a2a565048e9ce1c62cc6189b9ae4fd115241dcbf9430f335c9b858a160ee8f94946427c5b8ef1c642c9584846925e3ec5f8791362ac5089110288879a3a2b4b9)
(k 9 30 0x1ce32c778c310e1313ccab095afa3cd3b0b32443bd8b0b708f17cfb0778fb5bc5bcc347c39c4e9ae2865f84e8ef44c2768c8ef1da21c70858a622fc4ad2f1562625753d20e44c688fb1411a246464aa20c94ad01171256a4a8a25e3bc98ac2b78e112b42cc583b11f3ec384a70fb44c8c8770f358447c6b11323e4185391e2d65b8a09de2fc4ac479ae1da3ec479960e74ac39c8f8b71ae79a621f642c6b8ef232a7828285a2e39c4f94f2323bc6b8bf52439c6b8fb11e4643851716e59d3b0e725e47ca78bf1ae56c9d870a0e102898fb0e142c5b8898b33b54508891d2cc6586b11e41c5f8fb50dc312b25e3bc8b9131f64d877899102384768ad24a5c87d9134dc29c7089b1562563ccef18622e8587788f29e7393708b90b23c95a76196898bf38c0b306abea265cca189b16e23e2fa2ccab1212dc4843b952474989e61e65f84f4ab08712ccb03f9ce3bd8b0b135c2a4fb0b315644c8f07d8a72565889910e30c3a90b23a2f42751116e1743490618635c5f91d10b39c79a922aa44c809510a94845b9493161de859251ae29e7d87d91e23aa188b9594c56110b12f3cc6b9921e60fe7388b9074fc4794f0c31928f87997e20e6b84ed2126259c648d15e43ec928bf14147d131411367782652b226978a0a160a912c598d12424ac4c9133b456464a92a287992f0b33bc539430f347c2c50b0e135ca4a3211930d370c31661fc5588926e29c858ef17e474569722223ec4842fcc91122642fca912121c9589f92a1327da2e4644ac7da3e1e68993707da564650b38c5b))))
(br 189
(k 8 22 0x16e1ae7d89b20cfb39c658bca0e29cb087092f22e4c858a620993cc3592f12a27c5996e22641d1f0a935c42c484e752435d19274488ac8e741c959211f66584052b2dc3ccb312f44c988bc94124a8f8839ae15926d5f23220ea48838f342d4508992f20e3f94362c41c4845854127a654888a2a62524859e64946b9193165f8858d74dc1da30cf3083986908770fe1ac8b89b1a22cc5691914e5c85b897936464989772d635c7391f256256858a72864dc359de1f645c5b91e1e6484549372d64ec385250d63b43cce709bac285854a263ec47d2b13b2165988f9494741028b8a91f6a184ad0b3bce3)
(k 9 26 0x12f20e2fc6a51729215aa08b916e3bc4ed2510b46442d3713b27a8f89e92f4ac2fc6190b12f4ac719da19935254464845d45204f31de46430d2520e35c479622ce7d89d8a29e632c7da262763ec858cb2325acb08a18e71de4ad2f5645bc9ba220815251d12f0ef2fc61ac235c648b71ce46442ce3222cf88599f23c2448892f11e6596b0f34ec2fa3b4648bd2de594888fe4ed2b0489c68f8a789147430c4389f19635cb58b707f465370e310e2dc3b4f32e43cc2a50b1ce35c71885a0e4dc9291f0a94ac4acd1095aa29d885a923ec50485a26192a388ba022168c95b3ccc29772ce26cc59832c25ac9e8e328644cbe8fb256524859195654517d0895145e84095252441cbf0fb2e4b088f26e22e2e4e30cb29c45c5c96e23a504bc9ae0e33ccef09d9c217a958ef39c4bd194845b16a25e42c5154327644c6b877a5610b4bca0a0e4644ed1f1413ec524bea2228a42c838fb5843ed2505b9de4784c50b2767185485a932324718752222f4cb0e32e244438d5947459c89a6e083ab2798b92e2284b692f3164ec32ce711e38c958b6a3e1526b8a092f3bc2e53712b5244bd191173ed2158c12242d1725e1867d91320e21c4f87d9ae1222fcf327613a2fccb0b1a164786189123247cb78ef17a2c44f8d7166738858e32dc4dc12a2c9c62648896113634a3484a91e1c42f4b7149224244e10d74646896a2a21c2a08c311e27c8b93116213a13a708cb11e2767689b2562c47dab21c63c93d09d4445054917a2829b8a492b4743ed61232908988b095245c8094112211720cc913d57c5049910b52417e484ed70447d190858e74bc8f92b2321e677ab219213e3cce12be464778ee0cb504768d12322cc8593d44c242ac8ed22635cfb51427c9086b17e38c5387d9661dc688ef122474408ad2e473)))))))
(br 147
(br 63
(br 101
(k 8 24 0x53891aca3ec5592116210e6482728244c2b8d71411413b4b284fa460f2888c912138cf30ab13e38c4c93f1a246c89853a165052f0f31ae13e2f45991d1524dc8d90b5f4718c9246d384a9c64dc4f90b0965384f93a2ac41897966296958571233ec8e8d123644ca0b1e1314bc8e9612465e48c891a2213e324a928220c68aee0872ac4e8fb1a244d47048cbd18c599131c6478a39572b638cb29632962545490b24623267c569550764c51b22228e9591d15d1569784c91915a2a441853256bf87d9e61329f84f90e324e711d1c6324768750d12ce38c9195621cbf)
(br 113
(k 9 28 0x4052f0a71da2a64bd7d1235ec298632ca7987392145c29ca4a3a1175f48095523aad8538ef25e50c98a22202464a49832263851b04c9de358aa8ab1ce4ac46c59a3a156264a49111bf4ac4bd1d232096bf93f3cc2cc25891956438809115954b1f609a27a242cb821cbd554a71661ac4a8792264fc2b93622e26cf30ea2264c88c9ce51499855af650cef1722b44392113a18c9f8fb12a474bf95550415c7391e05e8f25389527a1ac4d8b32464bc8b91328223d0b0471363ec254a90a62cc2a6a4a2e08129ca48a910a285310a74fc4188f2826487391147c2f4264f32023269584ca3a28448c7d881262594a925e2828584c9da4441c29192f216445790a12cc5c84a8b91d42f4a88a925614ca08ed2624947d9921412ca7d88f08a54c859673322cc918b910e4bc55a2e5b8568a706496612c3e8e10f22e4218632f623a3b9232865551711725418c5310646c42c6b0ab1c2548d09de23a216548ef3b4bf)
(k 9 34 0x17a0508892dca885916a4644888d9324444fd790f2274f31a2418ef2922043ec7691d282444928994f4a499d16e494ad91f149444a890123a2021dea4a561a27d9310d11124f8a499d33247c2487527a2dc4097a13e1022f492951292778b746446427cf32222dc97a420d6508589492624744095255827cfb35c2dd2339c12a4f8a61ae6b4aa8549f63b44c91129242c9f8791de344978951025383ec5e8791225245590664845c3e9ce3245392321c1ac2c4384a727e50c569012be8c88ca3e15c1ac6924a344998d725642c8b8a9855a824cc8597f20257c29d2b1aea4845cb147435cb70e116e2aca90b73ec2362ad5f2825d41e4fb2a660cb392f24a6496621627c8f8a72c23ec9291b2269b8738465470d6585132863ec3450b0b345c918950ab2dc2655515529cbf9011ae1e46491e13e5c83bc6896716e4748b9191c248456887172404648b32ac918d72fc3cc10e5b9568385889f0b28ae57c348fb11727a404aa858afa6444f8a12ea7988da164844954123a22e1a56109f4dc4e85e91e6b88d90e44c17a779562fc8c8b91323b49b)))
(br 153
(k 7 23 0x3bc45ccb2221dc4e88123a384798b913238c45c3449b1de32c3590b29c35c798be3b47d892a8a598d71423b44495b1de1964e8479c625e358d12563ec7993739c8f8a09472223b4648f323a48c97858a2e1ce2cc8ba163ec38d672ac8388b85d4e75245251924a1568f8a728a50cb089b0e73cc979791a23ec838ef1724f8688cb44c26c44caf9a23bcbf)
(k 9 27 0xb711738c898479ce53c95895a3e1365484796710644d190e33bc838959ae0a945c8e8d732cbc84d8ab14e53c38d771f632c9191d28ea487197e2860f35bc4a92f27c959672c2246718fb23e41c274d70cb1ae478719de2168987797e1b8958bd1de9b855873a1617e5989b14e2dcb08599233ec838b92223bcd10b09c52162acbe9c22c4d48ad13e17a738c91f6cc985312574c885bace44c838bf0cb27c77812a322745ca8205646438477826a89a11132ce52d2b0253b4189324491c26644f8ed17a0fa8ca621313b4d105990713248cb0a7e132224708ed13e59d413822a4ae94b1a22ad7916540427c918c49926849e9c51de20549141156644c486b8b745ca885893e27a5984fac213ebc8ef1a24048c92b0ed5242dc38cb31de282c9ace20e38c8597e0ef3cc3bced44c5049d9191416443249ea923bc958a0a2e0fb5046b92b2e641c8c8ef59c3cd1328e4bc595015ec3751409939c514b114e4748896644c858539924dc1642cd1923c324fb13f2fc2f49b1172ac2768ca562563cc2fce317a5847d90709d35c38d370b2992a28a59dea48598a28e35244e86523244c2c8bf32c1c6a488f1061944e86b1364ac299191191f42c8e10e721c778bf25426c418a10b11944e8e32241ce5ac898a09e62543c8a72b642c7d9112925989b09f32c29253899324404ab2ca3b57904c9665e4768bf1de688444b32e4910a48561e65b8ab0ef27c588159ae0568590719339c7d848c2b27e39ccb09793d64cb913f1de5f8098ef44c2222ad4921638421cef1f641c2ccd70d74645b88ca5647c2ccb90ef2fd4b0538833844f87993642c438fb1962acb28b75e43bc4bcb31c639c3c8fb1062ac3bd3d26e3aa5c94b12b1de8987797eb182f85991e3cc4d91f0e73bc4384d9621ce898fb1491da3ccbc91932c5c9070ef2fc5b8778fb1ce4f85889945d7b07390214e5e8b7344b5)))
(br 63
(br 141
(br 119
(k 7 24 0x8114e5c4548d11723b49c84b2ee5242cd171392645f4244e148c1da4c4a722e524e314917a20c8b936106464a89492624e4739ae05d4e4d68452ba65468491ac2544569552623448b8b92925f8559564c4b18831a245cc59952467388f15326c2564c94f1424c4a898b2aa2b485a5e2722281324394e718739da14e3c8769722e24e4b309c9665e82cc73a92588aa97135c2aa4cafa0719e64c8b15dd11)
(k 9 33 0x5a892838c772641021b8a1152114c90509928888911d524554af93650c52d0b1728b871a92324b28b92721c69188ba2216643867ca92ae8e91908c96e8597e292a39770bf59ca192b4fc192319110d6525371da26e45c549951121dc2595f1065e845ce32166188c8f321614c6184b0d626c4195f29251c16e9889ea16264b0871a9216e888b945c5c48e952152768a4831a622f4a384b2220dc359512325894e098a2e5b8a59665845554909a2be3c9670b15fc3cd4f2a24fc359f60c32547084c97e17e5487d8ee1c23c8ed28e2c49b9491364782fc9792b13d2dcbc8992324e4f315221ca39670164dc3188f2ac23a26c5395d0b348cf30f35949b88ca8e0b348c9b947136a584fcb321c4784a96e1525f8a78889f651c9ba5614e2e259a161313529e8bf2221e450d8919f18960d4913164426c549c21714f48913142c2a54b0b717a18c7d8c30a94f56145c2de1663c88f45caa8a70ee12c958b70c65dc9f86b1f6b39ae0b31332626a4a89790b34e460d492fc5cd4b0c65dc2a547186464624fb14b4acf30b72f449826679a2e5596711ea9830c8894e0954ac5e96e1e6559370ab51c2dce110e0bf3cd3f2ce2224ace312f23c51cd747c13f2fcf328e30c7da2602f4928c64c4b2a164fcbb91d1c20eca58772566b9960e12928b85f996838659a21923845b864aa242c1e6959494641d4174a70b52dc618914c4254a49c616e262589ae192478a48e12ac2662a2a3a324942caa3a722a69189ca3a0b74e4a390b1529e8bfa921375259506594e2845b9331063cca999211e204418914c4bd038cb3992a48931ae192858e145c15298864926384b68b7272464a897e1392f4ed0a70a58478872565592f266af89945c508e31ae32ca88b72165e49ca221491f64c8bd11e30c3c85f94e5f442d791393b44e82f4ab2842f4444992dc3b4a9344e7))
(br 153
(br 107
(k 7 23 0xc30a0a4217a48c3a9212c4f32562cc595170be986478589f628a5f45e8bf1962cc9599224645d372fea088108217435925152143505312f25b4599611f62fca296512a4ad0b10b2c239c919011524e479a7a246684aa873a424f483961145126bc8c92ca1953cca091f20e4f53f256262585172727088b8fb216888499391924ad1d)
(br 89
(k 5 19 0xbd27c45c6327c4d8952fe5e48c93930c5fd0b0792e41c22d8b129c359de1dc958fb15657c498cb)
(k 9 35 0x3361b327a5ece138c58895abe59c508cca861c2a58b92920bd1cc4d82394e104e10fa25e5e89507d20c1f49d1722aa588429174c42c45e88117256d95117106a08ad09b3b4494b99192465045e87512a4f85a89f16451d4330cb39de13d19ca191714e9b8282565233bc8f0ef09618c3b0e31da898478b11022f4a49431a24ac9b8951374f43bd451724450b0f32ac1de27c979862acaf92326e44cbd88f296284b3a3e0204a73bc4f8779062c4318d10409de5e877a8228e898a58ee5cc27d3710b23cb28ab9c62acbb9863248e9112be358931f641c04f91f29cc59e62b52b2b6244b39072163ec508571212749b84191e0a10a127c2855b3cc55d9311d19c7694128e17a9785e92530c2f9732923445651721659c47d3715f23c42d071211594e44c9493167d95618623c20c6b0e6504568ed21627cef0ab2324844f4bd1f62745a8ad11e284e30650e6404258ed17a2b215c768fa324204452a427c7785916a2b4908a90ca3ec509370ae1f64e8d11040c34ac54c6b0c3324f31f648c8594123a0c929d110a619c9793712f2567184891e27c9512b0d620c1e6539c648c4bd6326e42c7d85709627c7911f2ce1e4568a124614cbc9490c65b47d93920e42c689191522544f92f24c52c5585d202344548e113e24c8e85590713e9090b1da3ec2ad2b44ce714109f4440751ddd725e7045e85d2624642f46b39c39cb389b1c64c4950a923c0a959c959ce44c799314f46884c447857254b094f25e27c688ab42c4c41d50b23a1562a4d13ec20c7dafe50ccb1071970409361987927e1647382ac8117c2ac77033254254630a91c2719e60be38c23063242a780be4d8ab3cc570ab117136408750ba3bc3cc630ef3b47388f1cc0ee798ef2169181c858a426588582ad1712a798b924c42c559a21a21ce0ee558b9136908ef44c1568b879a161524d8cb324bf)))
(br 177
(k 9 25 0xf31231e67789f3362866b92b0e344c3cd0715339c2be889f617a65838d4942c2fc41c9b1e62dcad91f1f632c68af222e3cc4d90b14e27c658fb56442c709594641e64c8adafe7048f92b12b4c44190722657c858fb17f52468895a022163ed5312b1f676889a32292595435141cc4988304947745c739c647c89885a0e1ac6892b09b3ec4dd110e70b12fca08d117a30c7d8e332c3ec8f0f32cc152798baa4650c8f92b35c44c838fb1ce47d530a9a5e42c4190728644c7983396635cef5ed2f24a62ca38979de1c66193d0e32dc8391f24620e6b8589f61f67390b1234ac42c8f04f9ce30c5f8d732c3ed370fb1415fc8b8988f24e4978bf3b432d1d1591e61ce7da2217e41c7390b54d570e302c9c21d4c32be4748b90712627c42cbf2e44dc8b94312651c2a4f32b23b49784e89f25e3cce712b2dc3ccbf13747c8984f8bf13617e798932262dd070ad9863cc259413bc45cbd19928623ebc9a92565244bd2313744ca393d232a28778fb1aeb091d0619f61e673aa622e2cc778cb2a64782dc931de60cc79772a63b47394b22647c958cb1f671827ce12be51c8990723a24c5b8bf2e521)
(br 165
(k 9 24 0xc3654718d642c5b92b07626c584951961de3b9665397a30c5b88591e2c4958990913842fe70a321c64ab620c33bd110d71114ad371992625649589d0b525488937166be8599f61663cc4991f1f62dd5310b2b23ec6fc92a928b839cb53442f49b9193245489189196e286858859e61c6478afac251c21c799732b657c8e9474bc1ac778bf39c2169794e1de6889b8b314e9587792f14e4d8918bf2266585fa2e1ce7d8b088ba6e6b8738a7202324a493923e474a18ef17e35c9ba0ecf82fc919521c65e85fa162165391112f54c38c8f26e47c505130cb3ec3cca19011523ed1705f9e632d0708c8b127421d610ae38c5f83b0d628e29c8f07312c839371ae7787792f1524748391317e32c719360e33b4618a716e57c658fb1ae598958cb1f62dcd15ec20e899230be9e630c65883aa620c165110ea2cc9d0f23ec6b88ba921da9c8bd0d716eb087d92322e478708c59ce1065b9c622639d1d0ef22e9b8caa32908708e33062fcd388f1062cc9b8fb0c347c3b89316e126548c19a242c8e95f22e41cb9)
(br 189
(k 8 27 0x1071ce0ae2a27d89f0a61943594316e618a922621641c7d9131da584648730924dc618bd286658329360e73ec5b90214f09b45cf331616e989372ce3b44650b2861acbf4dc9294123a54c299211e64ac42cbf24650c564204732164949c92b2465b85ba2622e48c3b12b1862fc49892a463b8739961ac39cfb136718738fb3443cc5f89528261c5386b1a227c8c93722648c7da3e09521c5391f2260fa4c52f0bd1aca19070833cc5f8798ae1c21627987197a2844dd11102186568910964d8be94122276829d2b24659c5091f25e56ce73bc2fcb38870761de4d864a921de928d10ef30c3b95f0d629c8e89f23e3ec958cb2cc1de4dd230619f626d1712632c8f90716e478648b11453ec4e88b97d19260cc31454ac48cb316f65445d370d622e23255d2326e4e4bf9070d670883996246a18918fb44430c8b90723c32d1d35c30c918569363ec7690b28e594c18830c657c265171262dc38cbf23a41cb9)
(br 89
(k 7 24 0x2721de798d72924ac4191f22e474718799e630cd70be53c9c9251a229c8f8ed0d6070ab648d1750456d2f0d74ac8984657d1da778b60c338c7792322626c8595f1cc42c7791e0c361c4d88714e48c778afa1644d5304e9e62dc958c91ae4e447a2210b3bcb909f23e7d8cb)
(br 57
(k 8 27 0x8887da225048e8f335c5c91f0f3544b69863b454ce70fb2a43eca70539f64ac8e8ed3168386b9c2464718595872566ec4994123257ccd8e70e348ca988b95341c38d8b1a25b847c959e64387d85b9ce41d0b0aca1639ca98f320e35cef2567791712342c5c859095284b3873a3a15c56cb708e50c438618d62c4cd95f2a641c4f8f34bc1068392f44c3ec6b91e2463ec8392b27a4748884f9921ac8c89917223cac95325e44c7790b26c0fa798a716e1ac768d11ce21cbf12b1524444188f17e3448e8ed1862f4cb)
(k 9 26 0x38c0d8532b61ce2fccb2264f4e309332c2a48716e7393722295865ab647ca985fa0e0ec2b0cb53c24c2dce30ee19654845cbf6cc8f873a0e53c4b04c97e224508871242dc6592b1ac1d4588ca0992fc9b0f303e952204a4917274d70131ae45ca98b727c2dc7697217e09926c859e67786b89328a5849e9592a62e4719133ec2166591716e35c7d91e0c62f4688b710b0ac4f95f2a647c3591720e538274f327a474888c916e13a4a8739c62f4688ef12b47ca1895a2645c38cfb0e329c45d530cb23c3b4b920c13638d2324244c7d91f08339c50ccb12119f45c859371a22f4478b910b38c5c51f1e660c979131de26c1316e618264b714e504928ed1453ec29c4c88327c8584a8ac9528384d9de44c132a2937222274768d70ea21c4d8932fc27c8c8c913238cc30a9192216ac9012225242454345c514d10a716e5e86588597e24c5b8d11de478858c311e38c4f8a110b2dc47c9792339c898fb15c50c858619171da41c2a52f292474919e61e68985ba5638c888fb20435c618fb0bf32c336619131ce45c8592b1961e650cbf13e1867d9622162a44f8d725632c8e83b0920a64d8fb2225681029b89913e6197a2845cca706191f3cc538931f6a986591e0f342cb70b718629c4d8fb25632ce367c29c4d8bf16e5c835cf325e48c858c30f345c6886190b3bc30c6bac213e8984e8993ec3ccbf1922f41f66b91320466c7daa61e630c570c32dc4ac42c5e98632c5f9c616e47877972ab88b83bc7d0a4ab6619e638c9588b94e1ae45c204f3196918d112b24a3448b88130624ca98c339c35c35d5111e38c659f61f632ced11712338cb74845b))))))))
(br 57
(br 153
(br 159
(k 8 25 0x17e15f2cc8f8fb053ac68588f97e1928d8a2a56474809ce44c389371362e4588e10e15b4768e72fc2e49315b1d45ed9b23648c958bd1423ecaf90b2fa7985f839d17384418711363cce30e350c18c738f33bc3bc1c24ac9d8d1262aa89515a5391d19224c7994921650c4f84f9066189d90b25632c8f91b2268c8539171263ec838bf13e4789e92f26e39c5f85d1f630c9191117948480823d312da648a18f352448cef0b12be3847da8225e48d1911b474d7)
(br 171
(k 8 23 0xc32fd1f25e53cf31ae48c64883a922f48d9371660bd27c6192f42c28632cbf2161dcb58ab1664bd17061a2e554649532f246c9b8b325eaf8d11f618627c8f0909ae25ea991b1921365e88f2ce5249b8b346489850d1738c5b476889a82444bc8d123638c8093127230c45c5995326e46c54cafa560ea9c89e97a2be259c2216324a79911a2404908791124bc479391543cc618ab1c653c42c5f236a48959171c63449c8bd11757c710b3aa613e9593929e44c5f9492428c9ce22e25604b29ce70ee38d592821864f4688e142c8985fd0b2cc42c8f11756c8d89b070afa6b829d592b62b4598585412b27549b90244c8d8618ac94e718ba11e0ba598e73b446c3a8ed2fcef)
(br 183
(k 8 31 0x9f0be6b92b2725248891b2e62e4a987714b32c8394f10b23c474fb07e48c54ca28bd16646c549411da5649d94b24623c7d89347c388799072725254309314e48c59a32106222cd92528617cb9877236344958b92a648caf8fb20e4d81f92f59c18c4791f20e48c61a6e14e464ab031a0e494a78ed1921dc9b9672365245993b2fc8985f9c605e2ac45c4f4caa5e4e4e10ed7042ac670c914e5e890a321565046489314ea9816ca919645c8f0eb95347c478a11394f4551391230b6979071263cc6b81f956318558e22a64f54f08fa7248c54cf327c1625989e9e6504b38e31965948e92319246cbf11952454d0b0cb13e2f4fb15922e4e4a4a22132689ce2b226c538a095b1ac2faa09ae13930c71a5646c1e46ba1613e5fc479da31a898a989f2fcef)
(k 9 39 0xa9a2e13a25414e8f96632ca78b108345ca48a11a220e47ca90bf14e2385999215632ca7926738418e220e4d871a862f4264599de0e747c779861de3cc8383f5fc39c30ca72869782fd0723e69ca792f0bc3bc4ac779ce2cc8996725e4f87789f0b61ac9791f29e264559a709341c899672e432c8c8e31de47d3709f3ec29cac9792c25046894931659c5691d28645ccb97f20e2c429cc32264dc2389b196858838e70c316646c659c20fc3885890713627c39c779e61a26597e19638d430619e6858ae10730c8f13d25e2fa9093909d6548d8a2ad64aca48a4aca2fa3851712f3248e84d88f4dc57ca4a222825f9ae055abe5152b39cc590b32e156a788fa761562d9af14f52c319e61ce8d92310b131202524888b929695a2e56c45c2f07e59c23e558c341c3bc8390116246c2f9061e6bf84fa261c245ca79192fc1595ac8093e17c618bf22e2e4b094f23e46cb30a11c42169594f0e230c9314f1c2658779361ce46427cef4bc2a69d88313641c618cb23c45c8f8859de5ac6496717a44c8d89b12632d430a588f13a8c93909d484b591b192524958a4a2e47445d1135c226858cb11d35c4d9f616629c5f89b38c23c6589093e46c7d82549f26c898bf1c69b83e1ce2c2514a18ad2aa4e4ad8708ac9664e52f0b353c769413bc4993b0a297a4d88593e1da8f88594518647d2b0a73ec4ac778c91e65fc4d88f38c5c82f873a3e5584ec7194e3b44e8c91261664f9010bd192504d716225e739110ef2e439cab45c5cc27ce71ae8388b8b33443bc738d70ef2868ba9218f216478d132c4ac77a262563ec4a9230a923c618d713638c77a6e1de42c2f4649ae4ec5885f1263449588b9964dc8f8fb22641c4f8ab59c4ec27cef2fc67))))
(k 9 27 0x2f48091f11939c768e1092a3277864a2216e4446baf215f3bcb30bd1ce588324b72c28b88b9720d715f29d2f0d723c1ce538d717c8f8991723223cc54d31232544858e72dc4fc6baf241c47cc49a92c24c48c8ad1ae7789223a1ae3bc9b1ce5c443919152a483cc538709c62ac2a4e745cbc8d724a464598569de5f9132163cd192564bc5f9170e722e47c5f8d70ee988c88b12a42f48b9852ba644cc9651522b8988649062cd7111968454cfb17241c4c9790e74e42321b9de0d727270ac21312721b9a12ca60ca59072e245c588a93b439c50c64a2e4ac5c4f315241c77a9222e2a61ba02a285b93d23e5549c9012e223c5f8951962cc498c31f641c8991d344292598ef17a1dc1de4bc370fc1984b0ef21c7689902b8a73bce311732c8f82cca72ac8991d20e3ec3bc3b85911260c648712322f4b389527e35c708fb22620c6588c8ab16235c658711c22f52f39c38c930b31de0a65e89b23c494778b923238445c7d14e5f8769a24885b8890d71113bc3bce71f638c808779e62642f8c320e50d491514748986b9174bc768598b73841e6888b71a21de708ad18624c80965112bc85e8e147c1cea497e11d06b224b710e2ac2dc9903a3ec498591a232c32c9518616e5f8808ed2cd3910717e30cb90c30ef2dc598cb2765249f8bf464b5))
(k 0 0 0x0)))))))
(br 87
(br 112
(k 9 27 0x4648d8910e70591a20a45b891a32186768d714e778ab0ab2444f8838612f4164a14e4344cf13a12630c39c9513a1ce4390112220c2467388328649c838c323c3bc9b1621868c83393e35c48ccf1e417a738a113e948958ef12612a5592713a46c30cbf1364c8559530b211e4c93f17a1266893317e33d1f0778ac92a4c8b71a22f441873a5223c6ba2e27228c4f8c306b39c2f49b2524ac508d119e598958a114e50c9283b96625c4d8ab0b733c1014ac4d8bf2652f0592442cc4a89323629c4d8bf1cc418618b317e1863ca321de26c4a8ab2364788e8919de4285b89548424427e8d9211569c959256474bd11b4a43bca313f11f4ac9f38c4ac838ab16638cb90bf08c9225e8ed11b24c38c3189313946c951621c6a1849aaa1c6538718ed2842cc8d8a112c0fe8d81fcb322e3c86514e24caa85e8e650d610bf0bd46c17a8d98645c46c992424787191b2322c49b0719864f826430d394ac4d96e0850f220cbc8bf1664bd1b16227c8b9ae2562649d04512b30d290b72ac46cb93cc2fc4bc5045d30c7f2fd3912e49c19d2b2aa51c498979da28e8b9322ac33d1107a1c626c538ab13e10a678960bf46d1d05599e5b84c8c32741e4b11460b746cd70184a3254bd0992441364645c88512e24c539c62728d8718b918c588d72522ac4f88716e274f30931622744889f25e45c5b8b9344db)
(br 118
(k 7 27 0x5c8c65f8fb1c6a486d05f863444be8e32641e46788a23c5588304d8ce544309192f42b46d93e164464a488c99e20c2c9512542e45e9192cc33d411391324882c51135c4483c8890b1264cb0cf11e20ca89411ae22465858a325b84c89f10617a79820e67a525c88893617abe894ae217a5b84c99635c4891d25a16444a2e0b132c28cbd4c433c5c94216611b174b11b6618618f31de36c6b8bd2322fc5b8cb15a504a48ab1124e521)
(br 94
(k 9 35 0x95877a3624a79937264838d71f60529483fb120748c847aa21e6678a72364a4738db2a64dc7d9070220f42888db26a48351360db5447112924ed488d93723a27c398452642089528224436c54c3981c91e0d41e8953321c4f30d633d190a32222564c89f28223c489191aeb396211e1de1c4588cf25e41c418d724e8891b2a22457d04c91b126778c31e635c8391925229ca89614e412f12a8c8713025f49e9593624941e84520e14488962558488b20594648902ac95162798a30e2464a197d1864dc8f846c3345c8992b03a41c67a0212a0c31e633c991265643ea32246938799de54448d1d11e28c9487914e39ce309507192a3bc6d8fb12e1cc479892641a91909a2ac369290ba1f4b70c31f61c4948b325e36c7389b156404564290db464b08e316e4e53115517d4a4ce9250722544484a9560ba8c8e32c22dc9ca4201e92a39d3909627c208a70e204f9464dd111e4808518792226788896241c0e4ab1223ec28646c8996e4943387d25e48c7d84d9ce52489129126224590ef1f65f4419431266241e51117e2dc838b323cd1)
(k 9 30 0x1c8791ce0a30ce23c839263cc0ba499221c41c49f02e4712824bc939b61727988316628ccf06d564344598611ce9483c85288839ca30f220c591c605d3443c996049a524944789d3445c9560f280809627c288b925223c2f9a22fc65a2220cac9411e611e4a9011c61645588a4644bc0b40cd655042e95922215c9584507108e1ac9f0db45c1e65f867a324dc9488f1963f86795917e46d010bf1b64d894a0e2867d87991b3bc0fe678ef2528e87d8db2ac38c1c49f0e61dccf25e184428931220844e45936cbe91d14618c4d8779e619e229191665c86d86da364a4b687315627c7188d9367393203f9b66582e9a223a45c265112a20cea08fb26220c798e72549089493e3bcb70e314e1c68087f13a1cc8d89b1de2e4a107791b3124ac3bc771f615a6d88893e2ccb68df9932ca624ac8cf2263ec8d8db06d2dcbea861372551d03bc5f1562dc4fa2236c8e96124a9c83f8b206236d1916516625c478850f24ac808e738c2dca11191669493254498877a426188c8e722e0c4388a12522e43b8a48c336c890ab35c2a2484291211e4b693d2821dc1fc35c30c35d1732c478e712741c791e65040fe29c799b61ce3446b9361143449312e23c4388323a94a920bf09b344989250323f8cf13a5044c87d14225c478830ee38850cf324a57ca891f1862428988b9f639d590931321f43b96e1a2614908a113a5441462646184191e3cc9089113aa4aaa504388b72fa2ac6b855ab27781a24844991d36c36c4c8c69484514225c4388f1062443b8ef202b883c90707944c8b8f311735c318931ce26c778ab16e4f8478778831963cc4995314723c4887993e404bea221962fc47932132508b733a1c89281d9472aa404419a21f46191d12635c4c9120c22a6678bf1de4b44895126235c6892a08f3cc6182e9de0c336c7711b1de6b84c99e12e224389134a435c9f464b1))))
(br 81
(br 141
(k 9 30 0x7687f13a16f2dcb136cd722642c7d8e307f39c2c48894e0fc93836ca932c4a5070619b68f86daa61964c858abe222264a1202222264afa921e6a788f17e1c25984083b91147c2dd2f26e39c2dc7392e16e12c6d8a71061f85b9321c61fc9b2921ce4785b90e2cc2c293939132658fb1861b647c574e141c47448cf31ce5f97a2e429c5b87094902e926225391360fe5e8b139c2c45f0b720c2dca195f14e41d0b11d3ec39c8f29e2228f8b301dd1d39c918a72262041d90713a2cc4197e404d1125262654969792da1846b81f4db0548bf474930bd38c2a50b1da17a4e485a3212617a7192524618c5590b2ba21ce71ae274e11510935e51109d1192f4b10b15242be8e92f02e9267389711e0f24084907f20c4e92b14e1c25b8ab0b72a4474b13444bc0e28e89b1264949c9a24485e4f32324949c83312647c5985f10e18c548ed0bd2dcaa888a922c4508e715636c990f30930ee1c436c539553451d2e4ef)
(br 177
(br 51
(br 153
(k 7 18 0x10724e39cbd0be2e442c8e8e73443452f1862861c6539b620e9b8738cb2cc6b867a56172344fb085a5eac87390b44c17a3593b1114ad1f0db19e2f4448a10c326c3886d9022824e4d11ce1a2ad8b1071a828c84da924c427470a164acef)
(br 189
(k 7 19 0x931562c44095d10126436d5910b20e958799662b62641fd373bc2c4688a12024e8558d11272267090113a42c9daf22241ce888b09024dd4910b1b64ec8f8fb29298a16839b64ac4d89399624c73873ab61b6a193716614336cfb0e748c3ed5910b44c36cf34a44ac59c7792b29226d271f644c8f9c623e3cc9490b15644c6b8cb46430c4c90717e44c718b315647cb9)
(k 9 30 0x18688919099384595251962225e888b12186185610292c29881844c9c241ca48b21024984c92a0c2808408831b45686d830a563bc710e10bd4a4718d728453c898cb1f62927391f1de41c499a21a2204890d11865c89f08113223e889372023445c8dd8d1494262b29556745682f52f23a564949675844047989924c7941cb38a711e44cc88b317e3ec658d72b62dc71901232564aa93127a2ac8f8f324639c41c949114dc50c9ea9ec08c48db23a2c2798b89da26458895a5241c50cd10ef4942f85b8db35c18ccb13b2e42e4ad2a4106688e70d14bca19612721c69b84e4cf41c5c84bca93cc618b38cf1565748c8ae9062b49c8b926e48c5b97109b3ccdb0d115d2f448d492ce598949491124dc509671526b8738d713e30c5e9f62328f850c3e9b653c29c9d2462ac5c8b316e3ec7191f1ae9582cc9c99e39d130e113224c798bd23a152296708891624c4499431a2474810db1a24e4a49235acad91f0931329588f22624e23c4e91323a4dc6b095a924645f93d25e12d0b0a71521c28c86793212f2f53914b39cbe8a123a224a485f38c38c5893713a2fc9b04c8ed36c5f8b322638c799112e4ef75444ca19391671f65c4919390e3174559b61c620e948ab24644c7d8d719647d2b159272c28b39231865c47d91330ab084bd2935247c5fa6e04099e1e44789597a708b117e4f858838cef265411272563ed3111119e1ce36c9e93232c5f9311c64e444a921411413ccef0ef42d190994041b6958a92e40494a50b0e6166738ef08244c1f4cb0be2524d8890db2e4548fb34557)))
(br 150
(k 7 23 0x4e5390c27085f89f204c48708f2126548358cf56455ced1391a93452b13617c2fcd71962526185f9321ae274718a726e5449393110b38461929464344890d123a0ee4ca9214324636c559273bc619071f65c8164e122647c7d9071e635c989272f22a4948709a25084ca0215236c27ccf10230c689622ae252938739a23ec6589b17235cb3)
(br 33
(k 9 26 0x20e7984f8ef36c9184face44c5e89b956216a78b309f47c3b4e31f61b638ca71072521869b8bf0bf38c2645f93626e558b34bc3cc30d071de6b89587732e2c49b9bf21648c7d8e30c62ac6b9961ae0ee35cbf1022f43f03196227c4e8e314224c42cab03587f126524372043855907f2641f46d82f9de2ac808e30973cc4b1371622f44985f10435c8391f30ccf0c30e11523f8d107117430c6d94f26e47c8e8cf112344810cf2645e96e11e33c7d2b23cc5387f1521863b9021ae1f87797219e8f82c47086e5b85c9da32c5f83e83e8b25e86787726420c411361c62fc658ab17c186858db1c6404798cb1662a4918a71722dc5f89603cc19464b10d75242c868a722b4344950da129204a10cf0fe4c85e8cf38c32cbf0e340433c658831e64042f89917e26c79175571111261b4388bf13a38c2048891e05923c42c9310244c6b8db23a27c7f07f1dc384718822b44c8498ef1122b4508991b66184786326c55c9791110b18c7990723e4b9ce19e1b61fcc323e2921e4449de0fe3684dce127623c718ee0cf2045592a17c30c5893e13e4bca90631048c90104099e4c84c96620e5c88e88116e17c39cb110640422877972688739371f647c4c87e0e142c5b97e17e33ccb01d9ae2dc2dccf17e1943888313232ced0810bf1f48387f0ee38c538209262645b97a1234045688326c1e63c8411321842c84915a0fa5086195914e27c5b9292861f48c8992041f42f9c60fa0cc7d83f15627c6589727635c8f89b20c2c4558650f28083bd071f61ac5b8e710226cd11756f)
(k 9 25 0x12c6888f0ee5545991f2263ec718e712626412ccb20230c33cf315a1324f8408b21868c84f9721a23b4bf02c9191893848135c1de5f91f0ad0e127c7990114224ccf0812c419e838db2f47d85e88099e17ce316611e6586d8d113b2fc598fb23e17c588cb1dc3cc589011022b4a70bf26c4dc4f9111663ec55cf31b65c8cd87d12617ea187f2522866793b04b26c6583f9b648c41d0b15a4047d986166166678c497a34424d391321dc44433c7f27c4ecc30d13ec344db0c3404658ad0f307f30c9b39c27c384a19862fc448a9202252588fb06d962659ae1ce26e39ca49313bc4d86b0db42c1dd250e753ca187399613730c5e9432ce32c97a561b63cd6112f35c3cc50c94a164ac6589b07736c5245f41c26c859c60be35c6889f3ec33c708e71662fc6590144c30c584cf2022cc7d8db0e72f4659321522c45c9011a22648c8d747d6f11110b13e36c2e8632564042749914e1dc799c21026b836ccf2c43446d99610432d19033c8f0764192f14e39c7988113e5e84c9361665ca4e3c897))))
(br 150
(k 8 26 0x778f32b253c7d92b11e5dc584cf15647c7687092929c7384f9ae40438cb90e71e66184a4d141c2a4ad0b09c29288e91f264c494126e4a47691d2924c48f8fb4e4102709e605f9e6778db4643cd2b15a0a92dc5f9ae0cf3bc3bcd7284475070ab0e133d010e10f35bc7d93b2624dc8594115a47c4487723a524949010e136cc30bf1663ec558779865ca961e641c808d113e494b108109f19e708779ae2c2bc8859b66548e859a52152a48548e219e58870aa21da448ad0e1284525411550cf1628e8a79c26749292b3443443bce11ce1a2949072263ec718ad4e42ccb90a125225e1de7990b2461dc899c22c4c308e9de3ed310679c22c48e8c320e80aae09d4a4204713123bc95879067902bc8d49492a4928ad1e635c76867a32252a08892624043446b9620cf384808a926436cb949c26433cb112b53cac88f17e3b4cb)
(br 168
(br 147
(k 7 22 0x4a48896b2fa5047691d0793843ecb126e23c76a921b4388ef12a3387994238c2c4ab0db2dc568474959a250c4a4b114935c1e6948524945683396e40839d291ae284591111c21de8e8e31562dc659415e454c689212925f870a020ce8c80ce384db344718f31560b4b903392b29223c909023bc898e32fa464658f31422145690115625489)
(k 9 26 0xa1859a16678959ae1e6c486790b4bc8391f12a3bc2cc7791d1b63b5390cf1de0767391f2f41c25e8c30ee36c4a8ef034124cb0932fc4749c97d16e4dc7091f1f644c9580d12b0b73ed29094a56149a20db384768815e44e4c49412f25f48ea022521b739c538708b74e4658bf10c2dd1d139404bbab20ef4ac9d871a3a5e42cc831653cc6b85891d654be89790b4a43bced196129204aa9392925f8a98959de4bc8f9371421c22c97a12f3cc3853925632d5915a186345011e44045e8ef2f22dc389590b7284688ad25c2163cc6191d2c45088524a4e48089d2243bc4bce125644c1e4e32164741e5312822c45586da521dea48708ef35c1e4bf0c34042043bcb39c62749b92915a1c4a48b232c164bc94125242cd10799624748919c186588cf252214569612864e45f8cb1c642d190ad11d2fc958fb15623a4a441cab344599721020f24f8f314e19e4191d12920e3ec8591112a5097907923a6882851147c1de678a123e6b850a721a22c83ca321da3bcb911325e35c958b0a723cc1e4e326e1244ec619722c4345292e21065e8ab3840a4b709d1ae6583bc810ba4445b8bd13b384bf0d122456488a022421c20fa678f25241e46d9620ba6884bc73a1624841ccf50c36c4a4d11c43b4b90b947c658bf0259ce4bc8f97ab0a1688895a0e1ce6894308336c9c82fa262b47186899620e6b8859f60f28f8839722fc390bf1ae4ac9b0d11b63cc7d91f12a5b85c8811115245884088f1723445f9371e42dca13bc2c4898cb1c647c79a3212a2f468a021592f4948ad0cf484558711393442085f2921025c91916436c61919202448862862be8593712b4bc9d8bf10735c658859c617a256779e608336c3c98927a1dc6593b30a2f4b11373ec3448e9121624dd1f0fb4c438d0111f464286689721294aca78b926e3ec80a921de2fd1319d57))
(br 78
(k 8 31 0xef17950c97937444e48cf0427081512935c5552b03d5c4344712624f4125410791a258868b526744a52515a1c2768908b2941345890b12562fc4f8950fa3bc2a6588f2a48688b2102448584ed46480870972232404b28cb1b64c842d2b1e6674444c30a75845c8bf161554344cb19d1643850114935c265250812b430c36d291da1b435d4912b2641f4b30ee2242c8b0a322ee5c8589962fc4a84a52b3440e27695a16280a96cc842c8892b19c798888c32c2709532420ce6d8708708ce778888e112b41ced06726c59d1912b2523ec8990b23e5242c4948f3216504a49252e267867a322563bcb70ee164448959a222256870a022e4464cb0ef264264bf0958d733cb352c12b344cf1e630c658d717e39c8caca0c31ae22268895892708aca86142768950ee10285840912164384990e12cc36c8597205aa48439361ae16290a3210b2222dc8c8592045f8b91a235cef55dab)
(k 9 22 0x2164f9190ef19e39ce10e73cc53879a020b22f89490644c4dc679075842645f8cb38c5684a52b292464809ae1324d84a50726e44c778779b61deb586d9ce26e9e888afa5644dce30fb47c1ac718db25242d2f19c30c30d252c21862b8db19617c33ce30e31f442c8f0d73ec2c49b1fc5ac9c91125253c979072262fc39c8391f22638c77ab632c32c39a461371cc738f317e41c619292324bc56a161961525e90b3ec1de6188f1a24dade0e74bc7990b1da19e948cb13735c59cbf10b4944aca98ae1022fc659c63ec4ac53cf322620c808cb1a235cb08fb13741d8d12948c4444bd3915a4044d8cb10148c3bd2b10635c29d611f626e83b3e0709de718c32524dc80877a56444898779a22c26b8cb0e73ec584b2a0e1de918ce2a64646b8671c63ed1f0f31de2463bd2f29e2ce898fb0bf47c538d112f1de44c9c91f17e9b87399626e36c17cf31968388393723ab0839d2335c7f0813cc859ce474a78408bd41c19d370930bc204d113606b3cc8f1234043bc83a5619e2c2778b320c3b4ad0ef47c4ac7790735c344fb0e720e658858cf10b2643e85f19671adea58266708c326e21cef0bf3b4798a58db41cb9))))))
(br 75
(br 141
(k 9 35 0x1c24fca78671264bc2c877162544a48a1986214388a107723c7991f0f326c2c45e9f62227782a5290921644e89310a47c4d8fb16239d3106d986448ad0c496e8089f9c65e417a4bc8f8ef2dd190db2443cca701ac5891e36cbd0d247436c9795527a4749f9293cc2f55113a2542f53114222428e5e91940419d2b0a48921a5110e22b4429ae0ef4442f4e11c63b48e93123e5e4429291423ec538ad1525981144287117a35d291260814a4a493d2ba24d892f21b44d8b315a1dc4a8ef0569b61b679873166624a887d1ae26c3cce10731c44aa221c2474898ad2aa41c6b98910e51c5e87114e24c30951252b08b0879949204910888ef12531129262718948b21c28085390b1622b42688f22626c7184c9e61dc384799661c64a8b192f3bc80a321623cca488f15a2c2898910db1028c83ccdb35c538a496141c464ef13f4c45944889938c21c9b07996e8087712f23a599525f835d1d11e1c4858308858e217a4c8851262fc438451121752910730c36ce72a22526643484ca922cc538fb1ce35c4a9892a226c80a2216e45ced32c38c384ef24e47c568912d651c5390713618c348fb1da2ac959191522ccb90319060c65593328638449897996404488838e12a41b65b9de1ce4d86585b9020ce5894f1064fc8f8ef202898838cb16459816294a3a404488b313644c548ef2fc124808895e4204589f62e4d1)
(br 159
(br 33
(k 8 23 0x799626d8c31de1dc4a84a45c8ad18667a4241c56430c9f3844d8a711f2cc2659d0ad4c45481c4b112f3844bd1904f932384b71365f8389ae119264bd1290549325447d8950ee33ca08e2244768c332c1622e85499626c8e8e117a8085ea2e544bf19e53c5387996e4dc2cc90a260db2a45c8a741c41c3b0db30c36c9b0f30f32a4d706da5e404cb0a94c42f4ef1431968c85c9f6b0a0e38458854af61dcd68fb2ba4f42cd4124219e5c82a458a52e08a092117245c79abe252385431de17aa884f571174224488ef1322a5490b71423853113b465250930b74a44f8592922265f91f1ce2e49992b14e33c598fb11e32cd10688e2252708799261dc5c47d17a1065b8c38ba2541f54915a32c488388679022443094917a4c8388b317e134658ad1a22544889d26e2e43e8fe1e67784a8fb2162dc2c4db13629c59867a9235c4884a9963485e90b20e3ec404b31de3449089523d11)
(br 51
(br 153
(k 6 25 0x3ccef2262b44184c93e1868b91f20e39c538930e138c384719662526b88908599e508589132329589d9721727d8719362223bc708f32f4808778e134409936c798771c65f8b91ce404498d12a41a4cb)
(br 165
(k 8 35 0xc26a4569324a428277972256a889511d28e688d717a1294445391f20e44c778d71725084c879a925882c5291c22e46891e1a22c84c9221274a47da621ae44844a021de8c8a49714dc1e66d8c338c2fc679e65452916629cc596729e3ec8f9372fe186aa8e71c63bc36c54a562525e8979175844a5410ee17e48870a6219e56830ce135c2e50710b4644dd010cf1263ecd10f3202345136c44644a4d12026587989b16e2fc858c31111227d84ca9215a6b885a621066884c8d71522fcb30fb2e4494e30a71ae8389499626e8087790b4642a4658d118689b3e16e2f4102948b133c4f4db1292fcc58ac955584285510e114233d790f35246b82c529344658590c32241a49115910b28e2b52923a35ca911d2e635d370fb20e5c885a621868986589d40442d190cb2863bcb590b38d7b)
(k 9 29 0x79885a5229c738ef15a24c3851d22e4ac9b82c50b276619310b1286b9870a3e15a598388c33ec41c5f97232c2045b8b13443448ea2620c778389b61ac9b962186768a48a1274498a713b11750ca799e39c162a1936252ad91f0c34ac565130bf10b3845e9661de9886188599e7d841d4935c448678bf2265c88995b2562cc7d9a225265af61453cc658b30cb39c4e8d726e8083cd7b256244505251125246789d95219e948950cf404568cb38c2dc95895a2632c8094723e8c84c428a949713852533a2b4aa8708bf5842c46d8695047d8b895d12930d110b1063445490db1f66885892a1c2444598c317a3453d0d72242cc2f4f34044a426cbf2e44951910b19e898798e2b32ac8508409322562cc5e85e962948911115242dcd10b21864483ccb72a4384d71612621e6948d12fc2fc6887610a2524c9251ae5247d8ad23ec588b8c34dc1ac4d8fb1a247879a022168c83bc6b2e4494618b9216464e35ec0db6b45e9594a48f8692da5549e894ac24c4898fb0e15e4719451224dc445491121865c87d99d1ae264a9113252688ac8b740444c6ba32ab82a46932d63)))
(br 78
(k 6 21 0x2c4388f3204678b92642c4290b938410688a924c444c8f12a2c290876a32224464590b135c05a8895a0f33845c8b12925049885915a1c2909250d71c442d191a40e26d9964042c4d1)
(br 104
(k 5 13 0x5b96224c428b91de5e48986d9c22f4a488f0852cc21ccb)
(br 24
(k 9 24 0x418b31023844d8a70fb0fa4ac26986222588d71421645846d9524c43cd0109932c385211012242645888f1121f42c8a10d62a4538b3136474958e70e716e5e84c99694885a3213e17e618b32e45644c8a716e33c448409725242fd2933a4c43851909932c5690138c21632cc3256244808a90d611e8985e9e60e13cc1fcd723a4083b061861ac27992b21644c9b89115a404630bd0810da35c5e8a7112948479624649591f22641c509212024185e8cb0ed264619012cc2a4474cf2e402a5f854996494568b920271a960811b627c7f2ccdb12c4a86515232c4d8d71221f46b0850944a41724c9c22c86184b0921c2678b91a42e4890290851a5210811ae26c7d8cf122142248b91123190107f0413324c8708e333c0d64c8810c64c4769221326583fa42124509011741744d14e19e30c6951133a0ba4c8892c4204488a91e632c8886193247c3497ab184d86da522f48c8a7216224384cf0db264958888d22427d8b0ada47c485131ce1325987697203597e6d9c61725689d89b1ae838718a932c42c958718a1a167991309b41c6591f30d33)
(br 153
(k 7 31 0xe32aa5f93b3cc8992b1f61a47385f99e29c3e8709222542fd4911218644ca10b9252419310799c24952112505f4447108117e478498b92b44d85ca0e1496947097a1126b89486b95f4444f889242244b10bf404444cb0899b63bd190619c250d1f)
(br 177
(k 8 23 0x39e01a1424c8bf4a4495214847d90b23a5044c8893323884090b4c45859d0ef01a8c873c5ba528886d8c34dc152928f3142718908bf20e1dc598e70fa254448d718633c7691132c1e6658679c6808549012322c4979220a91a44c911232568485cf112524385591961228096533a2b4cc8e7a320d22645b85d0e233c5f8e11ae20d295142a43cccf14e1dc408499c626c599721962fc778a126e38c708309021dc0887d09a1864491f14e0d2358808b11c26787988111e6b83187716629c8f86b2f4264b912427c618494bf36c2e48311e29c5989b1f639c464e315a41c26cb7141224254a10e135c24d0109932c850bd2b22c2a488908f4a430c850e22525ccbf15a32c808588b319647c778bf2024c861a3225247c738ef38c4a46da6e23236c618d727c1acb90b10f34a4508799724dc719011c21f6618cb33d57)
(k 9 28 0x1211a48120c2c8e70b70fe6185f12a1dc30c7d099224568889222c2708a714535c4a4a908912945c5e8a923c4446b0db1ae3bc549134dc2f430cb726c3cd010992cc186ac92915271832929092404479960e31e65844288f1de679722aa2aa50c1d86b17212941d3b2924dd73166186ad89b24e25e7791f13b44c5550b09d9e61324bd0b23e62ca49131aea097e0d223c388b11812649889485b95216e388fb21633ca089b8b72c4508591221e65c88906323c3cd490bd1864c892a62d88988b9132ce88e8a12b42dc49a020614a49b87717e1f44a88919e30ca889b2161c44385d2823b44888f32c184a486d8e113e205290fa2544a52114254433cb917e2445ea221c20e72a5291421e6769251727182dc4fa52132a0955256564a499d03086a4a5111292b45b49126212b2648315917a8085c9292022c85b96d2242dc5c8a112a44c2e9410e22c435ce1122292888d220e1f68893147dcf0cf0f32e4b089b24a2cc3cce70b93ec2c461a0e2521c4d70d74c41726795a19e8085ca6e20e3cc45d612024dd490990e12fc5c9c613230c8f12920265aae398678b715b2fc3bd2b1ae50c9390123e51d19))))))))
(br 165
(k 9 29 0x19e2644784797e17c4d8530bf1c42ac4d8ef2dca789e9ce17e8388e9a21024a46786d8e623c5990619e9d8b90994dc8f850c5b8f333c8f8b31367d85ea021f626c5990126e24d131434ac2ce5b9c617e42c42d2f2fe57c9b8e323e1dc959861de4bc3b88325230c5992b0ab36cd70164cf16e9091f17e081162908621e60e2589b61dc4a901081524384ef122162448c49492224dcb0888a525e8224b146438c928931862ccb90db1128382047111e584a48853455102fc990d22195a1511b60d27d9071da15c2dd1122e218d132c28e5b917083264898fb25622433d190992f4a48a888c9de4cc49d0b12f5c461d492562ac6191727a3ecf30f32a247c9b8fb1c63bca107da5216e449a216e2c48c8d14c41e697a0225e33c8f8bf1de4dcbc91d20219e798a8a92245111191de2244d91711730c598e322617a5f8a91a24783bccf1861e68b97209d9e68c9311274a459c7791e404d70cf2324045c8d72b42f436c7997e35c5ca0e19e50c9d95b28e1aca78c32163cc18cbf22619e7d91f17217277877a6e1e64a4d715a41c1ac5590b1a247c839131f64782f4f312930c4a4bf12f58423cd126e50c809490db2922f5111111293447089123e44c2c8ef2023cccf13724a4485f95a0c323e24c768b744444894a322c4549010cf2ac990ef2e44dc738d741dd50f3141494e30db0cf45c7792b0d2524385311a2224264b906d8cf45c7d8e322639d2910b1e68ca8ab18678bf1da658ce05319e124599021c26d88f0ee19e4a86daf2132779070589b61dc778e312a4c49097e25630d191192b4464709ae13230c56a921022c8890ef2e42ac41c713441c4cb1114049d)
(br 148
(br 24
(k 8 19 0x27c5e85f1e638c5c9071361e66b8cb11130c4e8589a21623454909b0f34ec858cb1a25f85f90722e2743ecb30992c4c39511c6b38e19024ca4e655631f633ccc889362484689510b089d2dc9090b20e7081a4e12a233c204b11328886890a0650ae32c7192755c4e8d10b7384428fe6d85f8408e119e344589b620e418890f323c17e5891715222e5c8cb26234549117132494b08cb23255c9390b10b4aca8a5ed585996717a1e6b084c996345130549962265994310642c2a4f31f638c618688c30fb494b106b21633c658d12fc6c40ce9391d5842653310a5443ec8392f49422e24a2213acc8708999522c4f336d7b)
(br 15
(k 8 22 0x24ce71062ac4acd710748493873a2617e484e31273ec30c5f8cf059544a39273cc4ac6b8839861865e82e9262427d895a2622e5f902152658898e70f3384548b92cc2565594309d2cc41c431062fc2dcfb34420c55c4c943205070e25c45592f344998678d21642dc388631361cc438be162448ad04397e584718a70be32c6895f12f224a90a927c162ab88913650d810d16644986890a2c62dc2e8cb10a6c47d999222184938d12a23f8a89111522b47d99913a908938a94642dc4e85f85f41c6b85f9e660c5987f24215221933384db)
(k 9 28 0xcf055cc32c4205210b226c7d8b958c7186b01a1f62ae338d72f46581e690a5632d5108727435c5ea4e2422f493a2606319cbf11117a484428ad66430c4e8bd0e345c5fae21ae152658e30bd33c19d170632fc4392713ab3854845d2f2f47192117e3684848995133c42cbf1522dc5e8fb0b11c22f4389271f66b93e1ce1e670847a422a45c96612b226558fb1962fcd12664bc7995124a41cdb8ce6c4cf9453860ac8887f3021cc2185b84083e9525f85b99e32c5682c9320fa6885f90e10e2649f36222250c4d87d0b25258110a1524484e8a90b249c688611fc26c3e84d1561ac2583e8ce3b42e8b30b221c5e89f545570544d117a1a44c85d30230d630c2368276274b10b22b4448d155c9381846889f55c3687d17a17456aa22152113346458c4284313a1649d88ba0e4cc888d708542cc28f33842568385f13e174339171123cc5b9cf2323ecc381946749c658ad1332642c2b19331a224c4f8cb2e221c3f952b784c8590b1204548890a932c2c4bd151196688348a926e51c4f85924e2245685d10a909190b713a7083e869083264658d10612146189b07d12c4987090e25e598e715127c38467b0224e448ce0e11b46195110e2faf61623444e91101a2c616349cc3af6214b8b920671e6939c20568c293abe0ca2642649d18644443ade6c4c0870a422be5482f13e17c3f8730861022fe5485d0b2184b792f1a22fc2a47d07f2242b8870b738445c27d2f1964dc718d70d1544898e720e5fc50c999132fc670cf29220e5f89f10e9385f8711960d2888f31da2dc568991124eaaede8b18830810bf2a420cb1226ab80a4b154438d2b0bf1c29988e8f31ae2b4419712564c42c87112f2a46d1122668c867842a666889992b15a2dc41d3b57c15a5489913a3849f099ac65445f302d58548e1664db)))
(br 24
(k 9 27 0x24e0711c2888690d635c9592714244c9d12a132488ac96224e2c8bd0ad484448d12021da564a901ac990999326183bc995e4e10e210248899a56122938679720b9385211ae2666584c9421225e8890e12c42e4d12021010fe29c71ac22c44c8711962b4a958c5642fc8112a36c5b8bd0ba224589995444bc4bc6724e244569111a29885c85884acb10b136c768e358ca099e1325f81b49932c0e96d0b15442c8891522c6909011a2a483ccb12c21c4678b90cf264568cb15744c484e11272a244c5f9b61b65b8799c617a274b18e147c1e65e8339c2264388851332fc4e8ad17219e5b9de8c8605113bd41514a49131f647c838e719e4ac9b97d1c6b191710a4c45082e8b14044ac8b91d27a5c8218798ce4f43b96719e4442fc77917264838619727081253848f8a923a4dd872561c4589490e14c413a504a4b0e2f5190e1232445b1099224431671222a4358559624dc958619722c2a4870a622243bc4bd0b1e659489a321e62b46b859275630bd16280aae1e64045c85728236c888e15442e4494b1344099464549011a2156588b90e14743cd110ef2a22c4a08892564c57d58c156b1a2e61d27070ac613a888c317a4c46887084f9a24445b919544c08b09192a416293a02664c3ade0e32a419e4c8a914e135631571242649d0b22e45149e8bf45c2644ccbf17a26c6581d0e224476a82172958a1a920d6508b126217a6883849d0b12445ca4e18749c5c8b117a344c0999152b785c911544525011122c62e4598bd29e2ac9d8e326e1e68f8b299e1de1026da4e2b45b9712a21c67684c9962c617e4791325e5449d92b55d190adab)
(br 15
(k 9 26 0xc48610f32165487096217ac092b0a94c44449126e5bccc8408b886d9021025e8ef2561ac368cb17e4c8cca62162908798339b62645989b0f32ac6590b2a42664c9c608f66490a6e1525e498a4eb1830c6726e38c5f8cb19e35c89979242809332646788f12a1f4429071ae2f454855c5d40419c8115748410ccb0a90c627c6d90b4c433cbca4e2b4264691642c2409791de33c768411620744a8a10524c42c834a4235c36c5981d12a4846b9c24e8549011624482148090715a32c438b71223b488aae0431124045e91155d21162a88a0855aa24dc658852c233c9991113a664bc8e134422e6588f1013cc428ad0a92649d8598cb10a484568f3132405272163b42022492b276494ae96f04116226ed2ac6332c4877aa261c10c7f242888499c6a48348cf12b3bc4d8fb0bf2043b8a914e2ac598679a238cb90991524ac6795117213b2f435d2b2262dcf30ed28a274bd8a72762cc7093711e524b38b917e938588d716650cb093710a2b46d8b724e32c548b91c29089b8f338c3844ccbd19e23c448ad16e0cf504979322ae5489797216ea89de1471de49cf347d19)
(br 213
(k 9 24 0x1311b65843089b927404565111a2604b78ab42ccf264673844889b10115d19ca91962263ecb31590ceab849559132b8899b0a2624bd890bd0e322e54a4e12668ac61322841498524e5c4709011a21649d070a224c468af20b140436c67152448b8aa21e633cb9028e505632a2ae9b655c9d80d13a8c842c8f23a27c5bc319321a2658ad0db41c5c90110138c4cd190338d720e45d63101544f3524126858859ce0d27d8999c65e4598b91c217a8c91309910a25e5f90716e4c4718cb36c32c478850e2164a88b71ce3848997917268ace2322648e92f1721371244893d2a24bc344b91368884f8cf0cf515010cb4c449c5c9c608333c618d11668f827d0122220498937152162688b91ae2fa561b626e25e6b90b19c5686da922b2739071192dca19510994442645ca562ae8989313a22210aa28a0a324dc8597e0d71b644d5716e5589992723a2e4e3113266232584f31422e43848593715a4ac8e8b938c4999e22624c88889a662acd11114c4ef)
(k 9 36 0x619322fc6594715a35c4a92b2621c4508b10409b6ab8ca6786b1ae2f426c6d1951f4429c22542c214b5219e1342103b952b882188218633ca111150433c7115915244c8391f0ac9c6998bd10a5c49b8b20b322e888591842224c9221529389382ad27264ac87128ac48548711022f4b105497a36c3897910a2dc659114c44dd2b0359321667093ab18248a92620951c21c56337a625110bd244658d71a4196b189b27627c5f91f16e50c11e5e9e64dc898b19c609d15626c65a2e4ac33b7a22e67858c95b124c5271ae5e50109334458c2c50126e38c6b8ed1524482cc584672642dc5588f1da54897a021c28f842c6738c2a52b101282444658bd49c384494671da47c8e92b10149c348b22c29b84049924e1849b84c9c24ac9d101101564889622b2448a09792c2688a08a92024ac88ade152152589791a2174428ad2229899961c3449791f1ae38c6190b1e62b49284b10b1b6ac8ed22249d510348a90432dc61ac641c565411962b46251d0815e42c9990ac93a2a4a1089544808549a2142888348ba1527092710a9088e8db24a22e264339f620e958564673cc4755117b4ec2cc658852422b4808991e69390b1da125664124b083bc61a6e4eda5216b18ccb1224ac3815aa20863f9214442b2809c6a483590b1171de6789b1562427d867a4e242718a91661f66897215213a51cf317209d30e799512fc33cab29e21665859ac22ae9b84ea4e2ae898b19510812fc859b61965b8798cb13e564859c628e2ac9d93325e3851f0858b94cc9793715647c9589997a13a678b589d49c49d513bd19))))))))
(br 63
(br 141
(br 92
(k 5 22 0x888e122648c2c93226c5491723a41c2fc931422b4318ab14e1c2618b311e3ec348ed)
(k 9 41 0x54c9193f10238c738ed2ce4bc8e8a726222414e35a5240439c3508945c2a4db2dc284b10d742c1ae4a8ba2744886d8a60951749b02dcb112a3b4a9232204710d70f225258a2225e49832a5b86b08e4dcb98e72166b90e152428ca95a0db45ca19132724bc9b91f24e1a492838a32204508932921e45889110e4c84449496e524254809ae5e41ae5b8e70d252435cdb4e44491930c38429d192227784a89313229c9c823cc3444fb0a91c2214568590f24cc478932262244c8912165e4a49512023bc7da0e1b639c23d2922e5e4988499de1228887394e2145685ba023ec4c9560d724e59c49887384a49172fa57c508ad1524a4b30489670ae254cc8792644787d0e635c738498f317c3bc9b3124642c8a902fa2259d39171494264888ad22620c2a4f34a42459104e9b65b88b98617a4e5510934c41f436d190db2643888f12939c838d70991b6548ca89497a4649b1111dc544951113bc2651d0db091445312c40a92652938c38c1364c85e96238c3c85f2a2798932ce41d010888bd3cc1684526245c619290bd404b30db1062dcaf94f23e4dc9190721624c809512621f41e49f92a1343bd130f32f42548f0db35c24ce70a88bd2548388316e24c7313315259c24cef2164c42551126c2f44c9861b63cc7390b0b230c9889320226c2648891e8b8b10a2932272798730899b64a89b17a23c6b93146423a2c4a94a42722e8870f324c549667097e0ab222215490791224bcb08a72f436d192f21643689527227239c9911944c7d8e312b15660c948bd2dc252644a496211e9889314e2529c86dac21c64895224a4640e2949524484896624680851d292c2544768db41ccb08925213a5587391e1125389497e14e778888f24042725e92209332c5597d2262248b8851de4d8588b709d36c559c205d252558b216e214478cb14742ca90a92cc2ac5b8b13ecd1))
(br 159
(br 78
(k 8 28 0x1554443159cb922e2cc718cc9c2ca82cc312b4a885f8e23520e870a424c44a859031244448a12021c2688888264c305aca8a11a2164810810a2194ce8711951a4b124a0992fc3b8e725623c7d8a707927c4a8a111216423cd104f89336c5f89916e3cd070f312a568618bf1a223c3b9720cf384e35942425894935c444948890e21a44c9960ef3cc658679621a42cc9f0799c2bc907129344448839720890c4479321a22c8618591a20e4830f3196488908e135d7d09946420c498e111e38c538b72621c68c847986186588708a11328582c9961b6464910711192c5210ad35ced)
(br 51
(br 153
(k 6 25 0x3bcdb23e35c8b8650709326189f1622843cccf2624044182fd29106888679262cc5388595a10a688688993ec38c499961e619e658931021ae618ef1f647c8f10b1ce47c7d89f22e9b85691124a3ecb90cb14e27d07)
(br 189
(k 8 27 0x2f89b0f24c902b09c2104389491393441d83c8ca093166408e723a488b712511f2654504f932be847942099384590d222426424c812a44444c8a91c2588889960e148c6784f9f62dc3ec35a16196538328fb14215c5f9ce286838798cb0ec444ad0fb20e47a5211142c618db16e32d310f34042643bc9b22e254548b713e29c838d12ce44c65a6e0db3bcac96f28a50c6590b25247d190d115a2a45f8830c62ccb39272262848f91713e494539072e40bf2652322e49c2f4f31432dc8984c99e56c9591d14224a5c85ba622b48089587619e7d86d99642ce3)
(k 9 29 0x7d84c98613e102898b91de45c738fb088ae67989496229c29c5b89f48cdb0b3186ad85c8fb20c2fca2936129204779132865f44a4f342c13227c498473845c8e71421e695825a022b4ad85e9363ece305d1322042dd111de2cc48cf32e60bf1ad5b10b1dc1c6c5896222958358e208142cad09341c4d8678bf2e45bc5383b1522e4fb10c2049292914e12c57d2b232166ea8358c32fc1ace315523257c830ab97eb08779072ee49c8f84c98645c5388892620e4186d9ceb98838bd26c41c418bf2e42f4678ad1322844989f25630c858e723e918a190b20e06c7382d09647c6189b172172778a2a26cd8898e31a27d8408bf1c626c418d11723ed5b05990238c318760ca2fc619aeb1842ce317247c5f4ef13e41c8b8d71f644c68a6e05d19476849a222a4318691862f458d0132c3bc58c978ef42cc39372be2cc538d722e47c838b18b1abe798688ef04c42d131133ec42c658c31262e4630b11363bc979075cc8f0aeb08c31f60994a4cf1ae39c7691d0e15043859b0fa252988949252c44a4478f35245f46519629229c498cb2444ac7d8e723a688708b222442c4bcef46448c898e74e41c2618cb4dc51d010f30994bc73931216474bb8892925f49499d15a494a1891a0232ce30d11491e6b08738f319e3ec61a522b4344cb05b93234477891444584a11112269b85487da521a465a624043bd19061a722dc8e86792a1867988916626c9293114e2b4658a120271b6206d9c69186da2e44c77871a161866b88583597e79830ce716e9787195a16e1d8599a22521527199618629c6b91e23238c898d10db2cc3cd0b25632c5889333c42c538d13ed9f12317e51c8f9171f63445391d2e432c478b941d4b)))
(br 33
(br 156
(k 7 21 0x5ccf31ac5989b06b4ac48cbf22229c2fd070f315c5693128e196328fb0cf1ce32c6d9211664c47d9290fa2242b879a226188392934427a918fb35c38d1f0c30db17e4c9720e230c4d86195a778718d70a932c8f9071a22cc264fb1da26c8f)
(br 171
(k 7 27 0x17a6d85f0ee53c494bf1721b661949041a86949370bf0bf2a4e31ce19e5089490b56c33cad0cf18647d2b06d97e4d836c9b1e68388592b4642c4619de1de2fcd108308116e2fcdb09b39c7791926e30cd70d13ec36ca709b1113ec8090714e2fc8f0b117f4a44ac91a322523288f1f6244809311a26584085097a2b4619251962e4b3)
(br 201
(k 8 25 0x1ad1f20e2ceaf8999ae5cc3b8471de1725f87992613e958a711320e35c778a71264186b9662a630c5c95a17e24c3b28a54c6197910e3bc948472e62cc0d8bf3cca18930bf42c738a756c2646b91310e12c7089f14e2cc618ad26c33c618f31327d860d071e66584f84f98644ca190709f2e440a6e06a12936c992562cc9b8cb1363bc538ad1f6202384cf0cb4942645ba3223a618538db2e4e30d10b732c3889b0d154c2c4bf1862a68e88c9da404344888c34dc718889193845c8ca1f644c408d116629c7191718647c708ef20e4bc4bc798c316e858408ed2b48f)
(br 216
(k 8 27 0x50cb71e620c2dd110991c4385311221e6a4832996152478409a21e63445912911d345511290e2448a288f4042dc5f8ef23e35d1908f2e444c2e8810d2568388810ca244508a90c34dc6887999624a448ef1211364dc948b71112526591e152384e306b4044a438ca94c445c3ecf310659c204e711eac84f88118644cad0871ae4dd1908f20e36cb95ec20e389250cb264bc89ba2216470a4a4bc438bd25629c5988313e4747689318633c1a85d08f26427d1115a3852907122268879943226186919491f628468ac217e32c26ce7129444a09311c2152b08872a22845385baceac84794320e5c8958ef21635c8fa323984449916152430cb90b2344958549ae3328e85c88f5442b45c9121c22b42e51114e4946593725e4ac3ece71a2948979294c424d011291293cc3cd172aa5845cab208f3bd1916125e1dec59132162cc5c9670e726c6193738d4b)
(k 9 30 0x3ccb72fe4a4598db1de30c768369c25e4585492822868c87d6042c43918122438d2f0b1494282c0b3a4c4254389a21c634883972172404ad0385012fc1f91d1421a47789316236c5b931119674538b30bf26246465a4a27c3b4ad0f319639c7d90711e6b8b09a22e4a902b473252144508691724ca222924a4709612222e456aa2119494a4838869584948549a24742c450a224041a4ad1c22e52109b11e0d2388889c23442c88917232870865a22252bf91911326e4a5610f367429cb913741c59c83a861223ec8fa621c6808a49190db2e4708b71124a551025658a8a1ae88a524c444549099474bc84c9c2262ce850953584514830992b427c569295042a49107154432c591122462dd0114510b604b08ef14222ea18a92a2ac8478bf2e436cb392b1ae47d191cc44433cb71961745154925e688978bfa523ec858b92ca50c768ad132584809411434642a494ab2b188884196e1e66d87189332c56c9f1361da5684d8cb1062b5070c32e426c618619962b48f065aa220eaf858a867da4205b9e68894320e2fc42c8f1ae282a285eb3a2245e4911521e680836c7325e51c4883b33a50c9090132c444479434c432d371590d2164449792022a46508f1966884c9c61b67091908317930c41ccb2261de478b30a935c9b8918e138c44d191f6928618db1ae41c658fb5840a6678c32e57b08b85f9ce9792512935c38d430f3204b086b95a0cf32d471721ae45d7f0e34dc2b44c8cb1c47786594e19e3cc6b9171c63bc8f8a723c2fc738739962e5074cdcf)))))
(br 60
(k 9 32 0x499c2584a894927221c2c9312fc90919106404948b107d8f338c24c5f9024dd7b02997e1a4808a90d630c8b89f2cc2649b05faf63883cc9593227c388b31361d8678c30fc0ba0be494448a9136bd9013cc618ca29c5ec4a54535c22e618e3136404ad08109f5ec4da0e12936c718b3152264cb17b34430c718a716624c6d8511c241cb910b17b22e2f66599e47c204d70d726c48cef20e15c538858a72cc45c858a39f641c9323c48420ca9a221c6b09370e2464484cb1114c423c71a022a632c2ca522e42046195a0bf3cc3cccf28632c598a71ae286b685990b1de5852f0cb41c51c838d720c8f838972bd8194cb34420c33c928e33cc8c8aca022de6b8591da47438cad1a241c495372221265c81a0e31dc47c4d9ce2cc6d8598cb21c7d8a71ae41c26d374e54b038a5224cac93123258427c99152404688cf0345452c4cb0810f323c1d0810931ae478912020ed110bd1869c865a6e2225686b94218617e479722c24e44e5290b2244988711964048c90b23a132768ad0812e4e358c1c27999d09f2a415c8c9322445084fa0e4c432d0112944430c258fb20e29c59861926408d10d10d132c3bd0b16629c6191e2e42fc4f8c32b533)
(br 24
(br 177
(k 8 30 0x4a45e49912235c449a91961740a938d71464588494a9194ce848a9225e3cc8388129232c4f8b3504252be91d1da174c89c533a9885e9422b46785ea2215a80848972162688c309b1421e64a90733a50c5687111213e2cc3b8992a49e82659310a1f46ba2223a36c8c9720799c24c97e13e0d667a2619b17e4c92b0e2524328b32624a43e8d715a29c4f919174658d1202132444b10cf1173cc6b8cb14e39c7d8db18d9912a9e9551da474538b309927c3e86515a1c45084fa5235c5e8388b2226a084c9224c4a48d12021ae8c836c9932c2cc264db0ad1064c45e90116629cbf196318b10b92023448904c9c213e5c8d715a2448c870a26232a48cb262284808d11621022c48955d810b938a172888d12022c42e59d12a08f3bd190b92b521)
(k 9 27 0x428bf09f30c204619320a6345070bd1c4444830c30c33ec8ca6e06327cad0d729c35c18cc32dc1864c91d13e2e4488cf17a1c44494926250c929292324ac808fb15a284e30b70b32048c92919e444224c308126420c5b8ef122284538961861b63cd2926c26c42c992269b89289b16e16e3590b38c1061324d97e35d0704a98635cfb0f316e1d8619192b44444c84d97e484508a923e17e7788520e29c5997206b2dcd15ec2a45f89293630c174bd17b26459996136264408b925e38432c264f31ae3ec94885902404568778cb1f6484689071ae2cc4aa222165b8b95ec8f08317e132494f30f350c258709860baa888094212a9086594e1964d84c8b71e6978548690a919e4c8d1136132588b0a421622a465070932618509615440d08f01a4dd070478952c21f45eb325444891d1a232c328a70d22569b9014444444095a2c241c1864ca222047197215a2a45c8db1e65982a44189126420ccf14235c908ad14e1324d8cb2023448509b1292fc6b84490611e6588596e1424047096d08f584f31291de3482b9b61863848109b29c23cb30d746430c479552e43cc464a9136554a494326220c6587da524745092111d2e45690138db152c102548888cf264449291721a4738a70cf27cac847996344464ac97a30c2a4708204f32fc538ad2321524785ea7a4c4659011a2202448a10990c3204478fb1963445492a1e6254548a11121a44096218689b32264c311e2cc4889f19e2f4538204b94a42c8d7142504989491a24045884c912132659190cb2b4495136042224f8891862225388f196222588a4a4a908858cb41d33))
(br 189
(k 8 25 0x4bc2cccf42c5b91723e44c539392c24949c93238c4989f16e47c898b314e4942644897a6d8718761de2cc319252be4a44389f14e47c8b8b156c2fce705c93238c569360cf14cfb0bf04649c33cc32564bc77835ab644c8c901136a18888b734417e4c8b110e3ec858bd069444898ad13639c0ecb71c41c47d91735c09f20cafae65f44d8ed2664ac568fb1ce35c5ba0e1022165f8b30b31641d88e9ae1263295108152435ccf09f19e2a4508b14a45cc958c34e43845e8c338c809e61c63ec2dcf31de51c3bc9b27229c809070fb35c8f079a4e1e6328fb0f339c4a5070f358430d370b235c514910912b442d3122611e808e30ed464cb)
(br 153
(k 6 19 0x45c9950c9b92f22e2fccf09930c598a713644c3ccef121186568928fb62c30c4f8e714e35d5b12546426ccb0f30cf3ec5391e122444738f309f30c264cb0ef17256a160d21e65e91710227d07)
(br 177
(k 9 29 0xe62a529166504988e1129344538891364f442c8f14210a4884112a1961ace310b54c2cc67a261964ac67a0224e48c8995923e8c8398e31869b811ccf22e41cb91190b31267086b1a24045c8c32b62ee4d871a165f84c832a4a588948852866744a4a488f30688937142164718889722b4504445552c297864ce11725f84ca02149184959371f632c508d11224a8429914c4505130ad20244840494a5e2f4a1a322c2162a48e316e30c7099d35a574a08bf17244d251531b638c4088e972344448e12629e80d0b127a2224a46d8a4b8a494719322a6bf86d8b22b42e59d17d2ceb085f93d50c3eca492a2168c82b4b964433d130d124a44b021963cc36c5baa64dc5c8e312b47c444fb14744d397542c4714e12321c24c9651592e42650106ba8e765291291c2464405591f62e8b09da2023b4ad51430c6d8658fb1864a8a71622e41b67986b96e41c568b927c27c418e31862cc568bf19629d2512520e51c88937252196718fb1862b45c93610a3cc568b72842b430cfb1e647a421861de44c8b841a0e6d95b10732c27cb305f16e798898f30e745c8f9c61627d87d91e23211e618ef33a2b50b08f11727c538d70db2a42e49110b56c2dcd10912fc42d1920557)
(k 8 26 0x2e51112a2c45e88589113620c8889f24a2049593212a27c618ca29c4dcd70db10233c958c33cc2645ca0e16638c678d72b4264718cf0ec36c738d73ec2e42c86534427c7190b2dc2524646520244442c9932c2fd212726d93116e29c5990b09330c7d8cf15334465858a921e62c5110cb2b430c568db19e26c659321962849c91211254c4c96140422465861a72344509011529b86d8911524044d90b13232ce30930a91c23449f17e29c2fc9b0a9132588890d12841a2838d719e30c4c85f95acaa5219630c858b119e36c6ba3217e1f6678b313629c689072e4730fb16624c718c31c22e49787d8b71c63cc8085b9961626b8bf1cc3cd0709926c8f)))))))))
(br 153
(k 9 28 0x2c43852513210229c3309959c2c4cb0bf1c4808a29a22b42c44985e9322cc4490109b3448f09f093204a10c32fa0be4d8a11ce9b8688fb1663846d97209912a464c317a2024789b19e32c4484c9422b45c9c625242c778e31b63842aca4a0e3cc978cb2022225fc80af2222204d11121626b8b28b1494222588991c43bc95a322562044c8ad0ee3ec4a8ab14e2cc6d8678ad27c448589ae07435d01196132384a19c6162508888b93442844ca4acc93a0ad2e43cc9909932c538bf1121da8c8389ae38c265010b13443bc598d123c7097e3bc2e91708333c7399d1da4745996110b24c1acbd1c62e4408ad06195a4f8e109e89b17e618931f649c5e8cf11e39c548b12024c8798bf13e33c7111d26e2f4328b91269c84f83310618ca7093196838f29c99d16627caf94126233c2f8991222b457c17cd70662ac538e713688879a022fa61854b522025f8564b129245cce89942c778658b397e8c84e5672863bc4a57d152688b39c2186264978559e627c5391f1a24dc838679c22b277a4a1073bc7d84c9b65c85c8cf1ce2fc478fb15a32ce310c3bc214cf2c213624a5f93225e5c84a52527c9b8e72023ec1a27d8db18688850d1145c3bc928fb17e798564e124a3ec7392b29223c4dd19262404659c619e4448095a1c618c7992713e39ca90679e6136918ab1ce44c658d11f61de95a7217e8f87785591e344428bf15a3eca70cb1ce2fc40a0e1021024885995217e3289d1c26b8ce1c635c5989328563)
(k 9 24 0x35c929012322c4a919e32c2a45ea321524789f0bd2ac2a53113a1527684046722427d111660bf17a5490b2222c47d8ab205870b31362a4a104c8a92562ac2a4bd166c39c213a5c8384a910a4442e8bd102689b108113e2f4444ab16632c4a81d0b2474be88917d2a47185e85d16627c979072228082b972282474d10bf13e2546b8bd1663cc689250bd2a4e10bd2849109b106264348ad1873cc7d84e996187274870fb2e432cbd0bf1962e4538ed38c384928b112a2845c8bd1a235c7d91120e3cc478a720417e6589f18c23c5e9291c24745c9663c867871a16344899471e63ec2e52b1ae16e6583ca021724491903c867112a49a90e20628c9620f217e27cb91073445887116e20e949190b72f433cf30db2247d8799ae11240458996136202558a1996478260e12449591d15a2844a4bd0bd3cc6b8949964042f489050a52344b72322863cc8c9b111258a96a883c8cf1c61a44f82a4793cc2523c996214558ad0e3264a0858a020b31e4204d117a2ac348994440729496e09915132c5f8f28c84787913e5c832d490b24a41e4d10b12fc508d7099404708891291425b870a322e49d0bd0a129c2f4b30d217a4d8549564041566793219e4f82f4a92dc162a4aa217a4486d8ab16e22454af20f2282b0885079444929071de2249b9a211e2dc4e8cf1664dc9e9ae19e3bc479071f626c5397215a252658b706326420c9b1665f82ccf322626c6586311e2e45592b13e47d1919d63))))
(br 57
(br 153
(br 159
(k 8 25 0x7093e10b2cc264a939c30d430e135c30c630e2674b113a3844f90b2f2224428b31a224c538ad13217c839362be3cc498a198641c8f12f1e6ac836ce120e23c538d717a2b44496d08e56438a3e08f30c689de1413bd190f31c641cb90598fb14e4c44981d15a16631a2247c239611c644c9287da8632c38c7110b3cc50cd70d13bc35c56a326788886d84993612635840abe3bc739e644c26c9d8e741c2cc36ca91de8d820cb1102244678e31c438494ada2f64ec8f129262504809112b41e64d9961de38c92a861da23c4a4ad464bf)
(br 171
(k 8 25 0x15641c244ad28646479827c798db58c254cf156224808e730c444b31361de5648c97a13e5485e8a11c233cd716323e524c19e653c7391327250c8389b0ba4f8b32023445e9112fc7141b64f9522e4464ad26240463cd14b4444838ab1f635c678a112239c4488893a256ac8bd4942f44656b09f42c9694b1f6478689962b25b41c8949412da565631524642a59d25a384b10bf1522245c883a5245c8c92b0b15242fcef46c42c8c84f9c22ac388709ce0f21b6444c29492522c438ac62e42cd1933c8d858cef19e444bd1362a499)
(k 9 27 0x10b1664f8e71b613a6b84e8d733c35c470d726c2f84d97e2223b91f11d1424c4ef0428e31ce6187727659c6d8d70a62cc4d8b917a2ac6883c99e494e10b3b328c82f45f8779663ec718cb1e42389b2322b4a709da3226435d292622845c8ad0e740468868a0e96848ce11533bc4795f25e39c5383bcd742c29d1946c30c6d91b14e41c65a6e0f242d1716239cc31b659ca791f17a20c388798568f342c7091d10b39c9c99e13a2ccd70678f326220c6b907282708d13bc274274d74645484e8bd1663444994e13a4d8618cf2ac33c6b8e71521ae929190bd29ca48fb14953c9b89891147c3ed390c34ac264798e72922a4b093711e4c4ef0ef15636cd1061a2e568978d141c36c30c77a2e1f6679721a289ac609d45c3cd4f26e1c48c94320e4ac6d89b32c56c678f328641c41cd113732c3889b09b9c27785090138c5486d97296836d6729253c619371a2276839130a91c27386d9965f84d8bf11757ca18e11de5e43bc94a5e25e8c8778bf53c3bc5fa0e2228f8738c79de4ad3946c670db0bd0b31b62ac7995f33c61867a6e24c918e3232cc86ba3e2a438c36cf32fc27432ccf45c35c3ccbf26c30c4d92b286838548b1132404275252227384e91d2222f4a71211a2464989de2c20ee4dc9289b2ce29c838619ce1866b8b31e4274d110713a678bd38442c88835cc311133ce10f32741dc9306711c2ac710e32163cd2f0ef2b430c8f0bd2a439cd11061ae42d070ad9c2598798be1662ac7d94e06735c598851321e44e8d115a41c9b0930db33ccb1251e635c838cb2fc3ec6590b2264f45996716b4dd4315f13b29c5592916244c978772162ce6ba32b18929611b64a454d191292c49588f2861dea48769724c456870a8234434497a0e23a80a5a17e35cb68d11ce4444d90b28623a778429c22645c8c309b15647d370d141c2c4a491125e4a51746d6f)))
(k 9 35 0x42c4494529e1e48993d2ca4bc8f9312a24744a917142384a492912939c5888c9862748088b92914939c4088e98f2ce1dc9894913f20ca92324ac30d1f11936c474768b12225585ea9e0e13b44e8a13bc2c4708c329e162559111b6859ae0992dc35cab17c136738ab3ec0a920248c8e92f1c209648ca10c226e9e96e4a43c8912f44a8619ce7181ac7990b2f4b994b10e1612f49892915a17ca489145c5587912a2c47d8db1ce4989c89496e4048f89b41c47c222798b710e39cbd1563ec2f94e06b09344c4093b22e41c8096e47c888950f2524948b109e96e44c838559b647ca485939ca788f1f66883b4ef15a3ec4e8e314e344b305250b444a1871272152948589121ce68823ca92dc44436ce725e2f8589da16e8c85b9290be4c84c9114042c43445f2028399609b2f42c43cd01262344b393d096548589022746584e45b9ce49873a0e1e6898770e130c5985b8839266d88e8790ce4c4418491b61c4598a915a274ef0d70b736d190f316e29c8b9291ce2525489d38cbf05f91924c418fb0c641c4790b1562cc4c8ed1c230cb9))
(br 172
(k 0 0 0x0)
(br 147
(k 9 30 0x77826c26d1b444548929c24641b6858631de5048c8bd1c2599010979012648d8ad1da7197e0bd3842b5232264792b071af24645ea3e2ac405170e73cc2fc7188f0be2442989b1292cc558ad29c2926d89d1122a443889a525cc1c25f98f2ee4bc2991158c5692b0ae3cc509330ee404478ab41c0d65f9331de2cc428ad09a29c3188f0ae274808f327c2f42c4992fc4395514e2744d9b64bc85931142444b39170894745688ca0215273898a563cc4f8549565b8718a713e23c4a49b2e436cab384949312465cca786d95a47c3850712b39ca18709c62844acf30f314e8c81aca74fc0d645c9914213a9596e1b620c899411327785397a0569b64190e083162b184b17a2448e8a390e2b4888c993e5f8464f317a42c264e323c1e6418bf0f221c8989f1192ad010f31490f21e65c931252284a88b18ba88885a562228e8472021325e81de574a49e64c9010ba4ad190979224749290b2324ace12cccf0db3ec2ac26c9191d2c2254a90f217a808ed14e3cc598ad10a12a6789d101152488590b11a43cc428cf13a2cce106d97a152778b310a2b45fa321e65088c9012242ac798892021dc4daf21b61dc5589b0a12248c96e3ecd704454939c959610e236c404851290a423c4f8b250c2dd130db2a42a5250db10e2042f91f2f25245388f224474b906da3a4049596311e8384388914e44c2148311e7785b9f668811e8da2e4fc6d86b1c6584328a707212a2fcb085f1c629c1065888726c92a922cc3682525892b1b64385f1ae29c368710ee2ac3e8b32745690110a11717a36c358571c63cc6796110aa48ad2022cc4a8f21645245f93d22641c738e305e36c1f85f15a584688a723a2144a9521525b8928418e22148e8ad0c64487189511233c690b122221c688bd1124884a84e929445790b112a2a5190c49621626d8893b4cb)
(k 9 32 0xad30c47cf3139222224948949422b42586d932274618e725e1863b8ab2dc1ae2a4a792b26651c428ad20c388531562444e8991ce2f82fa0e1e62441ae799625382a48c9432aa4fca39622a4508792aa50cb128e2b44c96727e41d0b0c22244e8a71173cc4a91f1de47841a2625e1ce619261ae7d85b8ab18641c4c913126808708c322614c2f89d1263b4569492521de47c479062025389138c3bca596728651c9b89522e5e4a492915623c8384c9491224e4888ef39c54901023247901262284889624f41a43590e20c4497a2224a88582ea0e464548449de2143f13a12923c448832962144a9da2322f4809172dcd70f22227d83bce11864a48b8ad10a1c444901292244478791527185b8e3152254a70be44c9b09b09486b9524788312636c8e89d07e2dc539622522254f0b12444a48727a1529c91312327e80823d1125436d2b0d70d72c5190548be839960bd4bc8b9312521de59ca89572024c4bc9172529f8ab23e4644285f13a1dc5688c91e29c718fb1962a48996605891e2ace70cb24ca7943226384428811f647c418978948be3ec8f8ef1b61b69c89c952404b70fb23e8381ac9b1b617ca7166688778c32e44bc4a436c9c91f25e4ccab9474442587d0be1dc6b8b91ac1324093a39c65820c274db0e4839290831c420ca91c2404988cb2ce0f31ae544988c329244c70a7e4444c9071ce478772c42ce4789d0772cc739c605f20c36c871ce35c619311964043e8bd2dc2c4709390f241c779011c632c7392a1112322dcdb1c64a45e89529c174408911666882f4b111e4a4598d72ca51c5c8e713a344898cb20e16e246444b11324cca18f3166858c326cbf)))))))))))
(br 96
(br 144
(br 125
(br 118
(br 139
(k 8 24 0x1270f358d492a625e8e8a48fe14ebd88e9ce1c257865ae25843843f9712c22855f09717a68873a8623a1965d8af2c25c45093e12e3882bcbd0ea2145a8a10e23448e9430a70ca2f432cb116a20c4489715e4f85a9c639c55ab20790792c49387d15e5d853aae4f42ec9313a2049791b2962ac4b9362920fa2744091b15e7083f87265c4d8e72cc54c4f91d15613e474718b24f44dcaf13d46ca589d24e1125893b25e5b84b95a1372362b45087993a50c58825c69564bb2962a65784b85793e29ccb05d94e196a18f22769385d8a494f26e1cd6f23e4f49d8930bb634248632e22245691e0592ec9e97727627cab0bf98f15ec195718d1e45256f24e4f4a58ab26c29c8f94311e2dce312713d50ce75a49f16e49cb997507e20a92834aae13a38cf315a13e8e92f1260fe8d88123e2cc1fd4b09f4fc2dcab0be1562dc978a71121e4588ad0fa17caf0b125c50c50c830b155c8f92f39ca9)
(k 9 31 0x4f8a911e4441e4519332364dce111f38c8e9510c61c44d91328653c5d8508a71564288b1622744d8891132bc34a6e2f4598830af09f2ec969312864e4f30bb4ac112a9a3615e9785d9521869d94f0c311b2eca793b1568e87994623ea5888854a727196e0e10e12bc538712768f8e34fc2aca193f2624941fd2b26e5442dd4f23e2225655f0af152978a89622721a4a8a82112564af9860a9474810ac8419128e89707a23a3a86924a0d28888f0f22c44e9452a611e5188118648d1304ba225989b8ab28a2c43c8a3102274479431121c45493e13e5e93b0499522dc55855ada2c45e8550b7544224af28613e518508ea2f24084f9a216e6185496608647a0a738738458d117627c7f5241027388293727cab91d1164ec8983892e176538559511162b44ba36384cb03ccab5049188f28a2744148b055a7232c458a10d248c588bd0a225c3e9ce2a4978ad1024ec3cca713926c4192b14516e4c4a79252864f4a896910625cbe8e70fa0d2a09760831467993915e8f9491c647527))
(br 113
(k 9 30 0x8c7f0ae4bca785f276518b51422b430c7088312616c4444f29c38491a721492548503f89323e8d8e61392dcbb13914e4784e4b7126a087395625e28cb1044481246504ab85f25e23c9d94f2722eca19ce998564b704088f2fe2568f94f444444b70e27388fa764b89b12b14e54897a7e073a36498bb13625c5484e49592a23a738b92aa5b93308896e8f888a6e0ea9f85b8ee0ea524b1156504af07523a29c258731562c47393312e3cc9d816e8db2e5ecac96d2a22c4558a09ce8f89b1524fc568bb2cc2362ac9c9ce5049b8472460519ce5794f2b648ca09262a43193f28626c8b0a7057b1250c51a5e2dc46d4f05e25e4785bad254c9d9412b22228f97a1c22f4384a907527a4ec5592e17a3854109707d12a274278a716618c3b96e588930e10fe458ad0b74742dcad8c350c5bcb99232a622c2f91d2862f49b13b1763992f0ab8fe152a794928a5fc2dd2f12f2f45391111d50d1b04e8932b2709ab27a26c9184991e0498bb3846183317a1ddb324a5849788311e7056f13d50ccba7e8b82dc8f1691422a44d89715a5847f1453cc9f87995616e5e879a5e0ab2045e96939d27)
(br 143
(br 115
(k 8 29 0xa91536ccd099f2a4ca93139260cb194f332176c48c3414414b722616e888829515dc52c2ac5b972a08a99111e44441765ba82b48b1a762e29c85da2e1721691cd0535a624a793d2e24c4a285ba5e26e8b93b07f13b2a4a794527a5442e47507f6545c5892044148b8e21125e83aa721072ec8b8d117a204279392262cd41095986a5abe2964442dd052ea5b43993728a13e9c8ba151152624889e623c9693109f4941fd0707f514a78408e22cc28cc31621764453f0a92f41728296e2c68985ba760bd3cc9b93b11e5d4929112828b83fa96266979395641594449f87d16625ca093b112798888a627e1e65d9262a427d3922632645ca797713f5bcaf9451864e4a0a0e13e2ec8993b27227e798ab22c4e4444af94527279a360fe17a558c34bc4784b8bb20a444b708f25e4cc18695ab21165b89752ce110517212c414ab17638527)
(k 9 26 0x15f0bb11e61a2e14cba93329644caa92b38451ab263c3844dc618ab0aa20c579331464f83f90215c588bd4445644f8b910297861823c4b8b930ce11565988889f2fe49853a361865042b5170af444518571562f4c78812f657c97a0e159414710e11415145fc5594f45c2ec970c329eb78709052bc2248bac64aca59750e10a09163494f27a8888b8c341c1d4b908928a8d8554e14bc15c47834a22204978b912e4f96e0e14bca08ad1425145c9371462ec3e8712b2224384754e42dd3b08285d9052825bab246c5c93d07d2c41dc4f98b22615c27c8522e16e5895325e4ec39912176176afa0e0fe10227c399122c4899110b71a48b8b930c25c514b72365984b8888b31a4a704b81f04612c8d9312aa5a45a95113e154519632765b97a1051fc4f4969312dc5c95e15e28a2045eaa24ec5c8f216e12aa089f4e427cab85c96616ea28a715613745c44cb72222e49893f2ec25a5d95e26e9c89e94525e8d85593f41c999c204f9762ace127e41413e3f92f5448d88288e41c25c930aa1c4588bd102b69e615f0b728c3f8b10961f457d071c21e49c89715e63c5393b3cc59a4e082aa62623cd1724a12c8d85ba6e5d89fb0a16e409392764bca9))
(br 153
(k 9 28 0x38452438553444448e625ca59390e12a42c48f0b14745d8588bd24c5f56135c5c89d0bb2a64dc4b91b2921624088e9962a69c8889a223a44824d114bc25523070a224e84991d0be23c4b8709025489197a22225c5789525e5548e88f1764e43cc7093e2f4a7139102389ce102272384a89570d12e5111125dc388bb1621e6548bd13648cab04ace124a53cb191d15f2ec979ce23c24d3f2721a4589430ea2f55909f08f24c5b4810bb2ac6583faa21265c85c93a2f49ea824ec2045589d1764eca089b1625992707993929e564499964dc5d85493a9b92a1dc5c93e29c2185c94625c4dccb2ae26e558a9a9e0449524987093e57855a5e12a2043f0a923c67c4a8a911e2244e9390a89252ec4e88119659c5393e0b94441c967196174ba91b2ae23c40ac63f8204890f20ca5496215232c2e8633444449295111e598564a92f45bc5887f0d24e4558a910255c508bd13a3884e8a949ce70af1574dca7a468284e8a90b11e6498b799648c5393917a584ac891a6e1111ccaf2ee46c5c82049d162544ab15323c59c336284c797b15e60c9f0e249cb789d1262ac5e96115248c539e653c478b087e13e48c4d8710ae29c2f8d729e2c5772ec2c4a493914307f2bca5939126ac97b0ab4bc5ed6f1433445e49784d27a5dc4f89d2a48d8498a92361d49c8d754c2a4bd0bd48c27c1cc4f8b109625c4e93f126798b79532ac27c8315932c9c8a99ae222bb849a822fa5e8538af272919c273a0e23a2cc4b88f06917aa093915226c2ace1054abe6589d2764fd13)
(br 158
(k 9 25 0x4443cc5ba2e1fc6188b9372a620c5589715e2a452c889272ae6b88f2c67088ba7655444493af227e8d854ae21174fc888112a090245c418930ea4447f29e1c24782c83f9126193a22e4446b8a993b3cc8d8f228646c91a2255c9b94b20e2dc54888afa49c1c2caa2e274d71114ec22212e449ae2acbea821862bc28ce114e22c558b32621c45b97d1d4524bc93f1171533851b24649c0f2afa6e4ec4e9e608b1528b89308bb262a49ba464ed710a91412be4dc9f91122e79a261ce1aeb793f2be2dc989272e24ec8da56152504599310e24dc4e8bd22e4445e479554b10d71512c4548ab24e50c35d070af32c4dc579ce2dc32c2bca4a364ecc79616246644ba9e8e88e9432ee1172bd7d11d39c9f8be91e22ea084995616227e8b97a24e28c57abe23625a73a5622e8985782bc938ab5bcb7126274a18b0893a82af85897a1643c93f3cc4753b5a44dc54d0716655c5493f2be49d390a996e41cab8a79430a249caf87311b39c224369c241c4d8c315d2c4a28fe16e44c838732f445c624a48512722a51d11d2c4474751174b43cc5a5172be5243997d2f24949c92738438441d170e652537051214af1570b12bc3f8c490a494a189d50404f14f1866bcaf1ce29caea2e2fa83a362c4a088b85796ebd85bac615e1944d97b2be504d711749ca289d12c44c8d8be15713624c4a93729e5bd172f2524b187927249c8f1372923845245251726e41c344a495e1ce2dcae96317a554a49452a4625990e129ebca36171624a99372925e57b10749c1e6a4a8212750d132c20b74dc6b92720e57d3948c52424c5252345c2b853aa649ccc9790e12c48993920e9f88d8ab09530c8b94f11e1244e83c9622dc5e8e1444bb)
(k 9 30 0x8d84991b4bc2868294113e30c9f8bd204959490ba4485ba7615e28641d1b47423c8d92b27613639a2212f46c9888b1114fc5390729e5049d8af2961432045b8ad0ea15c2e9755bcc285111b4b44904488139cab11107f1e4b88391c24eca089d96e4c4ae9054dc4b49782ea9ba0e7993b2ba4c48eab2081415270a096339c224f323a4451315917f0af8b14fc549492ee2dd4345c2c45bac615e498a1a461054dd3929e186ab825d3716e20a2f46541c41c2f49f16eb085a45bc9f2729b8b729253cab8934741cd130b12a60b745d1d2da28c539072be62447488a722624fc932ee1aebc85b85ba3a4fca902c4a92dca497920e2f44749307f29d2346c20e619112e42de5dc27cc34dc2dd1b22604494e8b8e612629cb903b91b1628b8b916e5784f8b75e4f30931372dc214aea824e422e4f89715e46cf328a4b46251318616e8284fada384ab04f95f414515171394745c93f16293846cb89612da5644fa7e15eb19ce63cbb8c30651125b882aa616e385710951422b444b3204496eac8ad0fa5747501649f564bd8ab2c2174aaabe2b2588bd1ae46c41d494dc57d4f13728626e7994f1ae494c49495141653125a2922dcac95f4742e257c709ce2dca28654ac23c2ba614b697d16250d591361c46ba6e5144fd7917a3848e9891074ad410514a1a0a448e10ea2c42888f0fa52527027ce12229ba2620e20e739132e5512ec0ea3845b88924e35c738ab1510d22ac4d8394140723a8be22228893a461c2548349625d92f0fe2049d))))))
(br 131
(br 121
(br 128
(k 9 32 0x266ac8bb27e45caaabe4cca18a32962d2a995d24e5453707319626e3f8d75245a4a92f24e41749ba5e03916eac8bd1441f4398a916ab0899854a4e91899a8e12c52c0b72f5590ea49c5fa6e4e53531224c14b1f4e710e26c938c316e2ec2845d93e1422f85095e2be4b4b11532fc4d45ea3e0eabc9492ac6249c83485591250d5917d5a45a8850f221c398ac91f0e6588b68b2524bc8d71942ec4fc8fabe50d45055a6a2dc2c48b1462145d97d3325a4938291124e8458a70b59ce2aeaf8930bb47ca18af17e32c29cb75642ac5ead215b2ad790254a75643916b15327eaca8a0d222ca90ab62413e349cd35252ccc9691ce116498d73422545b93a2660acaae4fa6e274558af30c17e2ac555375645e97928a124549a21161e4688a1a6630c578bd09d0ca4a8a20d24dc549622862756141412a286588922ac5388513a1932f4c489d10a348578ea47c26ca10d15e41762eabe10a5242c4790a41742588b962144c493d052388a482a13e2c45087208b56493045cbb1ce35d431562c83489d0792853516b246938689331862ac5394732a5f49a8292d20e4c48a1544d5)
(br 143
(k 8 23 0x30c7713e45c7395622c3f93f08935c2acbf16b2bc2820d2225350b14444d5390af2f4829564fcbb0709351160d29c956545b50999761024cc70ade4e42755f15ecc84488150c2562ec9d2dc2256306909f1a222c9595620c6b88149c4d4829892ee27c2292f0ee4e45e8a30bb51ca90f21561c41d4e126a1561d8389762a4828829a213e2ec548b627e2de5b9633164ac2dd1128e459721462ae5585ba4e16e9f8d09112d4b18b787391655d6b0a32fc4cd5b0bf18616e4f4ab2bd5305b12e39c16a5ba5627e6186bb160d616cafab61ae4989394e24e5583f97e27eb183485887f2249382255122e574b196e2a49c89a93a4f45c9852ed450549762e45592b0af142554a08509862c5590a949cd5)
(br 153
(k 9 31 0x12e12a5f9172c49d36e5749796f1aa708588d2152124cb26a0fe5e8ad025c9d1aa26c3992f35c918bf15a499930ea1624f84e89f5442745f9ce17e3e89b8d713a5a84e94613e5c86a95317a27caf0750932e4d111716f2ee7385195108e3844997e2f24f85f9362bcab09f09f67c9f87d1365bc6b85c88107e4d49715e6183a91128428c618a91722243b87f0a92bc258a13bc1d53912f0b12fc2c4cb2c224c5c8959aa0bf1f4ab07f1ce5e8258b93bc1aca30830be6181acbf06e1fc4484b2562e4750e70e73bca10a99371e455869172224658a927c0966a95e5384d84f9964bc578ef1a21025395326e4e45c8a349c1fc5757d0ea24c9a82f13a2e425a6a95e0fc1fcab0952aa2f857a4e2f250c0631d438a862987f24645c5383c8d62a44d93e14327c5c97b15e2224d4ab13a5082c55926a7784d8ef0d65dc17c35aae51c2ae778974dc25c2f06e13e25c1f0ef11c5184f8e65bc7383f14e2bc5598613e3664e8889632fe4fca38ef2d29b8511aa2c4a4961544bb)
(br 107
(k 5 14 0x1e46188b0b245c9a92e2dc5188b25e27c5791224c548589aa574b0939)
(k 9 27 0x1690bd2924f425c6b07390e508a595615e3bcc313e27a5b94e1729f81aca093a25c8913525e2bc7095326e2a439c7785722c6a9492723e81ac3c93906e13cc9a8e16c4589f0fe4fc5c8a124c23856454c894fc4a95b0fe2fca49570f225625ca71520a09165ba2e27c5584fc448a922ccb0658ef25a45c3992f2b6a58bf62c25c239862961521f4d52bc2f2358b4a7e2aa618ab0d52bc445892929e96208e0b72c4a48c32c6358448fa27c4b835ab227aad8af2722e4548a117e24ca309d2822d4518ab0b72249789f30a11ca487d15e354354ef2722e4548d133a285270b50a122cb48d516414525d3d08716e4588525e2e45c9772be9e95925e1f4a091715a284ab8bf3bc52c5f9ce11652da50b924c5e86a95e15ea38b4aba2a49c89ea4e3444fa8618b4148995d0c5ad25553523a5ecb598913728222eab97b27e5b4a283aaaa2d2588a90558ea2c85653709f87d17e9ba823582247d1940fa445375455b24e524141545371a21a4919390962a4bd91711249d4316f1625145e9132922ac2589316f48c48d7b63415648d455e43bcada7e554cc8492c65e45ac9bade55c388bdafa5146582ca0a2c559136224918a924e4e828429d69077564519512fa2555b1691e4c49272922a56109f17a2c4a089d14316450d6f2f22a45453507748c2f8a19160f2939aa06aaa213e68a862a4938ab0d20ea8b857a4622e508a72e423a3498932a5ac919791792c4a08a095e17c5f8ef2222229c84fc8b2e449d494f4194358549aa5441fcb108b17c14e6a90e0a75bca896b1362bcbd96e143254bf0653bc4982f8ef1164e83e8a4aaa45cb09394fc50cb90b717a68856c7d2c25245488ba262e49c8870590fc9187797712621c1f8b91a248c4717e0fa579561632ee538d117a4fc8b8af284156779612aa4b44e9732865bcaf8e716e25417cd50b921c538bd0ef2bcc351cbb)))))
(br 115
(br 93
(k 8 27 0xe215629c4aa6a2e428e5597b1722546a95227413a548fa9998b1724dd330e62148896f28a5f44e87d1065ad250a922c5ecb70891394d45c9251162dd410414b1172999de05e8fa0965c86aa2222227c548a317a35c950931cc2c4ef12d4d41d49d4cca28b750c2a4871732ae5ecb1abe1164144149505f26ea191f12620a5b8a3a8a26e9a8b917a6183f93329e514cb0a198658c538bf29e32d1d1370b91694d45499f111162ac82ea6e26a55829cef6a45ad494cca28cb45c2f21f4d52da29c1aabda8e4cc4dd35135274a288b97230d2309cb124d451d1f14750c2f4958a38c628c3b92312a9989a93330a47d6d0a757c6244cd475445acbc945292544afa4a27a544ef099a6a8b82386b22e2846b87f2861f51d0448ab9169a8bd13d45c545432460a12bc5ea3a5e4a48b930d1b)
(k 9 35 0x1130934e4b19171de5ed331132c428d0118351c4f88084590144d3325e5145895324a28c9b88109320241854a7a9a95f2f63bc20ce11335444e54113355c20ca714b15e8e8998a327cab1471622968996e12615e3591b50c51c2da9a9172222224294b44ccc96328208d90627c51956ab849a861165b8a727426611621c832724045a89ea3a5196b13e51d2304cc51d1b1fcaf91d09f2bc97857a025595524650d2b0a31560ea9994f12b15e29c5b8d54047792f14723c28d551331c24143c8b923a354588a754428d431132024f8519064b82f53315246c5f93911633e62cbd97351c5449f20250ca796347c20a8d91f2666b93f0af025d47384097225692f29a92304a9628282aaba21426a7092608b35c9d1728d857af616c4cc6b0af2ac284558bd1624bc47cb715e95849a724742563988b0a1a564b95d29257c9c85796e808589de22e3848e9390812dc2d9010d628c578ef246539860b5a6a544af8bd4049c83b9062028e88e90229e27cd728a2ce4cc27d551ae4bc588e14ac45c4f51322c296588b513e22c52d4114b4445e91d27213a80a7e14b28d2308120a2fc9c8a731e1c29f86b97a27a8e89ea2e17e9195f46c4f4998b14dccb))
(k 9 31 0x3122ed4326a8d8890d51d45f85895e2742ec4496e266a0a2e25c54c53c60d172be5da3a2469584da4a26622e9189744448c811172464e50512538423a4d8a62465184748b8bf2ec45d53146274a08811c24448b04b47c1368883e9aa4744b953102414a588b1c24988b8bd27247c99881282444b525e27c2c4ab839a6626c9f88312e5145d826c9735426c1cc9f5e44bd2305d9361364b91e09b2ecad92b2a69c825d1f27e4589a91d1053844151f2468d9862662662028b8b12c24dc9c92b13349459c8b13326c1acbb1695542aca71450d44d51b4144d47d10535c2369a94520a4dc9589a83ba2e898a32da26c53d2309f5ac25d2f10149c27c8ba662928897a2ce5b49398913a584a28ab4f4079444b10b2a884985e94b24e4fc97ace48c5f88b93e29c2c5550835bc2265ea6e28c39858902274a893d0a496288882af216445cd757c1464f88109e22c3188727a4fca391313312f4d5171ae4ac4fd1d09f48c4d45895e6182c4a910a10e1ac9d03595253840899a922482a5792ce1c8aa84faf2ac854a7217951c5384f26e25c7d2a20d626e4f8f21792a41113d1044f44f8af0722663f9510f246d9106b09327c9e91714e48c9591215227c9788b0f21168b92328a4e4d70b2709962e40a70964442787710ead96b1364e4c313325e5192b24e25c28cb709b46c5587f0ab14e13c9789f20aa38af2820d61562a4708b724e8981f49b2a28d943111156519051861865696226e2a28292715507d2be888bda8e9584b11324a8b8a385ca8659c53a7a20a45d35105023c4d93913a5a44f92d1469b8b919b4d43e98620d5928e2fc4b84b2c29991b2ecef)))
(br 137
(br 115
(br 128
(k 8 23 0x2be28e54a764655716e58c498ab8fe23250d170768a927a2f5570cb23c4991725c5ac71a6a1435fd450a34dc2ae51aa617aba8399371b752d230ed26e2467195e09f16e20c5496b3b471919256938a1a3a11e5583f94b10632c5985f12625c47cab2be27c5f85592b2bc25c6913516a17a8b8a949c2c49d127514f30ab0ac9565e8c316628c2f91f17e1525788f1334dca2a720ab1574e4a594528eac857a3227a99855abe17a4ed4314b1a49582e891a723b49a94b49cd5)
(br 118
(k 8 26 0x11625c3556b12638c408449561fd6906a2dc4987911e54c9f33613ebd83d0af152418448ea266518558b72d68884f8ab95220d2703cad22745197924612d55ca9112a585149a92e4ccd599b2f652c519274941ad4308b1c651c618d212e51d3b14b2221e4a188e9114cc50d272f22de51996296102b39452ba55c2f91f11d57cbc89eaa63bc57d1111e4ec5a42bca951c5a8a39631a465a3611b1c61a4438b21d42ac8312627c9393315330c59ccb1661e52b)
(br 113
(k 9 26 0x9389713523a66ca3020c874448c92711258c588a391d354b88a92bc30cb70ef15235431a660ea55cae870a8e51452ca38c618643844aaa2e454a3616e3553b09e90a11120d271721aa548b1aba0841f42f0af16c20c3d2962b252c448a928c4ccc327625cab0ab32c57a221fc4995d24e32cd09592762dc9a9411461f44491d1721124f45494215e99a72057a8e478938938fa4cc1082f2ac3b89a90e52c9d83d2aa47420ca113d1424a83c9390725185ecb595e9184496e32cbd0890a09392245e8d509753c5f8559c232d4710e0e4518852222e44089d4941128e8b117a5a85591d2aa8b822c9a8815749b89316e26e8d94714752c1fc5e96a1594444996315249c6a8bd2bc9191d14705f12e254a58a32f62757327a5b44e55512647c47d37186a093b04a89d1f42d97e1166581f4b991d1aa5b4548b12aa21caf16e1ac5f93b1261161f4a30ee1cc8f937196b58a9a2e798a88b528221c9e9251515fc2f85b9de1dc5c8578b70ea508296ac95e46c7d0af4cc246a59a71c22049991b17a6182f9964ed2b)
(k 9 29 0xb90831114ac2ace12762548b8779865545aa664e42aa4e93b25613cb30bf4741ac5593b27c2ccf307093a46ca193923a3cc8916e0af9264e4a796f16623c4b93b22e4f53309d27ccb0d10cb0d127d3316a9384cc2e4549394749311248ca997f29e4dc938652ae0fc4184f10e5c49d8ef09d27c30cf328c2dc5f88110632c519232221e64491612b46c5191922e23c4ac9513e2a4af17a0f20fa2cca19e60fa2f5550972365546904b9e68c83c84994325d4707523c438b513a444409172ac5f89516e0849e94312e554598791460fe65a4e28e1de4b8a388923c5f830c8b2de2fc598cb0b61cd1915528c3d04b88b0fe2bcf3196ac8558b727618b49c3c94f12ea38b4a7a12eb38cb166958a38ae9e628ca90831e650c4a91717e2cc65825d471661e52527c30c30c8f08328c2ac9f28624c2aca90ab2fc51d2507944428cb305332ca58b52762ae8ba66588224f31722d46194f24a5c4a18bc8d122222cc49671c250d1b0f32a416b16b22d3546c928c31661ac4289f2f616d4d4ba925286574a295549c5157154c1165594504f1862c450d832222d51b08b1863585a97e27d47079844a7ac49a92f405fa6a41a36998548c49566a82c69a946ac85c8890891f4929431665146a9330e630c499712b2a091713316c12a8d8a32fe5ec8b9412b29d8b48ab52c24c2f46889f126558419e60fe6182ac8927a384cd8bf49cbd8518b61264f4449161869d8b34e51f))))
(br 119
(br 118
(k 9 34 0x1a49a871a7652c5691715d2244b97133625ac489d8c61743988733246c55ad211726d3d13513327c0d2275692ec9d87208730d6d044b122cc578451564ec3c8ca48c11e3c98927a46d110c30d43cc20c5d91627c27cad1662045749d0e2588618b316e2ac4d49e95e6a851cc310e2dc2ecf31022ac4f25605b89f5a5b72fe44495933176112799431aa575410c30712dc21c5b8d259c30c7913628a2754722e19b13a28eb39764f8575474cc11e1fc4d8ab1c2618af04f3547d09d25c07c4b87309e4ac891112d406645c438b72845f819166296b58970595142689b16a124b087d0d425ca59452660d46a92b2222ed4104db52634248892861f4158a0af20f46a8ab13a2cc999692c55908711f504ab93308a354959110b727c918bb28c20ca08a103b27ca88ad0aba8248c888a138c4094513a156518bf0d20f25d83c9aa4ad27055a4e28e11e60cbb45c288871e60729187986913c9d8a30d54ac1a41a5792c4564a28fa2d224e4fada2b4a9)
(br 112
(k 8 28 0x16211623e1e9172ae2964287730c22cd507f07a5985b95214752c5b27216293852cc313c22e5892e11f30d4111b1cc55ca088928c55c9f0a30a330c4ba6611708a22e5c93e22c3e8f30b125c4181c8a084e444ab08911626c2b88f22e28c1ac4193a13acc9861412ac8b96e1512dc88a3627630c7987328266caf8a30ea1e49991712e2e9761aa46c519551022e49984b93e5f8558c322e9d8ab24a53c2b5410ea1744585b92e24a9a8548b74e4bb0f352c15c7f24615725d6b0ad13a0d25599b2c62543aa2222e4085590e27eba85888735452ca895b2ae554a788f0b511e2eaa0a8e10e9291722218c3a88149c5045d8e614f4ec79a36282354504971625f853d411e659c1f8a0a4e0e488845102518ab8c34cce3)
(k 9 35 0x26a16e16e28e2dd572862a4b114b27a58c812ea26ab585bac249d172564e4a891b16d25a57c9f8952b62cc5f8b70e325ca395510a10252c544b596949c9f8951425746889f9869a893ade1569e861a8a348771632ec919430974fcb79952e216ab683b8125f42cd2705212422ea092b2764fc1e85513621c618b52861764b91212eaa83babe1661a87195e4f43c8a592728c4f4ae8790cab488b95d2a4b11271271412c4ab2864ec47c812464f855825ce3204730c30bb27e55ca38b713625d41061902718d11422145a97217613e34ac21628d84ec939691528f8d111238c5a893a2e172be93d24651c9d3cc2ec2562d55917b38c9a8a32462bcc3061902a08a88ba29609a5586511e2e5390504b92ac750ac9c662428c9d2725b847c93851c8b98625c569761343e8d21e6c6989282545690b79722542acb189714623c4a9c69e88b8bf2962bc519272be2043191f10e25c3a8f209d9c651c25c7193a11e5581346927ca0af2588589390f28da2209c95e45c398690ba2045197b2be5ac9d91b47c51c52c919161362545489d17e47c3f9e649c255410e64d45184e88c8ea3e89ca4a1568b91b2767183cd1f2cc4946891727e22c8d96e12338c48cf328226caf93b4ac57452c5493522ca0854a4a49cb1061a3e4ec9589b1464f9aa0b10c31d44f8af45c5187712e49d33)))
(br 113
(k 9 34 0x1529e9451268b9932665d49296127223e88870afe14cb59532da116a89191512f427e12e8f9e62a49c8bd0af5aca98532969a830d1146c504cb1253545181552f48ca820f2888a9266578810d23852716b4ec26a6a8e153c1521622a45ea4e3544d8932bc9d8c30d2204ed0c31625d4b5a3a0af47c47ca924e1863f95310228c47cbd1aa4ed370d51472aaaba4622e384a58cb31e66c8d8632c221c45d112d658ca993b17a48c4444649749c48cd50c34e456861a0224c8f0a3057a4e3f817a3e942274ab27646c4d8931411ac0951ac7f1c253c9d91b4fc4e4548be27ebc85791e07d4dc768a10d24b8438a91cc254508419525744784aa2248c9d8ac8a91c228c4793f2a22248d93b12ea791d2ec2feae8b51523b89c876952928708d523a24e474f35541463e879a4e444929022464749e9a12ea2c43488910e2723689d1365545c9862d64ec1a51b07d3544ec578a6159164448a92ec2ec2551b17252cc304197a2d6799da0a954cb58b528252c40897276444ab47c12e404ab08f19f5a4ac8479520da9b847a320dac29765ac1cc4fcbb26c8ea2e5b84e53f24a1760fa5889316e176aa8ad1728b96b0b71c22b24093953c55c479521e646c438ab2725acae870a4a48c88af21e645c9291d0a43cc5b9270798fa548a615a22e55a661622666a8b715619454a6e11b4ec8e96a15313a2c45b8a32a4ed08f2763cc49ada0349c21566aa4e1563554131e5ac15647a2e5b42a55523a15655caa9621629f84b926458a08f30ab45c51c812d61e69d8b712546c9996d16a0ea222559162b22a4b18549e62dced47cbf)
(k 9 29 0x1024b90126e2e4b58ab09e11730c1668b8d52724dccd8a94fcaf86b2768f83894616b47d2713551c3985084f8b784e92e619a327213f45d411175751f2322a45f48c8a90da4d888a4e5e42248b91613517a1cd1f31e49cbe9a21563e81dc55a2e498ada463b41e43b4690852e44587d0d621c2796623e2d23fa8e5d85589b9614fd4b0b5a7a09755c9397b47c3b54b2721cc5186a8d122225c499572ec285471014645f10127a27a7699646c2ecaa8459562845196b1da20c2ec7522430c7947c0aa8f92e52c30d3928618c4d88b8ed49c8c88b95215246c8c9272cc50c9a93d0bb51c9f89727246d610892d448c4d8e6142224b911724c2a4cb2bc1ac3e8509564ac9e94309e20457c5d50107f33a7689fb0a31a8e8af91d29649da90812c423a80aaa1129e85da8e9b82f8afa4ec485888926a2ac4e8811173b49e9275145fc57ced584564b30891da176a2af20bb1462969f9271c25e47f2d60fe68855ab6204a910113757c599754645542848b89b12a224bb1460ca93850c9d9412ba55458a6ea887693a2d259876af22028c8812b64f850a3622e2b6a995e2ba405390a309d0e62d258d3722e30cbc854a7e5d82986b56c2b84590212eb58a0a7213f5149c8a34ec5789a83ba7e0832a55313557c2a458a763429b857a7227288a3628a0fe9a93d11b4e48b8b312e2829b82f9461592ed9b2ac4d42ec5a56b2be2c4cd8af54c22d7b0a95749e8aa8bb514888b5a7293a3e044a3e2044992b22c2285311f27e8b8d115e13c8e9725b84b9432361662745b8b113d1a42ccb51792045683c92a1669c8b911d2a53f0a95542ec5583a9724e4348ad1022a4708b12d60e125ced0952bc46cb547c47c5e4ed056c5d92e76a7e24caa8b716a4f88e8708b915a0ca9a93f0ad1c44e8249525d85d8a90953847f13d2043186a95e20cb589b99624c4d8768be17655cab29612e5ba2e08a3547685723a2ec498e128cbf))))
(br 128
(br 121
(br 118
(k 8 24 0x45ca299650c9984bab64e4958a323e1574ccc311f46c2cca908babe21c959352a24bca184fa3e9b8538bd51c5ec449472b64c4a485f26650c1fc5e931286939c61172cc65a7e09724c4185e9622ec5088b13e1661e4d51562368f86aa2e0c66595e0548fe7188313622e4f85f13d2cc38d5b1594ac1f44dc59236584a89456644dd391432bc26e4b98915d46c46ca311b4e45589aa4e27ea28af47c2ec695a48d92d3a26245794720a2f4cc8ab26a4f4b88a9883564719512fa5153108fa7651c989433325f45595313638cb0af25b85e4599392925a49f1aa2149e8b12a226e47c7f02309e498a711726c2eca887f1aa2ac4994714e98825d3f2dc2dcab9462bcbf)
(br 130
(k 8 21 0x15e0e747cc592326e458ad0732fc4cc5f8a326e2dc9715756c22d430bf26c978499ae17e24c2e8871362bc958a330e4bc6b8b72464f8739962365b4b314b2364ac979370b3236bc89f17e26e9984e9962ac5e49589b9194cc658ab17e2dc459ce0bf4dc4d4e716e5d84dcbf5ac4397627c5645d16e4bc989451522b22dc9798735a4adb512e0d2aa8b5a362c435d4705d1e41e49347c12a6a8bd14b24caf29c32c5652b13535c5991b11625e258bb2d626c578b709f0ba26a274953662cc4584b34263c2ecb715715c4b85d96f5144d4ab16313a2dd6b1aa2bc5151b47cc3029c2dc851768fab25a4658b31aa0f22ccc48a226c5f85ba4623e4ccab23612e97844a4e2a4d1)
(br 106
(k 8 23 0x3f8871864ac5794711f4dc564770af1244b84a97e0fa5e88b1ae45c28e6b93616657443850a6628c4593517927c564c31e44d450c791360e4b482909245cc49a217e57c9989a97a5385885387f1a4998951a22bc4fa4e13f12c5189f0e621c4b8952b21aeaf8bf0318f2498458588921a4a985f18951cb58c32b22fc1cce326c25415022c1f4692d6ba875654a295f012104289a113e0a40ca8b8f23425f4592b22ea9213e2cc6188b24e35c148a717a624b889d0faa88c48a2a6a26ae895109f156ac84ab2a1662928b96226a5d493149135565330ea28a45cba88b09635c4b87530c24cbd46429c4299b11f3440a82a87f15e29c7d0952366183f9273a22f43492b4cc4d4bf0950f24d89981c94e3445796b1862fc4992f27e3185149546539)
(br 142
(k 8 24 0x2ec73abe73943174978874dc458a312e0e66b8bf2da12ca89271272669198913730e4ccc49691a245ca905f86d564c4a6a1371cc22e9b97628c5a5273125b89313315f4ac4f53517e2cc2ed2705d5ac22d230bf26c2ecb72ac674af0b30a935c5b8c48979528b88b8bb2a662c5fabe1ae2dca70bf09b174a8957112bf92b08b17a26c5d8a31862ac6b92f4dd1b1270894d4a184a96e0bb24e32ca4a2e22c5aa7e1862dc971330892f45895e25e0fe538af29659845c558ba544978af26a1d4c49271995a4590b12fce3)
(br 94
(k 9 27 0x13b266a98b48754649c93b0e22dca1899936aca6e24ca389b92e156c48afa9622eb085751738c16ea99332922a465a7e23e254af0ab15938cb08932beb689b9ae0b72a4a598d12a24c5a9992a22bc44a3649c2a6254a18cb16628d5913f26c4f8d712e24c9b91b24e9782ecc989329627e5b8af14627c4bab204447c1b4390d29c82ec57b3224c518972ae51c148696841a5612a249c5491b5542cc5ac1a53322e106ae89516e24ce309f32c564618d128e8f8938971262545187a35c4bc1fca59ce2a65593f15356cb083a95e32c4b8cf9ae3988b8b1a3e52c5692f1c6554938d72c22a5371370925b4b898915a1ce7189315415b2ad1f5453508932a2bc8ba7a0b70d718c891562841fc548fa0af12d4925e4d42dc549261142dc73aba1545645d0ea14449c8b9230ea15e2889b9ae7441fd892ba25e8d8a926a2ba5b8921ae30c398af0aa112588511261d49f07f0d76241946b1761045485d142114ae8510aa1d43906b8938bb4dc5189712651c558e3166ae8890555b48d8af4657d)
(k 9 36 0x5b8c58b722c4a84e93e4cc2ad1708b156918790ab12a1c84384391767c67cab30a5ac9f9c613e0f2618458d2b088b89d2660844f9261592dc564394dc2a447d3723632eb496e5e4a394b126176ac9330e74ad5d07f254188791171521c83489202d4cc5752b46445c89059ab297849a921d41d49f91b48c5642556f152e2848d4355416e48d1725646c579c531235c978a96344ac9d93f2aac28598c31160e454ada0ca2749795f15e30c5a8a705b85ab4a5a4f4939621595741c84a83aab246c658bb146999c536203454844ae21561760e4b113b2a48db2a0ea958598ca8a924e464b125632c5d94e13e1f45488a22e2ac738cb16635c4bcaf1764ac228b7236618b51a20a84d41d53f5643c8718c326645c5a95e2ec4d4d68b515a229492e20f25742d10a4f493939236288518b7a7e1242c8792660795d4508591121a42c4972c22ea5586d56457d1b0719ce21cb892f16e35cb08ab5e450d4906d4e42c54b12d2ec429271742dc22425d5f2d62be3c92b29250ca5835097464b68ba08b47c4b27a46c938a95141662b2958771c632ce70b152c4bd2315234455c8b054962564af17616239cb892b2964bca4a6e46c2a49b9992d24d4d70b12ea2d4d097116e2ec8d8ba26a2888ca2e49d7d))))))
(br 115
(k 9 26 0x4aca1a9626a186a98d51530b34ed193164ac9ba6626a4aca916e2869f8599431430ab4e53320a27254cc32fe1aa5397651c27aa593f23a2f4479371aa54cb58ab13512e1964d51909726a5489d93e24c1c49b95f27a52c478a92ac2ac718931fd3307f0a12a421d351962868c8d50af97a2588f8ee174318998632864f89315613a619768b8718ed13b4d4ba8c30c62dc9c9472da544958a322c13e4d5331565786585d05d0ab1aa5da66196c789b899a729a865a9e23a5a8d116b22c4cc32c5d52c276272998ba9584185da86176558479464748f895a6e2664b92f1aa2bced09d1564e4a28419163545795351c2549a8bd0fe28c6895515e5d4a794323a414a392f16a5b8a78a89994d42bd2f2f2152298a7a3a2dcc193b03697a5a85e8d50e41529aa2e14622c22caf1762fc6a850a2e0c66582bd392ac5e45123a769c69382c4cb27e17d54c2a4ed09d4d49d8cb17aab94f14b27ea18b594f0fe08755ca30b117a46459a862dc3b4a197611e3b8751861731cd530cb4bd6f05b94356423ced4e48e8464bd1622744788c9ae30c9593d26a1dc7694325e9b8bd1620b89d14e5ac6543f1431fc158458a623c2147515324ea58a999530c21d7507f2dc8e8931274bc2bd2b08b32c1da54a7a2de4bc771351da17a548a10ea4ec5f8b71269c9c62aa2f4b58ac8d150c978c498d4e42dd3d09ba764e5350bb2868b871aea16e958c19752babc83a92622e4ed1935523)
(k 9 28 0x23617a30cb70b74142dc9d931123414c2b122be2c8a18f251448c5bac2246938588c34644f88d89f9272dcb30b896e16abe858912464a28ba1662dd7f123186ba8918b132c30ca195527e27c5995f26632c9382ea928e88d8af4bc1cc4cc47976274579262962ed3503288f15e57cbe97528a274978932dc2f5231964644f9352a42f41621622acd51969384797a5c45251d2b20d253cb70a7465230d52cc17a55a660ab17a919522464985ba562466188c8b707716e32c478508b732a6194f26612d230d549c2f48d9da32a46c939521aa474ab0ed2fd2f1231562f46185496e17e979470b64ad3b11b08e94f2ed1d28a66cc192328e5f4cc83fb128d91911d584ba96e2464589aad617646d7f1231612dd2713b2362f89b93f4bc46ccb0a717655897a662de2dcc30bd1525f4b88399aa24c618550fe16246cb725e61c2dc5b13650c8f0872325c49a95915224e5b8932365fa2e05d16e53c478951622c65d4ed2362865488d92632d1711b1dc584ab08f30c5792b25ce3)))
(br 136
(br 119
(br 92
(k 7 21 0x2cca71a22d45dc8713f30c518bf15e27a559e62563f853a722962bd470a396e28c274e766c22e6195a18646d2f28214e30c9f0850c32742563c8ea0e4598a30fe1864784292b39c23c4b93d17e1d445ce11a2a191b2ec13e1863697646c5b88a07311623ca728e30c1e89b0b26a821cb30e122c5181d48728428c3d06927422c5913608522cab03a94e28d2f09b50429cad0a710a5b87397614221c409232723549792b30ce3)
(br 156
(k 8 24 0x1420852844595d24e28ca794138c1869e94e14e38c9b8790873549505e4a70e42c8ab26e318a781ce1c90e4ac9794e0d50e4c324e11f5e4ab2b2da89e842a36c689f01a9c623c5b8b30d12ac29d5d14613e458718b24dc28c4588a24e4ad4f2823a84f9160445987f28e3cca088f27638c518b22541482d0f229c214c30cda3e4ac8d8a70e4bb0b71f427c5d91b04f8b3214af1a24dc348ac9360359c62c8bb23626c4f86923c18ca707f1f4519da08f1365d4aa94b27650c8517e48c214b30ab38c6b86a8ab0c6538a30d21f44d0ab034ada2cc2c8bb1567684d12f46cad)
(br 164
(k 9 24 0x23638d2311b3ccde9372de3b54b032136938589aa0ba3b4174e325c1c65389b036354358b32bc3b456b2210e398598979c64dc8d9462c635d4f0599aa4f8a891b27a51cb508f05d2b4bb11b1aa51c5d87312e3e8be8ed10e354850e30739562cc38d3b1da938731ae27c6188b89595627c358b31ae55445ce72ec1161ace33cc51c959aa1da4ad4b08b9c69b88b8bb4f430c9ba7e1664f4aa89ea7e24e71a461c651d2f0919e639c9b93f2fa56caf92f28614eaa92b15a2be5d87d46c69023d2713625c8327e4dc9788728656c385552561c6a887198612b48c23ce317e768348938d61b49b8438f21021a93f28635cf31231e6186958fa0f312538d2751c12e2a95e0835ac9d95f25e53c8b8539ae2da574f330a5542c57d1a21f51b11713a46ca185135a3b46187f0e63cc2285d11b1f43c97624861851c8b15a25ce327e55439cb68b31c25d849cab35411e43951156578d712327c2fc918559c656ca38790fa544738c33cc48ca30a31762ac3e93d4ac1da71a5e1ce1c2354e346c59)
(k 9 28 0xaa942494575910e311f1469595b28e22e634bb0a5916798af11f4fc27cc694202ca3e08b47c539424e8e08fa174a78274799428b82752b38c5a8811a423e9b88113a24a3a97d54447cd15641a41a53b1aa28d7905f84590e6a86913e4197505d9423685d91e0d22ac6a8fe2963e8478722bc5185084eaea9fab22b45a885102768a389590e2ad270a31c69782bc5927e9189d8d546c1e62855d1c61485455913b214408718ed1762b44ec850ea48d791aa644688b55041c656c64459a3e1645091727441a6a1251e62b29d94126a1e69f92f09d684af8295e44b91b15a5893d08b95123c8f8b307510e1361da9e8972b24949a93b2c42bcc325e718d708f05d2c4a79761aa1c62ec9e88116261a562765a85385188525e4943e917256564619c61045d8b53842ec9193e2b205d5645a8ad3b46895531a1a423c752466844093527a2c53712b08b3066545a8539e64d4b11551ae4acd50b14ec1e67192b3848b8bb46c79))))
(br 115
(br 112
(k 8 21 0x9c8a88bb1471d42284f8752742ed172e45b8cb2362ac2ccc32d21552748b2ac4f88f1261fc5b8110d20e45a89d14e2f23cd333220d2208b4a2e2e4850b50bb2748b8fa0aa88221c45c438d228c5a8b918627c9d272064148595241964aca715613c3cc9b9431c62ad1f07d11647d4b11e1c629ca30b50fa22d1b0d723e172798a4a2e2143e92f2b24b829d4b27e25c5b8a59461468d87d1d42a2719330a31d48b87d49c4e89e87513a2462a2939170fa718a4a8e46c8f8791248113d1960af1e5330c3114114a313e2dc5a87d0e329c4f5a907916645c9f8a716a2dc5e53522c1c62ca5627495)
(k 9 28 0x13317249ca894313e1e6a486b1353449192b08f1466585c8b62bc2c49511b4e4ac82ec2ed490f24a92b09d14345c4789724c538692722e45a8799a2204286799663b42cc5da4625646c16aa192aa8825d4923629c45c952461dc579a92c42863ccbb27c3cc718c31663589a8b314327c408b511e65821c9192f50ca311b2ac2921f4d510220c4152b1333cc5c89590e3b44794712b2ac2ec4087d22e7185d8ed1c66585da72938c608f2ac509c6938cb2a258c4b9a715e27c958f331a35c618a30f34fc48c7997645c4e51b12629c9e95922c274a18a88752c43cc2844f13e25c7915114e2ba798e60f20f27989f13ab488da0a1e68f8544a318647c5086593e2c8618a10a4aa28d9230fa1dcc683c9625d827cbb214215391372362043e8b113a9a828c8116a1764f97213a27c3a93d11623ea891b5c42fc418a70d623c5888516a27c688a12721f4ab0479022968f92313e1725d8e31a45644f81d5694d43cd4b45c2561068d94924a67c1f4a12ac24a8f9761025f82d16345c27c5592b62c1423992a12b46c5e4f352c46c5faee1560ab47d1b0932ec5f0ab13e45c870bf2fe5783a91e12b23a55ace09f2eca58a30bb46d43040a666b84388d90213e4e996af84085796251c48cbf14923a659251ae1564f8589761561c91f0cb11e38c7908b17638c7994714247d2b0af16221c5595114247c45cd713e6a83b8d11025c8688ed4e5271fc2ac474a129e2d45989f11f0c4a36348c322c1d44092e1025185c85a13e22c9e93a23e23e9ca4e0ea5889c8b111f5e46b9431425d82e4f32a2414bc92f5fc2e44912b12b162798bb564664a595916227d2309c9163cc248b51622e4af059a4e2725191b15e2ece311f254b7))
(br 121
(k 9 34 0x5f84ba7a5e47686d0fa5445185baba58c9f94347c9d85baea18c6595b24613abe88b93f554b691d2922ae4fd2b15538430c2ace115a27e5b94b16638c5189fa764acafaa646c0c35d42e9331965b55923a45c7088f8b712a2742dd7d23a32c9f0bb5553715f27e4dc51a7a1562465b9052aa1145085b9862b49ea8e2c85f87d26c28eaf96d2a22c46194e4d43b4bc8a89562c4a189f49c04ba2ea49021332fc9f11732c598b714b22cbc85d53723a5547093d4fc16e8f842a2e38c9e97916232c708ad09d2fc38cb314926cbb26a1562cc5da4e23e2ac54c508730c316e2849ba3e4ac9f05a52c4fc93966142a38619c626a50cba94110a4dcaa8bab5252458a2eb48b793523a2fc588810a75b447d5f3128d8d21862ac0fa8b9435247183ea4e4d44d8b72bc0d20fa0ba249622bc5186192a27c5686d5248f8851420e457445c9b8d22041c8ea164499ae19610222ccb8852ba6b84d97e21c6191f11f4d45257b1176241cd7919105da661f579384498b485d8fe4f4a492326e1628b8508c626a4f4a4b1235d1b1370e63b45893d1c224cbca8623e26a5d4aaa6e45c578b349c47c3857907d2f45089b12324c589c63c82ad1f11f38caa88f85ba3629c4cd27135176558518fa5545e8ea26e26e538af4f446c4f5374fc26e38c4dcb71d58d13713f26e554a089f47cd70af0fa4cc558e324c1168f8e319628c4dcbf07d2f428cb31534fced0e339a14e5589f29626a721c219945c5385dafa474b792622e22e9e90e4d42055111751c458a317746c2fcaf1564ac9384f4a72dc2cc9b9c613e2ecc308b22e2ac618b515e2aa5389313f13cd28551412143457535a10e168451332ec555270a726622d6d12757429c8b8ab2ba2dc688c33921b53502dc9f1d5390bf05529d0547cb9)
(k 9 35 0x1472662d4a793727a4ec3996b0939c609d524bb384a58af2361629a95f058839976a486b9c23b49e8b493a284b88d150c4f42fce366424e1c6aea9252d89027a4aa926d4c68ed1021764e9aa2b4558b21665ca2e28cbc9391492aa634b891d02ecd5524524ab2964ccbf0f224e50c5995527a285391272bc22ccfaf2286b68286939372ae5f8a707258845d492f46b86b93622e35d1b2be28d2311b2664eca1a7e1ae4cc9303848f27e2c4579571725ed1726a6184cd175641f48b9592723b4a38a18a748caf82cd794d49d86b0ad26c48cab27e1c251823aa4963172719472a2136769390d64ed274bc1024398327630cb48bd1462f650c7183926a3842c8ed45c38c9305d97e4e85fab2246559960b91170248ea6aa9215cba8832663b40ba8b9621169b83c92a24e408930bb58ce315e2ac8e85f86a8c329c568b520a06345cb11da22e4d88b9962bc498ab1a22f43fa8e57c9f92f25c30c9f03aa469584388b1da04392a7098628c9d89d1421165584a89d124384690aa0f24085797226a2acac84b8fe24d170559552767088149c588c897a35c5389f47c2c42cc30c9a93d4e4958a31760724a9590a35d428c8b89623e45c83091ab2578aa9272b28e84191d25e48c588ab14e26c4e92713b28c479022f4e31a24fcb7))))
(br 119
(k 9 39 0xaf1724ec8b1aea389f28223c688b713658c4b89d2b62fc9b93f1462cc0a74652712b56c5b94327e23c4d5372eca784e4b095916e5da4a051aa253a5e0512ecc315f05cad62dc2e8d52b21729b88515249c4ba8651c30c459471569d8810b58394dd4126e5d44295f13e65c3c8939ce4ecaa8ba13e3285584e4fca1861a8a2e41ce5145993f564c288512c49c870891862e4b715907f10e14d35274548275371442e43a87f1142be5453515221caa92b2762bc9394e1865885789510a14c2894327e2dc3f8aca8aa381464f8b135c22cb727e58c8113b3542e45083685d26e44844b122a46a84b94e144d13cc1e6aba5e1692f22c4ba8ad12e57c538b310251c9fa76354518a949430c5b8e727629d4b47c2761dd1f2de21c47cab30629cb996b0c62cc93831a8e1fc5788113616ea5a2e0ba05c8ea1364e84a91e4e42e85c88f27e26cba9550e21e85d93e6189707512c5f89c966ac8174a725627c4e94117e6a813a93976a389b88f13a28c598c313e45cb10a705c87f27cbb1c25ac9794b09d86b2745d8ae8ee2c4c315e15a599514d429c5994b28212e5896b13628c4494725640a660569861864f94e2c4b08f31021e65f853a7645c688891ae21c5b92b1162965594348c3cc282ab93b2aca193f2661e6598459761569387997f1a449c8f13b13e8b9230a34bc1e6b792b4e448c790a1afe224a78ab09747c6188b24e45c49d235143cc81050ab24e537123584ed)
(br 145
(k 6 24 0x14726e1d49d92b2b646c5087329c6b9590aa9625f9531720e66a8e112617e5588d9a22665188f0a72dc56c998b12ae5ac8d93f2de2cc2fccb11e2bcb99672f227ea18ed2565d8c3)
(br 115
(k 9 31 0x1e625e9596312f26aa9822d5d52c9c89f17e2a2928929191869f88c91e06ba368c92b4eca0817e45a324ad270bb18b46d6d02251b0f32ec93a8e51430d3f3325045c959272aa8c6895a5e9882d6a3a364ad371471962244e8c350c4ad4f1593448b829c61a362842c8532d62aa5f8a38cb1729b8d52625d42ed2507550c4fd2b05897630c5f0d515649468a4e23a97850a721570cb14c4ad432ec398d11264f84489f1562e41fca131649ca59431a214e27c2f91b2ee30ca394324e16d2b15124c26e3f9961964b85095e5e427c9d3cc0ea8d91e53d330bf97627c928999962665f88d9ae24c35c92a5e2746888b29e518998a1a2e32c539251a211d4cd2f27216e4596611b29c9c89393e22e51cb593b17a2244794b23654c9f8751022dc578a950c2ecb314324c50ca31864bc4e4548b32b24cd2b127256a79da15546c50ca094503b4d4c324e23630c6b2325ec9d9591525d4558a996b2b25545994f2765045d4bfa7e25ea58e10c350c1868d9431fc30cd70b349d2b09fa564f861a4a06aa66b589b8d51722844e887494c48dbafe30c574b89853424dc54d691355541755128a50c7092546c1752b08d8a6498a18a1a668b8538a928a50ca095d24a5b97614346d470ae94727654d1b2ea4581cd3354cb5855b1e21cc99471265388b0b595f4d4258bd16224c2e9472ec2a46a99f3265bc279591764b8ae8afa669584b87f1792ec9f0a128ec3854ca72e621cc592b5ec1165da82176a184ccab1c43424588112a9382c55d2826b8af83997650c4b94124e5d4b70ae9162ec5ac5f2e650c5fac6152598398870870aa8d9733162ccb19272821266b946042976998b316e9f85e93f12e5148d8539562845b8b113a2ccc31350aca668c8bb1661c45b9432c64fc939412e41fc174890ea49cc4855a360f2288449722a4d13cd1f)
(k 9 35 0x1165440f346c49941186494b11766249c92b35c0d4ed13e53c4dd4150c730ae26ab196b0732f4568a113a2e46a829cbb14226a8c956232258b10bd51c29cd102749727c5507f1862c51b10224c27c5d8538fe5983f83f9669f8174890fe388388598fe76827c589765482845c895092ac88107713a0ee2f537172204890688be8d86188b1da5983995229c514b109f14530c8d8b10a75bc55a325b8448a0b2e28c3c89327e6b9e652c47a3e23e1868d959282354768a928e2dc4d8464a71126b88dac228ea582a4bb16e584bf9732965585d8b72e49c96729e1e654c76a8623c9b95e0b308915316e8c93712e15eb5a3e0a25888f851176a386b8b715ecd8c48a89666a8174890ea4dcd10b326e2045b9724e447c22cb12f22cc4d9392a447c2bcb714735c9c94b50c11f224b728611c288ad14225c3c8811362bc2bca93b4f32b6938564af0a71cc5c91b2624dc2556b159344564d50c64fc2b69a8bb0a75ac27c9d30c29c688a92962744b09f50c5884fa565f427ced136204499474cc162a29611372ec2ec9d0e625cb58ab1a2504619432b61626b88f16946c499591273b4519961331372c44f9452724fca18750b146c5d84b8954d40e48709ba6647d470a75444ec4b047c8527c3f8813b42a49b8bb2ac156554a3a6613e5d8ad1621da348b910e2bc51a8212a4cc9309f1aa2ac5885926250c5793f2721da548952829788f9661722a4d108d94e3b4b71ae7989d91649cbf)))))))))
(br 156
(br 125
(k 8 28 0x1da15220a5d96f1469589ea461527991311e53c1ce51a5e176414cb12b25429c318ab126598318e751c618978e31e659c828af3062a430d370af39c8e9232be23ca396e1ce525330bb27e4cc959530ae2dc6196541c3cc59d2f1672cc938a930657c4790724a51d1f1da7694658c1fc5d38627ab48a11221465a54d16a514106519aa2a4e71361463c8b312a28e3548e9861ce6582dced22227a8f94527e5d82bcc4a3e50c9f95124e89873a46262a983cd3125a22447ca317170c8e8b54bc29a54ca19510e273a6615f3b4a5a0e688c494711e49ca88c31764fcd7)
(br 131
(k 7 27 0x27a9194711e4cc5f9531562dc70822c9a97a4fc688c323a4ac549530872dced23e33e28c9b97654ca39332c64ecbd0ea2644d4a39a228e3451d1352fc5753d29220a1528e8d14fc28c9a89a956778a5a3e23a3bcc915314b4d48293f5943247690523aa8847d3530c57c9a99f23e5446489aa8a9588f9c2152899ce20a0bb2f4e72962fc918a9266264649531c26b8af861a8e2542e8b72a60cb2f5232922fd01)
(br 128
(k 7 21 0x2764bc266888ed2bc4594738c2dd2b634b496130a51caea6e1364989595257c1da44cb714e1da598a910e9f825e958b328e26ca198327622ce330c0ed49ce332c8f86a97e2aca98d120a2a628e4fc4dd4f07f57cb712316e598959862268f8af95e52c2a49595324647d2f093acaa485997e14d2f49b8692ca1772f53f23e2bcc194b17e28c978870bd30c5948894b5242f451c7f354594a935cf3)
(br 130
(k 7 27 0xcb2c63cc459ce48c9e8ab0bd30ce68619321e6a989b23a3f829cbd12226d4713723c26a2565d9ce6b8799672562d6549791965784aca753c4f4b317e27a4d49589b1222fc6b8b34bc0c31fcb089126a1d4a88b4b4a154ae88f1665d8959da53d3f073a563b49312717630c449791ae2a44992f13551c950cb1774ac4285eace2449b8659da2ba4789b17e254a78b34cc39d13)
(br 107
(k 5 17 0x554a73549b8bb1222cc999232869e96530a1f49a94717e1deb392f)
(k 9 29 0x2f4598524a31667989395e2d44585fa8e53c768c326e1322fcd12a64ac1e68f8b2aaa5aca392317e54ca4a7a17a478a38b996526a30d1f24e9f83453752c4accb0da4c9420f4288d50aa13423c3c9721943e88516a29650c5d08516e5f88b3443453f10e38c52ce12a2286a4851a4e46438c5fa6a2ece70b317a49c2ccb70b71ce4c97913753c354910bd1f4a39332ca29639d350bd3b42bccb1562fca993f08fb3e4ccd104b2d52f0bb25e2fc0a58fe558f324e5dcaf96b2863251f10e738b719f1762d6518b52de3cc4d9853421565f8518d512f1ce0ea7996767c4bc9b16e2f459cb54f4a718526e13214e1d4569a339cc389a9922cd9f0912fc4f4bb0992d650ca30a72f43244d021ca31763a8fa33e3cd4f0d51461f4b717103a8dac685258d1aa39c9109928c2694f22ce30e307195f5e4169ce6845f8bb2a63556906d16a27aae9372be0fa9786aa9e54c59c9e8bba5e4ec5ad9f30a2ac5c4744d55b467c5ba9e17a5a82dce34d4a75441232bce318d2ac4d93b0e34bc798489662ba5a8bb097aba5b85383a88539c9b8559e60ae5e851a5e50c2d4b74f415f354911322ec5b84c96aaa84289115f574045555a428c634991aa4bc7d3b4ef03bc419352d64b43bd2539c444968354a34d4b496e2bc9f8b31768f8264ab31a2b49f8bb1362fc690933241de8f9c20739a23544c94f0e70feae83fb1a4fd1f0e7176a3873a7a798156888f33bc4789310e59ca38d51064945f93b54c4942ecef27aa287796a022ce747cbd1351aa5b4419433444d8b32a64ac4798614d39c579192224dd330e74742fc479960d557479849d3516e4c8a7a8e1aa4589a9864cc15d3cd110a317a534b493723e4bd6b0c623c648931961265b8b79865142f53330651ce715d266548b50d525e1163a8c930625661a5a17139d250bb1322b4498371962fc9993f1222d42dc9a94630ca3a761354bd1d38d13))))))
(br 168
(br 119
(k 9 37 0xfa27a4897a1444e96a2fc459e616a5596d09e9e659c3aaba1629780e4b52dd112e22326a8ed04bdd31cc590ed5a416e2ac568bb0c63cc732ee5c8539921532ae88a6a0574c929c5a94326e888bd13d5242d4649621aa7681729ea225b888a6ade817a2d4ae9e659c256589561ae9789e99214e4bcae8e613b1ccb59aa15e7688c96e1da2c8aa843a5e5ca22d38a6b2211c2d4891530b547c719371925a4a189d16e1da3e8b107d224a48d53845ac28c1ccab09220c458e31aa23e2e8950b231a1d4c91791dab488f9c21c64e8248ab2ec3b4b70ab2c421c9e8e12565744bd6d1624dca19275251132214e8c89a9124ece7010e9d9624bc4bcd51c212e5e83c8822742c49e95615e7682b8b21e6508598452e41469796e1623556916d0b74bc9ba3288a9e256a28368813822549a91f1c6224bc8e70e15745aa5a4cc26a449a21531ce9a9194943245d89b16e8393107914b0754b411d35136275492d2192558a4a9e104c88a496a0ab324d51250e43852f0539922e89507928c5884909709654c2966a9ae4f43cca31672ec3545193d39c53d430d50b5624bf0e7176558caa6e2ba5252d0e70539763185726e3cc6a8ab05d0bf11cc497729e23c708e73242c4d75a4a6a6225e4d43589513a2c44d8ab29e2d4518359352d663cd094d1469291217e26a3cc4294e23c3a94d1365ac7685e9766885395d1da2fc588a325e35cc894f2ae2d49296e2f25ac8712d2e459c399bd23e4fc2c8c92da384a795d0a4a7a29ea5a762fc2d43ea860f27689a94b2da2e4568bf14e97876a6e25eafa220fe2da5194516b5344295d08152c2dc9514b1445b4a6a5e24439c3e8f327e888ca86ba22b3852c512b42f48897615d5f4889924b4444bf4650b)
(br 104
(k 8 29 0x15613f3ccbf0c4a62a597d2864dc8f88f25a858cb2d223e4482e51d25aca8aa89fa161565c8858f225c958af9965a5350390f25e92f39c624b317619629cc31891e61867689b13a2cc5d8bc996012b484da5a2f513039d1d42d2508f5340e432c799125a49f9471791891ce32c894d43cd4d24a474598bf41451c82895a0e2ecaf1071e64f5010bb1124f48f969292312a28a4a623cc39d2d3ec0f32168293b29e50c414c329a514969251364ac4194910b23c4f5131053ec8e85d0ab2ec808af2245fae2167216538408c347c3e9431362cc28d0711d3541127987f28a4c4979261e64f48325623e5d84b47391247483a2610a5f88ea0215f4149b92d25e2d4989f63b4b7)
(br 131
(k 5 23 0x9d88f8891624a9865749d87d0b2204998999926245fd052167090114e2d4a78ed1f6494bc8b9)
(br 89
(k 8 26 0x6b96293aa62d4a786ba7e5c48321652c6a8732864cd111da24c474889331da9788f0c914e4c4af13f2229a9670ed4ac53c648fe444c891935c9d96b08587d35d2f10b57c5796727e2744988f52416b35d0b2fc2ae1aea785e92e57c8f93f42c578b726624c4789d1da7087994f09347c53cbf24a3b4b397625e47cab09796b42c45864a3e41452d531012bc47885a7e50c95967156618bb8b714f44449d0108094e16e88a5e2223b4af1862bacd88589997e8f88f9274ac53c8fae67182d46185aa4e57d112e45242dc3cd272661cc7199225cb48318f31532dd1125a4944c4ed0f324e8e82bd2f2e4fb0978ab29a5c41fc8327e57d0b32c2c45f92f24e4ccae8bd1764ac2fd1919659d13)
(k 9 34 0x14e2dc7091f0722ba3c8444e322c9981b45c4c32d6574a691f0af3841ad570c94cc4189d16e889ce4c41243c873854ca74fc9d8bf32461864a3e5344392d26e2ca5ba1626660c48873a92448534e72ae2929b8abaa64d46196b28e5bc27e539ae53c49d6707f47c2227d8a49c230c9e93124ab48589112dc1e5910c916e24c9f91f29a51c890bb16e8986b91346452438c30ce715e47c2ed4d1628884991215e3c9310b12224744c4b712e4d55f25a15e898a5873a268c8164e71ae2bc9799608ca22124af986384448cb31a2443f8c6aba226a794516a4b4872552b05ba6e49c5acf322657c5d8cb4044cc3c90b4140a9a624fce718629e6ba161c68892f1112627d92510b10232a2450b176384d72ba28c4197319657c2ed272aa52c1e4e312f0d61743a89114652caf8e329e7d8618b22ad1110b49428685a6224c15e1d4092859ae8893112224c56a0221629c799120929021745393342c5793b27e14342c7925e5aca39cea4835c44a16444ae92f2024951f13f2165b8a9a0a202898b58539c616553cf30793b41cd2f07f26c31a318b726a1b55d07194e5185b926292438ab04494e1f4bb06ba962ed1d11f2169986b8e332c8986b95e26250c29d1d39c04a518a715e2ac9ea4a0e614e8f8d711e1765788924a1ce2bca79473b42dc933ec35c444449e63ed0532435c13c29c790c6414af8ab42c49899a021e65d8950b728c23e7993744454c829112ae535671631e69788f9c61e65784954b16e958889052a64acb388f49c42d3f0b144c35ccb0a3a0a32c4b8ab14661442c8107609432ab59aa20ad8851a921431aa174b1362be82e88a306d08a3a9a2865b825cb120a89899a562166485898673a325e89e9130a738cb9)))))
(br 150
(br 131
(k 5 19 0x3245da165acad8ad2565549a85ad95196998e0a8e17661868a3a2f280830cc935d491f64ec5b8ed)
(k 9 33 0x70937132778b119249c718cb18611e09eae225452caeb1257cab8a33427794e1ce588539da2e29b94d10e1672cc738cb126204619c206255f2c2615491492de35a778e72ae725712661455c4b08895a435da132435ce115b3b432c8729a8b8e62966b85990e6b43188f2bea48ed29a0e628a65499a923b4ef15624c6596328e1ae7986b92a2e493a5e1de8f91d0e10e13bcbf077a922b64ec244e12de8b873aae1dea69431174dc4382c4bf14e568a48538539c68b893132384508b115228c45d772de2acc904997ea98a1a8e1628e8539e622e22e778bf23a6b8708f32a65346b91d2d648c938932cc156a9a3e30c8b01f06e4dcae9272de17c4a96b07323c2787397e534c591d0ef28c5a96e1661ae1e422cbf142274a688f3bc3bce71961deaf8659462c42fc58858a2e23c951172245c82288716e474588931aa3b4a923e5d877854a5e9a8b78779920e62fc50c718b128c598cb4d43bd371bd51c4eca4a5e0e62dc2cd6b1322d4618b113522c9b94752c39c6a88b35c1aa7790a28e2cc6595f1ae0a2779760bf4d48f8ef2a45e45191e26a21c978932ce32c568c19ce2443bc979ae51c4d477952a68778930ef1cce14641e64c4d528e5841c8cb23a2245d8511864bc8f88f29a3b4d10d506189e95e2ac6aa925a45c8a945c5b85ba5e1624c88ba3a22e4a8709da5342ec979665e435459a6616e538999a214ea391f3ec3bc5b8ab2be25e7694f19630c192999ce1c24d473aba2329387195e1225891d15754c55c3bd5b15e494618cb26638cbb15b5c49b93d23e3ec68a2611724c3b88126e21c538d71924d4af8ef23256c2a51f1da51d2b0a68116a9a166b96623c8e94729e2bc9b88f9274ac49ce313723a618166649e642d2f2761e649d130a68b38b313a23c5d94729e244d71c64cd491262d4558a491630c5ba4617e38ccb1531c67685b87997e5c48f88f29a5a4618af34501))
(br 180
(br 128
(k 9 31 0x53442d3d0971265493110749c45c6496609e2ccab10730c30c8b15e0fe5b8b108b3253113622ebf8b990e14c3e8a307730c53d331434ec4ec518c32a68396b0c313b1954c443a1661c30c9729a4cc5750523c2dc324b12bc5aca39770b154c828530fa5b4a69332769f85f420d7145c8297312e4ec43a8a093a3a0fe9f9332d68b93b15e599ae1661074f4bd0f250c57885a4e7686491d0bb4f4b584bb1e2165b94f1462bc9393f4dc59c162c1861ace6b905296888828b59668f81528b9ae2166486b962216a78a315624c29882a6629cbf10523a4c4a294f0bd644548aeb060549166ba7e24e5795b11f20a4f4ed11f30c51c29d27524574af99f0b74fd370b32a64fc769471262acaf8c3222a58bf0458bd0da17e54a6249c768498f2254448aa99221cb09492965f4a3852d270b113a3544d9062fa8e82912656c52d0b1563b4618bb12e2165f88589b4dd3d137166a689e898a7e49caa94d296a289b86ba4e8885f93727e614be97f2ae584a39452925349394b57c222c8a6623a1ae9f8af29a12a9b8a930626c998792be444a145cf314517e0b72f50b0bd5742f53320a6244993f4641867990513145c174b3165464a49471452da57d4d09391f3ccc91273544149fa2227a51c8f94f67c9b88392752ca1893ace1f45da560b74fc6a95328623c3e91917e4cd13093876a7e5e96b29224e5489fa7617a4785ea8e14f0f3474bd0a72a44791610b49c7692e2cc5f93318624c2749388729a24c474b70ee2ce5e89f9362a4998588c95144a82a4b70831625ac2f88f12e53825c472cc658648d51621925b8a92fc2545b9362fe619374f42f4b389b97e8881aabf91125c768871862222dca78fe4dccf8bd50d1738c5545487928a41cd1)
(br 136
(br 154
(k 9 25 0xcb1461ce2ca7991306594e2cc73a160f43915a10b0e5471651de5d87d17e7790b1e652c51905126254b29470ef3544c8cb27468c67cb593a61413a778722cce308f89d21625ca4899254b28cb1ae6184a8991e635c4e9654cc0a752cc38ef1ae2fc950e61a42e8cb2ce44c2d6b298722659cca8d50d21c8ab3429b83f8b3a3e3bc579471ae958266398c5931594bf30a35c50991296415171a52968e8618f33445e871829cf32fc3cd3319614e73899a8e0bf19235c4c92a5dd051561ae958414e71e64c4bb8d71428b85f97928e35c9991d27e47caeace1462ccb393714339c4989d09521c55a1614e5ac558992aa57c9f8cb23a4dc9591752c2744b85515e624bb9171ce1e4d10d71c6524688f323a5e8738e31762ac5b92b1a22646586923a898ea16e2cccf92b0721e43488c8aa13c254b58ee1ce2e8b58ab126244a38b30ad8663fa2e1ce274718c60e345d3707387a42c4e8b322e4584c8e32f4216e98a715e38c8b86332c38c99a3a07339d1305d1221f44c8e316e4dc439173bcb1)
(k 9 26 0x12b27e49cc888fa961ae4655d14b45c255330bb214bc8574d742c4ec9b93344c45c8c9472e250cb790b2f27384a8ab1762f22c445aba226a78a326e4acb89173bd4d14d2e2aa84cc85947196738bd17630c798ef3440b142cd729e6447d88596638c286718e145c6885ad0b3bc3548b9271a2a384ecb113657cb895324e51cc297e0b151c5350b27e6459f16b56c27ea3873196176c88ef55457c2c4599554ecb58f312751c498c30bf4cd7913b10b3bd4b05897a30659c5f93f35c7d8e747454c9995d29a57ca3a56a482ba99871a762cc645550d14dc7d858a56a48b723e4e87785ea4e2868b95b0d14dc1649d91730a1b46911f644535330ef2c4535553b44ac8c84654d1c61b44e8a724e624aa893a922fc76a960dacf899b0642d6512b0778f342c5ace352c3bcbf0b315657d4918345c634bc8630da3245988b16e30c959761669989389da86166af90b1de5885d0488a3574af9371963ec619330b22668b8b71ae2bc368b595f19254d492f42c473a3a0ef0ad2f46451726659c2caba5c48e9da0ba3b4d105d97157457448a161b4429a505224c2c8b714324e4dc7d8b71ce34477b2a1748f82513a4a8693bc4e8b12d656ca48d119630c568fb2561626b91d0ef2ec162779c64cccf93722e1757d0a48aa97e8b98919242c36aca1c63bc1736b4b28d72eeaea5627eca85997e634be93733e59c2ea3298839c1e4d11363b425673a2e2cc6b97111710a39d3f1172322aa9a4ec5389d17e2f505))
(br 140
(k 8 28 0x51d0517a23e5d98529638cf32661f4478d52864ec5f93719659c4d53f1aed089915d514898bf2de2f2538a297a23c3e8e98a3a5699882831b425495728623e2682bd0549cc285d89aa6651d3f13538c38c99a6e1471c69a8415354cc4ca7673820ac88e1132354b28a397a214e716e49cd0899aba53c2d68f9e658450d4d1334fd5309a97635d2508fa6a4949f9331aa2f4708ab19624cb32625245742dc22cd710539d350a74ec35d6726617a9289b1252d6478c798614e23ce313532c0a34d4bd28a2a45393b2d624ca595318c4dd4f0e757c0fe2e8d0a6a1cea389514624d491651aa32c6b89a932494a78e120a5f89a866d1f1744998d19657c4796612e176644708cb14e73a7e85839c5b84b9ae12e5989a9460b11ae29c708c65d85d97e096c6a162b42dd2b0a28ba53442d3516e17942ca49322ec0951f3ccef)
(br 143
(k 6 19 0x4d4a9b12254d69952ba2ce9a9551f4b283c93528c42ce127a2fc1d89310b26a2bc778bf3cc6892b02695639c10d3526e216148859c21dca9)
(br 152
(br 113
(k 7 22 0xb139c3cca726e5f4be8a745c54927276594708ed0bf4d45ad6311708b29d1d13614e6585397a0d24f4ef0b130d0b0ef1e61dc4d8cb1ac0e61fc8e96f1865383497e1d4498cb256a582de738970ee24c7528c1461925fa160fa18cb10b5a2eb18bb2aa4ac2f51d0ee5b8af)
(br 165
(k 7 22 0x15330650cb89631461065b9de2fc7983cd6b2de1de5b877a6a18c5595317a45879abe2a693879a6e1162cce10f3474688c342c0a73ccb193d2868595b26a38428cbf1562dc42d1d3162bc619ce14e3cc930798b327654cb389328639d0b1162b4aa8d126e734c58af23a768cb)
(k 9 25 0x648b71352f21ae0b31526b84894e4186b99614e738349569e81a4b70e707f3bc7999232cb597e0b32fc9d42c1524a8bf3841562fc8e89e92a8589d10b384798d606b8ef16e62d3d0c92fc2fc779e617a6584fd3d30c55a164b834429c790a725439c8b1868589d3064981fd5d17a5f42922f49726a47454879a9e4943cc70aba1e6938798e61660dc3589d13614cd713730c35c5f8b19ce6584dc9517a4d41a4e724a1664582e9de48a161e6b296219257858d4f2864fc938928fe6b93727e1f44d8be8a924a644ef12532c688a711e1625f858d352ac3444b9260a71a4b713730d0b10b26e3bc42cb72ca2a4579e632d0b1de2fc2e88bade5ac1755310b354c489ea3a3ccca85750b28a5ac5faf21962fd3513d38442d652ae4acc9039d174f4a98bf13d2762e858a6a1de4f4ab13d17e6a8738fb5944dd1d0fb30c49d6b02a4b142c3c96b23a4fc578bf35c17e9b9533cc49b060a18c92c457c7913a515171715749f8b30b73cc9b99f0b754c68ab65d8c1826c479761cc558931962cc79a164744e86a8930cb1de50c538fb09323caa9710971641f6419ce8b82cd0b4740ba859569e8c30174bb326574938651369e8fb0fe1d44789d2be5b89e9670fa35817a648b34f4af1a276859c59ce71ae474618f32863228b893152588bf2ca16254d6b03bce12ca32ca18bf23a524b122e32415ca90ea3442ce648d113a4ec9515630c49b0613f45cb58ef29e29e9d8d125629eb3870a3a55cb78bf4f439caf4cc2920c67794329e5946593d24e8587797e1925b8ad2aa21660c9e9e617e23c9318630608f17e22d0b39c6889d1de55537026a924f45994f2a69d8af073a164f51d25635ca3)))
(k 9 31 0x2a41869ea16083a3a0a9494d726e8594327e21c2e86b9861667d88591d1c27387085c543494af89297d4ecc927e1aea393742c5f42c4e12a623c9f9433ecae94d2ca8b85f93b12514651ca98ab2be4ec5d8c33256b16b16720e7095f24c4ea921f64ec8388ba3a8281aea495d27e39d0b1f651c8b9054cc4f4b70548494e714e8596115e2f2658ab1432f4708af9860fe4e859ce74cd4916613a8295d1534fd350fb3b4475130bf049a921668599d27635c4e979384999472a6226a695d20a2dcf305989a885a4e17e8b88711e048a7a2fd174942fd4310b384c95248987705fa6a53c768871262b47994d28e44ca911d2dc579c60589c225c4395b14e1f4598f31464fca995f3225ad1d2864d52b09a81f4b11161b4428991494f50b10b26c2cce313d06d2245f94f1e44f4f312a21cc90ba0e44e94d2262dc769de26aaa842c6189d2be2bd353444140552c49a9370b135cb2a9226a3c858b523cc4389509a0e44989d3224f49f85d16e4150b28e41c414ed1a244d45))))))
(br 142
(k 0 0 0x0)
(br 162
(br 128
(k 8 29 0xad99257ca586ba2e38d3d2fe1dc5594324e57c5f53b0c90bab2a92216a38a490b2be51c9d9852da9f83254927e5ccaa864a6250caf8b7156ec99109fa1632ca1ac22e2a98a497d2a65ac30c4a95d2ca354589535c45595f66445d4d02e26b9928b94f266828554be93138ced0828a4afa70461a16bc88ba560b342d192261ae1494c4b09a127a2d5271332fc52c59a320ba30c6a92f3425951f28e2da768618b74ac2fa9893719959476961342534a5a2e798a4a0e27a5e4d1)
(k 9 35 0xcc897829c399274bcc68e12861da5b9921ce9199113a23e6a85f4c485f5530d65488ba5e588d48e71712ce4cccd9632ba1b4c90d548c8fa7a13d2a66495d4fc53ca9bb201497a9e8b16346a49d0c95841894bc998e72a62546a8e12a56542c60c358f315f4bd9906b2ca59cc692b1daa6831ec48a79926642f52726e85876a3e1dea6876a5621697a9618927a6357113a49cb297e04f4319deb591f29a85849c20cef23e39c5ac5fa7e8581fcef4cc14e779daa99650b32163844e8ab2ca3b458a5ebca626841ae8ba0a19945c990a92e42f29f8bf1de54c8f9372c64aca389f9615c449ccca2e684af9333825fc3b8991729a8892262be0812f40cc4594d1329a97909a15f30e21cbd42ca58859928f8859352d62eca996e11f42d470bb47c3e8c924a4c49d9430d635ce715622c5c97911f5fcab947136585670811aa094588991ae55c5597e0ab39c8f15320a2fd4f08fa1656c999571725988583b8bf2966c55d2629b87995311e5aca39792ce2fd270af97f24a614cf9ce53ccb0c898613a858cb28e58444a7e14739c658b327e4dd1309a97d42cbb93b24a39c438ab09aa16162649251a3625530b948c5a88b1532ce8f96117d246c686a88b38453c5c98d23ea68929331164d4539772fe4ac9b92723e585a110b56c2629a9613422a49393a778898b92624cc9b8779922ec9194724e4ac9f8b338d190b296d2ce0b1246778919ae1765f8b3a4e24657d6512552d531712d65e49f889276798c316732c12c29c25cd722e588571561ae6189526e1ae9386baca24c49ccb10ed5853d2716545c459432ae4ed8908b1272fd3509326630c7096b14f3cd2f1192ce5ca1617a16529c4b89d134438bf1122c4d09351ab3bc2e519176718b597914e39cb08bf1675c4bf93f24e4ad3d5244acb185487928e2248f9ae625071491763b4d1))
(br 136
(br 140
(k 7 25 0x2fe266b797f2cec89890b7634ab8b51ae50d1f2260b739ca1913312af86b96623c2f4598cb1ae29c4e8f349ca586b91f53ca3814e73a6abc89985ba9697839d3117f4d4a39134fc4cc2f50b2864fc4e8e752435ca792f27e336739471962867197e2a626456c8b2ce5fcb196f312614268a712f5245352727e6644d57912225e9181db1a13a0eac687925e2fc1d8bb8e322c534b14c428d4f0bf1e65a9de29249c718bf1492cd01)
(br 164
(k 8 25 0x49cbf3cca192f0b33849d86d29657d17053a4e858ab12f4f429d470b34fc12e7198532c29cb508b97e99848cbd2ce2469794311661cb98bf2ca0bf40517097a169e8979c26b857cb32ca50c6a8e113a24c558e328c5b48581f58311655cbf16d4f45585f94e1e65197625e2ec539472aa1fc8b98627a2caa592f27e9586b86ba867d85f9a21c62ec205432561c69390b28e3444ad4d13d5bcb68c1b0a2564cd6b04e9c29789394624eaf9ce1ae39c5186b8fe53c2453b1e62b49f8b50a21ae324738518d516221ca793b48c958514f44ac9d039cc942c45cf316a5f83fade55c5ac5f8a69461e64d9850c90c945c4d0c92c42fc9d92310e2654f38c1925992330a264688f30f34f4b18b514649c958a69ce558858e714f2ac9e8c92ecef)
(k 9 28 0x4a8a71da404508bb28e21c938b11c263430cb310b1c26b85186626cc28b50f353421c48cb11312d49a9de1ce2fc9898538c1a28f92325e6143453327e49c5a885822ea1ae25fd8d2ce57c5c54f14b16d1de9eb621a23bd7915f23e998af90b4fc35c91a5e49d9928e29a3cc5fa0221603aa7e9eaf22f4809221b12dc7792f1962fc8b86453335c5e49128e42d352641627787793250c3553d0993443450128e5fc4ed712caab8a19f627a3ec4f59903316a4bc938488ad082284a18f21346653531a778bd2ca45c27a264ef22e1b4a787f0d24149a98d2662f4590a19dec294713d29a959c92d6d0829c9a90260c488a1936134ab98516aaa87d8e71e627a3ccef0c335cc28b52bec48959de20c4896f3bc289e64cc9189b11e56c509674f4a38bca7e256a687393538c47c9305d9de244b30599de978cc97949c62459c6258b2763cc9f92f2669ea2e0e73449396710e26c9d88f1c622c7797e17e25e77a9e2ca51c2b471af245d4309e9e651c3bd2b26a4cc534b544c5e456c9eaae0c4c5840a9e1ce4c89191770cc687796a57d550b73ecb9051b622cc3128b84d9c647cbe95355c4f59913313655d7909b29c296a9a1622e2684d4f34fc4cccb1173ec6241c2c4aae5352b075146404cc8992f44f4519ce16227ac491f2d6704ef1b109b2fa266cc9551c63ec738661b42f2989651343cc8b8e31cea683a9423321469ead6488534ef22e5dc6245e54d1224ec998bd48ca38c4a5e11e738988354ef38c809330ef25e858e728e45da71235ac2cce110b286384b590132a62c5e933664af91f2cac688f8ef17922ca3870a2e2f44d9b1266d08978a1a2e47c45d572f236a5e4e12be4d44d482b6239c2624d4aab922aebc9b129a47cef06b8663689e8e12be1b48fad62025dcc59552d66c4af94f62571105614c9)))
(br 140
(k 8 26 0x1332262f4e707d2a4658992ca22c39ce324e1c69288991e53c4cd371572669f84fc58d332ca51cc69ce5e447a3e2f23cca396119623ca70e735c414b32464c4a484d4718a1b625194b1ae2ce9b94f29251c35d2f14d26e53ca396125e524a99432f2ab8c294309b9ae38c39d311892dc4e8c91f44c90524ac683ccd719257cb29371c22ac828a31262ed330b31474d4bf0e72669f855cd723e618c6897aae4cc598c332c2ce50ce71c652c9b85f18b55c978a916626c4394f28e4fc39d4918632c9542c12f324534b11c22ec2ec719462ac534990b12fd0b13a1921c891b1247c4dc9896e16e3222164b8871562165e8c924638499ad64dd353bc1026b8b715350c938cb16616e718bf14e29a8f96a2ce4fc8294326644ca98b39230ee22c518b73062fcc492723e6448293f35d01)
(br 196
(k 6 23 0x2ae5e9652469394716a3b49a9132de53c9597110131a2968592710555cbf8b0aaa4ac9aa2e29248cb895326a26a2f92b1722a4899e6216978809a25e4af91f1ce3ec7794d)
(k 9 31 0x1791ab1ae49c5196b10e24e3bce713a2ca9e94752435d530598b11522f4e145c4dd710e132a1de23c7389717e4f5331336c42d6778bf28c654a71991b445c499791660e491051952b28a1a66738b1aca634978f30a745c4991f1233bc49c9d95332a1b4b292f0d6254d70b10e46553d2f439d710b32dc1ce45c1e4ef12abe8e109549c29c739461c2e4839ca35941d4b297e15f0ef5257d39258470a5e3529e8a796f26e4bc5498318d2f48b95f27eb88939791b4c94c46846b995092588932ca2542c93d5249f8709662b44e83916e3ccb896a0e33848916b0a3b1670870a9e5dca68b72a6594b8aae18b48c534a78b8a7a54cbf93f049d4913a2dce336e978979222465a864a8632e8f854abe0a94fd790e124699839d2f12f2dca991f52d3111722458c9ea8e2964bd613ec60c9e9430da57c9b93327e45c778c6a5e2c43554b256266ab83bcc9102bc9993b42f47d9471125345b9a226217e27a8ba1651c9b8b71173065557129a2248f82da9e90b0a35f5491172a45943917d7443cd4d0244574c54b0bd2aeb89ae14935da10f3306bc8634a48d71a24c4d8a7a2a45a8b8afa5e499b322925c485854b0652c2a565149684be92b1272e25e94729a5e4449c6048caf93f29e32d31216549626642895515f17e38c8bae230c3a8d5644b089e8a31862f48f9912c2344584a93b5010286b884dd99266859c90e33b42f5491493545dccb13f5b5011a217e48c4889db622d45ba4e5e53d23e39c77848d4926e7097d0b15349793222e17a10b45cd88f32ca6ba7a4fcab889256344998a91ce5347da0a202898708808d716e2045091f26e494c88fb2862ca70a7a24a654518e122435d55161254738a91255e47792b1a283858848cbeb62648bd1c32a47095f1325c44c53722e4143b5070d74cc41d571a2225350e31de39cb9)))))))))))
(br 144
(br 131
(br 124
(k 9 32 0xa1869142624712be214b08b094a4e4518af95a28e4d98628e54857cdb2d45ac61a3a10657c8f1352ac574bd15d2c65dcb38ab23e4d4958fe15f50d2313f28a08ea865a4b69455e49a88f95f30c2b53f36c2d45d1451c44acb094728a2acbf9635ac5e9394a430c11d512bc116549aa0b536cb389b2c21ce388d52fc2ba4585e5472d49f8b115e6c4d192b32c22c4b8a724632c5cd1f0ea28a558af9aa50c5ea9e06aa8a58cbc8bd1965bd5f1794fcca8a3322414b992b0754b4558afa9e5a52506dabe48c588930a630ca184d13654436d1d12a246558d517a1b65f85b96a808af98928a50d170e70cb4fcbf89b17a47ca788f22e48d33014e94ae6b59832c64aca195f27245cae92516a4ccef08f14e2bc438972ce2fc5cd1f14628ea189aa4614736c9f95136a25cb392b136494a296a14e6191712324a30c5447139c99972065abe5b83fa4653c5f93313f2468b97709362c5c96b14247c618ab286ad85bd5f2525fc57861b4e12cc791d0c345c45ca188f2dccd94f0631174fc57857aee494c692b1ce574bd18f2de50c4a54f48c2dc9194308f4e5831514cc4e49fa3e2acfb)
(br 148
(k 9 29 0x22e05745cd714611e5b8cfa0a22e7397a614b59512843886d0492854347428d6d0b1544d88aab2a23a2c59d17929e309350711892dd6b11729c0be5447114e12e5b9ce11d53d390b723a569b61b622c67ce73540b125c528d51c428c4596e3ec578890be4e815a24d170b13ecc497a29cb59361421627d91a27e23c2c42c29f9ae3ec710bd21c8f8a708f24646828aaf88927e4f4389391ce2869191d08b2d4db2b65b85e95e354c305a9b61163997e3125449a8612be658a186d8b730cbb88d1363ec850b50da3068e97d0db65457d7920a4ccb5858aee0b136c790db0d750c318af30c5acd517e235011350e7186a191d12e2bc8f9670e7544478739623ecbb847ad626c469720b70972c43fa9e39c9c8a78e62bc284a711a4cc4d9773bc1f68b95727e4cc9c94933a286968a4a465e4a29852e655416e554c297914a65abe23abe88eada4141fc50cd514f22e4fd1d1892ac3555f0711aa5882c4b517c23ac48b56142c453a3e312479b622e2bc9188b9ae5849c90515a28c659334d448c7d8af15613c8f88f30a4688b8d529e5b42f8ad0a623c518fb20a24cafaee021d8922cdb1625f836c931562dc468a30693ec1f6389231125890511f2f451d4912328e24c5b91f35451d331331aa47c9e8a32864b53539c14ea79de0db2c6c489310a10a3bd9b27e4145797711a4cc918d55aca90b705d0e21fcc29b62d4bb83f94712e30d1d0bd1524743f9471628285888e92e6586d88f2ac26a619720be30c2c91f0cb2a4d50a91722849c8492a2274368852d6354af0c329c0fe1d4469622ac919051465f85c8b13121b4429773bcd1)
(k 9 34 0x4d88b2a51718629cb587d17ec48c4abe0db27e30ca4a2eb48afb321b6688624a1a2e4fcb588f0e7224cc8c3054a2e5082bd8948c1aa584a924a30cb79991f6af88b8a19aa68afa1aa9983a8e71aebc86d9235b49c8af9722f24949b93f2da584999173522fc619991792e49c8a1294a891f1de27e09d12625c6927a4dc9f8391aa22628823b42544db18930c624d10792c435caf8e61867d83fa460d535c8f93d13a5b4b088d2a23445e95e16123e6d9854e41525897e1122dc2bd230d521ca893932c1aa29c690722ac918a11462c44b8af2e436c589de3621a4af9450d55e4ae8919722bace8afb3214508434a722ba51d8915f28628c999470792c4a10a94dc55c5caa2162624574b71aa2babc95f0ba5445139d350a92462346244f523354a89394042465e8ad1465849c95260c8b9370ee2b4b68931466d97314725c5a45486ba7224ca10db4d4bc88b956292624bc9aa0a153ca713f16e658bc88957c35c558a1a9e578afaa22e6b584395f1aa2f44a86aad61528b95139c5ac8b95f1aa28cad97e0a11626d9de0fa1426d917162196578bf3441ae3f91726e4fca49830af5f465891abe8085096712e2bcaf8a71a256ca88b11de5c86b82a4af2f4689352be5449c8b93ec344589868e86582be9c91e186a196d2561e49f8cb4046b865a6639c56cd50e72e4614559331865ac9f9010d28f8b59552f25849c8c31f68e8ae95f286152292a1a2e5ac9a9250a94cc6ba8e2b62be6245c8d247ca39610b74d4429421124d5510adb123128095124a184428b93442dc478a31232b4a38b689d11a2dcc495537a544a299628a5a58d17228a2a4892c505)))
(br 125
(br 107
(k 8 20 0x3844b85e9361232f4ad0b217c428a30e24e42f44a89b2241628b94a0e223c42939284525510e71962142f91617a39caf07f1ce10a9f8ad23a23c3b42b44f465d8f23cada4639c2f87f14a28c8e90e5bc654af2a41520922153d2aaa79316253d53c53d8f25a275170e1544385450be4144a5110a94e41fc1fc8314617a91951222414a289d0ae4e42f94239c9a84185490a23c2e86d1622742b9672bc53c918af4dcb70528711429191d22e18c568891450830c628c989521c25a93926e5b85ba0a16e73935222142a88769352c44e8348a91c22f9560da524a8836a5255c2b4891534e411e4a96e1da2f8a30a12144e87091712a3c8508bd4dcc3)
(br 92
(k 6 21 0x13f3e5291c64949592d2924e49995114a28c5688f16647ca79371162a439c8f97f0f25849c9371162cc548ad4d4214af)
(br 115
(k 8 21 0x2a23b9263f8c49c2234928bd15f21c294a732c2951f19d0f2618558da1862462a4cb23e5a89995f2864dc4585d13621c8f8ab2a69c857ccb0f94fc798a723e1b5110a923e2de0fe6189b17a7c94613928a234389f216a32cb113612e5e8b7952474b708d0e20c31362a4b5126234f91562948888b23e42827e124b114a658852de26c558a715228c8f8e32a62be79afe1121567085e9624442c8a9272214af0af91f3e45397f22e524b783695e28c3b8a92740be5b8f32ba4cc9e95105f2a2214952721892f42dcf947c458a91461fca1)
(k 9 31 0x1774d4138a311e4a4c310e24c3cce10444af30c9b8690fe4b83f31e2a43e4b497930c4e89330a4e5351454a4c78651162a49b8632864ac768af87c88b1529a96f2864e50513727229d1112953c4e44f2dc214888b51262a4444b72ac25223c548348a99114a45485491a5b8b11552667c857826952c489a8f325d1f2925e879a3a1393458309c8b156d230e12d2658a196f0bd08723c65a9e12a3445e95e16e384591531e648cb19372c2554469290d125c791294d42dc624af30c2da94935262574aa9450ee55cb7abe16914a2848896129e9e9450c32fe57c709452464d452a522b47f1630b3a862d29a859d294f4af28a5fc5a4b89232c6a78658d10fe3845e8b562432c6956c19153d2907f111384429252bd490bd15a03695e2a64797a2b4b89832c65bc4e89b91a15e5896e15e768249a20492247f08721432d49087494a90bd38c09753ca995b2be948a79430c64b44189b1862ae4796e63c5291119f32e63cbb9672da57476a4617a718aaade1fc929f20ed1e6548a129d1704d4888ab1c25b41e69a95e69ca292b2524e44d53731e61a3e5249994f13650c2dc4aca989530ca788fa2218c43933166af8ed14524a4ac9b9532664e4a486313650d051372a4918cb17c1c467c3689d08e1127094313657849856d1730cad16a2a445c799a20af30c8509717c1868b95115254c7f0771a2af85e9da186538a1996336196b887f48c29c8899b10e54c918a912617a17a368b798657857aa21e6af843996479670c3286234cd9052723cc918a94dd3f))))
(br 128
(br 101
(k 5 19 0xbd23a5b8a51da5f43c9051aa29c354f90b72342dc4712e2fd171a224caf913)
(br 107
(k 8 25 0x474b7163624b68bf0c1a2ea18b717e4dcb087153c4e8b98e6312b189daba29e588b30bf4ccdb01cd4f29256d890a9214ab13928622e5b88eafaa98a193323e4dca30b726c8c85cc3c96d53c9c85ba7e16153cb393f1621743c9395a42bd7d08bb125589b2ae4dc8c8973b44dc4d9430fe618b69793125243c85b9434a42c4529462a64d93923211733e4fcbc92d17a56c624b12a42e84a8f226c9b939232768bf1869184dcb708945c518ab23258458a0a17aa88518951362dcd5)
(k 9 31 0xa1a523485e90e6d8ab1362544688f94a62447d3f2fa16e06157d1f2522ac47c9d41416e2fcad17aa98930bd48c8e8ed1aa34408f2745589329218c8c9b62242e87f2c44dc508e317a4a45591d25c14e4385711a38c9b86316226e998a79560b14dd2314a34438ced23a24ca918915d28a15c2e93f12e1a52a51d2ee6d84498616e528624bd3e4294b102a4ad36c790309b65f8549a217e2dc15d2a4a715624c4b8c33126d8a55841525a494889126478ad1a23e44d8a527416e588e314e6aa2e0bd1f20a947c5593722e569b625c36c5d0ad30c2fc7123a3542a4d115f3b425c931b42fc6196a24613a3b48286a47145c8c847b12156949390b135435458a3e23e7c9b64b4af0e313b2528f97d17e3547c8931da474a3050c919492aa8b8f90a21842e85391729445c949421422a45ba0a11a38850882aee9b81f9374746a9b611710e6d8f20b736c971a222e49829ca997112e6d8610e21e48e89516a1445293713624c6a9512325f90a13767cb79572fa3543f93f16947426e6d97e23e7c8af92e59cc189344c5a44cca98ceaa28f89711f2fc4c49baae2664dcb10c34741625f969272524bb87d23e36c8293312e9f854afa23a2a4ed11d3442c43e4bf48c5786d89b1da24c6197715648c47a5223a5dc438a527a5149f9992e254cad8249624a44a4618b4a3a4b857cbf3e42fcaf0f915b2d255ca988557c9e8d12dd1711f2520f2589aa27a26c4b95f16e54c8997325a5449c93b6244144cd531795144cd57246524578d5464f3)))
(br 130
(br 115
(k 8 28 0x1fc3e4b716e368af26651c492da4ac9b93f28a554b483f8f2524495190d21462f4b10af2a451c6b9631795543c953292574a285f14a14d390b144428ce107f11a3e44389714e4941fc9304da4a5888b12a4448b89d14a658948a311a45c7c8951160f4888cb1c22943487f174152ae8929624449f8db22e29cbf07c97a2a49c97919d5542a53715e524495191392fc0e6929621864e9113cc28c50cdb2e4152a38a39624cc274bf23e2e4444db0a94e4949510b12f413a5489523e5385395528635c4d84517a1d43c8971262fc3e88b22245c6d35426c8c86316e274438791a122c4691115e11f2dc8b8a51264e457852a5623ea18ed1430ae22c2f88cada7189b9ae14aa8857863274db01c9867088b95528e50c518a39c64a4a889b0da5f8529962722346587d14e6a8951452aa32c719331c250c14845093112298998934a42aca10af45c51ced2a485)
(k 9 30 0xad0734cc85494bf0a615c8885591f2a29b8a9aba3b46884694217e498948ba09990a5fa2e26e618b315126e5cc55961272bb82fcad25c1f48f83f942274619ae1425e86889995a959b626c23e2a24dc8b8d12fcbb8b312e23e618a13124643841dcc335c17e9f9f26d89b0e12c48f0af1ae1b65f9aa06a8a68f8d11524e44dc9197e11a2e8598862f423e469512324e42191e17e4382943fa3e4ac6b9861cc35c631365383f9192a24cc7687d1a22745092314a1d4558930c6234a18971c251892a3e574c196f2f23846893b11e4e4948632c623e618479da28a9591d17335c4fd4712e1529191736c5889b2b65b89199611f0db2345897e23e6a8570fe1f25b89b97a2543189b14226e5388faba17e9185f8d54cc2c4ed04b84b96e8f9861b6518cb0af0e12fc8f07c92e3545e88726a2c4b786a9722da5383fa6e1f25484bb1e11e48d490b117256c658428ae354bf0a2a9250d8945ce313906bd5f4e5373162bc4d48912a234a3abe0fc1989314707d55c5897e65c57cc8aee2eecd8870a75cc54c8f0a91b62144988f2ee948aea8a08e2fd3b0f91565b85f92e26ac785797322c1aa4b8d117e1cc548474fc9ba3e15e0ba539662da5454913918c27e51cbf2a24a43c8f9112284598e315e5fc9b0ad1353e4c496124a48c9c87d16626e588d5464f3))
(br 124
(k 9 34 0xa1a6627655c579da2ccad8e328e2d4478ad1e651c6d8b72a25bcab98b38a6b4ca88b4b44b54312e4c45a429cc34d4c293f0db1e6b686d8e74ec10e5388f0c238c498a52fc2b4b547c2fd230712f45f45ba8a26a0feae9451e656c568b311e9285c5512ba56cef0e328eb0832a9a97d2c655c998a19c67397115623eb995f11f2d423c5aaba26c59822d353bc3bd3b0b116a5f8274568b71869a8e36442d54717110e2ad2b24615a2d461a720c357436d513b450c4ecbf58417e79ab61c62dcbd44427650c554b70ee4745989315e34e23e9faa60b5444928a12625149711123c4653336c5e95b2ce2bea39290459b67192353c54430d113542945548f8e123a54c57d352564e4cb841a7e14a9d88d0971d43b4af10e2224787797e12e9982dd5f51c16eaf9862ae17e9d92926a4e49992b07751cad36c2fca392913b0b551d1f11630cf30db17e4988f92b2664e4ab06d98331e4ccaa8f33bc439532be30ca38ae1b622c5493335457cb997a1c6b3a2612505f294bc88910a29c3688d0b12f45a92b15259caa9ce6586a943043a463cc8889b2c22949293109b554bf13118c998ed0a529c498439232f45b4a198617a2a698abe2ac4fc50d552be444928659da738a7841a7e5a453d2d25226270836a861868e8a7ace57c5596e2aa4cc4298916e5b4448ed252164c58c30d620c478b329e32caf1453bd17)
(br 101
(k 6 22 0x5892a6b95f12e24d172c4b145c948ed12e28ce715a252528a717a44d1108ba225a8850d71ce368738b22269c8b32322a4448d1)
(br 136
(br 112
(k 7 18 0x834a51745cad1172742d51f1a4274390d72cc124af08f9c66a89c8f215e2dcd10d707d45c5697a10a474bf12911d2ee13a5b8d213a3c85b892778778a49e636c51951272474568bf2342fc5b8ae986354e70790793bca505697e1ae3c88d0d230c688b21de0d6468ab28e5743cd532f217e2ac970db38c598b6a3e28c6a8779ce30cb9)
(k 9 27 0xae9da1740d23b46b85d2861d9510ea66c4b8da1ce9988b0ef29436c7387310a174919511da3e860ce71392dca894313626e26c529ae25c919861ce1a4af8751e63c83a93d2ac4e42ace716e4986b88f8d74e4bd06b9da2f5170a716e1e41f8ab35248c14e399862bc4d93a06918625c35cab05b8d28b9b624c4d8619c60aebb8a7a2623435d8d0ed0ea174469ce23e5188b9661ae554a7873ada7783b5892ee2cc4d88d1ce4e88f9e60ef2ac5b8a511a42a521ce4cc1567388f1668b84785307929c4a5170558da188458e61de5683d08707f2ac2be5fa6624c23517093114164d507f50c850bf14e91814c8d0e24e9b60733bca513d1161ce6d9865c8a79391162cc4991714a2e42e5370d727217c9b0db2768f8ab0b757c8988f05c9b6779490a11867987997e0a32a257c89a525e96a0a36347389b14a274234e307f48d2907156c0c8ed1841c83a8ee0c24a84e89a07a3e8a48622864dca48919364d436c7f2262cc71845a3e0db2dd4f0e325c6909b15e5245d01a55536c4a91d2ba5a82521e83493a5245198d2ba0c4db16a3b4ef08d0371866d97215a23c4a47515621c4a84a8db2762ac31a9211e1c8b31aa28c4a4a512316a474c68731f41b6308e26b836c9b97e1b64b8a79ae2da48ce708d4d44d44a445a862cc5d0712d439c2f91f28c2cc554db3cc53c53c768a31726d8a496a39c2d4f331a23cef1e4252524d709718caf89b23e0f27988d22638cbd2c44e42ad1d04997e2ac4b83f972284bb8a30fa468234ab4dc2ac76955146539470bf54c26e29c8d1568f84b9aa1e62ba7787996a5dc5c87791e22e2fc9307747c2d497156136918aaa8e5886d86d93a0e62ac8f10a254a989b28e48c4995e11f2bcbd0f330c4a44e4ef0b228ec292326e2ac4a8b5143474475812fa58430d5d2dcd1))
(k 8 22 0x70ae21aa1b655ccca4a5b4b389747c47d4f08929e385371695f416a2dcdb2be2ac7988947451c36d1d2bc474a11251992da8fa6a23a4d44d51f4cc23c8e8e10a9234ed050a3e272928b50f22c447d4f26625c7691923a5e82fc5a95753c5c86115a28c69ca391624cca8b32ce2344b8d51e69483ccd51573844199b25a5cc4b9370ba16d2fd3523a59c5e84a4db11f3842b93912953c54d3f1532bc6a883136474b71465f4769a20709525b8bf0d22b447a764e4af9511725149f8e10ba1c2589710974d45a8a524a554ae8928d27981c2ab8ab14a2b869d572c425c370c58ae238798ee23c5684babe4d467ca79572aa5744b84eca91a2c295116a58c4ed1d2dc2529e89da9e58c959331895149cb1e162475bf03296ecd88e9726d82a4b759cef0a995f2dc47cf31da4648e8bd1562e4c3))))))))
(br 150
(br 137
(k 8 31 0x3844797124a21c8089116a53432415e30e5144e96e5494327a5843498755d293bc3b4b514a4041c25ba3e21c488a2a6a252568a30eea98949c60d11525b96208f4a45a8a51224046497124a4cc688a317138c3b8572fc23e6d8ed1c224c8c9aa252618404db1a23853708f1291621de55c9e87729e22c3284f11ea996e2cc122465532bc345350559b643855d1f2fc61937137354f309eaa60ce949392a266c8086d962354618779a22cc439334ec1de5f80ab324278da28cef2b64d4958b11aa5b84a8b715a2a49c8b114a24cdb0ef24436cb50ab4cc5447716738c808871868e89d8488c9142534688b116a20c7791d26e1dc5f93d36c3bc58aa21a2ae89a9aa4ac57a0e08757ccb11f2a649cfb)
(br 109
(br 193
(k 9 33 0x1272be13c998259cf37e15cd39773bd8b0be14c458630e639c998739172ee29d9731e2c4d18b59334dcb38c324649d0b0a721ca39732020479de1de9d92312350cc09f20e630cc3a9224e9c93d07151c05349c8b96b1ce3bd5f28e24cdba521228087793d30e1de5a89dad611e91803a7245ca389ca6e1de9a8ab9ce4746a8da0a749c7788f20251c1f048abe63c3e92522e30c6888b962146508931cf1de15c61885b1e1c4318d51b423cb713d0708f0ef2dcaf8a190626eab92313745ca39332e64f48082f8a114e2c46493d1265243b4ab9492ce324c38c314d4dc8e9462ae3e96b12311e24cd108f51c8b85748f1de3e4b398b1b448ca39171262c4948872d451c9bac61de93a0eb78779c608742c50c48a0e2020f845a4e12249dc308b6c450c214912028c859d0b09114a61c68a0e5a84389d11e344649311169285a8d52c426e85a8a26e1268390113c29cb38b516222d57079a5223c708fa2ae2d5172665f8af)
(br 128
(k 8 26 0x11e48c8f97132a19cab8f32161ae438f90d730c498a511f12353c798f96ec35c5f0ab1062c45492309e5b86b90b2461565397e17e648919572bc5342dd0b4dc0b114526655d4d16e4a4a8a9e30c535372e217cd7216768dd88547423c4281751f28c998af122d681752913b4dc648bf4f451453d5312959ca699514a14e858910912bc9d9231da4cd5f0a8a9e1520a329e5484d30a4dca88a521c959da0da648389a20e235cb10ee1525f82a4bf47411e519862be538244a951423c50d5f2ae11ca29911ae63c9e8bf0734dd0b15f11e13c2c4a92dd07)
(br 153
(k 6 26 0xd187754c42d5f28a2844a8c3276554a19731aa27459c8f35a7c94d1ae4dcbb94724611e5f87caae53c9e917)
(k 9 27 0x9124e5685aa8e714d88e314726a724d885aa5264498a3e1de5198928a1de39d4d0a8a4e6a8a68e76b415a488e223e618bca4a14e262738b73b43bc2fc5d0738cea18c296e126479910c951c51d17030d472ae14e9a9f250c9e94d0a74a4324ef1ce2dc174b128a8f8a915f48c252589ae32213cb7a3226210a244f9071274588572d42dc6a86318657c6494716249c8b8a70932fcd10c5949366ab8989ae24c439671660b196eab88761caf8c332645c918e60532fc2fc830a517e4f44e9de18c3bc9308f2cc214c30bf45c93923146708a18bf14e28c708870c61ae77861a7a5ac39a6e85853d291da2445f8d115f2864dcb486497e53d511bb1ce354859c928a5aca79ad47c3443b491abac78645852c629458dbb6343455715d2d4344b116b26a48d170d14ac26a368688a7244a791d2464ec1a2d6a8e494244478a708f3445b8b49527683b4912c42b4ab836a3e9484d4b17241222a54d0b73445f8688ce16e5896a1a22745589116223c5fa8a16a286ab89103e26a53847a8a17353c8f92b2ac2d5230b54e43bd1d28457c2dc2dcef122a686714e4749a9c92de39c918a891e2ac63c538ef55c9d8bc87513a4a439cb123a21c61491276d69467c85c9513426248b94d2162864d43bca316a948c797eb08949474f42b47c894952324588d10f92dc1f24396a1de49823aa235c07d1f0c32be58c9195739c1225a8f91aa23c6496b0b11524e41f9a2192929172fc28448cb112a58419d3916a1dc9e96f29e134a891f1ae4747394615f126a78958ce4ecc98630e639c2387717e35c359272ad6724c4a9271562745c85895a4948e8929a21d4a78ef11d214439610ad1a453d471252a40dcd506a9561d45886933245c5492228e475391294f41f45f88591e53c7799217e6ba92838b49712f26c45b8ab1922a4389350a7a9a5449124a30caf))))
(br 179
(k 9 36 0xbf0a515617e8b8da95124a2c4998a332445d9104cd513e454a52162458588ce093956779a211d2fd6108753c53c7705799628ca785192919277877ac25b824cf91a24f4a78592864a4589aa1333bc928772564e4548b51a253c459721aa8f8af91e1262dca141c32ce1011c56aa25145a9f22dc519490a34a43e93728629c4d88b1c26183683693547c939171c24a41265ba9e1292bd3d095514998910d61e42bccb0c325254d571da51ca78930c648c6596910a45c3c8a916209ea28a516a50c4889b3e4938b321c47ca30b74dc2bcb9056a6a2dc709430fa26c489171722a465949252738938b7142539f60853bd310c30e72fc29c8526a3b4c8867156384588af28e1da5b94f24e2d46a88f4642c44a4a49333ecb88a32725445092b26230c4a8b31de4645f9ae0e128626c7692708f2dc8e93315e5cc47cfb0bf15cf908fa32958630bf53c9b88b1de7188388396e254598bf26e30c5396b15654c8f8d71c24ad01039c930be19c6583b9f229cbf0ef2dc4ccd50a70930be3544d86311cd10f921c9387c91e1622fcd70a32ac524b798f1ce4d45b88b48c3bc838e70ee23c8f8779a248c5588724eaf85f8999de54ccd8b730e68c319272ae2ac55ce745c23c6b96630d0b)
(k 9 28 0x41c4995b24e4ec919f24dc8e8570ea3845291920221c7d8e3186354658e70d51961f230c45c8f0579f22a4659ce838998e738445d310e73244d4989ae38c39d191074043b4c19e61ce45c9a8d142c59854841a3e31e1068f894a2e47439d5f1ae5a86b8e31e648c8e91953c53c4f15e5b9622b62164c4a38af17f2b62a4a3a924cd1726a0549f210e58aaa1f44798f41cb994308722e22d3729e306464a19072469384d4999ce8f84d44dca530e19d0b2b645c5148592628624c3e8c91a2838b79071a253c9b9171e6999de1e642cb315323248cd707c9e6808588871ce4dc21d270f9324a39512861913e5191012cc779351aa7197e1522dc349432d64dc9d9472a62a66b8a70fb5744a868ae20ed2ac3eca98ba4ec798870951d445c6912616e6191e1ae5997f1922fc718e723e3bcc49491da63c99aae18c499372d62943b8b11ae21c23cb32461de5f94711f49c11e778a99e62dcc792708355cc59470832ac3853745c45cc30e12627385f996858648859a235c5b8859c21a294885aae28c5c8a92de4e4a79aa0b94a49c84a9622527793b202545071174ad3d))))
(br 156
(br 90
(k 9 37 0x23a5149285fa522241fd653121dca68a723e2bea89b68389b0c60db0c6888cb13614a196439f22a4e70e72842841b65489494253c8f9913e4b711e17211c319230b24c45b95616e798e116620e36cbd02b9512b651c9187d1365b9530c6384478f317e24cd107caa24c49495329e50cad96728e0db50c3b89b15629ca49312b69191f11e5cc6588f9e69387c91123e3b4928768f90ae59c9d97123a494a296d35a1755f0ed1a41727688961c544bd0db38459d5b2667785cc738a11c251c939b624e5f8ed1112f449ca511232c48ca94f427e47d871062544786dabe618708558a92622845e88896e142d293314a30cc89b651c4496713f1c2224b3a466b8538b714a30c688f91362444aca693d2464ecae9651162a23b93f1865250711e0722844897f2622a4348489f2778888f31a24a4bf05392936c7988f60c658949330f957c768ef11e2fc9193d59c444528a313623c6196710e2fc76889122222739aeaa836c36d1f1a232c8e86d9de8893111157c4f58313d1b67388894a1c27685b88f14a4747387f48c448538ab11e344b928e2a4444708d12fc929674dc0ae5e8f90799f25f8ab2a630c6ba0208736c7785196e24c529471122a46596717a30d1913d2ce5348e94723e39c798db17e71828c569862a45594f16e54c9593724e2926b87091647c448518e214e4885b92a1865088f11d4c44f5111722ce51c918f327e54cd11667d8bc9290ef59c4398311949c47c779a723219cb293b10e7988f843a4e344cb8e31de4ecbf12751c445370ef4744dcc309b9b61f2aa8b92ca30c4790128e838cb1373ed13)
(br 60
(br 115
(k 7 29 0x7f1468888711130cc386914a2a20b2889da1ac448568c2514db05f9f2b382b5514946b84ecbf0c92666d91f1ae77830cb922235d910fa1b61f2568ef2565148b0a515e29c519421929e80e2648499861843b8a51ae3545cace2849e9f617e30c234db1423cc77864a7a514b393b4c44ace114527a2845f8db2a415e5c8ef464324bd05ca223e46a86193f2225085097a0ad3e47689b1263543e4a554428d190a138432c7c8a515e36c5e93f2a505)
(k 9 31 0x30c30cb38af324509113eca7061a0e4dc548b31465294f11e3846a8bd1c604695a6589b14a28ca78b91662a47091927e35461814351d073e49e9912522b4a793717230c708d52567d91121c2bea3a3e28e8996b051a0e44c57d674ec1c622cf92fc152709112762f4d714754c778244a70bf4048c8888f9192234338da24e6a8889a251c344b99870ce2a4ae8871422cc41a260d12bc3188324661cae8b3142294538fe14e2fc8f0bf11e3089391f49444c2bd114cc1a28993751423e8893720251828d5141428c708d11523e4ed0ed1521aa458a114e4c44cc48a3249c8f98915a4745e84385697a25423ca14449294735c444768a114e214544a311138ca292924a4cc8c9de1f214247d1130c4045c88f1122543494505c8730ae48c4a9da23c8292210e2fca51ae584294518571161744888f0e23f8ef07687329a48c3b4a30c6809351164948e9890a2116528b92a4294438ad1de3a8184a712221c348a93244a4bd05191e17c488bf17218c549a211e2f4a141cdb0538a75455f3245e88517228c199731da22c509b64f436933444c19231491de28452a6e029d1f1da3bc7188b10e6da224dd271aa2a68c8778af4fc3e453a8e30c11a29447a4e51c26cbf0db21c21c8b1868987784727e294438332664f43bd3730648ca3aee1f231a2843e8ed2be57a0a05791f12a648d149c899f67983e45f8c917a1f4b989b14a1b641a0e464888d528e2265785f9e61da43877866414918b39871aa54c3b9473ec1073ecaf1466185194732c93))
(br 84
(br 162
(k 8 23 0xe723e5241b67097e3cc47cb72562f44788fa4a11f44cd106da52a7931071a764150115f17e5242dd2317a3548f8fb29e5c45754724a4ad370b39894a4ef15313740519089a4e3bc8288f17e4c4809f22ee51c8c8e71de47cd70e72da57d011011349a94710147c9e9370a12e42dce70f919c778bd24a49cdb1f635c604bf08d34448d6141c26aa386a9e65dc8089aa3e4ac3cc47cb736c36d5310517e28e6d9ce23e4dd250b72f43847d8952624043557f17e7c8af8e717e65866cdb2924d42391f26e414439232be1a25f92b17a3ec284e741c3ec809ae1e654c739193bc7f)
(br 54
(k 9 27 0x630f91de354b291f28c9b92319635c738798a71222bc9f8cb41428ce302f4a728c708450e1345011051a428c80a322ce1292b6b38d10ee23cd18f31664ac8f8ab27a51891a0a44ca99f651c518712c24c42ba4a3444dc9f91f1f257c439e64f453c9109129c318ef19635c14e252419b624507050a0e7385f9071ae9189fad60d126a5b85b9c254c2dd3d07c8fe26a829ce16ea788f15e2c214648c7396e344b6a0e20a79893a2647cfb0e74642347c8bd1963cc9ea020652dc8f8649de2f45f8d71ce1de4149593514c7c90110136c3456b2ad9f051c68a0e44ca98f310539c659f62f441cdb2323bc9313515e4ac5e8f91c6246538e71de1466d820ca308711c9d94711d2ac36d5d1364dc28c479222ce7d88e9ae39d070d71a2404950d759441d0513723a4945e93b1c63cc6d8f95c44ac3e8b920238c5989b1263cc779c22028c9da0a71f26d89aa2638449cb72321e67694723a10149d050b71f4344949de4dc3e4e70ef3244048e9370e2284da8892f244c9e8bf0b70a123ab09010bf2ac4497711a2bc4da52202828b903394e2ac5f9921da738898fa11a68a0e20a08312a26ced1ce8391f24c2dc739961891ce2448ea0e29cd7029cc91125546594f26e49d6728e47c4ac6a96e35c798c1a7a16e899312a61ce828d13ed690a48f915e4f46d8ed172738c922620e778f32624644dd010739f28f8d09ae0e724c79864a0a2cca78951a244c8f9f620e1ae39cfb232404718f318d33)
(k 9 29 0x5b94726641c768a392332260c9e92b27ebb90515a2269b8210bf07f47ce308f17e2667c9460cca9883a3a09541c899a22266a8af8bf32c41cd710539c59c838e71ae53c4791f11f44c829f61074a4ef19f4047c9a11125ac41d250d128c67c5310751c1a44894e14767d3710747c5788b36c36c829012fc1466d9ce354534d70e71ae4c4688ef4f439c9199626e414739c624e1465b95510e22c8393720a89824aaf9612924ac689531aecf9f60a7404689371de1a2899250db3b4414c90ed1de4a507091192134ad8891e61f4708ed2628e894871107404f91273544ec4a8a317e4145399625654c8391f3ec29c838fb35c5e47690539d6903b9ce3e480865a0e1f66b9130f947c77a66428489012c21aeb291f2623bc73a3206d8fe3cc19aee2fc8f9651ce54c8e8210a23543ec6923206128d0510723e8983f92b4dc7798710512b20ab491312b6147c8e11051c24c468887122928b49073b429c4fc599491ae3cc7093149482a3a0a75a43e58325654c28ce72467d8bc9251224f4808ca0e14a4584ed14a57c7d8d52d648ca49715b48501a6c5bd0808d23cc7c8c914a14f41c7c94656c49ce307c9b6228cb15f1921467c9ce13b40451a3e1226a86890744c57d530a3464a385e85350114729c19c76a0e6d87d24a4d45297117238436cc91a220a2dd530b732c6a81f4e11f273893a622c2405191074dd690bd1c629c648f311e40419273a0e46489a660e144c8c9de2ee384c8870b1256ca993323e31e9e8bf2e23bca38a526a354739ae24657cc78f32c26448f9551054fca389529e4c451d3d2262e4689533ed5d)))
(br 66
(br 153
(k 6 28 0x22247c889ce38ca19291123244988f24614e809b61b6444e115f18c385530e741c23d4727a4dc444d11362ce8c88392a23a54c444e72fc51d4908d156294a996735c2225347d8d747cb31073bc3bc658fb1664ad13)
(br 162
(k 6 14 0x1011c2a39011a2494769291926d92b12b1aea98898c93bc414e71071de3066888716629c6a8ed2027c841c738ed3e4568b926e4f48f92b16635cfb)
(br 180
(k 8 29 0x118f31cec18391c2648b71262543886911a384769b62228f88923214e80864a7a32c444809ae0a136c9eb5e0d24056d0952fc5b4898f93bc13f1f6c196e41c8f811a50b066d8bf0a13bc41c930b76bc318e10a75b4d10648af2da688f9354614ae8509f2528b696629a1863cc708b31ce949191f65c8708324e1172119af1668288f8a68fb4a482850ca11a2355110db2e454d1316b4f52b0b917124a688ca16647c538ad1ce3546d8569f24c48c864a221de6b88097e1e6508779c21943bcb913120224cd10ef1f491)
(br 198
(k 9 32 0xe119236c3ccb91aa3442fc7793611a29ca12321de6b8648ef39c3bcab0a11923447d92a08290e568d21f639c3ec8724c35ca12acdb1c2525112c251c4888929e1f436cd124a4c42c26da520d6648689f62cc8c86da02222404488ad3e447c779372223cc658c30db344a39191f6898ed0c90af2e4d50509b63e4808711a23bc44c9b19224c448899071ae48c738db2447686517c384568d120e5f85392b08d3e48c86313621c738ab0a21a41c865126244598bf1aa1f256a0a1664c4959472325b4829711f22845692a368708c91f654c404db2940db4451f20e47436d530db51c41c80a46143444ef196222718928bf39c619190c93ec54c809470db41c7d8a54f43bc384db1f64651312528654c4989b17244c7989394e39cc7971256354768e31962fc61a0a0ab3e47395a0c3144449192e2474648bf1de24c950f31de9b87786da02464619ae3f84948392b1da1f55f10750c41d7f27a56cd18a19ce32c4dce30e71f230c798e30fa4051f101286a987090135c36c7692923aa78888d11f277841cd123247c618cb1ae29c719371deb383a8ef2cc246252939f24dca494f27a186958b323e35cfb05b9e6898648b32fca3)
(k 9 28 0x1b630ca10f9164a98c38cb57c3188f92a52423c8f9530e736cc90d72ccb686b9de08d29cd10d153c404738d13540e46494a1b62dc778e223e54c6a8e31ae3bc53a5608329cb90b32fc0e728c778d12e44a9011f21262ac890a21465f8b701a4e10a22fcad0e43bc0a6aa94d36c8e93d166344b68384b71fca107783913d29c59a2222c7685ca0a41c7d86d9f2142808712342aa508b31ae2fca696d0fb3847686923216441476a024f4458b929436c36d2b2e220e8294d0fa3b45b89527a24a478b3116344444ef2262fcc92a63f89315638c7993f07f30c6a96b29a3b4438d12da107494618ed222404719b62a61791314327649c8991e2bc23d370fb4f42a66893d2025ac3e97e20e6b88b60d9f029cd1254309313424a4438710d2384468ca1b621c4a8b31ce3bc3e89317e1da2e46490724a404528308db3e44946d8b214e6a8539421de3e82ccc93ec5b4414ad27a2843087d25441c354d70f939c598a11721dc8f9495359f0f31de24c6d8a334491)))))
(br 162
(k 6 22 0x2023843e92526226c5087111e1aa7c8b32562f439cf31a226a64883a9e32c29c6b9351962e45ea321674051f0f93bc4dc1f5270db41c658e344c414648439ce35cfb)
(br 174
(k 8 25 0x7c87ca0e918e12e24448f9772d21f6a39652d63bca981a4cb24e9d8919c62a62fc8294727e2f44f4ef26e798354a716935c9a853a0a2a68c87108b23c22d37127222e1882a8e26e79853a3e126778568c9142246538b941c23cd10a794e35c8f8ef232519b60a89aa28c6587d14a888e13223ec8287c9e620e5e8444db464e74447c893a0e4dc5c879907146738cb2864c42b5010a19b653d2b0e72f436cd70d71ce7088386b9b629c9592a1e65989391147c41c7d0e3256928478f33444f4839de1b611136ce746432235488971262384f926e47ca48d72a64f4598d13ed8d11f2ee354829070bf39c39c658d513653c799f21053e4808e325632ca78d711f2549e8bf20e1dc688b30ae26ca70cb20e498ef4cc36c3bc50a0e294438d506626c6586d9c611e79882a6e3ed13)
(br 198
(k 9 30 0x59c8f92b664b095319939cda8c914732c3e54910735c3e86510123e2fc9291d1f226c3e8cb1ce6a9712621b622ce110138c36cb90a492b07135ca991a134a38cb1c6012738234413e4bc8569da2943ea221b61ce5ea321c641453cf32cc1114f48d17e3843287d12a464ef0db1274045c86aa9232436d071361ce5e85f9e617a6589385fa2226c709051aa494f90538fe2f48f0f32cc222478bd1362b43287d12a778829011722b51909436c738bf14e3bc445190fa518474db14623a094ef2a6354b88e127a3ccd10a195123e9d94d1aa2bcc19472a628e9393720a4440948c8ef3cd1303846484a544a99f2524a78b927a23c5989595e44c384d71a27d8648648ad0ab2fc8389994220268847a921942bcb91661ae519b603b41ccb0f91b62cc2b87717e498568af0872f4319c60d50e223c5e8bf2924f4af1462e4689373cc1723248e9b64146a8cb1c641c7d888a5626c8c8799a253841d3b1e65b423a6da224949e8a32327788e95520a3449196728e2228985ea023ec49aa60bf444838a324a142718d520a194524b91f6738aa08d1c28f86da4e15a838689462267986899623a7d8888649f27388e971232c8859d371ce828a39051f6a98889ae1073246b9372d639c8c9111462b4ef0ef26c1b67994f1073bc4987d24a3ec6886da26202388ad2842fc77919222595490090a99b6888512e41f2af8e31961f49294f116344779013223ec8990724e1b682a56153444a48d729e32c939072024947d88e9a29e847482a4e47c5f8ef1462845687126235c48d01136464950e31e62b48f8ef2cc2324ccdb20a38c4dcf30fa21c36ced19628c6a8829ce47cbd09590e44c17e708ef232344279070e2234db0ef28e4982aca73ec3e4cb0ed14929c3e9e61de3e43e50717a3ece761c6d)
(br 54
(k 9 30 0x1d4769b63bc3248717a15a4f49a9232bc36d050ed292798539272be23c9d8f932259d4f0fa49468853a3e1928c87114f44c444828d535c35c649f615a2ac9190527e2fc6b89b15e3ed0707690e2fc9312726a3b4a18539011da798829c63bc8c856a0e4dc354fb0e34444d45fa3e0e2444509ae1943ecb95a41b63cd271de3445c893a261e65989b0a748c2ac7112635c1c647ca729e35c459231263bcad1f61ae36d0770c27a2f5071c670ccb0ed23e3449287d23244c658fb1c22ac6b8ef1262f448c4787d1263ec778bf1ae839460d529ca994728628c5f967111414444ef17a1f4708708ef1aa2e5250c90e28c87c8a33ece7093a0a192838e11ce1da779252621928c8cb1ae2e51f0ee21cc18d715f39ca493f126254918331f22346587d1f688856a022ce32c17d5320e3bca18934ac2acd110517e5989195323e5946b9474f42f23ecab44c234838fb2321f4688e71c23bc48c798e72fc6b9461a23bc5c8ad26c1e62b67784a35c8e83b11a50c198e70fa14e319231721dc499421de444659130ed1f2839251e638c6887c90539c6a97a1b62d67391f27a4dc778710db404d1888a9e1ce7992513744c1265e8a11f448d070f320e7688f9f61de688cb2bd9f0519b615c36c5e8b317e6b8e312641c658ef0a305f23e6d8af1f632c5f9ce23e3bcf310734533)
(k 9 29 0x739331462f2d695b0fa3b43b4952aa47c4cd670c932c2b5910f9494266888a324a5c8e10738af3e4fb0e14f4598b397a1ce4d45f8ad32259c4495524a4c47d9ae146688658ed2228089b88897e7186d8e11f23242f4a313d23c999de2da8c85188f17239d050a127a3b4438b91aa344929471f260c7d9051ce798688a31aa4cc658779c63cc9b8fb44c349b65cc268750fa554c896724a2a26487ca0a20a7191f29e20a708658d53ec508829121f6ad86aa7a17a4145f9790d229d010e7464444838fb1da39cb906da0e688938839192aa6da262b62cc7091f1c63b44ed010ad3e43cc9511e2ce5086aa0a1b65e93d0f327636cd10d11944ec839052e56910712a36c3286311a1d46487717a29e438930d71ce7d9460a795a6d8839da24647ce3126222778cb1e615e35ca111139c5e4b90a732457d6b16d26a5e5190809dab38659a21e63e883a4a12a2ccfb0d720241c8e8ef1f239c344bf0d54943251928c41c9b9472aa4d48c8fb24a8985e8839b638c738f317e4050567dd5)))))))))
(br 162
(br 90
(k 8 25 0x524b116b1262e25b95224453a622243bc6b86910a244c486d9c28c8a49071e64fc6590e0a93853d13d5941a45897e858a11720e713a2849e89b11e708b71ae41c9585085b9071c6548cb2e25443897a1c26185e9561b639c5f88f09332c7086b8712a4524a9a464645b8631c63ccb128e9484889488711e4fc958cb0e2174b144c0b741c428e112e29c478711e6949a20644a928507262769610bf0e321639c59d071e65895124a534448b314e14c509a11e6175291c2244b89b66743444389121417e312a88f30b13452944c2f56103bd0b13a55c318b72e62ac918c324e38c7396236d310b716141c7391727e4c45f8821de45c429612e630c5f8429ce4a8a68f31c21e63c8350932c448879a4a14e5348518632d193e445c595612be42ce28c32f254c659311f22ca8c85891967456a02292494152948bd1253e4b0ace126509130bd47c988b91a2254fb)
(br 84
(br 125
(k 7 17 0x948d7384658c90e12e22dcf914749438494a7a2b423c929421224a82ce43a5235c5c88f1c40d738465aceb085b9a212a98a7a494448731562526a8a71664cc5c8911a241c7989547c59c21ce11da2e4648770e123c508911a25247996153c4a44688726e58513)
(k 9 35 0x9991f1892fc5081c26597924e5345696b4c4798709de17e478479b647c2fd4f13127a49d250770e72c45fa3216223236ce741439c8742c0e12fc77a925c84fc779271ce5fa5223e3bc648ab24639c798cb14221c3e94720a384414772dc1aa4894710a2dc508b9252538a39da2621ce2146a9c22243e8499621ce6592310b4d410c77a520c9384f314f27e32c2292310e57c3f8f31c25b8b3ab63b44c4a70219c2494b90e738ca3a2e1aa3cc5b9a21de24e2dc478ae49c2889d11624c689de51c2dce313619c2dcb117e2244685b86911a79879b3617ab29334a447d0510e1da6a8910ef4fc53d3719689836d311c22469293b10b5343188712656ca394922e2169a8b291707248c4e9271265345e8db3cc768e31a22dd6114f1c2246949832ce39c778bf0d523418c708ee0b14a4b708d584494ab11951c4dced12a4d4d70588b70e2234358870da29c48d3d077ae621c7389327a5588b96750c2c5630e72fc39d470d74cc36c42b421da2b5050a79b6898778a71da16e6a97717e688828d71ce2fccb4a44896141c0e12fc4a9612625343388b45c2c5190c93bc5385f8d217e55847a4e196838494cb2dc7682fd1720e43848cb114f3bcbd10a35429c42ca116223c5f9a11c6594b89292621565351907921451cf31222626a8769ce384999b61b61de9488f2324fc494f312721c21c891261daa39350db24a2fcae96126a5544395b41cb2877a6632d131332be5c4539171c22fd053e43243424284395a5c43253d2626d8829a13cc0a8390db18c584b70539b6948f92fa0da414949c51f27682ddc52c26885696149c54c7c927216112829561e63b48f90b1c4292b09ae2fa35c7696210536c8b93108d4a49582b9a21a4384c91f208336caf8f31da8593312238d4d0ab08e2c43894f2c20ae1a44d8890fa4145392727a42c5888d266948d117e8386b8e320e29c8995f0572fccb07f16e21c798ab24d01))
(br 78
(k 9 32 0x11f404a49270a739c8c96124a1c442cf912526c36cf312944c3f26e0354595613e4389011269f91711a2ac3e4b10fc91a0e10545c8f87ca3227e89898a02718fb0989291173843f2326b841cdb05890122e1dcdb28e48c47ce12562e48c8f30fc7da9e0c34fc10a7c98332248c489ce1dc9e9270e73849b87ca324c4898829c647c859010f93cc3cd4f12b35c5f4049995130a5c49e8e114735c3889124a2c41166da921f2494592a61c23e47710525435d311261052026d8951312c4489251f28b92710147c1863c8a129c1b6948e12e416e6d92522649ce31173ec8c91e10107723c58a2e4648993513f2542f99619623e538a79ae598838584db24a4c49a8f945c658fb10747cd115112922c5999112a44c6d935196214b093d08f0b142c53a620e28089490124a1b4498a726a1684f50122641c659a21ae32c94a3209120258859a521567c8470f3136688948f91c44041e4f90714a4b291a0873e4a70b11668c9aa16245c3e501252215052fc2ee6880c2929b61e69a9173e441c950ad2c44a4b70b74f436d3110b3844d4d70bf464ef)
(br 72
(k 9 31 0x589511561ce3bc8f8850e22f4c90ef07797a588cb19222cc883bace6a91f0f23cc428ef39c1e4ad0b396232cb30bf29d3114921d0b1c60e71de4dc9391f10e41d0b15f29ca393b29a584649351de41d0b2c25947683927638ca394d14e8b8ab1e6214db1172842c8891721de0a391e634bea4a3b4558950e28b96733a5349a8799aa22e2c4cb05897e7384a90a11e8389a9722840c6989b67c832d0723e688384325312464dc9f91f1492fd0b2a24cc38883996015cef3246da162f4659162625382628b85114e5749f88511a24c438db42c589da151324d52ca284a38e31723453d00e65f95a23cdb1922ac9a95f28e49ca88a494e1c2858bd1422e45888b9433e43550709b97e7986aa3e1aa73a0a0db3e44d4ef16223c9b91f27a38c56961196898495491332463cc9a9f22fe708828c939c8f864a6253c899f611209b9c2858891f625483a926b82c455953276224b69512c26a4cc839039414db08f5f4938355173cc2fcb30d53e44154d23e24ebc8589ae20a708ed10528420a709a227a65a0206da6a588871ce29c5c8c931210b3245cac232c324f90f922618c710ad5342c5250e720a32cbd07390b3245385591e3e88288714e1c4d70a740519)
(k 8 29 0x3e418c48c26c508c6af8ad11e5248097f0d51c25591f0e11a50509f9f24045d1da0ba4047688f2e21f48f9426d8cb0a21c46a8d11c245c34a520f941c8f9372328983448924c598708791053448d0f91a27787080ae0ec3196e234db2867c87915619c7d87d22e5248c8694949882ad0534239c3494f23e30c7792511a4c4769294f40d24697e2c22ac538b32a21843890e0f954417e459c21c23b8ef0c62c24687ca4a44c3893d08d1266886d8d12cc45c47cbf2ac3e4a12e455c3f8471c248c2f9131571173bc3bc830ef1b43bd0b0fe5b89390e226a78cb025ce310648c9baae21c3ccd123c1fc4388f2e43447797e47c7d87d9ce1de498708721f24f48092922e30c989051f6558809b605caae8b8f923e44c184ef24632c7d9052cc404899051c221c6d8fb19639d2b0e70a99de254545052dc6d87d9563842dd01284c9)))))
(br 168
(br 90
(k 9 35 0x1720a61ce17e798d71963c8c314938410e70b0a122598aea26294558710289b63b4558b31865c86d8779723697112a0872442497a11e2e46194288885a4a17a7d85c8b21791263c85926e5c48f8bd3441244745e98912a29cb28f22ac4dd3b1da295310e11ae3b45e8c34045b82dc6310e35c9b91f18639c7d8b914a44832c2c4db345071250b28b136d110db34443873a562fc798e316d057344c28a10b21b476a0e1112aa47cdb1a25c8518d117e7084fcb10b7344fb11117e59830d4713b47d134a42764fcb287128659c4596d23e2fc4392924a524b885188f2da47ca18c310e51c798339ae858b70ef254718cb11310e9596217e30cb912b405192aa838950ca244539712b654cae8b322647ca3856ada3444a54d1562f4b993b11e2527988399638c1b69d8e71562dcb99de27603fa3e57d11594ae9710ef534658e31655244450b2da1de39d7d32241d3f0838a5126222738ef36c51893a9232c41d911562cc71a5622247c539131de99841d2923e44c9592714e4fcfb065a1624c718c332e55c344b723e25273a6208515666c598b915a644a786d0f223d2913a54c858a714747cb68bf2ba3bd670f34041624ac618ab1c63ccaf883a4e2527d87db1e28ea78fe29241c5e9672be7790103fa568989397e24e598a18aaa0e51c4395f24e28c658c31ce2ac70a76226999314742c4a38ae9e64a45688f29a0eb92e779261272fc5eaca0ce404ab16e1b66184285ba9a718cb464f9)
(br 78
(br 81
(k 7 17 0x41c8917c7388391e7c9371114042e54f1112846b823cdb2c423cb30b111229c9e853972444899193bc6585c97e0be14e5f8871422c48c92516641c658809ae1b65c88f24423c3b4898f90c6778e738420e499132762342acbf1aa404538cb1863ecd1)
(br 153
(k 6 22 0xf92be5a482a3e53ca490b28e889310b10a5414a78910ee42d1909ea22958524db4dc2bce111140442cb30809b66b851cdb15f47d130e732c3548f9f61ce8389485fa0e688428ad20e294ad8e72a64f4a493123235cef)
(k 9 31 0xd5104858b94a4889790c33e43b5911f61aea489527a1c282888a024dc4dc7da621f28c88085f9a23284a44443908995e9a93120246439c8b0b11a29281c9124f42bc6d9c220e328cb60ca78a39195b41f29a93d2024447393729e4c48c96e1c26b8b691147c2fcb3079107344449012322fc5c93d29c44c57cfb1ae32c738a528e53c9b8e129214a51d3f2324c4808aa86da6a8893d4ac2fc53cb114a444ef094b064f43e9012224948f8bf2322cd0513516526a234db0e23543c8bf0793e43e4689f61c28884a4d149422694ae226a4a870a921f28289aa7a292989191194046d5a41e456cad2c24f4598711aa1f24a87c97e35c778ab19611a689310794645b84d4f9202254778d107d36c9e9121071ae38c7997326e9a9110d15544a54f1552fc53d6d165284bc8595112e4658469292243e4e116527e2fcb993730a5e4aa94f44c0be7c8b3172524888d13ec34488a7a1a2808688f94c43e43e567464384808b12224f4c29192f232c7da0a2481aa3a8b1196689372f26842c8b92322244684b12921c5b8a52ca6147d93120a5c5251671de2e4b9b3a524888ed15e6d9371561dc2c4bf1c22568987cb0a104594aa8412564dc9a9495c42c4bca0a1f239c828ef46422c890a48b73e46d92b0f94d4950b31f27d8255114f43bc2e4db4943cd3108940420a948e11725088c8ce8f92e46b8cb16450c9d9351aa224b895328e3849e8479471c28588d1e63ec659012626886eab8568d515e2021b6888a11725386d9da3846893d13523e17e1aa7c94e798cb1ae1ae7d83c8951f2738a48f911282868a4a1ce415190bf15a5982fcad232494768b91c21dc2b4b11ae24cef06aa6a29c3bcd115e2ce738fb20a35c6592541c21c3bcdb23c91)))
(br 174
(k 8 25 0x1a25f8b117a2cc0fa4b86494e49442d1924e2329b9de17e6a8539961a23e5070f31a2a3879907256438798ef38c41429cbf24ea987784397a4d4d709892527a5dd832be47ca789ab2251c9b96720a17e688859261de8990110b41c5952b0a726e41cd89aa558a395f23e41cfb13f10b4c45c885a8e4ac9d98914312b4fc7993b0e6888798ad4d423d4d1352864dca7931354384851012624d53d13526268835c7d14e4c4858d52022245c89d9f2344a303a9a2839b60cb2a68c865a1628e92858a6a2143550520e20a8886a8bf28ce710b2c53f36cc896735c2c4bf1964d42fc930e73845c92b16647c2ee64a0a1927d86d9c644c808649a22164c48c8b93bc345070a71ce1964990b2ce51c839053e41f6538e72fa4dc9e873b222f4f304f03889e5f8ed25642c36c9a92a3ec6890705735c53cbd2ad33)
(br 54
(k 9 32 0x1e614c8d08e4cc8094e1cc4186d92e11aad8e10b90ae5986d9da1e677842a0e1c48c8798f920217e838971da444174510fa20a47cd52ac2349b11320a7d86a83e8e24a82fcf31660e26d8e11de5186d9c60e6658584c2877a222ee54c77a7a649250752e48391e06da226a93517e384768f923241c7d99124a414e704785d262414a705112c808fb12e568384bf26a39c354479da4f4648738e30f94648090b20e32c4a94e23e3549f8e711679828d3527e1e6579f60c929cb30e1494870739071dea19010760fa5594215e1b6538579c62b4929010d53ec8288e8e741c4dcf31461b64c47d84f53c0e74d492931202b392732c3ecb30db1f66885594f4f42acef18c2ac20e688b30f24442991f36c7984d8ee22c438779da0f936c88a8e17e658579110ee7d87c9ce12e508b6a324982c8ad35c0e288889262494a187d23a4ec50901216464418771ae06da86478ea12c3189310e26c23d05101222414439331f642c414d724a174ab0d71cc184778d72b421c478db38c738cb0ef11e5186b8e7354bd)
(br 66
(k 7 21 0x2264448390511139cf91ae4645f853a9214e184b92622669e87c971354104a78d519218caa85d322c28a10c93ec36c21cad1424a836cf92921b65c8ef1c215a768b211d2ac508fa10b1f69e94d1da404448f928e18c708cb20e3bcd10d10b92fc294ef0fa2ad25)
(br 198
(k 8 27 0x1371494cd1126240436ca312738c8286d90523228ca79f21ce6589b9e61961966b96615a35c598e31ce644b392b29e1943e83ea324c44aa3e0ae39caf87ca3e5e88c8f927a5348f10b4941f4234f317a32cd149c739670db4ec479793222665f8e10ed4044653106d9ce8587ca921da3e88c8f929c29d3d0b88d536c9e85fa929b85e8591126b88c9011193e54f0d534439c448afa164051d15320a9287a1e629e5f9531a247492a261312f47387314932c2f4d511f2cc9b8d129e35cfb12515309342cf31724645889295a0e27c81ea22216494889ce0ea479de0b15345c8a1192624aa8e127a53c42d1d0f940442c21cf91de4045f88d1c2554a795a23a828cb1aa232475490cb20a8885e93123a2e4599f62222545c94e1922cd250db1de5246493128e5f4658fb26e688aa0db624649a11ae3bc738b130a1647c8a4a4a2b507)
(br 42
(k 9 27 0xc913f18536c73a6a584568b10f9554a497d10b0fb3e53102ea6a584e11894148089a91f2aa8888887da6a3b4839131c24053713505d29e88838a0e1da5188f262778888b20752be6888d1623b4a788f15a524b90d50ef0c63ecab0b252473a4a4644647c97d1da3ec999071a240459ce75b4344588b94f42c48890526a1c4448a11aa384d70d707d36c4385912a2f47c8930ef34453c234a710638c1c4d116314655883a6e1191926d90e44c5e85387d1a23248c9de1569288898327a14e8297322612e5f858a4a464344929314dcf30952922245892526a6b84588724db10a31266582bcc912e32c689531aa35c839f651c5d2924649e92b2624049b91320e20e6886d8d11aa7c8569c21a247c459273cc18c7199614f22c930d14941b653c8b1a241c9e9372164c49295624e41cfb0a112a2ccd708b1f6344648f92f42fc5592528629c648459e624cef5a44c47987112a3bc5c8bf1b61f28c879a1641c4151d222276c187db861de928cb39c3cc56856a0e51cb3808a4e34e3886510735424ccb16739c46498b221b6538588cb2026b89a9721f24c4a18871ae39ca314d4142166ba7a222709da1aa1a2324f30d53e4355490b2464088799c629eb086514f2e41e4298591ce4147c9c20d52ac890d541c0ef22cf31f62549a86aa4e39c6b92520e5886d8bd6442fc4a8a11a220c588bd1ae5184a8db0bd3b4558bf22629c9295a17e35c2f4db23c2545e996222384769191192cc4d5610bd4044f5790e729e47c5f9073e42cd250ca43aae0f31ce7d87d2da2da768cb27615e8e90b22653c9e86a8c91968388ea621da8089a97220a3cc73a3223a5548293d16628c6b8f31965f822cbf17a2026b90723c2cd250f91162ac3b53520e2249b8b927a524988daa4a464ef0d51963ec3b8b31422925c919202254a705f93d28eda95f20a674aa8fb1965f4d167dd5)
(k 8 32 0xd11f2648ea38c7d84d024a5f8ba64a92224738ed2861f4288930ef2f4224a51422c426e928cb1f25b4e10891a2328b28893124786d8f31f60ba7c9aa1951b62bc5e9924ecbc91d2aa3bca4a6211d3e5011312b42c438a3220e1a24d50b30a23aa49530823ec80ac22664d42fd3715347c4ccf91ce32c3e5830ef3b43b5792d62f26a95511320a7da221c22aa7c8d5262404829852322b4a49612da495910bf23a444d49791f653c658e32d25242ce5fa16192779073225542fc289331da284898fb0c641c43a6e4c480a7a2226b82b8ad11939c929311421c4688f90ca2c83bd1111f20e2fcb69f20c4354d10e72b45951924a164b9))))))))
(br 174
(br 90
(k 9 34 0x3ec439f20c31254f4958b315aa48f90a9584779c21ce5f8930a12944a85250b17a6d871077a4a25c738bf1b61a44f59116e1b6ce8493321c4b103bc6ba4a39d0b0b73ec6589297ebc85e9da312aa85845f99114a36c388a127a5e454a4a5547914915624cd142cbc92712e59c2493b2ae4ac7195b2ca3b43bc7383fa4a1e4248ad2c2214ab85f3e49f8b3a6e1628f82c4bd0ef39c4793f0d2124b08ad10a5e4959c21ce6188594e2162dc5293b14256c8f8ed0f228cd714d1ac1de5b8ed1b62b42c53f45c14a7c8e72fc2c50103896e2f47d92a0a9534b08851c2524919332b62fcd11614f5311172e45cc5b8ef17a3ec8f89296224ac48b99724dc28955186344498ed44c42c3454712548c294ab1861148b8e72ca24c288ed41c1831e479af22c4a686d15632c61848a2e12217e5c858aae6244b9b61864a84394e2b621c61891a2e4ec1dd3302929ca39010852e41a53d0da14e3bc4986111436ca38ab12630c2293d2024a843966a481195717e4f4d113d1492fa6d8ef4ac3bc2441e4d72c4bd0bf1b61ae588aa986292be8fb23e0923ccc48a3216384aa86d39c256a49de1911e4a10e45b849cef1564ecb99012b648c7993328e16e23c8f8bf55c8b83c94d35e2144d94739c5288f98613150c478f310e54cb097316648c5f90129e47d990f31ce4885294e29253cad9472464cc6188723e2dc20d312f423c8b99616257cfb3e44ec999892ca21c348c31963ecaa94712747c51cbf44d110b8a4a1b63189180c5252dc528db1de35cb115a1a489851126554388b922410b1566d9ae55c42c9711e1ae0b74c4db14659c4c52b3127786da6e56c35d3310b29c384bf16b5242c48914f2669282ce6ba162da9ba461b6a389b9e6093a7e51d4d1e64cc9b89344c36cb90b716228cc491310a53444d2524623c5e8f31614cc619f24043e4cb029c633e48994738d19)
(br 78
(br 153
(k 7 19 0x414e738c2a45f23e41c404cb23234447cd70d753c17c8f8d7166464528db29e2a4a722611723e38a6a2cd1120e26a829613521b645d010b31649282ccb14642c4a9131222528b9135344bf1010bf444929191663ec688f914e41c8f09d9f2384688d722e41cef)
(br 171
(k 9 27 0xd547c26a68a0e45cdb1ce17c5243492a2245483697211139cb11ae034962b486d9f2224b715f44c1f29887d1963cc929612e234436d131ae41c9a97e0b126a8890e1253e4429552d21046a85117e524588cb1121849ea0a16e4444453113f4d422eb091126a4c4558da13725d4f0f32cc6886d9f2708449612a64c4124a91913e41a5231314447691f2f2216624af8cb20ea49a12e25f50102c9f21f2989111114f4d489eb12224a510b06d39c899311622cc79a321112fa6d8ed10b0db3e53520e294b88bb8b122e26c9b96714a9888897e4646b9de0bf3543e4b11313cc708ef05f95a584838ef36c899050d114e2986da7a1563884d8e123c404d715b20251c719051e644c768714641c4a50bf1ce659222169d93518656c9191725626c858e72868889a9f651c50c2453527626c958954142c9371052be8c87ca021f21f29a901232b389da2613b4c48b8e72164dc618e324650ca39133525e468aaa18642c438ab16e35480a7a2ce4648091208f1de348831a22245c8f922621c739c222230c928f91aa2ac5f877a6253d490dc47c779250ae41c5b8590c31de1c66a9f2464738bf0c34ac29cb312a344a3)
(k 9 31 0x3f11f5e53f20e20a7c8f30ad2927787108723c4445946a88f5249284920e22247cf90821de23c2c84916e3586d90e262808929122542dc88a2627a82b1a15a1f26a93d11235c388cb11e1b823c489791ce41c3e5252be44c9b8b11010a54c47c887222125270f947c2448913d4158d0710a73546b89319621c4786e1f29ab862224d4619722a441439c9146435446457c4fd193e4389470f945c42d272c24f426c39d0b0733bc3891938651c36d274444f51312541c28e7c97927a44cd10f90d5222a491926e34501149232829221aa2487988726a5c8d88cb2945497e26a47c558ed36cd1342224348a51623eca396522e6bc29ca12aa4f4b88e10249de3ec958a717e6bc128374c460c858a71f28087c96517e1f47d94f11e4946193723e5541b95335e0e51307d8d720e32c38a6a344529171aa29c589531da6144d92b2aa5256d0ef15621c2acdb18345c5aca728e1b6a78988be3ec23c77a3e22ea485244923e3e4538a139c2c88b93f28639ca38f96bc3bc3706d5b44c4538e328e47c388ef14a5fa2211f444306888bf216a49611f22ca9288086e1c25ca0a1ce35c858bf1de17e7c8951524c4808b146407d36c898e31e62247d84443f45c6883494e3e4d51c224e8c82111139c385610f90692fc6b893a2e568528db1f22e47d8d11c44d4a7a0e0a61c4769de1de49c7091e1134448093d0f33e4828d114a8f845cf31ce21c509611722c46589aa625249e88f4949106d9f22e4494589220ce4c4d1112464658852022029e86d19569039d53091354f929e3b4448b10c64f49b8e1055a3e2dc0ce3a9de4dc708631ae41cdb13d2628085c8889de9588092a26a1867ca3214e18cb30f920e18c5892b1f63b4618a7344a3)))
(br 153
(k 7 22 0x808ef1ce2b4429551c245c11eb0a7a354a68d52c5831de1de2ccdb1924050b0852fc3553d0e7594718779e61628c8d14c48f8299f2202838af92317e32c718f326e4f49a93f23e41d250b126239cfb11917e8988c9071f28282c2648f91a4738d510a344a7)
(br 171
(k 8 34 0xdb2dc648915947c8e12a651c769732be4dc738f31562942161847c92329e3cc779923b5610fa1ce4f4fb1356043b59d0872b46a8b48bf35a41c9ea4a1252ca859231ce684c48ed1e6555790afa4a28c6d92b2aab88769651f65e4778f32aa384b915f20e4ed130719072a642c55889172104288a12462447d8e12f2c4864a4a24ab88d51e639d050a39c2654c49055241b64d4f91de39c6b8ed202a68b88738ef2f4c08bf2261ce658a716735cb0844cb71f280a3212515c9a9a2191306404b111736c3c89297e1f25387d9ae28c5587d9354f48f8ef0b146531)
(k 9 30 0x11f1ce32c95a323ec24c73a622327793d10b38439c8ca0a262a4885a9e23c48cd71371c28987ca0e23235d0108096e0f9184871de538988a70659ce8c81c51921c479250ed14a4c4d71171da8089a94941c89880a7a3627084f5313bc910610fa07d2ac5292221c8c89506910e3683889251c9e90110a2b4bf06a9463ec898a717e41c809a26b8711c24dca393522627a5f8e31f6594a98f315a2dc08f624b0a7a2c265907414b28b12261843e8ed1a4a9880a162026b8fb1e6674568922e449c388f31263ec839a239c8f8d513f0b7324af88f14e5f4b885b9a22f4584e123e2145f8ce8bd404404ad1269886ba4a0a71b48b8e720a5c4708b12027c87c9313bc3e54d080a6e5249392b302494b893112639c58a3209b8d2534a49b6294588cb1262f46a8fb0ed41c524c90f34c415a8c8c920a7388c9313bc2c4a686d885464769ae3444d4e124414aa18588d720a47c73a3241cb085e8fa284aa85b8ae0fa9886311940420a53a7a16e688931051924954910b3845849a9da26a7d9460e14c4649251f251c8c8632e624c55826a5fa2e7982693139c2dccb2561f24d4e309b27a524a38cb25647c73a0a1e636d1306b89b4c47c94904d39cfb0fb13d35ca391f1c636c8f06304d21ca705b8ab28e4648f97a3e482873ada202958989f616e3ecaf9492dab381c97e2da898114a51262fc6518923c142348bd29c6711929240489a6e1f242c4f5313bc4f41c53541c525851fd69)))))
(br 78
(k 8 29 0x45d5311e2bc538830c624c439652e26d8e711a15344c9e9890fb0942b86312623442917384528950928da1c4709f21c244cd50949c265821c6114a5f82fd291f66883881e6458831c49286509621c00a928d15e52912a1dc469620923b41628986314a21c539b61b67994711732c0d5a10692b4428d50715c4128d155458483a921da11c558a196e2c4af9371a22fc658369e6214129492e23e4528ad4044049a97d0c6594a48931625c5190491e635445c389951562145689314a80a622523b4709351aa26c598770be2ac1b414c3f0be26a768b335c6885b99608720c7786916e5382c48f196214bf08f16e12893058892798948e139d0b10112522c768e71f6354129711c229c9aa0a08536caa9072265946a94927a2ca988559f641456820d0b1563cca4a4a1de3ec798bf11a688778e70968c85790718c36ca70a395e1967390723215e6a9260a736c9a8e73e533)
(br 54
(k 9 30 0x474bc8c29891f63b45b828d614d4e11a2674414ad17236c4d5130c9554b29250ef1e614685864a2639c2dc518538bd1a214c23c5e9da3cc1a8a32843ccc91ce6d89b11d1564290512522444c418d70d638c738890f24148d1251f644d65041cdb1a45e95a27a28c4696526a51c2dc8f27e2bc2352721647c568d71ce70849d13216594568a70d239c4d97e14235c3450b5c41a25b9aa11d216b08a727624ca38c91561467d8e32563cc385131ce2b43ecd520a5c4874a41614f4a98e73ec2f4ef1c63cc41c41c8709618c2f8530ce5945b8af36c26c7d9ae1ce4486d9aa2fc585130932a66148996d24a2fc4d8893447105b94242c938c910e474732c624c9591f28651c6493341c28ce714e5b42266d8a7594284fb0712443bc8397a129594da9ad2f2184389a128e4743c8859255847d96d1292f54f1aa23a42d7119625236c859c21aa584950db14e244bf021d674a44aa2e24a829f20bd1c4768b29220b4318d51ce51c3b47c87cac29a96d126414245494644f4584bf1e639c9a98917a5943892514f35428cb70c92ac39c4192616e6b81a4b71292f44693d0e222e499b62be39c359f69883e517216117624989730c64dc938e121635d3b2865e4898e31554cc2522489115a1c43e9612662ce2fc6b87d1462586d99244d4f1a22c22144dd173b408e6da0e10a625050c9262a485ea3211f2b4bb9890ae234b09171c24aca19331a2b68998234db08e3245e86326e8b8bb8b093745c6709628c17e5c49b9b612d3b2ca17a3886d8a310685a7a2a61b627a6b90726e584c292b53c8c879a9255829e2ad072a6464db24c324578a732d01)
(br 66
(k 9 31 0x11e76a52474db256192718399de39c1cc6497e06969ca70451cc329b638c779811ce44c268e23ec325250ab1421c5911722022fd1908e91927a5f4db1da3bc739811f65349280914220855a921da2341c9491ce3ec928bf35c29a4749394322e809251de39c7d9473e432485a623540e6649a21171a242cb726e35c6a8bf1ce6587d9131b621c8c88b20a1341c9791da3e4a51172261daa68e721635ca191f1f61349b94920a344989c21da494498fb1aa4f47c82999211a6888c8d1202658648fa3849113d1291cc2ae2852909ea2e80849a861942345328e6d8809372fc474b8a9224e6b8d511d4144043b591292538cb1291de2021148d34434476868a4a48894891142344fb1171f644c45d49384494538c2a028c8708954c47f0558d5124988989923b47089310e35c718f304929a35cb68ed1a2234499310692529e8c91962950106da52928948d13ec3c8599612aa404b89372564fc6a8fb1a24949ea2603988f2dc298a71562346a8d136c778fb19627a6b855a4a1de32c718f32563ecc9094a023849297e2c251cb693727a1c68b8d71e62cc3b8b8a4a2e47d8910525288092a192988fe0824741c457c8fa022ac7089136c8b8fb1962543c9f21252026d8cb17e4c4a4a32a789486da020a6414e10f244c890bf22e35c448ed0e31e642c318931aa2ac959771da51c7c90710144d291ce2528288094229a4886d905494585191f62024a88ca920a51c23e8fb4c4404838d71ce3bc495494f451c6d94e0bf226778cb1f635453863345330ef2564048c86320a4c48e8779e62027184694e1dc6a8244539b6438cb13d232384d706339c15c4697e27654c6aa260ed41c8f9251de10e539f223a3546b8e73eca3)
(br 166
(k 0 0 0x0)
(br 30
(br 222
(k 9 29 0x2523886d95a3ec9a84d0693b4244610bd1941283911224a82841a7a44c1a4bf0ab114688328913844a8cb0fb1894c4b694720a4f48c9490721969a8248420961a8251da5882c531122344709471da464d504a90e2441848f324112248f324a3548094a0ed23c4a8631ce2c44a4a520e4d4828251f411e1dc718d21643895517a11e438891293cc898b295a112509050c895536c808e70e212cb384520a3e8d5105324384d1135254415192dc2bc354fb1ce3448b8cb24c15629476a522029e913162414499350b217a5089112a3246884a53526e5547d0b13542dab0a3227aa485e823ac214a488c926e3452506b1623e4438c91aa52448864a4a2b4509131a2254fb0db07d324808950953ec498ad4c435445cbd0d516e4043e94a2843510b1aa3244a9191f22245e901196388949251de2ac768f32164ac8b8d11924044a53f0a147459d311296444a88ea92131354658711de494688c912a5253d26ea78fe15a16e9291d1de5549e93729207d21ca703935c658b12620953245e8cb3ec4948907f3543ec3e9c21de194928d514e6884897e1de35c7d89b9e629259c9e9251923549891936c294bf53ca3)
(k 9 33 0x1c43e812c1a9b624c42cbd0710bd2b48990e1626a8389123221f44d1fc2c4708bd1da324358571aa5183e88f14620e9997e1c21f50513115a2c93d0711264144491927a5242c92a24a0b1354388fe0fe688a310112644838933584708350fa3289e9550d2354448ed2943544d8b90c623c2b8d11421a42691915a4c4a48388a1262928c891326e51c7991710e2fc858c95841da929652022b4b38949f64dc5c83ea323441a53117e3554f0694149e8388ca1aa4f44394a07f08e9a93d25429489135384610185331f61966a9892da5897127a23a8086594623a528a1135584b586a94e292688ed0d53841fcbd0498e22845e8a50d40284a8d52523848e84d17a1947687d11c3545f88721612c1c8389b6294b09071720fa6482130a4f42c4952da1aa708d11da2f4a4885a32a788920a23256858428c474a48e9051aa2b49e9491a24c444a4a1283e9175844f50132a4dc8e91926a35c2dd0b13612c798e717e4142f4b1292354929311922522dc738bf1da1f46491920a3e4a503ea524c48093d2844d4ad1a44a85547096d4a49a9651ce4f4988f91e62f45894924a28c6a8950b22b844c691aa464929492623b822cb71e614c7d8d11da0b4108c909a1ac828bd1620fa5090707d28c6a84594a26a4a8592ac28412a3f94a1a44ec4a8d6142af84b0b126c2545f0a52bc2c8328950be26c710951dc8283f946318285292023443b93f1de2b4859492241c2949491f2494738f315a1c440438a263245f8d520a1125889a94a2924a93d21c49))
(k 9 26 0x1291f23847385f0e2324870ca3bc2b4388e71da354930ad0e254c9a8d535c5f89b91f1f24749e9312d624c768e70d63bc5f94a16e2c43289b1262548295321629c308d50f23e43b8f307e39c6302689e17c7189b2be3cc5f89310e294738ae1a5291252f4a39372aa4d4648949471564d45e85fac24dc7d29239c5c88984d05a24ca38e72ca8c86494e21641ced0b13545686a9c20692c4649011c224c6a8ad4c482822c651362ac43893142554769f22c24a4899052921947c8ab1e610e6a8933ec112329a21da3443553120221c9e92a0fa28c359891de39c7d84d17a3cc5f8b91923e43e444cfb17222c5b8c22c27085ba7a4148c8ed2947f09b11e1944649892926a3847cac22842c4890af3543543893111e4043253d2da674950691562f4c88cb1aa3cc3244d26a3e4688a11129285848f14a2ac6a8a11462bc808f920a47c738962b411e6d8a51961dc2b4bd1a23549305294626c828f319618c478bd0d229c558d11da34e3e83ea4a28418c890f9202584a493d2544c4ad1fd33))))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000200004804008000000000000000000000001, 0x92c9249240000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000200004004008000000000000000000000001, 0x92c9aeb240000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000000004004008000000000000000000000001, 0x2092c9249240000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x200000000000000000000000000004004000000000000000000000000001, 0x92c9249248000000000000000000000000) := closedAll.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, true), (119, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, true), (119, false), (115, false), (113, false), (109, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, false)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1.result
