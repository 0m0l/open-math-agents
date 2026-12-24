import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 3 partial colourings with cells 110 red, 112, 125, 127 blue and 126 opposite to 111.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3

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
    ClosedState 0 238 (0x43004000000000000000000000000000, 0x100100b0018400000000000000000000000000) ∧
    ClosedState 0 238 (0x41006000000000000000000000000000, 0xb2018000000000000000000000000000) ∧
    ClosedState 0 238 (0x400000040106000010000000000000000000000, 0x100004b1098010000000000000000000000000) :=
  ⟨(br 88
(br 184
(br 139
(br 137
(k 8 29 0x555572da2a45c91f4fcb28c11b252c514bb21a4b8591522964782f97e28430d6f0a55941148b0bf47c2ec9f1323ac6d85d98296830c9713a58c4589fa9a2a4609651b252c5d86a34ea394f0ab92ea188f811497365391612ca59cd48cd1b656c80835242a08759471262d28f8bb14a2342650d272364508db25412e56c7711613e96a3228a4e44f93f1723352305da8e2e43998b2f65ac4d89707f56c3388b1422f66696f0a130c4fa4a18222ca08bf1422ac978a929e47c2e49f314574a19690cd18a2a6505251322324aa725bca28ad8bf4bc2dca29414045949c8770a9294ac96714227c4589316e8f89ca4606d99aa390d23e5848c91a08d48cc115b07727e8fa5a23e53cb996525e5848c8a90be4fc4194125a6c85292129e4bc809411474942c8abaaa2b63185d96e434b78c530c1dc494bf07b1d64597257833480a8a5a46c8c52325049c88b2964952b)
(br 117
(k 7 27 0x1391668c95522a51ca289707f4ac2e4af04090d0a6539a6147454b295b2165ac598812b22dd4f0af4bc9f81ecc511e459722ac3f92f27e18a9697f2d25545a88d22a21c4ba3e1865689595b14f29c9f8971664d8bb1b625628a8f94f15e6086095327c4e4cd12d2062ccb295b2d22a48aa820ad47d21)
(k 9 33 0x28e24a0bb51c8a8455252b65f8ada5e1a6628b727e11a91a9e1326095e42c9093325a36424a5f8b518215e5b91514f2a49c88b1265648692d12e5781f4a540c2bca7a464cc2fd431423048a9761523596b0bf56c234919252ac1ed7315a16e8c90b2428f834c628932865e5252da534909592324e48593325a4d8294a2943123504af2664848ca0214a2648694d28231458539125464558b516f09c95ea29b60be4d88b1425cc968d94ac2fc59d392562287b21e4fc4d91b29642c9995b25e3b96b12524c508b49b214e29e5b92329617c8788f15e4592b12225c4e8bb0daa38a12aa26ca195727e4bcb797926624a116a789d35a4bd1f2162a84388b11e2645689113a2849f8d95b44343511f26655c3d91b17621c4953f25e43c4e89b11e2fca50a7a3e28a5f8af2de52ca389b2c242cad93340c2fc2ed4516e42c9f047c5f94a50ca398b3b2734ce94b1565bcc689b2c261539564266a2959216584ad9432aaa68338bf2862dc4fa4217622c3589b2b648c928af1470c4a592132a1542952b266206c286d4642962bc2f92f29c4885d0d656c8588f0f616e4d90f15627cc52e43164fc5594b0f21fcb08952ca50d3921a4549094125a4949589b1b625c60828a6c9725386295b2424b48592b2362545d9151b625c9117e5985385d94a0872fc9985d1a628ea78c11763b8528be2728788312e5542bcb71250b725a3ba8a24a2dc9b0af1a655d2b1472063681dcb4a4a264a598113a25c5a90b266534b692d202454a1057a8e2eca590f2666049689716e5150d12b2725949f91922a42c9093325a25c8b09112e5989992d24a4ac8112d28a242b39152aa14e5789b1732dc878b311653c9f93956425c57a860478b74e44b94526646c9f92d294a095922a6c98627213953d472f250c51cdb0da20459823cc540c4f95712e5b44bca19394344e5330992d22b44da8228a8595910d404a6892a42364cd)))
(br 135
(k 9 37 0x17223e9289b19a61cab94b28623e19644ccb2f65789b29e295472a4912ce66c4397b14a918122b595e6784f49424a515472ae26d5507d664b48d911f5645655128609722d3d09b27a5c865889916304a294b2b659844d3d153554b58a52544944d95b33485867a769f94d093153494a3a3624a8c892892a462ce1f448d252cc4949928e5aca2a7222a13e494608cd27650c7d12533d2f15d07d13a59c3989b2a6674b2a4a52c6091b3025aca789ea462cc5b85147d2ec678152454b3a8a2dcc09652b657ca79692324f52532c465591154ec5ac9129a4e457422a57a4a27c5b9691325648c84f2a625c5e4bb29a3048d9161792646592309b1e49c999122534ac93b33422c4ec7d29425e8aaae6d8bc8d923e2e44a93923250d3313b29e56438c9f10e47cab91917e50cb5125276618a70a791f2ce56d2315219ea989927e4cca18d918202f47ccb25e2a64f4ad96b23e5f8bb94729ea890b13d56421ca7943216364ac9470db264cd13910225c5493325e2fcb529a14a564c30beab219636d3915b5349e8a3b6a62cc29652ea494b1a322ee2ca9c9452864bd3b145276aba060a2aaa59c254991424ed2f14550c30d190bf2d4ad84bd4514e30c658a12c28a88aad622aa88aa94547c48d4f0b923e4548c93b4cc1232e48ca9a6245086d102544464c30c34ec608cd2262548a8b53142a29da360a3b0629c918bb2be718910d22e4528410991722ecbf1130a536d2f1475842e53304c8915145c9360bf2e4629d90b236cb2961142a789798623ea1a4a17e34a9d9330a76f43c9851854bc60ca78cb2be73d251130cb4945da8a06db0ea794522638c8b06d54716a2844aa9ecc82e51354433232cab94f1149989916a668628e31132ec659ab11a33cafa3e28a44d594e50d)
(br 143
(br 117
(k 8 24 0x2764390d29e55c4c8b51194ac874348b40c91a5619c9689da321f440d791152a44f85a98214740c2f9152324ec43ad618a978992bc2bca394611e5c84f9a62ec4ac4ac9c8b951cbe8258af0ba2744896b16a5a45489f1724c84aa162b29f97e0872fcb31390a91a645a4213e1032fc674cc2b24e458d3d2f6918832d2264b98ad1722469589e9731034643d8670694ac698832bc4ac4e4cb63c23281af227a2b4488d312a5589597e28a5489ea162322e4549592664e5210cb1724f8869665382d55914a51c8596b1474345181b4bf12a53852895484558bb0be284408b327622c97)
(br 137
(k 8 25 0x16e15e2aea990b12551cbf10215e4f85f92528a0d44685514a2ac4089516e4b892ad227e9c84b8af2e424a5c89da724b49e8b71825a4bb1461254fcc51962e4718af0b620caf8ab2164f87b30e1dc4a9470ab2be2555312e2ec598992364584b4991c61471221ecb595f25e5fa4a27c254599430f62948b2de2ba62896aae166b389689fa4a2349793b12a5ac971462eca90236a397e928b714655c45a42086aa62dc31965242272a392f12a5f8a3116314658811842ecd9)
(k 9 35 0x69945142104a882924a1e45492d2022dca7834ccf2ca54ca895916758cb598312221c5394720655c3d88c9764b434d7943427c5b98a2b4274e30bb2fc4e52b12146c6c881a7e2ba4946593d11a2442e62fd7914e0faac85394a31434a1a5a46c82fd0d2645651519b4fc2ecbd8d918232cd195730e2dc7195d2a42ed0108715261d2b08b0d229c4c90108b4ac9e92a0bb1dc4a89c9c624a418992024f82654525e8197b33632cad98312a4acc8a72306d985d93e28eb289cad650c4bd5910d2569190112b4544ad5511954c40c9ca4a2063051b1b228a454a916e2b2196929534fc1a68195f10662cbd9530962fc3b99b25e16c51c7b1763648d9152ee2545ba7aa79210b3ac61dc4c96b2d24f42d519163454a994f12146c4b88d96e22a4853f065a2a5644c94512e2dc8c9522d22a4c10772363047b04c90e9584fccb3640b232c7d11e284348a91b2454bb14f27e54c4b91b2a2484ae97727a2dc4c9a69d95e21a4648191b13b2dc958aeaae2fc5396642c59c494a3852a5e38c51cbf2d63e8a718a2dc316819162cea98b5a7a0c52fa8199525e2dca8886aea4f55908698a50c5b8972cc4351b0928488d353cb6862ab214aa8a1a38c5693d4ec0d34ecb38a72f2929772865a4ab9512da56462aaa1569f85b4baa324ec57a562722b4575250a54bcba92b27e4f4aaa4229e3150b081869a5e928d2a72314518b307b4ec9f90b2a624c2452113f2dc21aa7aaa28e4853d10d1a64b8599394ac6110d20634c990770912fc458a31c623c9e8ad1322065382fc67a1a3d89e89710617c4388f0bf2bc718352ac116678bb3644942950d0a748c9f0a717e55c458d926627c9ca5619e434c516e20655cb30cf16e4cd3b14f05d4f49da1628e48d3f514b9)))
(br 91
(k 7 21 0x1230a08a7aae9d8cb2f634c96a1a2fc4eca927a4849f99e29c1966da269d94f0b25e4868b92ae24c6c8a12b62bc618eb2ce29c89a3627c4fc2762549699e55d1b2023ac405212cc276434928a129651d4f26627ca28db24229cad8c32268a8758b914246ca78d92ae434618a7a763350b)
(br 103
(k 9 29 0x33459a362e429448d2540c618928b94344049b17e29c4fc5545cd3f2be9d90d2ce29c5f9435dc50cc09735644f53914720699854996123435451b223628ea29212b265c4da5a25a858808af21a15eb3a2a04ccdb2ce71871a422e4458bb18a4546997324610681a7636421a6199654cad86194e2fd1912319627c6d8b314740c53945282554968c313610d4ed1b1454544050b55c50c9284c8c2ab249426cb90c329c30cbf0bb286a2a1a28a9193d1b2454554ada3621a15b2948a85796a4953b09f2e430d6517e3651912324a50c818d93352f05794a38c669012965544a89193b15916a4bd192ca2ee4585753b2644555513b49446d470d350c4bcc319a8688091524a584bc97d29a2045988693624461a8211636d4527217210d59c5ca76564a1a660ee9e89da7e2e661c5f94b2be51c6a4cca4650cbc95929a4bc8c9521331dc43aa61862ba5799659d5129a58cae94b09dace9c87f23624a439572ee3069f9531332fca0892a7a09ca768ca8615930cb515e186658a18b912548c6194e246808918992d2564cd1252864045493d5144f48d847a4a4049c9434bd030b327257c465471962a49189b2b25044a92f22a54cd910d42d4f)
(k 9 31 0x2ae2e4ac94718a0aba8a4c9251dd0d29a50c182868952caa095125a1724953f27a1328089c96a25c38cc31254648a8609d612a8d8969252a440461a4221a538d909f0cd26cd31412364b49c9592a24f4918eb1594845489f2868181525d92522a38c51d4111355c518fa11c958a11361c66096907d1e49c897141047254a192b19a2844b89d11e464990952d4698a736c0b51d64ac86a360d3515252b24e41763acdb12a534be95921a15e8d95329629eab8869651b638c4d95129496a3221a4f93f4bc12b2bc9e89592a4949f90d1671d6ac99d2ca15e8ca5e27d1516625e9089c89924a3ac5286d9252bc62851d7325a55c7d0b2a4aa39525a48095925a2a2ab89329a25a3093d2721d625c5792a03655d2b4fcb589f8ab9b649430a9e24a2d651d2b21c264a28971c60ce1a46087313a2444b92a2eca194d0f24e45281d18a4950d1250a92325d96b29653c9f12d29a59851d25485130908a38a3af292a265449c94f29a4f4a196710e24cb58b525a404ac9961d64fc9c90d22a495330529154bc928632024f4a192b1a62d44e8792264cc5646d2d6256ab98604c8be54454a5a15930d3f42c4ac14f51c268ee30c899590b22446986d4349f91b2165c89e9012665649c8c50a52569092d10d4948c95140cbf))))))
(br 178
(br 134
(br 140
(k 9 27 0x499d626e4cc438c12a2644bca3e33c659531334eca392d18643c5146984f92250c9188f91628c22cb725a38c2fcbb15e0b945cad94d176758349861a62453b09d986978b31172a44b4448a311648c9793b16e6a42fcaf0bf2ec469b608d0a3a66a891b33228aac8af25ed492d29a224cf04d94315e6985d1521ec498b30af2fc1c8a7082184758678b928c514911332ec0a52d084a50cf18652c9187f2c61e4758759824b48793226640cc697b2ea50cb794b2ba544ab963132286878cb0c312f53d5909924446c30d2f266538a69572dc4ccada2e25e4ed1f09795e9189993b3ac4ec5d93328e1dc67a6e3a845ab24b4a288f29a40c559430c62a4a98b33ac4d88189315623e6985d2e434c5c99e172245470891724f8698eb23651c4b4a91821b4bf0cf25a2fcaf0a8a6e878a78ab1c64cc5fa5e23e4ccb092d29a51c718b32ae4bc4cccf16e9d82dca694b286758999462fc878cf25e27c4cd3b1822b23a88a2661465288192225e8b8b330cc512f1a62bc6589787529c574eb0b913a5f89b18643cb08645234cd15)
(k 9 31 0x9ba2e2a4a38b719e40c8786133250c5c88b2762a253c29e5f90f2be724b998922a6049da8a314cc8690c522a548e328617697a3e06b28e4ecc089d04554f33cb919a13a1a85c94a29c53d3709fb5262867abaa892f15245cbca461123a8c30990a72e5170ee40c6597f2ce43c59d132b626e8f84fd1711448d6b0eb264174e30a19c6458575375cc35e48d7328e55c7192f4ec5cca192f2b645d155144e8d48ea27eaa88a8a530c2762e55153d590a194f5149dac20b94ec97a3614729c15e8f8bf1615154f1455aca59430eb4dc5e49ba3626c308bb89944c5e4bf8a291316e2bc1495b28e25cca8db1762fd590af264cc8611428b85d82bd5953d2f04c95933d3b0564991d4718250821b4c08c514a1c6b08a12a261a5a1174b4c78cb21e30c9b9672862748f94f2c63341a8992a64ec8d92f2ba1d4aa99922a9989689189f91f25aa78ab07b44c44cbf11354d510d24ecc889d9522443350f13f5e451d170b930c97a4a202234264cf03b8cd1268094513a978cb20646c33422aac845c750b691945067a4630c8b98a2744695e1994bc9312f40c65b52075163334c08eb11a4559922410e56c8189d1c6585592269d8548eb4cc2b2a79132b655c2089128657cc096d2c6164a392f382514448a915945d2d1172cc3524591313240c498612662a4a29174dc0891dc12d124595647514633c2664dc893342bc2480a02fc594b467ab20a8abaaa0ee22c998cd30cb683ba8a1861a88b9521844e88d5e40ea8b8cd25e25a6197909a234448bf13a1849b84a0c10da335450cd17e4dc538611163ac7512f40c6588b91311628c3085d0da2652d0af1126784486d07233c3098a2f29993b11416322e548cb276545a926e30c66a4aa0814753c87af258c7592f48c19675a662269b818abca9e25ea29550821a44596d2c63aca19412c2808c0a76184619511372e54d))
(br 84
(k 9 29 0x23208ba4a464bf2bc36862a2e9282ed174b44992326e43c5b96744c6588b865a5a4590111a36445cc114523e3048b8bb4543141432bcbf4946c8cb2ba202a2937182a0821d2525a6786588b8bb2fc4b8cf0a65986792d26e464236a0a4a43c608bb4ec25a2eca54cc22c8b9d613b164809192664dc968eb24a364468c12642dc9294e1454fc15e9299638cab94d26e4b44551f1a956428e28e9297b31259c3986b11e6596b23625c52a2627e32cd91593025a4bc94d28260892a1e45c33c659251b24ec4c92f24651c4b89f1821a457a321d65393349c38c4d91317e604758a5155564ae91929a5a849d4505294533d2d1324bca08a0a4a2ac5d88b8cf2bc24e9194e2864b4a394f27e2ac538af05d2ec4e86d25e264a0ab225a4949b067a8a6c8538349221b49989d11a2a69294132c464938a728249465896ab29b853c929612b655ca08af28a4cccf18a25d3b02951914e4594120245c29e93a36264218bf2d42fc8c9820a74644dcbf12e2745794727e4ec979d68191543ca994d28246c29857a5e4ecb693706b49cac93313211e4884f8da2d44b8830b18ba5148189d16a4cc9b97e24e538b30af2322ec418b516e49c9d94a16e2bc5391708316652a5a16a49c718932021ac5992d14a4d8478531121368a84e95e15e2290109b264818bf16608a53826e4887f2aa50492a4e5a99e0bf464eb09b304db)
(br 174
(br 109
(k 8 29 0x7916e33c208b546430849276334b494508c8792f252a720a7a4a4cc10430a72528229d60624793b1961a9010bf4f4a09150cf23649487917322624bc9511792029c94d22a0a199e2ec60a9e25e5f99527220c2bc911964cc9b84546444c658d615e45c9d9d608a668ea27244c929411264ec67823d1321e45c8099522a604759512464cc9b9412ae4ec53ccf0a4308c1075334a293211323643c8b94d2a2a792f21e4cc9b96710626c189034642fceb1a63a83486a2b22083ac751ac1d46794d4ec5e58106949423c48d3922e0748d8912a22729299a17e33c5b8a70ee26c1a94f27623ca8831184a0945134494b30750f22fc208eb079464529411225681e469a72404658bb2841c6464452264f4a092514209a4c8490ea2446691a1324944e44ed25284809192862265f8a70cd33c6d)
(k 9 36 0x27a544a2a3e49427aac94b28a56ca8a1e34c5442bd234544ed5f1134dc47d691862fc40443cb323216689844c6793b2cd8713f55c6186096aa98a9a364cc38d2f113166a69470bb27e1590cd44c5b89f9723147715934c1e4698c52fc5a829a8618a564899362a622c598bb1a6315011252266188f89b22675a7206d26d453020bf16e4597256c3094a1ec558b321e2ec4884d272126514599d61643ac6d1321d65688d08d3045a87524a1166189b892a86a789c8b355c0c49b0eb1993651308f13656ca3828a8629c5f9592bc2bc52a5e1375148f869ab22cc5f91304525c2e42697630413e1e4a5266488234c31644c89992f1232bc75069a8a3049295a2664e4498c112226c6c92518a2cc6d1dd1922a8b844d170898eb4049e95714e32c9d92f19e9ba8222e0a5675590ea2d4658a39d616316a27c4ca4654c34c5792f2cea28b31369e89cab616745d4312315e65cbf899332624c09692a64bcad9b530a5e4a187516a67823eac99e56c6595726626c598eb3343adc112364448d0f1864ec28e4ec5989f48c978d928aa788b8a3a3e8088faa222ea6867a822028d85289fa464cc2e4619694bc9d8a7afa6844ed81322244bc96b1634e5250b306c9370c599e698f23046588f0a52fc4509a06994e27cb9314514870bf3ac2e46791b12e2ac5d8cb17e488369360a54e49e95e08a5681154523422e2fcb92c64c85652327a51c9b89709933c5f8ea27a3ac9c9372d42bd0f1171d62cc8d8a3a9e514c314f26e4cd2546503))
(br 162
(k 0 0 0x0)
(br 54
(k 9 26 0x5b89728212347c8a93e9f89ca1e27e8d92f28e4cc53855ca795b1dc44d2d23e234ca8759721225996915945444cd91268b86c8538a0a2a59a8622622a59aa22721d5190539669e8509811135648c8910ee21e6588b99a24ca09b613f23251c9b8a8aa6b58251034cc56cc30bf1844c9131135043148991f45c195584d93025048a9512c69288b9132366540a9012762246c91908a968314a72062fceb1252023ac9b93d25a284db049c6c84a2c2c19472e43f88b14629c6d9411229c8d093720651cca8c5372644c0892aa224aa09432d2664ac9013340cb36c6b12e2dc8d85914244c5d8d910e34c608938a71828184d98a28e8f8bf06297e36d17053a2e196819472a62ec4b8bf2822869f8658c52dc5085fb02758a086ca2e6685b88b9364f4658e30772fc5388789650cc31d5ad0a708ba72d8849a2636248caba02272a39593025a42e4aca3228444c759594fc6f49eb2a32aa8845a9e2266191500a2a2128151512646d88988a2cc6d9030f633c188d30f222ccd0cd6f45388fb020cd1156108199aa88879171664d8364412c2ca827e9c835ad28b9132e428434c48d032e4150db22e166b4a2a10349d1912292830d3f22e08a9c89fa02aa82453924e30c4c9191b6544aa9814b585)
(br 44
(br 204
(k 8 27 0x690db29d3d2722066696d0db44ca98834bc2086916b48c33587302654a78bcad25444bd41057a5ea986da365a89c83ad390db44d232821d68d95322c40d331392268b828e3a89d22655cbca7a1b69c848d036a427cc519545ca88ad0f22351907520627c9789921c23e1065788904e4ac97e6da2622c8796a2a68b81e99a3645688d24429e818cb1c650c89881a66618898c50bc9592823ad3d40c998c315943c15e89a2e19622c99aa632a31519122938a79131b65a427a4e48995e644998ad1861e5592a21cca6844d1723630ca89033345046db02272b68188c313a3041287915a234a8a32244770a722e5c8228932cc2cc47d1711a27e4f89fa4627ea09331b2465150b698a13e3649c89908a034c28a127e0941e96d122174691175652d)
(k 9 30 0xeb4f4978eb36c2fd1f13e554a78c30b48cb1426d99a5a84bc9996a47d531b22e422cb303146944c538d31765546192f2663648f8531728b99109b9220af09c83a8192245c4d07a6445c8771661e5590899172d4bc95318640c59805172a6828e5aa0630c5c8d929a2cd8103d454315511132b247c759331323345085f92745c5c8c30bf4540285f82a15e7194f0ee07a4f93d1661e42d08996a40c3b8b30f2128d89511725681792d4b489a6689d08229c2b6b4b026546c84e9721723349f0990542745387b22c1a5150f222e4884e966928b491a13213247c47a0616a8b89f382644ac97918615e6688717214e3c8538ee1132d54d08b2cc8a8c393332a53ca69695446c9250d4ab24e440cb913745c44cb5089a2a7594d274334ad0b90cb33475866966364a691a228668452b24bc3c8991c61dcca9d53a2704de96929e644c08b5a7a27cbc94d1b62350115911749c9e82908a654b689f07a1224c9912d22d24e94d1b24943b86ca2616a1286290e0691221dc244c5134699952da5345643d2ae27c6c95e226a88488b522650c5b88b25e61849a2a13a5988d4646043b9231c633c5b8412666444f96d13a284a99510772244c93f1b653c6c9952aa2b52d))
(k 9 29 0xa692d24e53cac83c98a11e578929b259ca191f2d233424c2329394a30c30ca798a2b29b83c9d611949ca7a9a11a66a0624a26847cccab225c6c89f3624b4c08ad13a234b4a7a27a5a9550b92a25dc53d611d644ccc857ab255cb695529a112968b54fc206a892d264aca06664c084946b5a46093f23e22e27caf10313453c991d613e9e8148a71965a85287a24a668c5031559464a78cd3aa634e49c13623c853ca516a448c6925584495130eb31a44ca994f2664bce49b13021dc9fa9a13f6249793d2866c40f59915e48c8994f3023652d13d554690a51d64fcb39a909a44c8f9812d2264aa93d13e5645a8ad19a2350104e82bceb3144b8d315733c49c7721e1966194d40ca98cd08f2862bc808b3a4e3646691f45c27d130b92342ec6795b16e27c8784491e47c45c8f95b21e23eb58b51869f82253754c1dc44a261127184105391f45c6794323208b33d0313754c2dd132b623e718a198613e33cbb1a4a50b915e56c758e323e5e48088d1125b45392f2aa564994e42742e51745422c4685294e364a789707930c3642a63c99a6052515a18633c418a311e1346588d0be3ac2096d1164e9550eb4544c9660e64947594f202544a692d302464ac8cd0772062bc3348f0832740884ea5a1122088b96628c3394a16a4c8668eb4f433c8d1175544e4b09011d64644495925a2681a5134545683c889124db)))))))
(br 166
(br 98
(br 134
(k 7 17 0xa295e3ac619590af1868c9131022365b9230bf4cc4ec8b11332c4bca10bf6044fc979030c25449b83d8d34ec1a54115130c9c881a66246658a393f2ee59cab9370c25046188925ea298133c818af464549431264ec5093f2c258c4fd2326626697981226878508809194aca18a3a722e644c5fa6e226978579864cd17)
(k 9 29 0x5e4a991310345c40d5d27642ca29ad382604b089ca5a14e5489690b2c24cc9193d38c1e4ae88928a1d55112717e45d2b1135a44b5432361452a541046cac8d25043c9851669e90215d2bd4716e43c4988b45cb984510217e2a52d11754cc196f2a222e598959c64ec4f93d07733c6582bd2712729e51c244a915e574cf0eb4dc3ac5fa2e81858c9b8a3a4e3ad031635442052d25e186304269792de2e4938d311624c188af45c4f89792724645c409521029e94e08115228c8d94f1823ac9da4e2bc5b91317e2cc9b854aa628e9693914711748cb98eb22646c4f8a916654d5d0455447192f08126e49d2b6e51909e9134e422d0f09a644c089caa2204e092d11357457569286166d69451234ac49c9598542c40d1b12b25a8b9411272a454c5a8c30d259c30c75a2e5a422ea292d2a65a45aaae18f2bc878cf16e4dc408b357445d9511724c4ad3b1960cf49c9193d2a25749c893a8a4ec4f9172564dc498539d61865fa068c8b21661662a24fa724cc45d2d0a3a2e5648113f25a71896a861669e88c8b3a2e2fd2b052a325486789693727a4cc9c89cb0a9384897e5b44dd5922e33503044c5492b45caa9692364fc9695951ca8834a1e33c4f8959c61129e95e2724ac9b8892da544969270af11475857a261e4599610349225493d0408cf40cae9512264ac8b87926655d9519a28eac96915d2e5b910f22e584a192727a508678e32561d49eb023220aac28939135b4669791195a422ca113745c5495109ea064ac8b93f26655c50b2a2565c8c8ab21852445b9332a296844b022c896a82cc82329ca0621ca29132564dc4bca093f2265f95326642c5b86aca992b574b585d24619a528a2b826b45499528244c408a0926232bf8a13028b84e4958730fa42ca59232663349b88b1263b8a31662d29f95327632c2fd0318524667824519204614a13022c8598af1864cc89889a7e4bca09394b501))
(br 90
(k 9 27 0x51d3922e54cb18c12245d95b2824bc9d93314740c8d90f29e1b64cc958c1196604a088997e45c44ca92428689c8894dd39372574d89371c64ec3350f23633281991256256998878bf22e53c3097f14686941382654c08b2272584909271272a4cf0cd0892a42c99142c434c0891ac230c66927142bc852886a72604ba9955444354302168ba421b65f9611214ac548c12764bd1320646cae99119e53ca89372f2b48302908678d259c6094f5a4bc91b26e4ac53ca71134bc0896e5992fc1a4b089b11e5e4538a127c0d69cb0a1612243489143c5b449ccf13e53c489232724dc5f99512161487a069e836c5fa2623c3e90b242242a19370d21914f5031522422a4a784921eb0881af245c1c6678cb2864ec4d8bf242246b0875a6e25e5193908215ec89174355913b033cb799628657a425e438d531792dc30d671853052729e574b988da1a09ca7686a1e1672bc36ccf4bc0974bd8f2fc30e4bc57a42ab89f12f2764984349313b1d644ccb4dc30493a5613d286938a513e56c9c851a7624e6189b1764ac9b8bf02b3ac49a0628e1b65790345d19)
(br 82
(br 134
(k 8 19 0x1210549596e5610c32062da6793b176276718eb4642441095715d484d899122eda890b025e4a88ac9173626944497940466433d212c2302bc9510c42ae485471c64cc978daaba6441a5894e49126e42c718890d22dc898bf2a24049c8c4a5619e1a52f06930c9984ac9119e4e5195141766d9332464ac909612844bc1a4b09792fc909331210cf43d030bf3ac5b8678892ec5151930226629c698bb2e40821443b94f40cbc93311a2ccc08311726184595228a4ac7591322e2fc618b91244085d8b928585)
(k 9 31 0x8b26649c9b85fa2e29c6988938254c45d6118628a6c880a864ac5095102ae678819b2a78db2a469893b5a24e6195d06925a5386ca464bc2fd2b0d925a34c6186caba6442a50138a202ea85faf28b88d88b9732a655d3717e0fa96840a4e25a15293869a2e2fd0313b30c49d2b6e519095917266c8a7210329d190a91f4cf15e34c5f9911c62e4668969861d6ae881a46102a8896a2623249c718b932242ca88cd4ac9f9812b215eb08a11610c43b24095d26e24c668eb226544e096d15e55cc093f2b2634b088a4e499b320b0a6e51c979271424e52d0d9152166408b713b30c9789797e152272ae8c316e2e44497613b1f4db11722c54ce30811b229e9d90f24e4e5b9091aba2bc67847a7646c8792725e176184228b727234c3c9b6a3a322269fb4a0b9226204758aea8a102619271034ec16e5d8cf2a445d39464205012ce4fc3e8a16d44e426e43c5c8b711933c4e55311448a8a2bc574eb145172978515392a6604b69572b2998b3a4e12711491917172074758af266a1836c93966718cd09388a08aa395b25e4ccc31392ba9f89c90f53c45d0b0891172fc15b45c4521e4bcc30893351313328e53cc092d2265446688c97e2663d90b4ac4644ad5d2a445c6e4b329e30cb38af08b9332722344523c5398106233d010d32565085d92d24e404478cd12d33ca78892b24fc50981205850bf1592c65fc405730c34bc9f8a3a8634c6699514342c7598145c2b650d0133c4bd3b0a1a0256c5c9192764e56d06199e59c85a4e12d20655cc58310c248ccaa5e2844496d27e4ec93aea1194e41889f30240c8593b2c219e91aba0bf4bd2b15b4cd21))
(br 70
(k 8 33 0x5840b74dc8792716460893a5633c1aa3222e809a103051920622951092c488697208ab488b19643cad87d12f30c93b0a5a42eca3af222e999a11276445c8998cb25669811519186404cf0aeb221aa7212654a8a10228a868a929e4cc80a7612b6e4cd0404a3a7232c999435e4e08bc855464408aead23828192735a24e5499919a615c505e440d19286a393f16633c958e3216544d089ca021f4c496135a664668aada84dcc8a7230c5c8e320250c408a9332334b4b4a053a325a4b094345c818cf2763348591b21e6b4cc93f1526c82bc8192b2026589713930c678d319a2e46c809382634d283eb126b4d09913325845490d2445e4a88af06a4ec9590d137574d099125e0ea645750a38d911e2bc5b98d25e8c9016244dd991132a451454ad24cd951426049e89c8a924e334c08d927a20541044c658d30b730c6693b0cf3645788aa29ad3322a422ea2a820d4c08a109446521)
(br 58
(k 8 27 0x1170abab638c658caa768c92b1b25a42f28693714232d0112b6043ad2d2821b6908b792122e304a394149c2f2cc9694f46c5212c2664a7890a4e10d4bd733024f49b93314f4b49dab2284ab94125613643c8b92f2664f4969272724848918170420245861a2e4dca78cb2764e56912f2424dc8d93322e744e09d51395cc5652d27655c508893124ac791b2aa88c875897a9e869c125a64495867a025049ea4624e18649d3b13b59c7354321651c1553d3a24fc56551202554508d9282206c092b1194846644dd952ba4aca08a1302b482dd1926e50ca098121a224508d945c484aca260bb4649e969202604509d640822e22d691572429c941102624ac879276aa895996382dc90335a1146c95d33417e8b92b35a4eca18911864dcb594f322544bc95d195434a093d272465b5)
(br 102
(k 6 21 0x14a0256c859593028b93d13b4cc45d791b22668d90f554485410349025e4a09031b2618610998aa704d68f2244ae8a28555011c636caf102242478d926e43c678fa12b20575)
(k 9 38 0x4ccb92722c2405592766246c81722e43ca5e3e903196346a88610d23029d8eb312584998c3434959a525a49cea8ac8a09011f4c490f2565497d0aa2282290210e6c969050d7918364440ca91f4a885ca1a3acb497d03d189574be8aa26e33d0146445c958ad90d2bc5195319e2fc2e9d524e312644939a12d25f444a3218434a72a2834cb90b25081a51711617e3e94f19e43c9b9892f21849d8d925a5049d0909572fa624a894f2f2464b926e744dc8db2824b4818810814046c9ad6d420433c8b81e9724e47d0c275422e9c9411174fca39372466e4d691915411b554858aa938d910115e5083e9522722d2ccb6a12b555755b41a614e6c8bb26643c4e5032a636c9f92f146146365271395cc4dccb00c5191b22a94f27e544af0d31b64cc6195107913430cc11968688188ca1a42c9799e2a433c6caaa1a6908a295124ec08fa216508ac91925e604939331174841547704fa8a1294f1b20af5148190d2b208a899214e41544d04e50d5148c81d1b248479119204508b09523481a5594044649194727e4ac8094f2baba82a2164364464a3a2e4bc918cf16b42c45514908a11f49ca5ac282bc899c529e6c4a996d1b94e4998e31726d49f8bc8dca72ae92b342624c08cf28242c809611f4910bf16945cc29c11132e49d90f19e56c539891b25e49b86153721654c9392b27e4bcc0893ab22e4b4961514d695d266232a78b492f266624bc95d4044854108b92b15221a8c9512825a4598610822bc448b91b212d5641729ba3217ea8880a8211222c812761d6998cf081a3230c898af2829385791943c7d08c90e3ac4795b1265a4b08610f22245c94f2025744b8af216306899410d22aa8a2024e85c9130af30c188cb28233c96a4222845d195d59504e9725e4c28bf25e504998d927243cac8408c229d3d)))))))
(br 172
(br 139
(br 46
(k 7 34 0x9788f99a3b9bd16656cdc9c530250c2aa668b930229a4240cab96135a69425cc307744c2094f1823325f8b515550447cc5080a42c6890aea2428c88c9523645d447cba98221647cbf1a6554758aa98622693a5a0a54b48588c9372265f92f2826a54506ca9e8a8a28a2a5e2ea9b94119a5cc4bc47d554e447d810c897e1a65ba5a12e3ad1512d28a4648a93930d0d)
(br 82
(k 8 25 0x2fc7917f12d4dc25c458bb1868999119154c4dd670292044349b10d56d451b21b20578a6a297e5485ba6611f16e30d852a634c668b518a4b447d912de9c8a2a864dd3947c3e8754344a88f86a604d28abb1a31ed69032666644356d1025fc91a0211f2022096d34a6b45a99113a5bc3aad22b41011a496a2650c8f8d319a908a186b23e44c3b88f09713e5f90d16d32a4e88f9d617e3e8574d92ec598899861a6629721a92c2204979432a57505791330c6d9811523645c92d49c9690321e4845994b25e4dd530b330c9185dafe28aa197311f55c654c296126e50d470c353c28aa99432bc43c930b718629c5797324248cbd8db2b653c2fd2f1663b85b94744c3acad9475a425c5b90f17e4bcab85b90f1164f87729e2ccce83ba1a5c8b6a4e2e655c2dd272864bc1a52140519)
(k 9 26 0x4985d9d66353727e186999232fe3643ac89a5a272938cd28219d314189391325a44e8ad1b21e47594155ca28a2a5a1168f88cb5a614939031550a9314af14515e8688191f1522bc369d628a5682c93a5a428a54c5923217f07ceb30215e3e90b26649c950c513e25c4c8ad334103464a095509a24c5912723e4096a28a6c88ae28b682a8d316a1e43e8cd11496a420d4119514cc92727e4cc5789d15a28e51539216484ad8d9114b90eb5d417e5044bd4f28a5846c8c324e22a2a26e2bc44ca7a3e56c87889aae2429f827e668b91d68f93729e56c8794b5540bf254ad98512230d0d19a26c5c96115a1554509097230cad94128a9985c8999822fc878c325e504578cd27e8182163b92a4cc8f8d30953ac4d95313a12aaa9911862b45ba5a4345c8fa2a47588113a17e908969864ccb9808fb5234a6e30d894644b4ad29e17e0b28f8db0ee1b68c8b32546b44bd1932256cb09552164cc348d695e6081f51f1666689991f2d43ac8198a12d164ae9552662a42fd210cd4dcb0a822288688f8ee53d151552ae9388695729e554b9903145464c08a0b325744fd21053a0656d3309999a18a89a3e21a5cd374042e4d965447c3342789b1d6634a096e0bf2dca7aae5d48c875a2a27e4ccc30668ee29c44cc32040ad232244899754851f22abf866913141404b99912ba53c8683ca5e2268c890a6e4e4350af48c2bc8a9192726d8a791349c50c8f8bf29653c2bd41141434c893360425ea793728249c66a0626e0a7afe758ad33225d4717e2aa618c89570f6244b09932328989088c98a408db19949d2d11536475)))
(br 129
(k 9 32 0x9089ea8e51429ca948ca75e519266334439670fa658a29864bca993b2824e44652118f26653ca98a528a4ec5c8cd25e3ad4349c51d0d03154710e59c358812a64bd2729e27cab93b14a2e49988c9d634c8690613d31e659674dc4f4b30c125c4f4d92a256c0fe8c9332a2314be87d172294a18c328a5f8938cca7a54ca59471165f45c94519a4eca895b053a6e8694342c28e579374fc4bc2f2a78315236b53d093a9e5d4e295b504314b30956144f5451235f44b4a518554427a9392f29e5153907748425a6197e216a18a78654a916618aa193d10e938b92a22766195d21a24e4ed2114327a286998a8a46c2975054a4e4cd45464cf12716a5aca586da9e12a9f849d3d4dc25e50d274cc5bca513d1162cca79725844f53b1b25f4ad9510bf12751c9b8cb12730449cb51852bc4f4752ba8c85f9512669c88caea27a32c5754530e5aca797548d0f01d60a82c92a3643cb2a9e85a8c11a61dc0b25798a2ce5f8a78fa2285d12313d314a9b2212a264ce8731d66445f853a5ebe87589924e10b0c53aca986d0544a8791b29e85d0b50a46144aaf22a49108b05d4e4b91851d6694a508b16a2e5210348594f49c8990ae8b21dc4bc9f92353c3c8992bc3e8a52fa272ce8411d449c3154f1a629e679951392fc254a54042e4908eb43429c5a9332a61d4b595d21a172a7a1e0c52e49e84f4b51722945996b26e938eb13d4cd1913d232a8830e8c92f4dc9f84595150ca3aea09e99e34c5d8cb1643b9ad30a1e46c97d2ea2e4a88b32021f48689914a6682464e54f2d64f48b08219e3b8a7a322ea4c9331a62fd2d065a1a4646545283b99a3ac14a3b97240428e4dc8b2ae298699534643350f0d34fc42cbf5742e4938cd26422d33032275a724055d19a4fc40995266be85d1332a42a52d5151f)
(br 109
(k 8 34 0x21a8a95e53c9e82c6578770faab89311eb98732fc7585f9365dc505671514b44545a92e8984b8af27c455230b52945182d5130ee25c968eb296435190504592bc5585793e24412a89a3215e548a512628c5a8eb12e5da5e2269084995528a9b8579a60fa65863caf2424f46591929c4b4b71161d69982aa8a95e0a38a929e4e496a26aa9790d627ccb0cb46454d4307d484998bc94e0fa5985ba6e25c52a4e2461434645688314a4dc59a4e4bc4c8b98fa34d3b07d2ea4cca299a0b546449d3b2d6544ae88ca4624e21a9198f276a788c93b5f41d4ae93d28a268b19191dc11e9da662662d4579672ba1f49199615eaa8a793755c4b5412722864349ba424fc49cc79551274848698b2fe57c979572e623c9f8b1a8a2cc2d87717e8a890897a2a8089099a6784f4590995e44a897a8a2942d44dd5d1768696113b182132a2a3215e4fc8b08995e9384ed5d24e6588ca9e25e4f48695d4e449d6b1274cd0f)
(br 134
(k 9 28 0x4bc44c658d350466828d2f0bf4b4408b330c32c9327609f95e6198121632d671411132bd570699574bc668c353c2bc9712d5ac25e5796a2424b53714f0d32bca893e0fa12d2bc4d943059454a89372d62268594b1933acbf146334598b51724c81a4b50752ae28ca78bb15e2946993b2823152d2dc2d5231512022e45d9211a6458699512c238c5191529e2465b94e0e314e2fc4f85f9a655c9b94b2de24c2bcb94bc65a32464579472ba50c9fa9e514654a50a529c2956b19a2e42ea8c98627685815e3e95b2d69194f32a5546186a15ea881d52d5049c88593b2ae90857b0a19a2465798a27628e29ca09952aa59d452324e4909162462ec4590b2d42bc2ae9785d2be25c9093f14f2bcb18b34eca389da1629cc098f17e8a84d8a395e4e4539966784544c99e15e0ee5c93b4bc8989197622c2b69184532caa89196a19e9c94f1451322d4cd11330d0f05297e4644bc698a31f43a8c51432327585da262267189797512a314598eb2a642d4f195274968a7a7e1c69d84e49192d27e51452867a7624c5186993e29c33d5b1952ac7d02c9762285f8a72e44b8b718a5782fca75ac4545f8a923256c859372aa2745c827e5589f0c624c919512bc4eaf253c5989b9d64e4968b72d62445193226e4fc9193b25a2746996b23225a759960815143489919e25c5b88f1962cc1a9972a24e4b59551723145294f3345ec29ceb0af53c4f8e305ba8a2943a9752aa3accd0af2ac4c85bad61a63aca88a712a53c8c92d246bc85b9661a65d90f0464a5276ae93f2724b4ba8528952bc334752aa1ec4c96b14e4542950f01518a264529452aa5c99e272464cb22c02c99a4bce326e29c4a8cb48451cbf29e102a884fa321244c8a91233ac464a518512f27d392d51f)
(br 151
(k 6 23 0x9da3e56c4653333c3347d2f22025791515a3ac4a857a4e5044b4a70cd4dc5c8ab87d1862bcbf0cf2a52129e4f415e4f92d44c2bd0f)
(k 9 34 0x42cb395727d1526e3144a99d14a6249d82ca5a04a93d1a613449a164c90f5e44f41728fa2a4eca2ad64e44f50118603653f4f4bc84f0f65d4808932964dc8b11f26447c9189f9234f480b3235a968aaa7222a47d1908b294a2885847d6b4646e496af223e9b89f9d648ca90c326e1528fa765980954b480a7e938bf0d930ca388599e50c9ea8223e33c9d8cd1274e4658bf1865a88591f16e24655c9d95126e314ba8b5a5a2aa808679372aaa08cc92a294a2a7e13b25a60cb794328a2544b89f49d19061a7e8784f9272a26743e8a51d6304618cb2825a9021134f454429e9182294f1955ad1f18a9e97d4fc48ca90994644049e8d930c27a6659538a544be99d19630c4887d2d45285ad3f4e4a3b0a29c4f427d1525a998515131130b32a64f427a4f85996e458e313b43d1f1a629e4f49c95329667887a8612344d3717e19a85842d1f2262fcc787d1366749d9392025a8c34fc4ed3328e27e549411454655d0b50d30cb2fc99a6e2bc26e2cca193f4eccf0b33344649d8af30c2fd0b0af29c232a193911e2cc8994127e3aca59330c31c62a651cd19932be5bcca97d464b388996e2cc0a9246d5a269f88aad64e49982d54314e59c5b9551d61b4558771662b44e845a724fc1e4af4042bcbe8912be2b4b793314e33cba96d0d2a099618d2fa19eb68ad50c5b85a9c65bc3e880ac24cca0a7619e5c8aa9332824f82d56f2665043e87514a2e4809554dc2bc598593344042d4cb42d2705f8d317229d371d622c998cd15e4988c9134b449c2862764ed6d286b599e38c47a4e55c558a32f2614be8c2a8e2cc3ea3216aaa88c97644c2bd5d27216a4dc529395cc33c770cd2b451cb196b2862ec9c97e4b42a68c89c94a998669d60b7464a39792265cc228bf2162b4b905b972334d3032c56a4ea39371393aca747d21))))))
(br 139
(k 8 33 0x147494448c5494539612ba2fc699692bc8d96f25e42c44d011254dc225752560af44c991132d22ecb78a95dc56d4f0bf0bb4848d8a716650c4c8c5093435570b53ac15e80880aae9c9330af45421aa390b2f24cc44d015b42026d98121651cad9692564dc9988151428644cbb0ada1a609331662d444cc50c23349ca4620216e578c149c0ba579212664ac2bd0111628a36889925202b48b31026182bd0d11328a5489905b4872dd0b14f5d454c9b0c22f29385d4891664842a9d628e584ad84566456d6f18629e9c9334b42029c92716a304498eb137334ad9432424b42a52540c10249d2515a53c5851326e604bc99919a5b4ae9390af254d9)
(br 103
(k 8 31 0x2b69d866886a4a654cd2f6544aa94b2ea9d88daba18a48915624434cb13b54ca193d0af4b44346695d2a62cc65b320a946c8aa420a795e8d9255e426d6913b42c22a9f89b2d2a29390e326e9982bc8da9e4cc908972ae654a2a0619a2f23342f257a8a28a91866aba19ad08a92fa4dd0d0691529d88aad24e4246a7a0619a555214bc0be9529f90d2422343a8b525a4f438c4d9250fa4b4a18cb1521144a9124cd3b09f40c1f4911036642c9020cd43438cae9bb13a50c4389130240cb392d2024f4cca4646c5f8818832e668ca888f316554a294324a15e60c81a1a59ca98cb22aa79692724cc9b92151c29e9290b24225a46d3f1474cc4b453d034bcab8b3276204c3057a3648c4fd373640caaea5f4b694540503136216a989196613f24a65a2a196aa8599b6152494e328624a9082ceb5a06316a78b70a736c4d93b08932c36ce31669e9390d693d2f251d2514754cd91214dd27)
(br 147
(k 8 27 0x624aa9432a6494af38c999011894543f88f2163ac8186d93e48424a9081fd3f22a3f96d095555212de5ecb38a3a7a29c9188aa9e29e25851c8a9528085552527a4052b2bc408449252561f49b9610b24fc9994f25a405030670a93050b32c314b31252aa6689e8e32562744390b2062cc9b88f0ea404928b51d64c86d92d25c20429c9930c19a404ab96f2764b4af1862cc6289f12540d391030a944cd9021d470e312abc90b44c539332762428a91b06919a8080d29094f27a6591e2cc4c84f5153042552d0751026188591327a5e4d9139314b7)
(k 9 42 0xee81817d58d0d2ea5e4ae886a462752f236179434b192340c147246a7af254cb09511c650c958c54b49088b2bc22a4c926256b68619962724b82c627e5f95d4bca98c309f95e9292b2d648c5a9212ee315730db32c5d83b89716a484b18af17648c6592d18a4988116622c51896a361391fc90a96899810991869d8314af1965ac4988128a4f817e34ae64ecb795127a5e45994320242ca791513e5144e48a925264c08cb5a415e9684b92d0aaa8a59ccc93923628a9f89eb8250c9689f2bcce8872563152f12d1b450d033020fa9d896a166b44b5210831212365f90b2464cc459a6206658812240a6579030b388996f2ce1a4a59552d257495921236a38732fc5188d2462e66288713627c4097d0bf674314932064ec1232fa2250d18a4aca19030d257982978b312532c9988b16a54896859d792fa2750d31a5ed1309946c4b9512d2113555992ea2d4435151471b65484990e2041825793e226ae8c51a6978b30691225a496a42145435231154ec0ee5144d96710e4544f88d2d29795d2464ec658bb1a68090b2064cc618b3a7a50cc0aae1964b49290113646c208d32c64ccb9896a725b844d572764e4d492128a20425a5f8b52ea4ac9196715551d3f0b52a42fcc522a7584489933218c3a88710611324a868899b63b8aaa7646c9184ca5611262975286544809692064f4468d4aba6686586596a1d4a787724a5144a89f1224ac978b484996a28c4f92318a2cc9789191b2028689915151446d2b44c28a2d5572661d44a92b24a4b8ad8b312344c80a762021965f95217e4eca989f25e4ad0b2069b846c618c528a454b389f24a2a49c86da462044995d0bf4ac9ba5e42c59921196538a990b206454d9))))))))
(br 154
(br 58
(br 108
(k 8 33 0x68843d0b2364684dc8909aaa8770c24ccb72922045288d9162828b8d70721ec7194308f93e5799a1a24886584f90e1c44d93a15e9586b9411964a89391714a508a7a5e095334a306b94b2dc9d90b236254689a609b254a194f0af4046593324a23c9b8812166790304f84fa1651cb099a23e8789312e50c8d84f9362ac46cb709508b224a50a521e5083451b5049992d08794a33d2506f2bc0813264f8590f656ca18af24aa499d2c22ac4b8a145c19a2bd0f16e7197613110b27cb715e494979032b650c67868a364b46b92b0d112f53c21cd71435842c2478d321e2ec508831ac23c790af4ac66a2e23651986142254b496104a9321426188b4c4a18a591723634cc493b2ce47c45a5652515)
(br 156
(k 9 30 0x2bc6d82955730e45cbf1a233c4d9271962966188ba8638c30c13657a4e2fc53cdb22e50ca592f43c5cc33a81a9e4bc4d8a89d636c68917186585590eb48c23ea194f25a30ca48a3256494b394b4ec5cc8f89b19e56cac94327638c68a42264eb0d652ca192b30e574a093311a24c558e313628e5a88b12f30c1228f8cf16a24c4e92b29e68828cb52424b4349610ee2344c89513a26c958e349c30c7596e1272d44e92d13638c9990325630d3b12114e918909b62842fc6189d34c15653893a5626ca18b723e2546d83b97e3451708b1a2274498b717e26c618db32d0103889914a244688a311a8f96f31632c67947055ac61eca59471164bcda9671d626c658db19eb288ba9e2d6938b1a4248c9d88b93b2b249cb494d24252591256724ad9512c266851caf1553126d4be8d133a2b2a888d1228f8b99861865088fa4a22e498349b90a2555490a75846588f9592e625cab96b196584a1a0626c2aeb1a6618614a9297d342584a691743c1c52fa8f89159ccf89b2c22346d95320630ca5a7611f14e2dca195b2bca48912c232cb589798645d2d0aca76524b094d25a45d9111f25e0bb335175a445c2bd1f4ac5242ec68834912334344b51962351f2b64ec9f82951f12a52cac92b12e36c6594129a554698d14044ccb73ad0d)
(br 164
(br 68
(k 9 27 0x4d99e2fc4b8a70b535c294ab0bf4048a9270da1142d4d110f2fca50b536c47c679761642ec77040cdb2d43789f33440c93a1614a558450da16a8b88591b22e43c938cf3443902eccf40c3b88b27649c3691508a345a908b16a4ac8b92722a495810392842d42ac9119e10e5389f25a1e4458d31d61d65d9a917e21e6699614a2d48683b94e12536c188a1024b5850a2e0726685914d22c1545708a578a896e07d334498cf22e4cc688ab08a4944d9a916e6048d12a0771a229c92ac635c9386895632c114b713327c33c8d1271ae4a866a9e1a249d0b25a455411152162ac498eb03ac9393b40c28c8b29e2026d9b112a34466b0227c50965624dc8668fa6085286697633c2952f0d70cc22881a1650435c9315613e658334b51d6688334bb0cb344950a708f99a4f8ab0ab1f4c120443c8b866a3e2bc294d30eb4bc34471a4e23e6b824d1f32caa88f8d130e5043ad1721ab498905da6e16e1225d8d314e2ac468a147c27d3d0db49453d2f11721e938999a217671840d1f24e65aca39245c558eb42c2bc6d8a5404594a789721a43c4789f0fa26ee491711f27a6689316e16a6b857a025f89e843cdb32c5d8954543344acb524e5048588790b2be50c9589311634c5d91b34443d330bb24e8b8c094e4bc5f86690b23e4bc3e9d60872dc6d8cd53cc11a4529030f24b4cf1264548784515614f33caf0b21dc9591713e154348eb0d734c35c294db2fc2d42d4db1a627c558551224542e8fa1566582951f1d65d85b8bf1566885292a23451)
(br 36
(k 8 26 0x27a5648088b8d73448f9372364347596e23e80860a0616e4553b09f36c1a4e32d41b65a8e31369785ba621562dcd307598235c4d92a0d149c8d8819224543f92d1a64c44d99e19e668608b70cd43caa9430fa4346d9c919e1568d92f22e4c4bb0d70d14bc1a234c8d9031164890e4b43b8b70973045d8cd30c3047904f8ab1866090d23643c928d31962ec718cf282334af02c93e434818791b63444daa212f30c8f8299760fc5b8af2942dc1f4af28233c5d9510721442c9250c26a44888f13629c8d0688339965a8689862063086599a23e4bc8794f2765646688791f13e359152d23483494a0b65788f96e1252449b91f16e3c88f9c616436cc103596a4f48f87920c27c808db26e3b860aaa4341961d65d8809864348a9220c329c529561222885d9b616a578618f22dc2c91e23565)
(br 70
(k 7 22 0x7f2bc9721c49cab14230c604a099d1c6a59693046892f0fe2bca123e15ee8850a7626c6b8613729e8558a228c49c953225f4b286887921e50c988d715e1844d8a30fa33ccd04f94f11536c878d12064dc8f92f304b289b99a28c4ab1215e1e4390ab0c32ec9794f0f246c4b8558ce34c21cd72761766685114633c3d8af2442bd5106c4af2846789308a22c4b8a312a1445d8610fa50459)
(br 128
(k 8 27 0x14a2dc40c858c307245cb521a1f42dc8b9550fa604be9611362947192a2ac35cdb0950c20a41c855262294408a203927a4ac3c8c31022bc5934ca085a9961864898900ee0a90e608ee35c8198112e1ec9111e4ec718eb0912bc4d840ca132c0a50d0c147c32c9309521a5b84a8fa22c304db2b258424e2dcc307945c718ab15e1f44a8db23e528d20a591749c978811161f42685b0ee618952763045a91f3444346191533c133244608758f28f94103488f2945b85929625460a2e22e579150eb2d4bf)
(k 9 33 0x1826188b22e6a4c08609a621e3e8410771ac2e8e30972ec564b711e32c25e988aca4e45cd48f2408509a226c344911b62bc15eac8ac845206744410a20c4758811331e4308291761f4488d11364a86186084b9869e8911162ec4d812e2ecc36044993b3442eceb0db12a244af0a113e36d312aa122ac8236618b70f25a4609a2e487d31234811527c57942438d10a1254498db25e724ac8eb2ac2dc8f94a16e29c718a10278d11a647c9b9152444987914b2dc6d89b86b1d632c439152ec690cb35c2c8512823056506d94a2dc929411961f49e89522a2eccf12f4f4aa943256434c326e1444b89512638c6795913d47c0694f4868e330c9b8cf0a2255c9189544988989462ec578190b2304294d70e0ac656460a2e122a082ca2a1f4bf0ac84f9ae3ac8d947186284c10fa23ce89a90c221e32c6d92b2862ec5f92511f3ac3ad1b13724a8b85f8b208ea790d11f1762bc9e94f4544545b89f35c26cc30292943e836c2449f4f4a19172ca16440da91261f4978bb14a13e618d72846908193e2dc858e325e2ec498cb0a130c810c314232cdc8bf1b62bc978c1544b509505da1e2548d8af24e2aca18d24c49594103ba3e8b90d07910617e7194a23e6784daa21646087d05b88f93e134658b21dc148971a226c558a51265044892b22e4348133407930ca99371960a54952723e12249c658b52a246ceb1ae2bcb4aca28c95827cc315e0f27597e14e9881e4689ab2d24dc93aca30c518af06b2d4cd0a117e7184999e0a61a6688d70fe19c659272d238c558af0912847702ce93a1656c3f98638c8f8eb2a234c9591b27624c579030ab334518285992ea334b50d133c29cdb11f35cb4a7a15636828c912043e827a3494234c678a317e4c4ac8db1028a86586599a4c45391710e1b45787717e36cb286916439)))))
(br 172
(br 52
(k 9 27 0x344698ab16a858cd17e2ec4352f1862bc17e5850d2b62bca78e318249c38a5a21643d430e348c908d711721ad083446596a304ce8bb14e53c4e9270cd2544884e8a729e334b28b511721a689d62aa6743289d14e2bc6984c97e10442cc112a5b84f8b52762546a4b715e32c554c10826b869856c9d286594a997e3349089529442c6a5a1574345cd47c47c4c89398224c4d8d11762946184f9c621649d2f1a14846d893a4635c274a78c31823445b92356c86a620962aaa987718633a9390b2c29985d85a55d27c47897302859a909740c60a3e19a4589d1572065388195e21e9d875a6626c618658b193f1d65b99910b2742d5030b730443cc30b738c1c4af49c274488559864fc578c109d40c5aac20cd2ce49d0f48c24c5f887a462ecdb0bf19a6b85782543592f5ccb39631c69391f157344b49a910b5ac2454110f5742ce85ac22c6918619036846ba629e814e35ca194f11e4ea7a4ec758af16e104718590fa28229c4a93b216182878912ba9892121a2643041e4cb30c43435cdb0e22c2608bb0c31649096a21a8b8d34540a732d0b10b53c2dd1f25e2068b88b8c12bc2bd211c623e698db04d96e9b88b8c11262dc4d90d1174846183512154c26e8f8732964cca795b2c2554c99652fe24c5b89b18245cd127a5f860845d0309d47cbf0bf30c6593d35c2066193333a4ec9f85f95e2acb09312a611f6546189e49c45c5fa1622c2fc538eb23e2ac458af4846d8ca8bf2dc0f47d24652848ccb16e47c908790c130c4c84d9a6595150294eb14f4c46b97e4543e89925501)
(br 44
(k 9 31 0x5d8d1196758539ae8f875a467246d8cf16e2bc30c578579321cd0f25a1913056511f45c40c47c8184d1a222c479271b635c2165f8d711e23e3b96e50c38caf12730c43d230b745c9904a84d1965b90222e254bb33417e4f83114e32c6d89310e344ba84d25a30cce9172ca3c85f90b21e3e832214c59c4c8b753c3ba3e23e858931032fc35d170fa38c688db304408cf0c130c65a0209529e45c578e33344387d1a628c1f87119630c9885525a24c5d8a70f220480a1a48432c21c49c8793b30d4f0c8a9ec083109f0c329cc10619821825b8ca16e24e618d74f42dd2d04096e3b86b9b621e3886591f38c1e435d1f0c326247c711b6434878cb2fc3ac1f4435311d648d0305f2dc7185b26405b47c9797e30cd109b9ae1172dcc12864c44390b19e43c3c8e31a232c9322e8f9810360c4c89652964cc9188fa7a4343992d2b632c458e328636c9b8930eb2dc2dd3b21e33c3e9760bb1c44c84c97e21c4b8a722e14e6184c96e18629c3b94132caf27423e32c7192a21c5d85797e1dc2a8790d7204619170931f44cc9d8eb14612e498871b615e3e8519161ae408bb0bf15e6191705f95e30c9d91f11645c9927429c8b82a182b284d4540af12f13d1d6518052966b93e104908c30af38c14ccd2861ae5f9064dc47d1704b99e1ae408bb19a2fc7d0cd17e4c86b89a0bf24e45caf36c22c6791e23e2fc27c484d722e434858cd132419370c327a1024f8990f61948f40c33c2dcc129c40c2bc669b6658678668b714e49d1f3442bc3e91724cb5)
(k 9 31 0x9390f2b659c4f93a254718db1a60c313e33c2d8e32ba4cca7a5e5f937057a7a4dc8096713e36ccb0db48c12a0859d61cc9f21e688532665fa3e1868b88b10b12a2bccd0d126622c658a31d629c9309d15e45c9191f2ca0cb2749f1163446196e14f2bc8b8bf09d3aca88688bf32c458cd4342742746199613132d0325e24c8b91f19a40819529caf33c9092710f30c29d011262049b857a3e2068b8909332a25947190d22e1228f8af1265fb3a131216216759431a68192324e1ec6685b22e1064588198617eb086d9c60a68632fd0312a22cb08e312e358879173524d89895b15e5b8578939869d85392652847d012a656c8590f1c625c438c310f544b09651012bc9e98213a22c23e7592729c6091726630d2d0619a22688693d29e56c558ae97e45c6b8d311730c45c6b95130445d430e313d55c4d07122e5a93715d07b45c5a891a8249849a661a621a4993142c304578c312e45c30cd715556c3053715616527a25460a165ac558db15e3ac6b95b2663528097e4350310d20243c938c33444344f90f1c642c68a7626e53c45c7115e48c698c124e969371d61ec268930fe294259572665f8970971d654cb284eb525549e8cd0f681838a2e17c398811164ec9384c4bf14e2acd7067a6221e4e95e09542ce305297e8685f82d85297e388931c6304b50cd26235c5796e216644498af12a6981dc9f0a317c408ab21a45c9387112a2946786b96e13a3987592716c1dc910fa22e25caf09a8080dcb70fa23c2dd173526748687b11649c808759224c44e87321e33c538e327668a3e4c84e88f9d613e5784ea7624c49c659b624e9981890222c274538bf13662c8b88f30cae83b82d4db2bc6989b0af30c2749305245c17e5795721648c8b90112626ce691f1223ad0d2644344d09524ec086089235d15)))
(br 180
(br 52
(k 9 29 0x4e8c30a10d72546711629430d472861c444835ca730443c6088b12a7186092625e254d111f2065a84f45aa3e668878db1a24848a9371122d4669760cd4bc157344878a53344c8a11822d44e95d11e29ca1a3e8596f0b514a0d347ccd08b2bc4f4d71154ac619034ec216618608874ac4a9370c136c29cd113743c3046b92b0ee13c4c90312a61c52a3e11f42c618af1ae668558b719b0872d50b21e0870ecc32962162d4cd13d36ccb10321e928a090f09730c9091513a3345292516a22ce349c4346d92521656c43921186334818b189d47c504989ae13235c890cd2541a68f92b24a1fc4b90d1326897e0d11122645a8db21e2bc3d99a306478a124aaa8449ae1ae4e8a719f50c4d8a558c2fd0d12762c13e2fd6330cb096f066ac629d4714b4ac50d1545c13217e40c2ec5a8831122fcab2be34c9f47c4589b24e4dc47cd71212bc6186084a9762d4618b745c65885a861172bc6da5608d97e5d4458931a94f51f1b62c645c4592a2349088f93a2bca18cb18140ca70b5454344658b717645d250bb17e5282bc2d49947c438950e24c429d4b099454454db434eb)
(k 9 31 0x1551610a7494393acc8818a4e2047194a15c5b8d119621a6693d3521612aa4347591f6258101e92f624189532544f4450bb07245c9f22a22e4dc95875a3e14a18866a4e19a65a1624a47c8689295521a1c93d352345650d123427a2c66684525e4096115e0e407293b72594c1127093b0290886a2e21a8d925196454b2a821161ae4349599a47c1c8ab0ee1b44089a24e294368c11462eca102a8c134481852a4a5ac22d0f22a9d80af0cc6b8b714c3790d242c49410da0ae4080f21e19a8589f11a1144a86256545c8a83211229cc882d89795e494938730bf2ac27c5f9ae206618619a226c2fc2fd0329414e61942135310a536c2944c4d718627c6892521a45cb70d70a547d3b11f34c47cb504e8db15654c929b516e1cc4584d3024dc85a622844d91f27649c688c138c30c868af12a4f44f8a705293a25cbf13634435cb709a67818697a1e38c75857a4e35c33c42c5197e55c718ab21e2ae5b84a9261562dcd109a126458ab868ac6868b19a617e1a65b8a5316645171172bd1f11f4ec20624e5a8af47ca5a56668624af2b622c4993b1c626c8f8db19e2551526428447d032564548690f10d2bc2dceb10d494624cb10b2ac2d5170b734c1b65a97e16a2ca5287219a468c492a30247c2fd6130441))
(br 76
(br 204
(k 9 25 0x608c309d544be95d19e4b4b28b716a22e29e18686886a022068588790b16d512ea49c4a94a4f43482fcaf0c311b2fc95a0622e9686d10222c30c6b10326c1824b46b49c4545950d3ac2445d0af0cf40ca312aa085f93d1362bc678b524c54c6b8c330e51c4f8b72164fca192712353c95881a2e21a7590f334216a790d24ec886690d29e4bcca8a70bf2742fe97a061ae9e8a796e4043491724e2544897547c12ac093d1b622a9794203ba3e5f93d0e626c8d885a5617e538868c624e35ca30a72ac6185390f2744d97e56ca387d0cd47ca1829c9b92521a5f9d613a6b84e8a72bc47d010bf0ee67a06206408188c1861aea818d73722eac089baba38ca50cf22c27c5f90b2dc40c216528668ee574bf16e4988f90d23642c7596b05faba2dcad9472f6624a0b6a4045391533a4a838c5b99e21a5f9553364f48085793e35ca991b22a6d840c8790b25648c9d27a49c45840d0f256434c310b6d42fd4111f6044a91b22a5746910310342c2bc9f26e47c4a87f1b650842d270a88af2066b86b8af0fa274bf16e17e8d8bda7a42d1f2fa15e87840d0b2822ac578c33343ad231b61b67185b8db10222d1530531)
(k 9 29 0x3350b47c34885a3635c9190f15e29e4dc4a8db51c4ddc11754ec4ac578d71d6c88a891f0a529c578b53826449d99543430ca11c624493846c87a161ae294be91b21e284254ab1163444884a9753351f11b2dc2fcaf24e36c2fc8d9472fa22c6b8af2766182bd1f6843452305f92b12a344668b742d410d743424c6185b9a24eca090b23e71a6219a47c16e2bd5153c488932ba236a092d14e21a13e9889111f40c8593a344116988d12ce53caa9862d6334528c32ba5944493b43c40ca391f49c4ec8198124e5a99e1b626217e8f92710330c9d15e9897ea894b28e38c4354f1362dc939812de134aa99e24440cd310f344be95d2ca1d6448988d150447d3b0a7284544b522e92830c3b8c14c4ba89309a262c089b24e5f44a9170d2302a095d2ca8a829498a1a0290772948697e344ae87d47c6793b0a349c1849524621a5089196a186a583e9b626230d150950af4bc53cbf1b68b885827cbf12e49c508ab16e4ec57a3e1ae458d114f45cbe83d8579d65ac5588b1464ec47d270d652c968d11c6aa965095a2e6d88b98618649d1530501))
(k 8 26 0x1414dc9fa3625c3355524c5089f25a32c8190f0a12bc43d2524e1962fc6095b12f4344bcbb29c33c93886a765ac5392d17e4bc27c4a8d118249c9b8cd53ce311b3ac0b75852729e644ba94b2c62fc9695b13b5444dceb25e8589b875a1a2bd170db2a224c9d89f13b38d2b11b20649c4f88d2d618212a8b94e644d714722e4347594145435c40d3b0d75d4334eb216454a6a4210d334434d719d40c35c8127629eba8c8982206aa852b4221a508a88eb102234659554943acd111b1a49391522e25448a3e16e38c8b8cb0d736c3581ca5e24e678604cf48445ca79a614232c9b0a113613e578816a41265a92215e4a82d52115616a5794a29e14e5297e09721c5a92321a45c6d8d317e544909a201bcbf6051f21a2dc8a9213ac22a938af50501)))))))
(br 76
(br 90
(k 9 34 0xaf10e2fc758938bf08711e6b83223e028479c617e4d88113b30c434594af05b46c10d33caf36c2fd0f22e15e61895a1652857857a3e38cc1047cd7224254af0bf38c4d85fa161c661861a2a3481848d94b24e5990b1b64ec15e16ca08831ae404978db17e32981272074cf09d1a49105193a117404c3302096b193d13617e8592312f49c3f861a361224588691b22e2d9470d717e6082753d1a4304488eb2d28f86095604e91e4acc318226c4a8b32bc17e3491227a6d852933041a3e6b8ac92e1aec092f0d7254404c310b2fc4ed1b1812bc5a48933d0306910e0d2358a312a36ca10578cf24a4ad3b28242c9788f12215e4d8bf24c09f4f44f51b30a53ccf2562ac4d94b11f28c4dcbf0c645c1275a4c0a3e25cce9852e6684ad95521eac90d16550c9993925e27a4e99e2ac5184e8eb2fc1164ea560d6318318c226d0304e88b40c8591217e26c5590b025d1f2749f1a42fc5990d0c645c5189b15656c958890d28a8459c619e35c599272b25448791722a38cc306b2841666792610d23651c8b92f0726b8610ba5448789b22a15923e4187b2fc558b311f2844ec9305d2bc22c891c66097221640c578858bf11f17e2bd0311f4bc45c9359440c85a8e17e9998905348ca089b09f38c38d2b10306b58c508b925653c9d98928e38d251694e43224f8af2862044a92543c4ecb188fad23ac8593f14a8682dd0b0d740c9d84d0f655c42c6713f4cc618859c628443caf11224c6d8ac90f15e35c5088929e97855a4a50447d2b16748d3d11709292f4f48b93b21a87ae20eb1568f85d1361fc6b9651c61346d8a10bf24d510a8b126649b8579ae1267592b23e49d1b0254bf5a48d8a117235c254cf2a21266d831184cd)
(br 82
(br 97
(k 7 22 0x6789ca023648593f0d6508a71714044d85b2662fc1dd0d0e229e858b912522d1712f19ea1815e80a2e55c9993f17233c9d92d5645a53110d17ea886b8bf0f24e867a1e19e4bc46d2b11b24a6b9590bf53c53d27035d0153d1712743d0310d276718a79432b64ec8688ba4a46c5f92d08b2847585f95e4acb3)
(k 9 32 0x519724dc35c3296b434494db0ee8692d24e15e8d91f19a13cae8cc8830b925c4795719a8199e0b935c6d8c614b4353320224419e818db29c4bd2b09742c4bca910225e4a8458db1a44d88d84b9724cc4d88134c2e48d95621e6c81cc4b97226c5490145c29e29c6997224c5590b2023647188112a36c54885a2e3d805d42ca7a624941190d18540c4989895e262da840b022a63e814886a625c4a59232724e88187d0b62bc498e22e4cf09b4041146c8810fa4c44a8eb1225392b0f62848b9660cd26e11f45c6b8a72241989b99e044508a9166b295321e22ec886797213745c8f8cf67433ca59330a21e4c88b29120450d092aa64353111712a36c4cd0d246808678d926c2a453cb3112434968b58a915623c86a3e2541945b0891a4538459a62845ca1605b33c928db0cf46c539011421a4e32dc0ab58c319d65ccb58a312652c7193f2864c42565945194b27e4c50d2d680802729c9588a50d1f40c4dcdb19e1b647c548cf28a26c47d0343c4c48688f9d68d83092a2ca47c8d8eb1254c4489012cc171494a28ab1666d4d095907a2449c99d0f64ad1f26224a8d99b12aae847c52d451a624a8194f1592a4274b30d33356545c1653aca796347ca38b2a366b4ac90f09d45c594db25a4ac4a9014cc15b40ccf03d46c4488d8fe4ac53ca2a1e1729984495e21e48886a7223e4c4690f621e718ac92b26e53d0154c0a75c51f2ba50c6d85f16729e4dc4da2e29ecc8e30d74945490f19a2c62cac89255a40be56cbfa2e43c66895564274eb0310db21a4e9592ba9882f9394b458c98a3623e4cca794720259c6b8cd24a46d514bc21c09747cb197f2e6a88cf2de54ca593327e3341dd0f32e45c43c98a6e23c53d0d40c28e5395d3aca184c51f25645cae96528a548aea3628a4cc8b9434b40ee5189d16e45c809661124049542cbf))
(br 50
(br 92
(k 9 24 0x30e53c49a1e4cca188b22e5b8d10972fc5ac6914e1347189308745cad92f1ae0b745cd306097e45ceb47c2622fc6b8d31d656c97a3e9282449794b2668581193e22c938c31ae494a30d108327a53c3ba1e30c998eb2b638c6989328635c4d9254ec23e5b93d0f6594488931a63ac9784e99e9184592f27a33caf1312a228cd486930a5c4b292510e30c9d8d715e4f51b04e8a74c417e9888b28e87867a8645c2fc8b9474dc91891a660bf4f4b49310c650ca789f0ba4e4ac8932666b822c22ccf2de9e94f2f628c28c7b0d746c1aeb287b2364985195e66c27c5d11b4bc1ecd309730e43c6091712613c51a1656c35c4f9d612f19e4c49b83b94ea886091221c488ad9a64941ad6306943c1dc9327a2bc29d1b2fd1f40c2b2544d499911628cb493e0cf17e4f8eb1128f853aca34c28ce309a13e5795b12650cc2a2a2620af2e251493898a9e8193347c9c95d08b24c7186e4c14542fcc32464942a28185b24a4cc8a9711d638c49a3605fa9e4c4a5a0650cb395327a5ac618eb2764946b91b266454d309d23e2249288b45c13a8189f216216c294509d5c44988927249417e24c8f8ee8b8d20bf42c9289f2361a4d14ac3041d6454718ee2bc95853a06494269462b26b9171262b6a58608b742c42c7190f0b66181314549121c9291b0720942e9032d25444e99e0a60b6608c316528c2e90b045922186358af14625c4ea0619ead8930cd89d47c6194f1262bcd74f4b3)
(br 96
(k 9 32 0x66480aa209d1dc3491f17e5396b11a22a47cb75d40424eb222cc5185986916c47ce30a71151b63495e0e314e42c6b91f20225d754f4274d110b5740af47cbf2ba0ee5386912a36ca5b3a23e23e6b9a533a30c8d8e322a186166254a713e5786921649db90af2ae56cd89371ae51c8d9b90bf42d411154ec2fc404ab8af08a1743c91538a3488ab3a6d49d83d28254a62372675c930a312345712ca0d747c53c7705fa028a88fa4643c8b84550b08317e808d20f4578988af1151dc8f8b39333ac1a58522e35ca188091f4dca70bf20242c879c632253c6195d5c41ae8f849c2340c0a90f22a30c2753b0d710f30cc88951462cc8aa7a0f65784e8b622a43c22c69202254e316435c42ceb26626c619c916e1a4d09d91c643c32e35d3113630c1e9c9342765270a745d9d0ae9d64c43ad0b18668ab22b201dca74055921e8f92b2824c45450d2163128a8938eb2165044d93b36a704869311a4644758d12824c480952a283b94b0b64bc6193b0a73b2734e08809860f416aea45ca095d2e2594610bf2065940d2618eb29ca28b2a2e1d6868a2b2211f2745b08738c38c5f8a726c0ee4e91728a6b8a28b2a065048b91b2bd6902c91f33a4548d95e4ec9e95707a40ccc91211f1646894728250c958611124052d)
(br 104
(k 8 25 0x5985193123653986146439b21869688b90f5140f2618b6166718166619b24588d90f0b64ac7310f1a44a8db04f34c45c364358db29c970969864f86795925638c699472662248087328a1a42ccd94ec24e494c312e34cad9232364b425d371315148696e1663e8518b33ac09146c772b25f87592510b4c4808db1c65c4b487d13a1cc5b867a7654825c564eb1e49196909121c1180a6258873aca990f2fc71889087364124b72e225427246c914bc398b28b71a42a25f9451a65c4ac8e31121a47d47c3ac93)
(k 9 32 0xa72bc498b30e217e3486b09991725e55ca590315ed49152464accc8e340438c7d29e4ec405270a3166494912161cc4d8458670db1154bc54ce320646c2cd1f24a578338d624a6b84c4af2542448aa9612226c3e88aa4e518808b30e4404b711b1361f48a97e6785f824a8f97e539031261f4eb08685ba3e4ac46d3d06929c4b85195e40cd721e4bc3c87d1220a335c1b629c4885b0e328c49a6222a4345c52f23628c7d1311c424c48a7a224af16e07714e9890e043c7d2ce57a624b41485f08195e39871087ace488d75642b6718d711e20c5392e4cccf0d72b24049b92f23e1f4489d62b28f8ee699030db29c5b8e30be1bc3393321e28d4f10d52c85898a3627c3585d5311a61c4971010774c48308f594206988af22e42c9991b14f43c91014e51aa21a4c994347c4bd152d61374b4a59432ae4c48a93f0a347d0d10d70428d650be2dc9988a92b54c23e98a4a2625451b0c27582bc4f99121e42c539171dd691330a353c9e834aca42cac898a4a0ee87897a2a5c43ad6906c16c3583195e34c8b8d70d72dc8716915e448a595b25636d3914106b26236cd72164997e08a966578bf25e1b4518598af0d64bc348b603d90d24a3ad4f29c45c9389394e4f8a8a560d66b8ac96611e2585394621e4e4929172561ca061ae5b88b12709153d2d2d26193a0e30d628d3128e204978a715904ec4d92a578d703a0dc28a621ac4188f10f2ba5448192523629ea09232e2614c49652cc54d3733c23e98a8a05986b30cbaa624f49b8e31ae47c978950a435d2b06146149b1225989d1524bc4a93312e1cccf42c2cd1711715e6985791f1ae5949c9511c634c9b89d10240c50c4e88b45c85a0226e09b18349cb324a46c8f8d72461cd3130a2bc5650127a34cb706306b8871dc3193b23643c2d8972dc40454916244978af13638c9e92b12a1c4690b7224d9))))
(br 74
(k 9 29 0x3f90e224719a147c2dd0b3926a4c49391d651421a5796e24c3988b33238c518c4a1a54c9891b2b28f8372b486991b16955cb89414f49389b0625b84f9c685857a060930c457895ad22dcc110f22e1ecb891b282c099a17e35c5b9a9286434959451d64e5330579270af43c4c493a3666866a162fc2dc578d721e4985793e6749699e0d724e9e87f34228c758af2724b46794e11b334819450e63ac869171ae29cab04da625987d15222e2fcca8cf28a1cc689992460b28682bc8699e3e81e98928c6985bab20b713e54ceb27e4bc40d2707f2bc2bd1703ea3e29c9e9ae2069d83b92f22e2bd451c622447c8591724c8692d3049ca0211e0d65a48d9a122e9381dd1f35cb8939276202499331c642c2bc6b99a344a1047caf28242c818cd09b43c9999e2ac718d31a26c8624d728223c2d9a912648c8690f216684558cf17e28c4d8262b4b72304a79273341894533a4b421cd91013ac9c8334b71a4610579365045384511a204308490da1fc21c188770fe5493302928e5187185d0af1fc6793314643cbf16e224498ab07194f28e5789f15b1c63b8c097e372302ccb7a2d6565450af0c4148498e347c1f4a2ae22b29d88930429e8f93b0b624ca186b2b62249582bcc138c4188f22e2ac730af2844ecd31d61a515)
(br 34
(br 102
(k 9 29 0x9327ca797e2dc409332763447585f9ae2166084195d2de2fc6095b11623c6b8fe20628d2b0a338c9ca3e26625c4794b0fe1e41fcb743c2dc6ba4e21e6181350b0d12fc9c88f1ae49cab02fd1f29e81989262204718d12725049d8ab16e5c5250cf48c24caf1b613b38c044a9a3e24c47d371ad2ae85a1a21611f6a42fd69544408c324e48c878b71b63081061065f9632068595b0a31c46b8eb1163043093947c2dccf1861a240cb9028c174d342c678b92ba8f89ba0620c478609ae17ea18689c616e2fd0f2e24e4a0886a6630c6b027a3e9d840d1f21e9285f843a3e5785c8869c64e5231231c53521b44b8d4a8e5744583d2728f8e315e43c6d926b2858c5b85ca624ec57aa22a2be95d15135c544929912621c892ae219933c6888124e30ca0a7a15147c5b8c209735cdb11f4cc9585c89595e4f4e346c08347cb719e50c6b8af36421a9b96713e53c928af2ae36423c564b90e22fc595450f222c17e3b8810e213c4b8870be23c4d0bf0e46081fd6527c58caf0d3184a78eb47c21c458810f62344f86c8fe23cd72561f517)
(br 78
(br 92
(k 8 27 0x1ae4f9151161168690f0d73049986b86ba0625e4495925c27a8fa560f620ca70d73ac35c97a2e08722c930c625e49cd10a71167188f83b93e2ca6096616e20c9790f14e27c3b8c10b651816d0f1ae4545b8e319e45c4187190e1a4c30a322e10e6795e12f1a22bd1f2764cc5185792f45c45c8b08733c5b91534c11f4c4771c630c518478d62249285f25619c1ac51883344c488f8eb1b46e4c89710be43c929151f44344390f0ce5aca582a28f8ee75ab22b242d811ad1840ee0d66b92e18cad9372860c4b793f0521343587d3acb188f14f21c3ac8947c61812c3943c4c51b40c1a68184b16e2b28690f1c63488f89f06230c47925112b4868868a1635c9992602553cac8931868b83ad032bcbf)
(k 9 28 0x4548f97e1a622e6b96e3523c86c95e1ae9e80b4bf42c918e321e0b39ae4ac9291b21e1e43197e1ae2fcd313d7045382e28692b23e494bf11734c309d607f2fc458a72ac2aaa085f9d6434308d5aca4f4c29122029c88fad2202224d91a42248fa4e2361ae69a76035c251b64bca093337a38ca79591a43990f5540d727c8188b1468f92d23645417e5644b9431a517614504e0a1a1025993b3042fc09f4f49394e14e559390b22bc27c6309611e2fcb709f5a46910222c404b3106618598bf186688938b29ae3444348799918234c5783224e91b2233c5442a2c4b0a26ea09c11894342fc79117404545590bf17c2fc95b2210e938a9044a3e928e321e0bf25a759a224e67869a7613b4ac3acbf1a225aac8e330c2cc53a7204a04a8f93b24e4e4868a8b5a5642fcb305930c8a843a021e4af1f446c5548791536c2bca32960a706c1894f2fc56d3d0af2d6ac8819561ae5b85ba4e17e608679b215e40cd30b31031672cc9794b2868788b276206928bea5617e2cd1b159434c30871a63025f88d9ae3644f55518242d412362fd412d64949591f0f627c618b715620c47d273221cc27cd30af044608ada760b2498311b21662fc2910d07569059a1e33c3b89323e2a4558bf1826882cc558c4812d95306555592d25f97d47c4986995e06c3994111f48c9290d16e17e8d82bd2f45440cc33ad31))
(br 108
(k 7 21 0x22c3ca62598a70531ae262718da14e6986184596e0da3c8691ac0a52f0d72065186b93d35d1f0d70743f88d26e45c22c6921e13130ca70a74bc770538d1052618221ae54814e989864dc8f8a914f27a494c185303a0b4b333c2cc25caca4e34c53cd70b34f41a4a725e80835883021d1735cb71cc1ae50c719450d21b4c325645c398d11c449c6b8d114638c5991f2ac514891312364ac8b8d32021a46b8a925e29caf)
(br 158
(k 7 18 0x14635c678ba2cc689152e4168811b61ae3685c98622c6d1ae30c978bf15628c5b8679162046d89f202454d30f210e3f8690818bf0670924f861b0a50c6897236c4989d92725627cd72b22065648599920228c408b71b627c8a9a61271c62246d2b24585995e1e497)
(br 54
(k 8 25 0x1910eb22447cbf07d4cc514d71c65641c829c5597e206618d725614f112819a60891dc958d328c49c5b2724c42fc878aaa1634c51d1b2462aa46c999593722dc9190f3042fca282ea9e112b194b26256429cd71868693954442cb311f169224690894ec27ce308922cb911f24e22c558c333238c17e1fca592f3ac6d8d711638c77276434a2a022824052d0bf0d7224930710bf4043e9521122fc3b8791b64b4498a30d7404cf0b907328a0b44788b0fe33c4b8869d68193b075a3e4490b29e0bc40d0d24e4ec25ccf1665c9412721fd65085ae20841e8710a76a4b49412723b92d1260d31165c8d20539822dc478771ae22c42cb49a64e4678e32e44992d724988db2023082e4bf1120a72fc4494630a678791b61fc6988b20224d15)
(k 9 27 0x5790313e19c969572fc6b91519e1a22bcd30af38d511021fc352624af2a41cc9716672413c1cc518d62a42a451a3e1a2e487f1c622a4391a2621f5010c30af1524394b0b9454ac8a89ae1444086907d1cc5b843aca1fc45833cb934c49098a2a554939651d64acb49590d224c968d116e544db0989664041c6599a22fc698c3061b12a88a8ab21a4498f20c33443d025e539671dc1525788f966718811261c69b94b0d6126298809ae093454db0db10156517059a625c4c88579b655438cc343c59c978811521667187f2961c66d85cb9222e7586b2764dc9388f9ae5052b1273441fc43c2384a16636c868933828a90b1ae5f8fa594b48393041011a23eb02644de94524e5f4305412ca0c4b49a92721340a32fc469251f5a92721cca58cf0a334c86aa25f4c49c92ca21cb489708d17e34d2f1825c8a596e22c890c206ba8ad49990690693446b90d0bf4056527211b0c43588310e25c859721f49885c91230c028a1294f47d6555c27b221f4ec9cd0b31ae3445f8e31125f5010b49272765651f1c64c55510b202e085ca1a0d72e4689011c62bc4492d0e438d41169202959820e30e64b49d89710e518931022cc28cc31122bc1e8db0fe21623e7593b28a21e7553111f4dc2bce31866085c8b8982514bea1a0c34c501116a88a792b0890ee3ad1f1b622c8185c92e27c6b88ba664946185587596e808af34c0893acbf1a61a4d490f27653c25d390e21fc719270b930c5c4d49ae2aaca9412624046109795e404a586117e28c618d711222c6999e01f4c1564a297d16e1c49588311e989a90c13825f8cf2d23ac698894545d))))))
(br 150
(k 0 0 0x0)
(br 138
(k 9 28 0x23e5f85f91f1523d88b13604f4bcaf05f98924eb39c615e5584694615e2e42e5311d659898a961a42a4931674ec2625c94b2dc4bc5c87730c2fc5b89d25e808c09421862dc9890119e27cd316912f1d6548d321a4cc958b721e594c09170d2024a292736c1a42bc0c4bf382684559512d234c598c3372605312022e825e36c2bc3d0a23e94b1462fc17e98a9e4eca89850c2ba9ad0af1b628c36d812ca2e85c91a29eb89453041465f88730a25e2fcaf0bf26c2fc5d1673ac28c5f89b2661241e9c649c2a5170578a94c4869171d66d85c9a64045742c8b913614e8088b22e27c5184f8ba6084ec575574c4808a321a61ab209f30c5b98523e18633c5989153c4bce325628c389b207721cc48512a46d873246614af1d615e6183e93e0fa388ce91213e5c96507718649c3f9431b63688fa761824985c91f1820f4b70c12842825489a0a08426091a0b613b12727d31312594a09852d2234af2e215e5b8930da2fc5c8c333c698a292745c53c7189f25629e27c5788d25e4acc08aca8628cc30e2224d90d91671668b86191713e514c119e1822cca912f1826d8bf1d68084a0f20252cc3488914e24c5c9825a45a44d2b233c10e6192b1b42bc988cf11a5185b84f99e4e80a86193a5f84f9a636625e4f95b1561a4449410b318627c15364136ac8b32ba174b892213e2843889d2042743052736d3d)
(k 8 23 0x5c88f8679725984494234c6688786695346c619a250416e2bccd14633c538b3246186879b20d915e9889b2ca5489386ca9e2bc5a4b8a3614e5f87d0a92744d83f8c31526b86ca7a186989330cd38c690b312745d2b0af2824c49b92b25e53c688d317e48c9c93322e6d819aa596e2cc4d92b1b628c548ab17e16643caf0c335c9f02cd312bc6688f8d145c9304e5172a28f8b31867586b9aea899a27c46caf1468f92725e24e2c66b94112e28c49caf4f42bc6ba9e19e334a093922e35d4b25626c2464e95b22e5a49c89b36c29e5c9662ac29e9e98611f2e4a126606ba3e17e9893a2bc4389324e45ca58db186758758db2962ac4992b1365a4999521662acd940c2748197329e224718d915248c3e93113134409e8d9b62366689f2724ad3b))))))))
(br 82
(br 128
(br 97
(k 7 23 0x12e9383c9b24ec458610e250c478a107952ca384bca71a45f83b8672c26042daeab38b313a0ee53d7d0b32bc56d0316723c2bc9394214e4bc4d8710ba56c4796158c4bcd70b392223c5797e0b31e43596e12e2bc6b9168b895946098a064cd592c214b55d2728e10255d3b0af50c50a4209f1a42745b8bf14622c678b342d890bb0d24cc6b89d2a22dc8193b26233c5198943452440d3924e4ad2d)
(k 9 32 0xdb60c4d9af0722443d95723e28c9194b2064bc2ae11a28caf47ca393b2a24b4419372064fca59b250c718b191e1b24b8a289f20618c358833651f0e62744896b12e1b25794b09c97625e13e339b223c3d99945c53d2d08fa8a4c4919872ac2bd0d06c98921a5d92f24652d590f23aca70a59b25984f8a349c95893a421492dcad94b25a53c8685ba8a1ec9784a92f2966c93b0d73aca192325638d330b72664b4a592f42c4e4308a4aa627c112184c087b1740e45327e23c5b99513a8b830a5a272578225173022ec45117664176274a387e2bc7586316627c6f0771aec489c9176442453118723e17d61dc111f45c4bd9511f59cbf8b7262538eb97d0c25849696b38254cb28e232a2ce3c8b5aa25943d9392a60f24a8b30af09f1b626ca584517c478b70f68b8a7946ac8ab9031034c430830a7254c5d92d13f2bc51a4214923e2243fa8a35c3d9530a61174ccb73323ac4cd210724c41a5891c654851447c9129cbf95326e24ca5875a5a4ac4b93f2662fa6451711e1c4598a31312a50b2fc2bc7d0890e32a45d95924649c9d8af126284b5097a3e2926249c8b511f54ca58bf53c47d6b16b08422c8d0b32d69382d47112236c4086d9121ae4589b2962fc9f05fad6908276c491225d0b10310b4844a89714648c5788d2b20a4598de28a23e9389315e4fc8194b29a66491891ac215e9696518168459c5f94b28a4b57104f96a908b093128a52486aa615e979521162cc4f87d1021bc148730c2244a586b0ce2d44d90b17e2dca704a9032ae8f90b11f2ec5994b2ca4bc2bd27364cf))
(br 108
(k 9 26 0x47c5988fa4a0812dc5788b16524e55cb310324e9b85b8d20942448d0b330c958a590329c29c9d9312551b11f57449d4514911f334938a333e34ca59531ae4dca1939186a784f87b1765bcc993b19a524a19530de49c4d965186ac88d84dc66ca710e46d0310329ec58a91251acad96728626cbb25638c6b8c34bc2ec6189b25646c698e32962dd330a22cc9fa620bb4c5512860f28f853ade2a4b294712e25e678a7ace1663388f1312b25b8aca6623e4947196725e245270bb2bc2eca195329e1ec951331665949794b0f650c2445b94319e4bc4b88d9762bd2533453c13e8f9169d8494a781e0f23394727622cac94330d0f0211662ba0cf2e428c8796e5cc5088f53c558bb1a911666822cb318453c9515d17648a3e2c21e88789f0ee618a4a8652c53d2f25a1868d92b266858ac897b0a56c8f89ba1626eaeab2224a6972292be842c5db525259908f9721e5432ea1ae5654b12a23e11f5249f2ca42c349c13424e4da87b334296a488f95928e2ac3484111250c8599a595810a39433346994917252c97ad20b94bcacae24ac1a62dc4396927e1e4524cd2ba8f9592ca578969860973352713924e4dc5d92b11217630c4b8af1122dccd1696e43344f14f13e2445d87b1024385a44499a21c5097d0a25245d0f219a53d2f342928615a90c2a3e0e4579715242cd2b0cd1045c85d89f52c0b73351f08f4dc5c8d215e3d8a59865940a2a495d266594478c34bc34c59d9b2862e49792318652c9b96553c0ca85ab2a2834c8714e56c5597524e35c2249f1761a64a87b15e4acb88c358517)
(br 78
(br 156
(k 7 22 0x40ccf21e4bcd717e35a9e5da062d42ec9f16610e3d8a7afa2acb48819162b2b285f94f43c21d3b47c40c9990f36c47ce306112243cc3067a1e9385ca461ae2fca69692c224c578ab10e4b45994b1b6494618e34ac565210bb28e564a199b2c223eb296f16636c998c325649d17)
(br 184
(k 8 33 0x5219c8b88b0f64fd1f19e51cc299124628c4694b0b9a3e33c6b92328e9796916624a90892a3624a9d9722042ca4bcb950c2428f93b15e2d4b287d32206b9721ac469210f62d48db524ec3e8ab28e2bd0316636c2ca5c99e22ea188222ecc8a89232365fc9f9c129a4ecad96732252ca38db242c481ad5927687853d0322e2bcc31175844cc8fa5623e7188f9172d21ae9f94b1af4ecac88fa8623e8796113317ea39991171365d87b1c64aca910f24429e2fc5187909f52c4583989b0a62343d89311645c5b8a33ac4ccd30252ec0724f9862ccb9102644968af1572969d8db05fa3e30d592c22450d)
(k 9 31 0x2ea0a9a4a8fad233a93867a7619eb097224440819e929ae4ec5f9171d65494f04897e5d82e4bf27649d0b1571ae4ac538b715e13e42ca797e12e55c51a060f2598911029881a43ca6249c9d89295222ce308429e5a5611ae2d4539d9382644389b622e244a792d20623c958ab15e2fc1c86313e204d326609297243495a762fc9791728618cb288125a2bcc32a266423e1ecb28912862046d84222c5446788b16a26c40a062a447c878d724e2a54f05fa1e9982dd1f2b6114409d945c47d2115b262b0838c2130c16c0a6539510f62446446b1162ec479432b661454a062d4ab85987d07b2e49086310222c549d930a3ac5b8ab1768f93311f45c4ed2d1c61724985f8b934d0b0cf25e24c858bf0a94b46451f22e1c43d869976154408b511f35c488c343442c24449a1e1868b92324e21669853c4897e40cc28b51d64349393b47c4ecd711f17240d333b234ab22c240c958d7224206a78564ac8d3544c097d1c6a797e2dd1f1562b2408db3322a253d0f02fccf27c558815ac2248784c51f27c869992ecb089ba4215e8d836c6922c16e53ad208929d2b0bf08f9125d96100933c878910426646b9310e21e5250449ae17eac90b45c33cb312513b47c5d8b4a8e58443d572b64842ca5a52546c47d1711f4ac3d88793b42ca910d302244878a325e25e8f879242224a88d34cc14e3490323e5644089f26628c8587b10b33cb512124a46cb391711635ca38b31c64ec959862364bc34d171253ac27cc30a72b26b89dace4ccc489292f2b23ad511c622ea785385458b2ae4342a85b90e13e6bab223455d2f2fa0cab493b0871ec1465f97614e9283388f1ae40c4593b1a422cd33024851f11f29e9584988da76565612e5a9)))
(br 168
(k 9 26 0x17e86a923346d89f262c4b524fc9285cae25a45b8af1422e26b819e185670bf40d7107a64433c81092172b48292a79311d6818b54bc5c4d70792846683e881946c392525cbf2763c8491562dc5c4bb0bb204524b32d21a645875aba2066b8a10613358947c1463c8435455c4249691b619e45897ac62d454caf1422e2284c327648d0f0e20a71dc458868a31d62dc3346793e664b48ab2040de8197e21ad085110d36c5aca78bf43c434b510d21e99853d2f19a4b44188f15648c624bf15e38cb49990e41b6a78408db14e56cb49370a2684a99331568186693e17e47cb38b727e664699d60e525053a0659c759720b934c5096b24a48c9d88b13e2d466a5621a204998b925e2d4d722417e40d1f05123e8788199e19a9f93b10d25696859d1f19a36c9d92d30652d6303ad1f176224af9651b68193312e2d46695b2ce35c71a5e48d39029c698b726e3345f87a4349c833caf6a4998088d32e4618f229e2d4618e225e96829cbf0f62bcb8933186594968412722d438891a1a154391230b947c1c4988720e2188bb1a91862d49993b42c1e4550a222c47c1103916a2e46188b1762d9811a94b4290b921a04a9881117453c698b70cf43c618d718543423ea7ae62464d886a5a24817e4f8a347c4b9231312bc9698516e30c9990d19b2e49c87135232898902ac82042fc618f248c9da1e42c9692b0494bf1e429d4f2763ac71825cbf42c4584f96e2925d8b51593351f1ae040a1ea4885a3e50813e618b326e33c5fa1e262858b725a4ac6b84947915e0f2698a11ae334204bb47c5ab1207943c918388790af142698b50f68f88f8792043352b07135d0d0395a4210eb0669b64484499535c958bea661d6b886b972166ae83b95730c4346da76186495030248db52414e8f8bf1e46b93725e6549195d4c51b)
(br 152
(k 3 3 0xc31dc4595d)
(br 178
(br 48
(k 8 19 0x51ccf494ce9910cf35cb0892a764bc46d3325a48c22d0b034a922929985113b42c1e5b125a86886819a86a922cc2899145c4dd612464b54511b27e43c5c861ca596945c9190f25a2849d9734341e4cf166b889da720b3495270758d32fcb9871044875872176318712fc678ee65c21c8b16e2e65a85f96624a43c6ba721672cd3b13349d1f14719e36c5b8a3a9249c87845d4924e2cd0b322246998a485f94e33c5995721e2dc2fd0b22e16e6997327e8f92d53c47c4d92f1b61ae33cdc8b949447d911d60d24493b29e5849c89ca464b543)
(br 68
(k 8 26 0x72144cd1690f61d61c9a90e219c5197e17e1e4a71a923e684c096934c38cb703d35c5b8bb4dc5381e8ab99a60d1f33a0eeb38a12861166b8b3a5e4346985f8cd18c2a68f93e092a92a392321e434db0cd14f2fce30e329e51d61012a3603d4950329e19a2fd0b1c6435890d719a695331a42a43c8a297e24a2890d2662dcd099e1251a4a28a327649c6b8cf3526e457853881a4a0de548db11635d8916164435d0d1256049112508f8391421e8928a2c492d246434525170b717ecf8e30e34cc5156111f35c43d3b0bb33c9387195e13b1634dc97a9249caf94b27e56c8b90d3422b6cc96946c2c647d172ce53cc48e314e1149d96113e36da90e323e54cb399121a2449293329e2a5816c414429ea491708a25e8f87a18c10347c696a42861e8722066b82dcbb17e28c9385119e38c35ca90cd42c0f5a14dcb508b01897e5d833c698413020488b624b90928eb45c6792309f35ca288fa1e38d39)
(k 9 24 0xee5d8a90d724a9990f16607729e5c95947c1a4e312242c0e4b515233853a361c4879170fe4fc2e55925a22e578930349266b8a79c616121a58ca9514bf0691252443288b34c1a6a48a924e2e4490b913329e07b29c24c6f47cb092d2b21715143f9a10e2584cc9c11222bcaca2e5f85fa4a4ec9388b1e40ee23e508d24ccc89710a215e2fc11a8f9690b538c2893e05d9224cd4940c3887216a6450b11750c2fc349690e22dc5da1a0790e44890b10626c5f9030e26a4b090d16e318234792cc4599a06692f0cd2ecabac62e6ac8a4a8a8f89b1c628ab392d27649c919610bf17629c5b93b43c38cdb04956c45a720bb31e1c9a50b61c4c09612d2624ac8b32163520e2508914344598604fa3eb890b09e1ac3f84516a1c4ac8538921a61e85c9911362dc618e33025842290b26e564b484915e1c4630b097e4348588d126548524c31532fc5a9690e20932d4b910b1c65487222c33454cbf11a2bc5388598651c9104414e1c499a3e49c918b92c24b48d83784b94e12454a1a14e9b9691032d447c5aa7230ccf)))
(k 9 27 0xa74bc5d99d24a1729d9613724cc21e539860d2a987f10d38c172142b08950f2348913aa6758925a28a61c698ad943126b18b721e4949d8e34e451c8fa4e0211665c90f16e674c893b24e3345a9332ba0f50b069a4a3349d963312908bf2c2b4875a3648c5b92b1422bc29d0d0a22449393b29e22e9c85d9c62d245cbe8a729e3ac938514946e4a2a660cd45c8109313340c9d97226e51d2101ea9243c0e50d1725a44944cd1727e4b491a7215e5a466a56256288a293938c2725f89532a644c087b1722a4458116a2a72c485145196b4e4a48b92be4fa3e0d247d21066a729d871a4e2c228aa490f11f5a4938b91c68585d8b7204514868334bb2045f88f95e12b28e40d170af4356916a292928a90bf0bf40cb90bf2163345b8b90bf2ecb09d623e9093b6a5c90bf11640ca192b08fa92668d49022725c95311f6244356125a49c8d89796a4849b9ae2c60bf15e51d0d322b492d086ad246c969766645488f9432b65849692b4e452d81185484585250d34ec51cc38cd35c4e4e30be9634e4ca9911024ac9291b2162d45092d332484c08eb276535330d726e38d2714520628eb496124a1ae9d92710d6045d5211520e4b96848910f23649c9090b24a6a43c93725a204b487189c92f4346b93724221e6851f0de1762bc8b2362d685840c8d216525891891a6538538af24a4888f96954c32243569272524499612d48905251f1022928694b72447ce307a50c9b95325a48d4f1030334e486892ad2234c492d084b888698667959)))))))
(br 64
(br 108
(k 9 34 0x56427c548a310e10e2e96e6b89102453d49c4399622e2a8659421e42cc6b9360ab10f15648949146938930e61a4448a116e1562a9a206b2448d0cf4549786789b10e1a25592a0a5a2e5b9a609133cbb0d70b31768092b196a28a2845d0f22eab8cb27c47d3d15748cc184f08bb06479765044587b11f20c1148710f24c32d2719e56c254972361424d84a94635c0a61273444dd172a20dcae89b276508a327c4dd2309521c45cd72a623c3d86123633c45d411162dcb30b350c2cc9110b1961c4488412d623c4b93d0b345c8d9431362dcab068a1e7188b93314646c48a56060d0f12622ca887310f2eca127c2693b2362245189728233c5ba4a668534a712b1430b349ca79172824b49590b24a6043507946c9d06b2ec1e4b705528435c8b91b21c0b30f24f8ab2d21dc209a22dc3445b8730e32eca18cf1544b8ba23635ca310151411a4f99a040481a4eac933106624b895119e2acad9811ae4b41552508746c5651727445d4313d4ac518338ee1c4a488a1764040822eb020643595d1468a9860a723e43c8d88b2765c4d10be1a45b8b89ae1c40d6689a130a0c4d39231961743c8550be21c349992ba5c4b48b71ae545a91262244a8599364f465)
(br 84
(k 8 22 0x4051b4bd1f13624c8792b1062853112e29c12253c37849936274cf12e5992514f24e6143386f24a4684522e142404b703793320222cb70fa0b728d4f14f4942445cc3ba023289b25628a1c43e982182404928a10e4979ae06ba3e6788f2760e6488831012cc5d9811421a47192b1265a847cb70fa514808e322a2ec8909996e11a8093116a4bc3e9252864ac7189b13e2ecab06522a2ccb89011221f4928b512e1e45d9d610130a1f4488a1ae64dc71a4216e8687921e26ccb)
(br 164
(k 9 31 0x1762ae53cbb2345da1e51c2699a21c558d70a10a14c49721a1a2858669a61563084fb9216e8b83ea021768a8aa514ac8cf04f4a290f2ec8d8ab3341e43da7629e598558e624e808a78b32024ec3c942103334d72621f48a92a12a2eca706921e4c45392f19e23426cbb22a564a29511ae0e44bc791a61a8698c30b3334a30338b216e4a92f2829e84987250ccd11f5643484a95612a398a090e5149885d986434859170fa29c2690122a2244513d20227a669d61d63281f50112647c40429c404cf53cac8618ca38c498d11012256306ba2a34832c4f8931471a48f8cec3861869392308aca5e127224ac92f2064cc2ac950892ec878c31542241882c9460fc5087d17624c30ccb1a222a7585522c4ec818d110330c2668f82c9866b893a02494978349031662548f8931a287a7a1271f45da360aa1f49593723e236454d725ea8843c46cbb19e21e27d1f1169e89ea8250c8683ad3d4bc4ec5987b5449584351f13d40cd722e6696a25e21e4f90b0ac90347c9d89b0cd0b2938e311f19a2762069388b2822c96623447c9310b4ac42cb70cd1d629d1b0b70cb27c27d1f25e1766692b23624c6911f13e6ba7a25a35c8fa1a29e2dc93a2e13e13e93aaa0b32dc610fa4c4a284989896e1ae8f88fb0227c9e88d85ba1a66aa214e2dc9890b28621e5991b0b718614e6ba4e38c29c49a5612b30c6ba2e22e49c6b8fa0a735c498790f654c34843a621f51f45459c3ad3d1261ac3f95f11a5444f4cd2627143e8971464bcac97109f454a28c32acc1042c9f1268f8b5067a3e0cf42ccb25a1a28d877206202618a349c46d2513d19e308599364342fa1a45d9a224c4aa2e11a4044d0c34549884a99a0bb16619c9795923e28c329150a29e833ccd20632c3096a24ca293143c13e4948b98523e2acb5053cb54f497ae632c958350aa34c2687713628c498a735c91)
(br 172
(br 102
(k 7 34 0xc10bb04fc9521e2cca88d31766892f0ae074398a315634c658830d6644459824cc1762ca064f87947c38cc3016495186504459331362cc60a164ecb71261c407142c5d90347c9389111e26c3b829126678c8a6221e2dc5594148c27c5a8cf0c43046d4f4268599ae48486917)
(br 36
(k 6 17 0x97a2a2ec5918632c7183930c694f44d89717638c554b70fa35c8b982262558608621aed48608d714e1dc4d991052244a8b424b426901)
(br 103
(k 7 27 0x16659a7a2c93333a59c8f92125e1c40a93a25e23e9e96a13a7187d0b527a3285a9011a24a859b42939432a2080a3e5a8c335c25e48c968b28686b847cb516c3884d14e254189430ee24d1510b10115cb728a081a4e48c9085b22a24c3b91f0fa4e89516e404a88d702a1953103512a4b45b86526c30cbb)
(k 9 38 0x3c8b343c8b8972ce56ca19861865d8152742ec9d8ca12747cad94326e29cb51c60b25b89ba5a0b230d5102cc4f4aa89716e8594b2a61c490a6220cc31163ac9996749c27d2d2b650c86822a4616e1151f0fa1862a84f97616e4d81527429c650c32d4cb02d4619432ce6a4d896f26656ca0a424e83d22e4bca893d35c06b3ac5b8a30fa2444d93a0965a92619642c8787922e3442d50125411f22e6b8951223444993a2ec9e9032a248c6592d13b22e24c968cb2664f48f9d626cd3121030c9d2ce40cb7a4e48c9989116656ca190128a5747588b32c2a92f22e4b4498d323e1743295168416a1f4869cd30a4c4ad88f13638c8b8b714e618bb4546e48a89525a43c23e6b85390e4bc5d8d11860b687827c9d32caa95b0c31ae40d3d08b4b442c2da6e196918e30eb2dca18b21f447c858e30fa43c8a92613a8b827d1526cc11560b52dc6193b0fa16a6585392e22e030ccb27d3d49c4f45b9aed4861a2a0ee30413e1966195b23e4e8d709f0d435c6511f4548694e9888b90f1c61943e92611726e47c329732dcd30b518609d49c6b99650c418391c61746085506a454ab07d262d0838cc31c44dc8f8931164ec7194f0ba4bc878710fa5d88782ad0b2d4d111e01a86543c55a7a38c85915052104389431ae4b4d492122e4349b0bb16a45c3b82a9310da5386522a488869170eb42c71832c9d25a1e43990349c8785a9a21a68a92a13603ba4248c8689f0f640c9d88193321648c439964f44ec49a2a2ec450e208732c698aa1967189b00fcb7136699272549d09f174254350c31950104c4a70ee1f43893a2ac8f8e309d2ec968930ba1940be4e94f0fe24c7190f2ea4fc7588f1164045d8b70ba194cb13469))))
(k 9 35 0xe499a35c46c35c154cd2dd5121e3028a8a09c633a9384fa56196558544b520643d250cd53427427492aea908aa8285510fa43c20897156274538871a633c9d855a4e35c551461948a89547c49c4a89f2fa5542825b88fa42ca94d1212ac5d93b404335450b50d109b1ae3ac4999630ca70d711f32c9d1a623e86861a2e1428788589096f0d147c4fa7a13e7589e8d325430d0f22e06547d2511f434b70ab03fa1624c4592511e5b8c328635ccd0ab8eb24a8f90f0ab29c8d83912f30c8b9765143ad1727a51ca09210de22c9288f9d65d8b510608b47d2705aa4e27c60885976654929452425044590332c1822545a99a2166592616a478658624aca188f9ae19a0776044128c22e4f8b713a35ca110f0608aa858d314650c869251ae4d832c47cd72dc518d31362ec2dc5a88f93e7594529c3527583ad1f286538a111f35c95881996514ab22412a0c11a4d747c4787f12e4c4688b30a716e5d88b936262858a30d74f4274c32765140b52dc892c62ac6184502a4bc1c8d73355b08709096e1d88b1764944f90d08943ca1868a3e24c518b5089334e31271761ae4388d28227c5383116e2c63b88599611a498d109d26c2554533c21a14e6185910d1125b8d119e4bc3acbb0bb0e49d0ba28c1a4cd0920d4599451340c43ac4d9a912a4f46988f9172ec4790f1a427a5b9ae2cc0d4c306916a3044684d1240b54f4b71862ac6b931334134cf08b82dcb535c5d88f28612f6a4819d6348b30953346186519e124290726446e4590c35146104f99947c958a723643c3284511b655510618e313650ca11561dc518eb1262542dcb395b25e5cc5d88312a26c498a31562d49d23e0b71a46199121a3ac4d81e8ee2629d85092625c1a4ab1466b8b319e515155a448879)))))
(br 92
(br 184
(k 8 28 0xa79a259c5790330a42ca88434cf53cad89b4bc27c9d0ab1b29593f12b2cc47cb71c617692849495a5e6188b88735c45c9599a14e42d3d014f21d1f59c9293e24ca18cf0e330c8b90d25e8791b0a79472b640c9f8cd45c8793d236a58a788f89f15624c5094321e9799d12f30c8d95b1b22dc33c651662367184bcc31662bc498e319e928b297307d47c819ae58453d491491ae48d4b12322e6684f88d9b222c498b723e21e67965066a1e46d0b09199e8183592f1866ba7ab1853a4211f59c16eb2899a1e9e8688cf2664fd0b0fa27a6188da9627e40d212569d88f8bb24a26c578b312e29c9184fd0b4f46692110b14e8d8c31252dca186189f434eb)
(br 52
(k 9 35 0x6194e42c71ac64ac9d9272864848f94f28a0940859d14b242688d4a921a22e83456930a6543ac25ce3084a799935228430d0310f2765d89313a2bc5a4d73029e813ab4a5ec4829d95312094d09491a2715311311e413e30c6ba7a45c35da95845241862bc4994d29235cc280a9e9b52c24348b86d13a1c81ae8b96b2741c83326653c718bb13d30c5a4d128a524590790a71ac499215743441766892b11238c578ab29e9e91733430c4e8ab23e2848690311e35c579a9126268aa2929c89b8e32b653c43d3d09f3344b8af2561166b94313d2068f827c55136534938971a630c498d715e4ccc4a5e26240d5d19d2c25486692f45c30a95a7221cd913721638c6c95733248c8191b30243452561272b287d11f1121031528f84a27c4bd3303ea3e6686b91b4f427a2428ba3e22c989a2117594759213424f49d89d0af13629d032625d8498988aa8784f90d22e594274bb21e22cc310f0b70945493138c29c3c8e30b730c6b86a9285b8af09318230d0f24a35c4c45ba362c24dc8fa2e11f27c2dca72c268827c530892dc458590a730c269315244cc6c91f4e427c8ba421263e8ca043d9b3653118223ca78eb0ce26c068a909f584c295b29234c27c8f9492ca21c4484135c1b29e8c31a6d487d2862961ae4587906729c21caf4ac2ae6b8c32765945791f292868ae94f26643427cc34bc4ac58d4b12b524b09652ba47d1711748515)
(br 196
(k 8 24 0x46c494524d935227e71a961b28186ca9e24ab0871a5648c51d0d2b621ea8852c93a568a811e8b90f2a24554b21a042b08a224629649ca289b1665cd172569c86096947c2d2b1a3e8b92323643c509672b61a2758e31231b2a78c314f1d64e8c3a2a2923e89caba072ca81c94f494206d4937256a89274bc0d90f210a92684c8836421165495611220e4b49513341440e575122284758a92061e4b08114a594e4ec578472b65ac719a3136584ca981454e28052a233531)
(br 40
(k 8 23 0x11552414c931564593322a9e97d2ba3348680593648b29e2759929245531199292e086cb420cd7446642dc49a7a2748b09eba29986e01146b09e4592722a21c08525744a78448bac09672c21ae1614f44f551292458a921a2c22a48712713d43c868a61ae59c4b07219a2e842c8722a4f54f13d16e434549494cdb902bdb914c98a5e13314c154d72446e4a88fa20643539049a922965b9613062bc8f92519a4bd1709e9650bb52445945182274211491ecc092b1a62ac47829ec2b726844eb8a4e4d1)
(br 156
(k 2 1 0x8f965)
(br 168
(k 5 15 0x43d3d25e3393713d25eb787d09d24c758679a64ac4acd70872bc0c45d09d2cc24a8f91b1a26690d)
(br 232
(k 8 21 0x12113e43c8b857569292818250ba24a45c68893112364cd12161c524ab22a434ce8c1090ac6245a10352ca4546b917292c8824d6952c49c6b819ccf16943c698a494d49c9f9954f4ce824e47d211d635c390e24e89bab60b4b722424e87245cc38dca2a56c4f5a933a43563050a4e21eae93330e56cc8a961425b8a598213d6e4d908414e2ba9e85fd3d22a38cd098649468872674608ab2925d4a595b38a9894f09ead218240c998a71ae5bcce9850fa49c5560448479)
(k 9 33 0x9e8671d635c2384d0e21ecc89221223983117634c5490d18228645c9996109d0b23ac939910d65387d13d3449284513c5d42509f53c5845d13d2c25d423e989a126e908c11152ac8715d5140796450340cc31a613e6b8ab9c60a65dac22c69794f1613445854d2b63053d048879584a792321a284c894d22e47c228412745799d2fa6140ee618a193133cd4867a6e24e3451f22e56d210c351413a585a128ab389e96e2420e212c2e85989096127c2e90d0e5b90d728435d1f19115d6850309d93aa68b0a9e21aa28c11212dc8708447c4845324e1f4ce9671ae304a2b021612e62a9311164dc9194f3226680d34f5212ba6d4d0b722bc509610ba1ae43c8f9270fa45c8692530a5f4c8892a424884104e9312badc8912c2438baa2a3344f54f33acc89ea9615b5d4578a10a1b9202aac24883528a674ae8716e4328b08da1c8d0afa0216848712f1e46542a99a25e54899916042a5845002b421bc8a96b32ae2810b0a2ba2c9a930245cd90cf24a4348785790f40c8f9170b594f4f4d709a61c9894533a4bcb397d5244948b90d1d62c23347190d27c558c30d724a38c12975714488d1342574d494b302455651751a234ccc8c119a44843427c1543893adc89b15e4545b84391612e4984fad63424546b0c109250822ca992f5744e89a2a40ee2bc3911f0f6284578b71245494e0aa485171a11a121a9284d594210bd92e2ec5788718245c4588f0da2a40510b22a40c1dc819862ec578d312545c8694516424a19e1ca7a61c4f4d30b21b4578c11521348b92b2166545d08b8c32765ac38c539150aa4f975087654368726c89286524268841036a2e4ac43d3d13d22c558b71a26688d92b24a49c8790b1954346ca9622427a6182c8d913d0b24f84918226e22e4f89ea4a5741aca715422e4f8ca274494a90cd0b24ac4e90e27a36b72262494e31174540d633c36a7a4544e94b19a5999171569))))))))
(br 108
(k 9 31 0x13122e1c4ae94927a4fc44a3e4dc878831c650c9591b13666941146176498cf1ae27a38cad87b10650c4789b25621c5585491722c6b8791460d727c47d493624f4a88e32ba5849d9312826691b05048b254cf2bc45c558cf4cc33c518c21766985d8659521e44d91729c2362162a48d81c99e0944986792a5043388f12e145312ec22e43ca89231225d88b0f650c8d89310638ca089b1466692b34421c9d0af21640c9f8610de53c8b8e32962a4cf98325e43c8d8791460de67a4e08b0cb1060d24493311613c9f2826699d27658447d3123626e47c8b86909e1cd2710e28c5388f9ae08921ca90a9194224b0a2a10e71854821caf11627c2a8d70c2b38d1404262689360d12c654c3099a4cc8d8ab28256c538651ae4048aa7a2624f4a12dc2ac45c5513609f49d2b17625c5788709f3345189e9160791550316e4fc56ccf11716e858939c61c69d8b39632062dc4593b19653c8ba1e02aa7ab896929260442d2b04a50c51a2a202a281c88d8a78d0a1e5d46b8a319c35d2b2ba50c8a9010d43445b92719e35cd88612862742510f1a53110f1764542e87711645c46d3d15e2dc40c68946328878cd22a1dc334cb092184a28d7114c3)
(br 84
(k 9 29 0x19608aa6248a02574b29410d43388a94b29e6586f266494228a785e23c718530e667897156254978c104519e5b91713a22427c1eccf27646c53d0d1062cc46d0315d43c404c113b1b627c55a4e2822cd2b0b392f12249c2289d2d646c5399e24c598ab47c36c60828a9e13433d2727614e59859aca4ac3d88322c1b6678b32ce9282ceae92b2d2524a197312e2749385da8e6da2e0cf106b38db28238cb70404a733c5b87d24a5048ba4228e12136c8f89516e53c9d86f4c4ae943246594246909274045750f25629e49d2521a6595e12659c7f36cb745445c8916625ca187d1011171f4a096912e59cc127612a938608934ac22a6d93a12a36c4994112e4ac9d943166c089994e22a488659271612dc9da6212651822d174dc4cd2513b21c2bc5392540c4551b093a2a2744787d11229ca794320240c494b721a4cc498a799667826645867966494a32563044f8ab15e32c4ea3e13e1266d8ab24a28d2f35c10b5241c9a12c25044b82dd831821e49f9412968092325e484479250ab45c9587d13e36c1668f99e1b6484cb2364c52713a6888085588b8c13451f28e25c29cb711f35c45d330c12766645ba16095434a7859112404938910fa5cca192b25e47d1509f16e1ae8690332ceb)
(br 156
(k 8 24 0x1492ca19aa893319e584ad94314924427c818b729eb1866a464849d89b18618645c3589b146618b725e5093f1b60c345cd119633c36c93ba24ec344a895d25e8f84507d25491a020cf334b38a1296484b19230b2a3e52c4d92745c9da4a2022dc6d8af2864ac4a8b319a32c6793b35c1f445c8791f15e6a4a69492fa28491087a76d09511122dc67a1a08baca8f92525653c9d90321a1f43489534235ca88af1122dceb06690f36a4051f2c256c819a125643545)
(br 104
(k 9 31 0x19a349655a4a493b27c3883349b306879764c41a5270db40455224328451c6434b71261f4b284d0825443882dc9b1849892e13627a4f8e61172ecc30cd176224658c32ac2544f91611f1a46d88b04220c9895b28630c958e3196184b295106a2c813e4488b9310feb4892a7647c4a97621c9588b089136699272841692dc8913e518808511e42ec9d07910f4f48d861126194519221961569380d4691c66684512625427d4f04f43511234936544404b891f2464ac869434ec518668f219adc834b2a1463e8b09010cd524a292b22e30c3e90d62443cda8410321fcdc8613129888b9d6274c104493e28c878450f23049889d0b21c8438d324236c228250621048d94512a4c47596908911f5a4bb0659222547f0c32dca885d91618634c2092109e1141283132a4c47587228c1961c92711625c5188f21a24c8f8eb2623c85913a53832d2719a4947195116e5149d98923e144989692cc5c461821282684d48b7089624cf)
(br 72
(k 6 27 0x2bccb1b619c5183529c2b89e8fe1348f89b12634c4f49b89b2ec27c4905b33c2cc0d0fa1864545d8c20d2495c91154042e2184a1594285890a25043c865)
(br 56
(k 5 17 0xa092b262114a888b2bccd08945c2625d8c3274142348c3124274d70cd1961c94519e28c598c1)
(br 60
(k 7 28 0x1a9043d8922e23c4d8c116525eb899a42c4491520215e519270a28b92b296334658d32767248195b2a24dc979270af4048591f26623c67a8a10f514668d33a2224939890c24cc4d8a32544ec669331861449396e1c623666a620955c5a90af0fa254695245389d)
(k 9 31 0x4109321e1864f84fac627a8185da4a27456cdb0bb15e5386692a23e30c66a2e5085084e95e8694500bb334690ca5447191b19e5052521ab191514629c454504b735c45c95182114c08cd2ea55ca59676a43e8c12361ac604d712e20629e5d92b23e1f4504b095129647d010c22d2e28aa4846a42294624a40d3b0c09828a834921194404d492a1ae33ca7080951154a16242dc5795635232c1bc9088f1c6454af26618427ca703b2ac29cc494245c285011692543e85598293816569514404938ab28a1f45122459845c45cd721e47c43d45236112938cf1174541f4a29860424548b8325949284499ac497101a81a87f24e53c448bb36c358c32ca52cc10a71840db1865090f6c4308d711613430c938e328e2dc9d88b2ea4dc8590321a43c8f9ad6a4550c31153049b88f06a47c308bb20625d3d13d1761f52f030a7a5948d97133445c25d0f1ae49ce48e30af085250d896e43ca191f00d0fa5793d1942ac19ad895e26ca288a8fa4a8d20a60aa1864389e9b67349785d06a28c494cd0af2544941a9156e4a11810c4289450921143087d1642bc4549e8892e2608c31ae29c678410b21f54103e95e4cc9e8b28e3284a28930c242c5391519e4043952410447c3344953b2dc082c480a28c5593315e29c4850112a32c0cd015c53045a5450a2448608921f4618b33ac0fa2a25d84f6244986b12a7246251514608728430c2bc22c8693a2ec978670d750c60893284362575a5195690fa11521d01023e49c97b3619c6b8619a624c6094213432ad2dc84e9156240538aa578369863040294253cc487d0cacc8578932d24a88aa82494690c104243ca187d14e16e304618d24942c941184679a10a233531)))))))))))))
(br 82
(br 178
(br 134
(br 146
(k 8 26 0x16e3ac538a93062d26b9ad2ce1126443c8a91a658ccca7e2444dda911f2e458c89a861135a54b11358496843d6322656c6b99529e4b43494b152a382cea7a8e3ac508db32a684c88cd2a699859d3306954c5d90316621caf98937250d49266a491f37650c50c393625449b8a39324b451d9f3423525c983296286899912be5a5770a4b1229e8f8679722926b87b1226a48994b3422649b92d4ec312a8969152c08525472d226496af21632be53c9db3e54c4cd67133104b094913b64430d83147334898c8a8628450d0f2d2b886a4cca7e2262bc3dad22ec4e9a13024dc5255b2e259c538db14951c58d2d13f585170bb07761cd597b2de644c49791b62662ec4f97728e4dca18db58c4b83a95e15d53ca59372ce4cc4ba06176548618c543c38c3ba7e1522eca7a2613230c89a5a18921c349a11b61c4a589d2c64b49b8994ed2f)
(br 150
(k 9 38 0x33ca885242c999851c66442f25792f01dc9935c4b9131b627ca99912dc188ca17413e4bccf0623a822c6530c11626c3c8ea2481492213335c2538201e4cf1dc991660941a8912d66846198106262501101186244390991010a41c89f092704488a219eb086d84d986308b98274cf09d51c8991f1c60d412923072ac88313640408985302704690cf104404ac8e2186558a10cf25e44855d471d6514b182d062224a58a32645989f27e53d7909d1a95443a93f186c495322e0d729ecc91f28627d330bc9475c480842286c880a444af236c6104eae20849106a2a6b082249d22e53c488610db27e5acb18c32963565fd7129ebc96117927c3908220234844c970c333c718a729651425c8f9d62f2a7841146ac81dd1f29e544b08b32a638ca18892bcc08488991b638c998cf166184448925f83485b86945cc487323612433c5994e14e604248692bc898a306b96b2c233c9d8f2224565172e252c8b0891161a4611171c45853302930c244c493e284c502905b8af584893225c46d8a10e26984bd892ec264352aca9e0deb088f8713826444494745c314a789313a47c4585f95e25e564cf1aebc80a55925e58485a7611342c2489322e274448716547182762dc6f53c8088b2ec5e5332a417e27c2d8a332221c318db35ca286b98634c5d853ab250c122619372869785fa06176ad82eca72bc35ca90bb1c41d4890bb24c35c97a7617114b2e2bc99109248848a9e1a4a9840caf1e42295b0a31165b89bb0650c3ac5d8af2862a48197e1161ae818c21224498a2e21c455ca19592655105da2e4ec578d72cc35c2fd1b28656c54854a9e34c5584f9592dc45851b0628a5d8b31d68f88f9c60a70a7264518a92bc4789b2864cc2a43498a514309830792fc5984598634c5d88933d19)
(br 140
(k 8 24 0x9d8a1a3e9182ed2329e0b73144e87945cc198a5447588f2b655ca78bb17e698db10a28aa382fcc514d53d031532c617e8194623e9da6e15f24ca88e32924ec4ca962ce60c4c8db2a6276a38cf46c28a17e628a72b225c1dcbb2a29b89d33246d0f0cf2762768f8bf2bc2a6ac862a7660c60d4f17e1d68b99105193ea58db13733cd711729e29c5d84f99e34c35cdb1c643c9da5e042a364ecb18d31c6978af13a22c4bd0f16640ca8945286618c185b54915751c55c3494321e53cccac6574af875b065dc4997e2a2a59171714bc33cdb0b9604918dc8db3926844c87121e52cc089d4ec22c684a305fac6488489760d2e28d08d36a44b8c32762f2a3848c995454514914725e5f8bb0ce244458584693144c8892a533)
(br 168
(k 5 16 0xa58db17e664d08390aea929b98722648c47d4514f264a18c314919a59cd494514947ca5a665a45ad59)
(br 153
(k 8 26 0x26eb3a9248b0e644878b71372e2a296114958c4bcbb0912244e84e94610f4bc9f14d40c47c8b2960b746c5d9b62924bc5099130640c4f8db6645c4534b948c2b6978db2c252c8f827cd71b6514b1999322274bc9710b967c6197e2f2c2a2e29628a5f85fa3648c5d8a12764fc45ccd146172524cf15d1c653d0f0bf30a8f85ca5e23e1aec3a0612228c2e4bf13a33c5c4bb1dc2107909f274534910c20a4388525b92241d63c8a360c2489789d2c21049d9451a42e48b08bae24dca790f2c2a584899a28845d4910f4bc9191b13a58cc888d9d64ec5254b12f28c1488b2a45149799968422c5e56326451581)
(k 9 34 0x3c8a4a9a284524b746ca98758a69a625c1e48096e8b822cd3514244bb11716d2de58c5da3655c16e315172f2a29120a217e349520d228a80a26062a2ea491f21644ca69572e42025f8a685c9a62ecd48eb45c2fd130d328e19a52cbca3627d4f19e2928f84228a28c45cd31361a65cc5f9d640cc294f2a644c4e95756440c34c691522e4d89632ae64422e4b8b194b574c999f28e33c719852e656c5151f5645259913a29229a34a3622e25c38d8701297253959176b4a5e25e062a8a17e8f8a12029ba2e23e4bd4720666444d1b68415e47c4497e5a4718b311642c5c84599a33c9916330a10b28a26d5d2e6296cd880b6a2bc47d9f14925c514b18eb2b244da745caf8acaa638c54ccf17351c5259311f55c51d1b10b14b30667d1753c45c40513216a684f8ab97e97a7e12f2b661cd49ab35e3acc899b2e6515490a7a1646d832f626ec58a4ac644cca9570a792f3061694bcad94e5b51b32258c9f94553429e8fad629a22c9baa614e514a78bb2aeac810932c482146911b13e38c698cf5245250314268453589117264c30bb0a74dca98db2da44c598a91125ac4585153745ca78b1a9a2928fa1e29658c578cf2b62266d8a2a0634c5d8a13322d28d89d07723656c5094b1c627c879491b6a6ae21764048f834a3658d8114910f28a58d1708929c29caf18d5a433d0129a44c758a2a9e264b88899b660461a8618a50c8b8d319a53c388a10c22645e4ac8b94bc8088948c45ca78a114e565610d72b26788931a28c759bb35226cd58bb21664c8197b236459a1149584525ad33e2ba6d8a6a6e2b2b18a4a1e55c46d4b11f64416e8f94926ea28b0a26116c088f88fabab88449322b22644b8db21e33d2f087a5e35ca295930d3b))))))
(br 140
(br 84
(k 9 31 0x4c8c510a28ca988d2021bcd714f2cc1e5271360d73149f10e2650312e38c558678d72b625c8d89311e38c8f9012bc8992f14717324e5188728a52c3588f9475ac1166296b11a2bd1b12ea489986f2b22bc8992f132878a486793a5b823e6b94529e1329694328ea98a9ace5344cd2f2fc2dc38cbf2462e2359b60a9a8a5f9592c626655cd716b40433d4d12613224caf13a16628a5fa0625e33cb90944dca4899ae25349192725e44c969a10d26c8328665532444287911a0cf25e628a997e3485996e25e4389d10f25eb89471b648c4ca4a1362365f94721e4bc57887a2621c5b9251b65d8a191f0c51ae3aca591b16e43c468378d9094579450c5495490e236cb8899246ae849c670b922c999711321e45f85ba0217e978bb2b22bc4cc6b8d9226584578b324e2ec9d0bb36c918322459ae9690f0b717615e288910f22646d8bf49406535c5d97236c9304187f0ab23cc98d225ebe89d0ca15eb383f81a4d71ac4d91613652c5f8ba1224384d8bf1e42fc578f615e878979d60931e4b33151714909da9233c38a3624c5d88db4219c3288b2b22444c9252d40cc1161e812ace22897b421aeba85788b16e2f29793e08a1763143d52c3145da260bb4cc4883324a274338af25e5f88b85223489)
(br 34
(k 9 30 0xa324e30c3650f14e24e4ed250a35354913a21eae92d0c491f4ec29d3746c1dc9ba260d70791b293aa643c4dc8797117633d2523ec29230619660b89166c84f8d224c275590c62ccd714b51ca188f09d47c8089792e25e5a8359761b22e23ac7925e1725d88f3142746294923e0f24594f20228a53cd9171174564b31331763659959c1161fc939b22864b86293e23d130b907917229cd912647cac88f14f35c7589716a4384cc6287923ec284f85d88b144a294329e43c5392f364808459d62d45691210623e5c89798a3ac558bb15a0942e86b34d17089172664759132365c444d2f1136145a8c30bb1a63ad2528609d2e46b8631569997e1c61ae8f8930d21172cd5d1c42662fc8fa2e33c1dca32ba38c2fc9314e16a4cc5392f146614c30bf25c699321174cc9d95152cab94d2362d4968b396f51c939ae2ac53c24c6c946224318a786e56c1187717229cab99e22ea1897053986ac853d4b2769b8a293b24e8781e4c340416a67a3e18647c809d60b952cd301e4a31a63641fd4b11e0d24e98515927cd70a72cc22c47a4e30a34c2e97115623c4f9670c28f85191214e8786b91f29e49ccf3142ce2ce9c8a7a6e6bb3221e5d8a392323627650d4f09f4dc3651725a1b2938eb1561b25690117619e87867a3e1aeac90e1122966b8699764945584e9d62aeb88a723618a6189ba021ae5989ba9a33c87896a8a5fa062762143b8999ae28a1ae8090f29e44c6797e13253cac8eb0d22dc8988d1161955d14614e132679590c2574b50a7202568808d31462b4711660bf524e313b1d66b49689306a5e4ac8b3226574bb0b50cf2dc878b314638c5d880a2617e69927664db)
(k 9 31 0x27c22d031030a5a2e9ba8a46c1e54d0d728c54d510a29591e45a8a3236534b91031372e47b0818c55153905fa06564a5881a4659c8fa9e206578a691724627c999d620613e8b8af23647c4dd232cc2fcac93336643c579471ae3aca694f246a186b94721e2cc6786795e2dc718389766d85c86b97e38c6791b26628c36d2321e9284e51714f2a228d3329a46cc317d17e266ac8aca3e36ca195119e1b634c8d9ae978176348d712655c598bf14b30d1721e4bc45c9f1b61c45a8991c68988b94b0d71d62eca396b09f2dd3719e28c1221498646c22e22e52c792446998f4cc1e5430a305313e33c7910a2ac568af16e2ec8b0790d730d3b1031469383791722445cb916329e43c998cf28e63c3ba4a1a6224a798f0772b233a5e2062e44496a19e16e5392f15622e29cbf1062242fcb50a724c33ce30eb1ae49d431432ba094a78b52ec29c5da4a17e29e539a619e479b60a1922174c8ba21244283ab1224a45c791126c82bcb317e3d8332663645c8971e41ae3c89718469849c7927c678bb02917e4eca58a31b26184112512433c3d8599866cc4f9332d651c4ed5925e3288d0ea312e885c8af11a1855d1256e42e422cc520251c5d8d21ae3646989293e4485c96a2a635c54c99a9e5ac5388d97e47c28d370a99435ac2d50113747c7457d26649d170a308b2c6a5abe13b4e493989322a688d92512e5dc618eb2c64e4a19451722769b89da4e47db30cf23e56c808c326634c194bb56416a438575591e430a8e8185389b0eb2fc7183596a58c4ed4313322ea282bcbf5c41ad271275641a83b8bf0a6214569ae12e2488f1666d812a492d)))
(br 146
(br 84
(k 8 33 0x17e17e5a4bf3126449192726e4cc9790315646c9d8194bf0e2e293a59c51a3e2d4cc89794323e7185f99e08f19e48c8b9431664e9b605ca7e4cc9b94b24e4ec6789b35c6b30213a4ec6bac219e4988b91b52433cbb0db1723d89f8e316623c910530f621e979133022263ac3589b11e40c998b927633c6bae20871ae25e44c530523c8470a21045c86b19e23c450e4b124f82e9161242b646c9124e104519a93222e41b9811161143dba21c4b4851d490d729653cb08b945c9388da76236b492321e0e2898d262862481a360a643d5310f51c44cbb25e48c0d289a2e0ba4380e51310a6a44fc690a257481b7260425e28af213b33c993642ec53c89843a065f8c49b648c47d3b0e349c5a42fd491b62bd1711f2dc2ecd911b16a2bc5d92325e36cb48bf33c89)
(br 34
(k 9 34 0x938194448b94e5851761743c9b23341e43588f29e348b4b32166c88b4a068b83651756c1a49f17e226628c2b02624718cf26622e9793b2a22263344fd4f2f24ed2309dad28d849cb303916713e22c478bf1a4ada2eb086c862a863acc5939117112938a7176544718cf03951cc48c4a764cc97a9213f40c4bcbb8b726eb49333022a658d493824e49d9470b199a13a4fd4f0b93ac30a9c99125e6b8538cd2cc53cd33028b85f853a5e0d28b843a7233444c66a464ec9f13f2a65746695116648c9d9811444bc4bd170e2724cf9a930a2649c99524e44c9d991302d68a4a368f830c5fa264cc9b889139334a48a5a4e0d252517137264524a195158c58d4715d4bd0f0bf1234bc8d8819d64e4a3853d2f1d66449c8cd23622c5b8cfa8e59c5d92345c4e464497a9287866a7618a2645c95d2364b4d98bb3364e49d95113f48c4fd4711725c71a2629e4cce096127250ca393b19a23e53c4cccd22638d3f0c523e20c698a71c633c9994923643c8191634ae219e27635c992725243c9430eb17e5a4a19391662ec9794e21e4ece31612a28984ca2e2722ec4f88f28640c6787121e1ae5f91307711e4ec6b8792ba578cd1a4db)
(k 9 26 0x5c9791423342e44c8bb44c43cc311335c2e4bc92d2668d859d0348c539471790c243c898bb36c2ec4bc772862cc5689923651c6686691627c29cdb45c35c2e4b732259ccc8a711b51c9c9230db28440c5d91b13e4bc9f94f0d2645170cd43c390a991728e31420861c5ca2e0e94b25e898189771662844393313e46ca592f35c065364519534e44e48d13246c265033342ec6652f2a603a8b91b3ac46c8f84128628487947226a78578bb14e33c508d723645ca79b621e48c978611d647d9112f0d243c545532f225e8994713936d890756041a4c5913264388bb0ca234dc97726e52c249391721763488b1461885d8cf36c4f83899a6056904fa3e59c999471b221c9b8cf32260481a7615e2fc0f25c96913260c66a061724f85caa22062e43489109e4ece088b13e328898cd21e53c678991c62dc9d8bb14e5981cb220d722e2ec209690e4db0796a44fc4fcb329e50ca393b2d2104348b914e21e4bca19973222f2c38a740c1765c88b0f22cc668db3028b862b8aba2245dc2ed1321e33d610eb2c60ee4bca5853cc529645845a4e0eead859c8b51c52c3496b27c35cd945c9988b94f24e6d867887a668d815a5cc5f89b58ca798933427d0323622e9394b2a2364678db1c64ccb386ba5e9f83c8bb061a2e4e5711b2139286048a314430d1b1173acc49660b308d33ca38970d21ec33ca393323e314d746c6d89f4ed49)))
(br 156
(k 9 39 0x166142978a347c47c628b328a33c878a7206458919b227e6193b11f50c4bd5311356c9984bca717e22c6c8cf2b630c6b93b13b44c4d9432660d30bf27d693826743c96711a23e5c847d130622e43c8ee1842b29b8cd23e628628b90c24580e84699a9189789193f44c439b20774dc4bc1d4cc25c5f8cd2264d8458d706b40c5799d0a734c46a868b89f91f43c2f24bc45d9d2ae9b850a662fc27caf10f40c40d432b65149d8cf54d5d1131864cc51ada16671845c514bf21e4ec2fc48cbb44c67aba4b4b69b622445c91ac249c808cc89b91f19e2cc9907256c6289f26648cc494309b9661261592269b8d327c27c693645d93331e5bc3996d0f255c4388d10a5b862b7225e4c86c9061b2bc81949f59c1ac9709f2bc16e9b91e1b20fe9b8d72cd17027c5983f8f28b87744c4e9791722646c93349c2646b89d1124cc458d314649c62a3e33c11a6b94e13f23eac8af2ce28c9690118633c9792324e81847d032a6ad8a9893853a6e47d1719ea1b0a1735e44bc990d225e5c96d0bb22631467a3e56ca9ae222e48ca192f1854cc938d319e6d89391f38c13f1c430da9206c28db11287889835c75b0a1b2898db0c52bd1719a2d4678c32f221e7186b86d95954d2d2761b299ac22282fd030d7055ac60ee6b8a71a44b89ba0628e0d28f9d60d25aca19535140976ac694cc1dcb913713f2fc5106952c62d270692669785d94b336618d92e28b93b11729654cb895d1864ec6c8a591f4cc97a1e23e718a291f62549)
(k 8 23 0x3285986288a14e808a31b638d712b2bc94f1174dc53cacb123c95312223e44c56447c89916a796112e1168d867a1606bab26288f97e8b853d016540d25b87214f404db16123647d331170d747d712a4508898539335c44d98528630a6a43a94322e565811270365fa0636c40d4f1361b6898ab0b748c404b311f45c16e4eab222e3daf22e21335c49d0c425cad089952388a117134c25e809864c845d611132024bcd4981286548cf23e29c818992245ac0b74dc50b0aa993317648c2242dcb89ae25c2ecaf0bb56435c9f1372e26285491353c97a2e34c4fccf14e2268d88d9c66c820247d4f6144f9b921630c998ab9b256551)))))
(br 146
(k 0 0 0x0)
(br 172
(br 162
(k 9 35 0x9b96113656c61a2e5cc5f896aa628e48d0311750c67835c8b943315270ce8692e629c45a725c4329a91721031729c9712b64ecca9333644090b15a4fcbc86ca922a51f0d90b75245e51f16622e5487209788a30c6289b17e54d1740445cdb11338c2fd5b54d173145dc971462144994d28e44c9199b03995311e29cab9230f66299b40c40d3b05f9525589693b2bc40c8ba4e2b43144f96e2921524f95b16e5c8e301f4c511650c9d95d54cbb11715e54c96923276598dc8819172a4575492261748087113221417e5494922649c693425e41116b1034cc4cd3b2464dccf054a2e2dc574cf1175e4538d30c526e4b4d493b266818850e2264250bb11466cdb0699532262bc51927314524db2764b4e485dc5198a2b44287117214869b42264bc8a68a9a024b49db361f434c450e461448c9d98ac488b85da9218f524ae8d72ce57c518cf17651c71a666849d9868c846491a0644c8096b2766248595325e0c55113343c5ac42c578a92a61ec978b90b92ec388b3122334084bf5e41e5a904f90b2c2655172d65245189315e5e44dc67d0b2448994d0c0aa63589693f51cb989fb1214e81842cb9a3e52c4dd4722614ccd95317e26c71aba07b0848b8a70694b52312d23e45da904aa3e0af6151725a51cb98e34bc51c47d2f5c4c5034a2e33c4c92f2e62bc818252ce2e487857a26544c3045a1656ca89170c554c3352f2c238c61a86085245c50c34ec29c30a97a2e9c87588ba7e334b98cf15e1d640ccd8a32a65cc67a7219e4585251726cb08e30a9a2e5b8628b70e4244a58eb1465987d17630c9d96b4050d)
(br 194
(br 134
(k 8 23 0x12135c4591f274b58b713745c274eb1792bc55cbca9a29a4dc67a16116a182bd4731a5e4ad90b286628cd14330ca78a6a2625e8785c90329e0a74dceb31a3352312f38c29e979812d21c46195316a0a48b899246808a994d18653d5111717629c5b8d728615e55d47146644ad90f19e40c45c5595b3463ac2bd4f16a0f2ae90f1a625e51897a0633c6244f89d21e2dc699691462eccd9165ac59a3e12f0fa38a4222e4844f99d2e40c5512c29c813e8f94f45cb092311f48471866a16216ad84f92f2b6ce82d52133a2657917223e819532a230d3f)
(k 9 45 0x8ba6e1234e40ee23c438794e43d98a6b4459916ac4f97f2d28b899a9e2651f2f20c440881a9623240d4314b30c1226b8af146a48625030628b540c6697f2868f92f102525470c51ae3349ba4e139314cf103246ad84dd1718656c40927684246818b75d451c999232a415723e605194cc939431174dc67855d6d28e2bc4dd272925fc5f51f25e3350334253c49d7554c62c40d5d0954dc4f8a32d233c1895b2861d6cd9ad186584a98b96341ad4dd1736413740d191b22bcd094f2925748f97543c47c3ac6192f574a79432b69f823e3653945cc1893aa630cad9792ea89847d391d62329394f2962b69f84fa2630ca49662a62cc919c61334642069ca3e21e918a98c36046c97554435ca792722e5248997911926e4fc8794f0d255c8b9a131a5255d36c56c898db12740c48c97a2e2069989baf26046ca9a25e5d49b8b39372be60497a660fe8f9512460954cc9394d19e818a69172cc12340c2dc6b85998627c8184a9762151711754c451229c8a7862ada9f8a69b28090b12329a266978af27e4e41862ee4bd3334e6b8a6ace292c593926e808b315b1f415e61a2624e4bc99a8630e8f85f9132ea49c5994727242c0e623cc32464e48f89ca262cc9b861a4e36c114cd1a92fe5349baee116baa020c317c7d0922ae26e819728b835c6922655c5990b2b659c5791f102214a48b719a2a4b514d22613930c4992f14e8086ba064dc4057517547c1a45347116a668ab91f19a52454933286858721894dc4bd1727e44c458979866042bc4916a464549435e42ae8f88ca6629ca18b515215433c50d1f21652c40cb928e48c5a93a23e9c828a920794bc8b852c7922661830c794e4ca92311625e30c938a49ae186388931763353316a80afa1861a69994319e3344dcb957521))
(br 186
(br 140
(k 8 20 0xc519e524b891324649c26e81a3e13ebc8315372b629e9d88193b254a58c1a9224e43ca5adea988f864cc54dc5fa2e29e28656d171322d46793b21e5452f1370a1a2e276b5a3e19e2fc96ade5749892f04a2865382755b534a4a42117204878d719e49cbc95d30c524939c60af38ca892d08140c698a897645c33d212e22a4a49b612147c1028f95d25e6786793223e5f840ab620662881a922426189b92112f47c8792745c36ce32f21c88b88ba4e28c4e8b511740c5254d24e25cbd8bb45ca68812a65e4ad9132442bc932d224e8f897ac622e918a59b625ea885f5492861764588b96e19e9194d48501)
(k 9 27 0x52c0922fd171462dca914f51c47c990b754c67827d1742c314eb27615245d27093a2e56c679035ac44cdb0b0a6e5385490212227e23e8b98a2ec1c90b0a7a3e45ceb0af3654915b29217e8594732a33c4a96b66444d2313714e524e312f30c19ea490f07154f0a960cbca7e2ec38d2d1a61eca89528593e684d59792fe57cc59732c635cbdaba29cab94725e8f9a72461233646288fa9223e348ab1360a4a3e4a97e23e5d80d28f98a2748101d2e4176ae9490b31322ec5586f364538af1021326689d0c451d9917d1322fca91ae15d53c3b93f332524a18d71364588f89f0f62ac4c93f26e2cc6b90b17626c5f93b4b442c42ccf28e93a0629229e878e32b64ecc3071a4629c939b60db5ec6286288b27c61a269884ed5b1a930e4bc71a3e48c81ae20bda069893b26e48cb587316a23e5d849d0b10b47c8bada20616e8f898a162d4498bb30222ca1af221617e4e95218640c50d7933c47c9890352417e5844a96b0ee22c93a162ecae93722e1024c44ecd70bf0e4b587719e8f87d16a3aa4227e1020f63c8d717e818971b644c22c14e978b31532ee6b8f250c2bccf14617e488a18cf2eccda42116c0853c690b31e4899531b61d4718d722e3e8c3aa20979ae54c5ed2712f5cca18ad15e25e5f85f872908a48e615e8989793e53c1494b1b2262599712a26186543e96d4849f8bdab60641c91726e0f2898e30525e4a79711b2a68ce9322d501))
(br 202
(br 140
(k 8 25 0x64c395442644ddad08a072b89270e245ca7814e33c754345d9515e43488f89f12638c914b45441d099902808a992d24e4dcb3081a6608a87842a8e30c579b926249c3aafa167544c194f2b638cb98af1262e4488850d22cc2283922e5e480a9a26627ca98d0a3e18680889a9629c5987d08225a408618d211630d6d392818b52d65fc9191317e2042bd171764dc4991f0d2202c48beb363b24c4b38b54bc2d50d0e440498a9a2e52105e4a72662ed2d0820f4568b72022ccb89ad2da4a84354d2666288b858d8340ca915111f11f5fd532be44cb394f12643ccd8a8a9a21a4852f11f5cc314e309b98aa38cd881aa2c084dd5362451cc314d2bd5d)
(k 9 29 0x29e4dca894735a5ac8593314e34c938cf1862264a8ad9512ae4cc4d8938e343c5b93f17e4b4a9833c4c92d12e2ac5689f26693a16206408d713f2a22bac18d724e56ca384caf289840856ca7a064bc5995d26e9192d2165389989f881a1eae9869885490b0d9255170c513a5ec7584ec45aba274b314e5e4be8b526648ca392f1531694bcbf9672b62bab58a9ae651c54d330a8a9ebe92d12d274bca061168ba3e1172dc6192319e36c71ae220647c5a96314e4dc5b9690cf23ead94b21e0cf6a447cbf27e4ec3898b2ce5e58d26e5ccb693b4c4dc95316e3345a96151c47c978a944c2fcbb0cd0cf0d34c4a5a9e47c9b8b5176918979472a62a51712d2d60b34ecc306945cb096921ed084c440ca72a65ecb3898a7e5f8b517613a34ccf3025bc6694f27617e8f9692c6079644399631d62ed132ae858bcafa306ae887835c7109f1e4bc93a45c85a9a08baae4ecc092335240c9d0a7226c691f2e41161bc691ae30c665170e36e4c091f3150d09389d95118a918bb23e989171b25c5010bf2c217d0a5a0644c4f97e2a49f88b13f26c52cb305fa5a9b8f225a3e88585315e4a857ac213e5c88f8858f238af22fa208989a153428c3c8af22622c9b9c9342146969990f623e4884115226c409a929a3b89b96f0a723e869331a40c56d1370b547c6796713726228e8f9531661cc9f8710712d4bf0408a642c678c32f22448b10b5842fc97a2e1764dc2fd1f44c33c9b1172a416d40d3729a5848f92f2169993a035d612622bc8fafa9d81aeaba76348db246186979170792260d25fa7e2d40fa35d3129c534de88f31644cbc8ab17e48cd38cd16aa3855c3ca6247c9fa1a2c25349f88fa662269d83215e2163c93b1663345d92f1471d65b4c313b47c30c7d0822c6bc86196d2d647cb093f0fa868b50e49ba0209ba3e4cd3157521))
(br 168
(k 0 0 0x0)
(br 210
(br 150
(k 8 24 0x53854a9e28e9b9991325c49d893a9e40c568bf1a65bcb89573428faa623e978a4af2206618b59c61662a68fa162061c881a7e36430c47ca796689847c8b32629e9d8ad2c22dc8593131a5e4718d94cc0cf2263a9271ae204b88a929e8c8bb166634db0679162b45993b1c63645b9271b65c5230274b71d6a996f2b65e4d492f08164c2fc9307729c18a2ee5f9ae36cd487b15a4bd330898968583151f26e42c314d336416e8997629235cb08ad17e2ec51cb9a9e0c44dcd909144c3e871132664408ea1135c46c98649d17089b1a1241225f88b01a91375cc31562b45b8a383928c388bb05f91964c5688b16e186518bb246d58d584a22e54af217e266d8aa62cd21)
(br 140
(k 9 30 0x9d30c539471e4388932862ec59af24ec05f94f275335c457ada2fa4584f845c3ba665f9232624bca911317e4bd9d16d724103275531866780a2ce95b1335b5710e240840b0238c2da245b96b4a4826c1e48b0b624c5d93b15ea489f07919c22c912f26e422cd32d2266b1822b0225e1523c8b92d26a498927274175b131408a2ae8b97e349a106294916a5ad0317644c9190f34227c979211c645cb8a9a06789f244458790fa2045aa42274629630d26745f5491323a84ccce8e32923a9b60af524408452461c4dc8990a493e4856d14915e2652f149604194692d22142423ca9a274b183566b9174ccb194d2422925352f2d233d7114924258c998bb08a24c4e8692d253c5a88517d40c6da864dd0108185b0bf1dc498af0c54ec1d5310d32044c88084abe8a90454bc4c5633421a4951370c51228f94715350c618b1a661023c8d49033123484a89995709f48c57af2204879171031a4718ea186a48ce8b9a924846da5e3725a82bc758289462ecc50ce264388751b633c314d30955d)
(k 9 36 0x6788ba660bf5c4c88a4a6254c858953225d8b92da674ab8b511662c6746ca2e5e4a988ba6651ca183ca924fcb58ce9d66249d82e697a0685aba2b51f029c3b8ab99e4cccea3e35c328c340c1a56d15626c5b8ad1324084cc4e95747c578992a42461ec9d89b1861866c89da5e50d0312f4fc8b95343c53c0a794e85a622bc5a96b2762ac918eb40cb09172869389c8c88711365851712a5ac4c8b51865e4ad96f2a642d1308f90b27e9884e9493422fc9fa1e03d90b47d3116e5e4c513211f29298a4e24e525532d62d45749d92344c2543da2e2266196f2cc27c4fd3113f5e4a39a1292634938d914e4cc4a92338c56c53c4e8bf43ca994315d2722d493a2626e8b94936c081216678c392314653c3484ea4e8781f52f2a5311725c4b093f22e44d4d10b06791f2722629187116a81afa5344c8db2265c48ba021762265f816abe9330fa5ac6697e2ec53a3e48cb08a685f8c31e4428a31871261c45d8b09235e4770771941e5cd0fa4fc5a9690c30cd1761ac6919e29cbc8b52165256d0a7205010931762446797916e276258b310a2045a8a32d215e4e4bf6a427e3c9160b395b1e477302214b588b27e50c5a865122734b0b320af30c5f87112e24c116be94e244598cd24628c5a87d1015e45d8b95cc07d4056d68427cd30b91862d43887926644c91aba0e24d85f95a10119c698791169b85f82fd312762bcab8f213147c9d9331a650c91aba1dc4d8999174dc1e5130fa1c41f4b9a72103226c6a9a5841aec38db19e684c49812d21dc428cd3324fc38881272808b51d521)))
(k 9 27 0x2cca9a064bcd492727e66cbd8eb3225c4ce8a925a524b593b47cbc8458b317d24ea485d2f65e44bd4f05394f19a55d1f40ca1a1627ea688f92d16e26c71a660a747c4eccf2662cc4392726e26c718b728691814c898af17e9894327235ca388b2666182a51f0e259cbf89b0814dc53c790af49ca69792865f45c95d12a8b8b88910a1a3e4ecb89472a422c7914f64447da13922ba605b118125451d892d22066c4a784912221dbd15d13e59816d332d26c4598a99031668f9311494bc2049d18633a3cafa0a92921242085516eae8a38f21742a4690a72cc4e9720954cd790459667187195d5351919931a5c4ce96d22e6f4c093940447c5392f26238ca382fc3ca5a734a19371a944c97838a7255c5b4b9296272808a5a62a78b689694ed6889896a5e61822d2d20225a27ea4a3e48c9789698626ce6a2e1721e454b6214e30c8b93b29e8c9791372866c4cc98d34260cb793b1722a49f9811c629e464cc93f306a49130e25e45dc9c92f45c6193157438c538c32ba5e4a791312d1528b8b942c42c5249f9b937a58cd88b947c988dca466057d13725e4fcd6991392246cc90327652c9c9815350d)))))))
(br 134
(br 98
(k 8 21 0x26e11687a264ac45d8f0c2272618b991b1866b88b8ee292678a70af06735c5487f17643c718cf0a7a922bc9d9a6978b9889a2e4989d1d62ec8dae62cc188a92f22043c8b710e46453a9629e35c2bca71d644c5246f08a0de448a498623230889966054bf1390c346c408b32764dc5488b14b35c6790f15b46491a0612f5248b92b332998a990b0b72ec4f9511174cc544af1c609d46ca985b0d61fc8599e2967588b8cf1845245785d14269867a0626e44c999522261bcb31490692a42887925e544b48379120f2229530a76242ac6114f2ccbf55c4c4a5848a56284a493b32220581067a1e29e978510f627c3b88997e2dc2e4b888935c2e4c3089604a3)
(k 9 32 0x48410b274b90c31d5692b62d2bc92f4c5a10c34ec459631d42bd7913b38c8b8b70cf55c4985b90a2fc5c89d4640e2aeb8a262998b48613122342485d232042bc80a0eaa888783899e45c578a71c644c5f8db10a9c830c751514e4a10af2f23c827435d69654a90a38979c65e5b51ae4ccc090b1a61e49107b05a99eca8a10b54ec3b88b15634c858a912116a5d85da2e0b52ed130a20ea4cc8b8d714e5b88193b2045c91227633cb495b32221457841142272bc9511c62057109b827cbf1029792111633c618958c316681ad26049182424ac6917636c9bad224c509812f2c48c4a622ae9d9330f28089793926e4cc3ad2b21e2dca8921126081a72909612a24dcc7853a565cc51d1735c0eb29e4e96b2ba5e49190f11245c5aaae18c548b311634c8597215e0de64cb58e316e28c5ca72584909992b6574a889796a22c85a262723ac1885f9430622e5132ec0cf29e818bf146644599792a21dc5ca726188189799e3ad191791712e5810db0f23aca1614a4830ccf0790a325e36ccf0af2fc9d0b1921256a391322430d3f14f0af4c49d96b2464ac2751b0774fce312125e5250b0c31711724e44593a698b4aba14e4bc4e4db0cf30c1089ca6e1663c8a917252443c91216ad89d8892623ac9091317642cb706193a56d1706d92f33c4ed032b64ac8991735c2762bd1b25e22e42c518eb20661cb584bd6946cbf11b30c1e5310eb2ae4fc448a94ac918618d74841e40a5392cc29c918a924245cbb0bf15222c5193922614e908db1ae64450b12808dc86b91725e2a50106bb0e5f8c3149184c89711016849f9631a66645b4b88b930255cdc9172c24ea66d2840c979124ac9f90b276644989610678a917697a022024882bd2f5e499897a4625e30cada2e6041a6448bb12260444d011b945c3088127e42d5703c8426255114712333c8b933302104b09011c65a4408695c545))
(br 144
(k 8 26 0x36d2f24627c458a92d6989272da2da8b9912c263481896a2628ea493f09792717ea486793f2e50b050d030ee6442ec733062a45989f465850a922e2262e6d098551d9508b9ae44c9f93b21644851cbb94e4fc9d8cd11730c5dade3621cd25ea489ca2656ca1a2e62417e8b8eb46448cbb1751ae4585f8c20694fd950fa2920e65f90b22650c4bc6b9132da8b8a99162cc55c8993e0d71a5690d74ec2bc96b2a22e5b98627eb5828e6188b1aebd87336227c9183927217e11b35cc319a2dc1c8b32d2c3851d1925aca88927e6788b92f2a5010938b69ae58c618bf22660c42a3224cb99432c246c35c6188f126604ab9731b64bc5f8a90f6a39171425248589da7e5a898898a722e48993b2ae0af49c2e8b92baa385f9a61026b8890a75ac5493f1162d46695b4ac4fc5fc5257714654cd72764c44051b21634c5d89d1c94bcda9272866645a86b8bf4ac584cf32a2e533)
(br 140
(br 84
(k 7 22 0x9586b82056733c2dc691f4969271722fc9da5e6d42fc9d0bf14c898ada562923154753c2dc890a32965c48991612f56c938d728e5dc4689f144d083645125a1ecae93128e4bcd0af20d74045d9b60329ae628bb15e53c978bf08d56c758ada2616e918ada5617e6d8938970f222cb928e8b85c55d38c33cb5)
(k 9 38 0xad8693149786b91713745c4b8a323643c4e54522648c988878a765c5b8d70af4ad5d1dc1d0e218a5c81dc692242b6818c22b62ba1dc1d33c3e8574a583a234449160d75244691360c0756f15b0459466c9661b216610e8ba924f8dcb926844e881aa22d42be53cd70b533c7592d2462069b96f1562ec33c4c50f1864acb30b349c33d5b14b2dc52cada2e24e3ac5da5e1173151320448cdc8618a24bcb8af214e4ac49cc322656cb89472f24bce308116e0ee29c4f9762cc5f81c95e214498409c6102ae8458a716a2fd511b95e4db09798516f52c5d8773646188ba8e15b364a32262fc524ae90325e30ccf04f96e314890bf14740d2b15728e3145d9711d62dc614bf27644c5ad5325ea881b251986e285996a05452b28cd708733c43c9f1562dcc891316a2ec4acb322c54435d2b16e43c52cc8a2e704898bf514624312a58cf166166b794f3649782898927c3886c945262664c89c51122d489862ab64081e945184205517243129c8bf0cf11e2fc3b94f21eb88a391a2ec51c30d033066c96f15b1865992f16727c34ab7aa630ea8852d032d49d0599273640a92d25e0f249cea8bf32a4b4a28a745c5a8e89761841e43909f226dc8dc8e2bc85b92b2922fcb897928e44c979c63123129c8e30421849d94908196b544ae94f22e409b6228898eb12b53c8d92325a08a9b88b9b22ac4593b1c626e13945ca28873141152d2865c459d3b2262ac5792f35c4eca799e0812c6524a79231368b93b19e5d89c96e0a72dc8b89799e20c2dc8f1492fc2fc912860d72863c93b176b88712f21f4db0451022dc518af2865c46791b256174bd9232cd01))
(k 9 28 0x2cd4925e0b30cd30d4915d3646d8d31561b25d89395e81953087a92348d717e2e42cc999271030a296d3647594745c98a6e1b645d4f4e43653f03653143d512d258404936d3138cd91ae5d45c94b28a17ec89a124e274c09612d2624c18e32a242ca393f1021ae97a562561c651c4989faba36c36cbb16a1868b862a769c8812c25a485a2626e22e44c48db919e5f4989912c2544c0995114e88459034cc4cd451b92929589594b25e48cd90515e4b498934242c40a020870a317ec48cd14f4bcc18858e6336719b92021026d9330795e54917216656ca89532f27144e8e312f42c998a20cd17e60c719011b6a499905fa1656ca88f2172a99330e41162443e9331445d14f1a46c8a892f4ac40db515d65440d2346c11b2cc41a9e26652c81a6e51c206679752923152710b18a478970c527c166a795b2065783797e19eae885a561164cc978d935c48c6c91b19936c9794507a878bca265489384cd2f28e49c9b8891274ac59a3625e4f99113f2569182a59f32a58c939751b68b88ba263120791aec494726649ca912748c22481056c335d49ba920b735ca295b1a64ac6292327e224c898366c4fc67aee1132a4678a730649c9188b29227c6914920656cc193328e58ca983133250cc889f10249c91a5e45c4bcd953c202624791b21a440d5313e4bc8b93f28644cc304bc6b8d91145194b14e49c8bb0a36c678bf4e52d5b46695d2d22044ccd936a4ecc191332248c599672de5e4a892f2b6226718a9113404818cf14958444d4f28643d71)))))))
(br 76
(br 80
(k 0 0 0x0)
(br 172
(br 58
(br 104
(k 8 29 0x1fc6191922648c9b89b0e622c938d92ae43c568e327636c698850a995142c69967066a3e49cd910f4cc34d3d20245c869192465b8cf093aea2148c93727238c6d8b72460b44991f1a653811e55a3e4644992322e4e4868ad2767584fd2f23e43cc093719a49c6c93b24425e6193724e274504c10c34ec8f93915a21621e49c9993911e9e88b33a4ecad96e8f8d918250c758db18648ca09031c66688f8c34342b46c8c344c23224cbf07147c30d131364dc9d92324e43c6d8e303b84b30c9c88f1c636c558932464dc8f90d29c9113b33c44c66aa2b282fc4f4b715a50471917334808a70fa19a458cf22636495)
(br 134
(k 8 24 0x12d1d64e9910e2404a894327614747cb290311f45cc88712026b8851c626c2fc5a8eb1c68c8969b60b535ca187314e53c8193b10a1f44d8af4b44895b20242cae89b1c629c5594327eba94b21e9782bca717e59ca195d0ba544899011c64fc8798605fa5a858cf2b64dc978b5274c88712a65f45328617e2d457a7e19e9d9010eb1568f89b1c625a5b90f5544b48f8eb2029c89506a51f0b242cbcaaa5d4a896533410636c4b48c97e3346baea2165b9510d744c1dd012ba5f43688538a988dc85f8db16a53c5b93b2bc408951161b48589122e13a594c31363ad150a099a1dc4c4b712244c7591725a29d23)
(k 9 30 0x23e15e2443494121647d5d2865793b2164dc5b8eb08347c539333049c88fa5a23e9185791f34c0d32bc9697e2dc9da3223e15e5f9412724b46989d40c0fa2bcbf43c1d66090214e9386992722c4f43051911623e5a89fa4e206ba88113b4c4a09ae206574cf16510f40c4bc989732ce4e47187d28e29c809431aeae8aea326188508a93f20648c4553d25a22a8c86da1e608a721638c558608969034c48787d2fc304d31361a46792a08a96e4e49685d1564f88114644c4a9b22164bcb585317e6749c8e335220499871322654b28a194f35628cc388b1a62ac608b715e35c2069e881aae2bc4992f28e6bc48881b5627a2d88110b22cbd8eb2768f86d93138c17e38c699a929e9799d16e35da510b27eba89f9b24e55d13d544a099a05a8c128648c97a3226c3e89111930c3baba2324e90b1432bc6c86c99a11f4e51314349c16a80a822144a8baa5a45430c8145caa82ea818eb23e35c59392684a088fa2627e6c9510d948c554b50334e326e2caca0db4c48f8d92468a8938ae93e47c5d4609232aa3646789b15a9885aa7230d01113038aba34c6ba5e26227c5b98624c2748510310b5751f02ca164586ba6650415e81a4611f0e2206ae99a44c4886693630427cc31ae1ae9996a08197e8f8db07144c698c116e30ca088fa6635d53165404181574af4553d1390938d7062214ba90b1659d23e2aa8a923182364669cd45c1b69e9011312ca2dc4592744c9190b10a117554aea3e6346c95164418216a9e89b40c5691316e36c44c9322e1364288fb025448a8d920417e8b8db0b74cc2dca70bf42c8192319e22e618d94b4262858a712235cd486b8bf44c6749ca2e1828088991f216ca9150365552ca43c9f30c6d08a98240c6b8d319e734ba8cd085a6233c7186da2a13e388a71315ac48c8aa660e2d086207a0a6aab3a206a09813222ea35c8f8d31b9454679414041c4692724b42bcd925599)))
(br 138
(k 9 34 0x49d3128a544a099b3162ac859652b657cb78eb29624cab8caa3243c4653d2cc30d2f0eb5c49d89d8b69312ca364a08a711e5e48f97f49cd48aba7a232c297110f544a392f6b415e3648f8a71c69393d27627ab894721e3ac97ace48c1574c487aa65144d8952fa4ecc49772963aca390b2ca5046192f246ae847c772264c47597e06c93116e28c8b8972cc4195b22615e2ba678690e62443f8d913e8faa62b45a8bf28e4bc759232a49985793b2162ac2cc1e4e328648ccf2b618649cb70a7843916514cf0d61fc554e315a56c55a3e19b2aa50d1f4f42ac91aae1824ecaf94b216504429572461868787f085595130af23e4ec1fc7198215e5a8548fa1363489888a2ac5692a19e47c930c310f14333c5b96727a48c4ed1f2ccad8e31562b4d90579524f4cd8972162acad9014bc1572ac275ab2c62dc4b86319e27ca90da5744a8b52f643c4185f29e21c5c8c308526ca58932162825997e17230cb292f20256ca188597e998a788f9828ba7e17223e6787f0ca26c47cb512a23e598911c629c28ca91562dc62c0fa918b92329d80aa6211451c5d1462dc4ec9512f5bc4c49d8b916e53c4aa1e44c5595b2bc4bd4b1d60fe274538cf23e21cb78b909d28c858518d62163d8b52f652c27455d3115e2dca791f28e878c30b925c7597e15e30d1743445c27caf34c2cc5795d27e55449d4312e19e418a08ee404868ab90f2869889dae656ca38578e32e651c558b313a8989395719e274b711e16e9985494e0989272aa4ec5a9c65794313e33c4e965106136488a710a23d2f22e1134bc25e98828e9793a8987b10a29c44cb288513a548b527a5794b26633c8b9812fc274898c10ee28c598a722e498578dca62568579a6266214548b516e45c2a4af3acdb)
(br 90
(k 9 28 0x4fc8b88f9470c335c6193e51c2748b1723351712633c45c8f96623e2988093622671a7236c40880a4603493a24d9910a684c684d43c6650b2f211f4e4878815441884e8bf0b5a3e40c938c30f626c9d93e24c059102ca82a6790124647c66aca664569ad2a62bc558e31824dc5189b10e2dc4091635c664919b61c628c8795d1162e48f8c118648d1315d12742caa90134a36cc294127226e49d232cc47c1668f92f11f40c80941246204ad8ab136065991753d038c5b8af17eca8719b624c36d3b20249c49c9fb5a02a4d91311f35c608579669e9172fa0949501265ca3e2fc5b9472ee2c68589b1864e46688791f4bd3d12a25e6d82d2fa4048bae22a4654918cf0bf13a2fa809a14e4a89754342ca27c5791f61413a2bd852ba4bc8795128e5f8b72ea3043045f8b30ca1685d32a1172bc5f8fe206498879332464bc9399e15e21433c5936c0b947d532767186b8b19222748110325433c5f95224624ca88cf43519)
(br 74
(k 8 24 0x6b9031a620480a7a48c9885188f99a2bd3d2dc458669a61f4758d7114018a7a5f8d70542b86b1c62dcc1081a1e1f45590b2821a29197528a2e857843c9f8ab4f43e8ad345131315f45f466a721822066690f2ea33c250af36447c1e460a4e35c49d5316e2b475857a2611440cbf10f4e4b30af2065483b82bccd1664c43589398235c678d34f499887a064e4539b610349c6b97510b166365130fa0952d0db1a20733048f8b30f2214558ad11634c578b74f42e87d19e2a5190939828b90d)
(br 152
(k 6 27 0x8a1d668a4e4cc66a3e35c2750f27252c24e4e9520b347c8110303451f1b243d9542c99a7e19ea0869a761276546ca5e0b76545f8c34b41b26196b44c33c4d068a3e43c898a91742fd01214919191b66b4ae90d)
(br 66
(br 178
(k 9 33 0x3ad031c622c9d8b316e334b5a3e0d33449d8911162dd1f2ae12e59a162d69b89f29e2ce618d905ad0347ca9ae64e449d3305ca064fd2f16b64442c6c92f44d3d1270b333c4f87f2662ac6c8cd1c62dca1a4626e23e5f91330a54c938af13e2cc668b70fe26c618d945c49c67822d0347d4511736c23e2dc49c9192f1b229c51a7a6888b22e27457a1e206a88ce822e5392f0fe26c439a622e3acbf11725c24c912766884daa22ce4585ba7a35c47c4ccbf40c114ab09d27c13a68aa609d48ca996636c30c5b91f17e1a4e315e8c8b690b13a2bcce9a9504244348e327649c4f88b15e07584a3496e5484b8a72c646435d2f061cbf42c5785794e22c514d11660e44e89f92f35cb594f47c22e859864ec1a2979c666423e9daa219a38d231451722a4538af32235cb494f1861726898d332022a885933caa85f85fa3e34a1a0870d21132fc910fe07c244d93442cc3445f92245c2fca7276339510cf22c398268bf19e45c9b11f34c558af1ae8085f889b262bc6793323e2ac498b70cf2740a72a4b735c3453b1a60661a4c31165452d)
(k 9 31 0x13b0450d10d14bcab91909d09d344578d31ae22cd6893a2625e8c88a30ad29720b7344d90d924417222a4608a4f8814f443d170a716e4e92707235c9f94f1665546790f0925c91331a1b44089f32a3657d091897a325caa20a79333229e8e31b25443ea3e48cd688f90f2e26142688128645d5533440c899ad2a245c9c9b61a20d113345c618b361457834a0242c6355313936cd297931e204a899913d6b46688a3642a2335855f49dada0cd65422a8204b8af2e53d21e44c3e88122e1a29c8ba1665481f45c88a30c275550ba12f47ccd10f33cd090b2025e4489414340b24e9912f24cc9e92710b30c5e51322e96830d192a613b0454bd9516e1a2899530a9a327197705993656d0f10322c172caa162464fa7a10b0a71148c90f22654c718b70d72cc3fa7a4b4390858cd4f44d04536c8b94105f99a3450d13d0d249c3e8af18648ca097909267939047dc5434919271664cc619392824b48c8ba22e27a5b9b21952fc4589b14e34c938cf0da5c4868d71562bd0106185d4f48091f15635cc291322e544868b708a4086193b1b645cb39271b233c9f92f102554a089ca26be83262bc869231346d80502a50c4596730a0449989314e344ca8d95e45b8e32fa464348252a545))
(br 194
(k 8 29 0x44ca890b1c640448cd315e5e4548c11b24644cd672e65fc40d3708f3aca186ba5e38c5f94f13d47c17245c9d25e53c6792333238d27093a322fca892f2bc898244d120647d011132069f85f9b610144c3489b1a62bc9385b9ae2e4a984ea7a23e998809c622661a7222648cd90c116e548758c343565047cbcaca44cae8c326620469a7a858ca12321a2290b19e304939a131a2746c93935a3e84f51f33410108ca668b869a3e33c40ca313f3646d8899171d642cb3047a0629c8991923e36d3d19331a38ca88773044fcae95e0e368c34952b28ca1ae30cad0fa334aa84a232be975)
(br 190
(k 5 19 0xae8bf22e40c878da22c938c3134609391c61744095115e5c466955113504404d9)
(br 162
(k 9 34 0x5f95223e1c647c9d95b1d6689130c135c38cad05796e4985751f34c29cae8e32e45749691f1c64bd330a92fc2fd0b5940f20a71e44d27644c1883d34456cb90d727649c618eb0eb304458d31b4578bcb2a1a22fccd1570335651351f2b66547f00e5653443350d32a4cc978bf10f30c5c9c61571723ac459a947cb58c317407b2fccd1c630d0b08b2b41a915ab2847d651943e9a22fc9d8d31ae2bc4590b4b48c94b15656c579132ae4bc9d9ae1f46896720650c29cdb1d62cc44cbf21638ca90c32260b929c618af0fe44c2eaca3347190b09413496aaa22845d1f1ae2bc594931864ec2cd530d136c24410cbf1362bc6b8c343428d0b0608ad0d621a14e8f9133441caca54d2d68436c24449ca33442e5370af1725992f27e0f22bc978db10e868bf0bca1a27c618ba25a858868726788108b8a9134bf8d324633ca98eb18626c718d117259c128cd15a4cca1ae223e15315a5b8c30ba5cd1321634cce8cf1366c86d9530ad04523eaeb8a5dc6192725a15a8c92f119195206ae9132a6094608c319e36868836d1326643cad1664ec44d2319e36466848c6518643c47ccd40c9692759443c89a161742ce344898b72668f81fd1f35c67885a1e5ac6dae29e86886790b19a8688996715e56cbf15a2467182526649caaa8227a13d47c8997730e624ce89f2824cc5b8c3194a98b2a2e08a3e87f0d138c678c3a4e35664457a1e6846695521a9c80ab17e2dc678c368da937a59cb594330e172ce9a22ce6993f1135049789795a6542b53d15e364434cd0cd2043e8228ba029d034bcc996b2269e8d128655c1297521ab88669b6a884dd131b24f49982532a4e497927181093b2218634c718eb0e330429cbf12622e6caca328459220f445c5b95a06d644d287b2825e46c9661563e9951366886c99e1a240886ae217501)
(k 9 28 0x4fc6d85f83d1a633c6da5a0ad45c45cb71822e40d68593e33c5396714f43c45c9316736c268da18621e36a8605f85f8af35c89a2eb690f0e230c6ca7210b13e9f98718245d5d2e56749cd193930e5ac6d8931d62bc4f4d7166011645ad13d50c3884f4b9216ae84e4b5a7a51cbf95b29e4b447a461666c91740c66551103085b32d48d71b245d4106d1415744f4ad404186368818d31171b51f1c636d9d12320644c166bd98b47d79045cb913e23c8791325e4f55d0b21225689e96654c25ccf15d4045ac9d0d215a6d8e346407b25e1363488f33c998539823ac5686b1468c93f0322663ac8f89715e2cca189b25e8b8912163645f852c6d90b0d696a26504a902cc911a68c8b712e28c245371263645484895a10149c9ba821868789395b4e4a885b8d90b325c8f92f13943d131132fc1868c8a897e758898899c647c858eb6742dc30c5ba325749f88fa7216e808619131cc9789695a1a444d411523ad3b12d23e464c106b1862cc7185d07727c16c3696e1a42449315b4e447cbf11744c859792e4d10b712d0cf2164e94330c8990f08ba5a2dd1f1360cf4b44786d94e44c5189110e166a095e25e35c3909b9d640c898af28647cb390f2a25f8619c622e8085492f22e43ca39011d629c274b748d0d))))))))))
(br 139
(k 8 36 0x30d251a229c438912364bcb38d336430c590a72743e8d726650c95829cb74344d82ad1325c2f29293e09d29cbf0a75542dd5705b9a20d72dca72a481828a6c8d12dc388592aa1ae8687d12250c9589d14e26c759262064b49503699a2fc998c32b428a2ce619531d649c6ba8e2dc898cd0e25782550d2262ca329821a2113344c32cc1a21a21a4579b20b446a4a2244a84893a2f23e8928b250c9b95519a674b6aea0b6a1a28e89933152234b4aca1f4c089ba8a226ab875a5e16ea78cca8640c6c8d9aea4ac2dd271a685866860a165a83b8b328a1a45b88112a36c458c112648c939331b234c30ceb4541a2364578ad23652d652064bc6a440d452a65f89d0851273449122a34c40c4b89d0d9454c30b70652fc9599d1665b57509d10a36475145254595550549225a82b545127344a1aae1862ac2ccd11f501)
(br 107
(k 8 30 0x5924ecc85aa025c44046d8591662045a9472aeb896d1224e92d2f212533d9926216a5689e9822ca66a3608140cd913f24a29e494db1654dcba97b26216e8982029f8252dc4d9b217e2ccbaa0608317e80a8a2065a88197129c609520a915e1cc9ba7e1d4668b51865c4a9889166b3833d1b2fa50ca38679894ed5d00fa5f93a30466927262514929b63652f1654cc2cc3f8809b62bc9f09fa8e5ac4f92f0ba34c998810359525b8a715a3045a82bc5a8ab0fe8d8a717e2cc568c136c4047d28a4a82dd011b252c9b95d1d628c448cd24c24e46d3d1b24cc38a561869c826e4ec9792d17e8d89795230c5987d2ce67836d1b29c46cc105d5145153108d95d2fcbe8db29659c228751868085f8531661944c4932c64bc4e8c344c33c9d8852666d4ce9032725a8e48bc99a40c3089d1261d45a9130ba26d250a74ad0d)
(br 103
(k 8 31 0x2464c4a29750ea254a58599b254c8aa4e38cb895d13109b2dd3f2b616648c4995b2e229c68a4a27a6d8a98b38b329e4f4db13b28c4a9012ba364ad95e246a1939052d2314e55ca19711b654c4d96696848caf51c998919472865942f87727a53c4d9032f63643d95b4bc5949fa6e0a949c4796d2d440c6893f30c42ccd17904953f2f6254ae96d262719532a44fcd91a256c61859a062b621cb50519522ca5993d0db3442a503296206978a588730c36cb517125e4f46894b26230c2bc8738d4f1274dc36c5a99a8d8689010a94544fcc32fc59c5145149d92d186554ad94316628caf2fae489d89d08ab685ab2a1524a8598fa24a515310b50b74dc46d251064e4a185796d48c48d451252ca9d85ba1615e6190311b2fc99892a62668538b313a30c5f8b54550d)
(k 9 36 0x24e27e494a9859d1310b24a9896f2aa2268d93749cd110b24c4e8eb0d130c1534b49d96524a5451327cb886caba4e41a498a7a27e998b38b326227c4e97524a91846d3736c23685a1a0b19a24b49891b1a449c9f95529e56ca888b27258c758db1464c49990b5150104294516e9396528e4945489590334449d2312612746cd929616e4a9712ba36c8694e0b730c898db2e25748690323c304224cd2d430c85a5e018d4740c4fa5e54cae88b27e3346084354509512b28a2d43794724621cb2a1a5c4cd2862369e8ad0cd4944590113a718a91d61865984796e364af04ecc12dc9f89883f95248c7710d2242b8ad0de28c1f49513e719430e221c7589704494319c26a4e28a48c1fcdb09e49480a7e246a7871aa6226b58750e324c5388f04c44314e6085727a404b30869432ca48cae93d304a996729e22c478a951c4e8b51222dcaf2d23651508522a6982b6594b19332a6574a896b1a659caa9374fc81a162d4c09732ae2aa5144a84d85490a2b43a89d4b44aca316a4cc699031868089599a10d4b4be8d353c5782aea28b512a5953f1464cce309d1a2254aa96d0fa334c4880a621995950b09338cb88a9054a6ea395313140cc08af25a19a95a3610d42cbe9655a419a95a7208536ca389f2ce4e44989528a5381dd1311324d2512b26653c929034f42a43e8549b6494968d314e0895145a8b2975146174be8b51a6a79310ea1c6929432bc4b4b28da06926224c5395e434608d31464dc5a8750fa4a89b18628a7588093e13f236808691d650c3e931344405510db0d126230d1b4f42a49c90d5742bc4999a59c2749ba561d65f453cab94b2ce574b49454c492a0622618644d0d25640c98a1616758d334bc1f455d3129e21c4d844c98a8e26c4c57d4345b8152b2a7e29c5ba4a30c7584490d33a2e6b28b510d1524889b10e21432a3b8fa50cdb15727c55c6d8b729ea985b8db2cc5950b27a18699981454bf))))))
(br 160
(br 95
(k 0 0 0x0)
(br 64
(br 103
(k 9 28 0x929225a90d0cb4046285aaaa1a25b88d059030c5949c8093d42c868bb18aac94517533432c9b090aea254ca85aa1a114aa84d2023445d92d246494a28ba9220b548c2d50d09a42c5b94556446c9198a16e29c6691a348868b5236494a30b54349e9ae16c8090b053a061f52724623c2689311b20242c9188321a4dc718a70d71144a9464943b8bb13e4b44d84d91a24e274cb28a16a514d110d3148908d2b207549c4987d52434cc502ca42234c329e1591a42ca7e186518bb4540a7315272464848691b1166248196910b0858b25f54924248c2a89290e1f41acc31265a8bb0a3274a284aa621144d8cd11a59857497967314a586511a1145387d0b319c9989709b1cc1943b8e31364884d89d1122ccbb09b04d22a5994610a6d83484390a5a89b92748429c48a061b6658809312dc4541b6454434a328ea78c50a61dd1b10d224495212661664d9ae54849c3454f46cbd93f2ce13a9d92d2664bc4f8892b251446d011962ec5152319a234a193714542c11b2cd0127e51c4f9370ea2342c88925e4cc6594525a454538d1254d9)
(br 107
(k 9 22 0x868db16e1a61b69383f8ab96e898d229c27634926262c083492732c4f486a5613f4549e96621a26e80a2e2b69288a8cb27a9084292122e29c55a3627a06916e8aa7625649846cb70ee808a713d2026a4cb2244549d8891964046689209d1965149892b12646c5690d1643348924a305031313325f4b68ad18a514aa99d30232c819174cc532ea32c8188b90349c9d83f8ee56c26d330b522446d3111a21a498538c53042252118d2b446d2b04394b31525062a4a1868195f13e24c999591829e84f88712730c9e88b96e15f58c929311225ccdb0894842148b8772b44681dcc12cc49a2aa48a48c6a4a4dc2dd1b11b4ac4348910d2744bc4bd0d5cc49d3b117236998ab94b12f65ca788d11280860880a765188088089345495853a4a6d89d8459155cc9398125651c3e92544c13e628712ae4cc958ad1125a86d94f1564fc3e9171264949b92b16a59843492880a4e8999616a45521206548548871221649789528629e46ca488b1264cc9d8b70ca6288da6e0ee5988a9364ac6044bdc129216e548b313e454d685d0ca18a6688a9369288a8cd224494cb080a269e84a91b40cd9)
(k 9 30 0x8d89191211e90844a1a2147185a8b229c598669d621a46cc512155429d4508d880a2651c694c42d4a91574cc4f4998eb42c2ccd9040495334658c11c629c858d918a3ac5495952423686a4a08f2d4668590b519a21460a364ccca94518a274314d90c1866b562246c94d2fa51c7194b42c96a7e13a92859a2a1c60fe8a9b61825492310b4844044c49eaae1c6484db11e2cc5652d19d13a4b53f18a454234d90cb1d654a260cb1753454914610342c5a8d1564da88d10b2246d99524a16e36d1b28a21659cac9453044049e94348c1668d9b22025491508593e2dc759231961b25598a53a4e16f30c1655f12644c4a93f1b60c34049684924a2544043aa922029f9a216a0ea254d123c4cc9692112a4dcd30693144043499a17644c454c115a34c9f8cd18a44840487182514b99152064b44488d12aa78334ab13a4fc498618e613f69cb32462246991529e6c85d9132a411e898a488599a938a789d2266c8449274844051509b29286866a661b2524aa94d2da53c32a66a1a9b86ca8a22656d2d0b9a9221a314c11a6216668ad13753c4b557266454eb149060a4e438a4a5a3445686c99a4cc909861825496e02c96622c4e861a0651452569226224548934045d92b24a2561668088b10e25a5d8a911224a5b9593645cc91a1a19a698ac901454758be9674cc44d21103292364a292b2c6202999252422a453a6e4fa2e214d11822d45d923236454ad93f2424dc929451594344dccd2624ac2ed1311324c524eb0c338c4ac5397336c24a2363b89334236c8aa2e4788d9172269684dd012661552926192121a494489431765449b94e3ac958d340c36c13a4f8a72ec968e314634c629032249d824413a215172aa2349e95b256454a730c9b8e313648c498a327e34cd91272a52f)))
(br 103
(k 8 31 0x9d22a1664fc989570a61bcb996e24c659ae2441f46597f2ca214ad8a729e578d11311aeb386da4626248d431312ec998539252f64cca194b24653c3d91b1461ac478d14bc9b9212a42a4909120d72624cca929230ca192128e365032722d22446c9154f41311ae8a86bace28c24657a062ec9b88a9034bca90aa26c3a93d1868085989118627c8185b9a24bc1bd2142c2a4979230d632c5d8b31b630250c3e8a31ae44854a421124d8d11864e50d0634b72025f450db50e632c2bd2315d434999032a49b88aa166044c43490d03232c859750221b5952421d49c8611122ec2a93d0b72024d8712540cb2bca69652a4b49792b653c808711061ac4789196e29628c9d9252b6594ba9664cc9b88909142c8686d92f2066b89b1864e5450b715e29280881a4628c4f93110a514b490b11630c598911b24e4cd)
(br 107
(k 8 32 0x29244849cd914652c6d877302574a893304a9529884051b24e9d89b92619aa496e40c958405132ca224cb0e2266488a29661221b2b2a72226ba88da7a0435a9594b72262cc809951b21d4228551564e88d90d34c44c8b95a08b364c3024c658c351ca7494514ba9820d221a2b4891562742b5692264942ae524b709f226658a3098a66524db09d4ec1b6998a324c1a45794e1a9584569491494c451a4a49c869652f6574b395f2761dc5598b14e404a194922d7315721c4c480a3622412532caf1f44fd4f2a42a42a4a495a2c8999a61524048d8851262b44a9453023045253345c1572025cd310fa3045795229c4993d0c245cb30e20de2bc5988729e27c9109d30c4fc8d91726650c518d327a30c579b20449b66093d2022ac538590e22446c89d4bd15)
(k 9 37 0x11b242434809652dc9284b89b13e0b71bc68a2642c8a9330c11f4890d114426c6110d0cd25471057976624a992b27e32c818c10cb604458d12742dc68871164304a315a055c44c671125d91b08e6d89d10e25c5692121a1dc4986f2bc194d12064ac418a31d621444ccb2a422a5495d1266085355c8d9432a25a43a885082674b287113a20c4a90127a26c8192125634c669560fa19a5b85da4aa4848c9f9a246ca487d2a66544a9032564544f9b20e336c910a2a064544f90b1d6434908ab256344a70d12cc3049086930c24a0ab9230ee3e9b6244a786593e0e45389b0e22263049085512a44a2a1d42a4b595a15229c9d0de4f48095e0c12bd2b2363ac2a460966344858344a730c254cd0c33642a45388b08090e4844a9a21164d89f9d62bc2a82ce35a26484929493341a29f8a946c1a4c311530410a85860a2a29c4e85919a28a6c868915494759014c4404759665b830cd11961a29192124a36c608cd40d270ae84f9a219aa2a2616e92a722c2494147604af22a55c30c712061864893a1d65683490a14730d490c33644e456a8a0d32746c9451a25b88a9452cc3e8ab819446d250d66d9152964349b89f1a25d851cd13ac9992b1134841a8852a42dc2b4af256434950809864948a86f28a25459ca92463ac5787d1b615259a4e0478952dd010932acad9492424942ec5b95e1b25247d0c4844a8a595012f24859512550c4dc9294917153c4954351c525330498af2242ed331864d861a5603596e8985ba6e4aca1a16272598a4aea668ad90b22a524999372ea3349392b30517)))))
(br 144
(k 6 20 0xcd0d14648508542d2739a034308450851947587d09ea4ec093b22617651cd090b4c42a45cb2a2244645c8a919a33c329332dcae8a491908527517)
(br 64
(k 6 27 0xd228c6c88f1361949998930229c38859a8a1343088915645c3e8bb119244a8833242a32688ca9424c44e975085434084c1)
(k 9 30 0x3c8db2a653cc0869206214599610ba99a3045083351b27635c692623654908a5c436c42a5613e36c718b32864dc9591b48c334688ca18d32232c6089f206a4b1227a899170cf0ab17648a322a244860ad21b23448ba020d2224a49694340e49593724644c9992f0cf3445c5a11732a24650d059292348599272564bc8799a5c83651727e5446b853a9e44c6683903895e2dd012064cc49d0f12f2ce44cb9a1a684678694e41a2a495d1b235c6d9913420d13351b21e2145c85c88a27a32913202584c493916745cb885ca1ad28a39132162bc658cf29e4ccbc949122404a9093a3219e9c9132460b746c9192711635cae90b1a245c4e458d17136644b088baf235d131391b25194311727a55845d392925999a0c310b3346ba7a44c348bb16e624449422ba5486cb02057952488650d28685c51929e35c9f93d26649c868510426243a981274334c108d853d3d524b32a255c9f92309799e8688685114e6182bd3d49c48c8993e19e4fd3910d4cc16eb388c96653c29c470cf50cb088ca7a4fc2c88f1562324f9792164cc869a20b73455d06b90e232364869811665854b22633427cbb2668b972b285e43498908a334608851b23a9610d94c419630c4793119e46cb49511462cc228b734268a322e41a28cb0a0d25488cabaca85d8042bca1a4c4b911232c129510c222e4c5011011a422e4fca9364544c3065202464228d95742145b86c9722241c8452a26886c92b262152898cb14636c5949104a1844495162419e2f21088c9b24ac999726e418869202165390575372ae4ed192564bc938bca6622e85837a621726884b8e313ec48869122d2348685012a4c112f1ae2ca2ac599912ae8b93b19e1b29993f1134ac4e5270d948c45c6921640ccd11314f25e2cca196720636c66a1e42c678e32024fcb08d915225e4cc958d92c22a5175c545)))))))),
(br 136
(br 137
(br 113
(k 9 25 0x2ed55164ab8c113632a908ad164af92b12a46c664c12ca5342b58516e2b24ac7a9210c6589192fc1bc4717911b554409632642ec6b12b182638cd0458a7b064ecc718224c3e8639325085696b1422829592d2de40c8d87d59c2ec959391362b4a6875167594668a11ea9982845786530a2ada91593044dca08992ce194de8fa30c428aa9852b41426196323618e4e4ad3d40fa5d96f0fe16e8d8c127430c9103b8c32bc398579ea5c4a786f0fa1854acce96f4dcbb85698e2acbf03e9372bcb79770ab2fcb39850fe1947a8850e6264568618992826393e10216f164952e21d43493d1554e4254990ca13242a06232614608a113659c618f54cc3d48d963206544d393728257c9982b4c2aae2c4579532ba30a9b90d16e5f84c9952c6544af89b2142eca109695a504c70992ad6509915d18640cb189315a11e234349892ea5a47521a578ae8fa244265410753045889d8c34642c51b1764cccd4bc22c1629596509c94d4355510a282559850ab484bf0751ea4bc7b1361fc46881037899274b70cc9321bc358811164382c555102614ba9862822324a98209ca9e5f8c1266264ad0b12566689093913930ca10579822826698d1895e44189110e2049989d58c3d42b4512ca15ab78aab0a282ac8ac8aa15eba834a5a1844583a98210e5f98e93823d3b25a554bc8a7ab24f43c89683e92a60919272236b587a893aaa4e43788d922234654612eaa085f89c9551643c9852b41a47a857a7221cb1857aea2445689b14227c990f50671bc578bf2dc49c4e4752aa4b56509f1942bc9093b0959767a92309d4b48c88b139162938c125e6184e8bc9550fa4bcbf214ef)
(br 133
(k 9 30 0x6a8c319a34c41820d4d49c1a6998c31273345a93e27a60c690d309fa7a48cb68a113659c4493e53c7596911654c5554d0c127a49d630775444bc7a95a1a69682552f4cc2b44a8c12b23d45089725a4bd372644cc2662d4aeb2a30ca0a5e25eb497626e264418bb21c23c8695933224490959352584e09412569f93721a2555509f10d4acac96f12a4c8aa9d62566994327a1595552f2e613e43551090ab296853c61a5e485711552e230ca795326e22c55527256484ad15912d0d54853f2a24ac4492f1e40eeb889b90d10d12a4f927264958894cc4bc999712564844397624202aa4e4dcbf99957cc289b3065346198d0593d4b10bb14443830d550f525ca887d1a64cc990953044ccd50bb5c57909f1221a45fd5929a2eca088910e4ac90969574bf04c9412dc4ac3a92f3025a85b8f21642d4c30553044f4a1860a82348132484b527d590a08992ba2863c92116aac95a16a5d98e28224eaf8afa7e58c4792325a2ecab8b715d2d63a8c315f53c13e448752c648cbc8caa7e256ae98d063aa22cc508b7554b28a8ab21429690e12b26ea8b4e07524e2beae92d0c630cbf16e978484795c589)
(br 93
(br 173
(k 8 29 0x1511644a8999aa2ac4cc693125545ed412ba2baab8a0ad22b2618225212ba282919030954cca793b1554b450d851555341f59909d94f564908b32ae574668a13124ac4aaea286b28c49aa097484484af2be2fca188121a654c296512a55497ad28b8aba7211730e58ca8a82664b295912f1d4af9332f24f49c94d2d425e45c892724842ac9c93b2ea45c9e94d16927245d6f24222c5f96a1422c89c9aa2cc2d44aab20cd5055f1411414849c9652b435456a5a6b8479692c6544ae93d2a650cc38bf2f230ca68f52722d51913b22d4333a4aca787d4845989d2c2634bc9533d450555139254af985155544a68b8a7a27aca9750590ea6149c9752be34c9e8ba9226a4aaa5e1ea4ac4e4b532a204bab320a0a422c87aa72ac82c84aa9e30cc2a5a2beb28c39971862cc4b517464ef)
(k 9 25 0x7514f1de5b5392e2594225a92765648d8cca8248c2765a8a08b53546184bae22b23a93919a97825e778b718e48d5d11a1444394d11b4dc6a97125a4ec5d4b294327235459a9e30d19057cef484f509ca9e29e25e3e85fa6e8c8ae9395641f4d712f0d71372044dd2b27608a4aa322841c53911b55c6b409e9790255c289a9332ac85ed3748c46d0d2d44e4af9752b2595410871a359422d7519a6d47a91b2560de2dc66a3213e638a10ef232449851ae2c87a9860f54e4caaaaa891713929a07d57cca94d2d4559990b71a49d84a9790fa6bca18b5166ac8145371562dcb8a320b72329793935e1c4a18893025b4598910fa6a81aab6a7216aac93b2de584a69632be26e9084aa5a4bc50c5fa328b84a8912dc3a93922e534459372ee1fcb296f13b2b2408bf0ba30cb51662ca6685a94212a564d50ac92a464c135c5744f5212327aa66256155604ca97533a32ac28ad4dcae8654554bc1f56107d2846557913b3bcb289c9ea4b4618cd2b2c488c8750de4ac2de535ad2d48683eb0a0b22aca6aca2327a8cc98522c6155511930d69))
(k 9 28 0x2663343e8772ce4dc4796621c4d8751162b25589913330ca78998d31963347a8290f2464ad09d0ad334b39371361fd2f13315644824d392ce0a42491926e4bc4c96a199132116488b20745644c862114a88950d22d46091b1120f52b43494d1365943d4991aa1325a88ca561165453904fafe4e4a684c96a2cab889b9aa2be908b30992b23d45aa7e4ac9d0d716a4bc7f4cc2664e9565f8194568b88ea074992823549d87112a284658892421425a95e2b22da9c8c11a646c4dcaca660e63c89c9861394ccad05652f1644487954432e4f8ad272778699330eb2fcba9551de1de2fc4f9ea434a89325b89c8b71125e4af85f93213e86848a9a30427d632569386185a8b293a4347a97e5845b8ac8f2186509950b56142457919a2b2575192c60856145f9ae304132568ab16e244468cd2544e489139355173125a412a5f8751212baaa8224484d6922614bf2c65b5790bf11e284bcb322b2254c112f15d2fd1913f34c2725f93730a5542c881196b282d4b73342d4c31952aa0de978b5139142224692364845b4afa324ec958ab3542fcca93911e2bc6984fd7948c2d4c31392cc61d43276484959de155264668cb1021a455d593d427634cef0954dc9192d0d34bc4accd0d35643bc164cd1d65dc8188b1a6b182bd635942324b49d93e46c9f8ef2dc5644a8669ea30cad0b54e416a5f85a9822745b87aac63342ce3d52b2b23bc5b95e0b29c8aa2f21325749d8ea25e4f9a91862b46052b05a5b47a969272aaaa249c8b81774f57f2a25f4ae96b1272ae9784ca8216aa68ab2764f9170bf1211a64349112a6f4b18b316e22e56c5b94f1324eca68975b46a4c32a21a666a7226e0d5165391022c6ae85fa2e17e488c30faac8b296319a17e5a8bf92a1424b9174fc0fa5f8caa1a2852b0d319a30c4e4bf2b417e244bcb1a0f2274a893d2322049d9215fc3f8c316a354668892c67aa66588c7))))
(br 102
(br 113
(k 9 27 0x296c2a722ed2f24e194418b493d1324e45895a272246ac8ea26e9d82b4aea7a50c3a94d58c4ec4bd375244098558ca48ab2d249ca688b2e248c9db4a13d2464a897a921e4c68652e2ba8819414342e291891a6e8c840a4225e48419c4789f2f650ca58bb4e4f5090a6e948ca8a4a4e2caa190d094a4e30cf52ea1dc479712322ed1b14f27a4dd350c34cc11b232578ab0ea4d4a59212d24e4a4929276978a0a4e4cd2b01652f18613d654959372c213c468550ee17ca70ad49cc709f22ca791b1462c425e8692b20c1424f8fe30459a1624e1271e4458419464ccb1246464b889529250c9b93913721a60ca096b2b658cbc86f0ca1c43594324e1643b8a72bc48c9996646ccf159132464919712924e45590319630c958ad1764882bca79512424f4999371161bc4793b1068d9711412b49c89f18e4b83781d5652643092f2c2564ba80ad5e4952ba2442a8c1176ca8b11661832be4a959266534468b12a6a78690999295e4509672de5b45986504caba3055959430a7a25e46d850fa2ba9a8b492912926e4a8b3a7a674428612c26152b0b597915e10e6251b2ba3795725e4ad4912b18e52c4f9612f226447895a9e4bcb684a497a7a26485042acaac8b2a4626a99857a4e618574991664cc2ec6087d254949494644d4ad861b0a524998650b11544a9194e50f)
(br 133
(k 9 31 0xa890f0da204c099d3225b49f95d2865c4d49612464f4a087a816432c6b6a44d94f2e22ccae9d92869e8b8ada1ea1c54d33a18ec8853af226ea089eac249d59048a824cc5da1a13e9a887a3621e9585e57f164ad19e25c4095d2962d53d29e644388919365a44893559c3e86b1420918832b653afe938539274342b414e97af2998678186b39752d255ca593f12e574ad9350f2244a714297ae216e24eb18cf46c2dc27ab699d4dd0f0c729e09f58d3d26627a9b893a7e0e29799d0a74344f5411635443047d4ac20c95a864c8bc9696245652106790f4f45e4b319656c938d689529e3d4ec94d31a2053726a04593312629cbca6ebf9632e25f49a89b8b2a1e33c265712424d53d6a443cb388164414eb38cb1661e49390621e29c998c310633c29e569ea5c429c2b4b726459d631644f4bb09aa6e5b47d087a4e21e4d49f12658c5d8f51063aca117916a29c7a88b2e230c285631766382ed0f033a1e5a92f0c33d415ca71669585889f98731c5393750d29)
(br 117
(k 8 29 0x15c3488d27e0a2bc8b52962ea4fcc345c4ad570ea54c9d92f13b1174ac4cd0d2a652cba9572ec61cba9672a62a69792127214e6988b25c4a42c6949764bd4f10e15a4f86ba060ad176ab9394f42829592f50c0bb4a48b9390f627e2187f09f19d2b30a5d44590d2324d44ac7911a2645696731c21a2ecb489b25e2923ca2e4a44f939286b289e897995126264869ae25eba84cc994d4b2aa20c2a324a45a8811669996e18e29c95895a2e4ccb390d48c10d35d331294aca191927a4bd1b252674b38a12ae1bcbc97f25e4ecac8b711e1169ca2e2b4a093f2c216a869752ca12e5d95127a27c419432c429c13e35c8b08b16235a6619c5fc77136272cc8830d74fc8d85896650c958c118e5d527)
(br 129
(k 8 21 0x24d0f17655c4394115e594ba8464bb0992d48d85d9192669e88d90e1ae4f88b9629b89ea4226e56c8ba6a26e2852313d1ae4849a8fe1414dd510a4a6e45c2ca5794e24c3487912220c9990f4bc54499a1a0992ca50c4990f2ae52cb49494dc9a8ac8bb0ae434bb87f2920c614486a9e4ec4d96712643d2f22e484c7286b18870d62bc5d845a461f4544b2a1a5dcaf8a1a7e1221e4a486b2ca4ec8c88f59c5c53314f56c2645d9ae27a4cd350914842551721e6781ae5a8854645257f15a484a09630cf4d527)
(br 135
(k 9 27 0xb533c32a2e2b4ab9692b666452d392a61630b55249336a4ecb688519e948ba92a0cf17653565302624ca9b52f25a4c18872ae5d44a95361426d272c212aa782b45930a2cc509612c4584a5a6a059524348792ee6049a84cb326249d9672ae4fca7a3697a664c8409762344f8a31822b44982d4d71769487f0a12c41629bace13241825e678932d4c2ab60a135c391292f24789988d8af2ce56c9aa921a92d5290fe16a588d202443da366b96a27c578b11322145bd352ce26c2bc7f30a1454f14f48c4a42bcb532c59cc3015b594392052914248c488b117659899894a9e56c4292f2462f24c8999592ea614b11642d45d8d72529ca7a0a12921424999d4a42d5830b525446cb19812fab787f22e16a45cd71351644d4992c21e44a4ce96127a99858a7226ab49270795b42c45d94f2d2c285a8bb0bb2bd5b13d5d4614850d799d3025b45d92663a562362366789e8cf4cc9b9270955f41324aa52252d699904d96a5884ca5627a4cc6555d5b44a5692c216257494a9a0952d465095176c284a90a10a9c84a92952519)
(br 73
(k 7 23 0x4c92f0cf244509ae194b986b1364ac2661c9662046189995a08d244a70bb2bc284c10c1122284618f215b33c244a7256304619328b82ccbb2361e49f88f14e5889c98e07d0772643c8690ca2145a9192ba2ca9c92b097a56618b145c35ccf14329a4dcb793f2ae5249c8832a69a93b4a42cca1a7a19ea889f)
(k 9 26 0x9b93312f15e08d2444cc990ce1424187d166156a190d2426b857a5657c588578f25398916506b8af0ae22ca70a29e92330657c35d3329a54ca593b0a1524a19350d69489d9331bcb525e2842d4a092a6b89094e9e8b313d32a958a495e0911629eaf2252a18b2b026248685b8b112229c2a23a8ad286694c293315e4a4609ae8c858d3716f55d352ee1aeb685244787b2ee6b999256544c485594d4a4578713d42dc2dd4f57cbb0d72864bc418a195a15a4ac438830e622d4f2769f83a84849726a214479631561445985a8d228c5245924426e8c92a1223c85b85b8ab13725579073164c89430952bc35c710d61f4478530af4649904c92a4d5290b51325899e14f2867a8cf0f55244890d256938538d718e2548d94b15e15aa4921276266a6899a32574a785896a4d43f9750b496513335ca094e1cc4894918e30c4cd430b12cc25d711331fcf509498609b0fe53c9d891534b11b51a4ae9a933a2528c88d12a5dc97853ca111aa49852ea5052b0d71294dccb9232364ecb792f2ba12a2927aa560d2a08a4b0a14b4dd591495d423652c97a86b282cc479ea2dcc898512929e524d71824bcb784ba56245350a126ebc8489374644aca193710e134c69792b24645b8ad08a1d4a709705091e7a92916e34c9785694e1fc95a665d810299a928684cc8f2be4fc5792f12a4acbc89a9ae1fc58d0d36a2f29396d276162a78a4a329c8c285a92216623cbb1392540ea9ca6a0978ea9c8b50ca5c56509ca32338998b309915631c5b9692b22bd6312a26c539ea1ea9483885d9221ea2d4991432bc2bc530c62cc2bc9b1350815249c941254d733d17)))))))
(br 122
(br 119
(br 139
(k 9 32 0x126a7a6a4a87d11ea189aaaa12661883232588b48e25d84a92f2962dc8d97e1292c4ab05ba6a4689b15b2cc428791022921c49116505f541252ad9192c25a4ac8712ca5d8c3121234aa8812ba569710be95511a594ae9766b84993213a5385f5212d49385ed3706925255c4a9412ecb986d2fe2dc4095d2e220c176a49ae16e978978bb30c2c4b30bf28235c26ea49291412c4b08acaaa124ba97616e4b96f25e3ad210a71629392345426ea196516e64cc188914e26c4884193253ca6979093ac629c4d89529e264a6ab62864dc4da92282b79191271769a89b88325c25d2f0834ec4dc9789b17e25cbc9151cc464589590f21cc9d9661355948a92f2f22cc6b96f276b9858a521124984892748ccf08d94b0fe17c40957162a18ab0a1976ad9372c61025696112257453890aaa1025983496a0bb4dc419552dc3c89924649c979420812b42c49b963296b493b0bb2ae58c6b9271229a89aaba5d45a8a4aaa26c224568b529c30d4d09d1e4a0919132958d5)
(br 141
(k 7 31 0x1274549d92129a4d44a89d0bf4f42fcb308a174469510e22041d49094d26a2349eb322425885889217ec48a48d21325b8719515a44496314226e4d4d71493548c86b9492865ac2286bae220c2e8810d228c9e8d50fa2c469a521164549e9292ae12a4ec9e8ab8d729294a9e2522c51908b4d42745094e1621a42e8ab0e2484b52ec29e54cc494b2de1f46255d2aa4549b8a896a16aa49764f42245a95a1e438d191323552b)
(k 9 29 0x24d3f0ee54ca589b1122c4618a72521d43ac9f1564dc3acb715b58c19e1d44888d2e22545591916ab18eb272518ab85a9d656829d2912233ca09a619e30c9d8eb35c2d4274af2b6234568ab2aa15e588ab9c61c6bb8891222549b8971623ab3a164288ab1f44b94312a1844e8ae95b1a4618ae8e21225688a8b1554254ad8b54e45351913712e6752914e5d858a7a1865045a8872ea26c4f87f12e214408a30f24fc579ae9584a45586196e9789e9462446993b26e2bc598948fa6a80c317429e2e8f623411a219465d88715129a1658307d2ac568810892c49f8569a63543ca5659425e21c66d6d10254c9f95b2864ecc314325c2ecd716e59c50d6526e0eaa69794a4598b528454c9e94b256664a784ba861d65689793d34cb487914138c4fd2929a2c6554518b34d434d3b0b54644f4aa9430cf2d49d91916638d390cf17734d3713d22a17c3a8890b657c5589726e46429d292bc0ce5a9ae1a62243f93b2ce5e4b295d12e35caa94f26e2d45b9424c88b14f14e52cdc9951435044f8b329a5ac5a98303493905f58c538449465a82b9662725342c99914e4d4a08bf264224950a71d43d8254a6af20ce4493b2322aab496227ccf15522aa985689f1392bc2ca4cb1a29ca687d14635d291aa4ac50a4e14629cc497f2e214ea08a18d24dc28c4c95929a5884196e1663f89c9861623a8b1a2a13727a1cc8c8ab0d629c5b8b358c9f0b13ac0569c94f24e948948893542866195e16630cd314229a4f52b15b29e58c9c97732e60c3b961232574a092b14e49c9b8751122d4ad13d1222b48c92b1562dc9b8b138d23)))
(br 117
(k 8 28 0x31c57499856a364d4aa94b2ae4646397e4846a93b27259a92998830d229e4c8b52862dcad9892d24649c8a1112272948a30b7355271550bf524908a72e24a49d96310b34d1505655529e1dcab9332d260c3f8a710e524a691924229e9497e4ec9c98622a49d2b0c722a57895a462ec0a129cbb0912cc2984b9261cc9185a8974cc478992e61764bc4a4d49151425052b2762b49f89fa6621c458b730c58c5697331c31c9b2ce8b856c5f95f0ea1f49d8ab12629e57895a2a9793305697e4cd1b16616253939176a885f9552424ec4bd2b2722cc29cb12662aa8d8bb4f428c3a83988328654c9e8a312e22ca789f11a5042bcbb0fa4489f85da565448d93d1165088b8fe22e2eca7115244204b305384496e948bb35445c930d515a26c5988113e10c4593f25e49c8da661e42d4990ad2fcd7)
(br 156
(k 3 3 0xc326e24e658bb)
(br 133
(k 9 23 0xe309f94e26aa09792ba2d44c8d514f554b72662cc418598ad24434c5695f1629794312f1374d48d8bfa4e26a9f84eaaa0992b469b0a2f24884d4991a6ae8ac89aa526a815a229325a85d9432b25e44c9692542aa144790fe1242284f8d21746a84f96a12a5d94d0c2a497e09d1a625eaa97e2865558d0ad18c2655729a48c518bb30c16e34cb095d0f225448949162538419492be6a8b50d323c45943176b186a9494ac1444bc94961286116a48a9a4e11e30c4bc7912e2c8ca862141624ac92767416a948a1986574a09551c4ad050c812da27d292842247f17d2d4ad4ac891462fc5385907549c4588f0a71e49e8491424a832a9496a50cbc875112504618a317414eaf87f27a22ca691a0a14ac4594129649c1688f28619c284c30a218c4687517e34845a6a2ea4a4bb08112a6a98e2c614931c5f8d49552924e8d54bc2fc691494ac4f4a19532b6584ae95528429297aae1552dd1b08d96e2cc65955256a789129a1294fd350995a430d23176b883f87716a2464ccb31064d458ca30e314e9785aa6e2ae2cc3f94b2e2c689f97e020cac97958ca34bd55048ae2454970a7166698204b10419462d45249133ab187f10e1c64589707926c9b8c39332c25e4408ea2fc5985e5552645258d0992552705aaaa274b718e1354dcb8943266112a495d2eccf)
(br 139
(br 138
(k 8 26 0x1761e42ed292c62042fc50c5b5292ecaa881274274468b122456c2aab489d50c4d96719e2cc48c992bc2745d85549997e162554bb2764bd4315e2422ec7332219e91ab2282252ac88913259cb092a1322b57118926e52d2b09d0ea20423c9b9120f43f8ab2e24ac4a8450d259c678b30ba2dd4909308d0892bcac976184598c31026b815c7525e4ac468af2de0e4538c331c9f8ab332254b191b13a2dc3b93714e348610a25c4b385395b0ba1ecc997110e112c18ad8fe13b33cab0c75cc5785597612a398204cf4ccd707f12931d2b04099e588418721ae5984e86930c1c4bf0cf26418e448bb12a1c4ad2d4174594bb0f248c9d9710da484a092b25e5744a97d0ea2644488d15a2c491)
(br 99
(k 6 22 0x4bd4327e2bd6517e35c499892324dc50d4d1862c65393509535450c97a562923549bada948a0aaa19e24c9097117e2865d8a72ea534ae9592c2464aa9415e415e4fd295bc4693b)
(k 9 34 0x15903881b9265f88d2ca5bca78ac91e20c59976266618908f25244489b15e58c4cd2b10221c16a5d8bf29e20ca71412645b8bc92b1355a44c9421125a4b188713659c478b72f22cc6188115e1e4509193544d5711192924bc42959189284b294115e29c999762b4388998ea26c428ae92a6642c94d11a17628497af2266acab62cc6191b0bb3549393f1021e44c9ae0fe14f30c971565345b84e8d51162543f89324223c4d9272322dc9f95e2243a8a794d0b5284619ae4dc266bf96530a1fc53899b1a52cb88b526a534bf137049962354af9570da1246d47550c598b486d52c6d47d30a17d50c9509d564254b52e215e2dc5593725630c6b8b314ea6867d431665fcb787711e6b4538b7312286618b125672c53d3713752c6654d0fe24ca10bf03da864dca78ea144ad14b12e8c97612e176624b29121763a8b30ca1f4428790ad16e4e8959aa4d45f85d12aa4a5226e09d2fd3525657c9daaa31229cba93f13a21c579b923223cb094d2aa26ccc8b317e1aa1765f88f2f221c4088d07214e2485915e08929e5740a839144ad13b2cc255195243c8992442aa348a19124dc5bcad93726620ccb86709d5548c85f2c42749b12126a3c84e9022424985895612e4c84b94e24e2ecb3083047b125745997626c53ac61551d48507514e48c5995e176b88ad989266594349411762de4cc5389a9364dc8929a1435e59907b11e1a5491355c48c92235c16349d432ba1ac3985ba9e4643f89714b2ec286be9972e2584a78af1625d52114324cb9835d2160c35c5d9574ec254a5a6e48c4dc77058a9a5747d0adac64dd670a49ae50c5fa662d655c4e87f0ceb786b8a7a4e55c35d3312625c5794e29218352420d43224525691325cd55081122254c49752e25a4b09592ba48c9093b2aa504b32d4cf)))
(k 9 46 0x9785894909ba2a162284c19351162b4e3554a68449760bf554bf871106485691562f24c862d2f4a425e5f9370fa2cc9194d1c62451919f26ea193d056a3230c5252925e9989e85da6607b53c4a93316e6249ea52654a685da6a244254579aa14e9f829e509764fc3f88d30c4ccab0d517659894a2a12915e53a5e053a9e54cb4a522a6a898913f4549985098627e2f8af0ba5dc4a52125e2acb513d09a942554a726e4649913d1324cc9492f2fcd746c4bc9f0af13a6782926b8bb1265a4b68e329657cab86b87d29654c6589127e5bc5d8e353ca1853c991ae0694bd492fc5251529a5842ba9e8bb29eaa82da50a529092346cac82b52f2468c95b19eb884dc4c8c329e0694a45a94229cc4a9e574a885110a254b09552322b4bf9770ea524558af1664d48a8812ce4bc9b8ae85d96f53c9a9372dc28c5d9aa1e43545692218655c99044a5230cb88ab28663cbb88f26a659ae22a4bd5f46c6989f27e33d6305a84a48912216a8a8948891221e4a11494cc6a93f2321129789935c5989d16224c71a3633c4f9594ec14f0a1ade252a79332ec14e4a9aa15a9f89f8a79766192f35c35c9912638c4e8b11a657d1b4ac10613b22435ca716214e2d4cb4a42c4910589552fc9793b166718a7ac22524fd9505a996a68b7a561125096b1aa4d51b19e504ad89f266938c7))))))
(br 117
(br 119
(k 9 39 0x7d2560fa464489a514b0bcaa2714d297558cab8731066cc54553186979850674b1225352ec2328ba5a0d25649d08caa24d4a71351e40b49912b1229c853a7e25a4acc2a422c24651b12b48c4645d8652360ae8b92129a2156d12325eb3857d2b2de60c8b92127e46c3c9652f2265551512aa5a4bc959296484969392ca2328ba1a0c3a5648c97959545430af917166de8a8869274a096511725e13a9ab525742453929a2b6a18aea764845696d0c1464aca920b529c1ad2f2b61824787f056af24489d15b55c56430cb114e9f8568a746c16453ae229ea4897a761229a89a8b52ec564b1a86292599550bc9192d4d706193a2cc6b94309246ca08a74b41869194f1232d4a6a722929086189a96a274930b129295a7a49c52417630cbe9712d25744ca6a6152b2ca5e4ac88f1432842552f27e4ec1cd1b24649c30cb731a0bb1a4d713b17eb689a966186564d312b1944d4205491426a48c93d13d352329792da1546543e92a09f9ae5444f9122ecae8950a4a2e3e86ba4e084c6971142c282dcd712a274b891630cc105f9bd27ac2a7213a42853cb122e0f24e4c30e225460828cc1224574458a71664bcd70d714e50c8b8b10d248d811266aa5216a354d48594ac538d48d25842d47113e244b8a6a1e44a4c31295b4ad8b48b4a52594ae8912da5854b0914844ad272aa56435450cab8ab2b25c4b5524b58a1af222c49d41061af29e8a094348c4ac0fa9594105a5f88b2464c8a191e17e1864e92334c524a1ace07d3165e49189924e654a89412c250caa96a8d8aa96626a0d21122445d85d2d49096d524948538f21122c88d14b2c452c952b22566988f2f259c4c8b345c13aa496e12b14646c9796a2bc388b4a865e4b69212b22869395513d2dc498b30b24a43c88d35c1e42ad2725e45c958aa89126430c9e8d716e2ec8b9555b44f5952b515)
(br 134
(k 7 27 0x4e9872c65bcb52ea554b28a116e564a58d311e4ec8d92323cc353c3d95927222c418b310e35c4a85f1561fc3c89b2be26430cd30c32c51708916a6082d4bb54435c538c31662663f92125a54ca591b10e40caf92626a8581ae4e45597e332ab9712e62dc349212565b42a96325a28460a6634cac95112648c5d93e256464a895e15542cc7)
(br 140
(k 7 23 0x2ec1f41f45525a1a42ecc0aba5b4618871229586ba665954f1624ec5689125a524a695f1a650c35d3f1862cd1b2ee13f4ad672b61764e4b2a061624e4619751aa4a435d2b16657c4acbb2ca16a9194e25e14e6b96d27256cb70d724c12d53cbb1294ac1ad2f12b26c24cd72ce40c524122a489716a1bd6525a4bc6aa6648c1ae99a7616e3546ba7e16a9ca2e15a2526b8d50d73043f8a79292c42c4949692c2564950d556c4e52b25a5d527)
(k 9 30 0x9f8a6a92352a897e0676a52f1260992fc998c305a66448869654b6855c9335c55c55c28428cb52249092d15f29ea094d35c2d53913e21c21ca797e29e5383b9862ae999761aa2fe14c3d89994e5d9390f22b42f8d31332c44c8aa98612e978870892bd1709733a2da34c3e9952662daae855d6d4e4a68afa968b88b98227c9f8d492f2fc2fd430a11353225f4518951022bcb525e5349f89f1a90d5176b698218213e3e8791665f8ca9326ba5219505096a948aa1764a9390822642545393910a6f46a5711a4468c115a49cc7286939952ba664ba93b2c61aa5787f1265b42c8a3057a2e50cbb11729c45d330812cc6984898629229d212a22923c8ca9512e24c85245aa2e9482d5570bf654938792da2342bc4a9331268b9ae0c32bcc716d32a56a2a27e31c50ca713e52450cafafe284918af2e62cc142578ca98e50c59a561122c44892f16657cb592d12b30c8a89195e5249aace286a0850d2322c0a74fca198e0ee85a9e2929d85c55929e5345593911229d3309cb52ab831c5f89f116545591126a49d94b2724cc5652d0c70892fc588a753c2fd572e656c9a92140c59c9f92125a504a994b2ae58c568aca461766386b08229cb995b2aa2cc9d9392dc252978aa92f24453d63276104bba3629e11b52491276304948ad0bc912664518b32ce56c4f9412ee57c9d893266ca8bb2722564e52f206564d70c11165044a52b206b6a7a18231226a2d4c30b356c6996728655445d1515a166608aa9332fc2fc9f1570c14ec8d8a72862b49092d282176999272da6b84c9171764882b4892520af4546929e4849694b29a504c711519d4a44c8ad2825b55127a95899af256581))))
(br 107
(br 119
(k 9 39 0x409121d4bb0a30678d220c8a96e1069f8730e255c28c97161276938b30a4a4e1468da8616e12ea19510e62cc568a32ca27c39053d271a55912f14e28d190a31fc15c9789722e2cd5b21e4ac5b8d216c2484192e5949b94f0a22acbb87f053a2e4dca189722c298a48ba1cc598224692f24f49515a2825184649b92b22581069244102b1ab228646c4a92b0ae1d497834ab22cc464a31225e47116543cbb0910892320e55154cb511b21e4fc224bb2bc242224a487108a1548c9532ec590286ad8d229ca992d166558870f627c578b737a5b4a8a7207222aac91a1e446c0d2a4a2a11aa793f2ba5e42ed2f1495944559529a2f2c088aa7a2929d8aeada0fa3c808d4aca0ac68a94329a53c9d92f0ad46d1711714643c3cab215e28ca69592ca0d5690954b422ea495549c5951913e608225372e257cab93f2b226cad92f25627c5b8a4827e4aca18c626c2ac7316e2bd63302292ac89f45427a9793520c1f4a31495444547f0914e4225192d44ad0f127029c890ee26c438c61cd6310623c4697916e1648796d0f28b88a9662549d95335429e45c2ecb72b453c4d4bb0d24fc5791511b22c978b716f45c4f853ca349c154ad0ad22aac98233d290958792424d42486910e8a8b513e49c2ec53a524ecc30ad94322e46ccf1851f4a88b2ada2b420c9116629c619320458b6a2e5649d8192a630c9c9192ecaa8992b43f88512e176488790d21f49f8a716633c9307d12e2bc558ad286254598c303e8691d40fa4aa524e4244949490d44a52d087ab64583e98625225e9a9551544d42aaa232a1a4b513729e8d9760d246c449651aa2dc938991825d4aaada0d21d455c9310a2d44c93f24e3547f0b79652ecb18890f25442a8d515e2142dcb527e5844892729ca1)
(br 129
(k 8 31 0x2aa53caca7a63cb594307531c619570754854f46c4593317e5a87d2864d4b49772da564464c1137254bb133095504305355442429ea7215f16a5c4a68c32665d8792925645fab626e2b52d0c318215a5d92611a2d44dd1b59c0b51029e9766b42ed77151624464c711b234284c31362bc4fa7627a1822b53343c2b2969194fc09a961236508af2b25a49c8532325da6e6344d8bf18659463811a99a6e56a2e2364b4af95b2ae48453a1a1423046393223246c8b89f1862346395113224c9696d17e5dc7f24e2825dc90890af25cccd9672722de9f8a793f4cc49c7b17743c2b240b12272a19171330c4a32b39692f65cc2187b2de57caa893a86504ab97526a58c9f91b59449cc4ab66785189ea361fc4f4892ce43c3c82d4b69712761c4b49432361ecbb2c62143f92d2728c95727e49c8b89f136284d5)
(br 135
(br 140
(k 7 31 0xb2224224750aa224978c30a62dc3d87d2ec67977083174535270d61121f47f16658c25d590408aa564358bf0fa1843d8691d41041d08307d22461862304b51360fa1544d94924c33caf07b16a1644495a2ba2ec01f9764096aa78a8b0a53457867a7e3549c93b0b21b44788d12638853c4485515a60ada2ca3547909319e4c825c9988716630c959530aa58c458ad1362245796a48885)
(k 9 28 0x16a1d4c0aca234caa665d4b0842a9a1ec6a9572aa069122b2957276165455552725855b12954454535115252978949491654ccb19272ee2354f14946c25249935264254bb8a312956cca899133564c0899a4e4eccf0de8d516a0ca12a6a8a113255d6d1694d42854d4a4bd8912c25d4aaaa60c0ac6948b1aa614c598991464e461cbc9572723055912230c54c5d98126e4985d8bf2b626c5b8b509133c508894cc4ccca8911765557718326e2d4a4865122214679552ea9d89b832a9eb6830d5311a2444ed5d266665350911a929e6546913b13b284579832ae3042cda92ec244ad1aa132bb8618950aa1a58104a912524a68855b51b0458b512a948a7ab227eb989926630c4689126a5dc498fe0b525e15abc8455643d8d5099ab21a4c595730c449370914d5154f4524524bb11a5189307d1a12ec3a94211a59a6a634ad85aafa2142923eaaa574a685a9292ba24cc386915e8a8544c1252b48614ba94d0c3524c12aab680f65aa2a24c4688129e5746188a95e2ccb49362da1126a94d0ca234a78bf0ea214791512aa5684a56d2ea574d08578f22523483e96a5543a8609294544a45d9122525692a1022ec998b336a5b4cc8791aa2b4910a30b5244948af15a1869d8d53a2266aea7a12612a9494d26a2d4aa93d27e0aaa8a7204992a4dc408ad25e949332ea31c8b8c31294d4b094d2aa4f43f8b510a245951952644d44a8990a6912264b509b55461d3d051976bb85d9662a62ecb888526a2fc5993d3529988d0bb30c2a662489166234932c222a4d569133164454916052b))
(br 141
(k 9 29 0x9e8b78b7ad22de4cc7d2d4578ab04f4cf14e354ae96a2857910628ca99430d55b4891691644f4c133218230e5b4a11a92f244834a7e2dac88b28c1105290f20a896a55c1a49527e4cc598bf27a9b851a4e26eaa95d25250c4dd6d4542ec5044cd372dad48cb17e2c6558b315e28c4d4c117d544a184396d1f4266116b18ab2424bc9d9431a4cf0f230615e17e5a8cf4dc1c8511371841f4490b7214304550c11e49f8812868a83556d2769488a86791293a921764d48d1c9044a6a5b4bb16a4a97325e4fc30d7d29a948999462aa2526a844aea25e9a8de96a165511330b52664a8c36545545445f4b694d4a4a08a6982a785f15e4fc2ed2f25c2043a8b194d26a4fd2918621d8b10a2da6549f9412a230c7f05dada65451a7a2da29c51a2a1822847915123426e50c9e9124cd7708949d2b0bb10e30c969412aa0952248aada064428590ea1e4d49651422344095a13d2da949332aa2b45393219e4f4b294d1554d45595d1554ac578bf033ca717313d2ca5d89e9aaa78a7aa65a85aa7623c5184a8a12bc354ab0b52cc6185a8cf2fc61c9994f4ac0de29d3749c58c95a86a489586915d355950610d5284c4ada04092a594bb1962fc679151643c852446a2a14e3c95a2f24c9220b592f544bc96933cb29852e22bcb092b29a1c4112a78974a4568ab6544c8558a72441f549029c8153c418c33162ac5187113260cc29630fa4ada915129a9d85ad5d2565c49993730629ec589baca2b45594d28654c2b4912765d8948a1aca9396a15ab683547d305190ca8c611299844aa22a225e998872a620c518ea25e53519155304468990f2244b296d43405454f304bb1374548927a1535e4ad3322ca8c86a9192443052704a96517ea792d0fa4ac619330e21a4a69350ad55c8aa521828b83493233d81)
(k 9 30 0x312b18c31665345f9762aa2bcb51362cc5fa92112b48c30e62b4ca82d4a70a093b2861ad632bcb98b315a9b8ad9494fc5256d4542843993f0bb50c5f97332a2cc4997915a15ab6a4226a1434fcb68d22cca68a12deb292d16d1163545392b25a534508f22ca4c93909a94229cca8d52da4bc2ecbf1562cc304b710a30c1aa9f86f25e6545f96a1863c83993214e6793b4cc4cc5b4d497d2ca292ad9331162dc9788f1654fc9693919e30d632ba5344fd954a44cc5f8fe22a5bc5ed4331c26e8a858d372249989129a5e43129b9825b458d5d19e6642c92d16d4a5811332aa21467899122132534b50a6a669f89f95e2ca9c856ade4ec63ab20b330429cd517e504a68a113231d27029d5f0cf595631635ec3f92718e64c2994910630ca1a9e057c448cf4cc4caca4bc9c94f27e5a94d0993046385aa560d54a4af060a6633c932765d5190448a72aa57c9593729e534a09992ba464429812d221c9c8c1136564b50cf26433caf122234bc8c72ca24d0d)))))
(br 97
(br 147
(k 9 33 0x1490a113343c43d990bf6245793a4ed4918e2fcab93332a52cb097d14e5ac204aaad24fd15236095a6a4b46092f42d0d0a70992fc3f8c721a58c568c21495a4b692d27e504b592f2a646c282858c24ed670a48a4a1e5a457a564b49791b53c29c95ab648c0d22749da2a2848696729e5a51709d85549d1823ea9259cca90b1e4132554a09892c245c9d94f2669a9622da5244596328248cad8a74e4256999692de56c9da860875256516927230457953276634aa8b140c58c85af24a435427453d295b49d9a92721c453c9593213a2a88d12b60421e6a9422daad8b28d6a2a5684c9293525883f8992d443c3492b1322c491087a52ca90d3bc454524910992fc3289f10a354524c124632cb38265152b4a78c2a1e5349c9032164cd590811aa8c89a8434a48d2c182aa43432ad2504a78b316e28535264288a4a7650c554b090f25a45491097a92554969612da624b49952b4524778f20591431e48711510a4c90f5e40fa4c955182154bc96d53422a5688aaca48c9992d276654a690b21e43442ab20ef2144c93b0c210a919354e426a7785a49928262413a9a8d29596d2c2434ba9792ca1e4b10af07d43d290c1464e3)
(br 177
(k 9 36 0x55cb395e6bcbb93f037a524393914634ca584ea2e959792465ccb288329e5bc4d88f19650c2bc5891b2ee32cb392329e8c85794e035a1e29d2b13f2b44587d11e1dc4e8cb16220c4894f42cad84645893516a1dd174cc2ae87857a2e24443d49136564b997928642c65a2a04e84293655cc391b15a4653d0a493a6584e966878832aa454b395b14f4bc5393922e5b82aa5393516a26c589832165248c8932e665cad9574f463a061554bc569512ca454439230ee17c9e8c70de40c478b514342cbb07d2b21543496f10623c498cb06b15a23d0b16e40c3b94f17629c06b12652c4c9368595931c8c93e26a524948651494542b50b2720d25244bc8522a5e4aa8c2ab21872aa55d0f53c9ca7a08f2c2564458912ca52d0f2c43b8bb26629c46c2a96e56c9d9192867189a93321686834d2b0c38b72424b4a7a2e23ca18a4aa229e9783ba7625eb9834ac20aabc896ab25bc4e4ad2325d8bc89daaa9e860cb128c2fa2b645d3516a5d8adaf25b4b286a4fc2c50f13d48c43c538ca14e524d50992141a4c98b313d2d22c9912f25f4b0895a862443c860a9214e2488b9162ae878abb06132524b74542469e94d2865c46a86327643cc193522eb38a984983e8a72864e97d0922852b07a26ab49592762569097927253c274b29612ba184a69512566249d94127291891a5a464870672ce4ec2864d49d8ceab88f2ca4bc5b88b38cef)
(br 157
(k 8 32 0x544b08b727a2cc4594b29e1cc9755c568870932bc5185099613a599774acb088f1622dc62c2de9e94267459895aa25d54f1572924acbb9de87897ab62421de5a97748c3bc508b52142ae958991aa4f4a79831965644ad5b10aaa85d8d546455d432ce1de2323bd294fc868aa98327e24c5d9432328d83550f16a998ab93321a8b825c55c6b09745c5d96f25e20c588d3146958770af56c8d88f19650c918b72b28a8878479766389790f40c06946c578c74bce3)
(k 9 32 0xbf2c45384bd670c29911229f8d504e95143c69887a669794d2925c4bf16732c4bd390b14642d465a062520ee9795e4b427c579152de2dc59ccb48d3d0bf56c5d810a8789d22a54c43a7a25cb58a72b642c454b72822eca495729a52c5897538c05925e569c663831c5da16a184bd7121eaa85aa1a21e29cb79791825fc3f9752722ec4e8b12aa4551712f143454a88e329a4b49e8a1a5222a918a68ca27a2864a4919191224b49ca2e534ba95111556cd30e35aca98b89392aa9f8418ad21c2469e8b1252b389e9153064849690d23256c719532925acaf091a2a24c718a32825aca58b12a2534ba92125a2ec9c9555bc4a497aae0a74bcd515713f22a24c5d8b111e66ccb9832e655d3d0bb2dca6955232879de1592fe5544bc48a064b49094d13304893297a3623652d2918e2ec14297a7213a16f1324e85090a244c08b79c6575650e315ac28918bf1544a4d52ea0692753516516a2fc5791b55c1425a9622526386a9762a69c95543d3d22e2161820b559c598851aa292ab93a13ec5981122878ad10f2c43b8b795d2d2214438ad2968b89a94e12e518bb0de93a5745394d2d228c970972ed2926661c969752a252c9f89113e50848a8622e9786a88b8bf2425849697525e5bc8d93a17e588912bc5349caaa0bb284a893f56c4a4c715527252443d8512212e5889a8ca2365397538c216c2a46958879170812c51911720642c264719392f25b94d10e31ca8a1a16f296949791225d4a88ad24638c4b5651432d42ec8b1191469e8568854fc5445da722564e5552f603ea921665893d2a628cc0899272245350b348c0824e90a30abc895aaa2d48ca1e27a594a89432b613a5b4a1a5626c6547f13e234408c11162d4aa8913542aa5d96713245d2f3bd4f))))
(br 147
(br 87
(k 9 26 0x1222d65051513529a60d0f1661e4c3860a2e18e4c8c1af22fca795927219e2aa2fc9f9354ad5b1834a4306bca6e5acdf89743c5896714653c3045645356c599972de2d63f8cb282a985ad172f25946395927256c58ccf50c1622b54315b28c9d85a8a1a2e2b24a9351aa504264a7135159554b10c14a51504c87d22a2ac8d8910e65f9552562849d9631464d49d0bf2ccef05a9552c62344f8a130628c9d92b3bd210ef15a918ab89f14660c918b3272868b09390821944fa060ad16d43c3e8b319e46c9d9434a4958b51434e486a320a74e48d85251b55429cef18548c5988d94225e234ad1822aa879350b109b9821de4ca1e5545554313929c508a18a732c21c659222ca598a199e48c286aaa36312978228991965689a89510a4848d92f2862b48d53c4e51914d2424b48c93929263cbb93b2be1bc8a8ab16632c3bc99236958aa96e12325e524ad2323068792b07e454358a731c254468b1156264598cf27231cc699909115ab29210a4a569a8589de2dc5949a98215a8a923504e3)
(br 77
(k 9 31 0x1352da564b59828a85a50f2b25888bb16504a78b72f24643049aaca13a508284b710a4d48a88790e1fc3e854c99a6e20cbf045a1e264508ab0fe28c751151124f8ad2729484d4bf40c17e8194e0734ac4893b2b254c5196519621c9f87f29e2c49496316e27c9b9aa1291acc70692321acb18c715629ca094f33c162455375543546389d1424848aa4622e4acad89d16e28c5092319630463a1a1165f9671492d45894d26a87899a5612ec9821b0612f43c630e61412fc4ba0663440d5506b48c2dca3094aa648cbf8791022345189931c54c9992110248c518b116622c3e94218e5386090618eb1853887a0629a9989f24620cb192932c2669583a97e6a82750f33c58c4b8b30d229e5f8cb132284a585f92f31c3389f083304a49334340f6264bf1622cc555210cb18c3685f8b3434408a119e4889b8638d60d6998b528253c31d5516e284598912b50b02fd2b4cc658c710d33c5691525a48c9ba860b143cb191929250c91867a722643f88704392e568a798e0fa5085395609933cb30a72c65b9c61821c628c3391927258891a1e21e2923e9790aa634bf8754a42a69b8972b648cc697f4544289497e13a5582ccb127c2725194e069524b516b2a69582c63e96a2cc4b87f27229c918a3115304aa8b13542ccad129284ef)
(br 72
(k 9 34 0x32a60c8b85f8448bf2d44094f12e38c2ac5f8a70ef19c5a85a9061cc599152c4cf0e35fc30a67935272214991434ec2650d2a62f203393a67a925fc2650d46c306c4a562564545aa6616638d2304e4750927193330a1744b89996a4d4ad8710f645c4296340c2564b97914e33c38d551664d4bf0d21f4148410b2704ec9b935220c448b522a624d686d102589992c68582d4bf2725e4a785fa9222a7786d43c21e9b8850b2a1a4bcb694b2c48a9553162d6b393b2561fc2febc9592aa54c4488131209d22a54cc992f2fd490694ac39a1610b27e57ca58ce59ca788522a4ac5994e2ac33ca79de26eb192327c1f4858a989ba665f85a92b29c2c4593320b29c8ac90350cd513504d53921e6790d2561dcb18a70b65891506914e3a8a1a9217e558790074751561a40a97e1ec4093a14e2c4d50b12cc950e30b133c9c9650da204a682cccf5243288523658d190b10ea51842c2fd0f0c21fc4cca72f256c3d88d22a58c958812364e93b19e15514e4ec459152a62cc918cf2c69b899a565a8409462565586790d1aa29c4693b2462ad3910350c0d22acbf38c21aaa89516350c908aaa7243c4dd351aa21a5a83aa2a27646d2b2c42d4969392925342d47190f12eb291b0b15d51932c112438ef22e29c224ab16619438c850892d44b8812325944c88d2b442c2d4cb1c62b4a1)
(k 8 32 0x1372921a49da1e1acbf843c8a9492fe9497e17e3bcb514f48c2b51b0ef5542d460a860ef58c9c93b24643ccf0b51493552b12b45c14c46c9597e53846c9c96a8685aa060a33bca1022434875304ef21a29c9c9032ac2fc4a4cf2cc29c5f9412fe59c8b8832aa2ccb706792b18217c3f88346c5f90d32c22443d2b31c40c15a8189d1060ea8697e16ac984dc3d8972921e4448830ce59cbf2564f8638e616abf863ac648c51820c6094112e5f87324658c224a32dc26e564434bf2d44f99617e13e5a9932fe48cb18a32563e8658c12cc4dccf05ba6e13a5f8830d54acbf9232c653a16067a6e878ab13e2144692d2562b49ca322b228253cac8ad28c8c94921a1ac418350fc3b8753044556d10a61c304bf03ea9e4e83a92a1544645f87b2725b8570772341f4a10b70ea22c6912b2ac2be5f94116e6583e96633c4ac3a8cf2c61ec508ab2463bc4188b102234568b329ce3))))
(br 133
(k 0 0 0x0)
(br 87
(br 167
(br 113
(k 8 31 0x4bb0a9b9354a4869490954e4a08912aa0b11741824b93262c869670e228c3fa560574ad4311b4849688793e0452245088791a2eca48458d22649c89f0e25644789121c122a487111e5643504488d0ea2c4c127222c4889f13650c3888f1544a42c4bb4ec46c87a060469769b92b0b12fd2f094aca2569a8ca23611a879662142ae4c91b14623c9788d1624e85d90f48c2365f9032c623c468b324653897899246137264a48ea4d49c818ca709925d0333c26e9595d27621c1629b89d14259d1b0b14a490895a6a19e9199617648cb704f92f0c60b4a111a2dcc095928633ca088b1326381049510a2862a82d2ca302149594aaab23a8a7099122468489594bcad)
(k 9 26 0xbf14307f16b29cc397b2ae5bcbf0bf3bd3d12f27c3552b14613e4acc10ef2dc64c4f47f43c1d44b53d60c3048c8bf2ae5e45b90d2a648497ab62de21e6a94311e40c9791b2e229c488ad48c274b322e12345cb189191706ed2f1bc8b8479bb56c8da069b897aa650c48ca8a560ea4ac5f0bc9394648ba1e2c645cef1630bf40cae92b12e55ca991b1194bca198512f554438a894d2aa55d0f1f43548b9660921ec3bca111b354a707315140c879812869a97624248c878969190b259ca185ba7e29c95962658d516228647a2e27c9d89b14e54c9f87905997626d0f10a265872f646ca491908e56c9e88f0e64dc9f821c5343c214b32fc29c3c95a2a650c5985d8ef45c4389911e4f45394228c4ad2310f17628c2f89727e4ec3f88b23246cb382ec8b27214c428a113a478ef15a264b714322e14c8793716e58c8d99524628c8913727a4e45695d2b228ca9a5e17611e878d5091ada50cb192f22e5347d07d2923a89793b27aae9710892b44f80e94222e0a32250f2929a83e9666089b88913e1fc3e92b14659c5f8b32de21c4b95328629ccb4a40ae1aa5393b2a62868ca526384bc9a96929c9b8b49031961124894958c29d7f0bb2b291848ae24a40b6539322864d88d9662e28c861d3d2de4a43b8cb2762ccad9191764d49ba7227ccf))
(k 8 30 0x10f17512f454bd94d32a4b48c89f2b254c3aa6e434b3943022d1b2825d92d3bc304a08a315a4bc9b8ae932274b393d166958850c09515749e8b713a9a88788b3543bcd31192ba6588694111538c8da462d663895a7e07743c8c93d1514dd8709787d2544290d246484ae96b2fe4e48c9431aa4d44595b21e4fd0311251a561c4a696132a5744883e9968793d1aa5bc50967166264ac95b2d24e42cd1921a48ca18449193bc454c710f40cb5024c57490ac64b4ab89aa865d89b1aa2d45990f246ad879043d4909b254b88a4a6a33d6335e2862f831b7615650d9707323c5247924211226cb7a822b4298679260bb1f4a19a648c59a2a26e2d559067ab66a4488690f25250d1352642b2588ad286224a68b527e8c93945c3bc524ae9951de2ed2b11e32cb38c70ef38c33a879232a29b9430ef46529))
(k 7 22 0x12e3bd6b13753ca688a98e23c4ad5d2322cd0f044a1e918358ea1de0d25b93a22a999410c738c465030ef2566a8910b32824e4488a115a24c94875266274d3024d0f3047795b1aa8b85b8ae8879552728b94311523cb1266166518e318e6785a88b2664645593915a5549588718e4fca190d2ce504cb))))))))))
(br 148
(br 135
(br 87
(br 106
(k 9 30 0xbf5ac6185296612e26430cb1861a76a78ca9961bc4d4b512b26aa6965061ae22569a8619261053d27449ca78fe032932b892b46424c25d2b0ee32c6b94711e1fcb395b1822ca564b54553d0d223ca786f0aa1f41484110a294a29150b311e7789e8e2304450ce8b1ae656cc793a4548cb0a1ae53c950992a41994f45489529ea982c96a1264f5635e413a32ea7849ac69e87d1de4d48ca3613224c9e91b29e3bc8b0b51355ac1f45a8c1614264a9179454458570ea9b835c5986ba6e498570fe0a4b394516a0f21557914253d5d13729e674bd93f2ba55c53cef30251c8c94524e8b82143f8ef2744ac791423045488b12a574a2a4612b182a78930d61bc6584104114f4ad5d0cb2844acb513d49c5151704793b28c499174dc53c9d92b12a54c49a32123146464074548f6a7af25882c89a856d3d23649932116638b71962322742c96b16e32c4388b4ec264938fa26a508a90a315d0fe5a895a6a51cb58b71868a84e849a564a84a98215b58d234c453c254d73264ac1c4b309514c295230734c42549b8932a43789d1372328b8c32ec0752fc6396d14aad87f28a2c456c6b28e55c5d8255311ae28c930c148c9a8c78c122e9585194f4ec116b18a79ae5b85b91b24637827447a9e2c64588532c57458d172cc2642cca1232294ac9472ce2768d94f196132478b38cb2562ed2309d942b48a31821f4c30aea766149c851a9e276959174dd01)
(br 52
(br 97
(k 8 26 0xfeb388b12e1626580189d09d48c9d88523c11e38c99256178658a516c23cc10794c41647d274ac9192c61ec988cb0ca3bc808bb13e22c4992511e4ec6087d14a3884e90e24a2d47189d202294a113d26293855ce30a51c48a92b0a121c328509de2fc454b50b614265824d6309753c959152c44ac53c8f03285923ccb0435944f93a13223c65898a3648c21ce3116b389292b2d223c659a92024c47d4d423650850aa622c4292b1c61c623ca50cb2d423c4297ea485f88514a5142084552561419501101196388638d649c59d5313d4ec275490438e295838c8f3bc0e2a99491f416280841292ae84ac2746724e51cb197e32c6087d4c445)
(br 113
(k 7 19 0xaba8a5649b9492ca22c9e8a49311452a56d16230a93851d450e26bc9b93d19e2ecceb0e08a4c49e85b0e221c9b87724e3285ac35932594a48651964d4cd11e0b38ca4c92b13e54c54c7d0b60de33454c7d21c55cb10d2ada9ba9e2da5249a87104c96a668a911e2d22a4939963045d94216a1125289311e30439065ad68a8478ab88753c4ac4ad7129255d4516a25e625311314dc4dc5c55745525)
(k 9 27 0x15b1894046585896a0b12d44396d1152653b0bf27451cc18aea7a21cb3a9e26ed388086b46c9b0fa0762a96510a564a28cd089304ca8458923bc548990f216c4385d93a13a5f91554c22c2ec891de26cca9270c145435d7f13a4c4cb94706b2fc809831962c56b05084ca56b185f97619660c9d18146cab91515b4c46ba4a1fc0d74dc54aa615d54c9b15346c54d4922e40454ce924a5142d4cb12f4c42956733c1ae658a519e2dcac9370cf14a4548b0572c42d426ccf4bc5cd4512f49c1d2a785ba8a1521ecd71423bd531271ae21c4a8a299e2844fccb04524e3f8adb06b58a78a9a6e46c6b97627c33c9889b08b3a45088f0772ec77a7614233c528a920263832d4f12a2a42949d2022c42fd4527627c5da5608935c9c93b24a0cf2553726a1365487f25616ac194f20223c33ca508928433c9d1623bc990adac653c4293518e306ab9390bf5145252717656453d1b45c2d456d3727627c428952a6144018871531fc2d95908a2ec45c339591ae2985291733c2c50133432c154cf1532244a88713e2146f1cc1363049a92510e25c54cbf2647794729206b19e4489510e51c2f9250d714c8b16d24a27c5893f2925fc5da5624a2c81aeae901294958e928e524ac88524a3047d05f8c13a42f88b1de51d452361531f4cd12b2d426c56cbf18264c7798325666c0486796a1f53106396a22c428c1162274388ef17661c9b8cf19a224254d724a9e84955b0e62ec5f85d2fe46c56d6323c33c56cd745c930c72ce4ac12ca106f2ec608958d61966686712b45c4f46597f0ee4e435a0229e4ac4e8c72023e84fd4f5642d4574d7a9e31c4ad9d4ec51435aa624a678ad94526c9385d8aea0233d3107d30a5b48b9152564f49889d3bd23)))
(br 76
(br 154
(k 7 22 0x2a6ceac65f8b514531c669391ae2749b8aba4a3020f5730e22d655c54ca353d2b14f2c66456515329eac82dd4f2ca77856438aa69e89ba4e15166c3b96924a5ac2e9a72f633c9f98326e49ca389f4c4142718a2a621c6a788b9de28c38c7724e26c2848098316a5989899e918779372ba2c4644cd28a2a43e99d14251c4dd010d75ac60d4f07d45430c60a629d85c52516e3bc13a618e34c51b)
(br 34
(k 9 27 0x1d45a92557419cb294a45430d310fa49c6b89ba760d72d44d06bb322c89ea022ba2549b94f2563a49c93b16a588cc9656ac2ca5f93a14a3529d89527a5b4cf0950750d72d4a293156c9285687a12a5299a2da60867945018aba112288ae97e31c2c98938c33cb304d49c2cd3b0569122fc8d892b7619e5989d2626b85fa020bf2552b1253bc60b1e09f1dc2a69d87f35c2c90101b12f0c53109553c31d2b0cd23c574c30cd24a778574cf12a598c117b29e5f86b92e2ba8b82cccf1262544e87f28e09a4f4ca84b12a7189d8c613eb486e07f33c2d4bf06730c2d471137294608d6625730388ae8faca915202164989890f612a4c4ae9891625648a96a15a574c309a4e40a528a4bc1eaba3e9890ba928a9aca1944e82a098a56262ad96a494a2861862262248938fa2029d8569ae2da678c4965294224c10d71655745699a24a2c4b2a3614a51c3f8cd1861865f8ae9de0e23e98b16618e748cf22aa9b0224a58c9b8b53222cab689518e6acc78ef074aba9d80b5654f4135271821652baab96d2566682d4c30f656ca39ab31e09a978593129883a93140418e2c47d19e3046693d0b22b44c4498cd16238cb513b4549c818a4a5943289d0547143a93b07559432895a2a534a39371822d4494a50c31c55756d14549c48cb6a62c0b8212a3342b23aaba2248085a8ca46c334e30653a4594ef2564544553124a31e3e83e8cd1592d49891511226e4c56d13b24eb2b02d68c787d21423c2fcc89c60b46b8168bf4f4515591de30427458a9e17e2946789d13e8085f94f4ac4f53b0cf0f62fd310e32b42ca24c5692b38c6b89f31ca9)
(k 9 32 0x19a1f45f40666786b03124c4483c99a1660cc491531f4a527aae8851570841650952527c14a4996529e1643f8c113e0b250842a7a14a4e85299e142ae919202b884e88907933c2e87126213433c7d0b22b4108a118e74816c6687918230c509692ba0744eae2594b10b28abae25349e89d27649cac96d07212b5a17e5c49d8ef1c648c4788909a4ac5989f2622dc638c310a2b460a2a10a2b41e43894a454808b118210a454cf1154c44e8f60495743c82535a6648a89f1122743e85d10a3046513b28a48c671365344288b2ca21c9e93703349ce3145404498592563bc5982129e0fa3d81994a16d1531f4989af1666790135c2cc9d07b2a61c68a89d2fc094b107b0fa4ec8f07b2b424c24c679c66386b96e5481e45687d2764049e89f574988a100e97eb88b71621651649d0c324e4c51509230413b574310fa4649899a14a428ea0b25c49d8ad8d6112638931d22fc5993107f4545b89d0b333c1c463889276274678a14bc07a4493b17e4547489d0ba588c10338971165f8b310e214508a330c938164988710711eccf15d224d72d429e9589e94f2562dc919af0335759512b14f54c599d2162515b50152bac18978ca05baae198b127ad289e93e2bad68608cd0b249c328ea2f2564aea2a24698835c9d8ad17e38ca392754c0a97936a066a29870fe14aa78a7a7a4c49584fa2ab68988422624ac9d8a50d74bd7d14545c2945155319a9c86795919a2c4428892d495)))
(br 88
(k 9 31 0x125114bf0890fa25c50a560ba6084792a28c4ac608de1468c93d09530eab94726e38c1f86311e28c7d0f21531f4bf2ca0bb1f4a512e45d4f03ea9e28c8c93d56429454c718bb0d645d8322c2a66096a1829d861d5716a564338a312a678918a332c12aa79172024645192514a5b82fc958fa618ae88f2322326187b1372ce2944047708f51c6582b8f625c8b85296e1962eca11832ce1dcab89716e11e508b4a2eca8caaf2a782c93b12326a59ca9a9e56c8cab23a89b93d0a92463d95722e30c9d8a149c2944a8370ea45c5a8cf13d49c23cc32769c812555c8f146a793b12a1bc8b8658ce15730c4d96e1ec6789e98349c9d02fc1dcbb1f457495125165450ea2324d8cf1962dc4e8b507d30c56c8f24e16a126aea6e8a8294b507712a59c2d85f0f61fc9e98704b18c8b24e13b16e27c498e61ec608ef54c26822c951744e83f942126379170a9a8a2ae9d92712a61c498c11f41446089d2722dc508a528ce909e91e3bc8c93714627c3788912626c2a92b1421f41129e85d32226e2c89727624c8c8452d49389585a8752b25a4b88934f53512b14a26c8c93d1120954508908a2d43e85d27a1645c5351454e4224b7494cd)
(br 97
(k 7 24 0x4d47782d8a138c214cb12e10e22cbf04594a2885f88a12521c428e21532fc4388b10a3f8389760d68a83892632a49cb891b2ca53d790754d471979142a985128a214339012325c49894909d28c4d4cb0bf1648a8fa0a1294cd1150f26085647122e17c2486517e2944b9191461ec228ad11621c8a8c11265a89d8970809c6508650fa17e4e8a30a20ca2fc5188522a1f4590752b48c88c9de2629e85099633422cc123c24c46d1724e38cb3)
(k 9 35 0xe315b45d451171c4bf0a217625c54c9d0bb1ec28a9e05faa619cb688f2c6398e30f624c918d722448d5926249c9d8950a90ee1ec988449ae458a38b3a4a4f88b9421420895149b8b31ae564b889d08538c4a8c28a912663ca895707b51417d71236112a493b0451444a97613753c719673221fc928e22841ad3554c939171f406b1cc499125a835c5149294712e5d96754c808e311e6844e8b9a2e4e45a93124e978a31371ae1372243186b2323e9011015945f86b86619c9784496a05333a1cc919123d86b92a25e4783e8891c438ca90e34c4224c08358f69291713b08924a22c8b9ae4c45a926638c58929ae4d49b86b9465649d86baba214938b50d72323890116d4c44944dd310665948c9272cc4647192a2ba35c928ee27623212a449ae27c599d20b356d1733c2ec54879322694a48bb0fe0741383131e58cacaa61dc8d95b0c62747492f202254929ae27c7793122e2849188f18e5b80f23b8cf1128b85131254c9889f1531c62ec678b511e126448674944a99a262112146528e31265a8a791e1ae49c3587145c2245913a1171ec5d9420918f63b88f12e274398388c6164978931463e88b9252ba2d4608508b22142105718237832823c89189294658bf12e2147b32a56471887126164108478e24c48b0a10771f57115d1174bc4592a1822a66b8e313a2fc9586ba4a24c22d632761bc2dd311963c818e5a49d957272a78772942a9652c65649e9792622142c8790de26c5b8ad0e332c8a89d08b3041f4508510ce9284dd4f49c1247196a4f86b85289f22c176a99652b21fc4d88f10a254378cb2aea791724e089464b513b4e41e53113a1982a8b52621125ac8b9792b227cb284996a4949898232c429390f217e4e88a0ee14428c5905154cb895d27656429411cb553c3189f32a3044783708a13e4a93105a89b1ec7d33475))))))
(br 107
(br 59
(br 106
(k 7 22 0x1530c12de2765a94616a6386b06f2543048f14a25c1cd570b72aebc85b9965b899146654a29590821945286d0fa1c43c8951de4c55d101099274bf0bc87d29e4c8b710e574b30a3454274464a50da5c4478950fa304cf9852ec574264bf24c2dd17)
(br 178
(k 8 26 0x11411444830889334328bb1163042ea7a0ca514e90c10d42246d0e21e41763284096a26c25ccf09a17436a32132508204b52742084bd4903a14c8ba662d41ec672da4088b8b55741843307b24c2ec3bc8c90223c668c711424c8b1170f22e8ae932194614711170c2b3877942332ad9572942749ea6a1d216a8ca2a1171462cca54043344984993207916e4e44b87b274508c7176529154942b29d97126a5e4ae9571321c419c8917e27a4988b06f1045088c94a182808a7a2e093295250564b71763042b4b52024084099a14a4488b0b99163d9250c218e50a923a85a8a996313a2843f9950bf1cc22cbb4f44d86514a2a6778a988b1bc8b82943f8791361749a8cd12e22460845524658654cc5b4748712c626c58d3333c2649992610216e1c45d94a194368b18ea21c4ca320b53a49a92f12655cad8b99de8a84c8a540416e4e9350ea304668a504ea9e9988330264c4995349469)
(k 9 29 0x2c65754b18915d52c292c495d4ac19e46d9b6547b1630cf66d73051a96bc83d9636fc2b65aa4e1632d53b05d81bc9d2cc4ac6320268cb987366c5b87f53c14928d4f24e5749583dac65e43988b34616649973276af865ca324e59c1ed8f15c9981022947d10610645a9e28422c690e6102149274a696e2ec398cf166998404c113a33c5f9322920a35243a8652b24e49a93d276bf9265244597631c6687517e2745253515a264524a132a5a4af92731616f524508cd1322ba3a8ac982154525450bb46d4f11b5cc2653d14c15961d491322dc678a48de4e4c78a79163d84caf22baab860844b0e112614ab8b7ac622c2256d4f44ac9d09d5644f44e96324e604c294f654525791494cc29244a322c60e68d840a9259c3893333c0d2a493b27217695933232748cf8a7ada274b89bb2ba292c09592ce1fcad98f2e652c9c88ca76256ca8a499e5296a31e12633d632ce334ca89926a19e24d511422925d979272574b4a4aa982ec7b0630cf13a5b4958bf08a2b43a8b36245da922c6499591495145cc572724cd17031d630b18e62ba41ae64ac4f4a313127a5089eae25a8aea8a33a3e89da32614808b9a66236274bc9535241592749591b5245249345c30456d314952f07b09d2dc568b31464cccb)))
(br 101
(k 9 28 0x2b4c305695f4ac9293d0290c4b520432861a6a4545aab22da9e9150ca1843d97126a57d650518810e44788b2925b43e9820ea7481d4c31e49d08f18c26c4b88331222c4787d13a4486f030c4c4ad159594811664e9452ba4d4b709baca668448ba0f61464944487935222c654b50811f4b69652741ec7f0ba514a108928a5481ec60a6a2a4b28514042044f48c88b0ca0ea2844595a618570f222425c7b19b038abe61965106224c104533420422b5e31c1943d87d2cc654a90a91743792607b2d42b8b731226c9299e04d8e61ac5096a1f43787909b9252dd3309b20c4789992e1424ccc108f18225c418652561fc4083a87d2d42747913b1ac2845b08a1c48c9861742750100f2a41cc4489726620c1cc9b33c1ecc70c11864cc930a1334690b3025a6a63c2b8630ca1bc3a8e24544784994613a1fc458971e4ae9190c30de1ed010432242e84cc3da9e56c319151065748c9371664c4b70b51462285098e2e24c4388378d24f4b384518e5745a92b2a4d507b19e2d4518692661d495)
(br 80
(br 202
(k 8 29 0x2f0a62760d2b2a7a25ecb96705327a9885bc9a93f2ba9e94f55c0692d45ba7aad8a7a6629416a4e84b8ea31c9b09d93365c4389711623ca99851465cc9b8933bc254e909d09d5945294518e9284c84096a294ad0750ab90226c1d53522e4944a8a9274528619669586a83d166304548e96042d49294522e49c95859a9e6047f0b333429a4c4c315d4bccd89d15d14a568b39574942a48b91616a4944eaca152275731573025cc6909290224a49a7a14f1a4c108b22e266a78ba5d89d8f258d4f29a574c294518e6042a8812b6254c381d27e22c4b80c54f27a614c133a63c3055713d2cc3049b08b59425ca51523345cca795d30e55c978c12ed01)
(k 9 28 0x6186a8b69a50b4c496a5344d8410ea2b43684ea4a1f46698114a254809450ae23c438b70da08c97879274ad8890b710e398638ea2b422e5a9760ea3f86a9814cc0b41a5652042ec9518149430ca516f16eb184f4b516e2b45d89d9864949992b24e3183f8bb2cc204668bb26249c9e83e8309121c44dc692c62ccb50c345c30c56c8b4044d49d13525415c20c4b93a24ca985b8fe3aead92b35422ea798126a58cd18934940f6bc1122de5a85a9aa20c498b300f30c999276bc9904d48b2ec60898a7a634a697925e2a4b68b48fa5141125b89309312a31a449824ac3a9aa16e40849a4a1824c822c3d9765286099a117354b30a31062cc4bc532d45d17131a34652c9998d1d2b793d2ce5e42955d22e1765c452979494978a5a4e35ab682cca55142eca59251464ccd696305a224295350a549c2954525ec286084e96e3f81844494a1d501043a8a5fcb68b327a58c5192616a58cad87f1122626092712a4bca996d13d2a6224958b335456880a8a4942249314a186256d194f3062243995b10654cbb55c0d24f4b509a1743f89300a0d4808ad1334d42eca513551424ce90d5097294ef13d0412eccb9332b614a808ef07b5143f8930c32da4e8e952412f58cb50765144990133426c1a49d49c2ec750a5495651630890d24ccb1a6a1128d8150ba0891d56507524c2623a92b0ba3342a89b27a4ccb18498d29294507b25424c3d8c326454c9896530a515011630ad25ca50b509525c398ef16630c989aa29e31c1542991228c8b04a8d514f2664f501304668fec08498bb2b66b44f4b511213d29e9a98154c4d56914f4cc408ce9315745758d03494a2656d06925430d4509baba9789b9356d41630c6b795d1164bd3d082334d19332b6294a28e91deb285a8594931d43b13511224c998952ba6a84b8811824dc7489b17616e5292f19a2cd014ec43))
(br 73
(k 9 28 0xf23224dc9d18e528bb0aa22c3e852aae0b34cca912a176448c88cf4ec17e4c8d214a2653919a089354c10992b42ca21ca54945944e820a4a1f4978890f624a668c292a1548104727a33c569494c42743893a5244092528a6043e82397628c2cca513622cc312a1766784e9492fc3485d91204730c6a8812f26385699a2924945989508a1a46a95b1324ec525333042645692513a5653904098219468c1c4b330cad92515320c2cc9b08b294348619aa1452b425ca52fc2046699e17e63852cc32ed6504e96626430cae94a33d1710c1025d8690fe22c638970f22244c8d51cc5ac9b8a908b2668c8a99712b63bd7917955c305491534f4264750aa1a425459a2e1026792519a1664ac58d730861fcab93b2663bc2a87b19a1843e8d512e22ca504ba921fc4597e166256548bf27a494224a52ec2ec9293327a988ba0c34ac146b589a97109d204c36442a5192b62da9989e9164dc31c5f8b317464c9d963256c785f8e62c61ccc3aba45c52c4a9451531175352b1de4dc9a89bada08b64439a7a2563229fa621861753b1a35746449a93b29a60c7496d19e4dc8ca66b98bf95b262928184a52ae4ec4d8529663a4618bb18230a4e8528ea204518295372b44dccd0aea32a288c9de13a334598a91829e88c96d4542043484114a458528a93021a52559595)
(k 9 22 0x1822ec528b71aa999890c10bb3547d0a79466384590e0d52dc8316614f29456818a2a13a5b8b30a23549c98612f204618de0b34cccf09912a21c16c5d82d9164181824fc989065a83197616a9990126e4b92b0a61521748f09a86d1021e4224752dc6793613613761c3892b2ec2ec9711e52823d3316556cb193113225c6796b2564f4438b527412a5a87929e4cc2d95313725c5d8c13343042749b0b61142c8810e21f45cc970974ac5a95d07d16a5d8831314541c51930c4649e8bb31c14a45819ca50a62665b86191e4e8478792b61ac8a8891824b85d8c608639826cb733c4cc9504320c266254b758c58cc704793a13a4489518622c39887074953274b72fc20c52883254529190a6d784e8ce12a1d25296e30464c22d531061cc258e926c2dcd7a2a0864b8a989b1063f8224b712a25c305af4cc12e449252624dc2599e266305c906a43e8d489a4e8450be0d4419826196a12a0ce4b90124a2ec2993311e304cd07d0ce5485f8229372ec8a86792a63c4385fac611e4189b0f231c6085da020bb2948908f3345d52469)))))
(br 102
(br 96
(k 7 22 0x935e45152513b0ee24c5b8971365c44c8b123c5143508127a264a492a1763e830d8b1320d42394624a11ec5862c750d6a4a6a07d2ae2549a8ad5256703e9021ec4f8a296224cca844a6a1a4ce97108f2541d57932c08a5d8b113624c9d8252e20d42a8a28da2541c9352cc114929ad29a4d44a85d2762653116309aa9e23cd490153c4498f1966a480b3e6749385d2764f4c696509a34979262514b684f92a534a1)
(br 152
(k 7 16 0x9784b99e5a87f0b514a9f826d0b25e5b86598e1965685bca530c4bd3b0b516e30c9787f1422b5250a125e5d850a96d7a7e32cbdaba5a4ac93d29a2c6a285d2921328d82d4991d4930c30cf12f1dc938929796ad450ba2dc6593b0ea3c858cc319942cc091b0ee2545b8bb27632d35)
(br 141
(k 7 24 0x38a12553ca553c9989910a2c4ab8cb30262c9784c8b13822dcc595d0ce24d3d1c91c661925594594428cb25e24db516d196ca8b294f4ec4949da321962ec9505354f25d2b03394a0b6408a312625c509660b228462d2b0fa21c359251664ecb50808871762dc9dada679351a912a594bc87d1322849d91938629411eb2a0216e4391703c88123cb312533c33d8f0b71662b5492562d563)
(br 177
(k 9 27 0x5b845cb72c4730cb48c32c3998616e4183d90e38c4a84d96a0ee2dc439662f20fa5083e88c8d6399472925bc32c8927c27ccb2929283b96a45c4c83314a13e398830632dc9185b9864ec38c8b96621c6709b96e5c4618811664282647304727c618b310a24a27c3a88512a524529531e419cb510e498338b111208e4d8950fa1625989906724c13ca113714243897a762185684493e24c428950612943a8870fa264718c316c126bc96718620c4d8b307511224c4799613e42899276284a30870ce142a786b42c294c58830d230ca78cb0de14a1bc658891424ec2d9330568f22c497a8a2548f0fa28d010850b31dc16a429c642c9785993e24c348890e35e42cc9b0891f40ee19d571c61e4808a32c4cf05092f1025a91714a136929012322b6478a9a921023e871ace53c2d4cb1462f25b85a8e31a44044f4851266184c89316a174348a51ec9d98e0569422d4c727657cc787b0c332c1dcb13162cc1cca789918613d5709f29255c8590e12f2165acb793e5244395b27624c6712f45d2b)
(k 9 28 0x644ce9b5294598b70ea1424a9351862baa489aa56464928569262cc4794724654c9393b2d653c50b5614224c432660ad5ec4792528a1f43693b2660f25985293e2785886711e3485889533c2b5930338b32163b96e2660ce5984316e0eea78fe09b901232bd99335610c479491e4ce98f12a2923f9810da494550e31265a82787f10e2dc6183faa62d464ca78a10aa56cc09af16a9583fa460ce9daae2ec2c449946c385b8598ceb29252e64edc306733c595670d215a4487d0892844786d12a2d43f9573b631c10c2b4790d645cbc8890fa2642163395b2dc9d8cf06723c4ad250b731ca78a1266d58928aa09e5c4599495ecc98a32144d49299619614a4c99104996a16a174a102659511228499b8e1f4851650fa34863d5d29420449ab22e68bada4d432c499330932954513316545d0114d1962cd1908b9662b5250a38ef1864045a97b13eab859a2e27ad789eb3209e9b9190674ac6796213630c478ef2322c480897a2e494b70a386122e2546798b312b693d0ea56cbc87d071b4a1d4bc98b2d49294b5241fc6585a95925c429490a123c778c710e2b2284ad1792dc32c510811621a4d798b4042c517085061524a50b70b125c479491c659a9e08a4ac2c46196621ca78d78b12d4b29354ed3f)))))
(br 97
(br 101
(k 8 28 0x2d438c971d4ac9272ca6142286b22a5143e8491312d42d4291366082ae1ecae92e3887928a3f89396a59c2c93310223c3c92e12eb285507d4043291528a2142844987f28a929631a413a6093e02f2d4328532cc4945113d2621425a9aa2622cc4289f4642324091530a164ce8a128a5685a82624f93a46cb1a6a674ae8498791f4809452e22148c94924a2b4bf051ca79674d42c9852744f4b522a5143788123249c568a32c411b53c752c60f43588517e1945991524a27c45822a4b84f91e2143f8d222c40450927262358b30651641cc3f8bf166298cb9aa09c9d0d48a162cd79790a10f4938b30fe6741a4aca026048a96213a5691928a5b82d4ca885aae534c291913e4b94524a58c24cb322a1662d4d510a1825684b97e26255c4d92522a24c3c89f28a3f83a829902059284b38d22625f8a307958c9d09d2c52b)
(br 80
(k 9 28 0x478a51842025b8ea16e5a95724e29a15705e3a88b42c3044aca509b1d50109b1622092e1356045194510a5cc5294951c31c1d48f2ec24e5b8d211e2a97308b8d2a48412561e4b687d53c428959062049793a13651c1b84792b0e22145718e928178349010ea4d88310a22c6389da56266938479aa10c6f0b10ea294ad05d9825e4958418e22565a88527611e4e9270b628e5192514c55c14613c8f02793a4da9e2c6b388b023d011d4c709d20431cad1324380a34ac7542ca383a86394a355010615142ec6aada4943d8b117c2745b85b962598638bb16a16c4b843116494938b327c2fe18232a4198e18e4c87b4ac25c5f22e28c5697b28e23c93026c4088590e24cc71324cc3da5655c58d1710a51c5b85b1762c44589d11e49c6b0bface16aa38531453049e8ad09718251549153266b292f30e12e1f44293d25e2b43c81d9822cd571472ae5d89a90e023b2e4b9260aab189e94915a4bc40885167256524a51812d44d45a92f6144f56503e90114cb18b5876a798e0aa0a63496d25e182a2931162378604a283094a2c45da0227a4988523c31c3e98549ce314915a5b44c8d50b70de2c4408991aa1cc518ad3025b42f9450b72ed4f12610e9588509330a718a50c127cef)
(k 9 36 0x24e5988122a6143d88724a4e90121622c4ccb18350ae42c409361fc0fa778b313e5284e8ef4acbc96700591fc4f91524a26c812565c4b30d620c978990d24e853d250974ac9c83d13229eb88752325290a12b4044291531c26ca30ef1822dcbb04943f89f1329a9361ac429190be2161fcb1a2a2ecb29791665a8599272c42c49885b81796e2145287129a2b873346d78870da42cc587f18e2eca393f102574ce9791464648b99930aa79250a79350b28ca4d48a97627cc128a1f4404a50b70fc27c790c113451a921011a4182a78d51321345893ab384e9664784781f4b52144c979166304778bb09a16c438b138c10a38cc716a2ec608b113210a7795a0295490d25942c9191e41f49916a5641c44b9c61b4a290a4c45fd010696042ca23c690b6674bc8b305a104a287d14a4c480a1628a2685a8992f2104a287d262458ad1625f85984acbfa6213a2d4a992f2fcb19390c112e4f95955c40471b0e1c6478d1856982a385152b45c2f24cc9f92e5fc4c48f2be02ba62a594906e5b4a989751c305450b561cb1895a2e2ed730851c623cbc883095a625a98e2fe11eb188bae65146384359420c5d84f96646c298339362b4bd94711e55d3b1462922a61769d8ae494959870ce45c5988528a21c61ca33bc93)))
(br 82
(k 9 29 0x654931595242ed4d1952cc13aa4a9e4bc53db50e30a912646cbf11628c22cbb11b2ccb188719559d5d17314f51d7d0932b4524ca8b531c27c4c86392616a2ec458d217e228c685fa5e1ec5995726e654ce93a2fe24ca90935a42fa58cce8b3524ae99e9283b84e8d242c5a88b08b2a451821c711165d842cbf2cc494cf4d40ef1c63e8c70aa5d88715a2564989aa024bc1c53f0b558c25d1b0f21264c88f16650853cac94d36655cd38610b657ca387b25e5ac548a3067ae628cb1a4aa489f14217e598ef1572ecb705a9262742d4a112a2cc518a90932ec2029f947332274a69510eeb69aa14912e2656716716749424c992465745ac4c9426385d8a14cc22ca30ef51c20d170bb3542da4d8d517e28cb705daa2748544bb2c45980e95244992e5f8b333c1324b8928ee1764991710aab80d633c852629f85f9671012cc4793117445cc728e16e6a8b11765485b5491262846390b04397659c6aa56232678498ca099acaa7b0611628ce908717664c4998b1d22843b8a4886abb0e4ac92919266614a489f1022248505210c4994f28e2929884291e07d2a449ae61dc568a11163542dc1ed313062a4c71623a5635140a396a53ca2a9242cb581a4b55945244cd872b65acb2939274bf04b8892fcb58ef1022546115726458cc1844a322cc91a2e0bf97e998832ae5aca796516645c8c96e0cec782fc749312d645c4c8ce54cb28ef29e38c2ab022925185b9162b4588b398e2ae6a86a8e3285270b129e16e2c49b15a2c626c1ddaf1626448c96a55cc182925a97f16e265370b54645696607d33c4dcc71522b42dcbb09b4648d98322c2cc830835ac16a22ca485daca58c4ca6e5aca289b3a453d0106a96e998b288910624c548b10ce1e49f8ad16626c4388512313649c5098f10e459de08725e5d95713a58cbe8ad166151574298a92c619c4e97d1124bcb528a95853cc71063bc998b329228c4987d23d3b)
(k 9 38 0xbcbf54c4dc6b15360c5180a65faa628d0b0fe147304ef0bf31c598ab86938c0d530452ce3102a789d15a5e4b18a598e509170a116655d2306933c0fa9b8509de4656b03ba6e9d89984a89d32c1a49f2ae13e31ca11493369292f1251f44d43f9152022543789d05a14456952069494ab93d1de498654691d222c4b89d0fe59c31ca12ae1bc4385096e304b50c71422e6284c48870d61fc5496a1c64f8609461c4458ad2641322845a895304518751024bc498ba58d5b28a3bc958350ea27c3888712a24c2393509a182478a915a28c4b95707d4dc274588b525e27c770932d64c84990a5742146bc4f8931621d4b528413e3e89b8b196e458c71261891a49b87d12e1bcb532c48c2c4a992356cb995762c30425c5b8b10e65a8ef1ac1a456c9798e31265863b5a53d310a796e404778cb4cd3b0931311dc5a96619631c518850862dc2a9510ee1161469893a45ccf0b510b1d4cd83d9520d24f839a5e0c12d49307f2645997e29228416a654b28792ce5ac3e8d228436898a6a3bc2ae349c60d28b851304204950b521418ea48a10a2274bd8b510a224a906b1424c8264c128c204ad09d2cc2929b87d2ae20c3f94526a2548c8ef1524f4988b322a5f82549196b22eab8811354ec5496217e1324291727a6781425f5a5102a49990fa1fc3b8e31464d44a8ad22a4ec588ea03f1d458c4a96e14c518a91162046789993e4ec4cd2313326ab587185aac69e83e9671d258845a3265a4e4d8bb))))))
(br 133
(br 139
(k 9 27 0x5b82248316e22c4b91b2ec5a8cd0bb2cc20c619932e61f45a8cd16657c358e61fc4d9333d429c9307aa6e24cb989b08130cb18d3182a48c70b4a364cc908cd18e29c569632fea186394326e25c75ab629e93817f50cad25e0d20a44b976b18e25d8b1a6a25cd599529a5ec9fa366a41bc4789759c3b82a5635242865d8c34cc29e2cc8349c2b55b14f1fc50d3714331cf51365f8938d3127186b19d20a714951459ca29ea978870f557c26d6d16d5fc0a7182166699452865fdb355cb1a9e28a53c29d6317c1364b8de16318e7aa2a2fc17c5bc7f0de304a2a669587a82fc5aa861cc9b8b316e294668a91025d99e14e1426a81166388d94e618a2a5614e18e2785f58c5249d29430c870de4fc30c5395a2b65149f9632fe2546a9622a429e6196e0a72821c44589d3562b4caa9e58cb78c7126564d3041942274588ad2b224cc107f2cc9b859ca514f2549b9590698a755c55d435146082e9662dccd0b706514314e508771362ccc30b624c9b91e025c7915a61a925f85b8c7040a8a2cca512a654c28d517e4285286388355ca48bb0fa34c5899e18325ca493f29626a69c4493a29214e61d452ec25c730a717ebf95b0c326c4984b91b0bf4fcb326e176998978aba9e9585d94f50c26c26cc32fe5cc55d2b1632fc5393731c12ab18c72e64fccf0a1902664b291b1166b4a79371261b45d8a70815c4348458b126e21c618ad18e534a1334f54042b6274699a526a354ac945152304598cf33615a3985d176a49651d65c52d)
(br 103
(k 8 27 0x44a7a4dc3b85149f87d2864dccc89508b2a49091b13f2cca526a0fc98a02132b88699621342dca182cca5404438b120c4dcbb0cd10a176292404918850bf2929f943514c68cd29431c871014dc55c8091b2662fc4e8a9176163574a55fc2d5710a52c46909f95b0d655c5d8b30ee5cd014b41664cc4d88f0b634c1dcbf27c27d2f2962625b85b9622669b8b18a728c2fc9704dac66388f59cb10de28c328cd16a54c2e87d53c4558b14b5e458ca50954c4369350a35c423d491062ccbb14f09720c43a8613e1669f9232665cc438b197e50c6705f0c72dc29cb11430faa7863aae12e378bf09b9625d8d30a087b2c629cab87f146588bb334388589320fe59a027a84f8a3236514549372c665814e5a8bf20cb3871aca55c9685b99616a3341f589236588a91d231d27)
(br 99
(br 147
(k 6 12 0x2fe2fc9b8b386adda7a2dc752821444dc992621372045b5493d41acbf28a1325fca09632b628461945294ad)
(br 151
(k 9 24 0x26250c9588f17e4dcce87d01cd5d4c4ab9412864848aae625658c988d31462dc608bf286286b285b95a505451a528a5c44c52b524968b18a596314d4c49e94e1c4204a908935412ca10a60a958cbf09b2dc2b4733d438ca727e5444996b0e6304ab95b1322dd630a74aca18bf26e524ae8de2c606b3d43b87b0e61026694938c3184ac6724c204ad0a49c6bc87aa86157334751825a827e674c2b2a61c519712925e4a18a5a027a855c99334478a69632b650cb58fa4b44f5451315755905fac629c9b97613d55cbc8b98b994a2d4bc97f19a594a10d54b4a58b992d2fea186a957126ac8b990122a2e2b2ab60a10cd2b53d28642855d45674204305012864ad49058ca55cc9f8539a63344c9511822926a8ae96a4f48aa6215a2fe504c692d2c66dc4ac7f14561c81098a565e4ab88a2562b4591311b44ad710a14f44ad4312d0568da5ed6330e2c6958218ce8081d4ad334284d53d4c310117e17e4d93126e27ceb)
(k 9 28 0xbfb3e33e4394325a5aca58508ea57c52d010e32ba32c3b8a72966684f8962562d46092d2962fc5650171c27c7a8a5a024546995b182988538f50992b4809792961269892b2de50c519361734c429cad23c59c17eb19450fa65ce305497e988870f50812d5370f532c1f49b8a73344c4c10f516329c5a84299a30c969452941424b53d17e4c861838c8111e7a95d2f21ea58ccb0811165083aa5a2c6ca8524ad8a110e7a94a0755fc53a622e261c9ea8a26e38c992b450c919451a624c5287333e524b18b19964dd9b0a727a7a8d53565fcc31362daa495d246246b18c117e32c57c658f54c429c5299a061b2a5389b10e50460baa3562e8618a08d2d78b19452643d5bb053a8a14e25c4a847112514f50d6304548b58be64c10c9b0ba6bc5fb0e2c614225cc32462ae498a701b9c6658bf2d4186b593119664d434ac25a25aa09492946580cb0d59f29c29d6316e14a6b44aa8224c4384597e2923e8b195250cf50284a73d4d51652ae21c4d853af24c43e8a11966682dccd5746082b47192b14e5293280a7e33e5445392d2ec26e509432e62ecb586b1862d47a89f95f1ea24cbf8c32b653860ae258c294770a71a65f82ec6986b27e9b9712b65ccb1aae27ceb)))
(br 149
(k 4 9 0x4c45385b36e58ccb0ee2ecc0937)
(br 95
(k 9 31 0x34cc32ce0a953d713d43e8b12de4c4a493e24c6589e85b9eab98770c3126bf84bcf556c4c42c4f533a13eb39450fa2cc3b88752c4c55309f3a40ea2c45392d2c60974c48325e23c26a7e2cc658932de4d86992f57c3d4bfa660c32dd1b16b0a9524b28618f50a70ea1864ea623545884c4f54cc274b35fc0ce7a9c60c316a534adafe2c4cb0a911630d1b09f0a9524870a49069689e93309a60827ca0a927489749c127236988872824ccf50b187725e1845388919c8da9225c9694a1331361eaa98c122c588cb3162cc3b8a51269b88d843a6e316a48891821324b8a7ae225eb195b14f10e4b4ad94938c524e916551415243a7a18658812e979ea3a44395b27e14c619452fe528528938ea5246588727a1ea5a945152305312b43f813327e544b8895182224b18a522abf8d316625ca9a9216e2cc978970d67a8618d32a63b93e4b4b99372b67585fc30c8b2a629cad0fe3acc68bfa6ea1826e9684cd371a6a48831664c4eb0a51654b4b194f21c5944d1851dc524951374d43ad2f1aa59c53c59d330970a7a367188718b54c2dcd316729c23cad4fc46d6308f52c13256cd31c64cc4714f13d46c2d69aa7e9884b93d266599ea18225c930a51ea54ca7845ad65741329fa6232e26ccea665cca5a8a12e29e8d896a662b65889315a52cc30f513a184439968082942b41489aa6225c8a825c592c4f5202126aea6e1d2539710b2a6e96852a8a58cbb)
(k 9 36 0x1ea634cd0674dc20ceb2b61425199d1d24c44e9811524b4a482b5272a648cb99872ba504b884f1d623c1d6508b19a62b4438771aa3354f0ac83b19aa787715219cc597f13649c7591b2464cc3d5010ad19a988a79634fc3552d1d229ea494e14a334bb0a91d65744485f1a4408758b28f52759d0f52ae5645488b12ac389f0772c45058b25e5d8b28a92b44c8bf90e4fc2ec29d3f1162a4d18a32625cca99332ba4bd010eb0bb0eb1a66cc3c89e5388f15a4bc9f94a0b22622242c9ea6683bab60ad116698d62664049b10109b2b64089522a614368a92924284ccad146938699334b41d44c89512d4d48a8b524e3341424d93e6087a9311a61ac9998d24e6aa6e5b813e2b54f23c758bb09b4043c9310fe17c5187725a2629386b04299a274968d50fa2940f52749f09d34c569010d31e4588a32dc5d82ed4f1ea5fcad92327e57c49c9f284a712f0a7a5ea489b2b6404429d224cc305283c931236938991425b87d13a20c5492d16a13a618c11aa2ec478933365c4b30c314a0a125a214c33362cc3e8a51573347aa4e2a4af88b26e23c3f90113e71857c2f816c3d5330863395313130c9f16a09b19c5489f20c5187d0ad21c20c731829391b2025c44799614e1864cd012e22023043e8c316a4d85b96627c718cb0508f523c4597625ecd89b8d31821f45a9b718666d3f2be4b943))))))
(br 139
(br 106
(br 122
(k 9 23 0xa197ea38b29ae2ac6381f4832422c4a70d7644d485fa6e0da8c9490a397e30caf0d71062cc5909d19c53c539232ae534a288512e51c5886718e5248c96e1d49f9425ac429211562c4a58a70d746c285230b14cc2845f96612e17e9a86111b29c508850b22ac588952642422149f861116ad91b18e5b83b96d2826745086131a65428569275010c306d1654d42c9210c28084b5991d42748312a3884e83e89d2bc2bc851571c4a094b29213a2ae578b3294998951012ac588754ac18c52c8d96e51c4b92b05920c4c8b126650c891690a70d712c4d8638fe0d48305b9ae398b193a29e588af0832cc919372661aea1844a56548083224538fe4dca528a4b45581cc8f0a391e5b8870d72942dc4f2a49583f9660e24b8478971665889b8d728614ca489710e2cc6185514e5785347f1623e81c4651bc22446c6196e13c53d2d14f22c1ae458b72a4254af0af11e1f4a193712e294712742ac4780770dc3984a95eb19832c48b12e2cc5384e94a15e2488718e524bf1432e2534752ec224274b728e21418caf0d714c8c8970fe4cc264b32462c527)
(br 147
(k 5 9 0xa7aca26cc315625c448bf0449ae2cd191434e453d57)
(br 117
(k 8 23 0xad86b2921ae0d733a5096e4b44ba662cc1a4bb0952142cc771391429184ccb717631c4ba8e4bc29c598608ee698a48c32b664ca2b8231c8a98f2bcaf97f29e0a134c1dc9d0c245444b16112d7829cc76741a6578870de5986b982186978578b32c41dc579712da274bb1710b795f2965ccb893915f51da9574754ac2646b889083214968579621629fa320a2a92998a715e25c698a798610e27460a561fc51c830b7454559390a12c435d191392ccef)
(k 9 33 0xee2842ec53a8ab49662d45f92322a26c4e82c9621ac4bca118e17cc1855d4522a59ca09352bab1a561d48d84d8509454ac29873157326ad8a797e272598afb3a8088c9352d665ca08bf2b6c095e15253d2d12b0d4284610a295ea1863877176bf815ea791b2862cc609192ba1b5011435fc4192d5944046088d97e2d45b88f166b9815e95a8a16e55d473bc2dc4849f9472bc2ce0d64bca135e2fc38a565fc6389d12f26c9f88f55cbc8b383b853a3648c4584eab6808b309d1c4a3a9e1792849c99131a2147514f25658d430af08b274ef12328e20222cb388356ca18fe0af1426550130453c80b3a0ada8a808a18a711652cb889718e654bf95b236202264248d32945756353c3384e982215811450a794a9a96d0691d44045914f50cae86d10ab2853a322d44ad15176232969860a50a52b6618352a794556c418d323629c5989611e29e61835a8a28a5983e09d0d24d54f166174428a50a15158109d14a1a8a7ada1a7515330c37050114550cc88b509d0d314519129cc30de13a5a89b0c31d4a11822fd2b22a16e5d8a90c7224274a29dea48c1858d5d48cce92f2d64e495a6e26a1166092b26e2cc58d3308931c1dc7906a2a453c9c8d5ab646c618b31972b63994b0ee0ee958608b5256999421420d22656d1fc4dc6392b6541dc2d44587f2845486b13a17e9991b5942665b86191b53cef0764891dc0e6b187729e20c61941322484598b5152bf9760ef22c3587f1764ad450a718928e4d49c94929a9b8774b432a548750f21f45a96b29e5fc959692860d244a3222a50c4c8a73566543c87f13a2869f83b8e65bc50d1b2922d25987d1de4642643c9154ac46c53d4312c2ccb1a8a5781862d56510150c558b725a508b326646ca28650ee14f304ef17e4ac8c8bb184d7))))
(br 88
(br 122
(br 103
(k 7 28 0x35a8655c3d87325a2dc3f85313a68cc99232ec3c8990bb3bc2d53f0ce17c404af0af29c0f49b14f0e614c7791924a19ca189d23c4dc53807d4fc812324d86929e29d010811e42c8993342c619cb50e6938809570e62ec9396f25c2744787f19a404b98ab14e26c408990f24649f96612750d33)
(k 9 30 0x479232ce55c4b96e0ac22a9e14c3585b9d61fc5295b08350c998930fa2cc13311e4ba02202b886116352ca18b1a361f406e8d92131224c35897137274bb05951c09522c1f8490b61ccc486b12e5d8478f22dc4c84608358c4e93f28e1ec5b8a3a325a83c90108f2743511908358d271472361ec808be0fa28e0fab19012ce348790b52649985b94349c07c5f2a4bf0bf0fa2645985516a55816356d6907550cbf11548c4992716a57823caf19c56c1f48326c19c3a8174bb15623c50a8624c918830be2dc4d9273bc4cc8094e08d891aae3b95e1de418778a62c6bf8611669585943584bace0c23a8b31061249297e29e504ab84116625ca293f106254b70b692a528529420ee7782a8972249384a8be26425c908f20d6538811365685389b1161dc2993f0fe0fa5788f09d2463ac3bcaf0974ac2bc3d09720c53c1d4af29d4712514720c3e8af3224641e8732fc0c2595432c62844d96a09a3bc4e8b52ce19c4d8a71665b85789d16a25c3a857a560f69082909215e2983a8770752bcc8a6a0d65b97613a51cb68a52de22c5b8a709d46ca696314f29a614b696525e5044e9432bc5d8578fa52ca2a0208b274408931de26c3d8830ee144248550f24b4164750794845294514e114ad30c29a3ac45a6a52c8d96331a5e4b695928225624c4d9592822564cae24cc1575c4c69656d4d495933a5e4979331d49f9191354dc2cd430b2ae22ae286b188b2f65bc92a6a52c0e84527eb48338bb0b4a6a3a93327e1a85087d1262249f963136408ab93f29658c8d85d91b24a4789b26629cad0a797651c2b5432826a4bc99d31a9085985f11e22cd69372464cca591b2c60b25789b062534908a740426c9093549ccd))
(k 9 28 0x30c8d9792da514c38a50fa224a59232c64cc2649296e2547786086710648ca596326c4acb513a24a4ac25cc334c25ce90b71250809a625e5d93f1434e4a3a9e29e9584945f256c084dac66184c8b72cc3e8458779a6594eb04e9769b89589b2d4174ca94514a48455d351354dc27e2aada0b2c08eb2c60aa8082c96a669420d223c5287d2da454569452fc25d590b99631421de348be20c478a913a55c398b51822ec5f8b18b4a6a08aa295910113ab28e902f88a335191454544acb517f0832fc3f8ef494c306117e3e82fcd30cd29c9b15b2561355ccc316a2ec609d6498a39452026786687749c574618452422a4338b28b219a9a8448d34ac3588c92b3ac8a8319432d43ac4054f2744a87592611e58c698cd142a2829469152454224cd12ab68668bf2f246c9b94f12b3bc7588d986186154a70a7404498b186197e24c299571de5cc9c91e28e8c83e1d658d590fa1a61a625c4a89d1361424c85596a3052b0d329c12e959860fa274458a524a2543597e176334619de29e405651011574acb292112a256b68a6a6a3bd731250c34ac8a8ef136256698668d63a89788096525ead8672ce254a096d2e645426d451de4784052b3a42b680ab214556c918c32e64bd1917316356cc39152569b8359230672465d8ef2026149b92f0f65a4bd858ccd5cc5b9792ca12e618e92b223d391dc202a788b1d2464265672b628a4d880a6e2461ec748ee46c4e8bb33c2ca7791949caf11915e704419b70b2284599410ea5944dceb13628e9389bb3633cb886194514e2bc4654f14233c75ac628e30ce92724d52d))
(br 52
(br 97
(k 9 32 0xef07725a12b3d4970a134c359212861425943587d1de3349312512d4648f067142a484e4a53a4a704789924e34c7487498e2561f8ef29c399061322c850c9335c1ae6393924a4847787711e20c4b8a11d24d8b28639211325243f8a49d25288f2141fc14a3d8e94ac2fa4944287f51c8f2ca3bc6b8730b61646690210a4388b0830fe1dc2f89b2d450c4ac9092e3d41e8b196a1a6b387311623c6b97e0ee4b47a8852dc294509490aa3a43287910a1f44e52717e2d4af0450ee1643e881116388958f51263bc3bc35c524ef1dc638b712b29c31c530972bc3d4330f506b9ea22c778da6a4579490ea1c48f1632d4a10a50e28c8872ec1266b9430f21343887d15e114328b51361fc4c8ef30415e1dc4ba6a52c999872365a4c28d72da22ca289b1ea2362aeb1821a425ec4859504ba92b785fd7d51c55ca1ab20e2a089091b5a426c1dd1b22c30aa7a7215e25c16ca1106a28a397b52c5b49c8caab29994a1ea0d728453831294bb0af16e69895826aa78ea50969176614a29820f523c979ad2e65943e88708a30229c4388b2b23d47510226c3f8bf1b43d40f65094a66a0214924a164b512e2bc478f51de29c5da2a1673d4928571160eaad8478ce50c23cc10d60c2298928d73bc53d3908f0d65287a96a1473d44b9431023bc3586710e1425397610e0c25388509719c07c7f0b215ca08934ac14e2ec2085910a0f8ca1763bc7103a92e12f11e30a021167793f2721fc9b1011ea4bc779151f456c264612722147784ca565a43888da4a5f856c1f17e264af14f1ea5b4b2a5a29e4794216c284972860644c99f0ce1e44086b8fa2941f4b507f0fa2686b87612e239570820fe0ea4789929c2847107a94e358b88a70c15246510a29e14e8093912550c2095e2922d2ab873272304388b515e15e50a5615b2664b87aa7e29cb19231a64d8a790128658c5389729255c3a8af2724acbf0a1176968961ae26c50d3949c9d)
(br 151
(k 9 31 0x748b7182464d319a3bc3387d3164043b8508c113a404d79190ee2fcc587d2ecbf93711e5ecb28a585daca4fd430e946c5149b2b62822022563987d53c4d97f2b631c9f8b2a8634c8a95d15d14508155d2b49474855d2b4e453d37232b18525454cc514a7ab230a34c9594924a3bc34c77b264cc8c94f3ac56c5f4cd0ce1f44d8b52ba45492857a56b987594523296825ca11d64fcac9432325244d8cf2b646c9685598e3045a97320c2d4338a90fe29c5b95b29e1cccc89d1634fc9695714f46c75854a667a88c943152274668c12ae2bca28ef2924cd2714329626e30a9294f1651ccb398f0bf184284e914f0d45957f0af2e6678928ee2ca418a5a32b185db3a296a4857a5a18e56cb393922ab782bd734ac2245d8cd16a1265091533a5244e92b0a61cceb14b17e264558a906a12c9291525a1dc678b713a7a85cc5da9e59c338eb2de4549694927e5751b05b9ea2ac8a8ef25a46457a4e09d3a48c88c96a2ecbf95d22a50449d432c6404ca9394ccd7)
(br 196
(k 9 31 0x578cd14218b1ecbb13f1841a8eb13627e2841427591646c1acaf0f5264d714916a5048a94519a4acb498216b0af1ecd731c16a4b4a49ae74826e5d91e2b62fc2545f8570d423cc735c608970b72bc35c4791b07615cab96308f2ec2389614c2b67a8d63bc9c82ecd74ac35ca490e112274eb04a9762ac638870d614c8c8a7a5625c7795718411e50a8a1d658c9584f0de3bc4b8bf2da604968852ae3d45494515e4d85ccaf0961844b8ab0fe668e614925a2d4329ae5ccab88512a5b4a28971251632d21e49697f0fe25c52d7353c58d5b3d435ce908546453d2b0c726c0ce5d88510e26c558953bc2a49908080fa927a92b1324649f92d1d2224bf0eb0a1404c120c15e1d660ac655ca586b87f11e5b45d84c99a1bcb70b708c35c9b0a628e559450d73d418ca585f10c19cef16320c182b1a562c6538970790c625ca28c115e5f8ee11e2fc5243a4594be9872d22649b87d495631de08113aa592d0c67a9ae55c1d26ba8e4649c8548548e680846c7310c52c8c96d35e11c3d8c712e214ab9670fa4948307314ca299e5494925a1943b96d2e62644b85f1491bc3f8809561024e93f0d73041d49b28a30a929190a12d4ab8759de0be274454c12722d4779574ac2d4bf0d70eb2a433c9099a2d4a287d2bc2745a8c13a42fd1b24c1352854f050a8e75860a5629e2bd670b71ac25650a8a1824d88317e69861d4925a55cb38c11874641ae52cf532a1d4c09192fa13a20c508af2da4b4ab93f594b494158c2fc532723bd2702854f2ec5b85327213a958991522ca176a79d65cc4d83098e59cbf8ef0eb304678478a13344ac8506b11e1dd0125a0a14d46698b12a264b68b50bb504a392d28a16a3389b8ea4ac4d85d99e7a85f55d2ca8c8ab9d20eb53cb395b1de2566390649d23)
(br 160
(k 9 27 0x638b395b12550c53ccf2bc1ac4c925156204cd057a8a4ccbf0a2b1650d2b06795e4cca193724a3e86686795e4982c852a567489092b2ae1f44a84948092126e4cc4b87d25660489334aea9204aafa17692a9e15ea290e09d4049593624a0ee329821652d2254b397d58c9c95d0bb5b45f9951d21c4da89b139164b507720c5945244fd0126e4e4bfac61741ddd51de52c0eeb19810fe29cce89b07752c9ca4a0e62d5951250c6958578a1a725743b93f1491cc404c72de52d7d12514c18ea18773265bca58c997630431d2b24cb1981594a384d0aa1f43294327e26c5f8b51822646397336a654830a485ba6eb28c996a998be846c639335cca58833025fd95254d709b26e515150575811a65a53717f3262ed6310a19d4dd152fa55c4e54f10615b2ecb189ba8e35c418d3494654928ca95e958e0a8a758a3a4e2ca5152d02c65b8ab2daa49ae01759335d6528e4dc92890afa514891b12545b56904a9aeb895704e976ce87d04b93a20c4a85923c0b25d87d11e26d4302c94f12a5d88f1de26c7116d0f6112a186b8b255c3589b0fa2dc4799d31c20c33c4e92d1264cc538ab2866b9320e2157332594712e226c4393f16e24cb514e2949294525a524bf063afa5945b95728a2fd0117d3325b4a2a561ae2644a9452d2404108ab2e212e40481334f5)
(br 178
(k 9 38 0x9b84fd3728631d7313659ccb95b30a5247a8bf28a1eaa78a90a74644e8c10ada6e142a589325a1d677847ace26eb693914f55c2a55914f50c4b4830eb46434cbf1192c621c668c10bf50ca7a8a1de53c53ca590624c9184ea6e1d69994508f6ac3bd8714315b1ad6308f2c624cde85d28a0e224ca29165f9ea5d82faa295b0dea187aa7e28a508990ee6acb398726e2c65f87a96e29e578a194b5cc2fc5793f46c286a7a4614f2961767a94a46ccf0a91764382c64794f1562bc524a11731aca50ca21c2c86d08a6b4ae8149ea668669a615e0ea5098280814e41ac6284d799d12e274b38c115e3352710117e2042c88706a184ca97f15620c6089d16a74858c2fd73524c08ef0bb09d4cc56c8352c969390ef1421fc4d8bf50c5a4c7046d332dc4dcbb0a753c5fc5314926e53c9fb0629246cef27211b2ec2ac8350c56c5bae617e4c86f5331762245499e0bb2946314f16e6683d4811bd284c71194b41d09d0538ce275a31164b468d3927e304932ba2921370a63d54917657c77a6624c96849a9613a9c8b498e29241877a4e25a58d4f1490f54cca58992ba33c608a79de5a496a3627e31d015bc14346c77927126de95e17633c33d632664642f8508e20e246cbf143404328de9332723b8a18f62da664831732724fdaf0611491dce905d8b752515163266968b195e2e63d43047717e4987a9370f524c524e927215e8c94f202b787a8bb0bb1dc284830ce1063c85099a2646092d04ca365f86092631da30dc4dccfafe174328ef5b4b396f2be5a4ae995316604ac8bfb621528c89993f3ac808873761c44c8bf92630e58ccc8c72de33c80969316604acad60b597f5253314c17ea4a6a15b16e9f9ea266d387b03d47485d4cc3d95f15e3ad4964c4048303fa7e9283d54946c5244189915e3bcbfa4e4b44b5391acd7)
(k 8 28 0x9184f53d6926e4b4e09192ecc7939292176b785bca12925ccc795f0ea1e44099a6ac204cf0bb1fc42850ca70ee2ba918730ea4e425c831d63a46092b07713cb50a15144c8538d731c1326392d0ee5149c8a12323052706396a4d85d8be98e33ca905398e1dc14e3f97627431ca9106528a38d70a7976419490e61dcd58a199e4ac9c89b24e5cc919de1de69829e7a9521cc4c85291e3a46b85d91233c3b86b85a4b69764dc399333d49595d1d24e4b518234cbf0a1a9e48c8c96307d26a8092d14335c759270a53a42948519e1ae33cb5143454286cfa8a2029c858d392929b8a1a5617635c959391ccaf))))))
(br 82
(br 97
(br 147
(k 4 7 0x185464ad18e2746b853a6a4e43a481)
(br 128
(k 8 22 0x7912e2642284781dd35264af0775bc284310e2132115230c392e48c810c70d428a9aa7250c284a788e16c4b8f531c2896f0ee2fc918735fc58c3d44092e4e86b916102b48bd88b52c29c498af0a223c40939166668204a113a24c8c8af1165d84b8c881f2467a8cd1162845da662561671dc5087113216c7485153c5f85788a12e498b2a8613a1f4508312d21145d88b2867a8524f535d1b0479ab4d458d492f22b653d591591c456d6d27250c53d691572da5a497b2a60521)
(k 9 32 0x12525c411dc2594323253c12695a920945f8551e41482f07707729c29c24d352842bc4113565414ea394f17e0ec4591925626c791d425c3c84c8ee12c459061266b82924985249310abf8f223c748120539351ae0a44d94246475082b483c84bb2a3342a8e90fe34cb488f1ae1a8638b509614e3c88b1f40e95249c9710c658c5992d0b60c44587b1a62bc258f2328524f515e0824994310a0e41e4d70b35e44787d0851ea2d44d86222c2a9692741e41e57f10a23c3289915e4e4265691241dc0d4a48770c4510f50990a71ac3b8bf05212d2b0671f45988f03135c9c82147518e1ac2d8b319a22c179b930a2d40c44b2842cd191845645941aeb29ea564a693a284638b51c40244995a1471ac49499079154248049d21f41887f2720dc6983a8a22ae308d70e224629aab858c9316648c470e62d474a561a63a54f57432a3c88b0f61ccd5841ad21dc1dc3505e2723f8430ae1260d4398b518e22c478d61541dc258fa0ce288499ae0bf1e42fcaf09924c969692742d4579d22d23884c88516625c9c88f1161c45f82f096274248c20cd24c5795a22832a5387115ea78e09ab25e5b4ab9de1ae14e7a8830e62d5490ef5a4248ad2729086b9c128e25c31c3f897246484524959652464288d94212b654d329c4652d09d12e4184b91914b3d49686113611834ce090a56829a50a562dc7787d16623c4186504635c569190e2b484d8b312e215ab0b316c4ac772041dc2788118e2dc358ad14e22c0d43bc770710b66b86b0a631c5b83094e0725a9420b635c6386b14e2b4190711fc24caf071464bb)))
(br 151
(k 9 29 0x96ab66b8678aba027a93f09749c29cb516e24e418b78fe51458c404c752c9c8b19434ac50c284d72ec3d46ba36232524939390d750d3309997620c778733ac2664ad452d23acd3031caf11e2d4d710225c968850a72b43f8b1ace26e9c8732662ec9585f06b34c176678d325a418ef16312655c3f92b13a214538ef08e5cc4c8791d225c478ee10631c8d92715a4ac4e8d70a72862242195e15a2749314534c35c35c712ecbf1142bc404a111e1125a8b72660ef03c1e4a72b4595390ea1425d858c7735c03c5789b34c4999a58d5b1694aca595912e2a42589d2362d43b824d6324a1ac39976256a28758a618ed1835ca12dc35c830d72fc2c6b4a8628aa48a2a5a1d6514579a614524c4b53715b2fc58d7315b56435c2fcbb52c24c758a6296698b9a36d5850cbf16331c259ea14d4ac55d4507952c9691b1633ac5ccef2b22c62ed4f01520215249a322ba484ce98f25a564669a329a3d4959014dc58c9b8eb2364ad9b11b34d95143163465331431ea2b61fc9ca9e1ae8ca4e3d84d89989b2fc678d71762d461ccd1973ac8d9391454ac514538cf176698638b51ae2ec958eb236a78678c749c57)
(br 160
(k 8 24 0x10118ea29524aca18e916a1126b835ccf24c0922a54f1015940e8e229ea482ec4b16e7589994518e3ac5b94f09659ca192b5fc2fc350cf2ce404a485daca2d49b8970713ac2bcb71dc0934044512a5c45b93209635cbf8772e21761dceb1662d435cb708934c24d4507133c74899494082b296710a514ca8a4a9e4aca19252425c4388c20d72ce1dc5783d91e32acc91250c2297114f4843564485712a484b88c22cccd0778a705d99a678991dc5488b12e2d42ecb71a631c405431714ac4a86b9d24084e8ad49c6a419e6385716a4094d0c229e9096912156c5a49522c2ed67047a9eca85bb3255cce845a9a4ac5242b99516e6745a8922da80822aca1ae4ac5f03998e59c3e94d13a4084184288a67912112112204412f25a4e4a4a2865f8409327a8a28a90f52052d)
(br 178
(k 9 27 0x565f4b1a8626a5395d2922ccac8a1a3216a3888c9024dcbb18e11b2fc5a5432e622c9ba021573d4598b516e4cc4e8830dc06e5789d126698808af5bc58ceb27217e2bc25a46d352ec3c89d11617624c3717331cca8509490c22746387720446d5d1371acd70f517e2cc2fc4189d24a50c33cb312515e4985f8b1a363585787f13cd703b95e398490370d64582acaf11655c778a911e1aca28ce2e64b84981e95e5141c448caf2a42481b86b19e16c83049a363092d12e0891748b13a1de338a70932cc1dc812ec4cc599232c63a45a85da324dc4b89fa0223d6f15b2860cea285b2e61ae4792325a2bcc70770af2244c8e911623ceb0a29766985d88928625ca2a722285d88b2ce3a4a18b311e1e45f91b1424fc1ec9707b34c1ecaf07495e2489f840a8624c998bf12e2bc3c9573325c41dc5793f0eaa496f1662dcf52b44644cc35d19286358a4a9e0dc4cd6f25a25c4e8569de12e2757f1424e527057a025749c8309320c23c99524e0792bc404b315623c308b5092228808ea166778448790921d4ad045204284778930d64ccb39430892b4b88104a1204598cf0525d99a1422745391911e1d44b90115a1021de53c7a94221c758cf2ec284ab1d216a448918b789733c5d95e1262bca910115a4cc6fc892fc074538611522245f85f86e1c49192d31c4fc1c4ad97e4e42cccd1ae0ee9984790216d334a111949c7585d97331c49d2d03c8b507c1420f8ef334931ac3aca29a62b85f8c712e2846157f2e22dc598710a195e2fc7493730a0ee23ca189719aa78a114f1844c8711022a45b846c9f9453345f89b2cc0eea48810e256840949565010af1d4524409a614e9385b97120c4e8b8a723ac85)
(k 8 26 0xa102da8623c7795b2bc7591b26e48c335270635244dcf5286a798f2ae5bcaf86b2b63bc29c972462a4a49372ec23cb48ef6ac3bd330cd1cc29c4789b1de11e6386a20c2bc18d231dc2ec7a86695e598388990fe514a48890f20fe428e911e2ccb987aa0235c1ea60493a865cc58d951522143b8b32bcbf074a9e334759a617622c7a87310a26c4b8af24e1021c8790a731c4c8a911e968224bb25a22c759272c62d44789713631c2143d4750e649c2497e19a698c21ea2bc4b87909e2d44287f11e49c9d)))))
(br 58
(br 97
(k 9 28 0x20cd314e5cc3f88b1363bc14925e5084a4842844d8824e95953c05094e9593916a9290a142968491d22b2b28928f2264274c10e924c4accd0b546424a4fcabad24e4d495d29a142534308bf524bc8c10c13a45a5431255944d4791325649691919ab1829ead84d0e222ca185b2921f45787f132595350af5644980f457a6a1dca717e104b488119a8084b84d8791ae4ea2a08f274958991650fa574ca94d35223ca127214e6691903e9065a84ea2a75823c30501286145590cd292b18710b21e4594a4a320f2168d70823a4428a4a2a2862a8a10a14ac2852525a5683885db3e33e538c70a725c33eb495e2dc2649b14b0b8a9e9a8cfa7e4ccb3856a8610c26acfa8e27ead83c8a7b3e9089b2841c44d02395a15a4c87d10a10c6703f94e18e56901286184959022c651c958a72b26545b99117613a40a2a29e33a4ea5a1792745f89709d4945b99126a59418e568522bc3e843176a485089910a22c8c87f12e4b499959136524770c712e29c9a99a36a264bc901292a69ea0cd5948a8c116a3a527)
(k 9 31 0x334bb24e0cd24c4b93927e62c2f95723653c918830e61049384088704a58c108330c224c9f8972e22744c8793d49695a0a488a568bb156224bf0c10cd2ed8113734c27e7a94312e6046692329224c4c98e09d2eceb05699a2ac4e90a0e92b49b0ad28626c198711ae4e4498eb0cd2649a859045274af16e2b22bcab93910a4944996a0893d4a109e2543f9492ec3e8d309a26c4b81c93a4645686d092144254cd13219a638bf0508ee5a81f4af132334c10890932d47a87f10a274550a69493ace90551e40d5a6a25c569ea164bb2921144588509226453c4499a3a4284710ad34c29d590f215a6384297e19a5a82fcd70892bc418eb1322d450982b282dc5d8871d63a4968d3594388c113a1545a826d351f46108907d0fe2bca110a16a4c87905095e264c10bb25c4d85d9a604f16a6692d1425687587793a2544d8990f21fc419ea0962d47a92d31c2b450899182454429630fe31c5a8c21ea5fb3607d2ec3f8971d222c4a8208e25644289b17e31c698cd0d425c2bccd0f50fe31ca716e304748a116a275271ec564778296ca83ba921689911e0ee5fc191126b87790123225c410af286a785aaae6d42bc7d1572ca8a88ca4e2ca4282b44b8d33161dca791b2662ec9caca35cc694d2ba10a778eb24e1768c88ca561deab85ab4a6688c8d715e4dc9c9492864a824cd48fa2b5250af1ae2d4a113929e968a19630fa214b887f15e2fc4e83b9120f64c8a106b95a2244c8bf13a3ac4b8af14f46c3b9272aeb288d83f97e9986383c97e2544ca2a2921fc53a5a16e2bc5f94953431d2b3d52f))
(br 76
(br 97
(k 8 27 0x15a35a2d48b12e114a693508613a5b8eb13605210cb30831fc5083d4eb0fe064c095908a31ca70b518e2cc10c758b33d46b8a18b512e23c599012749a94518229c184a10a6a8aab84e8b50869283d46560429c5a83217f50c5aab249824c5f96a17e4e83d2ca4e48508c8f51471844d94e59424cad3341643f8cd14224caf0fa13a03f97e0e2478831351f43c86b9024e84529a7a80557f0321241e88310208c1f85909a31c6994e0f5274850af514608428239ea66808cbf0fa29e809331d2214779191662d835a4e9013d4274ad19a308368cd0c223c334230e222c4d8ad16a5089615e4aca12141287107a1342296513623c5b8bf0cd1848c88b10615e1de6995a08a808358ca1665a8b289b1d223c5f8831fc6b8c10f51252b5151dc55cb28d72329382b52735a214509712721dd2d)
(k 9 34 0x2d19e578b52324944193905792b5154102c8d703e44a826b9892d64dc599570d72bc4b99e5a8b2a020fe8d84b94e1e429c809524acf50448558bf114c48ef2b65fc4389714e2b4f51d24649ca4e1651660856d26c2ca19f505452bcc70a2a82758638a91252d45396e16a29c639152de1fd5914134c35c938cf033c0cc6654335c5910e0748092b2da7a86d1022a4a68e9504504eb3124e8a696d28a3e8328cea82202a29820b18ab33a49cc697d504ad18e29c24d5d0fa3045797112551c4954515d4ac594b526a0b71127a92a15a2c91933412316a4e45489b19c28e7a8eb20c3d52b04240474a82564850af15a31c3f9ad182274129472725c4c2877a6a2144a8f54b45081375b43e9ae286a392317e4ac1f4c12725788312a05a498499d62842b4d30eb21411e9b8a73021fc6b845322254758a6ada51415e258614ac52ca199d31a694be94d28e5b4a79455e45b4ef24e28a8c8579826683e89319e96833caf0fa2144e8579821845089540429c4dccd0af33c4e8e92ae6348091556428651cab95e46c4b81dcaf4ac7586b93a24e5985787f2fc2fc8315217e809ea3d81fd4526624c6788312a454429271d61d656c938c10fa5cc998cf16aab92d02dceb27e5fc938ca55ca28a110a1ae5a9252e2b28a28b54e41269292b10a5f4a695924e4e4d2895a8a254cd0aba8a565010a717e50c2b4579264cc58c8329a33c4fc56d272663ac8d9ae16a0b2418a11745152b3d52f))
(br 97
(k 8 30 0x4183394e1165b8ef18e7a8b69761ae3b820cb524c4ccb305917cb316e0f48c9571d234c639431de1c44585b28e2ec2d49314e3f88f0124a13d49586124e5a4ac95d22a3684fc4e92e2284e9822b22d4454f5169284a48fa049a564b8d729e3bc4789b16e29c25627976a683f94308a534b288f2c652c8d88b18e1f5010368b7285450f54b42ec498ca16a66856c2852f2320f49693f0fe17ca728a5644996511e2dc274b319a4283b85256514e498b290a2849281696a08b2661c4358a10f226cd708a17c3b88720229cf50bb23c17f50cca9152b64acf51ae2844298e1de079404c7334ad)
(k 9 28 0xad195284bb07331c2844b0d726c1f4c11a605d8ee1cca189b1a6a49451524cc6395733c0ee7784aaae19e7a87f189404cd0a1afa19e35d4d22a3bc224cd09a1eaa28771829382365d8d329a26c8094250c939195a425435c9d0fe1764788b1523d44b8a198e13a3d4cf16c24ab995724c3d4669471d6428678c10952ec4da5a5641ec639ea6b87317608b274930bb3ac2ed4510e25c698a48c70972d4cd09f91526e2dca498e2ec678eb2a40b48a8ef16a6082a4f555c3d4a10cd0cd3d4638a912e1527587a90622aca9571821ae106208ad115250498c106e2d42746135c258a712e0930ca2d4184f535c35c4b1823d86b8ee34c2cc228bb334330c70cf22c4e9591de21c508c112e335270438da194114ad142808638cf0932ec64c998a116a2cc53c7711e18e538494b3176679ae13a2eceb07719a608669a62b87a84987b31c698cf1062ac1dcc126c3ad2d02ba0242aca14224c5989b10a3d466a560b516e29cca93f24e22c568c735c71452c296a494333c63afa2fa8a835c41594ce81ccd716656859a6618e8092b24a174a69ea1ea4ac9709f91e2cc3f8ab93f2ba58c9508924c4599a29215a4994f36a454bb0bb0b3176174998e91de3349b92b0f631c8d88f35ceb0891d6698668951de1266b91524e608808a795a2243d5252664ad450d71763045a94f0fa49ca90f54b54104d8b294535d6313a19a8d866a92292254a2ab20b524c6692b0c755c5b9d6032ab22d4a6a92998608bb0ce2745a9592e61fc4b94f50c1dc77a4e0ce46c778a724e2745a92b21458d2d08914e19cd58770a723c2d87322a61c2540f9263bc2ac6399e24e5b8a18fe14f58c5b9d64b420c9d0a925c35d1b0b54ccf50cf34d2f))))))))
(br 141
(br 119
(br 103
(k 6 24 0x27652852a6261c478a7829a764c44a9561cc9794b1160e6b987f12e3b86313b50cd70a79330ee534d72f24d52d1332644ec4d1572c45185b15724c598bf14e21c93885)
(br 107
(k 9 25 0x3984c94660c5085b9ea49410c870fa0864586f14120c5586089993a2b85b91e15613a998d61822dcaf0979821564ea2a15e53c5596b0b74cca08711326a8448830b74cca55cc2d98724e22c438571aa504348a50a66bc2848325a1bca199b1561465694e0892dc998a308a14c398ad0ba1f44c8a522a54c5597f3364aca18af2a42bc3b8a111623c408571fc21c9a8b79522b43589909928c8a8f515e2941bca71564b814e494a69024cc9d3361f42e8d52824ec4b8af0fe3044c9152cc14210292a9e2ca9d83796e5b42883d8a13d41f52d0a724a22cab09550453ca907d08b15c519a71530cc548892ae102b382716e4cc1f845a820fa20c98a5e1571dc530b30d6194339952824b43094e5282929798714e55c9294a6fc3987509769c3789293a11223c4a97328229c3f1414b4594c109518220c3085933422ca90a5152b38528f5174450a79060ae458aea4a1d42988914f1cc15c90a8229e1f8c787d1ec1f55705712a22da703f2ae538d28f514e138558a78f6484ae94114e0cc4b8ae94f28229c431bc5bcb988b13a0bcb70b98970cc5285288e9981bd4f28214a9991514e978d20e60fc4b8b72bcbb)
(k 9 28 0x59429c7b3d44e8510ae06455873165104a087494a14a44855a5e24cbf2760af21c8a9820a18be494f52c440852879142264439251620abae229d652924bc5915d1143d46d2422541eab787508e2942286d12aca824caf1443043c9660a12cc08a5190e4099a30e1d62bcb583da9e34e53875abe1bcd692f55c4094114f2c42bca112614a438a315615ecb8ad1ea24a1620f6539ea1ea7585894a15eb68871252b49894125e2626099a95811e66ade4b4508af1662a4b70af0a711230e5743d99a5687f12a274758693120af3d4ae93324624c698669d620cb39272c4548939332cc4ccb716724e2652f0d31662dc99a7614924a4bc2cc43a7a4acad24e1a43e8a922a3ac5fa8217e69d3119c0452bc9892e1a74949e85945753c53d3125e4555713b13b2bc8b0de07b2bca71312765b98708f09722423cb71821f4b38929422821a49514f12a3a8348a129c2953113b4d4cd13d2d29d94d2e65b4bc99514a524c58928e62549593d30e4c42bd6b13b28625c98a9e0fac4854956ab85083092e2b4389650972242c48f2a6b3831633ace4589308b2e21165492d2de5b84b47b27a08453ca90de15c5c4b7156539ea5d82bcbf1263acd5)))
(br 107
(br 151
(k 9 24 0x19a14a28e29e5d99a5a8348de14a6182d53d2749989e99529c204650ca614bc96734a5f4c894b2e665565146d482bc53b2a274509852fa4b4478aa2242e8734f45092d0ea1bc5385baa65f4998a314a4a8d489d8aa2a4de841292284519aa14f524ae8b995758c53a5615d29e5a9532764cc518a914a678c8896a923e8b394949c2bc6787b0fa27e614ae9121124c85da5a112938eb06958c594a70bb19e2dc1794d0aa614608528892d49393b15aa485289914e4ccbe99a15e33c8f4646542ae4b499a9e29a908a79463ac548af2941a4c11413344f429e34a824a84b54d1f452cab9652de4fc758b3a6654d4940452c9da2a14a102102ab8972ce34a4196313d29cb50cf264b59410b530c29e59cd3aba9d84c85a9766a8abb6a29214aa6a0216a6b4535492742b4102ae8ee1d45392b4540f2398a714a28c3d85311e57a620ad0c6538ab0a72643985ccb50ea358a4a020b72d55303a96e578b992e29e3792d1732742ac419aa1f45253304e90613a998b50f65f898a2a0a529cc884b93a2929693d0de2cab78b715a29e5f84ea2a1cc28cb5266618c288129e4cc204a71aa30c1acbf534f5)
(br 147
(k 8 20 0x14907b292be9832822ceb58a4a6a29e679425fc6a8af1966cca785b8a397e2ce578cb58c9f8b59662ca60ca39572f2a18a18831662fc3f8770692f24d4cb30c50c6599e31aa0a7a06959c5ad814b430c5794319e9da8e29c5783b946614ca9792d650c9d8b31494543553f11530c4c8a499e4b5190cb0a5224ca8772d630c6a96312e13a34a6556d4c49d8a69420952758d16927ec2844a8e0ee9a92d54c1d429c691862649696b27e59c8c8891354f4a09d216e54c9a85799a14e1cc6f05baa652cbf8972863f8c394b12e20c3f93a16a2dd3f0b296e50c3e97f15625c578cd2cc52515037a9e5fca18970fa2649f9aa13253c6a8690e62ac5b87b2fcf5)
(br 159
(k 9 28 0x25cd50c9a9e618b720233c2e64182dcb5262256608c19652fc4cd4f0b517e6785b8cf29c595bd0bf1f42d4418539aa52cb386112e52a9215d624a596931ea3852969132304539863486786189ea9816aa48b6ae6348c597353ca9aae186a1820c808d515353c538d2758358cf12e598ab8538c15b4305a913212e528349521824485aae6186568619663ac59454c89266624928c314a5b898898a4a9d860897152595010891742b4ab28427a4d4928a525c678952824ac9894b15623c5690113d2dc5999a06913d14c9894f2ca62c929430c616ccf06b304254d504488f1163996e1aa7584497e13a9d8a702ea9e2649e93b2cca395e04093a2bc548ab494494cf12a28444861a923546a4a9a7a24a5386aa0233695943043a9e4ac8099a1414ac419491d2464a68b335e2ac3eaa618cbc949266504288e92fa4aca18a98ba282b296a10e6a855a0229c1064e98615d465155b42ac808ad1864ec928b9a322bc6696e1534f454d4f14f6244f4c32320d2232c499e2da455410d510e12a8a9334ac454ad4c4cb0830331162fca696b0cb17d530bf50c2fca3b3617e32c8709d0845684195333618ca18ae16e15caf1013543e84c8358d251c5ba4a0e64784c8d54cc0fc4ccd525c16e2d46593a599150a99321d45684096a4544506b106538166204570a53549982f04e25c6fc5a87e2846588f0731165693a14a4c84c96e2d22844ca8e10e19ca730c2a64484496e106538b3334f5)
(br 163
(k 9 32 0x8358c0f650a9a6ac4b9212d629c5a9415254f2ce0d22accb91933c65cbf2fe2c62858302d94657892aae0ab10628d6332c504679671424d4ab9251573365fb8617e15a1a5631321d480b5a25a19a518e295737a5a5410b55fcb39354f429e4f4a086319a4944e8a758c519d608c9496248315e7a8c594f15e04191e33cd598f1d63d42fade494198b61fc2194b12e65cbfb2607b53c4e8991822a4e18b515652c758cb0be1963fa5612d28c3d8a628232c319252564b4a78af1ea2b88c92b0b8a4a4ad4119b4b47a8a692d1ea5c4658a74842fd352ce5bd4316f07f2022ec659062ac578971460835b4a4ace5fcab8e91694ac3d54314f232bc845b0e52ca087a8b78fe25cab83f9971d659cc292d6543d45aada28c668af0b550467a7a07f32c578cf20255d5d1492869a8a7a4a1972fc358cd2de3acab8cb0832ec678af58d530691ea494a793529a284c385fca098716e1d4b3aa625aa78bfa4a4545fd352ba534bea9223d330a79069d84042d9672862b48c92b294da9950a7a92505250792fc404a68a12a25045da5a0eeab83688f2424f4a484b8f65fc59c5b17e1e45b84e9322b4539ea29e5248c92b2ba4f43d87a91e29c3b8bb083284518c124a18895a961820a107125ca50f2274438ad16e2d4494c153ca588097e28c4045a9253324acae93b26416c3f94e1ea17853c8095d14e279632d667c179412d24ecab8c12962d48111c3d4538b7106404569961962d45f08f4d41fc4088f454c30a798622c3a89529a1821462ce608fe4ec5fa02504a585749a9571324ec4a9829e9151520ee29e4cc6189d27a7a83f27628cbb061a922a46093b46416c448bf17c146448bb174224a715607aa9e459332ae13a618a72762acb70348fe2665f8a132a5a4a583faae504b516d1ea9583f8c316e6585a8a30bf53c558cb2bcd5)
(br 167
(br 205
(k 9 29 0x19504a982524354bf2e6086178531736543047717323c45963059182518a70d514e5793a0a52fca98578c117e6a8ae1aa305330bf2b427a5799a1460aa9e8af06f334264970af29c54d2b2ae16aa1895a6617e748b79ea4484ccbf0fe1c43985b1465242747b1420f6608630ba21c6696629296825c29c7f21c598af32c1ea16a525410d2484288b2ade20c1bd6309d54c1f47519a6583f9464cc3d84b8b30de1d4518a92662dab298223c8114b0d525c724a50049424b4369b730a68ca988b0f2264388a506907f32d252864846a452a564e84b8a71169982cc7f14e22cc383310623c518ae12b4944c8d52ae4cc52b2a2fc1462b43082f1492fc22c992421bc348a11211c41fca7274f50ee6181fcc10ae50425c2b88b35620c524439431fc998bf30c07e13c9998614a7a9414b4524264a12c655c7a94163c3546f06908b26460952182658cb8cb2bc1ea1d25295d30c6a8891162545494e1412bccd404348b36cc298a7116292619673ae5ccdf82f0b31fc9981fb4e0cc0fc831490ac1863b8c607713c5705f8d22b44191e50c52420ca507b50c9983dac654c568218662a62a8448ba0ae6189512523ca10c315724a4c4a687d0b5654229023544198105624aa183b8c61422e85107721c328de05d1bc2982847f20c3d837a860d219a3b91e1420fd7312a0d26a81dd572fc10c3b90e24aca8ea0e21522844a8d223c3a9511853a52d08b2a24ccb19572fa59c294951661665182f19a2744796f07f05d1bc8712130c59c4787b2924b8a997e5c45684e8951d45c49096526628c2b95315a5342e8a9284f50751aa1165295e5d84b467caf294ca8550ca116a987b12d2fa5445387b30e52c990bb1bc2948113d2fc5c5570d19d3166a49694942955d07b1322cccd097077204448531162ae5f834a861325987d23229c5284c94615e388a92d45c4b295311e15e348a316f25ccb0b5484cf)
(br 83
(k 5 10 0x594578c30de1064b85d96a50428ccd06f15e30c4c9aa0d26792b)
(br 199
(k 9 24 0xde5997d0c11149d10e2a65785b11e1664b92b0df93a6585997e5045a5731161aa2dcab9062aea183481b4b720c5287107f21c3a47507725c5683b9020ee2a4a08c128c0ee528971025982d5650fe30aa48ad1462543e84194a5084595e5d85b8bf2ae5043d8b515e1cc9917307f1650cc6a8279060fea08af0a11bcbb11e3186a85b9062542cc7f07f2944c84e8ea3561bd010b318c6583d4bb2ae4049593b196a18378958fe194570b28b52ec1dcbf2026ac7b0d59aa5185f58717e1e4668cb16e176508b315a4044085d88b2946154b1324944f13d202264a19635044307b0b396b2ca6645484eb6e9696954c1fd4b2ba14b16ed195328c17edba8614317e4eaae58d970eba9216954c07565312574106378a98fe59d4911e5d85d97e176a08cf9961432caa58bf65c54ca499f32652c5714913d54dab06a97610e3e8b71963044a89916a6ac37a7610650c5f8b72763ac2d94b11e32c4b9ab32eab8198bf1531bc4b9432bc8905cc731732ccaf07367c5cc9716361c5f840a9614a2182fcb355c2552d09925a494a58972ba518b98af4ec0b6408398b35cc52d631462bccb1632ae2bd43141484cf)
(br 157
(k 8 26 0x3790e284d38471d2525870348de4b89508714325c4a8cb11e20c75ade09c2ecb70c32645184e88f12e28c4a87e2e2574a4857492b0e5d92135e1867a8b313c2cc2864197604188b1bc47997204b583798611daf14621c2d8ae043b462789516a264e996f52c2041f56f5cc30cd18952ba65c548ad16659c25d5319a2025b8b529454c1765289e09913cf516e2d44795722407130c6f06f0f4448a314a06f3665d85b11228c57296d582dd650762ca658408972ccb9a661661663789916f21c2dcc3916266ab8a993d25c2d52133c54c4c431946494598972bc5bc579411162644486187e10ecb895152132598599962d413cb73564ccd5)
(k 9 28 0x354448a98de284484751ecbb08322c1bc950b1aa60789594365c54c5f8ae2b4478a907b0ae5186096607f2fc4b8a30a491225c5484b9ea5d8ad12513c4a95725a2e65781f86316616c3d9570572bc3b8a312e3e8a98af22c4794a17608f11613c5794a2b9ab1531bc28c754041a4594b1aa623c7a9020bf1bc9919312e0f615c7a8a52e628c274bf54c1dc8111e0b50dea99572ca5047a8379aa366348b9a8618c15c7a84f03c479761061bc2d8971aa52c4c88f15e2a65fa02b78458958fe61c298a3052a92464969669981064cc9d0aea99012ae2bc5183dae652c4784e0e620c5f85704d1fc2d869326176a18a10b2851b5622caeaa65042e8772d4479572962cc870bb28628cd599726615c7a9572e652c478b33342024b8871064b4598af1aa6581bc1422b8950f62944c90613c11aa618c3024b5532caa098b0bf4cc0ec9d0b612a1fcb31a328c2844b5531a96acc396f08b2bc2784e97e37e2d8b315326499ae6142a596e06a8f56bc5fa92176cc8b4a5628c1764b822cbb1bc658b70a51322848316610e568bf0c8b1a61cc09631875bc5b4230ca2da95898ad225aa08d79964eaa630aa588f30c5241cc294bf30e2ccc88cd14627a4baa61522949912d1ec61452896b2a334a89692625f4950b19250975bd5312d29258d8928657899881574525570a5484cf)))))
(k 9 27 0xb533c3f93223c548a70b516c4a8b2a6a9e8a522a17633cb382fc7754c3f8a749427a5985308619ab68831ec9689289987f54ca10e90a5494a6a92624598ab10225c9e99e21c418bb24a19e379330cd2a21325091524a3d84cb52b78b72c660cc49792862a43f94914e2748a9255042bcad11e26a574a485989d15a6245b93328659c4a8a9292454b51761ccbf14114133d3b4c419e12aa088a2244956532c26a5f8cd08a2dcc187b0452ec9985da926242ec9e93b0ba5bc2298926a534998cb4c42ec8f01f4bf2642122a24a539ea05c4bf274f50e21e43d54315a494a484e8de2de5093b18232c3b847976454c31530c34f4a48af0e632cae94313d594a0a022621ec398a520250c538f50f52ec50823d6f1322d43b93330c1eca999a2de2fcb70529ea2847f0539864945b9960fe0e63d95e19a2ec1bc7f0c323c2fc7b06f176c78caa5a2de658eb073176578ab0cc2bc619330b723d3b1d416a5f94309d494a4824a3faa6275af03d46f12a524bb2e625cab14e3343d4b70b28a6678b2a6616950c9e9732da33c669a12ce624a49af1824787a8b724a8a87584547f15629c8328623c99a6213a25c2d4bf1422d2478b794e22a6098611e2864495e1634d45753d1424b49994922a2a62d298a8211e3d8d3a021d6594999011ea448aea4232a454969652bac484b9863984c4770ca0e69e96d2763d48096f0fa086a18678a613a6184794e2825cd3332c690992864cc5f4a59731562fca1ade2a67a8cd15332c1124c95d2865782fcbb4941a515019cf508e2b44c8a50e632c9d1766183d8c329d2b05987d2bca88c8a565041f56f14e10c4188910e15e16a264b30fe504a88ee50c998b6a5a26626a4ccbf3d425c4a89d1526585f8873062d45d85d8ea29cc309d0fa2ac104a7077624b9837a561123993318658c908f52842929890111262cb18a72d63ac7a96e4ecd5))))))
(br 103
(k 7 19 0x578b297b0fa51d4f157069152a7b2a5787196e6150115627425cb516614a5d829d650de24c5588512a15e7187d0504b5232494e30a757c559732ca4bc5b8ce2ec2ecb33342bc598e319a9889297e14938c8c93549c504404a19250ba5ccbc96529e2cca99312bccb)
(br 147
(k 8 25 0x1861322d42d45b26a306525670e614a3d4b2a9e5ac5952f0b3af25aca0aa626a618309825f8a309e9491794b4a597e2dcaf858ca698531ebc8b71d22c6a1a320af5e4619964d4a989e9432d214a50cb6af66145387f2de7a8c32fe63c65af2186a9b462a658c5196926a63c5b92f27e1dcaf83d57b2927193b61c655412d61962bc1f4a99430e22245398b1021d4c498f15e7a840a920ea528408b130c74a9e1862bc9a9420812d49a9151d260a8e14d1d450d490f52845498526a504d507aa8e29a5793128215eb696b2ca4d43d55f0de54c5fd3f13559ccd05fa9e5fc8a8cb2865249d98f10e274b30bf09909938c4086f21c978b313a50425e9e8b530c30ca312f0c32fc730aa04caca3d4229412625399a2324bc3a861a921eab489e92a50438d6d0752dcaf0e92825948c9311ea204a5095196334b10af304ad)
(br 117
(k 7 23 0x4fce905925e7a8973024c45b8a7b4658c5fcb1aae67428e748bea629589596d1ac3b9864ac539b32ca2545489709768c358d99a655cc1b1616e3d42b88331e5fd732fc508438af10624c9a98204ccbf53c51a0215c498d310e5cc5391e0d66a8578f52cc66943)
(k 9 28 0x50d2b20209508b35461953156578958959862a4a996a4949aa62256405710a48a7aae5acaf1522acb996515ab398709915a418b70af0f233660cc294d2da29c4498f30e21c6aa56262808b70ad214a528e2ce1660ae56aca2dca38188599651e46a8690fe13aa78a730c4049513d2d4169405670c32b4928e22de548808d62f255c5b95133ea98bf84ea9ea18b4a627a8a493115e24ca08a696926a7a9531f4164254a389314f23c358b69864cc2a427a322cc568a7157494495153d47483d4c350c5347d18f0de959621060771066198b12e28d671634ec9987f0e32ec30c730b39ea4cc668a923c09d30cf52a6505010e30e358ca50e351c28c4c438cc312e5d8f50ad176478c12a61ea4c4d3029d2d2fa354809865a4ae8e351c0f47a9a91aa9e82cab1a0228ca68b2a92484a995d3354f0f51ac2d4146539ea2622c44799a38ccbae612b25c6442159337651c4497b16a1bca73662ce118ab09d5cc173334a72826dc3d8472be30c55ac619353cb9b4e186298a796755c4ac5d8e628e4985c45d8b48c353c6a89329c589a6186575530a71822c4a388f2f25046b1472dc5cc14a6195716a1743ea9e1769893f0b11861dcf503499a58ca08c34ac3354738c2ae71a765783a48093d13d58d572e615d1dc930ea404a08e333a14c339630e929c6995e20c1c69e91530c368539529884552b1575747d09894e1f4ab96729a29e9597127aa485aca50ce4f48a8ad14f2d5870c32dc2ae4f54f126454b99012140f22bd4f51c2920d247a9e1f4b88951634f52d0568184a5404c35942fea39572be52c8a9852fa14e51d4d16b544569330c315a2d5491011332e64b8b5a8e58c6ecaf1331bc2c64196a27a6145693a0e2698ca94ea785354711959c8a8fa15a53c58b3a079524a593f16e55c4c95332a5fc4054d22a989ea2ae14a54caf0de4ccbb2fd2f))))))
(br 80
(k 4 11 0x48d2329c979572764d49b95d2d64cc6a8d7)
(br 103
(k 7 23 0x1334647a95b2765152f13226c438cd1662ae48cb13bca18af0458af33631d194fc2325d96f18e4fc5ecaf4dc09d8a93bc6599f0a72bc63a4650d1909f53c3bc8726e2ec4e8d751c31c14aa39de27457a4e1273bc9d949484484484cd404b1939)
(br 119
(br 156
(k 0 0 0x0)
(br 150
(k 6 20 0x14e29cad29e3a43e8d72f22ac34a619761463c861b0a0fa5489997e1864c830cd335429c950bb3ac594c124e9781f4bb1264cd37)
(br 138
(k 8 27 0x15e15e5385d12a2663ac77156574304d50d72a41861f4bb24c05ab695a0ea5f8578c32425ac4b8a731e5884093727e5acae8a909d30c6095f1ae2b52516d2ba15e759321621a44713e2ecc32d6262999430bb35c5589b12e28c3885183897656851ade2d29b857a7e0d26986b92a2d24c85d3d4594286569ea55cb38970e635c5c4699791325649d26e17e156ab9593ac3d42ec931a435c890eb2542fca90d71a64d8a298215655c548a31a6514a095d12a305310bf0bf24cd54bc5982a4eb26625c52ca32dc13a62d2b15a174599651aa514850bf282564618ad86195a579351471d4a4832aac8579ea56b1a13e20c3a8ba1562bc690a3156408b31332d6594b38b313e30cb10af09930c589532866a9370af18616c538951522ccab8608d23d4d749c0f224a464b11653d4081464f525651422cb11d2568d487d1063a4b28d2214464d530c598929824dcb3830caf49d23)
(k 9 25 0xd73ad4f0eb29c29c7597614e69875986534514e90eb4945255f0cd0c362c2bcc115a0fa5f8e91ae9f82ecad0fa2be1aece986214698e92622fc60a6629235c2c4b9a8a534ad9311d25c54b0a895934c4acbc9594fc25d3b16e3ac3acd715b296a7835ceb30424c9d9761263343d4bf2763045b8eb1bb2ec24ca497317654c6a9715643d45252551c54430cf5614594adb4a1826147d13b3a451cb9af29987a93f4c49ea5e14f544b58eb2764fc4949fad24c4ac86b96552ca693d2f222d370af0618a94aca685b11e2b4b38b3182a48b112b1492e62b4588b316e22ca524a38d370d763cb2899860ae6ac854c8728e29c6b94b29aa28caa62ae8594a3a6656c3f86315a1cc618759062fe4b853946292608609aa2d6a9861a761aa6b854cad296564a69491ae3046186ba8a6685f9669389528aa39852f215e928a915615e6a8bfa662ba254a30c15942bc9b2e23026986085799a5689d9862cc294588fe31e5cc3c94e16e30c6690a2763ac5187f24e29c830b99331562a45ba8e3043d87f2ca7184dceb27e34c539312963a52b05b92a354958698538b728c813322a4b88b33d523))))
(k 9 31 0x15351c2428a822d87282a49ae48c60a4e544b19732ba2325d8a395e24e9e97127214e80854d2717e4c45993d2e64dca49412ba5c49c94715e9f8a99391aead88aa4a32a14669d3709b8d30bf50d151066382fd153369287f17f1aa9f85d93e12526e8a93f1667a8aea4226e918b10aea328084645a98e619414ac19a2744c88b18254cd72a25744ecbb24a2bc809712724fd650aeafe1dc9e9531d22ccaf89896a34e9b9a30c7494588a38d71ec51921202504931274b454414e93a7e4ac51c8f09b88f2fe2c5871471564dc95a7e2946657b2425787f0b2a324dc658f50ee5fc9f27218e5d863a024b4e303ad371ea49c6b835c988b319658ca917e1690b335ceb2922fc48c9b0eb30c35cf50d74c4b50d725c2a8790af1ae57c5d8bf28a3d4658c30c32643c88524aa886a8c313229c9d2d61fd2b0af24e568c10c74fc58a2a4f55705fafe5cc5d89f2720564695245fa2a24e3b9ae48cb293b1264fc968e306ad655fcb99592025acad9632be59c6992d2a25ecae97115a4fca38bb2568c86ba4a10a478a34cc2765797d514515513325044ed5d2d65ec55d711366145a5372b251cb185fb161452bd8f454bc84a97128a5ac9997929a504ac8cd3d49c858c5d89daba2fd152fe5e4b58f52824ccd712b48451cb727a2e2495490d75944850125a23d2f07a8e9464a488c92f18620c5393f14650ca38fa202bc89ba62232b98b70f523c998b3133246938aeaca13327e54c14644a561c42dc5188f0ba4c449cd52a46555d2028c8449013342bcc109f49429293a5e2564c8952e66b8544d727a5949a9252965749c88f1664cca38b715d4dd3b1234b4ab8e313a32d4f))))))))
(br 154
(br 106
(br 133
(k 9 27 0x1864ac4d89394e2565f92d127524b88c60bf2942fcf50910a74ad27059a4e8789b9d65c431c878bf1226190e17e08b49c871d65c4cc8c31ea3c891887a4e4855905121e9785f8a70ee2c663881a4e1f440d510c3514372aca6e14f4aca515950c34e979370de51cc188727e53c938a74c40a730d3d14225c28d2b20c4c430d2f162515011474b429ceb12f24e7a9322d481a361e4c31522c4911265445092d1d62dca282dc673d44bd710f548c598664bf20c2249197650c478c713d48431ca494517e808124c314f49c988f51529584c93d0935641669594a584565371452a45cca7a621226589391287a9a12717e959bd149514478a9073186c497115753c30d4330259428452c5293325e2fd49053a9631c698c126ea28359125fc30a020a78bb294b08b128680a0617675858a5a1762fc249911422cc688590a12dc2fc990bb53c295011556a42a49118e14e264890aaad29b87914f1862dc4193716312a52cb48d12fc598548730f222497a364b5490c725e959ea48517)
(br 139
(br 128
(k 9 26 0x7d14b524359451561ae978bb0e22062bcc13322923c8a79ea1ea448b30994fc5c50f0b34ec2bc5089b1662dd3914f1761a2538ab24430c578908a726e48c28a9e1867a8d71564ec1e43996e2245d8b327e5281e4b71b12ec29c890412b64e871089344a085d8af0f229c7d3321767a8a785787912e26d392445949c85b1425984e8af03930c9f89b11e0aa508090421445243112a22cb88970f22cc3894a25653c6b8891a216c81830cb33d4609324682ad0308b14e2cc294971a6304304a116224499061932a09212c25142c65f8a707210335c478872244b8c716329e508275332dc16e7aaae2cc186508921862745b8b3344594d30c328a6085cd634554905da9230c999571661124c8b125634ca793f4ec1a42ec911821a830c6b0b394a5f8f50a52cc9d9a1182224c88b12423c89d94f17e50c958a713221c878970f226c9f8b313b2dc508d11a608b58ccc93f1a66392262c69999322514d092b282624ae9652865344385b2aa0d6508b314e3445d9869cafe09b1ae2dc9da922928a8a72565742bc53cbf14e4c8525032de45497055a06a284b8af2cc162818bb22a2cc958a395ecc840d6328a5cc588284550d6578a71662c8688a51321245989b12e29cc315729e919210af28e2ec52a1e06b206a49150bf1eaab889162574879211e429c3f82cd2b2f65d853a465548194f4e430c264a70af2cc4a8b11822dc5f88934c176ab8bf25e1ae479030bb43c9da963b82c6529031a27444c95d28a284e08a2852a06c2868aca186c4a72312a084485f4c30d76f539166514ce99114f6144e4a2b56122699652ead48528b31e43e861ae23d461)
(k 9 32 0x3d4b126e4ec5a8d716630c46ad23443894f1220608b12ecaa8ef39267cd489131262c3bca1a7649ca28b48bb34c2c52b1696643d47f29e34a8e13426ea48a4a063bc2c42c4a50d72dc6893f3d429ca48f52843ac43cbb1423d53b0a3a56cc89b24e4487a83984dd0316646cd70f51bc1bceb25e43cbb0bb2bc594c315b50c4b4ef2420398e27a8ef25662c578b194243d690b3a92bb8478f529e2cc57a7617650cb112b49c9d0a512d1624acbfab65cc418a10bb0b72c41c85d8da134468419a22064e83d8b15cc399ea48c4dcad8b38b12b631cf528a53d430b12cc9389b2a434c790592863126197b1562d2688a918231c5a8710c72244b5372064c82454921e49c9694b4e44ac17e25caa9391a27782445f9de284c31634ac2e8950f21bc2d47b1560f259829c52ac64eca296e28e60a921ea3444a92d272e4895b6a09d4ada10449ea4c90f1521ae0fe468c316e43c524bf11e2ccaa93b1d64b4bb1432c40de958c299829c55d6130a52c224399915a52b2ca5041812d4ef0b73ac4d97711625c938492d4578504ef245a90b216e9b88f11a4cc3c89597e34c598c70912a4a2849c6930435c7597616e304a28d1176618578b51229da920b1afe4ac2bd455246753b342484a09bd50c01a4891a677b52304a18bb152a4b321274ac9d8a911e594cc9bd122604a094326515))
(br 135
(k 9 36 0x2963496f36a704d88870a2684dc8b58b5564a68b493259cc0927322614aa9992c240ca99232365c43c8892ca4cc0a39324e94b29a284ae8618d724d711762cc2a92324e27e2669789516748c4ec81a4e1871c4cb13312435c9795715e24ca90bb266aeab20a92ed31043952d1850838a2a4bc81981176b4849c9895710e68c9d2661fc508cb22a6885f96215924e4e9331426c49d95529a55cc09470c25742a4bb2ea5c54f1692253d08aa7a2d2548579152ec4895914a22a588b52c253d3702ec5fb4661c6b95d29a1444a9714f44888916a1e4a79331622941a43b87d26624422a98b32644508b114a4ca5612b1474ecaf09d49cb788914a2c26b85796a132b894d09887f264c3060d2b2768a97161cac9552ca53d89024c0e29895e8a95926e61c6b95d2ca604a2903142554991594cca794717628a4484914a16a3129d962a88274a894510e95a7213126432c55d3b33a2549f99f09d9ae99861ace21c4555d0c35545896b15d19698ab21ae585890d14dc48ca509917e1c4cb96726e5dc3b84e9661e44a8a32c631c608578c75ac2b8b11763446583e8d12c2489334ac0af32c418a52562852318e62c218bb14d4e4a393317e4dcaa8d753c35cae9120508b330c4990329651cb288f1969c93712b5ac3b87d1127049999d1ae53c988d151501)
(br 156
(k 5 26 0x1ea5841c92232c5588d18e20250a42266aaa0649c4a8b51a2264b288914e2c4a892d2924ac9f8ef)
(br 99
(k 5 24 0x919472b24bca296326235c7a88b1865549092d12a206a096b29e4fc938a51822843c901)
(k 9 36 0x1522d29393f1124bcb29332a2664a48326a49570b5a4e4f4a5ac62ae9b97f2e61224995f3bc9d93f2862ecb8857d570b513a5f4a889f0ee28c4b8af11a1864c8b11a6304ef0b14bc49cbf0eb186b99bd0915145c4618996644dd3b4ac4ac2bca89711266895d2ca4eca394327e4bc790524ef18c5593b4cc35c1a5272a42dc77a4632d1505a9ae27e29c5b9ae34c60813a508771a4c30d72bc35cb32062aec086b99628e55d2b07a8d2448539d617e49a7a2c4af93b04eca3afe37260d2b4f44ed8b16259d275a42c614e978b31262fc4595328e3acc09a313249c264c34f4b5b320bf1821545b8b50d2b48b3962256688913bc51c3bc51cf5262b48a90fa29448a8624e35c27a6b95224c2629e97e3bc9f99d2bea089fb1235214e988bf25e3bcaf824c691962c49395f5a42247d13d604618b38af2e64c8b48af122a19650d74ed151471ea3524bca91662fc40c7a91230c9d8a3b1257cbb0a507a97e4fc9786b95e27a758b129a57c35c5ba762768a8b18a349c35ca5282b4850b121ae988af98928e4bc5f9229b8a382a4b193b15e68ca08c35a4989ae4bc488931312fc2bd891de6652114107f62414a959470ef4f49b9322625faa217e2864c8f235230c758f54cc1ae09d26e6b947116b18c39de0ab29d270693453d13d2825d8538fa1763441a63494e7a8344af4ec5289babe28e3d4758d114a1f45a9432be3f89384dcb58af6a4d716330695869a8e2ec3f83b97e24eaf857a768a84f52713d1ea3493b1761e4c30bf0f22ec22c512e2a88528bf2fa59cc089117630c559470fe9984aca895758cbf9471425545d8c32764cc930eb24e544af89394e97859c244ef0a935c9b9731832fd151a3152d292f2fa534aa8a14c54946c0bf8a75249e9232be4ed1516234435d3333a93877a5e32c499212862ec9694f13f3d4b89551214dd59008b2754f35cc98ab2a212465895132304ab93f56501))))))
(br 88
(br 116
(k 9 34 0x58c5444ed0d2e25049c88f14e4bc2d94f1a64aca19d1294968cb12727a8188d86085fa6e8b92f27a0fa9388d9962b6d285d89113e53c9c99e5786792d3a222e1dc348a112628e5f94a32c49d031822edbb11715e4d8b889b90d25eca8678771264ac818bf2945d93d2a2a68868af2863046593d10d3bca8ab211729499881a7a2ed23033d6314f5cc58cb72de4fc558972824e469867a8652c498832562fd1724619e488a71422ec6592d2668084d9272c224e50c48ab234ca889317624e6599d2ca8a8679271761346089329e4ac5f92d1965985f91551407540c5a93714625c599ab2aa16a2a4a2883146504999961cc5b8c12d2285272561f4ce9172e223c49a169c8a514223c598cb2be52cac99d1065cc8a96516e264a09512e259caa855c81a4e9e82fd272d2544b893f46c5d94320211b49d250af4ac1262e6459572062c6ad85f16e5f85f8a62342bd6714226c34c4057315e2ae5f8aeb3621ab196110357c0f5412aa3069c8aba964fd4f0bf2cc23457a8628e96858ca1ac230817c3bac6958564315a42bc9691516e29ca09592065a52714f495170166ab88b2b68088327e494a192b45c4f4a7a4e23d2312f0af49d4512b29e9d8ab9270a392758c3053b15e8b84cd1767447824c57a2ed28514934bc24e86a9a1765089396622e455233bcc312b0b51867789f25a29c6089b0579631068d97e236868b329e4e4ac94d0c149c4ed2327e186819011272dc4ac1f4ef14e23ca792d24e5a45a93711226c818a39828b8698bf42ceb)
(br 156
(k 8 29 0x28e87887a660a74cca094d20699989322334aa96f53cb495710d27677853ace93855c99a1e5cd2b1a621e30d510ef58c3225bc5ba4e2cd5b0a521e32c7799e1de2b681ab23069f899aca282968b19672aa3bd2f12b12b27623cc312b1dc458d32c629c5b94727e33c9695940440ceb06592b1421dc7196314e4bc9995b4052328614f40492a422ce19a50d3b1365dc5984ec61a1a6745297729a574b2a6624ac189297e09da1ab0a8a5643329992349c5754f10d05ccef29e8695d2d25953b5bc1de3b96f29664cae9911265cd2b14f0c8a767793f2ca554539d60cf434c899d2d2286928778ee49caa89b2462fc9595e0a712e29e514af27620cc311218634ca6a5614e5b83b9332fc36255d6130a0bb1a44514252825d9d2cc30c538d32c62245f94559430caa8b311e5144589515e50cb28bf14a4d8a283ba7667a0219e968618bf2ca5cca389b2665a47592740d17)
(br 172
(br 128
(k 9 38 0x4985f91e2fe58cad91e4cca59ab0f62344a8bb0fa8b92f21a8193d10f48c4f82fc5fcb395e6193d1165384990615e56c6705798640ca593314a4f5430a7a1e484e30979172aaa79652b638ca193617e5553705fa2e17ead88bace50ca9a8a01dc9b21e6196714f4dcb988345c3795327a57c7189f4ec2bc45cbf4541864b89e97e29c719232cc26e5f84e92127656ca296f15658c53c4b976554998832861f45989b09d19c61c4d91a52c2fca70a190330c23cbf13657a2e17e719ea21e5187a8579860ee234ad9450af254528992e626c998b345c4cce322a29c5f96e08191e4dd2f13620caa8b321a454eb06194e16e9b95b1060eea79152a64f44f8bf08340c518b31d669829e4788bafe594bf16e264b3943356234a993d1c615e879152463ac9da7e0af23c0f28b86a11e87915166104a286d14f25430c8310342c01aa2e555370d628ca192f2bc7d03ea1e7189f1152fc759820c5a464cc9ea1e674868b30b256caa9431461c6b3903216504a28f514e484cb14f04a9ea52cb387d11e40c48ca71762fc5985b45c5184a92215e26c77091a9e6589da1a1b41f45194a2467182645fa8a87814a8187721e52c369972c617c3ea2e244659212462ed0b13b454cf)
(k 9 29 0x176276434cf45c348ab92632c42c34e53d172ae9b99127e4bcf50d49ea4f89b9d60bf296644ae886aae5d93f13eb289b80529199ea7a0626ecd8978579de32c9f8cf216a889b8bb38c9984f8c483354f296bf8c32b64ec8b8eb12e3bc578e3434c8a4e0cf40cb08d313f59cd78b31d64ec71832d6749c77a7a1221173d4bb2ca66c2ed0d1c64f54312e4cc6797f0aa2cc5f87715652c5d96303b89e5fca089d99e59c1c93a27e5482fc751d62fe6193219e5b83e8a72fe1cc9b94f12e1ec4794327e504cc83ab222cccd3d4488999261de9385f89f2be53c7796525e33d0d0538d29e81ea9f8d31865cc5f88f1de8b95e27642ce355458485815b6450d3b2938552e62c27aaaa2d6cd8adae213e9182c293a16618b0aca54430ce32822b6818b08594cc45d4f4b44dc35657c9797626cc18d317e764ca94f2de5fc419270730be5845488d2762cc5294313620c369270a733449c9133d170bb38c4cc9f216908ad94b26648c759672762cca18bb27e21a24e6a4af2461e44189393e2ae759de18665a2a1864ecb39730b34dca894525e25e8199d22e1768689e93b2d64cc4c87d1665942c9732ce45c4ba2a0d2778e313b26657c6792333a4bcae89921a206d491710d5145d8529c61c6778ee14a22a6192627a4544b86f24e33c4d88696a38ca68a7b3a32a3e92f093ac62fc48871a5e33c8aace186aa8a790327662cb9945176545371275acae9172bc60c978e32ba30c479232662641dc555272ba11e998b31369e85bce329e8699a1de2ba53d2324e1868689314f5544f50310d32c555176450f))
(br 180
(br 52
(k 8 31 0x12715e7194b30e2acb98832ba57cb88ef1550fa2de579761765289ea56504a98d309da7a61830cf52769fa3624e2846189f17f4fc529632e659cc28ef51c4d895a5e24e668b9860d255544b8a125659cb78668b89869e833a361864acb7aa6186a3893a765745da1e07aa7a8da8651418325e9e97e27c5d92b24e7595b15714b2aaa38d315e4fcb09250bf16328e5ccd998333e77a8626e8d8a3a0609b91ea383d55723652cef1a64949fa76276b78b194e13711eaa9d626c4ec56c9d8bf2ba5d91b4ac55458469a7617c4ed431861fc5fb025dc58c2c6306a39764fc6083d9a69b9432e2a2881a1e25693a2e12b1d65d8cb10f4ec256c598615e45d4316749d1512b2c6196a2832d455cc58c49d572e2aa88f0c324e4bcd389b4f41869ea062067589b88d97e2069388ba5630cf50bb27e55c669150bf46c7592b50d0b)
(br 84
(k 7 21 0x21e9ba4e64442d552b62eca39730af13e2ec979472b642ce3092b024540628ba76958209260bf4ac8a9653ac1c69d91550c4ac5aa7a06238d4515528e2ec8194313a1768b871a4a2dc9e89385da2e644951174ac40c8b91a7a88d89324a56c45a7638c3795b17e33c9294114e579030ad97e7a8af87aa2e2dc678a54844d887a7a21e8a82fcf542c27a5bcad94711b38caf1ea0c68587a96619e42d0349c2565f92722e24ceb58424c6d)
(k 9 32 0x2e95530cc587312a4ecad94121633c5ad2707559c38cb7146334598b2644f51420a745d2b1634bc4fc959273ac5549589b30a12c508b519e04ba2eaa8b52ce50c832a27783bc9396712e1dc5b9170ba2d4b2a363345095b49420d030f527c24a66892a4e4eca3a1e0f545c2bd0f5140cd554088af1d419eaa8d32ae504538eb1de4bc498a124e2c92b12b6145a87a91749428c9f14740c4949393b43c45cc2a8a9b849cbf1de4ec9792b12743c928b512a2853d0a29175ccab90f32a26cb293b45445c7796f2a626e46ca530a4bc12762cb394317e5295513e9288793654428e26e5d8752ee16cd092745c494e3196644dd9a533426ea38ef48424e51c978bf2bc4189f336242b19511de6459511714e2fc7798b1c650d2b0315142c249c9098516e154af4545cd0b02bca3ac619aa285f0e65dd1713e26c71845a1e11e8589096e32c42d2713b2a29282ed3b24a8d9422c622a9b91b17e6949092721615ea190319a75850a7a11728a9b8c12ce32c4dccf10627c5f89b066a867782fd0b4ac4ad912ca2c28a94110f22a9e89582aa1e9284b8a3206534908e312b42c4186789727c42ca128e9385052711e50c4f4ef13745cc889d99e20c87a3622e33c1f53b2a6276a395d27a2c65a87190b50d5509307d3bc4f88f24e2fc46d3d21640ceb60458c50c9f92526e818ef08f12619e2761ecef2ecc88bfb522c63b8a3aaa2b640ca708f06c33d250734ac4d83aa1632640d6f0754fc40ceb147176494b705d99e41a2e544286544a99990de4acbb27a42cb58e31062645393f0a349d1b12712540c9f3d489)))
(br 196
(br 68
(k 9 24 0x14755428e75a1a6ecb78e32162362368699a19e528b1a062365d5251962aa9382762d88dac6929570e340ca296f2b6d293e71a06b1a4ea3941071a1eaa945141336918abade24e1e83aab68688790326c56ceb12745424eb1871a1e9582ec608bf19e5556312b26d170cd0ee24d0b095ac642cb28cd19e694910b78ef4ec38d272162765088da5667430687a9e56c58d232060d329e6ec489552ceae9992168b887a8a24e8a85d9d69bac221a0cb03d2bd3b43c5f89da8a1de46c990af2364ed9513713746cb71632ac62c8695528259cad94f33c46cb290f4bc56c8da061d685877897a3640ccd10f20633c8da4aa888686682994a24e0c151d3b14f38c43d5119ac089dae621a81ac212b14a30581132574499732ae2d50b046c1dc958ef29e2953b196c09035847195b216228550a15154d14f2ba4948d93b1474bc4dc9794f554a98a31d609142d2711720c46ce313e0bb35238c92b025752310b32c5bca395140c2ec77a567a8ab84da5615d136679611265d4608a789b8abb02918532e619e878609265794b45c45ca71614fc22c33c7d282658879c61ea45c5da062069784d86b2b642c539a629e5ac4790d2565289ba2a25e7581d5172fd010a7a0615e4048a89b19e1ea358832e6334928eb45c4dca79de22a978a5a3624a22ec58c3ac2615470ad99d45c8a92515646d4118b5f434c9d8bb22a46ce08eb5d485858d3749c45c578cb24e3348594219e0cb6058b38256c5a8cd53521)
(k 9 28 0x579230be0a44f9762cc5389b08207b3d4bf11733c5a8a51174b44052f0af45422e578f52464ed2b12f2562ccaa92d2762d4e302ecbf45d0b0a7a2e5548aa8222e2dc8a93b20648c3c8a711628c9f9913ac19c8592f13b2ec878cf46c32c32c678e314f43caa845d553d433eaaa8eb089b96e40d270c196549c5188f33a48c49d1714a20cb98292b640c5d8b312629e52c939ea2362ec2ed174ec5c5914944ec1f4235011c646c8a95e26ea08119615144ad2730430c7a85a8bf42c5b93b13b34c3d4cf0d345443c958a708f2bc4892d3d45784e8ee25e878910f51ac9f95325a5f8579820c345c7d0579ea245411661824a830d1713b0a51514f0fa244599a620675826caf27e4bcca8e313743c7591525a5b809d3728215ea783ea5e2549f9710da38c8791525a6786087d0692063acc34350113b5440ea0e62bc95857a026ec4b869a1622c691ea619372a22549394221e284488af16e3d4e094119e044938c15141226f57107aa2e2cc5f8e32aa4b49fa0227c45d2b11b65453d031014344ad451013ac6550f24a1145a92764428238c919270a626ca7b521235449f04256c1e8830f55c421e434a12d42d5913822443a99a4c8ce92f24642c8a8a51062024949b86d2fc598b519612562d2709b33d21))
(br 60
(k 7 22 0x49c9597eaf881a2e2167aac221e4f8590832e2908ca8f55342fc57a0213743d3b1273aca183d4bf2cc5b85109d83e95e38c909336a49695521646c9394333c0a16a48691721ecc8cf27649ca290122a114990758d249cc10f53342a891)
(br 84
(k 8 27 0x9385d93d12626c8599d2862361064ccbb13a53c9e831a16234f55842c82ec4789b0be5949994745c4aae224e2ecb30afa4e6585f90b40449c8da5e16e918b50b089eaaa9399e13346c3d4b73ac3ad1511708b91a478eb654a29272ce5549583e8f62429e89ea3624e22e2fe9b9251f44a93d0b2242809ea1b446c5d22a5f88191729c5185f82fd631d648ca793314e8b96e17e598b512617e242819231364048a94512738c8583196e6588a9171013d4990bb08ba6e49cb88b32dd3b0af236504979332b629c269032aa4f46584dd1b2069388d9c60af405450af45445c9b13d1368599ed488b8578cb49c5d8b51266745982364ad6122a0b625d7116e1bc4e85fa2e5785f9362d42fc8ba4e2e24cb5209b11b27a6593322e2fc2385914ad48b333c25648c6793316624c81ac292a1e11721e65451d27181534af2ca42c26e8b92740c2067595d266594c88cb21646d7122a24cc1)
(k 9 29 0x33c40c4ac809332b62cc41a2e6548d8bf274598e31464ac7791b117334334b795b33cae9eab88ab9012368681de58c58d3d16414ae22cc9ba1e0d20b27a9261ea4d96510d11b335510751ea5449e8cd21a2d44a86970409d2ba0ba40cce95328627430d231d4598d30a2808b56049f8ef25e4348d92215529e8b9371172bc4f455c808951c651c99ae2678999de29e87861aa20679512aa064148b321626c9992b5c54f4345544f4f546c4ac4acf50594f49b95d0af53c5a891a066144ac4512643ccd6a42365790b13656ca783aa2e48c809033ac29e3a89d29a2cc8590d23624c2ba8092b1011f49991b09d1de4fc41986254f50f51144ad5164415d1d68d877a1aa8869266694a68931232d44ad0b15143c46d9112a3d48b9121535cc4347595313e064b294326e404af45493819c5f49113e0ee3ac8320229c5911e22e3e857a4e48c148b310100cd4327a5559326e3bc938939c62c86912327c11a8b8692462bcae89f1de4597d10111a5b842c8097e2e84505d33448d2b3d4304959172a25946789b18624466a1a22e21a95886a361c6938a99d60ba3588f0b51644689f0da1ea3e901224434938f525456c8693d2ca49d1550421a758a09ea30c93a5a1470a325c42c770fe2344f4859ea23c4349f1a629c0ea5790f13e3e8b30b52dc96ae24dc25c6d07521e42d5112a49ca1))))))))
(br 76
(br 133
(br 122
(k 8 27 0x22e244a395d146062594a929e15d28a26cad94b1d650cbf4bc645892665044f822e5f8e35a4518910914dc5294f3129388914213a106548a31662ce4dca193d13e489a216e53c5986897e29445d4327a4cc5189f30c56ca196736a27c9ba5a16e19ea0a461d620c345555642dc6881bd693328d8a516951cb188325a56c599a60d114a504bf29e49cc483e99eaa9472d230c479431274dc9d29a514ae84d14228c6992309f09d1d41065f9525b858d2319eda84e96613eac8614c459c4c429d2728e0ea8b96e2628d85912238c3e94314266845ca52aa38c4d93d13e4dca295d1224fc508d1146146678a926650c45cb32624b50106192f45d2b)
(k 9 36 0x50803f4ad634bcb789e853a562d4a12b263825d1753c2de95a620cd2d44793f03ca6e334b72b287880848ca5199334c719c3351b10f22c1d453c4aca52364543287f27e6193d2b222e669a611b1426688f1166888d99e18e5189d10124430cb306986991e26c5198622c3f87327e5948d93712e45c668870fa514c117e21e1bc31c1f834cc313a9788f28621e9b8a75cca590d26621eab93f0a72d24345aa2e28c2d2625631a2274a99331462d49eaca1c62fca292b1466082d531286434c08b294e514abab216326243c4d98631c4787d112344a28a345422c5188f26e4aca29d218621e8a92b2cc2444b957166262b98a746c930b194f5648b8c721e304ad9472562362ca0769e9420862dc4599a142598d113ab48e90754c43459d19e2fd2708ba6e404a38a724e4c4a18bf3ac13630468917122b99651d65482aa9393324655c8b93f16634c638c1564b889502c9712745295b0e26044d8ea1845083ad0d54451d0115533c958958615144dca928696807c6394e4fc9999f2de4bcb8973152404294ada2e43c45cc10c121e1828ba6e07f18e4d96a22e74853d274344186692727e68ca295b21a21c9b89728253c539c622e6984383b96a6788ba5a26e5ac9eaf65bc9f9772ea514a98a513d30c4d86b34227aad829ebf8674c497ac621e58cc08c11f47489ead22fed1858d5961c5556511209d5550d14f38c19c53a6e93864cb5a62a088f1594cc96831d0f54430d7113140411e808a945cbf11750c2c65f89ba4e38ca391746d03))
(br 135
(br 129
(k 8 27 0x26249c2d4668ae95e26254d252e25145954f26624e5944da7271892892a666b824e9896b09e1f4bf30e24e33cc394b2e64dd0d0bf35c4f4c111e4ccb88998a5494448869554e433c9c97111e4893b2741c64ccaa97326e224c088b1365a46088d2724f43da4a2549d9451462bd5102fc4993a4b8370ce5dc438c70b535c5089b30c4c4b593930e23c6193329ea391718655c53cbf45ca695d0c223460857aaa54cca85fa8a24453c4eab22b230d3b2a214a9c90d0bf4c44f8cf27a4cc518e34042bd23)
(br 157
(k 7 24 0x4da4e13a30d3d24645c9589baa230d8912657cae95327a262b49650935c4a284bab28a8345311374f46913d22459461c4a9452ca2444d8c1454448d72e2644aaa1a11e45d471594cc9c94f14227a2566082952b2cc30c8f0469866b88b8d74dc624a903595e6888b99e18658d471234cc3125796513a2442ccc319e4f42dca945501093a7a344ef)
(br 87
(k 9 28 0x24a1a4d080d2ce194ac893a62b18d192f4344c5730d1404e30f62442a25a4c39952b2224b2901122b1871a1a8a88aae218e49d4f05c52538c4955724e33cb496726e404aaa8e24a4c4b89592aa53c80b02098a5e5446899530eb197b3064545494f2e2404598d74dd7354ccb97f2ee5a4b89a9202644575651de604d79832f62cc938d7262ac8668f625e48a7a2a25145a88913d2ae275692e62d230c638a909d5ac5a95d2a657d151510ae987624cb9772ea8a9c92ce4dc3b92712257d9d0e35c455ca88772ee244609812e261c6893727a57ca2a022a20bf2baab8b329a6853130613d274b496b5cca993724e24e8a889115305991810fe5449387b1361dc59880b3254c51a9e35c6649899a9585150124e9c8c988aaae8b826d3d033aae28452877302304564c738c2fe9896716e35861ac62b22b29ea4e157564cd1a127a664638b719a58c95b5219a25e9899e22456493a2a5142a29881fc8753c5652722e2945a8b718e3562752b09128ad08a2a2a2ca6689894533c92b121a2514638b722a49ca92729184f4d71422a44ac17e5a4e30ee1f49b8cf1ae234548b355c4a8c113d2dc624650cf1ed310d75944889593d5c433c1a5312a6c0871a8e2ca33ccd0d72251b)
(k 9 30 0x5a93133cb5852a4a3448b94529e26c4dccd25648c608c33061a55702d4c713e22c3988714618e5293928a12e598a88fa508510ce5644e8bf38c0c112b31c7512a1c6d491726e4e410cd7166508c3a8a1a2ac89d19e8083344bccf13a4e4ac92328a45c35d011dc6188b1acb51c623cc094f11a1a43d9651161ae4e87d13e26c958871463449187199a30c404c11fc17e599510be1cc438d113a22c5b8a30d231c608809862d89b8e30b64f45f89d1814048906194f2a65087199e275470d729e998aea2a2a42742f873146284a388718214a38c8d9690c1604779251466185292259452cd70b31829e8988a52a45151709593d0d22fcd728a998809454e426e52852aca6044bca91552cc77ab2086966594c34544c41666b93a25c274870e626c1ed8111628c6399e14a594cd1a9039a6219a5289b352718912b214218671a9622a2fc6689d1a44c45907192b55cbb89b1666045094726e494a5a7a2b2a98aca66322b88a92ca2249c96a498c08ef0d109745454d250b751ca698729e45c9c8ee17e4559d0e316a4488b19e4cd27))))
(br 139
(br 128
(k 9 28 0x3b85f8d740c55853caf24654854939312554959263d4514a19232964ccd10d12dc2b24e45589328620c4d90327eb2a760af1526789d9ae1dc5394b12e4cc29d03256d582064cd451ae2dc4392b13622cbf03597e54854a76bf856503266bf9330fa2448687314e564d59ae2bcb79152962069c88ab02266ab8d12764e82fcd11ec13a5f8594f53446b8b72765984e8c20d13d4a594325640c3e89114e26c2bc5999e4685488b2aa4aca78528962066787b165184c70af25e18131c5287d35c3d8970ee3d45993b2842bc9594f18e33c5f9a604795e3b853c35d031dc14e48c7721a2aead87f14f40c29c8683e2dcaf2941b55510352c4cc6249c8960fe5f89b166174a59a212e49853ca7256698b284b94230853caf22c23c4e46131c184a794b20620c5f8d59ae0970c27a8d717e2dc4721a24c9d88193b4e49d28603a0ea555030a758c35c2390d1dc3165f8e2122198490be1f49d8528f523c688870e626c5b8689a62064584b9660f234ca112b14a63afe0538d26049d0d61743c8390920b44885f09a122598711a61f44189b1161dc5091a6189b999075256a79431062fc0ee564af2666b89302bc7525e4fd89284558b309321c4e85797517e2745584b16e4485989329e30c2d08d26c5485fa8a184c1)
(k 9 30 0xb98ee3449594126e2ac548b717e11c3a414e435993aca18a94ccbf8aa8aaa82a78538c214e448a1ad22824cd4509590d29d270275270ab9862fd634cc63849a862bc9694f28a40d390934ec55c3e99d11e594a0824cc328a49ccca1a1d67485c5476f4a1859ca1ad21d581095a1a4dcc0a76027674a56d4ae2614914544ec1474b4c31665382953324cb48c71422bc5488196a304d70b50b4a8e50c594618792368699124a0a184a53c48a8e0e5410b2a8e30c4d0af27221ca18a51422369295b2fe624b48c8b42b88508c215e818ab16e5393b3340bf186b497116e2e29292b29e48cc894e184448b30bf664f5030d63454d48f509335c9c94f26eac88185cc96a5e24e7795d127624ab8aca062b2c88a536a4eca2ab6236c0886a8e17e7a8cd15e31c7485a8e6ad8ef21a4dcc08b30831ae52d4315b5bc52d2d0d746c3d5230b51ae81a821232b24e9220d70973d55b23640cc1977276bf8564f521a998c487a89335c999771223a46107508687335d4115b1ae9788312236ac88a909d6242444e9a213a77827569184998e95c45bca08a0a6640d390d70a52248186b8fa4ec7a8cd0b525e3a88a15b3d47797f14351c4187a9664347493918e344998a92341a2418af019aaa114c08bf13a294750399ea3347b18914a2cc9116a1223d456d4729e515370cd4943d41dcaf2ce26c478ab09d29c5f8b707b624a283d89d224c889994a6b8448ac83895e1645994516a1252bc5a99a6b86b8b30b22d4830af34433430922a086685790330e4ccd718e20c688b30b32448d09124a548294af276748528b518e2bc5f92733a344ac9454e565127454cf))
(br 156
(k 6 18 0x49d5738c6894514a60c498a12e64b4a388689294a4fc4992d1a656414a9392533c4cc9128a818a3a8610d40db5092a1aa896510d4047a92b)
(br 141
(br 180
(k 8 24 0x152aba4a5b8b32ba6b8834f43e93b1a614717e2cc9d3725942753d33c3d43d5470d268867a061ea50833cd49034f4448a12d41d47a92615e7586b98224e15e23cbb8b7316534b89431421ea29c518c11421fca687735d3d0751f44992f30c2bc2e66b99e54ca09031864ec4ed472ca3ad510a092733c33c59a6e2846196726220ca504e84ea621867aa7a958a68aa9060af60d2b050a62574bf93d4bc499730c140c2bd3f2e221a4f547057a4e25eaa87316620cd593f2e6689431313064f4a89732ca4bd371371064fd3b095aae5443d88d25e5c4518b316e5ccb293b10e7786193724e4acf50d133ce3068a562d455cc316e18621c832864dc2dd3b2ca33d15)
(k 9 34 0x10327467a7a2067187a90351cb99670cf17e5b92d09e9ae9b89696619e5a93b1a22e23d40af38c4a95355438d471422d455841a822dccd2862cc2949e89f96a54cbf01a4af16e3a8bf30424e578f51423aca18ef2240a12e6989c63d4b595110e54ca18891d651c7f0284cd11230d3d35c4c4d304f49894d0b3544929ae61435c4a87d16654d631c65789883d1c65285b057492aae2cc9790335caf9371dc4c435c892e623c778b530a38ca18bf1662a5551912ca2944f5a95c49699ecc83bc5f89ea8e59c9b98525ab189d10312e20ca18ab16654cc09852fa61c8692526e50d5735a49ca39651122e64c486a82678c325a1a45089e93a6b854ae219a7593b0e33d5b90cf0ea066aaa54cc0943665311ea5c44e8b30af3bce493b1d64982bc4f5271552e69889eaae4b435c969653024dc939911d4cf1d64ec4f4f50b51ea498d31863343089d1a248815e989712a51504c4609412bc548a11662fc504a895316a438bb94121a618a094a24e9b866ae251c488669ae2ae758d38e33d430d2d6644ea561ae1122fc5053733c34ceb1862a29d9270d74c4544b30b5898a825f4a69872ba594969711a2614cf5bc0ea6792612d35cef12720c49d2b12b3d430c8196b276186aa81d55555cbf88928e574b28688c319a434679255441429dae22aa7a9c61315043d5712445cc5d4911314ac2ea988d24fca388912b5c4ae9652768ab1218624c508cd1ea4ed330a513b33c619272624ac9e89397112730d150d726220c958b52a48192d127284e9))
(k 9 36 0x15d3ad1510e244698d10758ab9de9896528a344770c724ca78b3031cc14044aca2a2a2564f4912fe1dea3a6e25e508a50979263043ba5656ca194d28a5647489327a21c478bf2bc2fc9718e59c5294f166284c31234fc3bd3b1ea22a58c5fc9b856d154f49595e3ac7a8a129e31d27028453ca51861bc4394b28a20cad93f24e818d30c327c558d148c758528af1233ad570894ac3bc931663d4a70b198e6683ad152569989b9232dc11ea799e1334542c698854a8a49caf09f5944ac931234eca189ba02284528cd1ea53ca39c619e928b18af2e21ad2d1ae5542bcab94b2a25c4052a0213e688b555ca88c31de7188330e5ec459272c6276a5915146245232663a424e779422666b893a5a25e5c547067a4e9b82dd0113a3bc939d60a38eeab9731d631c6b8cf26e514a8875286b488a9260b51a12ca6789d49ca287198753c5586794f5fc608c32964ecb897312224a998a7aa229e809410495a149d3114f50c405230af25a25a529474dd030bf11528648cb48e912635cc714f4bc938a14ad0d))))))
(br 58
(br 116
(k 9 33 0x25e21a4bd031d613e14e8088094a26c559231d62dd21097a664fca397e1ae95851ceb27e4acb18512fe11e458d70a6638b70f620c31c9b25614e4b8770fa1fca10e21d6558891334ec25cbf2d28b835d1756417e81a6229e2fca48a349c49c6548195945c86943256524c31335942c66187111e148908a75d44053f0a392130cd310122ca50531843e85294626c558bb0ef20627c55a461764492220635c998bf54448c9f8ab1ae9e835cc72342941228b9ae4a88b99e1ae4f44587f1064ac9d8978529de1fc4988b1862424b848a7a23c229372be21cbb0932a25f8619d649c6983899e4c51b08906f2be1fc9b8892768d99612140c938450c21bcab81224044793f29cc39c936a1cc418eb24e4ac2b28092e61a2e09394a5644f9864d8a488b94249c9896e16e4584c4ac8eb26e22c5d94a498285b52ea244b89592a23e8699122364686199628c2dc9519e85915022cb18c72723ac4f97651c99a065943395125e05f92222c448a30fe5dcd71424ecaf8eb46c4bc229212b6434a194f11626c4f8eb17e544c327e0229331265d9310a74f47588746ca79de2664f5271272dcac8638931862fd170bb48c2066b92716e544a987b1866584d8618349de3392309746c518939172ce48c9b9161564183b94e0ce288595492dc1367598e1271dc4f95911635c9897e16435c939120fe6586591b262388388cb54461d3f0c722e9da2a17e5c49785d4aaa4e4bc9b9694f44985f8a21642fc610b745c25d65081a4e4acb98672ae4f8a317120628cab8933ac4f4938cb2564543e8eb14655c7108b9865286194217e4484c4bf2eca8a165a81de8a93f2be2249b92f2d64b4499ae2dc30c4cd9545c5d8aba9e2fc1dc9f1563ac45c8aa4624692830d1742c1865a8d708727cba89e92b0fa55d0b2aa1e49d88d12a4b4508b749cc1)
(br 156
(k 9 28 0x2948694a99a4e1c62bd2b17617eb98cb2ca5449da1e14a5388794f196554b78d133c4accd127276274ef12b24c19e38c518cb49d6307193330634467a4e4ac9d8cd6a4244a3a5a4fc33c2bd0f2ca544a7a5e28ea18186938a509d43ca8a1a50cae8939a2334b293356410f29469a9e114ae8d11162ac538b728e4fc679a92c656496a0205ba029d88919e38c669032b650c93a4612d49ceb1611c633ca194725e48c77a4227616330c5b92f1d6998a49432963345cdb50691a29d8eb29e8685faee1b558c4e83f8cd1a2938b1ae69584692f1765dc688a115e40c2ed3b0a753c8913325e678aa8a3a1ac48a192b11a554b884ed3330c4aca1aee62467b06266ac85f81a45ba9e58c5f9993221c41c94305fac653cce94315e1dd6113b5545fc52ab2256ae9862ac53ccf1891562dca7895345011612064cc26ca18b74ec59ccd08f3ac6782fd0126622475aaa49d6509d8cf1d652a4a8b817e624ae9692e234cd088914a908c728e404618a7a5e594a8a0659c658b712a3346893f1de4acf5)
(br 164
(br 52
(br 138
(k 8 24 0x12b126274a18d72d626c6987d0c30ee608831ae3bc7d0939825784907d19c4186b93e1264d8bb04988743c3bd5913e48827cc126650c6589b1a23d96a0c12d4e317142c43cc70d724e34426d0b2365b84d8d103d23c1884710634c6385785a9de2ecc106b2dc8090d45c15e4cc8592b0be304359863c8344cb1a62ec6b91718e4a830cd12164ccbd90d2ce49c3c89f0fa50c6b8831a631c5b8953ac22e2dc6ba4e2444e95616e1433449ba2e21a938e31a635c4a89399624e8587d18e5384e88f15e58cd49311565ac458cb13629c3c8950af1f48d0c71821366a4999ae5a4ba8d319624c5d87794e23c35c878688e349c49c872d22a6ba8938fa57855aca2764f86892216e16a50cd118e27c479d60af1f48d0ef1ae4cc5d8a71a62ac6589f16c32c950b542c89)
(br 128
(k 7 31 0x12b0af19619ca193b11e60cc32b22dc6b897a662c68588b14e2ac43cd715e5641885f0d61f44187913634ca192b15729c33852aca4cc2450d30c4a8891a221e29e619572ca608478c11a210c69a962ac2c6618832b235e4d8950c135c4498e09d11e618ab12a1ec448c115e5fa2e13a594a589126632cb88d33d453d2d12b29e4dc6b93b1562dc818a721a988eb)
(k 9 30 0x2ec939332b62944cc44a2e16cbb9373bcaf899a5e21ca79030d709117e3ad1b18e30c4697729e4bc68a8e42c6588b90349d650aaa163c8950cd0114892ec618ab1a249c2452f11731c4daca14e6585296e27c4a9ea2864bcbb89f2b642d2b0b0a3649ca105a9371ae184a70a52aa85852afe56cb8885ac6254468790c30c25084cc638c308a56dbb21658c3c8d710e2344a8ce19a65a1a17643442d3725657d0f04ed1b2bc6195913e1de998c0a16284c12622c637a9d9812ee564ab94f21e40c306b2a4e4bcad8438a14345c5332622ace309f25e24e38c46cbb1264cc978d7594468e4982114304b28f521c45d0f34a928878858ab10b60d272be25638d3b10b53c61c9995f6a457d2f1675647a887887ace6688798e23619cef03385117e8d93b2b224c7590324e27c608c325e53cd7049844a1ec0a4a10b16f35d631ea4cc5f89518e3069b95f2ee1ea9786b9d6564a791e9e92d04883c9864783093621a0f545c23d0d2624acc310e2eca708b94e3d8619a624e558e3049ca746c879962bc45c9989f21a5b87193319630c46d3121e228a383d45f9865386196e69c45d711314ac3d8939962564c50f0c32ec3acd342c17e8d8cb11e40c9790f2b645c69a4a0cb186148338cb4cc5d96a1f44cc22ea792f51c778770d726c53d2b08f2442dcab0c31c62ac4a87726e594488d716e5788d9a60fa878a783b83e8a68b93316e2367197630618693a165082666b8a129e5a50f15623c2ae4793b07b43c9b92f0bb3bc578f546c46d6b19b2dc92a7a1252d4d38872f61cc3bceb29e09298699a1e4dc4f90326218671871aca1962fc978bb11e50c75895ae28586b86b986ad85f877a3643d3d3049d)))
(br 72
(k 8 26 0x27aab8b185146c33d4b1b93d42849d26212b30cb294712635c458cf1650e6174558a11128ba0256c0a28d887a2e51cef112b193b2a61e4979590cf64cd78c32b63d4809572562364e84ea62c485d9d62029684e88d99e45d271652022369e84993a1de668a119613a9692b29e22e758b29ea14e93a663162761c94314e35c5188f26233c61827c391dc2bc2fc391e427c2103b9122889d046a764cc46d2b1ae6583b9171262bc2dab21124aa2a28e45c9b8cb18643c45d0109d4b429d5b0c349c45d3327a144308b283d9125a8c49428186186194a1125a9171a616a6885f9d61120fe658cf0fa25a979171d653806ca71961a88f18928443ca30988925d88b8bb2364ac519ea85881915216334b28cf5c43725283d96a32c5785a986254668a11d119a2747d2e21850d)
(br 48
(k 7 28 0x2e97e8b96530c778538bf2749d94a45429ca30c720c3ac8f0a733c142b896e3c88b028c792941092a276284d311a256668509822ac5d8b50438ee334168c30620fc2a88d13a50cb8821126284d105aa62288c49ae1ae49c8b8cf0426a44a8bf16e3045909325e45c9b92521a43c818cf21649c8088d1362ac539a9262294e88a1312176288fa0a52fc6b8cf14631c8b88d12a2ec5b8cd0b25c4f5)
(br 80
(k 7 29 0x13316a2dc538719865289d0b20499c63ca621316245b85918e5c50b0a54b460485a860c35c4969b940429e8093b2661fc688c116a35c2c8bb13a42c93a2e21e9e89e85919629c1cae235cb495319f1dc6392d26e3bc978b8a1656c71b62182a89cd1360d71644f92f25626c5a8c707232c2e8524c4c4821e6c58125632c5926656cde89b31250c52a4a3444948924e2a89d8d724e45c7d)
(br 28
(k 8 25 0x2163126e49293b43c40cc315e4cca527620c3b8528ba2ac5184e8c332d2725a21e42c8d0ba9123345510d12543d5127a404274a8866aca13aa99331ae15e7593b08a131274c30a5186858b28892342d53d46c11266a2e1a22945fae22ca618a52563bc4691715e2ac518c7176334448d7624e6895917644b48452025c4f508784e98613a9989b99633c2fcd11a63d4468af1e4638cd1ae2ac5d93d16a4055908696a2c8779312e24dc698cf18e2ec558d7092164689170aa8a8b19370a51ec1eccd20649c624a712727c8b9150421141d644a163d445d01186234989712b22747d)
(br 20
(k 7 24 0x618592e246c8a85d0f61fc299172fc638f232c5fc7f0aa0f41885911e35cb894e0f24a88b1a60f230c879712761dcd10229961342c8d32765c44a8d70ee3d4638d12dc11e29c778cf09a34c448951ea31c7928c22c68976112288ab0d714a17c439332861cc294511561fc4d90313a27c0c82d1864c4ac96a131144ac90325a3d4538c30b22485a8fa165224cd)
(k 9 35 0x49424e0a2d8b123125193a3125b9331b97242fc952a2734228274a30fe25c268f512a23643caf11e15e40c378951265344783d2fc2e8928a222ce4a6240430d1504948a9b1276988cf2d661d890124dc999963126384dcb522e0a2a994a6792b27a4042d4bb11742c8a8d30a56c419cbf0b529cd485a8f624a4f85a8322ea4a8cb0de1148909d0931ea23c5f93d20257858c791c63aca71a610425cb715615e248c497630c5a9a20b421605d912c493b26642d5126230c8094a49cb491527a1347a8d113a2a815ca88929170af15628c498a51445ac8b90319e554a7925392869432d44949f05a3927a86892a449010421769885283230c4eb020c495e28c790618a719e1bc6888f2753106235c638ab176154c084923417633cb518e56c2d50b0cb2fc16a674699032aaa887b1049390d22e1468a90112a29c6188d0322747d05bb024c45907a84e9a2554ad84511740443ce310b4b4998689d622c6c4a31a62668a8879830454048a8ad9de5947a9432a622a5195525a6187a89396e2bc8d10d31c795640894048a96562485845c44b129393307930c1682ca779372164793136211e255012aa4f4194b51a23ac96ab20aa1156249e883124288953626b85651725a3ac988952362fc998b524e0928a89321628c7d13a0aa9c622a9d94326e404b58a6a5e1011dd17065986858939d64b55925646c448b2494c1045c8913e2943588313623c658931ea7344690d0421e471b126c40883512a1f4e4933044a366892b0b24f4cd13b2867146988d1ae144c092b14e2023e95127a2665a887a4a4b44b4978bf43445c8687d15e29c6b8b517633c9e9653bc0b245c24c9d1c66247789f11a609651368a83c8c0a768d83c87d16e4b43b89b14e2fc63a162b21f48590121a4546aca53ac0cb2d43e8bf0ee6184e9d64945788d15629c4d9a90a2294551173441e4b299a3d571)))))))
(br 52
(br 172
(br 96
(k 7 33 0x3fa1e2ecd70e621cb595d2a638c32c81a6262cb28d10774bcb3865c9d53c9b95b28604ea626187d48c32d0b25a25ace89ba2e2762ba6ba0221e38c5d90119645cbf09f103274931173ac3acab09f33440c23d0f08a14c438ef0f61fc45887a4e67475853c6b87f2e655c779152351725a2025589f10f22e498d117e57835d3d1763aca18ef16e60c3e92d13756c688af1c634c559015540d479)
(k 9 31 0x1012bc2f89b30c7a89f1062541acc721a06a53886a4e22c6989393732c554cd1a913d2d4ad8a714a06597e594aba4e2d4b888f42c5586b88698649c5593345c4352d13d3bca180b632c288775849d0cb2d49b8d4a162ad2310b34c48c4dd172ec5842eca5196404ae84915e4a891865a166692226e1864795b1562d4244b092321634c2095b3625745b94a31c5d8e30a53d4a192719a26677a4227a1860d72d50f22e5d4b28d318e2dc4f5431c6255610820ee80a2a21e0d724425e819832768798632c30c87840c1dc9f2c64ea16674afa4e10b2d5150bf2ac2425f9d61965b85f92a2026386547b14e5d85f85aa2a31c5b90b05f922455271ea4584ec9117e3d4919de18623c4f8b72064ec4189394e71843cb522a31c478b72022555d4c43e859071852a0224c295530ee21e5f871a4e3bcc3030d01294869371de8b81f48793a50c7787f12624443d0b1a729e8b96b2ec12f4859517b45c53dab0a548c939434cc43885854d011ae6198e09730c830c717e4d88782990b21e49c4189b45c43c93a664048688718eb281f50114321a4c4a792327495099a4e65849cc3093a1e578bb26e1dc49a7a14a668808a1a6638cab16519aae845055a2e42c45cbf10e3ac71855a4e4f48784ea46434658c71362bc8b13d45448c2ae5784b99640caa96510e1de8a88aa7627699a1e35c4dd2113350c3bceb14f45c2468795324221ea79436744548789d12245caa8d74342429891725e434639150cb1dd0b2d4711171534bc3f94b2b64cc558a715538c45d0b0858d69385fb3a2169885a92622ea18859d627a7a88590f1c656cb48b724e868808fa22e77850d0116e1f49393119a3d471a42689174cc4387f39a6849889721e13a9e92124e20c4f89b1c62ac5390d1a622c434d10339222ed0b0d340414d150489a23c842cd12dc3448b90115e4a85b84999aae8688fa31c8d))
(br 60
(k 0 0 0x0)
(br 150
(k 0 0 0x0)
(br 72
(k 5 10 0x6ba06ad8b0a2a42cba95515617e8088a86b4ac338f5)
(br 180
(k 9 26 0xf545c25615e8184fac630cd72ca11728427cbb0c358c45cbf1954ac659ea4bd4708b8af2eceb097a2e4ac7aa4a22e26e7a95f13e4953b12b49c51d310eb2565dc9890343445c0fe8b8af2ec4f8a521a16ab293f33424e22e4356351c9d93113722e7593f1474bc4f9a22c656cca861a4a4c4c1125061a8e24ca18c10bf5951b0af3443f88f13e26258d2f0a3a369f8caab6718578958449ea38c32d3146c2ed170a527c4c493a1a1271c68d93f2e65a8988b530435c8b99a1273d5650d722e5c49589f19654cb293f24e9d88691b13a304eb081976adade1271c431c5d89b20654cb19862626092b30e254688890619c66684c4e32cab78d72ba45c9da1e2863044e89516a5095d26e5ac2286112a2ac5f8890a149c6084e9162d65a93f06b97e24c5c4c36a51b08788794250c5ab0257c9fa4a26c0bb0f6508b713e6b92718e7a88785386749c4d9a20b729c24c9d3ac43ccd0b520697a7a1860ee32c818f549c555170294f545c8f13f48445d43093942978b995718e32c818eb43409d1a68b8c75545a8cb18227c60cbb59430c95a1e21e23c9b9212fe50d3d0ca93f49c8b90f09f21e95849cb73d4870bb13e40c618872ba344538b71962d495826cb51863ac7a89d11e2dc978932429e90d07d1a62ec45917126448759825f8978aa93d2562fcf521a4857142c32c2d4af13a50c35cbb18e34c18e6bae626249898a7613e7184e8b743c22e6895f25e14e988b19ae23c5b8d313a7596511a30d15)
(k 8 26 0x6d03e88b1ae4844d8d140453b022d47791b24a2ec529152164344a92719a2b6454b286994e48c2852715615e9289b12738c478931429b8831a6064719532465549294f65443ca50ab9761c68da7614236895071a1e6689b8b5182334aa89b40c2ae939230e354ca793b2b6868608cd12731d0b0e49bd45c878e313e25ca98d32563444d8a721a42c8a92112a80ac212a2eceb063a424fcb38528cb48cad90b23643c8a8bb0eb4ac6895312a2349d92716a334e69255d42ecf5))))))
(br 44
(k 9 32 0x2bc4f5952fc719863ba2e5d8f52424cc38d0b0460861ac291961865182bc5fb2a1065d823126176998a605fa064354f1de4b49990f0278f511e5da2e186518cb6c44cd1505f89e23c8a8cb24e3ac148a322c9d08a0e32bc6b93321a45c53c998cf22e48c33cf521627c719761372744389728c8a8fa12419e45c33d0335c2a9330bb30c30d3d0bf42c27c519032ca42ce3067906668578989866585f8c33acb508b98622a4f8cb40409f53d57146404858bf1334544584925432c2a8af13e1f44388f25a3d4499011172347b1c492825c8b8651d68092d05224c6990d2864dc7790b1c633c379330c328c8f2744a8831161ec79093a624948a9232363bc959470af4b42585522e17c758771261ec6b87d11a254c08bb19a5384044a8cb14e20c5fab215eb292d1ae6042a84d0ee3d4b710f24255c8b8ef0ca2024847788095e6e426a9e4b48a94339a372d8ae20bf16a15724e5792f09e1e44188743c2bcbb11e2346987b16e15127ccd12e27a778eb1ea053274274af19a8b84e85d91e49833c478c345c8588d2622dc66a42ac88934430835c1a21f44b8e330c5f89f26e8789d9de1e424c951d613a8b89d9172dc22ca984f96a45c6895e1372752d564564cd304154a1)
(br 196
(k 9 33 0x878ef33c658931763ac8191b0d142c1226887d16a46c22e4ea162a25d9470cf35c545814dc2448d12d21a46c6b9471766e4c087d2542442acb514e40c8592d11a24875a4a15e2060d75851b25e17675853a4e206ad8a8a164492d18652848c23c2bc938a253c9188d13e21a85ac212a684a8aaa56cb28868724bcc891245ccd0d12162ec2bd551221de929ea0bf46c4343b89da1e3d44697645c85a560d114a40cae88d3526745a852b425f4a697522446d2513a42d21052a4640c9591721a206484485172bc878a9a7635c6588d40448c8784d242685310b587224e5a8cb2b65949d8b39ea4bc9086f0a522c8795d32210d2ec9090f4941049d8d715e1f497925236aa85292a0aa3d4d10c096a19a7a96111e1f48692b45c40c8d5a428e12229d172364348790b0af5442ec930f507a3e81c83e9465588ba0211734c4d8d72dc2d27a95134435cb504f9760ba7795b2064941551716e15c5aa7601265829ccb16e9391230c9889d042508117404c895e5842095521628c558950a204849142084334391862d47789d0fa4c4ac98216314f43c2a91b07b0ae27d0313621e688584b533422886a5e0d149d0b0b0a8e908b49ea0aa3345b92523443d010a519a4a9120844e84a8d11ea295590668552248087d2b2608c30caa1e13460a6271822c871c658c498332164bcb49652d47595b104654390923bc0c8910916446050111a2546188f090961244608c308268880b52009304908aa0675516048b9012c229cba96511a44a1a2749895945430971)
(br 212
(k 7 30 0x242988af22a5449d8f524645c778d30bf4dc0d6809a213aa78119462062bd0d09d2463448b87b25430c830a515e26c4196e10349ccb115126336818d324632c518ef19e15e5b91e1a22bc8b8818cb104778cf09a4688b903146638654b8a4645c489a13342164e8cf16e4ec5181bd171d6579330f530c45cef18e2ca66aaa3c91b0c21c45a8a1)
(br 104
(k 6 27 0x24e678b718650cad8ef0b745c418eb26633445ca717e24c469210cb2ca3ad0b0af2422fcf556412aac9820843b8bb1562d450849)
(br 48
(k 0 0 0x0)
(br 96
(k 6 26 0xac95e28c778eb28e4ac328710ee20c4591a1c6404858872546b8cd09527c998bf176604559251422745a87d)
(br 74
(k 6 24 0x478a52fc5187b16e15e6984f99617e879151e4564490538f2404c70a722c404d085112223c6b8217344b42751730232db10cb1141e55d0818f24349e8d728e4ac8d89121e45ccd12716e998ab1761f4388a1)
(br 204
(k 9 37 0x8b90117e0f65288321e54c4f88f0878871d656ca18a7a2e808ef1174549382bc3555432c910988cb32255c9d20245ca1a166184d88f21e378aa89f4cc4585f885986404d309b0ef2165388328c2fc7188b14e19cc702bc8a8cf23d231d64dc8688b22e29c8584ea5a4cc7796e3c898aba1349287d16a2840b1976528a11ea675b92aa45cad8eb2aa2847790f24649cb2893ab63d9531ea112a883da4ad084490f16a4f8e32664f414a4493d4848a893a1611449c9d09d53cec8684a74c413a98922157106306328c74c41891733a5943595109a50c58caa8cb3d45949130c21e48cc326621aaa8c70de2ac5d92b1ae45c9287d16a28591077a9e5448aae20292fd010a21c84ac2894a2441a87d334284929d9322434ce9c13022dc2896126222e4e90104e94d4c4a78a713e45ce699133a22ca195b30c13a1ac7a8f2494190af322b88274c32448d03c97e49c26d0f0c345c999250de15e2fc531162444c4cb033ab2a1829cc328c43c489de1964684549d34c1012bc791961bc2292533c50c9886731c2fd0d01215e2885d06199629c4194709a1dc7a9552dc6b87d1563345a8a110429471)
(k 9 41 0x24432c32ca720650c8b8f521a4dc26c8b99e24e998ef1a613e30c909151de43c2626194326e4b4868d30961cc4d8d63d44986190f2bca786196e16e379172fc9d08791aae8538c326e21e8094322e3bc7183119e4ec434d31263340ce808bf2bc458b729422e528a719a4184548090b29c5b94612213a57821e9195b2424ec8593325a2447a90312f27c40ca722e1ea77857a864e98633c5188b23c294334b392d1d649ca7286554518cb10623c5f98e3c9250fa1c45a8a111529e6c42995b1c6544b18274bf43cae84d1ea2622bc998f50ef0e34c4a1986455610af12f2fd011120cf564d308a986518539252ec1125747a87f28635c9694f6e4ce8412024c461917246638ab16535a5a84791a21e5084c49d18648c639b527a1862fd012fe51c468d7256454558bb0fa4948d8b521e285a505397e294bf84f95e2343e8ca9372ba489a524a6d49e8c73922aca38d71762d450898a029088692529e56c8a93d2aa674209312022444eba21155648681462bc9d95d33a9890d19eaca1e2aa9985fa020f26391711a4943e92b1ae724558bb16a285911251c42445a99a2ee434759123d99510d4bca989f11a54496897a5649cce9252420f6103434ab93b1ea5d92d24e286908210a727ca892533a52849cc593b225b932216a38845cb524a6443888d33c2d4869c630c9e9331174044888b9210e22d4cd1de7649189d1251868791517f21e405311911c60cc388b528e5844f99d2424f44695526230c4889d22a4cdc96841ec5189d21a334a89155c445c510e42bc1ec5842ec7b3224945a53b33a3d48594a114968771962ac61872144c092101208429d311592349e89122a40449)))))))))))))
(br 82
(br 128
(br 139
(k 9 26 0x10f0c314e639331562fc19cbb0520be59c5d1711864b857a760ba458b894218e478a089715e5b81dc8918640c478f52742bc6190d29e284298ab1ae2fcd493b2fa23cc083d97648843c3d08e16c4d8830be0ee58c5d05d455174bf0999763388f0f551c2fc790a2a165b82fc7916e2ec970c716e17625c7b11e42c5948b2840e65b91a16e9d84b84792222c418488ce23458c77035ac66b82a8912ec2343b95e11e9d84588a17e7a8868471ea50c958a711a1049d89b0fa4e986348be8638a189d27e5385d9ae1ae5f8b596e348a1a82282818878894ec23c5ba9e1a46190305a104048295f4e087929234a50d651664886b9772822c25f8b3122288b0b221655149d8d717640ca499d0bb2246394f27e6ac3905153435c5fcc721a2ac0726b97659c0a4b30bb1442bc9f8792fc4cc6b96ec28276308292921e56129a614a2859aca4bccf05d0638af1762dd6324234895b424fca6991285391631762fa276d094d2bc4adab27e33ac28c7142282818619635947108905ba9222cbb1412fc7a8b30cf31c3e9950c71766d47a87d5dc35d7512e0723c81ac791ae618a08a7ac23889c9424841f5812e2cc8a1812c1acbf2b650c6ba8a17e1aac61aebb8b7a9e2742bccf0cf24c35cb30638d659c599ea0d65d85d8489669d8818bb23433c8b08f13a2bc3f87311231c918bb19e2ccb72a435c0e87aa5e14cc987b1361222ec3c8770728781c96633c2f93f08f1064ecb988708214c7a85113625c679160a730c30cb328625c2893717635caf0bb2ac372879030be2bcbf07918607c6b98e14e2bc6396e0e21661ec4d8672725fca78392861f48194b1061226b98615e5d88b0bb0a730c9711e46ab213f16e48c3988f13620ca49390ee2cccf2de55c508a185b30c9589597e0c317c9d89f9ae8182fcc352c14e619634cc2fa59c45986284558a925ce9)
(k 7 25 0x638a7224619430c326e4bce928e2ad0328218e8693f1572dc59863a1612342ccf0c71662b2618891e42ec3c9c618e2cc6b95218eb583c8e94cc3a48593716e5f84bca1a0635d3910315e2cc5b9450c22fc538c31c63ac86a5a0f24e54912f10b4dc9ca560af9869588f0579529185797e1869c857ce356431c978a218623d3b26e0c31a4d712b21c4cc8b09da565985996e33d0f))
(br 78
(br 84
(k 7 23 0x144438bb11a224328929066b8b30bf2ac8789b0f225c4487f15e03e8d2d49592827192310f42c938e217622899ae224a0fa35c598e24b44949326650c35d7108a2244d99e28e27c9992d24643c4993b13335c5791e1ec35c5d9332dc2dc8b)
(br 28
(k 8 25 0x3ac3885d8d743cb49591ea4849b8619de14729e4b4a19492d25c5390891ec1e5252b28b861a3612638a664dcac92323621e778ab11229c5a8ac92540c5783cab6c181e53314e224a18879de0f246c958f514643d6726e2725aade0e2266564bf27621c558af16a2725d8ef26eb28928ef09313b1e444a1e1868d8b51ea4dd5126207906330d0f23628ce32162722e22761dd3912650492969434a192d24224a266b394f2b240c9694928656d1703ca2e7a8909460e29b8ef23642c5653133c2bcd309996a45c594712b242c9886194e2922ecc98aa22e2fc6110d176624ac8ef0c2594ab8b52062bc9b838a8e33c98a1e4881e5710a749c0e25f87d14e46cb4abe1269d8538bf27c1c42d87b0844ccd708da7648417e8da8e56c9181e4bf4342ecb507138c1b21613330c0ec7f08f25c9284508f1ae3b8b394e0fa3d8b50bb2251703e91751c6b88ba765c4478b52bc1f45f95634c69)
(k 9 27 0x5fa6630ca093146c494a7a1e11233cd70b719e15e8787b14930c9b8f516f4c4a0a4e24ead826ea4a3623c5793f1ae56ca892f3ac1ece307a939224bb1470ef4cc86899a720f67195b1333ac69a5621e2ec23ce3126644988f525a21e77b322729181861442152434a1623690892ad20f21865b8478a72fc4ac489761228585c434a922724484e4cf2cc9b899a562ac244b509142c614bb19c23c5d897276144558b317e33c224b72160f21085221e1ec289391ea5a44e525665251123d4a094f1664dc9586905226e8784b2162ac698b517e2ec1a4d70bf23c1449c8890bf23c912d2b0a2e1432ec6b90f13609f2722247921e35cbf1c64dc22c9106a17e4cc4588314e4eca79371c651c4116a0d7106679461f433d310795c4558989251ea6184491e19e69a0611b22440cd71864ec9880908911b2826793b2b6c4861ae205ba92448a7ae29986192f1ae34d2b1712663d4d096513e4c4a8899a3635ccc9212d2778999a143c29c484891868584ec7798626cc48410fa2240eb35d172426249792d1ea4dc9889f21634cb706b88945c759892625f88b95e10b1125f83e9862dc63156216b48d216e30ce300d67787b45c4ccd70b62bc7192508d9ae818a49ea0f646c7d27226e4952107d42c35ca306b8d28782825b8aa38c859650c21948193b434891664c4bb6a442c42c8788b9332fc578f25c49c8619c62d40825391716e21e2999e35c5dab226608921e6b88313e1f4bb06948c45c9296911e49c71923504a88998f21762245a88f2bc2bd0d0d49c6234518ab1261fc4188f2a28d887a1611245ccf09f11a4c41b8d70fe3bc9689310623c3487d1441dc779660731ae348ef3323aca78512a222e9c8a8a6638c24e40d8343c5a47aa160f2a68349392ac49ccf2fc71)))
(br 168
(k 8 24 0x40ca49472568689d8b19d21424987f16e0f529c958f25042ec5107133d1b07494e2eceb0818f2ac81767793729e31d491ae40c6104cc969ae2ac578b5186564a58b717e51d0d4e40934e52b10e3bcb19592364dc918498cf4945249da8e5a50f0c311a26e2bc43d0d27e31c678b71e43e8712722064cca096519a4b47794f24a3d52f0af48cb49c629253c1e50f19e56443d2f32a0f2a6874a46858a08510cf43cae887a9e3ac8188d9ea206868d48f549491858d1b2fc678ef2ec46d7f091a1aa7886a8a2164193f1474bc33c9f14543c33c979ae12628238c8590e95895875a364947787211b33c35d2b206494510a2a462563ad1b2ac35d4d1372563ac818e321a9d82887925e38c8592b3d58903d21e9982c65f8579768d94d21633ca28b7067b524ad232767484950f14f21e51d0d4e489)
(br 178
(br 48
(k 8 29 0x24a0ef46c9b90b27652c698f528a2362ac939aeb19de31c53d471a62fc4789b12649d171a41a50d1250d287a921ae14223611b2ecd2ac6449450d749d4919e5393f32268430a5d90f05d9425048590314743c5185391ed488db422cc6141a4f550c42d0d0a749cc499112f49446c2dd1733d690a488f19b50c3188dace1768696106951419ed196f35c9d81283d6249388592248c6250f224670509220d43904216928e5dae20699de2fd630b649c678349ea40c6bd0f09142c5584888943459a660bb5246383d94e19c67829d690d62cc224ef0d2a08211362487a8e24b424a2dc998ce21eb38a116630c7910f0eb45d39)
(br 68
(k 8 31 0x2763322beb18d2684bb93f1526041ae4ecbb5a43bd412168d877922514758d329e1d642cbf20631c9782865394529e2a45f8830eea38ef24a349aea48d317e53c5f56733a42c2d4a10a293b21634a861de53c5f871286bf8c2943604c889b8bf35292858c4b2a45a492b422861a4910578a194e2fc6b87a59c388725d85fd4958435ce90d316e2fcb08e94cc2bc6991a8b817e6b8ef27e4bcaea36c486b93326e38d2713e28291815e188912062164cccd5044f92527638c919270726250d0938eb495390b199a22ea290b08b5a44dc9290d49c2ed3b0bb35c9ca1e22e3d48188d0ae104228832ce28e9392313e35c388a1a7214711ea0847a3620c4fa4a22e748a0881ac6858458ba24a87879141434cf)
(k 9 31 0x26eac9330b627c4791b10622ea392d24e48c3a50b12e3487488a11e1487788da921761cd3713e43c9192710e5a89191753c45c1c4ef10e50c7f0830bb3a449087a6e3c86b9471425c4f50358f21243f95b29e35c8783ca662850d0671252922845189710e4b41a45088d46c9197642c1dccd0a11fc11ab88d60d22483480a1763a4598bf15e28c3392d24e48c818872b24cc3d0f22664f84985fa1635c8694f0fe878721420f2318712660724cd3b2b24b418d2315642c1e48738c43c1c88310f27c1768b98e166578419ae246748418bf49442c2bcbb2364985d96e54843c1a4bb11e8b8931860f2208869422667783c8a951c524493120825a8999911c49116311704a998af1224fcad92f1ea4b493892a469c88b0b51a60758ee5154729e564b189c9361ec5b8f215e9388b11e16a1e4a12d222e24e3c91a2ac3a47a9ae0c6718291391233a4bb12327c2fc3c8ab16a2ec299220ce3283c90e538538bf11e0424b8af0fe3d46b8b88833a429c9f0790522925089f1ae14e1e4419d20d23f84a21e18c46c8784a4b49195915622c859c626627c2fd0f1ae22ca905fa8e292618cd29e3d43892208838854a2e434149892d252427c418f228e1e82eae222e9c89ba1e2d4cf)))
(br 172
(k 0 0 0x0)
(br 68
(br 208
(k 8 27 0x5fa56858a92b622c5a831ca72567a9432ec5a8a917e514c299d3222d25bccc99d6044dd211223349da2e22e42ca09611a62d49d8cd46c1ae17e819762dc859d22b65148d8e91174ec4850313e6788b89d91b2865d9de2164ad2716112b28e8b9031de27d250bf23624a9393b145624e30a19d223695a662564ec42cc08ef1c65d93324a87835d732be3a424ceb28654cb795b28a40c9293b13b4cccc94d24e86845d0d2425345bd3b28a56c4952725e2765bd0f1174ac50cf514338d39)
(k 9 29 0x5485b99e24c668a11d2122578bf05047d0e922c778eb2762de8187a434ad9172ec67461085885a2e4fc97945504a68ab23622e5b92710322e6790f19a4ec5fad208b0af45c958b4a362dc9799d29e494b78a38fa1c49183e9d242cbb0a6434690cf2d27180b092b1a42988345cc8ad249c6992329a2fc5b8ab06733c40ce91474943343d90b17e4945588f16e8d87a38c8694e0bf4acb08a120646c284b71ae2bc9188ba422ac9d8908a0881b0a434bba2e4eca28c090b5849186b8f51de4ad1b2ec584e321e1ae54860589242a78ad94721e574b0a4a17e2765b8d70bb40c51caf116748869171ea15c8789f14142c9d99ed481a6349253a4a0a6631218e144878a90d705314e63a2e3bc9d8d316933c2b6c29232c25788b9413a45a4539c62363a533034976558645691d23344cd614940d23385d1265f87a1c84850316721a4cc4354329e8b92f12543c9184cceb4ac24a819c62d27aa721ae286495030f5095976a092f3323a4bb93f0f54cc4aca91472065a4ce92b2ee525390bb4ed170af24231d27133049ad2a08731062fc3c9751a64345052b3322c249c959d27788ba4614e49c9f8f525e24c2fd332768d89c95e34c9d86b14735c4199933a23c5fa2e4fc1a52f24e48c534ca90d2425a4ef0bb26681991043976ba82ed21206ad84354714649cc70e446c8b8d30bb4cc7488f16e2fc4f88ba5e56c6393f12b3bc4cca39ea2369388da4248c3a5035bc22e4bcbb2724844689f24a49c918a214743459d1b62424d0f14510f49c43d2b24619d49d1b11b3d4e3028d274ac9092323618e28e5fa2e3a43d48f05da2e46ca392713e62490a5e4fc24d0f42c24a819b91770711223d490945504a6a2e3528d8e324624a87849c8788f22e4ec749434e47a9212463bc50d1b1221c90b33dc9))
(k 6 17 0x9d9032b655c4e50f25a2c64ec87a5625a758f514716a7789ca4e21ec48b4a420fe16d1b0128f617447a162724942d87725a6248790d3521247791b2164dccf10f25a71931)))))))
(br 102
(k 9 31 0x5d81a4bb1ea17630ad264499822a3638c35c518b71560b25792f0b719d3d13d16e8585124608a64416e858c11569e891292ac892aa2147594791691ea31c579611c620c3c90b2b21149e9511221444f92612340c8b8612824941e51b2d267850a420b38861453d1a2166ac9250fa23c2cc6b16e27a15753d2525646cbb13d256144ac8fe1334f48b95924c2ec9109e8d23093119e1e50f028e8b93b1d649c3caca29d254e45a48d9311ae33c4f820a1e22e9c921122c489d816e8592515e4bc690c2b493319e2442893124646c879510f2da85090f0fa29c688d71de2169598532221e929892662449182ec538ab1a4ad8f51661f46b991242ac8cf26246ca88ac8f2d0a6646c6a55b12638c9593d34225c45d411d62ea879232c24843895119e00a164348930865d8530e62a88ba424aca987aaca6849390f27a5441f4a19c648c35c6f2bc0a745da924220c4b83931c45ca093615e4f8879892546a42c9463020d751cf514633ca891b3225843d54921e17656c418a12a29285056950c50c9b94f1ae46d3d18925499a0622e43c90a160c740ccb0cf2863ac919211963d4a888ba669c8478c4a2e3bc928cb14e22e9192114946cb706ba722889294130489)
(br 104
(k 8 24 0x9704ba2e4946594711749cf51362ac20d1b1174ac16e4da1e1f42164cc8d9662a47a98909d4c4ad82a47a9669e94721a4049787aa2e1a4911472dc9193d2a20d6ad93126616e8584dc9d1226788ba8622e5988da5622e3f89f3d43e92f1c65d82cd5913e24c958e311729c8d9890f525638c458d32362849e8bb25e0911e4b18d31162ec47a02545490f52dcc3059448ac634cbb1464fc9e88b24a49c919210c32741692ec690b249d1b0f277829c9592232c1c4ef09113343c929231414049d1332ac3bc9b2b633ca88b712a282448f54e42b29d8bb1c60d27789d12621e92880a4600549c3194d22e0e449a161425484b893a1e2845d8a91f45a50d02121a5243c9514c42dd1b3040ef56d592721de448a924646c859a113e49c6093d2a2404eb)
(br 96
(br 128
(k 9 28 0xb890f4ec7194725e0fa6194f2b640c8598126215e59415e8b8f207945d3b1451c64ec5189d13e9b86b11757443d3121629265ab22e22bd0d115744d083f86b48c43c57a5622418621e2d8cb1562a2224af11740cca8925744593f2460e58904d94222a0fa4787f2d632c6188b1435742252b2bc3c8508c32dc30c9f11538c32c7192b4c41864792b1064bc7188b2064cc4e8719362ac3c8a148c284224af32a8684b8ac96e27c289231962250b1a432a2249594545c6588b2a413b296e4a1e754d899543cb08712a656ca1b7a4dc454652a2604a395d29e15e026ac87714212451d490a130d1713b1170d4979532061144a8a10c21c4a8b720d22a88b8a10e41a50d02060483945c3e865092c49121732a444a8a1762243587f19624c1c89d1462847b0b5a2a434a299d322604a695d4c44555735c21e24c31ab268418839312284c08a908b9524bca88392924c42a5812b26b851156cc82bd590fa434b186910632c9b92b2062a4558a309316f14655cd70d622c9f9360a1654aca9e27e42cb713e22e919313a448ceb)
(k 9 26 0x38c4d8c324e48c8b9331662849e9c13224343c90b1523a41590d6718b29762b26ba9213d104930194695256936a68430c495492843c839049a2a748422ca0ca29235c858934544d9a136a284b4842504b0a8a3025a4928a16540d7224052664f48a879292584612ec932bc088ef1661248699d24a6443c8410ee53c4d8a1057912044548313222843c8512b60295914138c236448e91525648b90f5a4b09b51f42ec28217661a924f4309a71412b232c5099d0c2af97d2ba6d474843c695a4210e953c9294d1522ad310af07d38c6186b3220e4a68a11d2095142249ae3acb4aa22924c44348185da621444b89f0ca6848ba4a544525411d61aeac9150220d6228350c216ec893a1c62740e64e97627c69055284518b30ef624ca8aca8a28ab29510c21f41a44130c2ec21a3494127a705150a28d2b28a4aa2578a49252565454f1472666248b8c088734a22e4ea9229eca8612ca6b88a8bb0e416e349032b624ca191716632ca684142c27d910693ac48c069284d7312684ae94111648c75b026544a8aca2a1f4a28e318159485952035c931f4ca93f13e3bc4386b2468a90b3a571))
(br 78
(br 97
(k 9 27 0x1710cb0870d4a089322e09d89a328d209a0d453136ac8310a08b2208658aa22e12b164cb52428c6109f0940c23492f23648c90890a721040d491342024939312842360d29eb024c44c55b2664e41a9511c69285c4ac90b2021a9271a91a4309151e42b6809312ca27cd088a1330cb1c621d3b2161a843a7a4543489c8ca22ea081a9424941c5690c22b2228a48a10aa04872056d310d42628782993b24418c710622c9173021a55910326c958244a716620c4112624a4aca10a1055950ef08b45c959250c222ea497110e2848d8b72727a88593d0631963729092322e134104451365447182527205452465564c085514928430840435684b4a9a21e28e2928a9710b29231963389a3c8d71062925d834a72104524a39221428086529ac493325e53d4908250c9f9312822028b8eb1de2929382511b494605690691e4ca84e4b70ce3080565b8a30f610471931256024a12360a89c9ea1764e471103236908404911de9185086911720653c9f8cb29d0b01a8a70f2a4a2a1142d)
(k 9 36 0x14745c3c840cd71462d22dca705056519c9124a27c4799e0ee99883033c792bc44a720c4b5216c8d9010fe4949589f2243186d2864c4ac88306a19cab06ba723884e48799e23c758d710f45c928712d22dcb307aa7222e5b818ad20543884532a624559031841644bcd32843d46787aa2e2243586b94e1ea2849094f24642c8789728224c5787b2cc958832a44588d92b1ae20c4f90d2d626c4895924627a59859a661525587aa7224aa79011311ae8a88d89b24a1c698a1e12205343d330dc26c48a160e6459960878cb22e3bc530664347a9210a946c1cc35d332842189ca461d646c4390f1eaa390b1c65b87906f14e4e48091522e1e4af101272698879221c4691a940ca59432be46c9590b14f28242c959256a4a68ab19e1454903491eb491506f11e0c85d4285a908935c6926603428a761856a42d0720d723c3586f2a429c3785507208531035c5522467034850a4a5c454ad24c59510f22e26233ab208f0672246921c458478449ae1cc418310da144268930420e433865114352348a10ca3085a48a90b21a25c808228ca4786f13e0aa77847a62184eb0aca621a880828b02564598150ca0d4108931420e46a5311ec518194d70928ca7582c8726544588b8819ae5cc9e86a224308e2044a2e6b88b08a0d42c92114e50c418391662844392321a9c8998225172825246f1c620c2768b86e22e5382c9161375a49088b29e0e4998c22cc484a11174ac1c53112149424a508512668d847a466242dc9992b1ae2e2242a38e323c8088da4642c4589f2a440d393d44e41550f053d0f35d5906f3ac57838a2e27c35ca7244bb))
(br 56
(k 5 14 0x958910fa604cc91b26253cbb1263489c9ea3a4858e3)
(br 84
(k 9 29 0xa71ea045a2e2cc51a763ad0114912140c4550f23621e9e95908f4ec4586b13e2dc4185088b2764ac1c8ca43ca29431224ac51a2a21e3e895a2e21e2bca1a0201622e13a0622ea78358d48fa4489ea4a15e599ae27653c238b3a1e27a9886b106918a38a38a3b528b92326228c5b89f3d42bc2bd1716e759760328af10353c58cf52ec52d731223ad1712f48c22a8b9664f44bab605b176116508f528e25c558bfaae2de9595f08b40c5989f35ca78eb0861e49f92f4cc1cc59845c9295e4ec458a11466b88312227c9312311646c559412c64848a9332762dce314d1ea938448499664bc9092324a38c35c7d1451d26a49d9812b648c9090313b28a40cb896524248d430894949e8912b209e48d3129e1ec4dc3e92329e38c929012ccaf05995b2bc448579c64cc8b89f49c35c8193d28256ca18e3116254498d62b62cc8d92126238c9183392221c5189f29c22e5786b2dc45c8191e6785b8eb24e2450b08a89ba8222ab59252bc2a68d8d62824894d08784133cb595b2cc1152cccf4cc494ab25653c0af13d33ca686b35c4f5311122dd1b2be27ca709195e25ca394f256504998ab16e8089891b4844f48d9332027a88792609394e22a6847d10f224af37619ea98b71064cce30b742ccb03383a51535ca188345c2250f13b2ec1f4439c62065952509295e679310e342c15b58c9f92f1962bc758d712e27c71927594d09ea21621c53cf522a4946b90f4f4c7)
(k 8 35 0x5d8310126d48b95b2ca2ca929333321b43090b27a29211265a0222ed4892ad25c429c878af087a764ac919212165d83095645cc4845c638cb6a4891a134c0af1545ba2e4bc2495d0da4fc9188b24280821e42d694f48b8d36645a5651a40b4438d328a45cb28299120e42e87b19627a188dab2a124308b324e22c5909528c1211a42ed315a49992532a1f4a8845c690b232d010d4266404519ae27c53861a4e34c3f94726242c14ed88349762a86124417106146c9e9212ec4592725627c45d0b0c338ca8ad20aa808911667a80b623c5ba2e43c439271de434908d25c42ba808610e451430922136b29251ea5453902aa2e46c3d94e4341288f0da1cc4598615c9b89b13e54495881a4e1fc40cc726649430857912045d0153cada064dc869a124a35c9992b2a2ca863a4628c558699661864993b057a025b8d09de11711628cc342ce9))))))))))))
(br 106
(br 133
(br 138
(k 7 17 0x2d2186c48eb1574dcac94307728a575311275f44ad7107716e8986195725eb98a48a91621224c8b32c625c9f9570c729c7592617e186aba1e12217e4ea4e2dc4494e1e4418b316218c5189bb0643ca28c7152658186a49474ac588a92ba264bc88f2ce604b99431d68b8a295118632d65)
(br 144
(k 8 24 0x419490b116e28c4792d164bc9011421034052f1d65b8b511a2cc309b52f213a6887131226c528938873125088f34224d3117f2a6a182b2988b2404899a13125c44d8b114ab489392e3029e85255f25620c4794316244c808bb34e09d21c978bb14a12228849c9111e1f4b489713640c3891325a2ec5b8ea1e444cb12fc9e85fae2122c18d224e244a905b986202528cb2f218689880ab22fc204bb09e9a117629c529491a4b512b2a4c705295d2d2245131691a4a69432961dc44d4f25e40c53d491d649d17)
(br 152
(k 8 31 0x30ca749c9b82fd273d4991822ec5a8b712d0b5aaa5fca39230de23d7b0e65cc5a94f2baac85743116a4981d49e9a1122939422b20691d44d8910be9396325669cc188f0e614e5749723628ccb1272b22842b29e9012646246896e54449113132bc8958939ea9784e95929e4cca295d35a69c2489faa25e497a9216a0592745d8b314a5f88f0285491d45d92f2dc808348d396e4089396a254518a511e25c5d9221c4918b71823444992f2e65747a8495642dc4d0c2544165793421472fc938a2be81a25f9275242fcbc9591822d4991270472fd2d22614949d2b12612b0e65cc7a92d2d658cbca9265a9a27a2dc398eb14a4dcbc91313624c4c8c111e20c4dcbb2a42565e4b1a5a574979010b20a94bc9b94b25a50895a7e1366586592d49c4ac619ea28e4bd4931c2d432cc31661265f83496e31c13250895294244a908f21d0f)
(k 9 30 0x5b97138228c44c911062a4639490c30b12652b149152538ac94a2265d951137176524eb08f17ea38b885d96e20c4c94712e524a88a74bc14e8b8b71522c45d8b30c228c6588ba6e44ca99591134fc6548998e54431d2b246132625273d431d431470910ac8b71d430c4e922aaa4e2aa51d2d14746c5648312d2ec32d012a215544d7112f18349caf93325a244a10a79270c3244a728a26c969595245352b1332022ecb32862ca27eb38b71625344d9832f63042489730a939711764dcaeab22ca8d82442494e2dc5d94512625c4d8c112a4b4aca922264cc890bb4ac49cb32865f8a793f0bf4cc8f19529a2ce93a462263acac94525a26ea48c31494cc0fd235e45ec4498129e4dcc589382c92712729c7510e0d62d453d7126e1c43a95d2441671652f20cbf28648c4bd2b09123c518a112b2cc609012a22a49912f0c348c5a4b504ca8e538bb13f32a5152b0c328a32c9b92d112af8a914d5244b48709b2fc2a4a49ea2d6564caa4e63a7a2ca24e8187714624c4195b25628449ccb2f248c63828d2323c21c4911210e9b8b4a362a50f))))
(br 139
(br 128
(br 140
(k 8 28 0x5944d4ec6933a0c42c9b91ea6043e8851124dd4527e27634434b2a2724dca593f33a714c692f2da595690952c46543594b27e50c618992faba8be965204345ad16512e40c9c8c291608ad68310af1a22c840ca51025d857a76234295691a6a685b539102c48be8c71b4cc89793f5c41f42049d8712d229c458f53021a4a54841e4589a10c197d24629d21266ca83c90a6744ed453125b4514a689511410a3d5215ccc085fa0614a469650951b42548912128a9cac228a344c117d27222429e5d88912b0526387f09721425cbf166052579b10fa176b894a34c6089f93962549)
(br 202
(k 7 39 0x3129b9912e2604dc97d3525d4113554b9a6e2347a9832c655c9f94112aae9670f556c918a71225b4b28449573726a4d798b2762344a8912ce56c91941584484a51662062841ccaa8d22cc6085935c294c31414bc29c52a9a0fa58cb1276344c28871ae27440ad25f4ba9712464bce48591866e4d48851562344a89114a5b4b294d0a55045996746c26ea0a8a0b1505992665e43d4a39670aa2949b89faea5c4ad8952da594a69451e43d52b)
(br 138
(k 5 17 0x30d2b27e17e999750914dca295d0891a2b29a12fa276a083b963264588a4b32112308a4ad209152521)
(br 184
(k 6 34 0xaa9b52fa0c4208511024e8b718e2ec589913826e4309a931a6144a9ea5b44698114229e5055d17d5e4b28a52662daa496109953431caaa8a3044fc79)
(br 144
(k 7 21 0x5a4c48bb1662fc4294f372584388d114a144cc839122164a68d394f0c35dc698b328e624818bfa660a2c08a6ac650c142a7a6e3125f4598bb4ec2845d0910d268a920a51e5a10f52c42fa31c5f8d21491a4249864dca79ae3fafe23c5f93335a4dcbc98d27e53d1329a2cc2c8578911662ec61872292645d106ba9ad086a4692c40e4d10d755539)
(k 9 31 0x12a12a1223d4d710a34c4d8a496e448c7226264264b304930c40dbd0274f52ec5b91318e30c5995d15435c4c91b22630c368712ba0ba48ada1ea6f44487217d2ea634ce92b1a6a48bf2ca6f46386b94e344590674aa87d16e215993d49d96d3124ac3d52337a132d495d0992543895e1320f5264772c42fca48453525b41227a8ba8921f45d93316e688550251b42e88506d2c43448d0f52546f5375e434453868a66a28599652ba31c1c86a1ea4ec6107aa6e0b42a96510234c9f9570e640c9788511a35c4e8b32da46c2247d0722bc61ad21032764fcab89911e704898b728a26c5386b9ea4485f90a16e588c31661492249798e25c579792942ec2fcbb28e4bc688871564ac5f8ee2642dc4b15727e51c4731618463a261a92dca105fa66aa94904bc9583a9323b95e1841dcbb30c25d4312f29c1045896615e0b25fa6e0af068a9a978b12fa5acab8a72fe4894b2760c32852b2da50d4f05f85882fc9528e0a43c8591a2488ee29ca195e1cc1dcc30aa5b4638899562cc30c3b942166308818ab5fc5b4a48d13126a49d0d4624a594918d53cbc947186684a18d12aa594a094d26eb4857826c951a44e8ab1765345984b9a24686a5490c325e4893f1034dc5083bb4216e3c853b1226e579651322cc264b698e6b80ee5b8c71662fc618af6e44882902a34a112228952d250c692f208a1c88506959413a4484889d256084a794d0a25e4a19a55245983a16e10aa48c327e31c819370c32fc5984a8290a25784ecc31662557709544c254216b40a2a48552ca29234862112254b4965684594488851661e4a68310c2508229a1052cc8b10328c726e5b58510a2849d8bf2ca4c94129429a9585f52b67caf94126e07ec78a08a525c534be9a2322344c31132564dc6d046a9aae881a9650c3458305d8b12bc478d716e554b0a7651c5842fd034cc4dc58aca26e5dc9d92b266614294512f23454951539))))))
(br 138
(k 8 25 0x1612a5450b22fc6987730a28abc89da426045048926615e958b0ae615235c4e8b5214cc85d8b50a90fe1e4b30e616535c9d282136c08538af244419471a61ae2ec3ad6f4cc256579330fe609564dcc98b711625ca58c723614c23cb31a620c449332fe9d8a2a7e16a90a921661ccc897528a52cbb9473425f52709d1226185a52b26421e598d4b165f4b396955c1815253728a6d4c29910af5e4de9ad0d25b45046124255ccc8c324e5f5430d70af5149087525626e4ccd715649c4ac7328e50c6196a34c30cbf077286a087909d2cc12c698731662dcb49412bc31650d2712e2ca999712d24dc478b713a1dcd10b32342cc5b94312254868a8a2664aca28ab16650ca089b8ea34ca398220c69d215244ac1f4908619ae50c3ba92504ab8992664bcb8aba43cef)
(br 153
(k 9 29 0x9d13930c4d8a930212c4487f1d6504a288181a4b714a30a6b86509d26c758d30d72cc488c31a20c25f8558b10f630c4d8a111a1e50307f2ae34cbb4e428481a8a16a54a26206274778b30a496e1e4409451822cc4a9ae25c2749093614a5089c97f3ac244a487d28a6046091a2a5370758914e41169c8a4ac626c9f8bf3022a53706ba72a18a4a8a292a094e17e1862245f9635244a9de214a68ab16d2dcd09410bf40c598a54e444cb11524eca290f1829385384697649c5f9a10c22c4f503d4b1554598a72822d4ae93b0b71a4a68bb6542da4eca0a264dc2a4f517658458a5a05fa2626c4b95524e515030ef166294a29792142c5411422a49d88d3023d49909ca9217f525711426840bf4e4a72644e4b128a3d4a090f1526552b09c8698952143ac8b1521166b93f32a4b45894e0d42148d0894ac898619ea28e9d90321e2fa25440d3929634c4084a8a517e30c978b5182a48bf962302b88b0b2a1952c440a5a5d85384aa923d52713948519)
(k 9 38 0x15d26e54a42684b69952ca1fca1896a9a25acc85489243c9785928a06b4b4a2881156664b4921183276c484094e0fe52896a9617ea1858ae22e2304970b530cbf8b2a5e43d1912d5545c490a921194b52b0a925aa082fd1324650ca69792761e45b824eb68eb29e15ea689516416a3b9432449da722723389c9060bf484ab179246a283b92e22623c4b8ab29650c418d30752fd1909740c20c4b96d15e514a18ab2ca244a69ea0bf1dcb88831d648481a822329684654530440d0f054a4653cb887f14156c4b87a9062466996b1ae13958d430c29bd4e4d49890fa56c4854f2aa5a4548671ae4b52712326e44893a7e1394dd4512d186a58968c715b48c3e92126e2d4a7857a861ae9386ba928c830d2d46ca70579625c4be8c318e5cc6b94905d24653ca08d74b4a1a562062264788991e5545287d32a5a44696b2b650c6ba6e3043895e11323ca914e0fc2869b97e1555a4538b72d62fcad9412867a95711320c1034dc8f31659c15e53d2150cc39652da5553b054a823f94d2961ea524b89652822fc9ca5a13929252c9697e29c3583f1062762787f34c44ca19862724b4a09430fa13b2bc478ee918a788f2243d4162bc9691822946b8bf1ea4ec54a6e1f4ad9555141032bcb58b70a6524a1a6e2923453914e52c4ed2118211e2bc6ba5a2865f857868a7253c2bcbf0fe664515231824851311315e698529868c87a86b8a4a6e2c4be9712cea78bf2865045a9651128d823d1910630d0f11914553d2b2ed47))))
(br 145
(br 119
(k 8 31 0xeb594a89392865e43e89114a564455131822ba5888aa824c42c52104653d51ca391527e9e8d15643e8b309f49c15951c3b91e59c59a1e13d2b26243e97951d5b13f27a30c68a9a0591669ea9e27aa888aa6e27a29e6892227a45543058a1ea281f5155041f52b1594c44ac8c89b11649c9886311a514a08a512a4845a8b11222a4a711314e2545b8791512c5390d112a484345412864c4acb3a21e46490a765784ed3d14e4548913d1194e49b9152825e43e8aca6224490a6613d1125045396e4e4ad8732561f49894b24e34c3f93328628c488d10b72ccf50b74b416a8993328422a418f50b52443f8c11512bd1b)
(br 135
(k 8 26 0x4c83129da024f4afa722c232cd89851462dc5a95f13f57461a262d46bcd11964e4689632bcb7889a762d4274c362c44c8316614f2bd674f55914f22444c9d89da72674448b32ec18551d131132e65b94f2ae5854d0ae96f2722ec44c8191e9e9792962ba979570c494d5753b2cead87d05aa8e30ca50b7a7260cad8bb0fa6552b09da729985786195916e4f5395443445a93d14f1862d456c9e9a2578808528ee2d55d07728413a9c9962b2998a911317653c6596e10159c6093329e2a45d9572762dd474c42b263cb38ac9969ea4e27a5e4e094d142674598c118649cab9511a253c4c857a62a284788513928441857146132958a50a11843c9031122d49393b28a32c5498e27627a11e4fc9795b2c25ed592a6344be8891595951333a2cc3e9573125442252b2ce49d15)
(br 99
(k 7 26 0x26e4e48927265c549215045a8c3139284a28ada562029e89ba9e5449d85f0a10fa5444554128a4c41e5210af53c9e92b1522248c8758a55949da8e13b12a89976051d3d11a4c84a94a20c4f898942202bda264842bd192762a45d91e0af404a78a91122849d9364b426ccb2be061a7a2849092d1524e444919276479371963ad0308512a5146594d2722845292115246451cb514730c9693b2a29f8959192ca53927)
(k 9 31 0x11528e12707f08f0fa22c90ab2195470c61e4c492b232156808a3abe11951d1509ca022725d9892324fc8aace89832d3d1392022acb12a22ec8ca061761763e92b2ae4849386f202504a895b1164543ca6e25e2eca91131623058304ea4e8d89794e578538b3a2a40c1a29c9151274649988a9764b41dd030a13052f1156242ec535272a4097a26a3861a02282b395e5948c9512662ce8a8a39d623c59ab20aca2a8988325a32c508b32564049b88f2ae40ca89334fc44c9c8bb14620c478b3196558578d1146305831124f846d1928a4b4a09211525644fa9e294618b52621164a94d1a29b95e1fc6988513a202ab880a820d622c3f25a8984651b18c9989891920227cac92d28a30ca7023caf4dd1509baf2504a893322a59cb18632364b53f04ea26465270aba2649c8096f14e5449992d24257d3914d2264d84857f14d09ea02a78b54dc3d5191a25448a84d88f59c998899d61365395d60c2244d8d11424049991b2ac4e42254d27a22c478d328a1415749096751c6bda70c6272c195f29ead8a08d126629c5596613e254a085f102214468a11522ac988c30ce1864e88913926c3d4a72b65449990132c44c5d88f1363d4832dc51c404bd9150af46c3ad4719656c3ad4f18626c9f8832dc959392669d813930c9894f13a544774bc9f88f2ba2a44a89b26e0ea10156444d194bc548acaba608eb0c324e5b4ac94b2a255ca292d282574b193927e34cb98a915656c9593722a5386751527a284ae86d1021cc6988b1363043d8a315223ca88b127c2c5030452d49988316622499))))
(br 157
(br 135
(k 9 35 0x13a29e2645753916d3444599715d564c08c1aaa584b8a025d42054d12b514778ae96f274b195b0e225450a5e3bc44cd11965b4b088b29a5d4d19871014acc094f4f40959a29e9762d4a902755916a6449c94d14a2543ea5e344c48ef0b52a445b1a12f344a78931011f4b0945116604c49a94dc35caa9692ba674c889327e2842d57113940452aca2d20a7986554ab98f5a44055d122654988b54f47789e9a24fca994d46c40426539312a88598a52ca3c82a4bb2a253489057a7a2cc3e94f139544b109c8bb30c448a911b294a289935e1f448856d13098af6ac94d28a4e43c8891320ce5995d27e53c4b9531466b86b85ccd75652f4cc4fc5c46596120240cb995b1de4dd3d0f22244c5392a227a5894551c4cc3b8c116627c182998a319627c932b651c2ed6b0e62540ee1a44a97622ca502d58b11e2cca50ee58823ca507135c5993f2621d54f05aaa235d2b05a4a953c588cb1660e4af0b12642ca6b94f0b21b42cc950f21c44c8c11964ac3051315e8082945d9021ae5a8419821ae5994f1de16a958711966182ed130952025441c8b316a214af132688624a30b12a42664094a4e44c94f12a44a320659032aaac9a33025853d3824ac564d112a5ac12e2dc4f9815ecc7a66224a29892a646527061a56054ab2194d715e21cbb8b728e55c9fa6216aad86b8c14045c4978c3102644dc9570a92e221c4bc8315e574c388b564a98b8a565d53d131159132ae8ee28a5d4a98b54dc4bd65302176514b487726e564bd9532ca5758904c9532f6b497128a688ac8f20599a21c45a93d2b22aead8b126e4caa20b75a48915949c3045d87318e22cb58b70ee32c428599462bc1463b86b1961a45789f1324c4598711265a89387110a22cb496516e28c9e88311e2cc659133446b48d0da15e23c2ed332a454c95a8a1663050113d2241ccb146515)
(br 137
(k 9 26 0x22a115564c888d9572ba534aa8c11a698a5e22a448455590bb574988b497b2065fd572562253d1156245c47913d4842952d06891b1665151515318e5b92d2064844388f4641764652f2826249687912d60c908992dea785da660b5112464909712665b89318e54830eab8af31ca790320222a8d95f266a3818e988b69712665145ba328aa7e1162629797d2e2504a692d1062444f9152060d32ec5b92d11640c908c35642a5331011e495899a7e51c448992744cc578618b74044988728e9c976ab8d268c959872425742ed372822a440d471152243c85da3227c37aac9310f2464d592130e27c5c490a8e15757d0316699817d0362408b5649d0cb24d3f0a51521825a98e15225e225693122cc9ba3611b22cb296b30e4fc9692f2562d48c89d2bc13a6093230e2ed39069266284c49571394fc484af0ee2248189f92f46c15e9c8f2266b0852a32166294488ab26e4ca026b85a8b71220c25d8b4a564849f92d26616a8c98911b22c9c85b9a651c658b32c44cc5483ea424e434c304af2c46885893324c4ccd710e2cc4ccb702dd5f4cc730d746cef)
(k 9 31 0x14f176a4976a7975232909431214dc4a8991472425a9450f55042d46449d0ce224ac899266254a89574f4404c10bb4b43044dc5a9165485484ea425792727e2c497a062668a8999de2cc6586b88b12a3446589b316284478f525a53ca888328e2ec8096e554988404a38af15622c398c32dc4c9271221654bc531260818ee5785f0e622c498ab28e3589792e4cc5493f093a6e51c9f9962320c11762dc388af0c32945989ea78a3a2a1765242d5150d62552f0b522a3e85792f5044c48a8f562453c4598912f574890f225e548549323520bb4bcaa931524c39472ae2653308913a9f81a4c105da924e8a51422ac28cb712f4cc2bd3f05332c112a793319628c5592f1842bcb303b8a594228cc49330ae32c5ba9e618619151e42dc22cbb10a4cc358ab0e232c598af0da4849ea3209562499404d703e85d91630c5248c8c317c22c4cafe1520d8a096d1321e55112f13a3a85db562bab388ca2a156ab85b8bb1ac32a6a45291918214c7a9010fa9786b08e2dc4c87e60c27425d014fc2a49e8bb16e2ac1fa8e6b82f1262c48313d17d53ccb8d11ea20c4486b26e15e8c893162a180d26ba7a4846995d0ee294488ab1a22bc9694116e2d25891931277a362824bc8a94f25a4c4c70d302d51912a5c43c8a1312a89452ae5842d5472ba292988639321ae4e95512f4f45454d0d749c969391624849f8ef3ac454d12824052b)))
(br 137
(br 128
(k 8 33 0x2b24c4528811324e93e1cc8d86b8a513e1868797609927c950995c427c7f0bf3042f217c3a9710e65f87d2c44cc9b04997e5585344988527cd10c12841a49c8d11765042893f156214b70ab8b75645cc991414e48d9ea21e2c44c8d71362dc509715942ed190991671eaa68852443498b1364f46ba722845283bb52122aa84ca8a2344a8ab38a57cca8abad228a8a84f5155c44e52b0c30c34f49f8b39790a2674ba9a25c4b494322a2946bb3205913235c5ba7257c469c112a654b88f20bf264564d11828c8689191863e8af99512a9882644e97e35c3e96913e294319372ce11e24cb48a52e24e4c32fa2342c4b71761755e4b4a9a1a255a82578a08254af1793326094702f2ac528aab4e2b2c294d2ca28ea79321424085285090215e3a9861325945f8da0c32825e4af23220c3586f0c226c1b4ab0625a45b881176294508795c4c7)
(br 138
(k 8 21 0x55863947232b293d0a928e878638c61229b8878fa21e58c5d89f2369885113757c9385f8499566b85a95f59c21e2b24c4c71de35c9993733a50c931d430a5a44c8d14f435c692ce1f41a24c8932b29884fae2112a283b9621863c82d4852a5570ac9411dc988a90c65b83489113e2c4b5830d791f44d95d16a35ca197d33a594164cea82122514d10a3845564790b111e5486884c83b8b254ca28fa1322ba345730a21c42fc27e5a90f1f4311536e5950a217e38b1e58c7509326c2652b1ae2ec69c564b51825f46b8bb0ba3488f12223423ca94c4af)
(k 9 32 0x4797e3ac2642b25f8994b44e4852061622acb390f11a7646b9227043885b942132448d116a16ea284888911a6544f9550d75fc758b52865649315930435ca94cc564479a929e578a0ad24c421e2d59932a57c318312d250c448731365f8951a62dc1a4ab0b75c49d2ba1b929a4b44aa720a38b25f8b71de3d496ab228eb884ca82122448ab9a65885b931136654b892b12a2ac699420ea1334e44196e4c4a38991025742650f13624c558ef23c4cc4f9522ae2dc5089f25640c2b23997e43c5498216a2dc428ab28a5742fc9123613a548a135c2d407751c9912626cb995d0e607f264c891b0d224c39927554bf11e051d0f1dc558931360b23a96b12a504bf27443c5a8e216a264a10b53042dca92bc0af26227cbf5e47585a9de5a455824c9893a9c88d12a26c2f8a3a861243484f91215e358a91822845b9a203f8312824c4498632fc229712720ce478831ae2044d8b71424e87730d3d12b0af14a564329392621dc4296a34d1918e1a20751566895e6e44e5a71411245289c9861a4448578c34644b44e54d53c564535191f44649896a156564dc95334e61c9b94529e2a496aae0b228ea68b1282674a187d0c3464549552bab882a52d30a46533173266464b488926e55d5f14d18e6e431d712861f4ca96f2be2a45fa060ea5746b94d0731ae0de5f8afa06464770a931c4a8aba661ae40c468955c41d4930af96a40c1dc9143c29a4894334453c2545489d16e4dc499432326887311e234af14d16a20c63933272464c34f4bb)))
(br 135
(k 8 25 0x9716e618589152a227a4e4c32ee1dc5aa566743e8b1a3256c256498c30af46c1dc7d16e2ec2fc619590fe2dc5d8e628ca582752b20c548ac89912b30caf8a9142488ae94a9884991e15e2e62653115955ca9a6e4cc30c30caf2be284adaca0af46527050a66264c793110a2fc5cc272509862fd011121dc9587d1591322a4519332722ecb50994dc2d4809572d6614a295d1764545487d2bc30c4c84f0ee4ac5a9514642ec61991272224b48afaf24048d8bc93354c5e54d296464d195114a202a296b2ba4542653724eb29ae09912eb3a4e5f9790ee204aeab257cb889514624ca2a7a5a4a38bb02bd3d30d011522245087d10629503)
(br 141
(k 9 33 0x488488b194226423853c91132989865cc264f509128c2eca90a12ac5a94e2ce14e5d8fa176504488d316a1769888c94625c3c8a91329b89e91224c2aa4acc30b717634d4f156a387a8731562945d89112625c448a12c434c2a4bb12630448947162358464af1734dcc78892e2214b2a2a14951c9891549c29483266232aa89d2322545b9ea1cc8a8b12e611913a3f8b21ea3c83a9655a455493093035555630f520c3d4410b51543d47d26e29e958539762824049094a27a4646b013a3a95e4c8770e6202348498c333a5445a94e2dc5287d0993d45da620f5264ab03487953d4909928e938a788094f2822d459cc34f45e5312421b44a8ab14a0b25882654f1ea15c2e8b10d6294908ab51c3c8350fa2429989ea4e2ec8a922224bf0a496a3045b8ab1864b4b288924e4cc3f9d631653c398a112e20c8a8eb1462a45587596a122938c10a52dcef13302749152429c7a92d12a2c8b70f50d24081a4b72a4608349492ed3d1494841d4ca9791465cc778a529a5044c9495a428d372a21e412e294c31562bc2a4bb16a305190a132a2eca4a621223d43e8b4b2a294890891521a4b2a2a1ea1ea4c8b70d22244a8c1149284186a48f54c42dcbf0a12444ccab14d0a22acbb07318228caf404d7)
(k 8 29 0x18614f266aa9272d2504ba8809625f943152818c72ba2d45b9312b629c8ca424546b8aba86a3a622b28c8972d44557315735c232594b55c4aa9451a64e4085464a2aca244ab94e1324643c9551362249c94f26249ca29462664e4f512a1025288c95748424ca903ba2a24c5f8a32e6294a28d31ea558275152dc4cd491153041ea8c8752ae588a13bc2fa989a915730c608bf1222c49e96b2ba5dcaa94529e29c90939282284808f5119292284588f55cd2b16527223c4895715e2842bd032aa35cb394326e24ca8877a7a4ac9894128aa688a89b95728651c5a8a91064cd031ae2dc5396528a5d84cc58828c4294e618af33a62d19106164a18a128a2446b89d2aa2ed2d))))))))
(br 88
(br 139
(br 184
(br 103
(k 8 26 0x24a5948b20cef2b629a8791b0b219c20cbb1192444954724205e1dc25c9b23c1de2ed0d4cc244b322a0d31dc91a021664649986716c4cc8d95b1662a45d95514c49503080a0658c7789b2ae46c268b350d3b13b1de58c5649ca9e464928812ca5e4aba9e11c8686b1de1cc209630f217ca513b24a434368810fa134b285914e598ac8995544e480936272264a189b51429cb533414e9284d85382da5ea79390ee4ec7504b8f65a94514a09929cad89ca762749522a5788197e2e6514ad8990b21d4aa84893926d2d059147484e09a9082644809652c257424650d592023498914b14b4b451cb7a7e50c4850112157497897aca8c88ca4a2b2ab85749958c24acb892ac62656912d5140fa9292325e6244697925aa08538af25a4bc9290b2de2f89d961454f5)
(br 70
(k 8 31 0x4acca88b15253c908831f4878ad30a6f4b494d1d6a39390bca8e5844190f1252c27796915253c4d92b286a284aab224423c1f4af21e2545b9192b62a4568a129415ea38932322548687788f12a9c892b3a2724653313b2ae4aca12ec30a5285ba8a8090b07921a264548e945412b2ed251825bc4a9852164ccac8d30b2434a6901242c0845415ea392b2729285794a126998ad2162324848aa02618b712a15e5088b1525384643c94a2a4369150a96042c84d12528460aca1654649c92518242d03018a32264508bb2de5041132c6514a7a4aa3899b0a5bd392ea12546450ab65948090b3340a1a325a49f8791d24957556c4654713644cab9b534a40499895b2a454245651422549c88199a3047513b1232ca534b48a6a7ea3861ade11e8d8a725e27e80891a8a4ac4a892a8224a2ce9589b14e4fcb0a2a42cf5)
(br 59
(k 9 26 0xaf49414f58c8195e12a1d4818a525a4951311b25a7a97e0ea304b71891ea8a89c96a22a4d851496925264a69412669d8578952964cc8a96d14a2448c9393a44b50b10d1134cc7a90b27248c9d91556423253889a064544985f1424ec7a92509c8998ea8988aaf646452847a4a46ca78ac9193d44cca3a064b8af8bf15753c819392665a88d92f17e23c7313914f244ad94505925c5291b1ea4946088d9060ba3f91513619c8b1332dc0fa9d8a10f255c958999227788191b16e29cad13b2663a44c96513b4541a4f50554aca694521a4645b9232c652d011011011541dea39132b665c3f8ea4b4958970974bc4ad1508f25a608809391e4226478ce1390c4a703ea321645a92f17e44c9592257986052a769082ca6642c2bd55256504b294521a159294791321454cc4cd6536a9c91b07906758c8d89325643d253341334acc32422b22444c96544ca78809d24e44e48aa1a2728c88a9820af2fc5b92a0753bc8a92d0ad25c4a93624244c44d2d22a858859152cc554cd09d92b30c6691927240cab92d1632764e4898b35944d9790ef2ae26c5b8a72f22fc598ad5152534c24a58c9195f44c818f52965541a55b141484c29471ea25e9d8d259ce08ef32252ca69452b25556923610d4e41c9554cc5149994d069485011392cc28a5bd1331259492a5a24a4e52b12f10353c4ed1326617e968b304b9ea9589da4a0af29466a728c8348951ea2ce96a1605aa5634933454bb)
(br 48
(k 8 28 0x21e13b2c6165255a4a692b2f248c4949095b44c3f8bf2de43c818a729e34cb1a322421ea928955e42269c942276495c11256544649cad216d465670993825d4668a729e5b4b094d1395a491a8624a95a8e05f8cd27ead9792c2929395042945e52124a334ba8f2272a288c89da722cc4d87914e34c5f9574340b751c4fcbf464a28794b44b4869821215cc14a25d392321a51317329c5e45390f17e5043aace242ad8a2a86179294ef1471574e44e8c119a0d43aa561222324e44094a335650b21762fca18c12825145092a19a4c8d594d282484509432d4465c13529983a96942c43515)
(k 9 33 0x232206ac96331a5bc9794b1de3a4ae890a6659cad880aea4342fca39211223d466a821015045a93f5942fd2b1595142ca4642eca951c4d8b328240c74a4a42c30c7a93b454494a12029f8bb28248cab92b1264e49d83d4bf2442f91b0bf2d417ead85f27e24c8088f294404b30fa0ac9ea12e4990351c23d010d61f4568b330c30d0f0c301c97e504a29253d4ab96e2764ac9c8b33ac2b6504bb2564949c8bf2e6176ab90f2361e4ef1032766987a895932564264bf1a61e44ece94544d85144e4a527e8995b1654645e5210bf434a192b145614aa8950bf34c24d150eb2565a861a1e11e5ba661213d41eaa390156451d3913955cb285f07924c4cc8096640c3bc992561f44d99a12606a24ccd0f52fc494d30f55949794327228e4bd03066926232618b516e2fd331365384991521a53ca39432ae4cc9587521e40d0b0d312b0aa2944cd0d30a4fc5a94f4e47a87497927e5844d9390a62dc0490315a43c69a4a1a63352110d42c435012857f1131150e949595332604498750e630c758cd1411265943aaf22f216499206564a698211309f9131a44098d30a1b4338b31deca941484ba8ad38a644a68e91325943d5152564644849594a22aa289d9412ce29c598e91522044c86d136554668ad2862948793f28a9284859512514e4044a89b256348a53221eab2830d3b454495191195340ba595155144045f8a929a2b48a92550451c574a092b29a5150104122c4d99a22a85842d2f27e514a394224a4ec509d224a6086a1552ae4548983a9ea2d46542d15225e5d8a52069094d28aac847856d2f27e8084bc5b8cd15aa0aca5cc53890a8e2ccb387aa5642c4851514b1474842bd3b5545345290b20644cb294727e56456991132554c2a8a22a29e9d89da8a92830cb1a4234c2c8a72ea6145990b15a534b2945256264a107c19a8ca72b492d)))))
(br 178
(br 103
(k 8 20 0x6b28629407534c4949d29a244598a926d4758d01176116448aba861524d886a1e5749c94a1065a8aea069d8295592729689388f1362ccb187753c0d34353b55446c704a38a52025653b2aa1d4cc9850a72d48199a465011dc25d0d2f250cb0840aea34c9c8bf29e4fc2050325a5283b89a0ee36a8a2d22a47492745430a928b19272b240c4d9452769c92d22a28a6151915d0d4264ac91524a1471e44c8b0912bc8a1a322745da1a2c22e8a79d222a29ca92bc575372769288132227680981123564ab99913a4bc9f9550bb58c114a18af30248cc4879102244209912ba40515266102a296115d10258448979504f5)
(br 128
(k 8 27 0x43ca92bd452864fcc496f2ba14aa586685297e818578cd10d2953b05f94a1a8ad0cd34c508d48a54e43346d1369b8464bf1422949d8cd0b72769c86d2ae3a8a2982122614c322a14a2a44c91546c4dc4ed15554464ac8bb282204a28cd3d428abc8ad2e656ca199d36a2f2c8852b820ee408e92d246c9f98933235212217e5489b3322344485d294bc8e91321648a8ad1991b49fa822b2aa8ac8ea059504f530a3048c82294b4e52f0a10452344086d15a20cbf94b2364344348c9764545493f1360c329c449812da2845d94d34c5984e42c91a668ac98243d23)
(br 138
(k 7 21 0x30cf5286235991762dcf51de1127597315a29c4d89292f30c5983495249c2864c88925e494bf5a43d59115524ab08549225b41632eca92ce304619810a950440a8a332868b98a1a4e1ea9196d27613b554a29676a4698bb1a94cc60ab22d2564e9)
(k 9 28 0x565372f2664c295d0abac643cbb8b31194ed250755344dd6112523291892a8223244c418b3122534a095221a2b22a58d11966d2d089a4aaa86691914158cb50b3113494418a12c248c478cd03ba32a28359595048d055c7f2865287517e3bc5a93b11349cad8a18c3434206618bf13952c44c61a4e0bf49c818d350c0ee6190348c4353b0d34dc40ca193b2b65640c5372465da3227e30c779d6286232bc8464bb1a658d371d21a45093b16f6a4b6852a8a2d4c2a9e60420624c2f8bf1d62bc4529a52ca282bd274349d97527e2a4465371a6b084647528a6091b057857a2658c9d9034dc8d927286514ad98129e66886830d0d294548b525aa0896aaa2723b8ef14e56c5f8a93a24dcb190d102528ab0a56546dd1907f6244e454a8210d5e4a1a4e15e4ecc488130ac091b1392322a43093b2645848ca9e3041135e4539672869c9a11415fc509890c26541b5272762048690f29e604cd49415e93840c748f634ccca26226499811433347588ca76276e09570ae8a9294abaf22844e5452824fc8d9555a54710313b5141d46b53b14e9c8bf2b64dc245430ae986499571421131d448a5a1120bb464c313643d0d1395344b486a821a64e4a685d8a144c5b9990bb0c4b09810ad5042eceb2b214144d5713f17e8188ca4e2329d86651920466c3c9592c29689d9525283a8a29de608285392fe654409792b24b555055cbf614338eb14a26c44d5d2c21768c95b2762a4c094114e304409432d407f16e4ed392945a90f1571d4c89812b266a662761332fca78ad2ba4ec778c314ead94d16e49c9793f10308d24a53c8191b24650c938f629c50c9d98659c6356d0c3534ab98109ba86b48a151c2ec910a95144dd99119204224cd2aa504f5))))
(br 160
(br 128
(k 8 37 0x970b497629ea287f0d665cb78a71364fc6785f0bb4dcc18d315d5ccaf28652c9981168997e26c699265d4514aa96933411e554af17e574b088316650cce96d26655d1b0cd28a9588d969132514c302c2959691164cd8f296a29ad3329c84dcb3a5e2b299a2a0994552305b8514aa97614c8d97730657a6e4e45695b2ae5bc3353329648c5597309730c2bc9b0a54fc0ee2644d9231cccf09b2e62b42bd1334c44c8312f26e34c918cd186a782362b537574b99591865551516d50c15ea2a56176236678cd2cd3b0488a52fc08f255450a292a2744c97e48caf1955b425459ca55d45389b08114a618d314533ca18cd40c44c15447815624b099d2ea0b41cd59286ae8a511a534aa857b329b88313629ca7846a8a2baab94b27e2cc574bf13a204488b495933440c5fa5e0975a44e8b34ac2fd3308d30c274990595e4f5)
(k 9 37 0x3a59508a2944e5b533a6042e6a385e54755d2113925424c831952b4099aaa584918ee5351315e5d89099e28e15e9092f29648c418ad53c067a4664ca789318659c5f95ea39552961230b2579274e4ce8811524bc99a8a0ef1393428994d1d22b4d69812c6634678a94cc9b8b50cf654da8af0bb53d3b0bf09785d92e6351319e514b08e955c56a1627614a57a862262f26554719e818998bb0909120d2ca8a92d2ab947157514176869593525a4a19554ec4ece92062b55b1452722baa390b2d22a52b12b28a4342a94f10d51c5d8869324e52d066aaa53c4d87d11e294ca8a3aba4fca192714e11e334cf224ce92d484555591594cc334ad0c20b24e82e9222b24ccb4b32514a688d12d2aa409612164ac4a8993d45e419e40d7925a6e4b998915255c698eb1861ad3d5592da664608b516e20466a8e554ce90b2ce264a295d12a5847492b5d40aa976106334554bb51d2129e0bca26312ad97511334c8189b0cd28ed48bf48423d4f23624293b022429d9b90af19eb49125147481dd5b7046b52b2c216915e55c968b32ec6086d0fa28e24c958351d211c378970b21cc2f86b10629c5993b16e4685999e15e9389b2a416a33932176334ad27219e2ae44c176bc897296c69a132a46d47173624968e92ee53c9d9814352504ec1dc929612246799d4dcab9552ec224c124e24a618a717e26c5984499920c574b48591b55d4c68b333ad685789da6e5484c8890ba1f44d98d2ae6f4b08a91272bc9da8615d32a604671768687a8cf244654549ad56412528e5fc4a8972ae3d48f0fe2867797634c538cf089264938b310626c618911a95648d08d35255cc699d2aa1ead69252b515))
(br 146
(k 0 0 0x0)
(br 166
(br 134
(k 8 24 0x5790f1d4479768c92b5d4575610826d46655534a4e42ea2d41d53b5649c9611345d49dbaa32a2289dada21e15e618bb25e46db909da8e2244d8af17e4986553b4cc09ac592b17e44cb0a022b22d4758932564ccadaae0c32ae5795b0af134b188b18234c4e4cf266a2830c7713b33c2d52711a19e5d8b0926186a2b0224e4acb0867af223649cbf0cf2569c867a5e15933d5b0618ee99857926276698ab8312b6584c09761228c94a2b211649a160754e485861b02404a1)
(br 144
(k 7 19 0x2d4c293325a704ad9613125d42ec2bc938529af4ec818bf51c968b1aea6342946693b405190a52dc224490a19012945b9891e43345a8bb28423c509014e44045cd1921659875654268b5332274b08b317e1f43c8910b3564ad8ac9de2e6a18acb024b5550a517e2066792d13b404a9)
(k 9 35 0x13724e8180c4a3a02101155191a650c598c12340c4cf0ba2324ac465852da50cad99a17305919a2fc9b9594e418a8e1f43045fa0627415e8c99e5a8a28cf5d4514a11134cc093b0a4cc95901166105392f2229612b65281f4699892de48ca791314224499a8a2752d14720256cc49610bb5e46989125655c998a11d44053b0cd554c0857451cb50a3a4e4dc96a0625abc8a392d24c4884d464aa93311356450957014ac288aa39b51425e4aa863d4713740cbc8b226c5f89ba664ac96a721d2c0b321034dd5d16e35e9f94b12e1ec2c8eb1662ba5a8bf24e20c49c9118626e5d92d10158c3352f2da4ec6252b464c081892b5a4aa825a5dab646cab9272fe4bc9f8312b250caa8791325a4b1b324ccf503c855176528892ea1349595b2d21844c9010f528646c3d45d89148c959731d433d2f13924cc09571424ec99808f29e4ad392865e4b08f56e4a516e23241899a1e14aad844a0249c508c12ea26430981614968592aa2742e83a051cf55745d8a71a652cbb8a52b61eaa28eb31e58c87880a564bc9387a9373324bc938d333c59ca185da6e43ca2849a560555155b1d62de56cb38b349d8502ca8e56d2d46428e2c9d21011765e4ba96324e7aad255c9d933302555c1033c3e94a2fc4d95b09a2d4978eb13717e2dc9d92b0f24fc979ea4b5191191de4984882fd1916a43cab93b206a3a4e232609552665486785928e1843b8a113a1543a98542c3328c85b28e50c2945d8cf40c4645911226c2cd0f256322b989baba27680824e81b724acb9ada19ec28818eb5a44ec9689b21e3349308084ba0649d19256664548cd3d4c08e9147554ab93321628481)))
(br 70
(k 8 23 0x822a45689b27e4355d1a642cad92727630c8a9390b257897a1a2b45991524621a286699154ec4558108aace4fc5997f286ab8464bb3d4938869190bb3d481877a662325847aa766184646790f25e3acbb1222bcab952a2821e618af2aea29150bb3d41dc4b8a722c930ea0a3a8a8697315a4e4c2867a0624c2668c9032ecad9812166941f5011ea5286155d6341194dc5694727e4555b2e655c97867a763a49390b18634d751952ea306a29152ae60815d464454dca198127655cb994f1361b48595b1221543a9ad332204ba99a2aea388c99e294599b92e634cc088ca0615ace89321645575119574c28568ba9190e65d8b713629c5999d2f252c9f92f2661d45d4833d46e5130ba93b3d4598cf14e54856c7930a4fc3a9952264dca78bb0b233d0119a4e521)
(br 82
(k 8 33 0x3cada42ca593327e58c9191e24ea180d5011de26cb199e2d40eac59432fc2fc3c8fa1015d45bb0a186568b3034aea6981a99a12f0d4bb25a908413220a44a83388f2c66442089b2d249c4b4bf2a42bc67853c7a9b94849b92f2ce50c4a99d404a38d6a5a49c187404771a62d4a18cf4cd1905fa6e2969998d16e6a44dd6f1474fc5795725e1e450c830f52b4c893b216ae85f8cf43c43c818968af58c8588ca8e26e8098106255d450969270ce674b58d32ae4bd952fe25a6784b8af2ae49c4595b30224c968d35144b50b1761025aa1a32a4fc6989525a40c0d4f51021d4d58b519a33c1a47aac62c287896882644998ad1765a449020234adad282289513a0e43c8cf33ac287b15a6c42555d15d2443a96f25a9c8ab9032762bcb78b532a58ccc89d0fa0c45485f95a43c48d0d10256c3a975216404e9)
(br 26
(k 8 29 0x3e976334051ca93d47d25e25e57aba4ec3c82d07b3345686d464ab99924e1af15e478832462ac698911360bf19e15e4dd472162068085f8ef55caaaea51d2750c6693f2c233c5b89b2bcab98d2265745694b2664ed7b05faaa6349d823a6648c3e8aa99a2aa3383c95a0f64e8bb04756c4d9ea9085792a3a47504dd5d2556d0a590f1d50d14727633c1f4618aaa6626d2117556c20d0d11355c8184913b3a46090b2d4464550348ee4643c9611362445685526640c54a8a0188bd93f4855532a49c751612bc9196d16a64426c9514355c749b9127514ae8a94542bd39)
(k 9 32 0x2d426ea5805a9d94b11e5e4b68ee90830cf54fc13a7a99e55c0fa7a8e9206a1b5a42c2ba58c808eb0b53325e35a938d680b5ad4051515d43c44c859432665cd5511928e53c8793f15e4ec3d5232864ccab9272540bb5d5194344646ac7a88a968408574539ea3044bccf14b24c51d2d1363e8484b3902418491d203e114969520ce2a8790c317653c2ec7b24430d0f0772b425a908cd1de5acbf92f17f24c5795b21e24444d011d2678bf16629c4b96f29e304b48d327e3344d90f12256c7598915e9b8ad276aa8898b549c4b46d03b87794b2ec5d55b15d2bc1fd3321e4fc5d52f25a8c85792d33c1dc9113319e4d8b49d611951cbf90f49caa92a12d2ba49cb194b09551d194344fca79371ea4050b22aca85a5b910d08a4dcb989529e3ac4d96a404968c319a5553914718655c8990d0bb1754649690d17e44cab8caa960a75d55b1dc2023ba5e2769f943096a6e50c8193b1363a4409632ae4bc11eb795b20229c6687313613657a421475d480a1a678baa1611951c5d867943484749614cc3ac4345d9432ba1768c97f07740475aea44c669222425d465d4f31a2ec4656f21634ea389bace26ea18e9322b48b1842d2d5d5270bf87725e42cab8bb3d49d8491d2164a192d2b424eba95d43c1068c8a3a0650cc895b2c21242c97517655c858e92d419d4dc808cd5d49996722650c938991d23d4c895d21acc86556145429e938ada2650c585152024fc25a11e9f96f29e44c50d47484334a712f4541dcc3132644f5077286b980fe1cc4c99e44c618eb176644f54cc748b19754ed55057aaa4ed391d41868189115e454ab834c1dc6d2322fd9513248c48a1a0956552d1190941f44a9360c314e2fd0327648cab88c8b24b4488aa13715e4ed19286b48ad195101464cd0150f6334cf1ea4e545)))))))))
(br 133
(br 184
(k 8 33 0x264b715a1969986598638cbf8932865a4748b529e59c539031331154fc999321e41ec4887d4b43b8b52d21365494b1d25f90d1460b70fa51caea264545a8c30d25d844cbf34c26d230c31a650847854976ab88695714634c5a8a90f25454f0898f54b49e89b1d22841d50d1221f45a91559c71844d2d50c34c86896946539031133052f053cb722a619431c60cb44d3f27a2a521075829a1222e8754f44e9892fcab8a32a21328a9ea0ba3e9210c35a52f2c21e453d0d16632ca18e946c1d29fa562062d44f4bf29e2dc3c89e9968785092119629c3c8f528a6681325753d20250c8a9553d4b4881a424cc8d85aa1a32c3c8a91d243ccf)
(k 9 30 0x32c939451d65f91557c44c4da5a07e2fc409ea13325a52c8d94f1d649c0d20fe2eb321f4968b512a7a87aa060c34bd0d2fc468cd264ab8618ae97e4049686d21a2345496e13e2fa254348a333e6244095d3d45d96910d2945549b1961324545292208148cb686d0b25e486995196555011372a449d2d1d2678234528ee16c8d8a28f2264b08a91131965f8a10cd33c515030cf30a52c8d9610f2514ae9513d426eb995727a40c548f551c294a29991425445aa7e226958132a0a7a284658cc952938585790f517e8083eaaa30c49ca094e0942a84caa2152cc89d1029685b833cf516a285270b7404574bf28ab482d4898593322944e88b49c618eb19a4cca197327e4bc44c31372584508930f24b521534434978590fa2448191b25629cb193f1d62aa938cf1022c2cc8cd0cd48449c484cd5a4604991693d4968ea24e30d0f12d12d0772ec698c119a5b81325b8b512a26c478c1176404a1aae3486310d57c16a29a2d4318a30ea38c9b94e2be9994f2824852711e6587193d1962550310d24222696b0608696e969132424b8938cb45448c404c2a5e7a8a68939551869e90d2ea50c49d2f28a67440d371d615f28e4fd5527a0691328692a21ab094513f60ca68a91134852d113127434a50c3554ba97f26e9396b2a224ea594114a54c4c8b526651cae8a6a4224ea794360434c458a72ba3ac5a94329e4cc659215cc1d5151130d49614553f30a574505791156445d94f29a7a8938b1a065049b8a51d6674c79432e6574e913f2064dca790d2ce51d012fc6644b53d13d12e234952e648c4f57f1955145fdad30a55c3b8b3a062eca795d1d21f4a190d12d294255011271ea66849d03484cf0aa86589517e2a4b50cd26ca288b4f432cc32021f452a1e0cb4dc8790d24255c5748784f9ea4dc6990d206484539574bc758cd24d59))
(br 145
(br 119
(k 9 34 0x19951c3789516a30c08f1f5132c63aca287919c4889f07d22c0fa3389f2543589e8c32424349c9190ba2b8a5119534448518c32d4534a10b5122b2a8e23269849463c7d14243d4707d2d44d99a0ce23c4c9151ec2323344887951c6992b2424548da6e57824a57986534488952362d4119494af2b2514869333026694e14529e28ab291b0f621a529812bc4a9412666ac8aa4e0a218c43c8ab021424f8668b615e1e49915a20cb717107d23207d30c9916a0a2668619a62844a86694e0f24e4488c6578698c22ca938d204487d0c660844a1e28aa696510f23c958a12bc22a44c908632bc9b122294598a704531e2949091902c95e15489335830e92722860592865e44fa7a594a887929a674baab22ca8c8a10fa294485270cd4dc58d3f11525450caca1a14e3343e9a604f11e674a99430fe44ca785721e6192228e95829cc31a62844a90f4e414f51c8789f5c42290d26e50cc48c12729295e3a86182ba8c9710a2484c09732ea2542ba61a2a494a8869a56a38564c3226a08a6a8a2dc8d89f21e4dc4f41d56321a4dc3c84fa8a27a87886a4e0d69591b30423d392bc4949e92f2665043052b2ca49c9c8ad10629c488a518c7708989f256609272ac6782655d29e494a895b28221a998d31253466c4a18eb2824cc71a7215d43c69a7a21a9393713921a9091b1272365644893d272678899520b18d25b85b98224405b13645a663394d0a29863b819eac939694da97529a9f83793313e9392b03ba9e578a39a64dc58d1b16527a92a329d85a84853f286574bc8eb13e4ec9994b564b2945122334a794d26e494c492b16f0ae8ac9325e45282594e3166788151c4a93715a53c48a7e28cb28eb24e08d3343f8a32fe254cc8914cc07d30d7119a1142c93b26e514c29334941fcb346416a2445699925658c4a9214648902c99e4ac5593b29a584bc97124aa0848a362a4f5)
(br 103
(k 9 28 0x12711b2f25145849f95949d3d0bb5443987d0af232868a6aae24ea08aea7216a908a794d0fa5b49c9412b2615010754b419626caf4942024dca08b524a4b457a7629c9c92710659ca195b2b226ca294a21e2ccb395b2861012ca50d3b1a45a9453526649c9591362025399a3d459cab8a7897a324f8b724e11b29cb2a32484ac9412669383393e55c9693b0a753c5e53712711c3d56717b23659cba95b25a5049289d2ae22ca59331dc2bc50c8d8a1ade67c2d44aa4e2043687919ca78579162764f92d13a4cd0d14a0b646cb70f523d4707a94f27c73121019d3f26e2dc9d957574538aca9e4f4f514d4344a8a525a5042bca94044644652725a2749d95720c49c599432ba5e4928cd28a5c44a89d25a55cac9414e416aac951272334928831664043ba1e7180b6a392d3d4488238ce99a2bc1a98b08f4f43d45512a124928bca4e19c9c8404a311e4fc3d418caf19cab89524a49c9cace19a868a396a14f5e44a9592724f4c590d514a71711740b511e20266a9e5393914c43408b27e6694e3d4bc84b0e62748f1524e45194a0793d48c8cd0a62ce938d611251d3b03195e11e27423c8b09258c698b50892ec9289f3161642990d15ea797328a20c9c85d21e3b89e8a92723160d693893a728c8538d21461dc8f14f6744f56704695e245010a711c1127a8fa1eaab92521a43ccb40c50c4ed0f24e3d515)
(br 135
(k 8 24 0x97939266454928b315a4f45188b07d32c1dc911360ee6086693219644c6696719c29ea286194a13932c3e89929e254239751d44cd15059c6732c50a7a1471862cd7113a114be8a50ea92853d3b24a264998a114a3b91e27a434b38a918220c5d95b13d13266861a4a2545a8a794a1dd030cd1964ed27011aa29829293d2ba2449589eb3219a5a8449964ec38c9593d29a5482d42ca7a5e44f54f5644f50103195932c3b95f2762644e86596a8a86688996a16a3b93b2022844ac952f29c89e91524a4ac9c9760bfa26404af93d0f64548f0822843e94f11543455d2b30c59c9e8668cb4e45489929e9395e182448e924a4cc9f93915261449515352152a291e0ea53c950af49c208a694a2b429e9d8af14a1d4a693926c3045b0af29e4944d99a07719a899271364948311311330ca11731422543b9660b55642be9ea725d41a51524a5e43a58113b4349389288b5141a430d39404574a932cb7)
(br 91
(k 9 31 0x80854d470f64b44f88315916a15ea09768983a94252c99817d1311e4343f91927e27e2267193d22a56c9094f23258caf30c14aa7a3623211e4042c8672bcf51461422264791b1ea454eb1130a14f4518f518c534969a61d64d8a705910123c2d88315a564538eb3342d4af14a26450852a028d89516632c53853d4d166668d32ae14a435410f54fcbf89dac627c5345e53d04ca02a08a3a1a8993308ca26435451192b459cae95130a5144f90d4940ae99a5b54d13a23c4a9252bc5090134e28cafa7227a464ab8a39964e4869531a62cc538a319a4cd591012369081824ca8254420228d3b6242a9192da132a293314e2cc749a710157d150579821166690d2664d87a8a316a2544d9452a24f48a88c95e0de5d9391424cc699d69b819c8988995f32c464a9a36a38534c34e4514a3a8212a44cab94125a608899594549984d9d61161324e95a1472ae3d4b28ad27259c5986f44c44ccd2be2849993b27d27)
(k 9 33 0x2c61dcbc8891d42697328229428e3aa065388d8ce28e6086b0cd17946d37053a9e4f481922254a285396a232a886693629a4f93914734c92830c8f2ec49430c8da9eaf91515656ca192b0c30a39863b9630e618c11951c773044d8530de1329287aaf603e97628a4b48a986132928ee26d5707757c0465d8808c6176ab8532ac1d41dc479861828a9652f65fc4712506730d3d1471860ceaba7e1152ed370671866984c96a26e13916469a8e404a895328a0b2ab98928211e2290d3344041523e976136378ac8ea18cd394f15d1308695751c132618c10c34944f8b519a4fc6657f27a1769b8ab8cd4ac30c9144c504448a925a464f516f0cd434a71432b24fc7aaee232404564cd4840ae86a9e0631861cd4f46ce3044ccb4e48d94f20603ea9e4b49128a4ec05132d4d0fa4ec869862542ae40cc0b0a694ba93b14d50cb28a5564c18ab0659c6464528f51d4196b2a361422accd14f2b24ca8e1964f82be4647aa8e4fca791b38c559832ce56c4f87490d15a2844a8a51ea484c1a064b49b83343a8a140c5351b306254afa7a2324c881a722cc46c132294b2a06a682bd19242718ad30ca711312a514c11210b22b4598e913230c6093b0cb40d4110d19a204748a916a2cc434c323299859cc387513629caf2be55c419331ea2b49d9654552712d1763342bd4712a4547a814729c752e215c9fa9e4547a92b0a217c479861824ccb527634ceb)))))
(br 157
(br 119
(k 9 24 0x15103f25ec593708b12e938a2a7a1c6b38c1a4a24a47823cc319a3043b8b70bb3a44992128e998ac9712725b4bb925182584a2b3a2cc2e657c4b8929825788caa212555d7b25e15eb39770972dc559211825b49c95b12253ca693a28259c488672b65644b95e356958e914d54423c5a94d1123a4b28c15bc5bd192ec4e49f9161822ec9e9210bb55c5484da722aa66a661654e455c418774944cc9cab26ecbb89293a142a68a1a425044ccb792e232555511334f4284b334d130998b74649b8959334e4205270b2ab236857952256aea1e0b649c478a897622c9b94733c58c2841ea349522245c57d0aa2d2a094d0af4644647d1194cc4889994a27a7489baa22423d492b125d85d94133c2ca9e8b8ad2122a097d29a33c3c98955416e89a1e1775442d53d26e5844f52508a1b44095d26624aa089994a594a19553351b0484e30c351d270c3534aa8ad9761868793908ca5eb8857a9e2de5ec8795528a594a3a26272ae8979a65442644490f4cc38c515335040fa464bb19e1a43c8992aa1c6418912668d8594a8a32504c11412724bc99a4a0ab9768989f27251c4896f2ea544ac9632964644650f26e3ac5784ccc315e9389b95712259c9392546c46ccf3a50d)
(br 135
(k 8 28 0x4cc1f4cb1869390129e44c9795756c5991328e55cbe8a529a4dc8198b33a29a26c8995743455d7513722a5ed6b0b5a2aaa899a9e19655cbf8af2ea5549794f30d5913729eb48ac91512a5a4ab9892fa55497aa20ada4ea68aca5e4dd450a89331134bcb0a1a9c82dd3312e284ab98b25e5546197329e7053f11324e1532f68c9511472aaaca66159435370a909d32c5096a266a78aca7e4e5651371591669e90d12f56c6598b29e554b09015742bab28a912a29a6bd1946c404ba9451963346188693249cb48a92725549ea561334f4b494d2ba2442dccb1862944f9452c24e45dc5653301a533274a696e2c29c84e9228984fd132ee5984d95e21aab8a68ab96a1e4308cd0c1264434c32729585cc7719aa384e50d53c4bc9c99e35e32c6a4a91553a43e8cd14a55d1b052a9a184ac89931e4cc2d85d9661f458ca792a2566685999e29a32cb546571)
(br 103
(k 8 33 0x1122a48c95d15e1bc4c9752aa28e5a8bb46c5c4b28a549414a809d221aa293d1014e411e8c9374b424a8cace0e34655b0719190d6528528fa3a4a292f50c2a4ae93d28a2d49102dc3395e4645d9430ea2d448a364a8748912729989284795526e504ae90d2865951b2d24e4cd071a32ac8a79253d429438d191224181749794740c2da2454f09128e7a92f1c6494225410a55dc8f27e2bc5b852a6e9085d966147434504b2a8646c23671a323a420c7d2aa28e2f8aaa6e2cc998f513e9384649090d624b89332d24941565793751c494e932c15eb285da828a89b)
(k 9 33 0x2ae2025045a851a9a19c4c8770f50d23a8a5142254568b310d15a2cccd2428d82f92534c4b4e90b8a7a35e2ae2d4ae8c110146d415a44050d28230c5b8c127a264a189b404e90a52023d441ab652c3d474a5a16e5755102550150444cc340c2bc404c325a5444a8b51369c88682da724f42799a17614128a1f49b97657a4a16e9085d8b712e8c8aa857486a265ccb89632ca25cb591916a5d8831ea1ea274b998652c5189b2868a8749192422949285b0f22747a89b12e5683e8479864dca08a512a2d44d9220b70bb14a4184715b25cbda2654444d3d0af5bca1889a6e4848189334d2f0d3023cbb1671f457c4185b1a624c4d9860ee5681f4bb13620c568d330481886a6e0b730c9709b5547a85796a97921116898cd56446c5b8b33ac55c61d0d27a4e45756f1d658ca097726e26e8c9214ac29a8d9962365a48c91524a4847595951c4649c9592ca58cb98911062b49689b1ea4946688d92512a4b4e315219a80880a0648475a7e0ac8d22646695144c4493921a4948c8a11d252c294d32c64842d8a31d69982bccb2ca40c58ca38af30c9c9332b24ac2dccd49c434718a89590932e215c06f2244a95e22a3e8c111e5d82bd414047185aade2321bd330ab95e2448c99a1333353f1250fa2a2ab89708e12c4189927a69a5e8983ba4e2cc758c199651c9f))))
(br 184
(br 119
(k 8 32 0x1f46181e4cd2562eca88672c62345b89293a244ad89b3a4668bf0f22641dc970a55345153944d570bb52c9f84b9a628c454a6a362a49e91909922a22a7494d272122335631154345484b94a0bb44c668bf46445458d7328c2944cd151572fc4ca362322749511b2d458c8d91529c4344c8572722548c89734c44c339364988c9394844540ce2f81d1a63a4ce9551c65449328652c9fab21364ac509d61594542648aa261228c8ad11b334558b393e0fe2a54d1632aa4544789f28e5647596e55c9588da421324642323f9151362b453a7e6194511550450c50c9749427c7192b2aa4f47595b22a50c5489d28c286a599e284f5)
(br 135
(k 8 24 0x2c640c5e4ac99a55433493077494bf8dc92e2a29589522a0ee50892aae0928719322ec5b19e578a10c24049e93912b1bc1f53305297e6186192b25c2ae4e4e33344354d5145b8b18b19572aa57ab60cd122665631794f4b794d30a2e68c8adad24048a8a51523a4a897f2ce4e4aaaca6092b13a25cad96b0914f49c93330a6748196513d3344cca50954643048c93d2a25ad1508a9324e5671571bc50851c790f62844989f1652a2514991512b6b484ca661545293d07b09b55c611792d24e8a2a2a07d3351909b11a7486f494144a6852a0628446c5f8ea55c5455d01929a2749e93912e579760cd4945d93d17e4ccb712520608f40c9706715440d6725605128a1d57955c55cb290d45416c9c94a0bf19d8f0a533e5142a919534454b730d13)
(br 103
(k 5 16 0x14f08194a5a47487d4054f46c969452ce2fc928f52b626c8a919)
(br 149
(k 7 26 0x1630a797e19c54b1e1151255142d29293e34d571253342fd6b0af30c4355d29a236a082ea7a898ab9156742bd391972ee8c8a295e27caf99731a56ca990127a4e48da265ac8c95d09fa8ea097712e2baa68b55cc5cd2103e89b46438c9294515255c4b8b512a4048a9327a88988997d2fc2f89f1c626c338772ee2aeb18cd2422d4a18a11ea498ab85a9ea53857919242574aa91513e24c608cd1ea4f4eb)
(br 138
(k 7 25 0xb65789e90d505471325049e93f1572fc4d8832f62b4b2a4a282494bd93e126bb85786f25c58d6b02d8ee234bd93f30e20c4d97711e2742385f92e5943498615e5b8499194cd130a08bb0f2244549592ca2b48c96f2364fcb593344d670bf27a758a705fab2514a894b1d6316ad94124a27c2fd551222d4348a714659c549ea0bf2ca5789b14e69921)
(br 129
(k 8 26 0xbb4b4ae93f13614a3d51b11b1d4748a92d29e95914d434a58a6a5a5f9391134cc4f4a10bf5442c61a56534c1134044c93926634c53ace4f450a8a17e29ce30c303aa2634c748ad14e514a897ebb838d391d2264548eb2d25bcba9512ca59c7aaae2b25e4999412722a469a4227a3d4549911d2404508e321a59d4305290d09e19ca089d08e29cc313d34c7a92d2862ac71a8e2ae3d4c38a11a65443794714e17e5446993d28e29cb28f553c9f13d2366687a9332862ec718cd2d40a955d1316a30c569332429283a85687d44cc1)
(br 93
(k 7 18 0xe321a3e86f2365dc4b9510755943083ea4a4cd1305921a2264949c9772bc5a9672fc2d24e4af3342dc579d60b72b230c578292aa5a42bce914210d3a47d05b9d280a2628a53ca6933122564418b51d654aae2ca2ca5fa86157026a665b95344c515250c223261939142226869434b429521)
(k 9 36 0x15e3ac6a43e94b29a2b4c4854c618b2254b395d2c62b4a587d5e4f51195445cc618954b45552112d4cc8097e186a0896aae15f2bc58c25cf515a20c5b9572e638cbf0fa1e4a882c654cf50c6a39011465cd19266a782dce35dc30c4644c9550d623c318912bc3c8a30592a43d4b529c17ea78e32e6674b394125a5281a53d30417ea78eb2ae254e90a7a9a4b4a59772823a4518952aa5cc4b8b72ae304998934341993d4ba8b51022954d2665444053d2ca2b44989121a504419573344e4928350ea1dcb494d0724642b23a8f65aca79392bc2bca19570af4349151c3085792612a80892a5a26c534ab83aaaaa884992d4cc4945e54721a534ac93d13d5042bc9307d4ccc10af2dc2a2ab8a91bc075122154af2862dc4d97e2b2348951522942fc7d0af49453c790994349c855d2d0d61ec498ad1369993a086a365f8c10770fa0ee5ec8f2860755bd0d11a14755d7316e1ac03e5babe1bcaf09697e998aa95a1ea4189b0af24cc315d1364e44b5330f60fe2fcc3126126608ab5dc2ae1dc254911ea5f92523224a548ab9562bc3583b8a91f44c8e60ea15e4350127e274548ab23226c9c89115a20c3051b59c27a2bc969332865f96712625a3e9193ac26655cc30721dc2f86b1062442d89315a12d1222bc7516e5448089315a27430c550722aa3d55715d4349c836a8a07930ca504ca663185e5571794cd251525f8950a92021329290d12a4e455a8216e3792e07a9d6434bf1522942985f8534cc3ac7d1262bcb385fa4a1fc9f03a9250bca4a3d557272294af1264042de3d9390da8c87aa823ac4893333419c1268098620c5689f2721cc7589112e4cc4e8753a51303a8f54f4869570af4949694b1134cca18e912d23650c868952964cce31462d4908eb28409a4e43c9190d25646689685b94217cb391912219caf18215e6189993d2fc55a2617e17e5794f2324b8ab9364344992103b29cd3))))))))
(br 166
(k 9 29 0x2d24e42bd592422aa2b21229c8a1a7a21a8c8cc94e578ac88a05fb3257aca0b2a323349c9592bd5d1593bc2ea57a42272484eb1212724f50316524240481a5a11225aaa919204404ac9134cc4b4a11d4548135136141d22725d92b12234c5f85d44c3a4c49392564cd0f102284b49510304af434998cf24ea09430af4b45a48788d24e5485399aa285f8e92565a4a89392823ac25a9c90d30c44d190b9986464578eb26e5b8508c21422fc758a720624ca1a6617e29d270312427781e4a143c43449d1b21e3bccf1390af4647788ca1e2ec204e91414cc57c40a5a2a5651792024cc878612b2464cd29443c938acaae17e5cc57ab214cbd89f266869270af304408ef16e272ab85cd5956c1264cd590fe25c4095d2d2464bb2a28988c88cae65451b0e95045081894a0b246c5389b28633c449274843320c58f16e4cc679270a155c538ef286204a092133430e335992663bce0861b2a574408312d2544a194f28229565026466a1eb193329e4ac53c4096946ca185f9550c2af25a4a794132ab28810d650d130cd15e18843c8d8b25089b4f45484d89a174bf1522044f87b26e2245392128e106679431333a433c7d18246cb4941139594484a50af2842a4bb10f22666a06139106898b2a327596a0910498910b25f88d9273344ba8e24e4f83356324e30c8db3233275853caf286958519028c9032aa30a809331594f4a284ca8233cf5)
(br 178
(br 103
(k 6 16 0x25a5a54f46c74844a1e5444dd392b623c49cbf28621e9288d9de15e544929591de5751904ca1e4d915159127464f5)
(br 135
(k 7 22 0x4048a8aca321392f25f91909e514bcab2704ad9192a24dc9396a4047485fa2a28a2b28aa1a1866088a95215e5b9320ea9286194a28a508275132f22d49c8892b61dd5f13926e16a5e4ac9454f443493142294c28afa024cc9299a13d28a899592324e4bb)
(k 9 30 0xae95e55cc49011194b4aa82f69e92744d590b19014b50d14221a465791513bc2cea8a2a2b240503119494b481a4bb1371011d4c2879126274bf08955425cad08caba1b44b4592440d24cc8c8f544c9f07529c3ac3acbb11930cef02b519282cc8a149c5e48ca1a1332a252915122748465251135449391b2aa404b71792826985a55d5149cabe0bf2028d9521ea1e4868310898ea1341ec1d12640c9c95e0912d46115d3bc4485a8613824e48d889922404b495125a4645903a95e1e88693621a9382d444cf5136a09391126447498925a5a4a89252322e84895a226434418b53aa6249c9791d25448d92527426c6d1132ba0695644650d142544244509634e4751413d406916513232545150a32ae284ef1034940eaac9393825045a9252329398622a3d4174af51423c26e225152025448c97e284819d625a25a2dc8a9c1122464a2a263bc929a627a115164ae849cb54655914240c8685aa4a404a892d272c284891b16a2327a92d2a49911b1de564c1057a364546985688ca8e05920c5787b1d249ca8a8e2dc7528a5ec5692d26451d670da186408a395213aaf85fa1a898c109715a81824a4c96944c8d95155406730d1b1c62fca704347513a4fca191524e514a085914a38caa9371ea2a4af244206244ad9512826f4c2a26564538a528a9c8538751413d49c88123261430c8d94a13f44c53a2a808579762b2464448a10f528c4b89127224c464bb1a646c868c13bc6303b8ab93224c818d31424043c81653911a0ec5294308a494498bb04557c3183aa0234c4d83128a132a095e28286a2646cac99a0a922a4e48c9770771eaae8aba1a18450d4515740cb383b9de06d1d48aa4e5f87792e22a608d48f5282544868a0a4e9283a925334574b505fa36538810af34cab)))
(br 80
(k 0 0 0x0)
(br 172
(k 9 39 0xe32bc2fc4355311a294a097b10d4549927a2444f9372a24e4b196b0a99392fc3e96a2ac5489514717eae8a501f27a4e4a88ea2baa084baf613230cb70608bf30e4c8ab28626d3f10d1434f4d30d31375cd9d0a39412a65ec7d2a24f451cc32725d95e17e99a262a22e65da9e1c69383d8cc926668a29152d65744542645ecc309f34e3045d891254c8a7a21a5a8a08fa674b3a261a615e8793627a1a4ab14a27a6684f5132be4352715128e5e49393d28274844ca99329b844caf16a9c83aa9e0a0a7a28286939176898cd40457c5fa6652d5714e2660ee4e43e97921a59c55aae52c518d329e334938a93bc1322fcaf3ac0e653c9999130a898b523229c4f94b2ba2860aa97e3bc592ba2b51311a2044a92e186464e309d27a2d4a08c33ac5182653d2a652cb18e32323ac578a52a428c3f88d2a656ca393f2ea164cd1332acf51a92f23a44890d14a28a5794b133464ad93929e49ca190133c05d952ca81dd952dc578bc95b43432a2acb78bf27aaa8aa32a5295144c538cf2ea3d52d0590559de57c8a8d333a33c5da3250c9b8e321a4045795748426459d0d29e27abc901332544699751563d4a08505792021f4ce9672ba0af5150d12234c4f4c319954462cce9670fa574552fa1869c8434bf1825a88694a898bc8ea15224e5f8cf4b42ac938cd16a4049b94e09b95e3a96f1d64cc51d270755cc4d8d310d33411e3a97e5f455a4219e3349389b9762fcc89452a2435430b517e57c878753a503)
(k 8 27 0x95a3604ab2a6089d0fa4347d27a4544d88313e40c9c92d15a27a8097e1552fc2d05796e46a262ea128ef0cc95528649d1530c454aa9d60af434b48ef15226c8a92707a2546196a0ba4549105aa1a514ae99a10144c5543a50d5e4529512d22064355d2ea22640ceb058cbf6545ba5a2d2a29392561034f52713d49490855d131d6674b4a2aaf80bf1dc468bb2bc182578ad4943048a95e24cbb0fe12b2bd2527e5447d0af46c515330c6a1a9682747d27c51d2744c44c9112b25c24a2663e94528e25ca1a2649c6097540c9082bcbf2067581826a4418ad1324e45489155c8d93f24e898eb3bc0ce899a61765a849499334ab05a8a922a4b51b25631e939250a515e53d2129c2648185a89914a21a92969334548e925a236495272722c67789b22a514cf0af02d48a9756544484d122234992a26e4c48456649686915633c9588119a19e908ccaba494f5))))))))))
(br 160
(br 76
(br 133
(br 122
(k 8 31 0x16abc95724650d1529e49c2466792738c9b88f01acd112e5f92207f27c9194d29e5e58914644c27ca715d13f344b30bc96a6185ba0224e2fd170818eb2fc5a88b88a48c9389112a234ad13d1374544c42dc7f2fc518912662cc679a60bf3446792722e184c4a5a28e204a504c46d6544bcb694329e20c5a88126e33c599232aaac9a922e404b893a0b74f48999a24e9584f937131554c099d1151a2ba85ed2f594a684fa7a26e518cd09196aae94f20655c2fc979572469983353d04f9952ce5f93a938a513114a33c5194311e25cab8812ba34c6692324424e4f966059274698a64bc8194326653c2f97e24e898b509d30c498a514e2444088d12a224228cd2b456c6793d2c648c518b312240ca69432a653cae9575c44cc91a0222a1064b8a519e2d4598eb1014cc9394d19a8b83445fa5e2448ba5a27a95b3227a13d2fc898e327c4f48a8cd51c4789896656ca1893a6e30cae92b22e5c569)
(k 9 28 0x25c538c7049a262cc5b9432a645c3e819cbf1462cc4d92318e0ce6889f434594e921417e22ca51263446193340448c8b8913343ad4f0d117e2945a8e329e5b4748c119a30d3f12f10d1264fca78d118258c4794322e758b299a48d1b0a533c4dca2a4e24e09f59537604059ace938c728e52ca7893a46246b884889346caeaca2548a9014f40b71a625c2dd131d62752f15216e938e309123645c8995d27e21c4d8eb22a2948697e1d649c8b96a23c4f4e91272cc6088ba86b290622645c538eb1a22542290111e1cc4d98114a334ad12718e18e668918eb29e4cc8a91b4349f863a6e50c435170618a7294719432aa26c9e89f29e4fc9991740421a5b9a227e404910c72a449c6196622e294669a630449c8d89399a67880880a2e4985642d16a2446691b0c329444d230a553ca193f2b5570c712f4352b0eb086ab64f4489754bc9f91b16614a34431ca91822ccaf95312f14a27ca98b290a5fa2650c938a3a5610115a49d950c21ac5392a0b9ab244c9116e20cad89515a8b80e430a1a2a431cb38d31864350124e4ad4519e96807751c8986931c4ad2712727417c9329a96863a5e2965a89fb6a13a9b84eb0218e8a8a6aaa1346794f4c44b4a395b13657ca994b19a20cabace869372663a431c96a622629e85753728a55c67aea2d4aa8e327e53ca1814a2d52f27ecb9812464b4b794326e57cab94719a8d86885549113d2d429c9508e1227187d0a93a45292d2fc29ccd28a19aa38c749c48c2fd2730414a33d0145d03))
(br 139
(br 128
(k 8 32 0x4a825d2315a5791312c448731161fc2e87d2aa2ac2aa2bcf529e2ac2293a13312d1506117e5282bdbb2cc2951b04b8af30d570bf255ab0bf2142fc4349d24c46c308852dc53c9f8af4ec1452fc59913186259a609711e9988997e58c0ce6896e55c4a89d8b334c2fc9b15727e5289da36bf84990315e63817e819372b655cae94b23650c418a725648c8a9331664ec4b2a403e9991b09d1841529798e40c579ae0b7344344c30d12744a87d15235c8d11b0590ad29cc311e15a5f85784a0f446c930c31cc1b48b0bf1844487f0ad2dc454d30f517e53c9d1390b72742eaaa0fe24c5389b1ea4a85394527617e7a88d1362542e8e9116428618998c3434a505ba5e30caa9ae3b81dc4d9572ba2343e85292a12aaa89ba8a0a94ed152bc50c6b9561a24fca18d72767a88f1230d10ee8d9662463f88312e1165f94b12f2aa22ca193b2b68184bd3b4e425e5798e34ccf)
(br 103
(k 8 22 0x92a7e29c5589120c5987aa765b4ac87316353c3e8a925a13312249cf52b634cef12507120ca50af4e419c51caf43420ce907a9229b84588a95e4b4928b71a631c529362fc57a4a4dc5995b2b2514aa88135a224ae8a38af2964bc448ef23649cb512a5bc46c52a1a09d1d286a662e21472b65e4538831664e95936a0b43ea1a514a68ef12a9684597b1650e2a78ab12626c1c8ef28e5ccb79332a45549135c0b5434d70973bc1cc2bcd72dc4785398e21a4d8579ea244cd)
(k 9 31 0xd71862cc4795714e19c7796709750c3447f11a40c29cd32762e6968b28c3514ab91b26640c7794325a057aca688d2254528910c735c59c6b86ba6e53c9998d28640cbe95d2ea254cd2b21654dd6d29c2fd130d75545aa8e18656419d1522acaaaca2b5131132d41a4451391cc168eb0fa9985494a4e85e4968913425fc4e8d72da2044a95d16a164ac913286a387126e554cc8893d428a554549592ce6ad651061fca788d5bc6642aa9ca666249d8a39ea958c695509d2660e4928a5594b98710a283894a14e5b8b318208b29465594419391655546392515e565790b28a54cc6112a15e24c259122864cca2aae2ae4693b0890e25aa1a1ae3045b8cd12d1eacc8b50af1224fc6389d0334d12ee4bcd48f56ad99165704a70458ee2e89512521a3046392f1264dcc695512a2666b86692529e2d5990e2e48c68a2a1a3083d4a715a31c608cd234434abb1209306731ca71822fc9588327640c7a8ad16a448e09ab1a22444a8a516a1c4a909ba8e55497ab2ad85b86d0590ef3443e92d122564b68b32ce4ac5556f28a40c7a88114a5389549c21ab2ad209d1d69b8245794cc166498af2b2778ad84cceb2450d13352c5cd1b1671d6918ac9690af0f530cad12231d4309d1161845a8619de938244f50914347f0b29261c41b4bf3125d4408a918e344c68759451eaa38b2aaa0d29387d0b51752509d15a2d4a192717e26c7a91212218e9ba761de14325cf51432443891b0f51dc9187d11212529c639d61eaac82ea8a10a868599634ec3aca28a1a9658c8d93b24c8345402c6869ae2cc5693a234ae98128656461a6631d652aa49429ca916a4ace9)))
(br 145
(k 9 29 0xa296314e2149f26e50c5293103bc9794333257885435472660cd29ceb24e2c69e87788916a7a89b88a93e4e84bcc340451418671a2a488618eb18e34c9e8950893bcad0a295e2d48a8c129e2144e8869d63449b93f24e2b5590c71c65482b51527e404aca76057a5e4fc5393e2aea394b29e14e548a316e34c51cc70713345292713d58c275311654044fc9396d29e5443e8a519a34c8533c33d2d1d22025e46190d2620cf53c9b88927e4eca51d634c558c116a334598598b526230c9124a262a1871a4e16e30cad0a1a4e418e91271a2334448e9106304ef46c31d2b27213a09d34c1754bc3f93755c8a88b13e4fca98ab15e63a0213a9e8298a9a02548224c72d4224a988d1222a4438730b74f4759a21a29d8b30ad3bc1124fc2bc9f0c2274418d34549d9821122747aa4e3341f411a219472564e44789e8fe0d23082bcb52a23b92731c4885146522a0ce4a9510da244929a216a7a89e9271ea668939471063d49587713e2ac5487b25e2dcef0c318e27c9b8cd0f619c8091608730c9d06718e274bd85b0e622c3f8ef1474fcc138c12a26c9ca5e20c988912c64acc184d2a62b4308b30d63bc938c118613a68a5a89826c6788915a4ecc710a514929391463343592713a25e2ea5940f89b11a28d010c74f4404a9122202568619ea1866889e8c734c08e49cb995e67898a8a31233d5b272494a727e07711228e14a809454bcc194d27628cc724a3d4938ad2723444884d13a1ad370a90a73348315719a5593316a30503)
(br 149
(k 6 24 0x2fc608cd2ce56c9d95133a5749c9451ea494af4bc63859ca393f0af23671a5e25e6388090a18ea889d90127c404f51a63ad1310e604968d71de29c99927)
(br 151
(br 137
(br 113
(k 8 24 0x49c5a88f3361bc998a51562a430c832c6404bb90313e2620ee8685550d2064fcaf06d49cae8950af20646cae8711474c4b19272d45743f9520ee4983393e5f8338d159c2bd3712717e5cc773564dc8194d13a2a4670f624c9991b27626c3f8ef3040fe2249f88f11a5145295e2d45f830d3f3d44187aa4e4cc2bcc11524ecb70c387d04351ccd8a3a066c49b8932bc8d8610964cc5289110612a9399a0fa224b889327223c528832365dc548b713a404938e61521bc4787f11254416a339261063b8c307d08e5549386311e16c3b87f0de5785796e08640d3b0af2fc544aca720968085794a6385f95519a0834c4c716e24e7a8ef1a21acad)
(k 9 32 0x5f85283b9224e8e926213a5a85f94762c3e89505793a6896713d49c09325c7591b16a999ae4dc3989b0d10f50fa345331d24c43989b11e25c779560851a4a39392a2294749312dc0b61cd9326e4c4be9672764945789896e51c3d93e14a27cd312d2dc558a928a9986f26e16c7a90312225c5789e9a615e3895124e3bc6887f10a1f44a89b1ac21a294b397d4cc9f9032a24e4ae8952ea4945694515e3d46891213d2d4c10c1334638568d111e59c9b96315215e60828e5aaae1c47a8eb1a25945489713a0be4983b95a4fc46d270975ecbf13734c2b4ca93d2f257c4d9551563d4890890359ea6749e8a92f25644e9312aa26c398ce5b85ba760af1d65942587d2e6a38852f24ecc714705798223c469590fa244568d630c1dcbf0fe1cc274ab0c32d46393e8a8228a38ab0d626c448d12e22b4b385496e34c60830d8f2f26385c45b956aa85f8d31ea2749f0b74ed1527235c40d4d14a41809113a5f9551dc8aa1a17e4f89b05f8b209a8695e09d1dc6b0ab1b44089508695e1ec4189b2064cc9f87d2ce50cc58ab13e688544b889b664b28490be2548d88916e9e810ca524c2745b8c2262254ad09d0d64f48187f0da26c274b715a236434528592bcc31551ea24c6b8bd9032bca29652ce2b4528813ac14a33855c624a519c612aa4544b83b90a4fc1845f96512c2485295e1b49e98e17e31c56835a7a24cb389d2a42a4868d123501))
(k 9 30 0x33cd726e38c55c619266793f11229c2557b1c657867a9e12235c619151a2b88b891521413a24428ccf4f44f58f1c624cae93f5942d4e9194429711466a4b289315a0b48a857893244454c34041fc8d8cfa6628ca88618a334c9b8d71332365ccb70d753c549de16a22a15e6896e56c35ccf11524430ca32663a4454d31ea9d8988c316a33ca884c46538c418618e68189f93126c2a4328831565742bd151312fc7489b1ea3bc4f8d729a3e88085799e2b4b289897e38c2fcbaae2202da93f16a34c998ef2ba5284ec4c4d746cc10538538b535c98a7a2949993b3121f4cd179186a1828e6689d14f2dc5f86698615e719330cd24c16a74a76202988cc9a22aa4c51546c60a1a07730c2d42d4971862ac538b71466a4f55641012545950d53c7499d0494f4594850d76d453cb89af312434690955d458d330a756453c86a7619ead9431ea96868a8a22a5142193f1a63049d8a919a2dc568d727a544ad89d09d38c57a4a081a62332aa8b78e3594595472762f69697f31e3a48a8719de8d94b27e4944fcf52ce1ea9994349c51c9889899e638808d119a3043d4808ef2665f8c71472bc55d5d2b61473bc9314f4ec9f92d20675939))
(k 8 28 0x15a5493a898e3077a26495891012cc7188f4054f1de2d4448b78e9434519031de54cd71125d53d0a549435d4333c3bc9310615e688ad0d744c624c11a619e668c346c29e08d33c6188512a5d498a7a1f46895f1c68d8891264fcb395b2a219a56ad213344c9f8e3564554898ef4e42bd150e30b302990d2bc988318d26b8930ee122719150b734433d6910134c56a363346086093e0e32dd672a627a77886a4a40caca6e0b79ae8d877a667584c4430c257ca79712863a4ac98d3065bc499632a24e48693d1ae3ac6792d31c46c2d28da7a3a4ac8832ce3ac13a4551b312aa89f2724cd27))))))
(br 70
(br 139
(br 128
(k 9 33 0x15eae89710629ca59032ae194a797114f5f42bc25e818af2ec2dc4bc5851b29460d4514f1524b86693650d3b10d1c44fc9d5a45148514534c09b4ecb71526886348dad25585d8a91a256844d5d6241364a8af48c28a4a8b22facc8514af5e428a68973116714498d70e226c428af122274568a55642dc569d214a3a46894d2ba664c4979092164918a5ab26189ba72524236448a48a92365b84495e2d2869990449522e8bb2a4b3844a360e4ae90d2c20893345b96712e09454a921b42ec610579121ac4d88316e1dc49841664650a51c416e5490a15ebc8669860a52a52314927e1b4b089b5645646687124415e5488112208c8683511224867865164294e9199176585390a90e22245295a19a214618ab136688226529232f24e4bb0d60a92dc2a4449766b86d0a9214388e92b2344668490b2228579a6b28294852ba26c8987d176254a28b712e1fc618d32b2334345390d11644e96616e2ecab8a71361dc698cd18624c1a2a2ab2664a68caaf22149c9494cc1766b84ed732a43882ed3b224a28ad0ad30c698618b319e4da2a0a9276a28d326646c4e8851a2334b9a5625e2b45d9b136a4fcb097133a654b49650a29762b537116624578a4a2a28a95852a9a1a2918ac8d11c4bc86f57d244f5)
(br 138
(k 8 25 0x28e5745e49d22424b526347a8211665c440835d3724a4489b0b7274248971662ac4182d175154c10c1564305270721022c8449eaa482246a53b1d6584bb1862ccacad22b222471008a2ab024492a2f21762bc2ec41829a865ec91aea5c4665950c74fc458970e2214f51822cc6196128a292ac95a0c30e6a48cf24446c758ef1265e4418912925cc428c719e2e62e64cd650fa65c2c92f053524514ad0914ec449ae1de3ac998c712248d271612f2a1849d43564a9)
(k 9 38 0x1270c726e7588709335c3a4c31de2444a8d10338af494cd25618631d0d0e940c112909ea1491ae4acb485b2b240c579864e8ba88994f16362c63999186334bf94309323d5716635c3f844855a425795f56cadaae4dc3984d30e184389432c248c4e9650d665d790bc9122a8276b1ab6c48c091634c15e90aea2b625eb2a9629e8da4a574ac8a58ad912868a3856d630c33065f4ab94b53c0dd6527692890af24dd490a5122334ac90d29e575390a78af2c65946b96931ead8552b2534ae9392364bcbaa06055a421432b44e88f24629ca7afa6d4ca9672061dece866a9635c8927615b485370895945f49108f1c467559256534f51250a54345492b2064ec7a92f51415e9c89baea534ae98d1520a54348198d654b2ade272524389032ea3d4688a90d24a9760aba1a4acc090351c5153b092ac6a48a39525d4ac98205649d1d246c9f8ef28a5246508929222c9b8912b23a41844496e5289c8e915642aca4ac908a19ea24235c388ef2563a48693f2cc2769c92a0b74e4bc95b0ef50c539491ea4ac7495a2ca35ccd1822261ae748592b64ac488cd15a40c428f526eca8a94cc12e2944e5672065d94311624c938e914e1d2578479560843e89b05b8e9204248cd2b25e4449ae0d75749995911e55c294b70d753c9c899a8a1844da1a10d27640cad9432925d47a9126349505d9ae29c35caf2e6254779520b1ab65398e15e09d2ec449ae15e3e93918e2545904e8a50fa4fc6989b24e3d48128a25435ca92725984081a435c890d648c5997623c428e9294459270fa26c639061766889c89c9de4899e25e2ec90848a6e1131dc63912524608a905951493844aea2b4958cd2063d50b)))
(br 133
(k 7 18 0x24e5b8b73445288f0a72b45d8710b72a44b8c12064385b8894bc0d2618cb18c121654872be18718c9084490e568569821763d44d92725e34865a5614929454a9a29a484cd31c29c6089110e20622ca90a92dc2ec4284394e248438d20874c418e43a2a2745b92b2a2594809034fc9f0b712a748638958eb2a4998e95c44043d46889120632c59a463a4548c721a5142a51524249ccf)
(br 145
(k 8 34 0x569212f22262c8bcb2a2ac224eb0e32049987f14e24a8194d1212944888988991253451d033824ac9d2e213149cd104ea062dc669791a2cc8a392746c455010bca2648480844a2a40cb8a5e2364842ecd110a13a6585398e2cc8a99e236454ef080b0631c5e54d2765c4958b3286494679211de9c8389312f2494c117944c7586b1062b4599430821a5151de5345b892a764f4c088513a4cc5383ac69404488cf0cf13d53d1b08d8c12bc46ccf29a4ed271132944ec32c679432b653c8d9815e452a4225e49c9088514e33c778a51634ed590af1134948092b1d63bca293b4c432c4c433cbb0ce5649389f1de4acaf18ecc85689117627c908890af4943e9010af23c5286b10681952055c81b06c484b1064ac5d82d1a91dc288d4a762ac9794d2242c8224a510a32c8199e34448a1a27a14e8188699e404e9)
(br 151
(k 9 30 0xc335ca293118228a5a4ad9151ae3d42c9214947489295210a3d4698a51867589d2721c6578928b749c688cd29a4ac8085685788a976548448579524349994a1ae9388a9820d2428a790d0de2b4938c122a4f5650af1ae4884348934c224eb1a20712bcc31653342ca15a5ccb897d404718a92669d90d12a4ac6887d0318a95944aa9e4c460a921ae2a4958c13a51b1031ea2ca9298d1ae6d4989792b65449e92b22a6384195f30e4fc389653764dca889293a56c7a89b0893342ba334892dc46cef14334c1f4c103e9762745bab21822dd3310116e3083d57b2ce4fc808af0d2434c30ad1ea9c83b9a21524042025d8af27a5d4269125c414d151331dc4887b1a626c12654889202184ad1ea1ea6192506d334348548892723d49389b1a64e85d9a224a6085a0922be9992509d1843e8d11013346085498e2f2a69711792029c8a215e35ca386395a4cc9c9011de3444e8c618204faae60895224b293f1a640c2a5252864f4988970ee1c4ae9764344d8951a65786b93a49c428434891525b8f50449524ac5298e1529989295a24412230a720faac8a29a215e1f46899a558698c33a513)
(k 9 30 0x33d2140c35c65961183575010b2484868d1654928548894f4595750a55444c4ad0c119a7193304497b4dccb93d182434a99711868a8574b2a022b435d154fc4349293d10a1645c5651a24cc1764495a7785489fa021dc658b310a34c5186593a294688cd1862b4498e320c0ad2a5691a29389b9222c6c78ad33cc1a4e112c494b18d57435d6b2a68a8a529a5f41f54f10a43419e578930fa2945da4a1274555f13d5c4778de85d51533e3bc5b8c133a9b90d0bb295651252629f9330611524cc4e8ad2622543e8c31a2625015244943b8671d623c3097526615e349310fa294a888912a304698c31de24c569013a51b023d3718220cb29511d24c4938d740cc7090a06ac881a72242958b29150931760d14dd012a44c4e3060a2a6395b28a3d48682b4d749440445537286594868d11ea27cb395b35244886aa215715d26e549972e254cad88935d3d0b315b27a63a421ae5d47193f2a25955913f2b24f5330c724aa788096b2be2746993d4ac35d3915724a27a38cc699f12257caca425143053309eaae57cb28cd10a2451b1334e49f92b3bc2ae998ef3a513)))))
(br 64
(br 116
(k 9 30 0x9b4bcb789527e53c419472624b4be89f2742ed2300e65b8bb35c9d12321c458a31a63ac4519532c26845a7a10d2752f26e4f4bb23640c9f92711e3bc4d87d19629c8ba4a166254a6aea31c246c091736a6342e81526254825492859a2e534499ae5f4ad9471de1b49189f10e6784c4950bb33d0b02d0fa33c6512530c1a48b97311248c2751316631c6089b1860542a426c4124a434308ca42cb6aca1171364e89786509f94d274b72ea6b87d1d633c658c718680831c8b8ef12e4ac938a32aa0869ae67966208eb1a627c34895186428809330d72462088913e0b45392710145c909552160d74c4b72b409f14e5d89729245d011663bc9389d9461ac2768099e22e11b19e29c530b2a9222d170a7494d714f3ac93867a4619e8589b2564e84388b0b62025187a12433ca903493a69814cbb0d713307a29eb2976176759272ea9d8898b61fc568a310d34c5490b14e448405170bb35d0305496642c6990a5289182c680a5e4fc598cb2b622c969530c23bc6092344c9593114e49467861a1649d45)
(br 84
(k 9 29 0x2453d22a6b87d2022b40fa4dc318b710e1cc23c911a4bb0b538c448930b716a1f480867a4a4cc7188f26265835d1530429e809d68d89f18e11b20224caf8cf13e554a288535c4f46796a38c9f92726626d032b209f4f44e9252b622431ce329e4b43728a92125a46cd489d4fc49435c608870e69e88b28a2944289727e7789e9961de3048d93f16e5148a8cb4cc2aa5b89f262454a28b31c626c5692d29e1f50144c0ad4fc24cbb09a1264f4269122764e8970d73051324e48467814a478934ec24ccf46c44d011012aa4c4a29272de4f45a91b09a4fc9989d40c2eca714d2ca4f44e8cf2369685682d9ae4842750114e2247596e2b224429cc714a26c3890a0b51652ed1b2aa26c968c7182495494bc4044853b4ac1768993f2562245993716a2362ed3b24e32c4d9210cf40c26c236938ad25626c909224948094e5143129da2a13f31ceb0c73042948a9132562b4ef48c358b333c4d93f25a22c4f84d98e23c3e89d112114a284f8854544194715a40426c96a260e65b88a97610131c9589116a20c4e9211762cca512f5c414e639d62264989598285803fa02819ae19cab8ef0d716c4e81c54f29448881a2624c1f52d2ec4b8b30d75cc1a8c10acae68a9270929824d84d8a720622c299591564282497d0be45456d3b19e48c938a385297653cb9a4a3049698e1ae2ea80889106564908c11764549696e1654dc8992516626c808b7182568495472665cc968854ad17)
(br 164
(br 133
(k 8 28 0xb51ea2dc594a70412142685f4c313e4c49b85b9d614e938cb2743d501045159594be95a196274951170ba32c5d92222a56c9587f0aa4f44a831cf52d49991b25e53c4e89e9a225c24cbb0c734c6091210616698aaa58c910c229c2291511e134244850ca0b24a84e8fa0b24597116e2ec2f8d113631c438a50a5404cf0554b51142e8c704598e45cc695a12d262ba94a13419e9890d5f4454c10f521ab282dcf54044c496848a7a59480a9a248c1917454b292f29e32c868892424f4268652fe4b44e87d14a23c8099e5c44d8d31d622e5d85942950d0e68b91517622e5a89f1966182d4b717445cc108ba024f4908b5159454aa93131c69)
(br 139
(k 9 30 0x6341ea6b8d318e21c7790d176be88f1223041c8950a394a5f456d25182254104931253344d886a6649c7782d0d71a27a85545394f2365a96933a6345d8bea1a2b44ab924483d44b89794a26c5582911e4dccf16630c998d30a1a4a2cc4780909a24c61976344608cd10a56448aca2b24349289d33c5395b18625c558c196e51c489ea574b49713126742a8950896046087d1a226d151272b6958598b709a2ec688ba15614a5b92b0b72b4539332aa2744d95922a0c72b45292b0aa4cc4b89d3d42dc66872344598c310a17448a021631ea4ecb69554043e8651264cc618b310a5c4be9993122d4c085d122344608c497d29e86a9a4b425c3449b05d2dc9286105d334114b50b529c3d48a95a0b42d59d08d8a72ea4ac9f92a2b4b28b524e48492afa16aa684494a19a2ca5287aa02244404d1091454cf0488b514a9d8f50e42b4608b705b4542a89a1ea14a9296524e33c609330ba1cc5aa0619a31c2e98922a154a697d19e19a688b5256494c08f514a428a6a5a248a388688693a678c325a3bc9b8d30aa4ac5d87aa020414945a8d32023d4451a223c3287d07d3342d45d18e2ca6082d4d71123acb49712ea30c638d317623c30cd10fa6246098133a8a83d4b983d0ba30c4596e1865388f1061946387d1a24d84e8cd24e4b48692a17631c9b9431123bc23cb708924a4bc9392b35c0b6449061764885b95b2e655c4b8ef11e50c4a9591ea59cb695d20631c9ba8e3161766b8c739228e61a421011065b95634c1ac808e62b651c47a5a18634d0d08916e25c428d725672435c9d1224dcb790d2d42dd3329469)
(k 8 28 0x67a0631c6ba5e65c4395f29a908bb07aa5e664b18d31824fc4ed3710d13440cbb5bc435832b64f49896520245435c5b99b1a257c608b50a229a25eaa81a4b70972d4248479462cc56867a863044e8935944346698114a998ba9af27e7789e9c69d835d3b4843629d8cb0fe24c778ad30638caa9330d72753103793d35d15040d3d35c3f88b28628c6587d26e2cc438a51de9381a5311ae5393d33d6535c328e31a62dc398552ae51c1666ba4e3044388520208a8a88ab021ae538a68fa2ea4a84c53b554590b721a4c4c18932be2ec528939c632c43893aaa55c9986ba8e4fc8a94330d1b11b4b440c978778cf46c638ad14e18e5d95b22a51d2505956f2ea4949f92f3568d88312e244a393313e56c3f8932064345d88098e26c778a73ac46d2b)))
(br 172
(k 9 31 0x1e96a1142a82292a9e8d712623c3e89b0ae93d2d47a8cf3423bc22d2335a9882d53d0e4429cd0d72aa29c5b89b39a3325546b9c52169e96510a1ae554f52741829e9557644c4939752aa42cb2ada216488818cf21652889b3a2629688aa2e16a19e294698b712a20c48b2a554a2965434262898912aa4fc4ed2711e1ea9787d06535c968a51de45c35caaa1a515a906993a4b4938eb12223c3e8a72061c4868cf12332c2750b08993a21cc31de1ae8b95d18e1486b89a0bb0e21f52322e66842cb51ea6344787d39a6a4ce8caa625d4a28b2aaa5f48b90d09a6882a8b71552746788b94a1ad2dc6797632c4dc8998e09545d5d17d4550105393e17d274499751ea6b88f0f516a65835c9d684698c687231c08a5a97620c668910b5455210c19132a612e778d71a69e8cf1211571ea56a2a2ca81849c67b5235ce697524626648d6d1233d48a93a1951ea59dad1232165a489a2a134c09452faec88a85aaca4fc2a8d31965d4a282d2fa242aa9220d24547a95520642c6a49d0fa4a84e8d4aface85f48a9ea1dc9b86515a48ca78c70f52dc4888f14e3bcc696512a8b85949399d2b4d6a5a0cb2746b96522a86833c9794f2664dc6b98d2aecc99525a1ae9d885a4e1ea2d4ab83915a4ed230b7434454ef0cf24e31c5da0613a48c4d4c42764f5ad28a554b29031d648c7792d22e6089886185d8ef44c1150b05a9e95528a434275170ad08a26898afa6884e8a71d65147a93712235c29d15196594678c740459)
(br 150
(k 0 0 0x0)
(br 68
(k 9 33 0x14f45d2511e5d88b99e1172769288f2ea5bd210bb38c16aad93f2fa2dc8d8d162ca893d4944e9ad382574b3b522766b92b28e42c2062de5d92b27a1ec8596a19eca8455b42268193b3525b495a020aa22e9da2a2ea544858ef1d653c958bea4a49c6546ba2a1b432b3a24a1034051751419a44d0313e42c938b71ae4ec3685d35a5744e93d1ad6042c8d122a206a28d49011ad29425e5299a206928a19a21b416e9798e1746907723d6513d2ba1f4a384522e42cc111321629c6088f13616a6b99622e22a344668a329e9d85d8b642c5388da0616477852a86174959272da2d49e8c11964a83bc858a728a34c60a5e4dc8091510e46c4d8eb16e45c95a1a1de28c6384392a12a6790111e27c4d8d714e4988b8a716e3bc9385aa4246c4048f090a8645d25126226658b29ae454ad15b0cf276918359ea19e46c95256246938206baa0297865445035c952dc5d8ad32a4dc32a028b84051324e24c678d119a45c658fa13a6a4818c5b2a1eaa898d49446c90b3a5144bc44c955541ea808cf1de45c499452aa344658bb236478c10930d716f16f2dcad88f2ec4586920224d3b13624675867a4a514698d11572766684d0a8aaa514c10909ae81a1a0ee40c808d1101334498c1196194ba9271ea51426a9a10110145d2f27e2ba9b90d0a533c8d92725624c6a54510155465a160951ae26c349030ca42cc117422ec09011011821ae5d92a182499252e61823e99518e3025a8ad45589)
(k 8 26 0x16e45c8089f19e22c899ae22a4048310e27c7792708991b20d3d25622671a7616e4d84049723c2ca9e8b53042eca711719e8582eca534c33d451270a79762d5171564f42d4cf1c626c698c140c42c8b8a705d96a7592b28a23c6189b2026884c4b51a613a1dca28b527a4ac478d124e38c77a7614a27d030b743440d0b1364a84bd3d22a22a9090106745c6993f1824acc70a393a4ac538c324e3046390132c454618d118151cb690312f31ca290111e1862d4a509d1ae65853a564284546188a98e27631c3d8c326e42c9f91744c3f8cb2d4308c12ca22a4f8391364044e82ac9d35c26ccf24c40440c9d94f2944989f1c65b4958cb1012142ed0b24a304688b5092aca9e885a4e484cd)))))))
(br 84
(k 9 23 0x11724a495171262d451833d174ec758b70cf48c4f91224a13e3ac895942cc4491b49c2fcc70cf17e51d03067912998818bf38c958918bb4c417e988bb2863ac598b70d2214a29371164acb2a161c631ca3851d2f22e24c8910a4dc93891096af290896a164ac1f53108924e998449ae12545c8b44c0fa35c3892b126ba93112a2dc4286915e15e678e32ca1286b8fe24c4389b0f623d251060cc20d0311719e9d8b713e38c958494bb22e898b394d2923a4a193711253cda97d2ca2dd0b0baa164946b8cf4c42cc718832569186b86ba62524a19371c60a65ba6619e2ec4d8e31264593a03585f31c5ba2633c4bc449ae59444c2ec4fc5dac265d3729e52416e8988b29e56d7311355ca190329613b44d2345c11e579532061cc498a312e08935c5196e48c35d311d613f4ed1346c25e8b90610b23c8183f1561ec519491264ec4b897a36594418b738c1ae8b93601cd171264dccf4ec2e89d96e5d4a293125a42c179131363acb310322e50c858ca91e2cc7189b35625ca99234cc4b425e63a264cd2b08515720623c2994b16e1ae8d89786e15e9593345c2cccf25a54c988eb2fd01)
(br 184
(k 7 30 0x11b024d2f634d899d2924fcbe830c53a5e2022dc3b93b26626c41a2e25c45aca4ac2ec952ea2d4e91634947a8d24b41a46105148ba0234c9faca4acae8b310e3d496925052d481d28b8d21447a88515e3bc6392d26638c3090d48c435892420bf594979392ae4fc5794f2fa5d49092528640cd713e4ac6989788b16e5d92307d13623d131220cf25644ce916ea98c31a41a4510c24e9990f55e4a8969)
(br 68
(br 134
(k 9 28 0x638bb15e53424ccf1470931572ed331d28b897ad26244cc5b899a5e31ca1a92a48932e62744d85b1562144794f15e514639d640c4188bab62ae5146795f494a885d89138c2066793e1ae176a48d311e2bcda89b10640cc4945226266a889f24a25e524e319a22e6395b4ec2da9994728653ca69792b6494a4a4218e27ca691706733c33c851de18e45c4184b2a63bcad97313a89877a761d674840cbb34c494cd48c4dcad8918c751c99a5605d9268b8d313a2145394f0b533c25eb299a0cf14e9795e2dec4899a06266759510758af2ecad9512ca34c668cf48c57c67a4236a0b535ccf4ec2bc908cd2444ec9f09f2461069d8912667189d92f15d5dcd794b1d653cad8e320627d4905798951c9786783ba465d8b29c61768185d93e2c622ea795f24238c4f90352452467a769285d9732a24ec719334ad8d031c5da2e49821cc740c6a55709f33c21c8b96e26ea492b42c5a42d28d8c696544c669991695f52f1175245353b2c20fab6845b123ac4bd0b16952c33ca3917296665230e95449582ec8ba5e5bca58c7a5628ca893b2063acaba8a31a5b53340455c35ca2a2e33c25e8093b19e50c4e95e4945395b2a238c2bc9da061ae4bd211173ad39)
(k 9 36 0x25e56c8d92b17e53ca2833a668f517eb28bb46d3b40c978c72b652cbf8a32a66b88da861ae52d6111b5f4b69571432965fcb09472ae2fc5b91b2da16345d4f10e2ac35aea2369596752413746c359672ae21ca995f5d45f8a788a5f4959b532a3d599149624755391d238c4bceb0e948d0116557435a5f4699572b65444ed2f5a44add5117634ca89dada25ec48baa4625e45c6baba23c404e9101664b2979236275130daa26114b51390b28e958c594d32f261c4e93f3323d4caa2e48c7791b4cc2362c64fca5903524b68a491b11e624daa764e50132a286749451c6574405231172d44dd3313e3bccf0f52d222e978eb14946c2552b11e2fc999451d285889a4e09f11731d751f440c52c655330b4a86ad9750ad3a49c9570921b51a43bc7b1a657ccc8bf14303d9166b9874dc7495751c4dccd45c1deb6835cf556cc692332a286749891d62de8da7610333ca4a5e0a39ae4ec3a55b13e244569392ae48d371173d4ba98916d634a48cd5744ec15610e2bc678772ec4e89313623c538a198e2dcf51d25cc668d317e4e5172466557d2560f55a440cad8d488f13a53c9f9271a61f4f51ae4e4668bf16a2144faf22ba634c496919a4dc9f8af18e5d4a789f4ed1305f5792da89a161336d49799510342cc6a9a90851c4eca19765d44d8bf29e0bb33c959030be31c286b294724e2b4a797527e3ac4392b0f6418bf1360cd2cea38ab16e2b4228bf18e34ca70678338fac69672745e4570bb675491434e51705f55b4852f13e15751d1314723c1068b9033a42ece324654525))
(br 36
(k 7 28 0x13724474a2e08324622d651c64b4488b532a4ac9ca1a544525272620c2928389310e32451b0f52729089ca262921849c83108a494ae8e924644c22e20c5a89f1ae334c185116e31c8990351c4393b19e1c69192b4342f28692132a3a53310d544390690c21f4a8804a89aca45c3090d2f23881a4612545e43090d524bb0912fcc194d13625cca88719a2d4ab8b313e2dc3890319e31c45a1a2ec5692b12a1d29092d1ea5450b)
(br 164
(k 8 30 0xb2a768d8cf216348858fa4cc7788da4a25e22c5b84dc912fd0128e4cc9d88b16e1224eaca1226992b0d7494434cd16631cb484949d2664ec5b97526e1cc4587d07a21a8089508a2cc638cd33c5684a9768b84948b96527527035c928e316e31c5d9371bd404b49271a5652eae28274245171a4e28ef08a56c7193324e4341c8a208b9653a49d2d40ce4fd1724e7a92d0291841224ec690e61229582510b2761c89f2861743e90315a3bc7a93316a4945990d03290979)
(k 9 35 0x15e15e27648885404778244c335ca987d11617e99858d0b34c0c4b71c6334928c716a86813e7497e2ace08bb27611b3a426674a2e6b822e6b92b2fa5d45d9d249c228e36b4635611864e84344d86ba9e2fc5b84bcd74ccac9d248c968cd28a49c858f51c63bc8199e3484bd011d22882fa2ec819d25849d2460c42e8450a238c5b50115a9c82764bc9395b29a4ad952fa4b4ba8f524a404718512724eb124c421a21ad49d2ae80eaf2072cc96904cc5f24a33cab8e945c3e8671065e4938eb26648cac89f09bab26d492a064ac2ec9d87f1364ac4188f16627cba97924689819a162da5a4579865349d4844959917924642cac832226968909222ca229311c64045942d43ac4190324627c4ecef15e21cbb14f45ce93321762d5590cf42c27ce3049976664ac9652062149683b88f2bd0108da024cc858ab19e2d4cd08313e10133cd71de59845d6531c34c85922868ad0b283926e33459a6633cda8451d24fca796f25a4ac939252f20d73d52117913a3d54711748c0749294d28e48cbc96510a114274919ea4fc5796a24a758869c6405391c42ec8b88713e4ac3e97524a2744d8bf06a5950cf266704d4874a8e38d650a2a2e2748d8b725a80a1a10135c6989710a4b4a28f524a6a4cc8cd11495821501276074ccad2624638bb1a45686751721a4947592d24e48cbca721484ed0d09787253c5f8f54e4d492d216404b4aa212f13f0ab86b45c719a94bc99845c313a45a52b1a424d0b0a78e95d50313f1d228c458a716e918564b4afa40d3b0299761c4511691042ecf51135149c83d067a8a4fc8591b19a3d4c497514e48a020a49692a0b52f25f4b094525a3d4149512ca9c9b92462b41172765b43492b0e47a92316e33ca2a725d41492114eae9c13524c4c489ca0217e4a8ef23642c61)))))))))
(br 82
(br 166
(br 133
(k 9 32 0x5f8bca024c93306234c4886395258c9191716322ea492133222648d594b451c71a4e2b2bf84b4bf4ac50ccf29e17e0bf5244889910233cda8a149cca95120216e97895aba0f2bc89388308097e51c898b6574458932565488d94f266284a894b2b649cae8674dc2469b897a565e4d34c4404699590e22dc5088114623c214a919e59831c7925625c4896513a18e8092112717f40cb295120224e9097e2027585fa260e32fd4f1162dc5e4a49a64f844cc7224242638b733431c4c8a9332544da9a12d25e49f96513a0e4524a391245c4f96a1314844b4899312dc468a30b75fc95827d032ae4b4da8b32f261452450a56595270791215253f026d211e4898991134b458d2b2fe49ccc840449d4911e44cb0b46142909b11595acca898aba55cda8ea5945fd7927e6385650127e5fcb1829286594bc8a392b3d5172d26182fd31117224968f51314dc5e5872ec0b344cb18a92a634c5389119e968bb24e4ac81917142574449692b2a2890890a4e45c4e8892a24dca18b325624c69893881927091524248498729082d952264ae96716e5e49b9511125f93f0bb33ca29653a41d65fcbf11b2662841d68091b13a4cd6516520c9916958c2644911317e4485f9992443ad590c33a451cbc8811164dc998b3186938d284849397e3c8b52c622549163604142538b51d25cc404c327c2d24c44eae6958449491d26988992b2c62d4565271d25247589126653c59aae16e544a193710e25c5f9590921d2a28eb1865249897610124e4299e1475e45e4752ca50ca284fa6619e80863a4622c5a9512360a118e938a197e4c893a6e26e698a497618e25eb191281a1a0bb18e5746186123622d49097a9257453ce95d4204452d61d2da881b2a2de509451012a50f)
(br 139
(br 128
(k 9 29 0x8b4dc7b1974fc9186ba6633c2bc5d91b1123d53b16e6845a48c89da9240c9b8bf2ae4ac4ec5795753c898ba9ea284b3a5e372bc89d87b5142924cca3991052565a5121033da14bcbb97f1140e4616153915719e2045f93b142604598229524c86151908a24248d59089644c6844ad260450979057aee064208511222245082938208a978cf2f29c831149204ba8ab903276604308911420c444a8a6689d8b99574bcba8151ea2648d94725648cc09492f24cc50945062b8867949142224139335211160f233c6b9492062ac97861115851210c4549b51212042bd45090a5e2c6678931212843f90f15e22c50d1b12e564bb1215c47a91a2421269c9672423c87d36a5d44e4a5a322ec771336c450c9c8962921dc452de7541893b1226d4c8a72bf88c8d7234b0818b615b94e5a132a0d74e49786b8c70c43e97511e59c58ca5a3250cbfab239a465711192664ecb8a8a2921482bc4b92f122c28bd9852664aca497528a4e4ab89d0641491b11a0c4153022967a8a11395e4b49860d725e1862bc30d3b28627e67913342d28cab6a5c45cc7d12e27521149272264b89792ce584a793f19e6049192b2b2c29753a42264dc4588a61c6189b17e4ec5244594f2762445797134a8c8b1952204ad98111952c4bd7510350c11435c994fcab88ca8a0c48daca0c3256c79811d25ac5b9732922742bcb7a7216e9d95b09597eab84bcaf33c2bd43246356a58579ab22c13a6b8a128a25cbb88b074922274c34cc50c639332460bf2bcc30af35c4eca161c2ae9c881276564b29492ec2daa494f2c64acd097736a654c08bb186224c296946d0d)
(k 9 28 0x10d1d42968c98e938b387b2463a5391ea0ea9b8938c323449cef09946c558b708daca5a84348d93949c9b97e2329f88c8d34ac53cb297927e35c508ef1164dc3d8af1565c434cb70c32fd2d1492f26683bc6851930d210879491ed3721a53c391ea3bcc08c32c250c4092b0bc8f63d49694904495e15e488d32c6094bf94325ab28408c2112204b18cd21e22c3388a8c88c952186685210911441228c91b2424ac3e8a15c44e559090a920892044b87b2b2206d08914640c2d0a5a1194bc9d9c92f2564a492b1864345b88b142b8ab61de4dc4dd0d1ea102959715a4144449491b91371714e46995e1fc918c32420af22490883144224c69023bc7a92b51c22d0f0814bcac8a9234bb01121ed3951c4b4ef2ec524c31d21864c86197e21a9793a2424b5770234968ee4e82757d2fc272bc9491d42fca49de1263bcb50bf2ca234508e914e4485fa1e166698449760b711a6b8eb4dc524f50caa4232aac93758440c89881a4ea18ac95d5140c2618a732a3d4548d330257cb08ef28a9583191324e3aca28a496e2cc458524bf11410a5b91a1392dd3b0b328434c7b13b2ca284594a7102524c30aba72524524a12ed0d0afa724ac8793f2b250c978ef3353316f1374cc24c4c89996104546469a7621a4293f5944dd4f2b255c524cd139166578a4ac613b15c4ca360ae59ca79632363a527035d275945393f2b652d031032e29182b8d750c90858c5d923594ef08108a7a8b797f2ce50c748af1432b62bcd731a5e4ac88527e55c58d2714f2c62bd3919a51424e8693b28a9982054929e908579ea40d2f1192922647a84e952176409330a93bcb1a5a232232bc96d31a664c0961292a385c435d7932a1850d02151435d2f1062ec266c29792b2185392ca2e2408a91221de51d211211764dd8d234cf))
(br 145
(k 9 35 0x4bc7715e53cb093f26e18624253877166334c09790c759487a024cc21e9ca7649c6791b1de1024cc418e90a733c2ccae89b43c55d972c246cbc92b1de15e8986784193a5484854f0e915e8993726633cbc91b4053110115d4e44bc0e539484938e91de5081126398728646c878b327627266a024cc85098a722a4c296110a224809650b2b462044e44c92b28e244b288131e2a55d1762724584e4c31528094f44c2651b1394ece3098a8e56c4d9712863bc598b72ca2a4448e32264ac5d89ca027a8244e32c23a45489c9652e240cbb19e204ac95151429ca288f0fa2d4ac8c325658c2967185b9764acb18a93d4a8857a023341a69796344c0745398e20275858d4727e30ca7a0608151c4e4f549c2c62ccaf19e77840844a022d4578409c62a4778f519a4286388d99e40c468af0b549c77a7611b2bcad8ef19e11e818bb485190a70614c5014dc2f88f2c255d472e25144f83aa4e1c4b998e04c94e9792220c404892762dc29cbb1471422254313726c2652b16617618e4c92744c31cb505795916aa397f1062ec8094b2a24acc084049955c2653b0c722ce30e32a218680a1e276778878670ae1dc409511562d4438b716650c9b9271de0e43c93a17643c4e9d21d25e4ab93713e22533097976698264e3276132808bb0f220c6250f07956438d450b53bc2bc29d011762d50310f3a4cf43406114ec288a2a4679713024ecb19212c219e8d9452b215233d3124e1867a88da862cc33cd30a73ac4bcbb25615231c308a12862cc9597116e29ce32663bd2d)
(br 157
(br 128
(k 8 31 0x46415143d3323654c1764cd1b53c8189713e2bcd712f5144bd430e959444c8f1364aca3887897a424b49098f2ce20ca592f09343c3585735c5d945464ad9432562dc244af14243461ce930c16e8694f11240c30caf28626c9597125a1032042d9431122144992b15e8c8a926446d3f089976558899192362bc9f9660fa7189586ba36758434459762647189b2c2464959692965449694511e18459a6e1521160eea79ae5145592110320c4789b166678204acb4a27e8c88cb2a5149c99a1ae17630d4f27e27c9c8911661f4678ab2664acf5)
(k 9 28 0x40881a6e574a4889a6621e9588f27e2bc2842667487910e51c8ca1e34c524c710f53c4c88f15d2bc7aa62176a292d1521060c289a422321d24089315e126ae94921e28430c791320fa548cd3bc1de999372a251c9c8612922722a28c8af2c619ca4a1e0bb43c6992f40c284a88d32c650ca3a561426384eab21e444c994344ac96897a3220c4acef11e2cc9f9d60594d74654731a3345988f13a4fc9b8c1aa234c778a11321863ca3621e2ec2d92d10a30c9d1d646cb094710e22c5488f35c9b8a10c220c1862842d8b53a49c8791323a86b9363d4205192dc2ae484435512665d89d0bb634a28910bb4e49f85aa062263bcc49813224fcc38a929e50ca48f511b40cb49372a24ac59497a3231cd701894510228a694b28914343e88d2ec668a943c4c9122729380af5cd0d2d2544c3a5e26cb596128a1ae9c8a924213208343c9385b2d46989b4644783b9312cca185450d05b2d624c6998328e50c3e8ef4643bc8693131a5ad2111e4cd1b02ccb9ade4cc4647d2620fac6a3650cac95b1064e54f0b52324f85ad194b47a8464832c64fcae91b2a216a3b85b1a64b45785d9164cc4794b0832ac5490f18e8199e17f3bc264b719a4e46394711b53c48886a562329f8b192b52431d031492a22bcae94f12251495a6e2364bccf1872722048d8c349c0ca4495208130d2d0ef4cce3))
(br 137
(k 8 29 0xa22ae2ca2ed390ab21abc90f2b65f8d319a26c509322e62ed0313f514a1a660a25a84c8fa204c4899ab21268c8a90b72e22ed2d05d90f4e461061a1ab485d86993a21a24c778bf15e214548812325a9120aba66c29453464ac5c5195447a88c861aba2a45fa621632d42726395e4cc2a97527e274a886388a2ac5b82d5392ec13a9c8c216e434310995146689c8b717e634b195113a2ed311395644c48108513e204998b51763e8bc9522ca2bd190890a91f4f51334b44649c93f21e4cc9389598e132a289c9761844882449943416c8105b274969867182acd717e0a7ac62745b90a5943891b112868a117923662571099312548b88fa0c4408e92d218e4ac5787d4644cc2bd0d2ec2a53104992e2744d8bf26643c9586b2062bc3e943176284464812623a42650d0af244c311933501)
(k 9 27 0x292b28b2893ac62446b8cf2de8c89baa2132188b297955c55d332022929889394231c2d93915e30a524ba9a51a64c52153cd089b17e34a5d431cc332a5f4448a94042ace314757451d7908697e9984f949594224cd16359ca893740c15e464ad96310a758a113259cae8d72625447190d2e695834c5fa8e3ac6b8b712e5bc638af0e358ca49011522449c877a4e7a881a8a0a74643894f1424dca49791c60c49c8a913a4cc80a5a1ae292808f52560a3a9e284992e635c9b92b08219e388930994041e5311012caa48d34342fcbb0c49950a60f6b28ea6dce2851256264594a4a0244835c9916a58c9595d2a42ae4caa2071b167a8cd34a3acb88aeac620228cb1a9e29e699311474dc4c4b19762ba43498a56202b98b29793bc214525011526b83b8539ae6786987a9ae2ec988cf205190c491910351cae95753c28e4491958c2fccf342292b79311de2a5210b2a9e40435d794cc17e524779271527a8619ae594b18eb059cd88bb5e50119e2928c963332202b28e353c99a5a8d813267a624acb99711ae6243c898942614b48e91522a28c861a4e5242ee6baca1ae44818649d6338d870749514c48c9762ea654748a928e614ad91921a5255912710d30c9d0c33224ac98a8a149435330a4986206989452d20e45d8e91121329c8a94050f))))))
(br 172
(br 133
(k 9 38 0x4b42ed372b62d4c0896ae638cae90329e5241951a47512a13aa497314957c5f4a92ba68431c2fd2119a17e244c19632ba1dc5a8cd0e23a8bb0912a5790998c3132968772ba4bca78b52dd310204638b71d440c8705b2b45a8bb0b52444b49912d48c49a625389898350c2269694329e52517099926c2829c5fa8e17ec98538ce28c4da5a25a8196b2ba3565a92122634c668b316e604ab9531314dca7b2a60c49c98afe28e8b9431765250d0cda6e4c4a49ea22e25a9394b2d2574698cd16654cab94f17660c9b93f26658c898f52862b454aca29e50c695491c62644295725a242b1897a4e4341a4cd26e45cb299e2ea25e898b2a1aa8813a4c95140c9f84bccf5250f0c721a0c629e678c72864cc9f8b32ae2dc16ea7a2e9089914943c43ccd13f262898baaa221a428cc9ea5950105faea654878bb19e4cca19a12f25449795d30a5948b8eb2ae214899d222e24c59d2d19e48cb09272b63a49f886a6e50ca48b310d2ec5693321e2a545)
(br 139
(br 128
(k 8 29 0x8188ac290f2de53c5f8791225e565292292a299514933c5155f0622724a9991432ee604b98931766b4a4a1a9b95714513918e2ce4ca2653c7a9711655243e8b2a3256cba8a5a8630a818a2902978a48cf2de2145b9ab2ae4ecca9a51ea5941af4dd39114a2a7e0f635697a6615e30a9ca4609788a4cd8529e50c9d97113352453d991336544bd7511925ea283116729230a9c88b434c317912f3d4c28478d706a22c59b560beb6812d751f416eba8cd0e4464a387d27635c77175654276899612465e4a4835da72ae44dab29e5d4a19861762dc598851165b4cf1ab4e4356348790d75fc679cd1cd4bc5e5750853d43a83a8fa2da18622a760af5b4b09632fe33c5f8c72f26143d97535a4dc9f8bca8eca8e2908a18af0b73344e84092223c2cc5ba42242bc89ca1a10a2dc9088316623c9c99e1944347d1391864846790d1392ac9f8e22b41a4464cd33222c4e9212ec8d10d186244e9)
(k 9 25 0x1771a55b0926442a52f15b4644698508128e614aeaca13a5949b81ad37465491431231d426e49c968722fa48c75062664ab95d594bb890a5e4fca713a2ecb29131264ecc308a1eca197f2d21769b85d91a152bb92f3d42fc53a721390e4e91ab07530c4652f11a6140f2242938290fa4b44c96951c2288c91a644748952ee4bca704413a2bd371191c49f93b24e5245252d04e9869092f12a242bb8599521285da8a09095d0af4fcb8a323d44a83ca922744852d1d253851152152978668751c4bbaf217344cbc9372ca1790f257475119594c693f12d27451d371d2ca85947713ac286192d2327a86693709412643d4b2aebb83b92d0773d54901c926a285a9471ae2fc5d9610f21dc12cb2a5a4dc7494e0a9274b28d719a4686b88f13a6743a9672e22ec44c469d2254539912c2515390d713f465431212b63bc2754921e4ec6694523293a660bb24e5247487121eb2896b2a14e498b530a4ec9784892d09110f28e388b72465d8b28f2176a486b88d1a422c850ae92d0ce5d9268c848c5daca6149793a4e4bba1a25a4644dc40d2d13717eb98b313b58ca19ae232bf85dae225a918418359769089689697648533019d3335c35d2d11e55c50d4f2fe4fc9792721abb89b8b50b524e20c3592327650cbf8a912a334ad8b3464464bb1d2488575651662c64dc48a928789990317e14e638bb2c652c1893f24e4b45a8a910255d4705daca43cb888112215c5950d514246464429271062ed651522323d5210b32749987d1164684dd654e4cf))
(br 145
(k 8 31 0xc744c5b863986594a18b3098932644a589b30a594a29391474647a8e929c30c9393a242668bc8bb53c669712ba58cab9532964ec5a93728a61490849ca746429c9f2e65444189b40d0d096a8e50c4e92f16a27c9c89b24e23c899d64fc40d33139034976988e943c25a464c08f51462a455913276a390f1662d4669de1034c4519712a6594a292116e2a47483387a9de8c8ad98e23c5985793a0773bc9f13343c5d9391364dca199e13f46431c6787d1d49889d04e96514e4644584e8f2a39332fe34842932072a28a3906226548579272ae4fc2bd131162d491045a8e0f2579335444b41ed192ec464cd0792b44344e8c727e4ccc08a92ca8782dc6392712a4c448a262ec678b314e50c99a727189085451304c47940c869512a6a798e2444589b9d63344289097638c40d19302594264f516550c5993b1212ae3ac9d96e2ca9f89894f0f52645b8a317667823d0343c40ce9087b0e9c8818eb4cd01)
(k 9 31 0x34c35ccf1793625a4be97534a6144a8a926e2d4ae9768c8cd09749cab85f4990ea57cb887d27e8784b47a87b14e56c42a322bc74aa2296a4886a722924e50110d2c65e5450579495d48695d4c433c408d70e656c4b9de4b45e4b395b1024b4451565c45b8bb0b538c4a8a929e33493a32214a490113a5153328610d13a718a7a4e14753d2d0cd2ec38c5f927272a28c31314045c487a923d4749431524cd030be9763d42bd652e20b74cd2d1331569c863195264594578c715d5ccab9030f54cc5d899a5a53c5c455a727184c9390fa4dca18e929e2d4488812624e824d7951430c5d97d2ba5bc38d3126e50caf871a8a5950d163099514b48b71ea61c15e30c9955c9f9190c354461455a7221a5d861a6653d0144c4c4389491432aca59531524cc2628199e56c0f234d791222a45a8692928c881a4e1494349b9751ea56d8d1475bc29ca18cf0c319e988450fa1c41d53719a4cd0148428e8685d92d13325a50ca2a5e2067195727e19e40d275944a84795225ab89310af4049c81aea392f26e818a924e53d21030cbb1a4ab9392662649387915225a718b563451cb892d2024dca78b52723a5510be92d2ea51c2d4cf21a9095127238cd29651d22644352716e2cc9d14757431a4bc5a87d13e7186ba022029089090d27438c99a9e18677873080986458639474dc598274ef26e4bc6b86b57512a55c4e92d204b88e90c722c4658712153ca286ba721865789c8af0fa22ca28250eaae90d08c9de4883e8d72a4bb13312e5445988310221c9b89d16e69a262ea2de17620667aa251c229c94c4b08aeafa524e294f0cf26eb2819aa4a325b4598cf0c344d0112f19ec688096d5c42625d9514344644cd01514113575a52ca9c8a90c3102544a99870bb5d4a494f2e24e8598b5a1a4e52743d3b0d713b2d4a4921099276132898d34cc4e82745d9372ce2cca3a669684052f30c9388b21a29ceb))))
(br 133
(k 7 27 0x631790bf12216675a1a54cb69910624fca18638c31a6244999432a6899321245da5a2a2c084052d33c348a89d221ab0969292030c458ea61ccaabe60c438cd4349f88926633c5a96716644c9b8ad28a265272ba28ea48b9a6652c449912c255ca797926e2ed0d1663347a9432266848089b949286584999790f24fc4354724ea2831d0d2644b5810c33a456a2e2025490f)
(br 139
(br 103
(k 9 30 0x2e28ca720c70745a8b3464ab93b1deae8f504e41d276ae8851669283aa1a4c8b888221ab089cb3218e0d75c4994b43d435c9cad2434b08e22d219a9c89390315e575192e253c7a8296141d435d1920420c878bf1ea5e42284d9ae6e45985b8c71a62cc4290221a2cc77a8a17eb1831d194941d4b18af17e2cc22925124184128cd27620c229791669ca920ae9260a4bc94f21a388bf1165d8a38690991372c696a1a132188228e210d2dc578d71ea5e4599b95241104d9ae2cc4792d21a03a9c89c87116623c251762b85d86b84a1c48d047a920ce4092d1061c4910d727620c5f91908a2644088b1224941d4d33a42b6879471de29c418bf2f20499715248d8f211e2cc5dc7f0811144c88b15e53ce90ca6b8bb1220292652d04114f1e44893949c1a47113900fe3c96e2fc32a9256cab8bb1669992325a654c598124e29277979137684a787124ab08389ea4e82ccb8a4a19c3588f2f255ca484ea8e0f4ae94517646448952127524ae94529e2bc3c92f27629250c8d8831a61ae99835c41943634a2b722345da1a2724c8b9a9256c8c93b2ba286bb89c89cb164ed6329e46c464811a42726b9329b89da4655c1a643466a9249c488b53bc204f505253935c478bf13a15e29c4c8c713623c5f9234dc2ecef08f3d4090878319ae20cae86725e28a6993f0a63bc6915e2643ae8ca7640c8d8f52aeb481a68c88a434ae8912da55c778f56841a640b22102c0816e20cbb1492d4575810ee26c5f8af1694dcd48d24fc2ed2f14314358c8115d24e9c85da1a26e8788f49435c0c5391062d47789111e2b85793b3a408a4e44cc8d8ef4dd490ea48c2ed2513924a48c3898f6a4ab8a4a9e244a28e9584115791524483494527258c10226c9da6e4bd4330a664548b334228a5e474a1a2724c957119296ad94f2e22d28d8f520648d01)
(br 128
(k 8 33 0x1125a4bc94f27e228c32922c65247931c3f96712e2847a94f2ae4343d5690c722c8984baea18e9f88199a1165589c95729e464465492bc26e2296e604690a3b0a465a114b0c71ae52d393024c8465451062444c8e9342644cc9571664fc6190212f26e1ad491421c4ab9793425d89bac204d9ae43446545186a487f25e272cc97b1ea584a793f2aea189bab610228a348b311a2bca196113222c43cb72a45dc7a9635c42ec1e4c32b653c978e906255c668b1945434b08418b3122264a927e9d8b696332e72c5f99b2ce53d1b0aba264648797729631d23)
(br 153
(k 9 31 0x8689b14728a12d24d710bb4e4770bb2242585d8622ba5a88c9396142246b8778bf1dc9f8c9a3612d49049a721734344da926685f9a623c5b89690213911eb391b0d34bcb596f17e58c232d5ae625ad78869d211b6ac47a6e232c08a2ab62c65cc9baee2923564e5452e635c5a9371d62ed4b1633d4ab93f29c21a9694914eb094300f9224648689714e16a228311022dc30c8b0bf0a1a722842b88b0c33bca394e2ccab91327669829c47a7226ccd0d72de2fc5385719a08b4e42fd0f1e41883491220424d0d27655c7708946c1a6a481a47f4e45981fd190e4284c3062292408d2a1e46cbb1631494e52f27ebf8a904bccd96328e5ad0d28a8c9571450c4228891524fc7495d6542326b8b70ba2d4128a10f23a46987497e21ad58a90eb17623c458614e4350c31163347aa4e0e911e1e49f94316619c5a9ae44c458eb2761164bd4925a1fc429812f22cc3a5712b61844793f35c35d131492ec3d96e226d08710bf2642ec810bf34c286bf94930c1aea48bf18634c5a98126e264899de05f8a65fc9693706b2cc8d95f07f51c9393b35c898a49864fcab81894956c0a66b90211330cd30239ae34c6195712e264899de2925a9816ac54889b2a3d49d0892862844d8851662044e49d0c31025745691928a3c8b0a360f24585f27e23c1e4971d20b34e4d30a4ac646c9f88914534c244e932a6044352706b3d4a71521a622c4d8893348d)
(k 8 25 0x29240d63112a18a117e1dd252c248c4dc919d66544954f1493d434d811715d453d6913955c5250d29615f17e3bca594f2b6ae9235145149190d5bc5c4a4a362ba5253f0c2b422c650c778bf18e1ac488d23d48186389116a2fc5ba322725094b04894330231c690790848c8a110e52c8190a2724c92328a9385cd49232163525271494dc4492330268ca2820ad25bc868929d234c8110d085464b78ef15a232578b397e34c9b94f4b413b58d252965b4a28912ae106548a28a2ad255c81a8e2d6cc82747a8af2762b5251de434465a128a53d4314b28a699911475e4276a496328a55c89b72149495610af14329c6397948c0834ec9195228e40949296245710b8a4a24a9d92346c52ca49992ae44c87a5e179184204910d2284b0a5a2ba0892bc4e8d629c1882308e1a62325793b1ae1c8578424b41ae1dc5f90328657a6e1a9524c288b25a508578a71ae21c4e92d24ab890f4e4bb))))
(br 145
(k 8 25 0xbb0e31764ed191190bb26e2290d44c2268c94353c4dc979391d2818978c74fc2ed3309c94e9386389ca5e4fc748b529e4cc938620ce12240ca1a323a47a99e19e19e9ba3614e49c638cf1c64088c88915a2d41228c98646c899433bc44c9d0a711910229e67aa23a49f90d0c35e5011571134bd0d404c714244ca1850a364c9810921a4b09391161029f86793a2cc16e9c8910d25149d94721a7192726615e7784c9a62ed2d0b312d31ca91010ce3a4678a916a4cd0f0578c72ec3aca125a176a189b13a23c2250d1662f2464ad88315a52c9c9632fe57c7a92f29c699330a39a638cb08891522d4899de26621ac499a1529f8a38509764b4a18e915220c61a3640c434cc92d1065e4548c71d22cc5d89f2064e4cf0cf43d25)
(br 157
(k 9 37 0x40c38d47524979691062cc5088f1ea3bca994314953cbb9a146c0819021528d83bb528c9bb0e26b89b11e2927195b1666c4d08a14cc205811320ef28e3d4a79772d2264e09431428d893062b886198e3a4ab8b592d2ce334488d31ea38cd097728630cab8e95849f945040a32898b09132740ef44d7125a584668d316e1e44c88927e624a596325e5a4232549c633c2a537089604a48a48598d711e67832a8e4dc418b89c63342ecd31868da4a13a2eceb0d6ada5ccb094f2661024cd4927e4bca189b9d616b2049994f126898a1022a324c8a4a8a55cc48e954424c35c4cd2f5c53906b91b31a58cab89b33cad9331423ac4e867a5a93816a4ccb899e2e2ad9952a231d1914949c2bcef28e2646188f1423a48994f17127444c310b58ce23ca78c32050f0a494318e5a49ca4a15b44c99a5e2e2c894512f43c4cd6f3024dca88eb57414f16e194c1a3629e9b85b99e8c9451d22ccab83108f19e5493f0c34e41868c9d62d616e30cb895728a56c8999125e6b8e91422cc9fa1e3350112702cd1b2b6a48b0a4e999812a2236a1893b124b41261225444f8b72b6124bb4cc4590328e50c578c70c31714cd4f26e49c1d48946452451d1b2c240c9695b0f2928488c729e274578464d71128d8ef19a5749293212618e8191b38c4cc939d61453a51312f13258c5989f19e2a29690f4050d)
(k 9 36 0x5389d35cb893f33265cb99892ce56cb49790cf28e7a887a96928a1053ac6968878d32d28688c90f4dc4cd4310f16f4cc2d91926e5e47a8a1286a485190f62c3d41868694ea787a94f25a7186198e24a5781c687a4a668868778ca94e8c8af2be2849f82fcc78c343c53919524a1a4e27e2dcab15714f35c508a92ee224275491332fc9b8e3286334579762de43c3394b12650c548b51d24cc9f9471865e4969371ea5450304cd0d29e224ae8a926e545030d35254505153316a51c61a1e38c525272f22ac5392d2c63d5390b895131226624c509d22ba5a8a7ad2244bb0772645442ec452e22444292716e31c698af464284b89022322052d0bf18c18e575252722acb88b897e15e5d891142204b784e5194b4e30e90ab4e496849ad25c44d88f15e2fc265791671ae2eca89690e223c558bc92d264228891d22d43127421e928d728617e4c8bb2325482f217e998af25a28430a4a54d7112234c5d8892864dd0d05d95f2d2204a194f28e2a42a52d0e3265712a2a2a2629e04b4fcc39532a24dc2a24ca9e5ad131c605782944c56932284a195f102545450d2224749691534648789697633c6685ac4b91916e4ca72186132a294e206a48f54041712ec8c8998c289903074a4a4dc8c9475442ec63103264545010bf0bf4049c9474b4938a914f514a48c33ac24e52c318c2a5aa78f52262d44dc57d4925a02dae2a48d31716245a85f99e2ee9689953c4cca91d28c89695614e4b48993f2a62657312d2f634cb1867b0e5f4558b1abe2ceab88ca961329997f0a5a5a2657119a54c9f96916abc859ca4a32264464cf5751b)))))))
(br 76
(br 146
(k 0 0 0x0)
(br 172
(br 133
(k 9 43 0x12cbf10e31d3f15549c3b89544c51c555273065ad3f2ce5ec6648b30258c850bc9674fd2d14723ca98b384fa2654c4aa665cc13a68a4616e5185f830cbf14e4e88734c2fc5b95a0a349cb318225a44cc7048aaa67858c718f54fc998953025cc608ad31666a7a0ad28e9f8aaa4e5ccb3a2e246ae94b07a87a97e5d51324e53cc284293aa6827e968d1554c69470ee1eaa693329624ea98cf1c65fcae94f25e28e53ca99131c62cc9992748cb9a6217e45c930b312612662cb394f30c5753143c186978e30a7aaa66cb49233425e4d689b09d2ca5e53d25a6146686689d2142fd6707d33c878a30972a4244e312a31c1365f982938f522e81849c27cc74f47a871a1e1f4599232ea45ca6aae09797e2dc61a62594e90bf22ea1810a18e3a8cf2f210a54aaa9697f30a2aa818c128e2ca87881a9e20666896ae64bcae840d2755c2fc930345551365d4a3b568b84f52f3d45fc9f90348d370aba2648cb2887a0617144ca3a5aa88b182fd132a46784b5132aeb89172ce24e8793718556c3e8b333a0938c319aca9034f55512f3d444d4312d54474a8a0134a7594aaa5a4c4678b70c325a16d51d652e214d49c9b94b29e44ca1aaa33c9d19a6142dc81a8a24c40ca32ae2466384e9662550d13f266102938952d2604ae93109718610e244619470ea938eb19a31c38cbf8c714622ca994b26667a061d149c98a9e10640d230cf3d449cb328627e3d44dd3324e8984dcbf16e19ca198f10a44d0d0719274f46389ea2648c748f5286ab898aa245cb50989472b62dcb888d30e5153f22659c348772e66049189faae24422630c2be9895516a5f88d2ca514f52ae13e2b4c717314e1cc7585f2a228cab8a924d2f0b52aa31c868a928a244b299e1ea5fc639572ce33c75a2e14660855c5f95b246b996543c215274542ccb292329655ca28c120633c4bd0f21a45d01)
(br 139
(k 9 33 0xaba262142865b4b99671a6b292d2e225aaa8c4a6e3d4bf86a43a94f21aa3a722324a89ba8a5dc9794e1191551d47a97514f4b45a54512a539770e24bdc902fc489371a626c578ad1660643bccd3223a4b4aca05b547594a58b72c657cbf9672ae40c63a4e5bc7496930c51d4d1693d4ba8952ee5392f63405954329e5fd192de5d4b395529c8992f49c4997712a3d5790c99a93465f4c1a4e624d292330a514c79812e624c8193f51c2c6a39890ea2ccb893f2ea8c94e2545a8f51194dcbf93b2ee4bd5b0c31ae25a1ae08b4644b95a51c9faca05599a2fd193d4245132d655c5949b93a2544bcb529a998d6a1e04e9ea4dd331332264989555415296a9e2962963ba1a5fc12f24c35c9d09330cc88854cc4a94529e9c8b291913ab4817eb2896ab63a4aa8b32ce5dc9f94e2069788ca9a28e4a8b515b514bca4ed5807b2bc999ae31c5f8b31942c86714f2322048692716626cb8a5a20c3e95507311e20ca18bf1d4232578b32441d42bd191de122328bf344c28878911aea288c99a0bf29ead93327650c918b328a594a39ea25403d89a50c50c835945987319a1d457895464b193f2aa274b507b1a24b42b6464d705a8d2938ca6143e896aaa2aa1284890a1a2a289b12a31a668969eac4819a3aa323d57d0b50a195e9b90d10a254a2a726782063aa3231c698c32ba114329a510a5146890d04293a23255c5794e26e668f5594244ad1824689c8c327e50c4693327613907526e53c8794b6a448d9113967458d7927e50c46aca68823565574b68b2aaa2aa428b309c95e678a7aea31c0b4c113308d0c32722285390a688c712a304679715142ae56ca5a8a33caa8752468689d8868cf4bc61975246464c08868eaa68599ae2722149d0bf3d50112f19e15b43430c57a862665fcf50c321a5ec6394e59c598ef0ee0ea6794728aaa8b5ada3ac3bc9da4e48d15)
(br 145
(k 9 31 0x15a89883116544bb98b26259d3d03289793f2f2594999372b612a93a32a38a928a4b4b8939048881a8e1949689d59c7a9a92b64cca892d1d43294d23c4f9af09562c655310cd514748989524e53d15627e3acad2865384e9660c34f50f10f2d444cc10182b293a3d4b39a91d24c46895d12a2d4a29192769e9332dc07521e6083f93e24456856a7a2d4758d30c3274af2661572d48510f4ec20c50c699750e2979330fa55cb39453d444cb30f51223aca7454061a5a45547262614a689528a50cab95129c478ab1bb31c4d9372262cc8788796a8687a90f0b74dc7487d29e50ca885b90f182464519711d44f49d07531ca6840aea13a3d53116627a2ba98860a064647a86925425e6890a25e31c31d3d10a3d469a2a25e2dca70d128629c9b8c743501059ab64c49f94719a53c7a89f93b24e345190cd23c3350d13155c5392d04c41acf507a165671a621ca785329ca989f0ee55c878ab1068194326e21e8082c653a06464809150ee4dc4d98e67821cc711327c868639865442d47f13a244778ab16613a6784fc9f45426d3320215718eb2a1e18e4585fd3b3344c4ad0978ef21e899820c089dabab78b533e5eca188b0b51d4b9a8e1a29c83587d28a50c9e8a1a3253c305791666acce98149c28eb793913b3bc97ae211a49cad04697b44d010c308f15a122688a910a5144a9ab1455c4bd8cc97b49d3d0fa534a78a2a1a544baa1e0c74f42389c8bca7a54d1329e4dca888529a5d4a298b1661f4a18a74fc53ca389c90f26e2d4939810fa23460a26404a1aae2a230eb99652de59cab8aba7e50c9da2a16a07f2d50f0618ea2cc468a72da2dca98d108a4050d4c4af0af0fa4cca594514e0ea669431664542bc9e89d33c549313d4e3)
(br 117
(k 6 27 0x44d332ae0bf2a65f93a17c4d8912021a52f10a55c51caf1311fc2bd510c324c09344cb531c274a91668a889a8a4fca688994f28e54d2d26e2ca9c86393916a4b46b94719a30cad92740c868a7)
(br 138
(k 9 36 0xab8999ea25cef2fe59c6393b4bc5543050f15d30c4ec17e5a95e2e25eccc89f98e3d4b9847b0e5553d0935d41f40eaae90d2ce578a396e6944ed755a42ae5f8c7544575630974043c855498a7a1fc348e921a2dc3888f0ee1cc3e9672742d46b02b4c351c8789d2f658c9d8961012bc8695d2340951d4af17e1a44d90105f8ea2ac4d8790d22a49332a15e254398b215e3e83b93a12a048a389609f2bc3987f0d626c8d3052f097182778b2897a766047a8ef2ce25eab89ead699a260c32a2578878b3ad668cb1a76186429811555942fcf530e2264ed330c33bc3bd4b28a08ca5e434bd94b16343ca2b2a61d4756c2765e4cd87b2ee30c69cf52bc4b9812e65944597b10e55ca58a3266a1827a064c30e61867789310a5143487d13631c518c14bc989a626659834c9d0fa25c4d8911261ea5f8a929c17e2ae6185795707721e4b90d30a5f4b8aae3a4aa8b60ac2d57b1564ecb385688331c5b89b2c60ea5cc7d0d213a4283a8e616e1266395221e3585b8878b511927caf08330c4049b3051305f95e7a8518973bd2f101276555430ef17e9987a9a62cd53028c3e8d32667789897e31c429452762bd2f33c2e630c5942d42387d1865c48095e27c3c8912ae2ae1266397e18616c7f13f2ce544b29710fa5143c887952245930c32745e443cb53044fc4f90f15a2747344c4c43b85c5572e627d131864ecb2ac616e2fcf529613e998a30f53bc44d0d0b7266594868ab2a24ec5787728a6783494e97851a867180bf2146189e8a9aaa50cb395e15eb584ea1a8994b1134cc226aaab64ed2f16733c598a71de60527)
(br 151
(br 137
(k 9 39 0x6189c8f527a554a188f2622543e87313635c2ae689392624f46b95e1ae4983a95a0c15148199514535c3d9af2aa594368851ea2b4488d68085f96a2a4938938ab11a1862d4b72022bc1ea5b8771260d21865b97e40c2e25f8631ae5e4af0e60da4884190a1ae5585b8856141cc4893b1ae5aa7a18613d2d44292d0ea5fa9a0d74f48102fc651ea9e9521672bc488ad0ca5d4a692d0d66887b016a7a6087d02b4c32d42be5a97e6845b9633524e4d899112268c8088d2d25f4ba93b2f2344d6a620ea2d55108d2628693a21e27c618ab8b551d0d11a59c9b95334a53c4f8ad30a5c49e89890d554548ba982152b295e15e5b89526615e09f244d497e4293b0af2aa7a89e89b95e51c4a8f51362ce4790d40c1f44f4af1222aa205314044c55113d122a28ce82dc57ace6187aae2434a289daaa2aa8085a9362aa9889535e9c8614914641dc348c3266274988a28fa6bc4889307716c9d903182688a28751cc2fc4f88d1a23d4398ad24e3d81fd3324e779c620274825c358b71029e87b0b61cc3484b10a304558ad26e1f4988830973bcd3043cb54c44787d2024e42d56510a4642795528a1368684053127250c6b9af232554a28b52b49d92d1d234cc7)
(k 9 30 0xd11392fc6785f8bc8579868089e8d133c35c3a94727240d370cf2145549999a19a1f4be9192663a49507d5444cd4d2548c89330e4fca888318e304a38bf24e2b4618e91365a85f8fe27a4042fd0315556c61a620d117e67965186868568310e6204638a321a186304678c72a25a8ccaca2624d8a39652724cca59972b69385790a18e18649b5e2ba136818c31ec49ca6881a6252d571552542ae5540689b0fa5c44a95e40ca689e90315e5a90d232669c61c62ae52c8192729a5ecbf9532b617e24c578c113140ca9ae65547509335c1d53b13b59455d5113119a38c955d42d42b59510d5e46884c4cf15a51c609872f230c30ca996b2722dcad8d11ae868679263a8baaa216a30c451d25941266b824d532f21b4bf26216a30d0324e2a44c4d10b295ead9374f435c81a662663a4d487d30e5acba8d12a24e498a760d71865ad754041f4852750f13961419e2545f8e30e349c60a3228caa9393bc16a679ea19e6985944f9ea19e30ca595b266938d715a2dc9c8c72a2404a70cf2322a4608a593b0a72bc9d4b407197355c9d8d70650852a4914f4ce8618cd43432a48aaa15e74a1e34c5392d1ea50d45))
(k 8 31 0x8c91933c6912738c9f9572fe1335954715a2cc595430b2a32b588688a53c2a621e939a315a58cb3903464a7a6e27a98833c8794f2661c65a8951a4a993d6347a9550a9aca4dd45068aa6a894d0998e324e2b4608b71668c8ef05e0947a93e21e2bcc310d1523449d10f5c4435391034b4345012ba16615d4049698212d35c9c95d26e465651333444c4e310f1de59cba8852ba51c988f528a464bf90d2724fc719862626384c4e35a421e9e9472fe40c8c8c121a38c9f9390ee4dc639262724b4a189d54c4c480b1289843d271a62ac608ad18653c89845067a3249d3318e24e7188090a2268688990f101574a790d4dc232719de1ae44c578cf2e25348090d274345391133d48d)))))))
(br 133
(k 9 37 0x25e14e2b65b8b31023349995349cc28b1aba2d29b84ba7e16a1527aa4e29c4e93719a34c408d126648c60a7a30c63a0626e18e81a8e17e05fb323d53116a574698a30a7334a3a063046383452711e4fc4b8d317e51cb71d45e5731310b5146cc9232ca8791304e913152988a724c8b8b4a5628e24c7d07526210f2065a83a9ea29c4685a99a2242d55d664b996530a45c3e9421273d4b6b920b54c4679651222dab99554341ea10681a4e6acb98aab0224e9599522e43c8511b22643ca395d1ea28e1632f659d2f36667c4997728e2cca196d46cb795d26617e89891a1e21e50b321f4555812d24ac43c9f9792ba2a4c722e3ad7106682367a8ea48c598c1344134a90652741d4a112644c95850a1e0ca5a8610baac64ad0d4c4ae88927e214b29696242d4689712c64acc288521a30a5e4759265b44f59919e4fc229652d2a881694ac8d90f6644896a2dc9193324e45c758caaf22cc328f5152604b887d312ab85e5550c328e304599733721ea95a6258ce49892ca50c6acaa8d318e66c609d732a1843b92725658d130855440ea3d497987664bc93f22e594c288516630495a6e968bc8cf043c595e4a8a6216e29c678bf262194489794354511725a22c4b963146544878c130233c6396d16e5145e4a910325a2dc3b9b9102988a10d11d640ca19332ae54c9594f2ba5148b8b327e34cf527a8080912d5032da514bf1a633ce9)
(br 139
(k 8 35 0x1341345799e4cc558b30d62fcc887f1265c48992b09a184d290d2029c90a30454830c68b0a2fc5b94f1522ca2fd0119e305190320914e4cc8e91ae4340893304a1a22688ca4e234638b30c2304448cf0b43e9690234b1aca538818a91422cc7b2ee4ecc889ca021aea185953927e48c9d94330cab83f8a944c2322a5014ac2264ad014bcb886792f1864ec644bc9654050d091af2644508c12ae4ad5b0b2a7240d335140f614e868cf5157509119aaa86441ae40cb192f2aa53d854e4cc93333cc495b2e244c508e92864ac0c867a1a2323089c9865a8898b5206094229752aa5a433c6185a4044293a0cd2d499913256062ba87d1d2204869012aa19a080a72434cc93326e4edd116eb288d1015d4b488919e1f4d118221a4e8a11d44cc67851d191ae4ad4513a96816549c5992d35c4fd71464b195511a5145392b18925a5c49d8b7256a38669862e2b48a11a2664999ea33234581)
(br 145
(k 9 29 0x8daca43c4e84299a4c451c15d51ca7464f50f527a31ccc89d29e4acc0b0a0752bd51127152304638cd12f464b5051ccf4648908caca31c9595d1869d8879d209f8d3186164f54642e287a7a9c89ca6655c758878ef09d2765ccc318e3050d11b1d24cc6989f2564e46694226296848868a628984e46b2f2634bf866a4e23c5994329e25e12289ae25d44f47532a0af15349c9118e304228752ba2da66a326042d53113b4ac16a9c92b19e29c429753362a45994f55c0c131d6f10e614538af1164aca19422ca15e574b524e5b4408850c116619d711528785d41d8ea18e30c779532fe2dc6796a5c40f422465312b68cc94211442a1a21e262274af19e214b6867a9e334bf97108a224a893b1f415e9c84f8b715e2343d91b14e4ac29cc3464998a93d4e309f0c12ba53cb893b15229c38c44c4f95e8c8610fea3863a561a2449630894e438ca11193d4434b28892a22850f1d24cc7592d51415e334449191a2a38cf1224e42325389f29e1f4850b38eb2a23a4c093729c63aca0c325a3ac43a8e34c229711123449c8911065949d0c0986514448c71940c353c509374bc194c723c3449b1452a414730c9694e46433d2711628c2589113e2042c8a11064dc549ea43c55853a662d460a060c344c8193d32a544a198123207a89f2bcd133c4e9751a64345087aada19e3e8429663041d49698e152878624af3361fc9baea3047515627c5b82527a2cca985d3822343289d0b2114698cf3724e454a623a501)
(br 157
(k 8 28 0x80866a5e55c4bc899014c4464892ba232a2897a7e0af4bc778b326261ca78f52aa3ad3904b8c726e71a561de4c4aa90d2ba3ac4352b206a38a3a662026b84c50143c43cb88c70e34c4999522322a4c4a5a11930c998c7152604b290349c404e915516a35c7490f1314ccb29273024b45487d10a4e85487196a214aa9811123347a89d4f45b48c9953025144e5031d646c7a95d1ae43d69098b1250ca3a3624ca896b2ba6b89b05b49cb184885aa6249c9e95d1368790113d5c4464cd1191f4c09552662327496910a16a435390854b44354512f3d4cf)
(br 117
(k 6 17 0x1332263044cc7d2065bc25a8d9131a65c4912d2206988931de152638275130fa2dc98ab6266a38a2aa2334938b5)
(br 137
(k 9 37 0x2ae5748193f31654cb18d111a194af29e4dc9992712251427257833257af258cc599135e27c418724ac3298e3bcba91b0f530a5f8ab96e0b54e50d38c2dc10a688bf1225790f10235c6397127a808d3007f5cc49a02184449b51564dd575e49e9821334f4b2aa23a43344f4608b717e2343290d5e5691792a42d5950b292731e1d49116e11cb382d4bf3d4ca87a8d650c638d71d234ca8a320850ca9828095e614aa8bf169284548f52665447d032ada9a33724e5572fa58c5750311a5cc939533622a4a29c601b6e45f8651c657cad8a12fa244ea9992361d42ae404835d49c83325a9392022844686528a71b6a2e6d695d1a6bc8a29a22e62ac689451222f25784517e2a48083ab4a0ea40454831654128ba9010c2329551a6d08ccaa212b66438d032c65fcbb9732324e4d68d11de5ed3d4c430c4f41ae2c83121a1449f96305a224b566443d730c11f4244d1199114a79332aa10f2e6718ca6146d4aa9ad30a9c82caca0b2345710d1404748a910a5a49d05b8c117e6550110a3d4308c70ab9ea3a4489552721847f14224c3a8a2aa249d2d)
(k 9 38 0x8ca625547497b3163446b94f2f204196a8c8a311a5cc9b95516a9894714e7448c8731265dc9ba7a28426261a1e34c4f4d113d35c60a3616a1032d435d5d136234aaa62344cf057a1e35c1c8a11a25742bc7aa322ce428a765429640c48a1e19e32a5eca79b91265ccae9892f29893717943cb28d7119332a3a363a86b87183aa1e5cc308d10fe24d3128e10f664ca9771a262cb98f528e614bf9370fe33d0331214e14e7a8d12c68c8678a753c43d653341d48c8a11d226c9b871a1ea9833ca3a3652c464bf18e304ab8a114743c46d551f4a182ae5a99e2ae3a49e95e5ecaa9652e254d5b05a9874f44642a439a3635c4f94f2bc74a561ea4488cad211b2d4a389b1ae40cc287d16330e2fc4d99e624b48e92865944c5195440c316a6e42a5033123a4229ad43c2d4810753453115174438d4f1b95ccb28852d221eb893a11b2fc3a8cf256204638c313a2f2689892aa284749572a240c2f254c4e9b919e304aaa3630d314042321a25387f1268d859d792c61854f1421d44e9991d20bf4055528656ca8a5a26216f098a069e8896651b28e214b28e92b66149f94b2a618d38c878a74649694349c4c48192b3164b4c38d130a29ca78f51712ba4045398530e3449694f1ea679274e40b755c3d8d33342dc464e313e54c9b84b99e1ecaa9432ae66429d3d1a27a866a564b4508c113a778498cd2ae3bc548e91ea4e4a892725a998ca8bc9952d444819e87953286578c724e15e2449b9432d461850ad24ac33cd72aa5c575055ccf2bd5b03a84896a2dc6194b2fe50c9597138c43c61ae635cadb1e2729982444ac8d89119e988e92723aa0211449c8509161443d6511b3bd0d17b0c115e2dcc38a12a630d0f26650c959511ea4b545)))))))))
(br 122
(k 8 26 0x2ec6b8359a25b86b91e2449587d1232cc22c970939312dc8c8e30fa21c8192b27c35d3315611b2ec9b87f11221c3e93f25649c5385da3277852cbb45ca91a633c4dc2249e97649c679170d126c558a712325649c5396942ccd13f24e3c82a54f0891644fcb8a2e5785d90122e184335851125449997119e34485a8a0592a4b888131250867933179464aca720452066693d246544a28d32e22a49c8eb2261015249c95915229e6b868a762ac4e4d30ef4642a45122e1126796e1427189126697816438861464a2881116144719593421343a9652a25ac8597127a0e3464b29a127e5e4b88eb06e1bcb58392164f4a92726384bc8c92322e0751e5492ca1849e9711022848599a35cc3)
(br 162
(k 7 22 0x1852f2564b496525e5c48686848b96546480969142224d116915499824c9d9123128b92725632c39154b29591335c4224d106548c434350f20fe4bcb8840d1729cb295b246428289b934248c454e419a8c9c62724644499e0bb08409a8caf20e4b492b112404b89891014bc9995221a858464855440bb08480a1a49cac82dc32a325a4bc98124e55c659a222ec28329020f297857ae219699886892102988a10212a4c1)
(k 9 34 0x9c8ab8b224c248714e40e2165390b308229c391c62295d0c26d4ca868a062e25d46502a2062f2578620a75748933425e7198224e31cae88929e4cc578cf18243ccb0852024e4748892ba134328aa0e3122688d71d228c57a762862024e51738a144ac8e927630444a9222ed288121660430c9990b10b19e4ac8d8cb302524919a20642a85ba763042165389b1ae43c89951246604891d29e83aa1a13914e1c61dc5394916e1441c89b5d47488b2660143293d13d2264044f93b2922ec779a220460ab2244168890851549d0890b2124999011014e41a90b10250835d591a219ebc91b202464639492a43449e94f2ba614c891b29249c1372028b849a269c84929e22644844a062f28d811744db90e4a78410c2272488eb2061668d8491944ed271990c32662cc898ca40889a4666867a32176548c10cd42c1a2b8b022261149e91b21660474919152205a108b99a46c8994f1422a44dc4292f29e2a4938a1345890e907913a4bc408a48ca48a1a2c24348cb2ab28d882bc91a024f4859a1334ba8190f20f2ca9691174641c44e8ca4ec1668c995244244678ab1762dc508cd0320e4d10a13a4244a91129081994bc4996329e49c9599a45c9095b14e624d093b2e2525191a2284c08e928e42c4890d1f417930c33caf274959512ba68463845a764f4719191562ec3e8858bb20633c49c9d156688a48c22322752301164e9030c48593b24224455ab25747107930421ea490b182249811d228531))))))))))),
(br 85
(k 9 38 0x1121769893929656c2393f21a28a6093d2ce1bca395924a45c5548685cc58d433049c8379de4dca588b2365fc9f86b45caf93110628d3b0930ab9767788323c2369892e0fa5092d1664cc1a658d1727e23c51953266514778831666784ad311322d4568a12aa23c8690127a20cad8b328656424cef26649496a5e22a4f89c9a64043a89107e0d49f95330e50c478670733942451b1372ec41854a8e1fc4b99e22c6085d9173bc4d8b50d219524a0a6ac8990de0ba3f87133c4ec1e9bd24a56433d6722e1dc7d0352a6988928d219e176b3a5a11726c9b9530d24ac29899244244468771324b88b11503e5a80fa5d88d13645c9fa8e7782a49b11a544778891224545d95312e608968bb2c225c9b886a2e26451c8b8a64795e25e12e3bcb19372ec9312d04aa5a50c9595b45c4996601747d1542497614c3488f15a26c3f8611ca4fc45942898998cf29c0fa0a92b21dc3488f1a94e51722a8993d24a1fc5090d1120f4959572c654c8d833a8a4c49b84b2bc0af1f5172365145a9312444187507d27c538a332c1431962543aac22245698b2368b9151172769b95127a4c45087f0a88fa5d83ba8a4948688b9a620cab8a740c282989871062a46794722a26c5697720226e11b08a3e89f0d29889b2aa50cbc93d2ca56c679470773bc8088d574869332b24b47287524a29c8b97e07734c9595b27a5448691529622c999770d24bc9b8a12ae29c5a8c1206514988cb1313bc5f8a3236918236a089f16a4e47784c92e45cb784b9a61a6678a99364ec454a39654fd132ae284538bf41c2a4839452a225ca1841c81aa226c9994722e20e4ba5e55c23d3d2021828691503e9414dcbf12f3bc26e5f8ef4c415e5f89346c21a9694e13740d2309ea2e48c2386720240c9992d22a4fc53896a0e9d8544ef26e454a38631264043389f11a1fc5687312e6984ecef2cceb)
(br 71
(k 9 37 0x3193746c245170e64b49c94f13b4045688b96e20c3bd3109102d95e1f42995e61c4186f03f24c51d4d1427782da9e5d80eeb99612bd370a995e9f8404af18c468a390145c56a261474dc868bb11744c4593914211d0304e4155011420f48a8692bc8d88a9224f44988345ccb09b91744c779311963a81f4a39172bc658754940fe3acbb19691889a16176244b30eb176728a3057a2e15e4892e0672022441b95e5f4929532465149890d21646ca5030abe0a2819531425bc9f91b2ae4ec4b8630de1d48692322e45452a0e1d60eb41c1f4ef2825d92514a32c9f02de2294b216838913044f8552fa514978a32a64348a95d2664945989d9de2dc25caf0ba1d4988a526c4dca713210315e50452a62101246819d65343a848ceb12656caaaf21d69992d28e0993ad0d0859223ac868472ce1fc5b93313621a9789312e51c57a9e0e22650714745c46d252fc28e8987702a4a527a4c51b32c6750b11353c5141768994f4ed3725e07753ca089927e2dc8da5a276ab81f47741c1dcef1332361fd17098917244e503a8772449711726ccf03a9152a619c4886f1dc4d8ad02765da5a19d130bb4343989129a2269f95711a4f4a9a0e264599631153ac9894b01423b9035bca28930c61cca991541c3f93127e14d2be3195e2649e89b29655cb18eb1663bd2f0bb1031321dc2ec9141c778a127e32d2307715741d0b10d1369285d8bca2625a7593d2fe58c9293116632d1b13f15e4bc4b94e1234bca3875a7e5f8b783aa3672825c3b86915a32c498af3042685d14a1824694108d4e452c4694107a4fc7d1395a45bc9f9072d2758a78569823089f96346c4e4a793312e55c9693b056a7a758609796ec25cb322a58c458aa27292865a16097a265784710648c564bf29629aab87121646c929631264b4e545c2a22a29693d14e3a8eb1ca51cae8ad11a294a593f28a2768d81b14224c809152c632c999312164941f8af28cc3)
(br 57
(k 9 33 0x14245d1325a9b93d266216939311464546088b9d624407a9695b29649c9191528213c49c3ba8a4f44593114655c8599e26c42cc31262262764bc50a8a52c9590b1864fc759150cf49c0ce22cbb16e4fc7589b1321bc418ad27c5145092e45c25c3b98209b5149341c22e9b99625a45cbf09397e4b47591513632cb893b0b544c4c91726642c61a060ae89712a24c8196f2822d44ca2616e45435a2e56d370bb4cc9f8d097e30c2269b99605ba6e808e512e2ec26e5d8e512e4fc8b9122549999e26c2dd392ae25a9395e25625685a4a26e1672bd2f27a1768089b1222cc42c971264c4b78cb25628ca585da4e4cc5155714d22691867a2a25e49c990af4ec4ed071a624e4550312730c2dc41c9f17675813140c754540a2a6a465faa608b8cf44d0113e0d29c857aae19e4b92510633d171161844189f24a3045b95b28a4bca992b34c404750cb2d427d231174541961a44b9231422cc95937124a529642c27267a4e0cf16f27d1310618c5994f07e4ec938932ae5d849c9716e32cc314618234ceb11715e2944f8bb28a4dc6797e24e14a80a062b25343e90b15e30cb89032ae4ed510cb1824dc809452a225e698eb1462ec9d9221732765b9571271d64f92f2062fc5452d19e83a1a2e224c458a316632c8993724e26629434c772262bccf10620632c750cf41c44c5792e151244990938ea2cc9889930c27a42cc31965949b90716345467a2e0b34dc5a8c12a628c5d96720e1a44988318649d3b0bf3ad1b)
(br 134
(br 43
(k 8 20 0x30c9d88390348c51d1709113945d330c32ec9b851d1729a564af0af2b29788ba5620e276a8941112554618cb2564bc5fa3615e2c2be89d9de52c9b90722a4b48da4e19628c5d99e15e4ec9995313e33c9592316e2ec518619a64b49794540413e9789312211626634c7716e7786192e4dc25c33caf45c46ca38cf1845344987796f4ecc113b45445ccb09f25a9384dd2740d131070de619652ae26c4b9de22ea793715e1de5d85796e14341c458d328a20c4da5a15e6088391a27c0ea9697e2464b5030b72de5185d90349ceb)
(k 9 29 0x2a20c3454498fa2fcce8a11471424ac264972e2405451176c4a585f8af40c1768999e2c62eca5875206ab88990332c20e33d514ec142a28eb11719e0c8a74e430ca98a997628c3065da6e0325f8cb22e15e4e43a95727646c518bb33c2e8174af09a25c5452d0af32c508821e832c6193b1325794b1a45289693b10730c348cb0ef2bc4b4618cb44c29499a7219612e3393b0fa8b96a1a61fc4b8bb0bf1a628c5d8753ac29c7d19e30846c779d642c4d92f0d341c2bc5da8a44c9d89c8bf45c1d48d1460ef2bc9192d25625c3a89b17e22ea786f1465446c50705f91b2bd2f17609a41d4d11b25e81849a166186988ba5a5989d91312626ca99332ae48ca8963216514a589f0fe40c5199648819cef0c2b99650ea20c4597b22a58c9ba2641cab90b0ef46c20c50a2e16a45d2d07f25a27cab9373ac0ee0ee4a9224549290b14a284a709726c45ca59513bc8d8832d43f8a125655c4ccbc96e5144f89725a2ec2dca8a6e266ad861a0e1414cd2f0a142c8a9a61760a74bcc340c5345845d8afa729d92d26e5e48190b49c34c52869a762ecb30224af2947790716620c9685793622c2685788267824e9993b2ea594ad9412b28b8ac99e4043a92b10627c9b87f246544a591b2164548199624841c7d1de22c4989707a1144486113e0440f8578ef174244122778fa4b441c7792a25a1252f12632d450af1c457c5b8ef27641c4f8da26e4bc3899512e244b08822fc202b7895161454a59411d65fc8986145c515270af0fa52c4593720e20c498ef17e1849392513e25c6907d2343bc5b92f2062fc4b9272fe554a389f02207c2283d2d4c1))
(k 9 28 0x4f8af49c1dc60a2e2ae67883aa2276598aba5e4ac5b8bf0cf0cf4ec93a2a17e53ca0a6222e968819961163ac4989f09daba184958670ea3ad6f08b4fc8189709f50493881849ade3ad171172cc176284459172bc6f0cf20665a2615e928b98fa5844c9252664f4a195e12615e9b897262264ef0988af1dcb50a52cc146779821de53898a7e26e8189ba5a0ea658ab89b89757c378cf20648ca285f2f24bca09872661264dc678cb2064947792d29cbf033d1317e4f4af2ae2d54709116628e578a31062d4498c14ec33c5aa0e2be07141d132622ccb18978929325f88396a48c41c751964ecc30578579229d93f17e4ac838ef19e1fc4b99945c1c42d47b27a2344a87d0fe39456897986144418a316630430c60a2e1d43082bcef28e1ac9f8a34ec4b5071527588b8928c34ec4fccb17618232c256a395e9389da8615ea2951165266898a38a71765a47593b41c49d31077113276578a11d629c599153bc5141dc8986f1de2cc269222ec19c5327a544675310ea41c56848a5a0a7244e533c490d309d95e1fc2bc4512e5e49197651c2bd170af49c28249cef27e45d070d33ac41ca30af0de1fcc308392730c979370454eca71370931224b4468a114a13c819452266989715a49c50cc31462d8538c31152ca4b9661ca2ec3d8d325a28c4b88995e25a9399e22e6589887508d12c2f8989d65f8ae8d89b)))))⟩

theorem closed0 : ClosedState 0 238 (0x43004000000000000000000000000000, 0x100100b0018400000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x41006000000000000000000000000000, 0xb2018000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x400000040106000010000000000000000000000, 0x100004b1098010000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, true), (124, false), (121, true), (106, false), (136, false), (148, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, true), (124, false), (121, false), (109, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, false), (109, true), (148, false), (154, true), (100, false), (88, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3.result
