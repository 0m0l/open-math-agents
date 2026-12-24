import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 1 partial colourings with cells 110 red, 112, 125, 127 blue and 126 opposite to 111.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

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
theorem closed0 : ClosedState 0 238 (0x41004000000000000000000000000000, 0xb201a000000000000000000000000000) :=
(br 106
(br 133
(br 117
(br 93
(k 9 29 0x4a51f1a2484a789728e18c498c320654c2e93b2662c41fc25d351492c68f94f2422962a52914b2dc3784d48924258a2e0954a44999329e60cb19032a61749d9472424cc58ab226a2529688328e4844d8484a753ca989712640c9d8c328c45c8fa5e1211a2534a494729c58ae609547ca58b128e48497a4626a88897a2a2422a44d8631661a2524a38c310626c5590e4544b9693064a4a689327654c9785ba6a9884a4484a9040a3e2a54929c484971864cc58c559712964ccc185129a4ed3513616a978632a640d3d11744c2922d44ba3e12ea888d18a2942d49b1292462249a9152423e811f575492d23b83bae623e4b9590be26d750a51bc2ad2d18645c27a6888915d22eb4a260892522ac9518a2d48b97f0aa524298c329c254591170812d4538d12cc62cb98b51362dca931c58c31c689592e2a88278a71465a89791e31431c94a5a244588a90873044b49713aa184a5732c6204a49332861745892f2ce18c3d42551f1f413aa4957454524c316a44c356a4899a6a25a9092926e57c3d426a9e10e8f85288129257ca787f18c20c968ee2d25244e98644d1708f25a25a90839a3e13a31896853a6a27890a261522545d1352d4d112108715644cd108f4cc6187f12e49847d3554429c9482e897a525a9210c644c50d2d0713142d4a911f45c4f4c331d07)
(k 9 36 0x49c9e8c11022c4c69732e23d49a8aaa2e53863a6e53ca191314e3444a84b0ba1bc888a4a42aa93520618e8b8610d627a3f8d30e22044689d14a314588a31828f88b84b4751322d55528a45429c5885290690a0e18e2d48b9211462c46292e1863c80908ce2748daaa688ab2c6538a51072d429d170ab4bc8993713628c28d1f08125c29c950f21a65886893240c910aa8b514a618b1206254518c118a4c45241072261f43f92653c459595544288d13a1c44a8d20e46288118218e4c8b112e40c8a9171463aad20f23022b22c43ba5a348592a22d41a5312224f4bc96e11f4445192f2263149e87d26653cb096920e264408b128a4549a82dd2d26a8b88318212268912083ab25243e943056507204c31464c42bea493b49c5651f0c320d2118226413534c41a9254cb485ba2a10e6183c94948489a2e1860c3524a72261fc4c91726e224911692d459c9093d24e4c4a192f23e4dc898951461e4d113740c1132426243da3e45cad85d10a21c1f5690918ce4a9565242ac889132be2343787f046448c50f24dc57c9791f2224b4248850d1224698c11131fc44c5f242156a48498f2314a10968ee5285587f22c1265a8a50f625824c3b9422c8285132de5ac3f8a518a45cb718616a4bc2f9590f623436847c89aba484b9959206338509a21e4629171863588f97325c2ac5a8992625ac8a88b186a18988919212aa3d44594911f2247512334c1657f2ca2d40ea1a53d22e52ca894522a49c989352ce5349087f0be358909865398ea3830d074a418224425d172aca905889929cb3))
(br 105
(br 122
(k 8 33 0x27a41c2c96b1061d4a889d14a28c4b92a27a1d4a28712265f8ab25a4cc458910f22ec4d42cc5da0254c439370d21c43a94756447d03014e8f93241c9b94f0d2808bb106244cf08f94e22c891355242cd111071421aca99492b252c4396b26628c5f8cf2c61c4b884c53f265290b31165242c8690f240c1ac4a99e244508a52042fccb1471764a44e8a127e55456459889292808752dc13f2a659932544a694926653cd498d2fe28c5b8a12e21d4529132224f4969630a15544894720e225790a71032fc889552522ac5ba5e25661830d2b059a56b58bf28e4bc8f8508a501f9014a43a8c12b24a8254a12b2978619462fca70a4a624bc4d5590ea3e8a491f252bc897a2625628c9791f2265644a9794b45e44ad69554c7)
(k 9 40 0x264c717e21c968810c6958cf1562dc589330a70c73143f89711e1e46793717e2dc5894b26626aa38ce2ec20c12c990c64fca710e22c3792d17e2ac58a561e4999612ae2ec4492a18e9d82fd2b53c4ac8f8bb10a2049ba2e28ebc8624952448894a4f4809552e21643687716510e55c9d89113a32c528b11762fc1d51f12b4b4224b729e4cc2dc528c745c2948f13d1e44b51144c17e488791320f25aca293527a554c722245420d2909153c2953b266ac85f91f12d16341c479592fe4dc988a318e14f14e4d52f11628c204212669584087a1063c8629222a64a49881f14633cb497f10a5f98d13b51c8894a3054904096e4cc107564968b744cbf15625c978a52762626783c98e12a308528a7a2641c8b11345c23e1645284d16e4554929c2041e5492f22ac564b114e1b439113262b4823e9f9622b25d92f11f33c508ab2ba4ec226558b731c32c8f94e29e8b8528f20a72ec1283909a1d4c68ab14231c3e90722e4545ba92349294844043e92b17618e4848887f10e23c8993717e5288996e2528b89719e2b22ec9994f19e25d3b2cc2ba66d451664449596b24223ebca06003ba9e3489e50a425389311621425c2f07e1c429cc10ba2445586b12b51422d3d0de1fc13a9099e14e4c87911e12e5284cd1752c9d85da2640c29cbf1462260a753c9f87f4843694b27a28c5f8a51825b8838bb12e4d4275012ae29c2424e9021dc5b8a31822649eab214f0a141c678b712651caa9634d49695b11e544ac88385650752462917484889792524ec9e91317e978274cf116988a3824c2ac8510e25ca12de1943688b102252388978fa1d43c8a4a2e5b437a564049f824cb58971161749f9352462563c9673025096d41c4fc771472464fc9488d23c9d8518ab44c29d591072524c4ab93b29656c3890127e1dc4bca32261fc478792640990ce5388395625c458a306f57c9d9130be9594a28e404b731cc3))
(br 103
(br 122
(k 9 30 0xa42cae25e41c97d0ba8b9610f2224a8855a920f2658b5a7a204ac810658a068f8555031022242fc4c8b149ca30b12941a293a62156918aa96e135554c313311652498966122888c709e859a6222ca993b28c618cb1625349b93309a932979512c21664bc17e5192f19cab82fc9d29c26a598ee0c32fc9712353413251a8a4dc50ccb116ac969053a7a2944893323e32c98a4e16629c9ba2e12e2483c98e2dc40c6914316e47c8909a8f2224488694450f252189135166ac8c328a29ca30a349c1f4d10d2224639792d22d631ccc851a9e5e461a5211625263a2e5d429c408d1524079264a32344a45189724618e939690711162c44cac618e1e86392a20461cb32ea5288faa213218e458b324632c40cbf14e9f81a51715429c5f88d1962dc31cb3246294a890a26a3449f8a52c2514a485297e488388992f252448a62808c49550b488f93745ca988f2664a8309661122a852d351dc368d48892e24ea520954d53d16940c1c894a5a166ac8ac8710b140c5996922e21c590950a50b2255352ea54430aba29a2da969650b1514b095510e5749e88fab21f469186246224969693441a4919294c448811c891434a45b8a52a2164ba9732ba30cac8a310e4f498a921492d2245354441a28f91722212a948a307223c2c8b331cbb)
(br 97
(k 9 34 0x11632c3f8bf27621e51915564368bb09d40c888b245c3b8c704eab2598ab13625c309891551634853131a5fca19232ae5c48787522a2fc4b89b15641d593121b45d8a48ee4b488851a0645c9114a13d524c504f4ae97122a48c8887d10a2d4ab17124253ab209794e9ea1e13a5d83892e1224d86d10312723c2c868a865543687d11a5f48893113a25d490539223b84bca49694f4838b48bb484359020d14c58918a26252896a2e31c691232622d42ec5a98f28a45c9688d14a3149e9712aaa49690c21c488af205192727668a7a26ca78870559a25f853ad65144591512d4d43b896a6225c5284096a21e6383596614a8b93211758c5d8a32924c5290234b310256c3294529e58c4586b20e23ca48912429e89e93216663863a521224d887a8645c3b88390625c790265272a2534348bb156ac98911a1f44193b0bf1326889b0bf2944ed0728a31c6251711b29c1a5692865e431c9da5226a58c3489a9a250c45d45252122cc91b0b22ea1e53d2a2a4831d494c4264529660b1ab253c2a87920e1b4ab87713650c879225e4a293112e4a4599960974bc9d9431665143492931501)
(br 147
(k 9 33 0xaa8554b0a7a4ec8f92f2fa595a925a154b69450a96243c99b01e4a313d2a4ab2066589e96a2c42069ead6314a79221366394d28a4541a5210a91a231d07564624891215a4245112520348a9344564ab31e5f4888c5244a2a9215b33e204a797322aac9692224a4a489a94941cb682fc688b522ca4848a3e2dc638d22c86588fa06444b492918e22d0f0b50b5344b30ac8b116a31d1f1665244d87529a514949612d24547d09d8a7059a1e8f94f13655c6590e0d128c912360a32452d0b34442459b27e524b99234dc1a25a88112a10c968c50fa22ca48870a628c2c9692522640de264912fc5b83489b11628c968b1a923a84d8b548c1d4c71669880cb33e9e8b529e489072964bcc29535644f49da4231c244991215a44f5491494dc59d0f13d4544dd1111f2cc3e8a9a52c682fc5382a49eaaa9a85a8bf2da1e45194d3445259b28a4545658d107484da99f0d11543450f06725c911352645547d222058d670aa54c8789d32c910b21f44ca620ea9b929166998116908b126a14c55ac62dc9b93f18e2fc1889b16640ca522e1a205fa9e23ca31a21325a858a7e4bd030f63145b8a711f2ac8b88fa761a4ab88528a4a447cc7043a5247c189660c72149b081a6a2062d4d109145c638b318aa481563396b0b21548d8810f2688b30d12d429c4d94521c9489718a658948c75a4254658b318e52cbe91731240c458c4a924ec9e852a520b25aa4223e53c204cb4c501)
(k 9 26 0x2028b943146176598c70b734445ca910708b53d5913525258c638c51561d43c9011f44c82ed3555445c2b258a6a4fc979211462ac42890996488908b327e564a294f1524557d1374442cca4883949244b18cb2524fd3311717658445c9b1062fc4ec4d4b52c24bc918a720e58c4482d44c88b14e56c9b8794a48098e2baa4883a2e3b9330bb10f2cc479332a42ed4531c5489733246c4e88b27e634bf8bf2b64dc878d2202a1855cb54442c62a45cd1714e46c7722228d4f1112021522d9221175245498314e564cc88112253c8511b26e5248fa5a0f22b24051f40c50c8f8b4a9e124c885d9524cd2129408b59c8b12a46c5488f98a5385d0d615522cbf25e2663f8b190e4dc564970cb1a22fd0f06f0cb2a4a3244b48b716912223e438591234bc13a8f96f0a6544379335642fcb509792215243a2a13a1a48d8b3a3e22c4b86716e2ce65a420d12447d08317e47d0f13724622d2d2ec1dc3896623e4c8c70b313a2a4bc9491062142746905b314a512f09b97650c9f86717e47c5999914e52885106084658594a4314348a498e4d45f9290bb2dc518b516618e2549e88b29e5744d93217e2c8cb40531))))
(br 101
(k 9 39 0x2dc5484a8bf0c713d4ac9185da3e348a30b191b2664e94d0c24545914712e2ec639372021c4b4af229a2fd0f043c3f10a2544692208d43c4993b1a23185129a31c4e8ab2a431d290bb2dc59a621e431c890530951f45888741c61c0e61ac4288729cd10ee16412129ca7ab2588c52d240c2ac448b12745643f92b0f621c888770c61f45896910a0ee0d26896a0ea2c84394e5f81c8a711a5182ac950b52fc9700ccb511e9087520669c508951465a44493b18a21c810f20e628e3a96e2cc1d426c0d22d24490e48c552d4ac88d16629c518950864b4404790b2314c7058a061a25fa1e0b50b52c48795f0f6538b32761442b8ab053922838451a2234638b72a45ac4da5293843c5182a90f2ec288771364887529a2545580d248a925f9692522dc598c71bc1a2ae95728a4544692b24e5ac4787f12326249c4792b1025a9210812c4509791591642d41761764996a3144a88396216ab588f1a4ba85897e27a27a639152421fc8085a97641c2c9a2b492d0bf16e0bb345592745986889d1e420e4a8a12561a24e8b34cc31c2c94616e4fca387f2a41762b22acd12fc398a31024ac62489245130274a134e6549d87749c5585242ce1fd591a4b597e21c9d85949c959130e640c218610a71ac9689d2443e88111a5a449848946284d118a2d42fc970771a25b8408f22565989893d0792fc5b84918a2849589743c10f244d15e417e3387711a2142c8b72d20b513c4d86f2042d49741c2dc43c9729229c90a526182365495927e5e42b258a068787925a4a4a48871350a74cc4288d9292aa51c7d2fc2fcab09d17e29d0705894e25c309132dc1f48190206f1264b4a91622745647d10e4a4808bb2a6524b308915d1364a88f2f221c5f9130e2638c309195246c96898a56274418958ea23631cbb1862ac15248d3d29a5b84ea0e24e43854a2627a43c9f879226488538ab13a1e46395921e44cbf344f5)
(br 152
(k 0 0 0x0)
(br 129
(k 9 31 0xb304ba569a84ac2641bc8f4d4bf0c21d45d54518a284b393b2d22aa878cc9165aca295718213a59ab258c40569276122558c514211e3a85188d0ea304b18ab58490880a924ad3d49c244959234fc4f51b12b2d25e4b193b2b288855495a4e96859d0f2567a8bb09a893a7a27a4d50f2d227a348a2a56121405770790c6a484901a9464ac888792c6514498b22561461dc2a9630d224c95a7a6897e09d2fc87051a1e7a8a117655d2f0a3202a38a795b0a4a4214f16a9a97e4cca2a025e4a3a2e13d13d26c519891525d45649914a17d2b28095528e68c43a9293821cb35ac49c7d0ce5445252d05d4b494a8b93b514c397913b5744bc1e52730e58c8b9592f2908978a3a922d29a83cade09b24c990a2a5e8082fb125b4a582d6afa569392309943cbc95922e1fc47857d2b13545d5b12b4b4c30aba5e4dca89892ca27a8f96121e574b49010c14d45a49a9012242ec8792d5642fd4506918445c7d0a11362cc4692d22e6184b5172d25e45494a31e294a28ada6a1f4b5a4e7a89e8a893d30c3c9672861fc479592f22fc49d37444c7)
(k 8 38 0x27a4bca897d23e1e44991f12e5449f85d2da50cb3a522543d46193f2ac4484aa2e20430cd118a1641734bd4526430c79051573284b68c53065d4b388923e254c116322e4d92d1691eac489f92f186898a197e12927ab18bf23e5aa565e4574514b996d2be2d4b38ab11e618d12a66047aa92097b8a6cc5aa5625e8a93d26a23d3b12d2dc24c5a89b13229c4b95214eac817eb1a5626c31915246564908591ec4f44bc9fa422945652d26a4a5270a715f12d4849e8bf4ac3f88f22c45c9492f08b16a45ca509548c2552d18916a898a191345445d2115d14a315590bf1ea2a4a70ab1521545a9231024bc8a9a21024b4538d130cbb1570539792954515f24227a9495913222e9789a81989724c93ae661849ada15749ccc8d130e5e4a695121448cbc92f3028983b92716324e5648b94330c688890c35b5490a717e156979512ba204a498914a49c688c498252cbc8590f2564899ea2c65644a4f547d01)))))))
(br 139
(br 117
(br 137
(k 9 30 0xa39625a51112a312102a095d2464dcbb1a6284a297115e5346645d97129658cbe89b156534419832de4fc6ba4208b15e40c3a8910fa20d4708703ba8e4f97612aaa877956112478d725a9c85d8af2d2688ae969304af94508f5949793713a54cb7976344b492117d5849c88511628a608b529a3bc438af1ae8c8274b72322944d8af1a23c827c27cab92b26e5151916a504ae9394cc274ef10e2bc4acd73125a4b305ba662425745e5410625d92f1822d4a91412724b4c70a294f35a9697d3125542ec4d88b1a631c598751062acbc8851125b4509550f2b28912ba51c4b44281ed732843292b29e5bc4d8b1976244778b31629c88c9392ba1a4a395e1ae56d951196044645553948410296a8223256c3496d2ba284aa8912e24bc9599931251ca0952628968969824c8609451a22444e8c516a2eca39372ba4842ac50827c628732244292135623c9697129414a4f92218e5787904b2642bcd307718e2ecb30910d23a86855d1a25a8bf9620fe12a2cc639764fc69879445391712a51f)
(br 144
(br 122
(k 7 29 0xd635c8d88b27e26c63873072684a90fa13a3889f0691d42ec6133223c2a5790b11352ed290b12cc274c30a72525085485daaa5751f10225a8c8a49291232a5330aa9863c829ca92661a44d4c71861e48f9a20d21e48894123e5c4ae9350c22bc91)
(br 119
(k 7 20 0xb886193a41cad851d491d45244f96e29e6b89d9a648cb087313a5389f12e528274c31fc4cc950a0a5258851d4924429c5baaa29251d370a51c4b597112e2143e8b10f25352914f0a55344b87510a62549079244b08a4aaa628274d714f20c349520ee5cd1f0c31a9147244c50d24a44d8b74e41e4838ab3445845894d2b634519)
(k 9 38 0x10353c96a8e0a71769b8d11472745249115626c58b0a6442ed9d0575292924e5376342c5671392523145b97d5e448c8f18610e5994916634c8ca6e5ccd69a10c2314429032225044e92d2ea534b888f1474e4489672fa4ecc894a13a315613062ea4d5bd10612f2eca697113a4d4314912522aca085d93729c29d47186ad89f0d70692c65e57d15251cd0911252504ae9390fa4d4a68914cc6a4a48692b6aa8a781ad6951c5a48cb0a5e4b39731a95d44293f22249c9793b0a95046888f10626c5988ca664b4be94d6543124e8a92f2294d08318b32922926389d4a45257d2e65c42e654aaa2529a8c09a20a531c2cc9f1ae3c829c579222842fa5098e1e49a8694e42ccb105293902494a94854ad66855d1894b46ad55314314a79892664ec9f86913a29ccc89f1762ccbe97525a34448b2a13a292528610fa234628b1342352ba9952e28ca3e1762526b99110627c488948a91226b4c499113e445490915c4be88fa6a1474a569149152b084a4b48949a62cd371ae4cca097910615e488bc8f24449d89f3225c5951616f51509bae614e29ab9a525542c4bb2661ae284c523e0af554c497d26a254428b729a3c8b4a064641a52d14726e4cc9f94b2a6214cc92d2c25f4ba91929a50440903294584528d12442aaa097d26a4fc9484a4af654999532e62fa638a0b261622f85391614a428b7137284a90b729e176398d30b717613e3e97d10e5dc558d15fc23c6995e10614f29cc325e5dcaa97d23e1cca58ee252c89692a6a484e8af14a0b4dc9952e26244a81934231c3a8492f22aa628ada6e1522dc35ca14a4575150810b23e83ba3e0b2b4899a322329684e8a93440b2618a4af24884891f2d2588b48774d430cbf8c706b94247d290a7a92968bea3212231d1509d54c45455ad22d29a85b8bb14a47c6884d0de4d44a41b18e54c8a95e32a5a4b115513326e589291746960507)))
(br 151
(k 9 36 0x8c89d1a62254917656d1910a2bc4787126e58c509791120c48189514d2a4a50d73bc2ec9f08ca9a58814a9695726eb2b2a29695862b7a55415ea49221765d54111926425653d5b4444ed690b13d45055d04ca66a28245370fa514d794133231c9f8d316a30cc18d129e4ad390a79ea2c6ae8ef28a29e504b2a5a1862d48390a16b52c9992d4640fe41c9b8c353c9c86b2665082ed4f55c5744e9570f552d1106b8b51863155d28a176c7a5612a22225d652ae1cc998c32ba3bc35cf51112d25c52b56c31c958bb31e6a42d48305d94a4f8528ee30c29462ad649c4e9110c125630c4e9de4dc224f512b34d494a42747a88d2c64e45d8772225a53514f05d869595632a61524f84dd452a656ca7a760de3e861a6a1424ed2b0b726aab81deca9bd4a5111228a83592d05589f58c40c4195529664cb597631c2948d1629c8a78d09a9162b1a6a5fc4a5951634dc6453b1631de2a49493b12e6bd450834541066b827d392ad331992044e4998652b655c8a88a9062143f99910225c508555630625a89d17d3529a9750f24ec60a220f514ab2a321824448c94f25231c730bfa664449c96b1572d44195d2ea52c9d8c125631c5787729e515490c71521fc489192722942bcb522a18258860a663446289709f32a81b0615e04b906628ef2945589f122444204c134d1f)
(br 88
(k 9 29 0x34c5d85b9ea2bcb5a526343a8bb8a11829591b206252968a29291844a51512323e9d85dac2276ae8608bb13e9a84fa4e136614d993f2ae2048191b25a684ae96124e48c9daa611e28427cb753453491096ac64549495d2a649cc51355544d4aa93f2328881a63bc4b88f27e284b30790d45fcc50a72451f2d22d4444af16e49c535532c29c85a4c111f21c3f9550ab51c29c7b16923c3045593a4e44a4a909f54c47cb5096a8e8384dcb30a61ec8f90711e2aca112218241cc510713a2728c87f1113049686109a1a4ad9371ea54cbb24e2a64e45d89f1194444a45da9e48c41cd318a09b27cb30f549cb752c2568c8b327e1e454844a822326290726e5a44c859a6a49c5a51514526e624ae91526a8faea2e2594b68a92ba13e4ac968ab2ba604a0971514a6896aaa282a38b89322445a88f8611529a84d4835a459425cc52c65e4b78a70a713e5292326a51c4888715e1192acb50b323c1fa721122ac5494545411e47d2d2b6574aa81fd195141fd4d28251c07c1fc870c6448a995e2a4b49151694d4bb07528e2ec4d8a39de1de5089f22a2722ec9195e27693896a2228e7a96eb384ed230832ca4eca08a92b6264af25a54c818732661334acaa96625a6285ba2a2562569494f2aa5a93914f1de59c594c510641cad92b4644e4910ada0e5fc5a5472ba504a99450de2664f9112f211923d4f081a6a48ca99522564d93915b11953c958198fa9484d49f10e59854911454bb04f8992722a429d7f1de25cb347c1a427cef09f27225c5986347caa9611362322b91b0ef41c1847b0ef21c5788c9552dc489a614f3d4958c549d83)
(br 165
(br 53
(k 8 30 0x2dc9f4cc9a9072fa4ecaa9ae18c29d672b64dc8192310658c9c82753351cba8911370a94cc9189f2ec1ae5b9662be4dd1504a4bb0b64a8a914235c4ca562661424f88a9666881dc509552ca4f8b1a0e2dead881a6e252a39752d40b321cbb040a222242ec7727c3484f91e16a654a72720ee444910c713e508528671662748d0d72642d4468b33443c89491514231ca947c29c4b45d88893a4f87b10623cba9552de61849c94b2a2769b92d27254ccf9552566289b84ca3e2444d8c334c4d4599232764b44dd3309b4a4ab8d31062929c8f509b5544dd471a20619a61c47a99315226d574ac2349484e93e58cad8a946427d070b347cef)
(k 9 37 0x14751c8889d47cb09692aa5244197626c4c8a39a213e8c87f26e18c55853266176838852e62d25246b90214e508539a62a44ac2924e4a747c5483395640c2987f1392c65ac9a9552d2584a98f5206a38c9a324dc2ec832de13e4d90731c13e20cc70fe9f835c8115627cb313709f4cc35d292dc35ca38a718928e5585d96ead8349291561024a43897614a5b8a90fe478655891195c4bc93f2e65f4b69552c24e41fd5331414e2cc5b93527659c9ba8a5f4b19752da2744c894a32252b49612aa0d28887507b4e4688913bc2eca29812d234cb89912da2a4bc8b71294d4ba86ba7e4dc8193b1ea41c4dcab93b27e2a45b8d72e25a4d496d2ce3d48395b2564d5470995544896112b5243049aa66ae82ed3729226c5988d2d2504939352564441273bc50a924dc5d8850a151c8883da56182aba52272234819272d25049a9112ae27ca4ace26e8388cac212b11ea496d0961fcc886132a2344c834d4916a2844c96d5a42dd790ef4a4b089aa8249c4aca0a22256ab93b45451c88aaa18e182538949767a820cc11561065d82ecb32943f88522a24420c9d1322a4445830771664a4b50bb18e5149d9672ea5f48a8d12344ed5512d40c31c5a87f07f4fcaba7232a4644490730662a3e4384cc8a89f14a0fe299ae2cc2b85c4ef34c1824fa3e1364184fa8e0a12a45b9071666389691f5543bd390c74ac31cd11192522dcc302996e40c918570c634c6386390651c9c8c33142dc7a8ea24479))
(k 9 29 0xcaa8a604d498d0c51762dc528752de1a48913a4d42ec5c4c509718a2dc7716617631448ade5cc4d46b3065fcc88b8b9213a4f85bb1aa485dac21194b55311a2a657d792362fa93847c6284ea6aa48a12fa1f4224590f2654bc8a93425843a945246a38958a4a3e3bc5b919444ae82ed4911128a8faaa1124c8a392b5a44ec1a2599392be8f8d31ea41ca0829d1f4dc47d7b22208318ab5a8e17147c9ca5609a97651c9596f20c19d372fe34d6324e46c23c9d9272de26c6b95711941d0311f057a3e9c89d11f40c549272365a86990754c18cb709a9061525988fb061e42ec9d9072dc4dd1b0e6176a989a9474ac2ccd30a4a6e628993322c6bc9274542bc4b4bb14e27cbe8628612d25849c8791162a519091272558a38812d618cd312d3428391b14525a4e44c98913e46cb309c8ea68899a325bc309532f2584aa8712ec27cd325649cd08a92d248c6893a09f12318c4d96f2ec998a52362642b8a915635c890d325a14951d89304232999232726247a9372dc4cc12e96a9246ca395512d4ecd09273125a49b95d56c1a425a9c8c20965b89cade2a434c308a951c12c3515e23e3b86ad4928e57c778af132ad8a3ac223493841ad29a8bc971022314c08690c52a49396f29e5a4b091b0ea274c49572ba554a3b2a0b70e62bca723e8892a2ca4b495986b3929))))))
(br 119
(br 105
(k 8 24 0x2de4f8c51352364b4af11229c2cc5788317e4d9290711022841dcb11561629d841d293144b4558bf22450d1507b1644d49151451c5391522226c751451474ec8c93335a4bcc894b12f33d390a295eaa86284c9450ae27ccb95e2ac9796f1224ccb189b27695a8a484198ab10217e52cb28d61c44b4992ee25a4452f04e8d61fc4f8bf46419ea5a9e0e2246998822322e8678ab4ec13a528c50ea1dc7909b156438a793b26a4acb49191321fcaf09a94515e34850a921e515095a96b78529430f24ac4ad2f2422ca9c8a5a462ac88a526185d4c51452525292b47c29248d1528e2cc2e8bf12a1fc448c52662c48f98228e4cc4ec579112de09659862a4623496a721569789c87726451d2b0588912f2514468a14e44c88947c6089683a88b29a2ac4d86b2464bc909628c85f9215a513)
(br 143
(k 6 21 0xb191330a61cb79572b621c628b12d62acb30b11dc1947f1a22240e6999ea0e61062cc8c95e9185aa561a248897)
(br 97
(k 9 31 0x222528b526a21c4cca70c54ac5952d0916244e4969320998b1a9650cba87f524979228a83b92d5e44848aad22762051909143c294792522fd492d23443892d1330e4678c50bf4a44cc879324642569a90e256c7888a4213350c558fe21e2ad4712114352caa91922253c83ace0a14449693312b156949072324584c9195d4142998f226a3d44da5e2922667a8071434442f84c9164b427c45a42528978b09072324ac284794cc438ce28e0e66f44c95b20e554a69352729998922214a6296915643c43a7625a06b35c6787b1361fcab8598f222a4f963106244968c508351d4913262487893ad221c55c4f92f10e43d2b2044e45389b1ae2fc6294721e454a78f52525b93a12952c485631212d4bf90f1392448392b48c22c5e5430ee46496843a5e56c9183a8f24ecc102944c93a2d45f8b7182999413125a5130b19154acbd9192722725592312b43c4b5790795bc4e56512b24e948919ea5144ac8790e1424445293511a2d438862a463044c916116242ad94f0ce20c4f96f1ea43c8c8fe0ab0c54acb192d2fd5315b4ec22c9d94744caf)
(k 8 27 0x16e94ae660c455631222429997720e05b8c6b1a6e5b51b14a236588f528a1825fc2d8d12764cc5a96349c9c89f08b16a9586792e0b146caf12d23253ca289f15e4444d5152524e4bf1272669188f0bf28e0c549ca1aea1629d893a4259c9794b1122924ac41a3628618a9595335c50c688c111b2d49194e12935c908bf25e55c9c9472dc274919ea2724644c8b50ae069152464b1132244688c12bc448b70e68982d52312218a4642c48c97e34497a26224539151fc4ac97058ca18e62943192346c9d9470fe25c5893923227ca29071433d44199e5590f05887aa3243d3322a0a9254609ae1332a46b12d292464274f526e50c91a5219eba8c08154d74cc9189b0fa4552109d09f106678a712a284a511906b4cc8a96a21e5146792913e5f8454909ae438a187aaaa2d49b94f22a56c9718a2ca4a48a95e0909ae99a7218a2d4588af18256c314a944cb3))))
(br 107
(br 129
(br 93
(k 8 25 0x4b2241bc8094559cc884907211b21cbf0872d4254225410ee09559c5fa5a17e9a89c8925c4a510117e12c9a9750de1ecaf0b3a7217e9aad214725499a2225a404505351c42fc10e4449d912529331493042c9912ea4b457971464a69552fa63c2e9110a5254911492d44d935342094268c51394cc3085aad20a52449d87d33612c998390b21242e89b16a4dcb4a02465210c110e59810ea3a4250c9994513750467867a6a0d6379650c5464879522fa5549996d2ca5743d8550ce5149685f52125aa4875232184609750e222446a3e2822ea534aa95d1375042757b484c882c8ba28244890a2243c405450a0a923045a88b15243c48a6a5948f88ca664081dca51210da254aa93a21c598a288f2046084cd212a41254114d2824e45f8752762a489034a42ad82253947c44452a5a30d13)
(br 128
(k 8 27 0x1dc5985f8644b597e458b311b204b511a27e2fc27e898a526a45889a7617e678b327c102598825142725f93511a5a48c95e08927c5d0b312219e27cbf13a4a85982fd392bc7904196a44c9b92728a2248d8951ec5f4a104595e4643d85d0e22725f8813142728f84fa6a59c2cd372362844a90e1064d4ad98e08b4d42944d491096314a988d17e2324d45f93a5a54b1390ba8989a94249c8d8c730c296225350f244cc106b0925e4b488511a174a489d12a2944487118e3146089a8d20ee508528f21d48c8618910ea4085284c8922544689d292314b48a1232304244810af1e57d26c5554b2453b2be584cc9791476045098d33a614b19752aa6b4a7852a9a28e24a924dc9a8a6829549144d087d2f26f49a9612aa574c486f3529c8be9895a4555951335c4388654833121643688123214a4596910e31c30ca11a521)
(k 9 34 0x2d40962fd4b26a5bc3993b0a926c8894709923e5a93e1162445d0c51526388f8c628447caf09f2965984589b59c49c9d89b04894a6291f08b1cc2d4b309a166308409191d4314c708f90724e6291b0d21cc5a8b32bd210bf0c5274c1016c831366293509e4cc2bc9d2d22645488f982194599412540a59072a49f22212c3485291213e9c9162fe2d8750999164797b04b4ecb788c96a56c639410633042d47323e2cc1bc4449f2d22643997e898b68bf3062442048f88b12a5bc309272d24842448fab64449a947294398b309f3044e48d083264a084e8a58b32fd330c11d40a64844d95b23e6291b182264468732bc56c3585dd210964fc4d85d22249d332365a8ae1132d61c4bd95b0595948f95e1844488d18218ea588f8af0f21b49d2822645a88c9664d44a8f62264ec3b94f13628e12227c87890902528a117e4d49d0f61d4638c12366185f96b05acb311e4fca194528e8c8850a52fc9a89ca3ea597b0a926a4455b07920e6189993928e4fca0893a422ee9a91f2d41165f8c523e4449c8c3244aaafa6343a9a12c2574a99652e2624a386b11e27c3885929a514a09350921a4468618b3264b48893d452c5492a1432423148b2bc48427c4793a314578950b541d3b03795e8d84f88f8952722648885d0d65988d18a1161e4af11e2247b33c16a418bf0ea1fc87)))
(br 97
(k 9 36 0x11b1014d42e9391222ac4f92b10a4b54b10f29c29d3f10149c1e4c7011e1fd4b3049b2224e4968911565d8a519e17662848a6611b1eaa594127e49c998b314a2149c92d087085294be8bb1164fca3a321ea22c6d13e4e811e998cf2644d4812c21e4938c714b244ad975222266a492b2fe35847a0e2824e496840a324a44ec488874ac42894a2a1423c85a89b14e1e44299e1763681dc9124e214c51292664f8609ea149266a593f26a202a090f2364ac8a89f2524ea5e1422920b29c8a10921c5012520b51c51911b1e45385d8a73141a47f11921441c4ec41c438d2292a395b0fe26c52d4f2043c8a490a2445851517d1b429240aaa5e4a09350914e441d291070e4284b308527c9d0bb0fe29c508914b4888081116be989524b49290e22ec9d3d4202508b50ce4649c87927e444428a713e4b4c7484504ab2da1144388f0da4ac9d0a21242c86127249c429450fa1ac6289b0f227c878390fe5245287a8992cc8a85d16e444404349221dcbf1192be2fcb789da7e4bc938770c72ec465110bb1fc275411392142752d0c556c4cc968a126513)
(br 93
(br 137
(k 6 13 0x111515192bc88a7226e44880a5e2cc1dc811824ac14a448c11392753316956c222274892e2484388c116620432a3e28a4bcaa95b1455948f95212a57a965b952244c48bf2de63c4645523e2a69c8548e23052d)
(k 9 24 0xc994b052a5264d492d214b47d1904692a8f8c732e5bcb4953306b18b34e43a84d549454aeac64d4be8812b65eca19832da2ccc39151635d5111491292fc8b08f92a1d452897922274ba9152bc29e4e429a2250d0f11f3d41523d4a592f4a44088722ab385491f4b40af10d4351c4842244452f0a94841f91929e319471191192acaea8612a1369094f25ea480f647c55454a5e319470a623c358cf58c5b1412569c854c45a422385ec536bc59ca1b0e25e4650f08796ea58908a9a3e0874545d5215248789a9ea22a20290ad22aa5252f0a4a02a08a492f44441d2d0c3a9223cbf89b2d250c579672c2534968ba96325a9790f4641224d50118e4bcb494f12f60ca18a4a324b53920c29e908af18e234609870678ce21d4b21e13a4a9392cd3b149067ac64096d37a514bc8f52724a40894a433d3958c4092a2cc58ca49292ca2528c92b1ea548558952fc2fc4a48f8bf254c109b1bd11616e4a93a2a54b03492a47c5f8c10c620488b0e25e1565f8aa2be08b51d2100fccf51c950de3969791125647c5f85516696a661372bc2552b07e51c998b511225a4bc50d4926e4544b52112b2d4690af20c20e9689495e554999411494ac8aada2da408b492112925a8389ba2a2054f0b6a92a9845494a864bc4bc9b94358c5bd211214cc41a2215e2fc269660bf4449a9772962cc968af2a6b289789b99e9d8484a3a521bc8795519e6cc9a99317e4bc8895312f0ab2bcc094908611c378bf1062cd5b0835e4525152ca4ec77022d2912921c5ba925d4aa8951414bc1c44ec814842bd4322a2869b9334044a426a2ad2126e56c3594315e5487d0ba14b4a42a53526e1d4888692ea574950a18954a4bf0831840d24e9792440ea4a88730412a3f843a9e44894a020bf1ccb2831916225330194a52a41c86b2ca4442e9012761ec308bf2665990f3d51b))
(k 9 27 0x18a2dc632ca21d634dc50d291372429985ba0e18aa58378e620e61d530cf2665f85f834a524182e8bf2d44ec20d6726e2bc9986325e8a8c3862a5620c771293d40c12dc8b04a521254af29629c5a84aa822942dc8114b45436a022522da4a82fcaf4049a8a508b2d4888459072dc1329492d242534a48a71127a8a10832663d4a90af25a524c5014d1f1361bcdf86b25a56cc711122a26a9494b1cc338cba3612f31c9689d1223142244389d1223157529c4a48a91618a10d6f24e116a396704c91612d2fc4f92a99a562921065b92111e27c8f89931214c6794b23249c639394ec18a252549651ea2845ba3619e939392322643148911b4ec4ad151016ac58d1f14e2565a846cc54cc5f8c718d3b1424acce92125a1ac3395b15e47c29413d1913a574b0941242548730c72fc1128fb6e2823886296e0b71cc2fc5b9ab22cae88d4cc3a89111f2645a96915d18e5944cd1f1124ec22cb7139112508c54044b48c9412424cc48a228995622a12a2dc4c91511115622c969152fc1e5190aa4842dc9d84b12a1bc9a92133e67826d2123222c811011741e44c8d62ca28419d3b137444b508516a958678b72322d49d8f52a53314b21c2fc6092b10e2829085d322142504909112d44cd37090a524ac5a9520771fc2d5672528a8408909521e44c8bf33d1b0cf16725617529152644468c114e60c8c93b13e454af02bc9699e4445a88712a2851b2021424c8c128a3d48caea102404c093b0a114a5791144c56c56c33c7316a2fc52cc10ab44d332561ec4acaf2768f84a88091944c8a97f0a61ec9d92931cb3))))
(br 129
(br 103
(k 9 30 0x45896ace264c18b32464cca190f2b622c9d8bea024fd450a5a8a9a823d2d504cc9692220a3a5a23cb114752ccc89d2ae4fcb494912d47c8090f14b2ca9c8bea8613b2c45da668c89a9711354ec9f99912d5e42c54f13b48c4ed412d2444879015d42324583110a16c4e9630be4449694918e52c2329d9662a48d9071e42725d94120e2645494918e50c9d85f3325a45a90f222978348448990f24bd011569389d8599691015249ca324ccb197920e47d212941ec979432d61c42ecb124212cc096312a8f9692b61ac83132194548ab11623eb99611612922c2a29651455c4ae901095504b49431014d44c89a8fa83848c3da9e6882c8bca3e1c43e9232864fcbba3207b47cb30a929250d1b09516629432989132514918a1a324b43b91b096ace8395507b5d4978a18b30cab296f28260c404d34ec47c2548f8a3a725887129a4fca191b0b1504599115b423680a4e578b58ab26a5cc979572b646c20214b67c4b49747d4511e0f25990726623e2d85dab617c514ab14543c8d94a444bf14f20e54cb388128e31491883a5e29e294918ab23c348a38bf4b48893f26625e17683a8a5a44851905d20e9d89091928a53c5f9660d353c48d631a22bc558a5a5e2ec59d3b13a51c99a7207b52c35891202b68ad91921e51c4f93927646c55a4e618aa92d0a79330ba5b44a916554910bf56c528255412ec349610bf26649c9aa920ab2fcc30bb31c2929a8f23325e4a495e0c72969aa8620e2656909d15e25a5049a97941c4f84894a26656cbf0bb1c4408c496215e61a421355c4908bb47c1324e8953122943f8492f209d5247910131c6250f2d22ecb31890b12e2b688911a294c29572fa27e5f84e889102a4969189102a282fd45264b285f85fa5aa682552731c4b54b464f5)
(br 105
(k 9 25 0x1ab2ec3ba2648c9693527e0f6838899562426194329230414a9b90702c52f31451c890da4b440896b3225ac484e4c525e3c969282265132464d56513720e4b83c86182747727260c3796b28644caf1133064fa8e3049789b2962cc5fa9e09511344c5f93e2faa79221e41eca14e41ec890bf25c52cb30268b11124e5452ca485190bf26413e2bcbb2464649f8811322cd890b297d514a3a9229216257a6a09f2fa59c319232a650c3488320e5d8b60bf20ec988113e4fca985daae5fca192362c1621ec4b97652c6b09a95e464529563051f090a0e514b594b2365249693f26a554618531424382cc5594a164378971061cc578c10c151c1acbf1451ec44d6b10e30cc71192ce2e22bca39212ce50cc5041a8e4b92f18e9d8a39371825749f98f2862726386f2d65244890718648caa84dd3b09106f2bcca9812be1a49ba26524a185598e226618aaa0e9081025d9674dc61891a76a085793b46c1372bd4731e1cc4092347c1065793b286504438c71822ec4d8b313f1bc4092e089a723789fad65f8a492127652c5f8894d501)
(k 9 28 0x9d851d131132428f9412ac9b89d8c18be8298ce1a44688f10632ec9ac61f43a8a39564ec5a85544c9697613947d4b061176314b308303f94a5dab60b329447cbb1ec4e49184b26a2947324e0ae0924b44bd3b2726292715b1d41fc5f1424d84b5472aa5142f8a12fa594a182aa765049392f26a43c609ea26e4e48787528e5ac9089c96b28e56ca790f0fa4dc6710a2265092326a0b31322ec672942ad270bb1562848912714a2844d94f0ea2244f8f225e514a09351540c63c89c88325ea289f0ea2ac50871314099272b189f44ca48ab1272465f49b2d42ac2ad1911e164b595b26a4e4598388f665426c7906926423c5ad131d44e4832bc26a449828089984890725a30444ca113f1829991b11b1e448575296a384b5472664bca294120441c62936176b789c8af1561dc438c72328884649d2fc314409662429189096504d9021e513166444a08628974e4a58bf21e5284b50711928e898971662fca5941222ad89c9324d4133464a39712824e8d1312264508c13d44645292f26a3d5691271752724ecd099b30e16cb994b0d64cc55a424e4a093318a2444e87929e16caf8b52964ec2ea8e3045d8a09028984f8810f21028389726c4e4a4a5e27216944d4d2ea46cad8ada4e29eca9331395b4b289ca8a25e8384ca82528b996f21e59c6397f23656c579661220914e45988f2365044c94a5f85583f9362cc3e8a10f64ec27c6388d52c53cc494b56c53d210bf584185071392ed3512129a4e4bf90728215e41ca0ace91a02618b1)))
(br 141
(k 7 27 0x2ac9a9732c491933186679670f221c4182c4908c348c2386f2e616e0fe28424680949254b699d1495c45248a9715d41e5912aa264af0da242409a64ed4f21e189292594b899ea793b12e2244c93522a8384d8d624241861b06292438ab2ce488a79672b629ca193725aa592f08b067a0e30caf121404c189da9621c5b8a10d619e4d8ab25e59c4194a20e5f89b9664ac7a927)
(br 147
(k 3 5 0x4e4809350f655452cc3)
(br 105
(br 137
(br 128
(k 8 30 0x17d2bc258b711627c148390912642c8655740d2d48c2155391021f4254791bd2cab08e8aea0629415f42c5654e44d88b1564ecd4991342624132c288532210ac48c52f2684450da204b0ada2ba468ab95d2c230446a9a26e1568f93b322272b09650da2054513b5c4c099509ba72b484e56d14d5145153b15e30a2c9612866544eca290230acc93730228ab293335a1b4b8a3223e4ec47d37332aa8379472465acab88b16e31c598a698a6642c8711025c45757923215e51c51d192ae4cc8fb2a19546458b029082462dca79656a42bc911366643e96d4e428eaeb2a0f2b88811395342dc890af41ca1)
(k 9 47 0x1f0962fcc50c22d8b324217f3153b09f304c480b69d93e2954711a08927c4ed332f221c469470c213e59c3f9650d65e4aa8ee5d81fd47306124909a91061741fc9127e589430d626cb394b0ca5c43aa72122be97525a5542ba4faca0ee308731862cc27c664b12321ac4d8b30da0fe3b93a2341662ec4586113a9c92d242528628e2112608cc9028885e5372321acb2943102514959675a405d22c449a92321cc5297d0ea5f8c3102534a2859a761366098910e254628f228e6044d048a8e28e4e81ed114cc528d209b314528750e6234618671561fc438691222043b9692140fa588891022343b8c12d2508528314bb4650704a8bcad205d9671f4b120e3b9552865ac464c551c2548d09f30c314a10c64b4598792bc14f2969c9452824fc27d3309f4ecb12aa2ac53c164af25e5d92d1862cc3996e077142588c320e294990af0a59370ea5fc9788527c918670be20c16c4289d0be6285f8de13e6a43f8f60771ecaf07b1a41ec630f2284574509669c8c4a5a2042fc990bb1ac2bc3e8a512250c909562420d20b352ca525e255391392bc5596e11a2244089c8ee51c4c92f2fe654b2975286554c099d4ec6ac1122153929e1cc9f1822cc4c86b1622bc28ebc98f2fa28e4484d26e4fc9d95f1dc2248d2ca65436981102a2a3e08fa8e528c307f2dc4e4ab13625a2ca8c88895d4e4b783512a1e49f1212721f4751194ac1f41b91a2824b4c11325a4c7))
(k 8 26 0x13651420c26caf2544382524843a95e6785950c978952862ac50c8d0b229c6289d12e1ec438b70c6524af2ec3685d90230412a8098e12a292b18891325e5331535545e44088b24453c538b1a662143045d90e5ccc5848aa62dcb69230ee2bc638ab30c18e52443947202454b094125a624b4a8a22c3b8468c72d21cc809152c2504919891864b44c9492bc30d752be9592b14a1eca18cf10e164539011822644289b2f2454969332ca224488b7186a284d98e1b4bf11f2924d54b))
(k 9 34 0x27697852a421662764b4691432544f85b0e2839112324a4598993d44b85f1860f530c3594511631ca492d16e2a4790c35d42d24649ca76314588a92ae4b48887f0833d45ba5e04e9ea418951622a43794b4844bc618ee12a2a45891e67814541d4333ca98b32ce17c90a6e19e4cca7052a764843d88f25255c63a3e16e22c4f8b513240450a2623e4048a9294ac4ac7a9132524b45b8528b513255c4789730c2847f12d4cc4cc8b13a1ea4a44e949266908898c33042953f1332c4ab090856c8a9372ed3b0bb44c44cada9647ca39530fe5bc9fa0ea784cc97a9253c4d54323e29c294b518a2c4cc97922a44430d210f22649c9221394ec19e6191f28e2a49b96d29e59c4048aa7622cb78b1226464ab92d1014fc3c817430cc726a53c4a8a950cb5a42838b32bc16620e1eaa48851662248c9370994b4378b70b32945a93912e9999e2668f85da261dc50d111012bca797e21c2b6254b18792f2484cf29644ca986392f29655c30d210bb4d5010832745384f8fe1650f2404c715262897a56097a765d88716352c4ca2a1014bc97061a264844b93522a2dd6f0a19672ae27cc34a43d4b293b25a4d45392922a9f86f12d2561bc5b91512e2bcbf029461916574f5276464ab85d90216c4c8a90aa10c17e61a5a1e442a660cf2424a45d25a18e529350de2dc4b891266558a58ee4d861825a1362ac5a8a55049b84aa9e50c4e91f2ec0b12bc9d9765489933ccc854a260a2a765fcc699d18a5e48f9472c614d2c4a53065bcbb26e21458d1346447c96a6626e2a52109084b4c695328e1f4c2ace176a69653d4ae84aa8a31459c991452a45a8c733c3d8a282ec953d4bf8671064cc3a8a126c959834a43c827d2909d1e4639332ee4d4a09131224ac9d94530d071664e523))))))))
(br 136
(br 119
(br 97
(k 9 41 0x24e1d6418a594e2bc9c9572461d69393a146428bf32a0b246985242256ae8b693520c5753f1392569d8919214b42fd2f2ca94850ac60d2aa83d07a94248cb195527249c4795923211e348bf136258958e22ca408959ae12d0791f44ac909ea9484e8aa22c468c127c2741c46092711652c28a8e21c319710c21a4aa88127235c428fe40c4d4918538bf4ad0f053a520b41f8632ce54c289512824ecb68a5a921745f9590fe58410a538bf2b223c9d90f0fea1881095a528c869ab622c4aca30e25282942fc979464ec50d2312b1d69089792117e565490bf43d291025548192629e43c3092244c28e2fc9f9832264ec4e4611362465988110355c1c4ab11308f4bc9a9231564882c8d20af44cb712329c9d1ae26a4e4a18912468789487110226c6ba569e8524608814ac2749f0c12340a329658c3994e10ec197525e1243c8949269597916d27ca1095b2a9f8338a496d4ad2716d1826b8698fe07953c3f9272ea51c4093d2b287895a4624e3ac9e95907a35cab021c274634ac5f93d2821fd4912f564919228a827a4acadb4e5941a43e92f5c4a8a72624dc98307214b27e34ca99032862046316e55ca3897ace35c2849d8b72a655cb394b2864fca388158c2449c8fa10e93a922ce28890a526041a4710484a14a4bcb2a1212921b4b893d0bf59c29d2f244a891525a2864089d96648c5b8a3252ac8578c1922248348712ac12b524b690f17e3193b252504969131465298a09d12643c97a2a4e4b5019c4196622c272598724e86b1572064f8c725e246518518830f248853c912924a491881314698b59392964fca397e1662762cd2750c1435649387729e5846b8a5a924892918e5389b05f9223d4519192ac1564e88516a26c6912327649c2cc4585714631c9a969252a1891943204244d708f1ae314598ab17e81834c7913a2449f294cf)
(br 90
(k 9 28 0x9e8519032a652c6794304499e29c8f8b30fa4ac518bf1268d89e92f16e51c4f848a2a50427a48a5640c8d94f09129e9d9d627a2fcaf5240249e8bf6642948914ea488b0fe5044f9153124dc588cf03e9465dcc495f1494ed1b0eb664498b32042769eae230a918a485189d14e1d65b9021c43f827c599d64995b29e2064ecad94b10648ccf0a726ca387596258457a3225e25e8f93d5542a628e14a5186713e4eca199ea489b1662c48f919246938aaa2627a0ca00925e6b93b2442946906228c5f8c1524294af09166446d6930203a918b30eb2825849593b29e2bcc895527a2cc4513d23e898b18fa2d2245955742041d64083ad8527c89a325748795524e1d4818ab28224447c9e843a7657c3f89317e2dc3ad2f5241249199e15612f3ac9fa9248d9908f8baa325e45195d2a240ceb5c46153756444c35d0324646c4d93d4842445592f29e5645f9031620932452129654ca193b1271124bc8c99e2429185593628c225130a38d7244ad8a32a650c9191327633c22aba5445647d1665c450a720d719e4493928659c5f9211694bc87844a362369b84e49d8af1425552b5446a49cb321d68f93d1660ab146758c716e4dc978bf27a5dc3ac9796b4ac4ac8d88a94650c4f93724e54c2952f35c4f53b12f53c4ac390a333c6a4b30d72764f50352535)
(br 83
(k 8 32 0x52d1f4ac9094127a554349492524e44f9273d442891922234508950a32dc4990f14a50c5acbf29e246136b19552d22448a92919e8d8c5055a561d4518c50ce1426095921e50ca798e13948cb305f9462c82c65ac2986b282639212ac438b70fe0832dca324e2cc6789113e51c879ae1234e4608810ab35c33860ac629414348c7b4ac2ac830892c42549f09f2464aca19550fa1dc3988b14223c4288d14a20c9c88734c2528f8a124c4b83493a28e31c6b12328c5551b0c12cc53c4d8690a64d4b88ab2721ccb09191ae56c5995515528ca48872dc489d60c6314638a116634c3ac9590e2fcaf)
(br 91
(k 7 20 0x12328e56d3d1394845293525243cb107b554b159c5f9161164d8919662269d93708b43c56d1b1ae11627a899352ae4dc9791b21e35c890891666296f53c5584596225c468a52c2ac8891361125593726a4b48d9490c2a083d4254eb2924646b88d22c4e92924c35c35c8b12e4e4cf09f0eb22c9b94b21e8a91f)
(br 99
(k 6 13 0x1ea9592315e4bc818eb17e30489875a9e116a7912a08b59422cc40ada2bcac8190d32261aea092321e064a50d32262fc9692f2063498a1d653c518b31a68a91f)
(br 69
(k 9 31 0x5892714a81893857a76254bd94b1ec4391b1021a4378890a323640ccf089274294949152562348789b12a6b859aba2fc26e679ea2ac4ec598ab44c7580c51f4af22aa786710626c7586f1ea2ac448579ae27c5f89d3044ac5985517e3d48a88d14a284d307a96233c930a38bf2c449d131022144682bca38792a253c33897146224bf0d64a8a113635c528b1890abe1c4bb8692bc9f87f0de19cb38ab17e8189592e52c09255a4e56449c9d94b2c64490f0ab46c2ad293140b2898558d24e82ad2b4549b818aa39652b661d131563047a9151d66989c96613949c598d32564f4a595d2a258c33a4624e2aca39371ae18a16248c558f549ca303c9ae5989713b34c4e46997e67ad60ab35c9d93d1a610e898f51d626c5988d1821ae8a8711131264f48192b2367042295d26a0c49d8b31565a4b094910a234528510e2578898af14721ca893d1274dc224aa95d2a23e8930d34ec224ab26a1124d9150c54ac528449ea46c758b32c541)
(k 9 23 0x12905199e8182452746c6b92b1260d70c227ccf24624c5f96612226c4faf229e25c4993b2567a82445889593a5f9830c55c44789b2464ec5991f44c51c959232365448a8a7a924a48c8791470932fc599190f2899350d226caf0cf2064ac898449ae2bc59956284a09352923e92923e454bc88925e0b31f4d714227421cbf13e17e37853cb33d4505131566082bd4f11247ceb05f9392762ac5993d11e26d1318233c4488d1264d4529491d63d48a9a625206d3045f9352d25244b88fa523e85592222649889a7a052a766999e19e3045f9552c224c9e871292a0875a2a0873042252f11a4ec878532b240c89893122294559aeae8919471130d32c4598fa24c2fc2c4d315e1c44289514aa0859a760950a3484b10ca1b42889d092204a48710bf2243498a12728c504d317e46ccf0518fa2cc9c93d1062148a8971262744a9d60c522a2543f89f10624c678fa19e598af10a6b8a09231d635c9d8d314133c6286918445)))))))
(br 117
(br 107
(k 8 30 0xa110a53c8c8832b61ac529430fe28e9594e1564b90323654c9d85d8ab4cc53d2f22621c3c85591624e44cb705094e294a308b23e29caf08c9292d647cbb29e2248a88b2ce1425392f1563e84acbb2264845ba8225a037969225474ac8c96711e1fc5b91b0a74fca792704a93322649a3e24e47c4a93e16e2cc438f209325453d3b27e2dc4f95924e4cd2913313e31d2f3042ec5387922a22c4089f09f2849109795331c4ac48a860eeac88327e59c58c9f0ab29c9991b24e23e898449462c6818509662dcb5)
(k 9 42 0x49c25e4cd13252524b71062445a9510af4f4a1859a3246c3d427d472869a82d4af1a62cc94a562568a8182252ac94f26a3d4b586511a5c4a488513a484a70651123e85127c938378ee13e9d8938c60a727c870a606f2ea21c3f853926579790f61964f857a424a85391e25c5281fc58831ab22745293e14c419660c12461c44a8851462744889727c9c93b15e51cab0b318429e95a5e2ba4d4b88a12922041c458858a5295955272272488cb0d2224b509da7e5244a8932be2b249c408950ea244b593b4843d8b1a462329592f4cd1f0539190da4e4998771262cc45a566184f9130ee564a493511e48c48cb594931e53c2244a44bc8923212aa48ab10e1cc7d08929c24cc11394ccac91327c24c256ae838a9e4f86112e4cc29c7748427c1f57710631a3e0eea984645a8a710650c379334acb696527a12c3f853a6a13eac9230a725427c8f0d218c8108ca76276ac92915e1bc27cc1272184589662dcbb06b1ea54cac92d26a4549e95508347c3486b22a5c4ba9652a25b49692f284b09692b25244b893196555472862ec8c8810ba28e3788927622ca08870a59353021129789713e12e4192309759c40a3e0ae9128fb2a25e4789b16650c454918a556427a8f9394644d4a72d432a8f8a52324bc7aa7e03489eb2a8f95328e5dc26c50b1610e9f94f2aa50cb52ce16a8a88b1ea5b44685095e2cc0b2498a530c4bca493d50451cc194e25250c3d9232722866192f09f47c5d9414852b08923e8982244f8a12564982d4248650de34c6186d2824d496967286a383f29c4ac8d1231fc8998227a5ac7907a9162ac0ab47cbc86b11e4849311f2842c6ae9892f259c90a46464ac88c9ea2044f8b329c2893b22621c9792a23214e8f850a2a48c6191349cc7018cb1044a56254bb4bc9185a93623c24d3f0f60fa2d45088927c5182d4c714225c479512ac658b318622c8c95b26649d03))
(br 129
(br 137
(k 7 29 0x1472ed3b266909192661e49c88314227c96926266599670c54fc24c6f13f30c4e45113318c5a92f29e1865f85f93a2ce55857cbb14a284a593f1562cc5f90e25e27c629a616a2942ec9514213e628690f22bc9c92f2a6274a7a6e09f2fc61996186314b188711256ca38d749c2fc18a2ad2732c5995b1264ecb105e4a1ac652855136314618c10f249cc7)
(k 9 34 0x13f0cb48cb688d182284a491b0909232362cc46c8733c50a9e57c4855714f4ec498d30c32ec53cc726e9e87d0bf26c4eca50a522412d21d472d23144b4295594ec1129693e678a52ba544cd8a78c199e9d8bf2ce27c4dcc52fa5c4b29532d65dc54d5f2b2a4890aae28e61cae89f29e4b53508b1e427c6097925a4d43c98633227aa4a6604fa421e44388932259d4f2925f4b295126a5549da720c527a90926033c8b4b53d0f22f299a7e6b81e4d72ae52cae89d81e4d717e4eccf142488c73022d43e8a094a5a4a495926a4cc55a861862744a8a110658ca184ecc32bc9b83b88f12a679691122946987d4bc29e1666195712e50c438bf26e4d4448d74f50f04fa6693807932ccf26e4d44d95e1f4a08592d24cc5988924e2945f96224213d30c5753b2a22cc2545a8593040a4a114f58c2eccb14f2a230c4393e17e9f8ab0c349c4f5330c54bd4921e0c30c34cc9e9ae27a9b85113b5443a93f296186938af97e21c5592325e9c84f50f14f2be4bcbf2744cc21c60d4915143c9c99f3222929e8b528cb394b17e48c32d2713a4bc5591229e524ca9372be6246092f2761d4a38891ae3c89d9a6044ad21645f9213324b4b189b27a524bb0de2d49c8c11421e45792731c2249c96295828e6193b0ea20c448952b650c588af12687811e4f98621cb38a397f4ec2bd4314349c50d0f33c196999671561d44188724e5f830c65ada5f4b29512965e49e824e544578c32f2b693d33c36a61a1ea78930cb3145a93f4e428c608b52de2543587510e2244992327651c58a5619630c529572562fcbb058a4eb18a98c326c49c5fa6e0aa1f49c92d15933c2da51a6610e4d8ac93e2da308448d21163c8af10a0c22cc5a86915e4b4a505196a2bc4cd3d59c294958c32fc1645287515e664b88c32b21b44098a16a389ae19e69852c4a94a31427630d3d19e5a8c131d19))
(br 164
(k 0 0 0x0)
(br 169
(k 8 31 0x4a4c12de1ec97a1e3045192f10a1b43b88117e6194129e2444d8af16a1d46591b0a54bc94aba4dc999792d626c254930952bcb192d04aa1e6085750f55ca0894a9e0954f4b295b2f25aca093346c26cc3093244bb0c314a2bc4a98125e18e8998a1765b8ab95626e3124652b51c44c8d8c51fc14a9994116a26c658ab1223d53f09ca8e5843c93d48430c4593f27c2944cd19312554a789da524fc4cd2b1424d4448ab1223144a43c87518a1a44492b18e624658ab2544f92147cd70c328293923)
(k 9 28 0xa593d2666786926e4bcb48891690d74a49e8c31224e499a6a19e2764f8a52362c43686911b1f44aa3214e9196d11f0b748c5d91b133464f50255232325ac5299e50c9a8b10d64dc5195522a47c9795b10e46cb6ace07f24457a2608b2dca38aca824ec18cc30791c43685d8ee2cc27aa095e2d41a5691029084cc5b92d2d25ac9f04849c92d164b5ab21163c98313721cbf04dc9c8633125ac52ab2664ae97e4f436a822660f25b9021a447c890588fa578575212b63046296f2e2594a394110e4b4b5ace16e978a3a3208b2fc9d986698224d711651c5a46b8b527c998ada320a3314b787915e56c8a8b51121d4afa1e13d22c9716d26a56caf97727a94821eae9212ec9e845a2a2ac4f4a895b0ee59cbf96f28e2bcc325e1aea089f13a2c53b0952667a82249792a43c8c95f2522cc7a89346c2551f14e48d2b2269592125a6044849698a564b295122a464598529861e42cd2919613d4a4479472864e4ac851a6e1ae8c8c519644ca0a76226186958c525a4848cac6276284a88cb18224c95a3e1565646091922a156658c32bc30d4b16748c4d8a08a39162825288d2ba6986b9ea1422ec9194e6381662ed0f0bb31c4e95b30c4ad6b25a63c9b8952be47c2722252b27a10e6591925a4dc4f4baa6a4cc9f8b12ce9d89a89a9665b94b0bb46ca389f1364bc9092353c2266b9412de56c598b514e2745891f22a4d4908c30cb4ec43d331354a44d94b23648d27))))))
(br 145
(br 119
(br 135
(k 8 34 0x7d1322c48a89a95d22622c992d623c288790fe2843051f16227424cc528c31c5713e1465b83f88f10a1c43485b9165a82747b3444549c93d1a262c8309f5ec3153b2bc3442bcc13d413a31c6289f44c579521464889a8c513a344a79330f547d0307d2ba4ec5784ecaf31c15e4c94b3165387f0f549c3d4b10a731429d332cc2bc5b9030a7264a50b31312dd1b1310ae8a729e604ac9464c4358608f62e65b84995d27e4e458935264af05895d20e57aca2628d818e5189f20e578b70ee50858a7652d291750a73d42667a96522a50d4b17511623caf0a331415e8a8f240c29c9308b41c3d49c97315e594ba89325241c8aaf6296958ba9151748981ec9916a57431c931791325749aa9615d4c52b15945413a9498a9e85153d33a3046897529e50c9c8c725644d3b30c4e45287d2a22646089f1623d48d8a71224a489)
(br 149
(k 7 20 0x1190eb4554727a15654857857a2a628759120af60c9e9214a440d394646988c95e4d49096128262ca19291424e49e8a918a4b4a7057a4228a8c96109d4c49693944c3146989ea06132619132428384549c95e5142d5192d62329d9410992445289da0e344378589ea9b8908ada7247c1a28f95f29a8c93b2522528392d0a893947d031031bcc7)
(br 163
(k 9 32 0x1290f24f42bc591122644f4a90751d6498b38ce11e4f9370a1a7a5451f16723ec485a94d4e4909952be4fc99847a2a4a45287b1062ac4f860a966191f1522542427a99e12f12f0a514e49d851accc8590f61e4c784ea426189f07d2d4b991f12a2a4671620ab1264591f3065b89c8b390652c4a91f2622ac9398e16a2646082c4af514528a2a9e31693890a622728f88fa9651a321064bcd697d0ea5948f943132508a78a1986344c48cf18a2849125a057a42284978a526664c5a9861863d85386193260caf895142224548b516252c12d452445b96f09d20c4f8948d30f51d44f95618a3f8998cf53d071191a649c638c1132344ae89515e4a4508a9112186344ab162186489430c33143451f2723ad3b0b70b9ab220e559190f21d65b8559525044c95e2726889e9593024c4c10a531c314d30c52143144c94252c2ba484b13d456498831d392ca64cc08c127a5d4992ba65459d5f3068f8588ca8c71165794f18a18a69a7618a31656caf12613a9d8a118e618b289115b31653ca095e1562dd830af66c505670f63acaf89093d31e3444496d50c5ccc52962e68f8a14551304b467a3e2d462af253458896a425142c55b12f2a2a78a7a6649c9d89c8d12ca284518b51122c4ae98129a514a8ada2f2224a89450cf5356115b2c2a089384c96a2723149d12a504588ada8a53c418891523d44f84c8c35e45ec33cc324e314ab0c352c2bc5a8a91a29d8678d147c30cc717918a1bc564c318e1566891f15929a9c8ca912504eb054b2a90a7a12222cc194d29e2244c941266274588b51821bc6989f15f2947aa6e09099e266ac93d0ee618d124e2a45e4af0cf2c44a88904799e7a8579062f227a6198214a6391f46503)
(br 148
(k 5 19 0x30c9d95f2a65748a8579d61d65b93919e4cc59afe4dc6993e232a582bd154848f91b)
(br 177
(k 9 28 0x8b2b65bc9389916a26252c57cb52b65147aa3e2cc47c6716723e5b84f5653125f4c2a320f526256ca28a32328f899344344bc94523e2caaf94e0b514e75aa218a3524c8f51424c4c30b694516a1dd3d33ca084855f4cc4853b0ae95f564af1a233c30ca71072d475835a2a28d3d115584344578a114653ca0a5a1791d69e8a34dc53d891032b29a8a793f2824ec538b51591652109eaf22d51b1072f2448478af14228ca913d15e9c857a621268f85aa2611b06e15e8a9394f4898a123e559221260ab2c4af23e23e2dcf5089314515151222ce6185b91f12622d130539192aca78539864ec97863226758126899d62bcd38b714612f47c5b95622ca88c31364ec9098e13a2d4588b3232244528f529e8185885793a29d070a516140ccf20c05796a33a32654ae94f1191dca088b0674cc21893152224688594579351ea194a596725a9e91f1a21369993b166504b707740c29659a4e11347cab08c8d12964845596f0fa2444193a6185b8c33142ce578d328a57cbb89311915e5b91f09152c2268f8432ce09cab1454dd150488a931659c5289b1464c52726e6780d64e9862545889ea260d5a7a5789d22c448818a91366794b0af13a53c508892963155141c16e758851272cc698c314241c968a929c9f)
(k 8 32 0xa149c16e4e97714149c4b4c11d4448938992c4a28999152f62649a92d0ae62cbb87757c698358c329c4b54b0af0a73ad1f06b14e26cb309d16247d3b18a13d3149991f40c4f4899653122a4bc9411a62245b8b129624cae94525a232908c55341dc465272ce15e8f9872ac30c7a99e14d2c4af84598a564224a725a23e9d831e349bd2da65cc397913a2c51f2ee4dc539321d6a8844d974c49389e93627667812a8c9327a85949d0da18a4998623227a33c4993227a4a88926e15e5b85596a688628b52c226c7a8c31622cc5b92729a508b3927244276688b11ea9989e94d4849a8b9a8219e0cf3445a8b35656729654cae9af4f44498b28a1f4af9371425e4a88931d619e254558651121f4ae8eb2be628698ee28a9d86298e5dc1f4a896d18a2d44e8d316633cad94b47c2ca678a0a4e27a619ea81a7218a15e9392d28a132a082e95215e908608f2224538b72968391b))))))
(br 117
(k 9 31 0x9a8638770ea2acc594318a2a53d132544a99791a25fc6a52b26e0b1224c698128e5fca996d2f25043cb12584948a794327a14517d544ab8a893232a5a8d14ac5595915959427d3d053a8a1e45892f2d65e4999432ca4f4ac8ab5fc16c558990d21f42b8af0e618c8f1894e51f0b11a62ae658a91754aca892f1862fa9ca7e256a984992b27e9b832c9f1fc2eaa28c52b259c6898d068967255512c2534b291512f4f43447912f54c24c4bd2b4dc1a24ca721a22e85d92b1122a4948a727e4ecb512f30cc746424c5385d22c26e9786393e26c989332ba1ac9a8f514e5b81426389d9529b92f2825649c93f29a9082b2908c327250c9489da7e54c62a324d5270d127a2ae4b44b53f11215e13e5d9374e51f09f2dc27a2c4a794151d530991fc6292b0d123e8a85a91e0de908af9163a8c11362145089514a1f4b087f0de2a451d53139224a08a098a1e4458c1a9e15d4f5370ac9a2514459412c253d3f13f4b431519062a8e176a693748422c508b54542ed2b09f9262243186f13e66ca28aeac61e49694f29a464a99412564c98e11613e6393f2de53c6889912293a2609b91e32c4a89f27628cce8f506f1acbb2564645089915615617f16a57868926544958ca93e13e8ca7a0d15652d15f4d41e463a7213ac185a8c218e2a4558911061ac4f9321390ce1d45092d31c3c93d15228c658bb0de344890af1323f89c94b1f51f04592b2c24648f96b2bc9d89315618e3e93931431cc306095e1fc658c51862253f0418992bc6594f11629e4789b27e65cbb8a9ace4ec5589caae5885da6649d031211212dd1b)
(br 129
(br 103
(br 122
(k 9 24 0xb389f14b17628ca785daae59847c9d14aa38b19412ae5d8611595e42ed1953c4c8790fe62c3994b08f28cb10d11ac202b594f49c13a689191464849787f10a4ec45927202504ab11f04ca0253c59d39176484b334c5e4a093924443c276588b32ba52cb1a9e4f4a08931a62ac388915841392b29e97923247cb31a624e1dd570fe20c4894113b53ca389356c1474e40a395656c6b2655947cb093f26a1329392123250424eb3916166a78832bc464a78a31766184781e42c49d53c8786b22c2298b08e14c939390be1845984a9a217651814f1bc911e43a9272b20791ac9513e2344e9191665784f4d113a558a08fa27243ca39866584e8891671644f8793826bcc585d94a282488908449765143695d1a21f5791262143443e95613a4c8d309525a2b651cbc95d0b14b4504d129aac94524e4bcb696104caba504d79752da514a994713e53c658bb122584bc8832429e95e19611e9790f0ba2ecb093d079484c30ab1a22c4a79330b62eca589147d07)
(k 9 40 0x15123c96935132574a0a9e58c9f95721e4e418a484a086d2c43391b11a2d42f82f0ca51ca789d32c1d8a512a162518d133a14c8b0e626428e2244ca9e66c9d89e9592d45197b0b132c9c9331a2478a7a32938c71a62964984e4b787f13d162255010de4cc4c88b13e6743994749c8c8c718a5582d48f20c242809665e48f81632a50727e4bcc29272ba4d46393914624c59899a3e23e8794a2ac2448327a32d4510116a4645991f2ec4648f93b1123442954f2f2684ca88fa8e24e53d6704ea3249c2c8d12ba2245a979132838cb1395842b680a823e8344a286f32c544bf98927e27c9796129a22c80945242a787726a272a08a391f2d44f5190ab264ce82d4cb62c49c8c9471f45e432c5049514a274498ab1bc3e98925e1ac2a243c9e9415653507d2ce4c8b516725e688a093d33a4bcc59353122d52115908b2ceb192d28a43c55a4e1065651941c70c558472ca534a394f2c22d4254d12322ce3e81411c4c7a024a89d15227c3b8b09191f58b4ec51c9384885653d2362b2a292731216353d2d22c97a0e1f4a888320243c9c8a7a3e1168c98a09913f464468acae658c8792d28293893a7a46c548cb28a24c4f8831765fc8f8bfa9e598a78ab23e6395e0af20eb395128a4d4ce92108f46449827a5787f2961b49993f2ae50455996bc88c93f27c59c8d0cb1a22ac5d8a327441c7d1191465288796629e13d49c59d4f2824bca3852a0e12425e4ec4995e2ac4794b0fe2ec468652ae34c6386d1024643e8d2ac8a0af28083c809f0ee1fc4e87d0820f42b8472e6404a78a31649793f2bc9d86d28a4b43cab220491121294479191562cc8798a13b1668c85352141cae95126a4fca0b1203c9664e81162bc3c8570feb398b2f24645989f2ae65a0231c3b86590a1a45a92f14a9c88081165a91e8391928e1666889795629ea583ea1e0f29c8a3264c3))
(br 99
(k 7 26 0x1bcc52563449692f26a30caf53c548a52820ec2d853ca5152504468951eca584bcc30c22cc4192d12a4c93909915f2cc314cb0b360c6092d29a938658b318a47cab0938d11022cc2ac7f1863045a83f94a8088314f4ac9b05514a5d83c91f26a15e8c8d1186a2862860a4e2d4890bcaba2024f4a599d0aca0ec596d2f24645194530c14aa2a8e3149307d18a4e46894118649d3b)
(k 9 36 0x139152284ca93725a484a0820e8093a16a5644e53d0b5464ce89eace2a443d79256574b1080a9e1f880b2a50441d8311a24e3a893835a0268850aa211a22c54976578162ac8a941c8c8b31bc99851cbc83d9522242b24e88931223d390fa4d42c49e966152a692b43c8c84a8bb10117660c68921183504af2be1a45e48941c4f4a3a6e7a82a453d4d24e579192724cc9b0a909683e91912a5bc96a4e2ec8093f53caf2a25749598321e15e9c887a666283444786132e51d2733a2ccbc8a12ba4cca88c5256224ab0af0ea5455911a34440a7a4cc2ce3aa1e2cc1689b142144c4887af224e969352824ac2024f4689a749c7a9571364ad3906b20e314ab087a0228c4d8fe19315941cb38692bc1448f14626c19641d271d49992b0a38aface5344085932cab907256878838692ac9d04f5592bc8c9772824d49987f27255c3b89b16a2cc5192619556423cac9790de1dc578d11193153d2821fc9a92b27228cbb07f0cb43d3f16752cc314d2565e49993f28252c9c8bb102528588c527243cca8254c54f42c4ab09e94b27c890688c341d1914d24c43cb313d60d4505d87926a27a5594141c95a5e15f4648092d26a0ea6893926e2d41f4ab47c404979511125e4528c506547d0ee578a11624ac44832d3d27e4bcc594b2b64ac448a114a4d51f28aa78c10af2cc41c9b03c95e2424647d53447cab116184464458812561e4509390fe4fc4f98618a1f45d8c325e4ac449391164fd6b060caf41d4134c15e5989e92f2ee55ca389f09e8753725ac8d95129a578ab13e4ac528a10fa2b29a9892f283868a9e20e8c84f893868a0e15c9f89aa1e51c2c88f2bc9d0c221e20e9e92609f1028093652cc30579863f857946254448b128a4c83440af23d3d15d3144f519142514969410da3450710743cba98624e9c9892964fc958a3242254448b11524dd3b)))
(br 131
(br 99
(k 8 23 0x5585a9761594a42ed2d0ea2ba2ed3d11f20c2945793e6642c8539522764c9192542ed2f2424041568093d0ab13257a4e0bb2550f0af21e47c7901e54f12a174af0ea59ca592f1026987d5642788108f43c4d96328a0cf28aac8ba4b4418b7093284a08908579329e8b5156202958ac87910126c95a5e27a50d1912129c1dc9d976618628564bb2329e8a10f22645742ad9924e50cbd98516f54c255210994f449d2f14228265a0251430c688994b49585a9632a513)
(br 149
(k 6 17 0x14e2ae61c878a72de2ac5094559d5d1ea94961242116898d12bc27d4b0af34c4a51f32c608b512929461899)
(br 105
(k 6 16 0x33c489ea10125451c7d0f522ca08a72664aab2196bc8809861ea5084f4954644b47a8a127a40a42312448504f526423d45)
(k 9 33 0x22c4f95e2b21ea252459214d45797613e4f4c318a0ab4a430c6925e2649d0952da1ea5896d0ca16cc588521e458618fa52c3b8b70a61bd5909524c449272a6264628a71641222bd5915626c9e96114abc8359210a52447905dab252ca096127a29c6192f16e2ae908559ea1ea3484f932ae8308908690f2619022524843496a1868c8314af1262044888913252c558470d61f4b69272768d84d4a188f2ec93862a365480b24e89930c4b49a82b63c9472c65040e8932641ac9d95b24445861976ac841b120c0ab248a425144044a8d20bb30c299271564ec3e90f12a4e8852bc1cc5790f29c2fa909512a64cc93a3222449ca90c346c1564a96e122a58b53442ec2369a8644c09794842deaca825849d91f2fa594a88908a90f21764aa6a252a9827c34a429ea9e5b4af2964cc4d44d4316908b24f455ab20e42b29ab3a31624845b120fabc88511a1162eca904aa424cc498de0d6538968c224219e5d8d20b1564810a912a2747909f15240451cb195ea982a4af0f2689ea13e26c348812965646ac4850115654caf12a3445a87549c4d45d91f2a23149e9472f2a282ec9f12a4ec8915924227c4d4f525a2848f8a394129a282c48d11422249d8bfa6a47ca907aa424f57916f0951624d44686b29647c9995219e282b1a4e24c4493b16426a68857a4224c7a8a11123c85d9335140c52a4aca4215e938b508b224a2aa64881d4628909631a24ec9509ea42b786b282578f516a5144d48902ca521b44f9572c2314bb96d2b226c8f8b52964cc47d35276224a09452a55d054a7a1d4559272ae4ec9694511259cc49650b724280a2601a5210ba144a887b28a4ec459a23145588d129284485130ea5789309f29c20cb72362045a9861471ac4853728a3149993b23e26d1905347a8932445d8af29e2ce2c833d5914d404498a91e4162c58b566453cb3a522dc2bc5894213a8fa6a29e3455115930cbc91343ccb))))
(br 97
(k 6 24 0x32c27cc3a72658b393a22c248690a75ec5d8a593268a1e4544d887a7e54c9587713921e1ec9d92d2a64d44d92b159256285151062ec5a98e0994f4298cb13a3d4539662fe32d290c72dc5949da321429091b)
(k 9 36 0x772262645485192a6888d18e3143aa6204e9a26593e226a792f26e5784c9a229c998c115258c629972c24f4a79374c56b0af5ec2ba899372f647c9493113a1ac5a9351062c453a0252c14726a18a639772bd5d26e59c608b14ec3d89308998e5284ec9895f0f65aca08832ae638a72c24f4658d1013251a6218ebd8770b51a227c4c8794f41a251a768795e53c9b9660af2624a4a694b4d44d4ad92f4f42ccc72f61a2a193349c12a2a4af166224c28410aa1a43994b2b631c4997b24e4cc539132dc1a249c9b96713b1966395b2bcbc8890d2504bd9294544e497a5630a4aca08612ae0dc358a108212c2a89d1623041f4690be2943995f2d6256978b316e23c4595619e51c938a710222c398a114a20c8a8892962d45481274049894d28e50c538808921650f0952a458827c4f56711a1a432a1e2a45884f47ca095e24e1a49c96a6587b13524cbd93718a2ac959222f28c8a593b25e50c5384ec9ea1e2dc998b514e50ca09960e61f444c8b2e6344b593b0c532c5a8a914e6388f8b74dc47c9b935156404a50c74ac13e264d32ae1cc3b93711e29cb58831162cc95a9e28a295290c746493a7e04a82556728c5394b11a68996204348892662645289984e89d95d2965153d344c283cac25ec9f8a528659827c59a7a5889a92644c14b08556cb30a32544f8911122c44189333c9f87b47c609411564a4549192567a822c2bc55a026393628e13a22ca59470f628ca08b50d147c7725215e5487f11e5dc344b711f2944d515057a6a5994f0ce31c9792b14e26c9b9192ec47c5b8a5a6a1ecb58b51164cca394329a4bc9f8c725a50423e67a2a53c405271524a45593126e4ac4d919196a984a8ab1422944e8b128256caf91548426a988b314a404a388927e4a51b))))))
(br 151
(br 117
(br 137
(k 9 34 0x24c4e89b11e59cab88910e5a90713d14f47cb49768186d12a2044c830a5a56c9891922a49c22a4c88aa8e2ec4494d0432d29e844a7216a8c8a091a1764a8ac8ab15409f2253929496879131304c712b08f47c589a617646431d1525a274a99ae0ab4f53f14f0a131c989412b21b41f42895f10e2ac6b92d26241c952326286392b27e2d441cc51a94645096713227a8f8284c74546095214f314b89152324c4ac8378b52046087915227427cb11ea254b71071032a44c9190a935c8a8d327247d3309996e2744cc5586933a63c9590325a6293123e1412ac7d14a3044b4639320b14f51906923e4ac4d89911535c4493911546424d331392845050313d31cb506f14611c418d353cef03a9260691329894d2ca564a98ea4acb88ab0fe26c288492861a53d28a5785da060d2184951594e41fc810f223427aac87522a1e44c9221764484c49e94d2825c43c9392b22544895e428578b528415e2544188d13a2acbb2d62242f8931422d4a91ea1769685d98209f31c304559262ec21c9113a2b25a8890bb2a45c51547c93851cb2a2a83813233a3e9982bc4488327a49cc993e518a389f13a20c8c8609464e49992b3bcd1)
(br 131
(k 9 24 0x2ecd125218a504388fa204bb1521848f87915909d2a43487910654c999a29085d912252a28a889d0c213e9995328a4ad3509098a9381f5332c42c65d90328654c4d89d24e2c42bcc553c0ca5d9990de184579832565a424d293042242849315606b47cb113a244a09532664c8ae94d3926e44c8b12aa2a4cc9792825a44ad952d415e60860a6632a2bcb527e54c778c70c24a495a7a06395e4ac3e98a304d31332424b44cc1ad4158c1d44f8b11cc1849314134ca893d2ba2ec4ccb52dc2744f93b04fa42948bb0ee242818c715934424d7128a24e9a85da56176b483c8909de628aaaca5445553d1326184fd3b0c34b4b28c524247c30c999762e231c6b8b5152225490b7083294559de1862bc58c6516a534cc89d34431cd30b10a52ec8f9332523ea3209f59450cd71262a4b192b1de0d24645492b0a1514d1054919282638505672565c4d12ba28ac893d16e5653b09d1351f45a8b11213146552b1a68f8cc8b28b52d6b48892b24a49994151c1e44846895e4f47793524515)
(br 129
(k 8 28 0xb54f496ab2524492c64b430867272488ca9420c2528344bb1bc0865a9321263c89e95206b24c508a90fa608689461324e8ca8911462d4549452251f0b52c4272be9950f251cb48c113d2a44c8894ac6284e4bb34e524a68c71ea5149e87f35e57c3995330655c9b88f1dea793305589947c498ac98e2247a94525a18ea79512660fa5d8ef27c2ed4106333624c9585a9512de50ca38872d2575873065aca68991a32ac608639ea1932d53d14f4dc304ef2821de99a6a2563d4999861469389b)
(k 9 31 0x4f454906514638344af47c2a48f13628c3447d0a91225e4499ae102a885791a0892d44996b1a25e45187f2842bc63956274999410958870ce639791a2274488a32642f2a2aca1525887908328e262b19795642bcd312b31447c6893326e4d4438ab1a631c3087d0b15a4949414842d45192113a63c2bc9f3326186ba4e1512b25a85912b2644f8a30b53445a4ac8870fe214c31573142d4a911f1549487916234cef14727a27a6b93112631c595372422ec5793b2dc23e24c6b8ca9522fa639573524e52b27a4b4b29a11670408b5544609574ac9c8aba9a4b4b293d3444a4f509f1572725945796a528b3af22ae454518d735eac8959a613e31cab0379531521125aa9e304558932b23d468a92051ab2a79712725345597d1a6184438930d131d210c10ab345331530a94cc68a4e0a935cb70908b19a22f8ab92a224484831a626ca98b75ac18a95a7e15e50c9f9492b25c4a78a525a59cb287f0af2ec9e939266314c3024c6396a254b58c126e53c2ac9d58c2b86b098a2a1f4c32562944acb584194a9485596256c2c5390d316a20c58a6625224cc58610a626cad87a962454b705aa661128f8872a628c47ca503796e948ab09d2a447c7d18e13a4ac5497d29a4b46393212e499ae13330c9c93710625c548c71fcef4642ac16a3e8911ae53c5087f1361dca493f28221c9495e274628a30da106454629552a65c43f88d13a16a4c9292561574549b04f24c26d4f1553442944d9227783ea420c50b25ac9a8530ee578670de20c4e85d0e62944489129e1fc4b8d72542bc8c94f2424ac2acc52c428c5095313253c5293f2ba51c908a918a4084b8ab4cc1422c4ef29e69854c8a9de9382d48a93312a314909ae51cb714730d1b))))
(br 119
(br 129
(k 8 24 0x3044994913e46ca794113649c529ea2fc46cb115223e31c5494f0ab46ccf16a2aa6182ae49c9d30ca188323e24c589471523053313918695853c95a4246cc509d1a649d3b04fa4e6293d242504c19792d225c498b5554b8855a8e52c5494f1494ec638d310654495a0e2f2344b594f2824ec4d8c31392d64eccf514256588a32b22845293b15518a5586b1554cc27a26c3393a5145285298a62c4cd3b1554acc316b156a38ac8c5162608c70ab09934d1f0bca7ab482c4bf18a4ccca9122664acaa92d14a28ca38c715630d4111f2a513)
(br 137
(k 8 23 0x1331224e4b70fa2944c93623226c24d392d42844e946266688a90b73044cd270489324ecae9410d623c8d9560e64f8b9a56256162558a10d64cd4709316a6b82dd3d2728f83085895b1361ac478a123e2ac9d0fa6984983689326c5b8a513e51c126519271ac5656912d62c959452822ac9d9860c3182464b48a9146564df8494f4b38a12765f4a088d96e9885a84c9565ec309450873449d8d30fa6385aca31a60d25584089a284988558fa53c5349e88728a51ca7a5646c31ca91392668f98a2ae1412a4609ae2c456c55d630f250cbf1452dc56cc714f4643488c95751c35c938c709351c6548513e236b88a32869e8d30691525088d84c95634cbe9652b68f863a562ae4fc958ab9ae58c4d8caa3628cbe8d34c515)
(k 9 33 0x2ee4a45d431c989212ac9b89f10e2451511553cc794911516a5245f8c122430cf513a156629074ac3f86baca20eb192d11912927cb187aa961f44397712a8c8c71264dca49552561ea9894f286a393d04c9268a88918a095ae68a94214b3d48a9822caa28a3922698a489149c2325288c8275191220e68390a20e499290734b42149f1ea16a56c9c8c52862fcaa89152c0fe244b58d626ca506b2961f49091518a16cad955122514d312929226c2d527272509860f52b626d1929e514628b8a2a1e44a84e97e608971529985a813a398750fa654c693d0d733cc30c32acad84ca7229294a32244ae8951a225c608891423145492b4ec1ac4e44b8811ae14a4787710654c4387a8fa5dca784b4d71061b49b139254448d116331c98a32126a180d730d594cc989432724a44aa420989868c8f54ac629270d72524c4a115222a5a8454c32aca30cf2c416229c399772aa4e49595d34c5488718a2d4a288a9ae344a1a3e2964ec508c522a5ac4d8a32dc4f45e5310f2484b4919091524265710911f433cb51522843d4b70f51365885ba2a47c244c525215525a5f858c993d49491f1422a45a97718abf8a7867922528948934cc266554b74ec0949ea47cb70b72242a8608d22145294e1f4299530a4a3e5a828cb745448821cb727654c2986913a2445295223e4c8b98ae16a3046f06f25c29426d3125a55c3887912a4ec3b869122264cf0890fa19e5286d09e2344a8a112226433ca4a824a44e85a94e558b98f514670c4883792e9982a4871565f4348731022dcc535c21c2e28f88330e304509772aca085fa922ae4984da9e0fa7a8b11a2958ab8f514a47c2acc5126244a093711f19e1e4bb9795549d8b109eaaa2449a8a52d24657134d1b)))
(br 129
(br 103
(k 8 37 0x558a48554990ba2c46295e274ab15293855a6621c30ca493327cbc8524af152274bc891266398484914b4cd95d0f55c430d472a22ceb1a0e52cbf8a492612715e2645a87d2c65593550c5253910127230ca31a606b1e49d96927259c3090625a4d54505f9ea2a49d8ee20220e25a9e2b25fcb1939296296a293b0ee59c54a1e047a422bd071124e45f9452ec2ac6188112e1dc498831a253c518bb1522d420caf4f4132578a513928c58812c57959264254b10af1144e47309950c2f8aa8fa4d4be9512ac4e4d311217ea584e47d31c2ac578b387221ca485d139294408931a34d4c984e4995f4a89955142a54f052a7229e9e8a925a5d87a87911a52454a4212e28a264a54cc5aa3e24e2d647c9d87d53d1b)
(br 147
(k 7 24 0x21c226285012aca48a4a4228c3154f27613620e59c4b8af0fe52447ab2292a091311e5ec9eab22b2a29530992929a8508c14ccab0c21015ac564ab29a4d4bf92d2ca17e9e8bd94223c9d0aca0eb189ea7617e41cc529e17e8d8509350fe484285131322fd6902bd6718a8993b2929c9861865a49c98735e25c3b99b18a4cca497b29e46d470a0a264484ec9a986878b1)
(br 88
(k 5 13 0x1765049588f8fa29e9a92d0c223e9089714f41c4e48993246c5093b)
(br 141
(k 5 13 0x2021a28993712658c7aa8268a7a4841b4f52d24dc4a8bb2fc2fd1f26a4ec448a9)
(br 105
(k 7 27 0x2260f28997f57cc199547c6392d0b61ac558a11821567a86113a21c2f62ad4730c47d4b2de26c9d86193b26ab28bc96f2a22ed6b1215042262c96b336224508ab2765a4959494f43044e8c32642aca28a89325acb293d1364ec93)
(k 9 37 0xc11ac4b8a50c648447cbf132b58349564dcb494d1360775f5475642849b31c2549f2be654b79572565c430cb1a9a47d1312e5d4999070b4a726a4cc9712ea5ac998b52a65e4ac87aaaa47c9b9434849f856499305010349362b29ca9e1360724cc8f9562ba4cd2120e53c9f8fe27a54855c95a422bc1265790e25c4082042c839484958a127e8381ea9096329e284af51c9d07a8529562845495d16a202a794326e1229591f4854907d0ab23e8082726188f292574a193717e3595e25c47c7f152292ba94f13926c30d0727e4cd4514d2563d4a194726e41cae8a10509ea8f8a9182a584993d156a8841d3307d0c74e4639322442ea8a1324288d0952943688711e15e4f861a0e204999570621544e8b517e0d62c93f404908acad2544a58a9292a0813a58cae8838d2ac9690af2944d9862545f96504aab29e9450951229c84ea662268f85a8d111e0e418952304a897628216a2ec1a53d20e218a90331420c454a8a2ac2a879182544a491229e31c2d51f26e2a2839432924ac57461926594514891524f42ac992d29a84f5590f22425f96312a304a38af282164294990c31fc54939296224a88358ab1768fa5a2d64ac8986f11e1dcaf94d0bb1a29e9431591f4b789c9425744e4b50c729418e5a4bb51c4ac4c95d16a23c5085da7a5184ad3954430d6306b4cc0bfa02aa94d2ee5ec4b87f11e619471761329e94326e5153516b20c5485d912186a5a1e18e1764ad211122a4a489b2ca4cc1210ee24d0112e214b29070d2514c32fca58a49562aa4ad0f0c315e2a4a494328e4dd2d2a205798643c30cbf2562244a8a944d3d23e6282042d2514639865d4a19b32d689a7a12e9c8a525a15941c529392026289e912186a8887a661765494912b4853b))))))
(br 143
(k 7 27 0x99826a2acb78a115e418935eca589713215e2ed2b35c539570fe094abaa29353323052b16e55c9692129e2929994b2549d93922a464bc9a61494ac77099a0e4f8a31491390578d74ad070fe4849a8899a6ae834c44c9d956ae8b5055a26b588910e4c89a9ea1292b25e54529c44d4f16e15e679010af464c70932761ac5497b30e2ecb3a621ea6891b)
(br 141
(k 5 14 0x95941122315131412ec35d352a49392d1ea24c4d8d129e52461921)
(br 131
(k 9 32 0x1732ad130ab0af464bc959404504c514e33cb184f51309fa26398b50bb4644ad0f14e2824643c8cf1f4931413d4a892931c9694f2920c72268a88993d43cbd92d14a0ab31cd795127e8c8f512e524b19274ec9a85290e4849989103598235a2a4189713b56c9698e2aa264ab1214a424280a5612116e464c758c33c3aa4e28a33d491222929a8ada7e274a3890a6616321e214a884328e4543789f1014ecaf0ce25c5b92b266284609a20a533cb794712225c8793f26a4844e9332262ac8f1210fa1a46393528a1a2879292264ac6086093e5d8142949192424b42d5150a14ec1c42344c9825785299e15e68858c6b23cc70a4a765b81f4c7142408639764cc9305356331cac95527a63cad91925a5249389d1223d49f89597b28e4b44b8911ea2ed2110e53c9994e21e4843c8b71023046d18a0948a52929598e20216d132aa2ec5549724e4d4a38c513e2447730c0712ca4dd1529a27e8c8cf2aa2268089d92b4a4b782b8ae9762bd8f0af58ca4889a5a1322ad271133d43d455a4214a5398e4cc31d3526c08907d2642957944c44c852a26387911350c295592324b4489271ea4a49a9212924cc49cc32fc16a8a84fa821e45492d26a54ca492916f2a64fcb1a4246406b2bd132642d54f15912116a5945593b2ed330b51494ec26d2b13e4fc378992042865592e1764cc9a8a11ea5945aa1e115232284808ab10a6384aca1484485331214d4352908c72564f4a089119e5749a94552431c949ea18e13a90a5a61863855a2633ca793326a2bc4a8a949cd708c92122a24c5252b1a25d87f1ea49d4b07a8a10aa9862fc50a922c4a58af4846396f2f254451d290f54ac4489927a28e4cca58ab1122c44c86d10a2bc4aa321028a965115514d3)
(k 8 40 0x112638448ada725947aaba2723c83e9824f45086293f08a294c30af0d74fc9d06298e24c468629362746d063a2a3b8464c12044fd010ab13e28cb502355d07d2544089d35cc38af2ec30c27d2b28ea7813a9e9a61fc27431cd30fe5589b0d618e4983394a1464084f89b1022544992b3044fd2716a4c82b69ca56184368812c418e6996e3429485d2ce594c786f12a6397d102214ac8514c35ac8a852a862ba5f88918a20c488772f22bcad8618a72ec252618a74fc4e84ad292f2244378771122bc5f95b13a20c359321425a8b743c0c34a4ada564ec7a8b72aea584ac898af112226232ba8c11222bcbb13e6b9311362ac3f8b71134fc9688993a1569381f5131024649693120249cc516253c8aaa62866780d261a869a85381229d89930caf1124e44f8b72ae1dc5a93734427c6985d99e4a48095329e26d330a085596a24c5b8791822bc9392d2a633c949ae2649a8f529e3445389b2a4a4921)))))))
(br 137
(k 0 0 0x0)
(br 154
(br 135
(br 129
(k 9 33 0xa780cf35c52ad621ccd88f166808ef5652730c95981366684d399b31e5dc419531332b25844391615cb797e19e9e9710a354414d41c578a549c4acf529e50cba86b8a335c958a516a4fc5094f2ea20d6b286809811594f40a7ab2618c749c7b02fcc32757114f545990bf1ea202958c213e2beaa90726e2cc9e8fe13327a50c9b9751594047a9832a25c49d14265899a961464f43c861a0e50c9b9a32ba53c779332ea52cb895118e9d821c9596f302574ba84795553d012c24dca894b62417e32c9d0fe574b596f0bf4cc638a5142272a5880aa6254418d21ae4ec5797512a2fc4f93d24ca38a88bf19e2547a93d296448af9762be2c26793711e51c4f53b33a564a196224e15e13a67a7a624a394b2e254835c9913e0f52643e9270d71122b27a83197eb585a9760d75653305787d27e2455907d5c4c59512722d4b10a8899574a50b52a4cf0ae9ae1525a947312658659335142d45f89153c0a1ad64c9ea2d460d772c65149b87aa8e49c2ed4f21c49d2b47c30c528a926e51c33c9928657569)
(br 119
(k 7 28 0x794aca11572fcc0a5241cb3894a7a1466085195910e538b52aa2ce4aca78a12644cc910ba5844f5430a12569c8519ea276b298627a8f81e4b746c186998aca7647d271771fc4f547021d591322fc9e9866249388b2ae15e9585f9672b25952908735c2bc9893e28e3f8b70ee47d150f52c454489)
(k 9 31 0x9487d2be4dc518565274cccf29e16120c6893309895226213a8f9292c623e4f52726e23ea991b0952cc4689316a578579324cccf0bb1967a858a9e23d3b09d9629585849c92912732ca298b26259c5391b33c5094f11e3d4959862aa12a2a4cf23e58c4989d146284a78b513e20e9388f14e4cc618b32dc20e32c9c93129e9d8bb09d9862545491f1462cc7931c1764a4cf24e13b41cc311e2849891b29417b32c5991511e5845aa76122988890b12649c93329e13333cf50c71a26192b50c20206196629cb5ae659d310d11865a49493d12a6593312741ca199e284196939ea53c9593952c0ac95e5acb0859a369d88f9614c40b52ccd196b176514488a750c688a32964e4949863d4b399e49ca792b21c24e5aca598b31e9991f26eac99e51cd39690d2224a99433064c44c8b318e294a68872521321a44495346c5792b29e5f8608a90715594ec9e98315e55c2a537116584b38baa6227aa59761bc47c990a115d22c488c117e58c4c85a891028cb54c4488a92964c99e27426454ad60a922c679122523e8554a94cd1b0bb0cf46d430930a31614f53310e1843787d15e2fd150aaa769385a8ba8499162529e89e96a5d8990bb4cc2cd150de46d2b13727e22c2cccf29c0a8869564a59154ec9c8892ce2bc9e89d9525d87f14e1669986f1322fd4f0544544a51461553b2ec8089914e1bcc70af16e2cc508930b308b0b31acb723e0b70de9e91b2529986794e1164ec630b712a2764cd3d23e1bc9311b50c50c8d95e0b34cd672a42762443e8711ac478a113a2249c9432d433c5b8f627a9585a85a9661dca78af2724ac5088928c2ecc732c4ac454930d60d6ab89e92b29e2d4348598a32de294a593a1746389597658467a76166998948b61464ccf512212b4ec679652c2554ac9431ea25699a7214627663a4e1668d82cd2b2fc4accb30cd7)))
(br 131
(br 138
(k 8 26 0xab4aca593727e62cc095929e2dc5d97f2e260ca38578d12a64cc21c9b2569d89992117651ccd9710e65f4c18871068f996276499430358b50c606b2ec8b0de514a19522bc508c110e26622d2b0ee1564f85d97e6b89d92708b4f4c08d128253cac92131c1a94f4a5a7654c5f8872561ae938b71266051b0af2367784f8999ae32c9390128e2bc5d8770d72b29d86b93b18262c409891764a4a28994ac484d11292766385fa366189092b34c24d3d3129d9831712c45386f24229660c870b51cc1cc9992160422c630a94a42ed5f13b5643bc4f95608b13e9996e0b5604aca8615e2a4c71a62c24f4245812b2a989592130c66ca58a496151c2d4c72e2112c0879186688438b128635c4acaeb2252c638c31a2a28618b1264eb)
(br 141
(k 8 25 0x1335242d51f0cf594554ef1621853b149544688a714b27aa089e971266cc8688f219e4c861d49266504cc8fa2062aa4f54149c2929e98648435c2bc6b8bf1a4b789daa256c938a75a42dc8f93f14e2c44995f0d72bc678bf1a63bc61a5211f49c49cc34ac2d62ecd19ae27a6787d14e544a0881a924cc6892130a52c588bf1a6a38a889991f15e6b929242252c28992562fc4ad2718634ca513d09315e21ca912a15e35cc10d71ec4f4ef24234c618d114a27e5b9d62ba2b65398b2a2176b39490bb3443c89e97e49c9d95317147c2d65485094e9083bd6b2c41766b8cb1de34d290a90bf4a4b28994cc17e9e92130cf5)
(br 143
(k 8 28 0x1452767aa426b88718231ca292d2a2224b78a18f655cc48af0c24a431d2b12b344294a72ec4cd830bf54c9f85f8ac8490f22a4cf1621763d8a109931c2ed470992d42d44c8f528a2fc2d649aba2ecaf0b54ac15e67956818ac93349c29cb70d716e1fc5f9450ab2a25c4cd95f1063e86f3122ec5794702a95e13eac8579762ac5fa06266ae893a560cf35cb505fa66276579a2156538a9a520fa49996176264264a512251c5885895926653857a9e2dcd30ab1322524684fab22921a24393a292e09272ca1564cc4c91212a48493151266484ac9712be21c498d32c457ca396715f53c9da7a15f524b5129242308c395b242564bb8ab1dceb)
(br 147
(k 9 32 0xaf89e8488b515e0e45287d40d8713d5d49687916b116ac8cb136584608b51592ac33d49142818b5aee1e430c555334ec40d8904fa065496927455440c1864e8b7554b393b33c90ae609d986818a115e31c548950fec186e4206678af1031655912a266c18871215bc4cd3b3125a49d54c2a4578b7156268610bf31256c3d88718e0bf2ea678a10ab2aa9e9965a4c19120911ae6794f15256caf93d52c09563ccb18e538618a49691de1de9d8c74f4a59534ac27a35c3593b33a1f4a78d114259cc305dd3d30cb59532ce4ecda9a1322958b710332c2dc790c20d74cc890cb2a440c7f2426242756918ecd82a64cc9589b1123d5550fa6245096910e40ccb2ca264cd8b71de5880c327d334ecbb94129e2662ad6b16b56c4cc991332c4438438bf162af8c714ebf84ccd72762ac4386b8b11332dd5518e0fa6189994e62430d693ac32c53c2fd3335c9e8b14a41ae09922cbe977142156a484924261a063444a8a48ab1126386b80cc5a84931e1f450a06618ac99659c908b157c30c20661ab29d8186ac8bf16223cc587f40c870cb2dc30c2c49e89d8ab2bc5f8589492d465a06116d5838aea48430cd113631ccf1bf13b19e3989da6657cc1899182a589989d93d14e1dca795b17e619214a501)
(k 8 24 0x699031ae2dc2696f13a0c735c4a8b12fe2ec4f95d4a4a39a92961761a4aaab2619ab27e29c778d328e2dc0a14a4c31a22fcbfae62d49693d16299813a29c5fa66344a595f176ac8b51624f4cb08b26616a22c949962064d8ab13d1bc638d114e54857903624176a195b29632c6993f5a454d371290ae9561621a2aa99e5c4cd973133234d4858a822aa968772feac84ea96206af8b713351cc4834894986b48819594dc15ea1a7e0b7564b49a67a84ccd715634c4687d0952ec4a4c71861563389494a176176619531ae3584e9330fa2945588317631c7f07106f2a4a587d27c2a42755529c29cc88bb1861f452ae21472ecd11331e43d4610a92445ac5b8d4a66196538872822d2ac8ab2c4eb)))))
(br 91
(k 6 29 0x9d8b30a513d2920a52d42748b0b22ba949410aba925384da627787f35c24caf094ad62043495d29cb88592aa7793f06f2a4a99371962c4f517e57c2745199e2666888aa4e1aea3a3630c4ec9f1a62ec9c901)
(br 129
(br 141
(k 6 22 0x4f49d8438c317e4e8ab2be4fc778990a324e176a08b535c9d879132544264ef27e574b49431669e85194a1ae6197733c498a39272ee624af9532a248455a3e2562bcb113d1161165d85d98649cf5)
(br 150
(k 6 21 0x1662eccf53c1855128a32c998559d6196508a298e8f8a7a86266498af84907717c958890c22665d94324e4fc5094b35c484999392a2a388b27630ca083c8bf2724aca088924e77937)
(k 9 30 0x5f8cf0729996f10e4dcef28e1c54f0926443ad5917e1c41c84d11e56c6b8a153cc8985164358778c318e20c6b84d1fc559c90bf266a189992619ec48aab6a2ec2c4a90505391424e89f156134a595d18660c2c2ac99309222ce49b514218c5592728e9996f31229e564be95d24e31cd4a7613a549373d42b2a1937272504aeb4209d2445095d0694cc49cbf11a312678b529a122528b10a513b35c1fd4f10e2c49b8491a6186639430c724c1a57129a2ac16a2c98b2fe124ae9572965845894333d594042d44886908b2bc4d8bb26e3ac638ab1ea9e87793d1ae5544f4bb186b480d20721a4911565049d17128450cb516219e698a518e6853926e4f4610638528f524c758b527a2fc698b32642d4a93720b19d6554be8a136268cc594f2ee5bc9387d0c62945f96aa486ba6610e102af8491822845885f8c12645944ca7a0eb09254d3d2d428c4c8b52a45c53327c09f21c6b9963bc6985f92613e638bb0bf2d4cfa7213d3ac4f4990993d4a885da66266a289997e558cc99137228e3d475ae217e558a53025d49e85484fa66575a931254d210b518e50c9f8244d706332c63865a0234c3f8930cb2ec2cc468993ac34c938eb292244ab2b6af81ae5ac99544d294912258c9394f2aa4dd530ab27ac1ab217e2c4ae8530c25c4598812ee58c6b8770aa5d4a28f512a1c45f42d42d4bf0cb2c53930216aa48890b3196938ab0a4b065c4a2a6614953d750cc32c448be28a1ae292baa9e4cd510a524e3d46b8b52666e4a48922e215e2ec5998f2a62f95d2a22acb99551ea9e82f82bc5f244a910113a5549e9750b5604cc98914f125211390bb06b2bc658d317c3c93f13d57453c9509d294ad8a79620f2a8863927058a4e35cb1b52198698bd8be29ea895d2641ae4f45f2b625c588494cc558bf1735141ec578b10ca294c195712e4cc558d317e31c1c4bb3d55933d1f)))
(k 9 37 0x9f2d445858a3634c20cc10b111f0bf2446084c906558590592cca28499a65c42924b51b33ca78578d327c455330d123e4fca794b0b24b49b93324e34c60857a567588f867a9227ab4a7629233c9d8f27788d8cf075a928f9552242bca90bf0ab46c9994f2ce4fc938b50eb47d290ab0490cf0994f42788f16b28c4d88f9664ccb50f64b4579291427785595219e2e8548cf27c4983ad3b3044a8bf35c1de9584acef24c5f8a72fe33cc70d71a647c989672d255c8da2a54c9e94b0d250c9992d27e4dceb0991de6392708fa569d8bf11513e4fc59c9497527a2a51f24e2fc6728a3d4aa8a5352153454a793f26e49c4f93335234c9111533d5f1150b531caa93f12a1ae5787f16257c5399609e8af2e28f93713a1a54913d1462d453952664b49331624a4c194b2a65d849cab296584ab93d1225948f8791624fc9b9812ce58ca7835c9f87717631ca789e95d27c698b3b128f8a50b5264b4818e5495f4f42d4a329e34d2b1872361c43b863ad622c4c93127e29cb48f52ac4ac5598227a29e54851ace23e8d8992bc2928a8f2163524b39891a65d43c96929e7784392a31227c4c96223e9686b93d4a42ac6595349c1ae8da821ae3bd4b3ac2bcbf0d74cc67a8e13204ea66a48518b52522526085393255c4c53d0ba131264bf0c48d2e8851ae60d23c8458a10f25f49137a169285454acef0fe32c9d93f2362ec6796730c0d12baa38c713e4f49f9432aa664a7a3e49c49d6911b3bd2111f14357ca58bb1434ccb09a92820519262ec1a84b11a49c6b87f0ab1bca088b1494cc778a72c27589b0ab56ca59431a6b597f27e30c679535649c901)))))
(br 119
(k 9 38 0x2754930c9886d15223c6097915e1832baa38a5890a8e6b8c72d62bc51a56504af85198254c5ac4e8ea5e5490909d6c09650a3256c785ccc334c35d5945411928d492be55c5295d1ea485710a71461743798f2d62bc498aba424181cc499272964b4b29865644b8a94cc4a96712b2c49e814e578c34ac4ac8b29607d5244a94a2563a97127a1194ad4f2ce56428a61a864847a97e1a63ac186639672864f4909591153aca0a922326b875b0252c7a92d2ca43853d211ea254c894b0a32fc9385d0c329428c9312710e304909d6186ac96727a4f82fd2b0d3a5655ca18d725a574998732ca6196727a4853f063a2a9b807518a614c313a1fc58a422645289511554c524bc8f50754f4b68a550c1d5330eb2b664c5296d28a4cc5891924c2e856ceb19c4487593e2a5471192666089b0a38f52be4fc998534ae986c589512e26c548b115663cb595717e90a56177484c724e838958af9d68f8186838b126e26c989a62669399e0c38bc8c5316a39d61cc4b8f51362ac63a0e5b8292838990da2a44489518e2c45ba324dcae8d324220ea392b23e9d89384ed1f0f54ccd72cc13219e9d8ab26667cc18a12ce4842584e8891490d620c348731a947c9698d29c9085499e0eea0859a7610653c6f1834cc1bd532dcd70d72bc1462dc4b84ec8b5acd705096e539330a733c5998a34c5f8579260cf0c129c9996e16e1aeb69460b329cf50d74541dc5d07a0a711a2643794312e54c9d9ae26c4b0a31823a8348c120c3f8679562bc6989317eb885fabe2a658a3626629427a0b74f45793f2a6294b99c10e241c9893a2853b30c4484f4c33144b89e98e1865f861ace2c418646ca114a24cc78871121dc5791f27a4dca30933064cc538971122644395f13a13a9893b1822a44a8b10ba1bc28cd723e63d2b0999866652743c27a6195916d4ed39)
(br 117
(k 9 29 0xa327c35cab15e14727e6b9a131e294b88cb2c652c8711b4ac5d8276959ae8a8930a1a7a166a488da7651c3e8991472be95a3e24e4ec53d2b31c055d1f27d6b4fc2bd4712e2eca99152c45ac9f97929e20c4c97128e54c2d45251f14e1ec499992e25e44a94735caeab215352cbf9631765c4ae8b12569986289e95f27e47c598a735c5d9412d64cc51cc72b249d2106f2a62643f88f14a5e45a94f2664fcb58951624f4ac91f4dc0c751d152326188d89093a5985b3062d45c53f15649ca393b35c4d86b9962bd1b4f43046729624e9997f2b22c452c90a2a0a58795251927e4f8c6a6e31c5d96e16a464559491471474f4958a52a4628d313b2dc27cc31471474f55312b15630c8d8ce29a3d48c87d1d45acc704fc1dc8f29247c9f46462ab227e938a485b9523142dca38de5c43087d11b5045a89fa662369581c48b0ee1843e9472824ac4a9266b88c8c72ec27ca799530222c9d89dab234cd299b2665045b8c32a65a4b99375742d40cb524a92f250c538c318a2645d95d565150690a114f27a56c9586323e26c4a9622343b9961c44b8539a60a711614ed9942454c315335c284ab08b07930c9d0710ab2f22849ea8e29424c390931e41e4c331412a3e8612ec27c6b95d12e24c6983ca6614ea48509861ae308508d21ae8d84aa4e1ae47862a6e31c5d96e0d70d7454b70b75ac228b118e3145d85b94e292a08a3a561165285890654a4283939)
(br 147
(k 6 24 0x4f53b23612cc189914a1bc3d8c311b4f44cc9f35c5890f17e13e3a89fa021aea181e43a91530c5489517e43cc72961968f8a327251c54cb3)
(k 9 30 0x1370c7186a59010a74644fcac8992a630d3d35c1266196b2769586795e0b735d330c72fc19e4eca98c335d1b05289ea3e4c4cf153564478972b653cc1937067a762743e94f12e304bb14e0c130c5298e2c6d08498cf14e5b8116498270720fc2884b0c61f46187b0de6b8b513f28435996061a964993b4ac33c35cc32fc1969b9310a7ab29d9732566845098f4ccb30c32662666593e14a19667ace2764ccb104ecb58590e64991f4ac5d85098a33c9e85d1622fc3b84cab2254428af15246c378b70d74cc4accb0cf59ca389993e5182664848d9521bc538bf5243e90110654c878f507130c0bf4ad1b16e152a48cf11b30c9689317315657cc396f22a25cab93f14f4b451c5b8b54cc2a49b11b2844f829e45942618a49ea9088d8a925627c790a94640bf2ad5d13246d1f063152083484c88992ac2ec9318651426d3f13e3b84d92108b2ec4aab20874542651b23e9d8484508b530650c104ab1ea2ec2ac5d9068d855a7e24c0baa4a325144acc323e27cac88da769e861a1e6b825490890a3625c3a88d1122843d9aeb3ae69099526e514bc96b27e60c4e8a10f6578ab11b504174b515912a4f8579212c421e2dc4b8ab46c9f9831265ac2a95928a27d3d06918453851c6b9490de24c538bb27c7d09f30c46cbf02ed6351c5b8932d64384cc1e5592a69095f14e4eca08c30fa4dcf50b3a2a51ca093317e24c43cc31ae46c51c9516b484484f523e9599603795e1d495a425144183898609d22cbb11f2244c8c10c0a42224bf08b1823685096e15e588968f5564d3095a3e2b22ed3d0de15e8c89d93645427a95a4214a6786b8af0de2785296e15e3c8d310128250c9f96525a60450d4f2da2dc34d591714ec4ed0f0793045d89922a6189d94312a2a4b895d0bb47c4eccb14e174a096b16b4ac8aa8a2be5145a8cb2fc1565a4388b715253c9b9492822ecac9854845f8cb276294f531d07)))))))))))
(br 103
(br 133
(br 128
(br 82
(br 148
(k 9 31 0x29e52425c4d50728629c4fcb11c6a28bf061c2e6abac6a29761e42ad3f2d629d1f0bb2cc4ec4b90a15626aa596d2d458ca30a72b62d50f33229e4fd1b08b28247c5189faf24dc53a5a09755c5988b12f2ec5198629a6149a8c29351575a4518852f225454a9e29d21097a9225e83859a3e4d45a9811631868b887146186a092111628a45d6d3324fc9b98e5ac61a5a2fc4189f16656ca79172d228aab89790f1232ac29ce310630d652fa5b421459c6913e4b8950b347c21c23d4b18e30c4b9161491524296a03925e638a59492da4289528c31c2fd1f64428d351410d25888f8b2a924d53b06927e748a494f2b64d4aba4293845cb518e0952ec4b90f11747cc29492c623e22cb68b531c7716b23e11631c9b97b23e8b845a9e28ac38c5149594515950c34ec4c8d218ecc8b59461661432e6a29790ee61c4798e484388bf0fa2d4ca94f276534855644842769093f1c64dd570812cca180a6409272424584a9565645144f9231065a4ac93b29ebe8ac86a2cd1f0c51d22e8a30a1936484a593b28a5e42296726e47c378e311b2d48394f14e20c5f8892144849b89b9432154d0b69452b28f8953024dca694133213610a598e30ba30d5731ccd09906396b5248d94e30ca78a92822facc8b696a4ec5155331a6d4ca83b9454d42154d4c44fc4fc53d272968b895176071a5e25c5388515630ca590230e2ec670ba12a4584590e0e329c3888712a49ca58f2638619460a494e5b41e4c331c308bb16254c525411329681c8519171e42e9910a3184644b513218e9a83c92a2fc588bb2ccf5)
(br 160
(k 9 28 0x1664b4d925448871162564cc8968f511a5a46c94f2b6408ac9893525442a8312f2364b485219949c39071a4e26c4297f29e0e651842ae625aa583491a1dc49d3b0b336453d571314bcad839a0e2a69b95225a2c481893a7e1b2a78bf12d4bc6693b2244fce914f1c640c988a717e2c22fc89186264839452966a458ce92a2564ad86ca6e08c3ba6a2eca1816e938f52fa2158929a594254d918a1752969a9532cc1666c881b129f8ba931264d48a7ada26e1542c235a7ebc84fcb35645647a8d21b24b47195b28629c3b92f206638939d25444fc818e92da214cd13f29e868638d90a740c598691d261a4605398e0c4488a90f528c2ac7d0e32d42a48b1663a4564438e917e4280fa96ace53c9f9b2938bb1751b261a922d4a91362ec56c34af6206ce8892a655c5b8a98ee2c45d58d1954ec206baa9a169654a6a1a15349d2d1953a42761cca93144c4b305ba9253ca18a31495345f92325a18d6505a95224e598bf12d4c47490a17e43440cb328641d6d14f2924bc8690758c27e7499a29226e5993f36453c14f4bc97434599868d850d4b2b2664b698d2f65d45496f2d226c4b8b32ae46c4bc9aa0e15440d451454dc4ec26d374fc2d258979332564429491b22654f022cb31628d9d21ea4d4bf1490bf2ac459790bf2ccac93b1323a42acd949c332978e927e17e8d96d2f23649399a157264749031ea27c2a8979b21b24789a8e212e2987486243446cb50b320e6388699a19a5d88b30d17)
(br 154
(k 9 25 0x5fa8a53c45c810aa545171165442a8c714e2fab190f16c1e4c32c22b29089db1248c23e5254f18e0f2ca96117530d271171492a447c5650353cb0861aa248440d9514e1543113b28a30ce909d9032d46395128a43c749372462a53f01886b11e93b3229e5d44b8a591620e6196116f3a440d0d0dc9d2908c71174fc55d0f1634bc2ed5113b27ec484cb32106918ee1214ec978a717e41c5654521e28a2649082318e28c5a8e947c4ed3715949cb094361c3324ca5a17649c5988f9030a32fc638c493655c5a8bb10f5245b186b5830c4b85489928a2044588312a29d2718e23ca18bb16608d0318715240c565753025f4a285f86229ea4a3e2c69d89183b8b7136c397d48447c5d8c31665ac939233a5315643f93129e2544388311e2ac5f8b116e28c4b8b30a347c2cc8b27e26443d890c348c544bb25a17e2cc9896149cf509396b23eac86512a4b49f8971522ac5d84a8c331c9b83c8298ca8535644c9666051714312d2642a49b15627c5d83552c1cc5496121e27c5d90e1869784a94527e48c9891f25e3b8264b328c448a589523c22c6191727e49c47a9e24e20c7a88915253c878770e945c9788f2dcd9)
(k 9 35 0xb32964dca189783790d2425a54d24652d4f14d24eb9845d4d55c484988e314f2fc558c716681812317ea69611a41c99930a2554f0a2ca89d8fa13b2d22ac5f8b318ea689513b2a4535173526658714921abc846d315ac29a9793b33246c3c97924e45c4a99a29a0a7a429890d17655d4914d3a4a590724643cbc96112150c1c92730c0c553ccaa7643cc29732d61e4919371863a4bc9621791032a5312648f818e3ca921761e416e988988cd0725853f654c0825d4f4ecbe94b2862faa4a422923e814f5d52112e154478b112a614668c506b23e3c90f734429020c703c94eca93f2ae41ca4a421f4d68b326e43d4d12723e148d693230a23e4bc3e82931248cb99370ee2d649d316542c4cd0cd30c429491768685d428c3102a2922d84aae60a44bcc533a98890a1a2145ccbeb2a242c283c91f48c30c4c99d26e604b98e2242ab8b129abc861c668c74845357d13b49c56d032f2254c890f2965cc5d4d293b5245d89da861f4524291324dd1714d262748459995955909faea6144493b54413752461c598e32864dc54c59a2e1324084290eb28bb11f1dc2259513f55c49d0308158c2054f11724e5889388b3221a4b69692d6604b09431622ec819495cc47c49d572e62a8c38ab17628d5126286897a9a21a6185d8c32ae5b4749731c6544b0a7643cbea8a030d4b27e1dcb691f2a4d083d10a4fc5b98f176a294d59430c8f9373324fc459910aa1d4a896d654514618c51062ec9f88b5aca187d14e18448af20e4348264a962449c890621864093b12a484588d1a924c52d03b91f10353c4d89927e4b4a2a62132b28a6b0a204a99173640f2ac8b5a922624c94f08a5b45898511249c8b9653d4564b5))))
(br 98
(k 9 28 0x9392325a4c46990229213127e409ad26cca952a08790ba604a91661445f8ab0fa6b45881a4853342d648c59a4eca95d292152988a48a490ebe8938a29025e431d6d1561dc6586f16d48c31d7d17451a5211717e2cc8513625c29e948ee434519555c42922cc418a30b14349b0bea52668852060b126d174ec28234c9794f276b298d28a25c5f98521a11634cbe90d08125c478cb2c4818ca98e55449d491464c55902cc8129e58c19a2cc8122c2a9490ca1f4548714a48188f19628c9896a1d225a334b11d450435a9495d334988b5a9240c6592d5341a4b585589b22e4094914918e18e408349a620c518b35f42c50d24610255ca48409362c4698a316621486ab21623a92d2064a82a69f91710634c1c8a32462cc668755043c903244244564b10e21629489f0ea1e4379232624b4868a319624e8185d30c26c3342cd2922c3347329232c5584d8d21842c4a71461565a84b9d25b8215292ba0cea7e2da9d96214e6589da062540a485564b089da9a159204a69b33422448195520e5ac9198603354f2861ed0324e254ce8c715626ca593f2765555910a9792d159524388e91524c521)
(br 88
(br 84
(k 7 26 0xba2549131a614228d0a8a4b4dc8e90916241f57917d5d46a46904a2d42ae48a3e27a908969414a41f45a9074ec352a098128a1a4b092d32c23ea28a3302485690a7b024f4868e905a514bc9692421a55508b45c4da4e0d2b894d)
(br 122
(k 8 21 0x13f0b54a4b989fa6a45855a52122b184596a5bc1329a92949c618baaae24e0cd50d3f2c65c4a583126d170590ea1a43c88919a9184594b2c62449193d0d255cbb04d51f1865d97d0961bc5b88106b2a69f8e313f48c9e8ee0ce2043794b2c654c3e8a72464f412958ca09233325d845a4e4fcb0a6a2d44c89125428229c61a6a1e44d5294b40990c625c24859604b08950f21162ec718cb18658cc3ab29a96943c5645d8458ba518b8846a82458a317652cce8972864ec56c25d1f45c4bd4d5644f4690504912658911f5142ce47d89224625271435844f56925a818705452da5543c84ab0a2ea2c92d2fa534aeaf209aa4e5187f09219aa08bb12a2524fcb08a72aa5749d93511e255170a192a1e4b69612aa575792ea146968c312214d4d4ae98528a5c4128450f24a44a959264b3)
(k 9 28 0x12253a6a1cc9090d15918928248853aea5a43e98540c4c84893610d11e59cad8810b22cca28794d52d1591a42449692a4a41749511a5349e8792424d49489f0b62cc16c910890d23a85d9d20ee1a4488fa4b46593613526c9912725a5186586a9d83388a34c504b58a307549c5fc1a9450f229e52cb990f564b59070539a62b281aae11e5d8a309e966658264a31a68694315924e43d2f145115350a788b10626c719072c259ca198908a9a8b330a3a5230818ea4351b0a789a91e2cca690d33a5b4bc95511a52c25d85286aca422421a52d04b90713228c9e92321e49ca192d4d49d86d1669498604589961c4b8ab2b69a84512a614af9371554b46057d1d25e4565452965b4b493b2528f881824420648916ac9891871063a88120e50cc30911f4538939962428f8a08750fabc9690554a44388192a14140c892d4045ab29d93f2869091714e1f40b2ac8a70fa26c9b82253b624bc9815542257329a2429e81755940c248205415d4655290555212825d48686d5644686a112c28b30f25142528b8aea3e5f4a693d14140cc290d2421642a875114cd)))
(br 102
(k 8 31 0x1ea5a87b14626cb298e46d2929a1292eca0963254b290f11625c9b89b0e2409551295348d894a4e4ed172f20a7254409d211a3a8a0a0629e45cae87716e514979370a21d45f9b212a1948194f12e4bc9e89f18e2d413e2524a951204450da534204e90d218e3e8638ea29c388bf4fc09fb0e5044d85f22e31ca69452cc4a87d106655291b240c3a8bf14e1c48504b8a71652144f84d0ca11a7aa5220c3e8c30b731c5f9030ea3c85b85d9022344d8a317e44826ca792706a1943792f0e228c6187509229c5f8b52f22254124447c14c5596628c379950fa5144d8bf0c23a43488918e2e8574a98a29ea409ad0b31743a94d1225d4aa90307a91a3c8d94c45649e89b0ee2242698109240c7485d0e2244348752aa08d22474961332604bc9890ba40cb88b52b2245954843a50d)
(br 152
(k 9 35 0xae8ea2dc638870fa2cc549b20229b28788311e1dc4b8ab29e0ea8f95d0fa32c328439762dc4d85ac5493f16647cd931c5450d0558c31363d49e932939214d426ca709794f24e6ca821ea31c5106390d364692fa0bb2a45b91a1544292911f048a6a17e3284525232a4d9525348692d12730c2a8f55144a4e284caea1023a8850992445f99509f92e252a496b26e48c604ba840afa5456713d54c5b8c714e2c894ada23e5055d0f51544ed0d0cb2a4564ba8b71295f4639a50912a43d59521c1d47d2420bf47c9093b28228c9e82eab592f49cbb8c714e8185525210629247c9793b242a793d11f19c2064c97e4a42a90e2522a490996545352d42a48f88112e2ec698a327a4bd350f23a4a281514e1d46c9410aa214910a932c49c6c9591f45054904ca4e618a085a8439329a85a88a16a618550f21f4b48a0a9214b2a57d40c49cc70d926cae82448146c2642e9350f2724c48a71762dcbe8c72d2524f50a91a446d4d25a16a90aaa10e136206364b34d449d290991144b8691a628c26cab1590bf4d4f51351442ea7a893a6a1ec6987d1d226c488ba13613526cd911e27c2897916a6389aafa16a5384096e10e1524ec5a88b15d3d45390d14634c5584d98e4c8548d224453c7a93517e26c7493b1b2be85f4f52762452f0a92dc2445150428c558ea059204bb0d923495)
(br 84
(k 8 27 0x2ca4d46588712e1e49f8252aa2ac4a9951a22644d8b31414d41888b1352fc3c989254c08265451142fc410bf2ac1a42696e26a16835135194505ad135244658ba96a05a87d4d48f9215d4aa99116e634c29690d2214948452042442dc349161e48d8811122543291a11e16e31d2926a1c62284896610e0821ec5191b0ce58c3c8690ca23c6b25e2ac4491a15665847d032d432c5d4b513256ca991f21a4b4de9913125a4948c728a2dc228328b761c5154f22e40aca9384d89488d2462ec8b33246cba9551222d57d0328a310e5d8b35c41954d)
(br 104
(k 9 30 0x2cc7a85d49c990ca4f41952f3222c6b089ea464fc45d7108a0772445b8c71163a85d8fa1329d8b08aa13244951040a921f4488bb25e544b88990b74ec951812d41226244d88116e2cc4399149c5248d0fa2ec519969a96d08785194f1666c95114e1dd3526e26a97893a7626c29cf517e0559b240ca188194e534a898632c3e8ea1ea5b86197606594629ca68bb30ca88bf1162dc818751ea2c83c8919324a87a98e1bb49c8516aac848c991a4053a06b184c8f52eaa595d30c6388512a2fc5b8b31234fc9b86c8488bf214a482506a32c558214b329213e5f9ea1a42282ea22cab2443e8851d422cc70992244a84c8c72dc5646ca6a5a527061922364551271964dc5988b4ec2c6618919ea5d4bb0ac84388949c91902634ae9792d25a95150414d3d49a8911362cc9f95527a50c9b9321674d5491495dc2caa08d25b49d8bb4b42644698f2e248c5b8bb0ca1364a98516a8d8564438a317e48cab943276146598488fa2dc21c5985f9ea5c4a89321eaa78a496a12a5d92f4d434a3e2761a4a889d986186a086191a47c968bb4340b30f24693f23e2dc5f8ab18e2ed3516a4f4969992aa214b69692921a521)
(br 70
(k 2 1 0x7d2dc9b)
(br 64
(k 8 32 0x11f27e20c47c8729a27caf9552c655c4b90f0e21f49792d24e7a9370ca41ca7849c658772362149191f34211b296a4b52488a49172064fcaa93d6f4c89992e25441ac9f97508610a3396322e10a9795108732c5447723eac85505397d12e27caa85d22e47d275b430c59a521322cca31032544f87f0569495d2964bc518aba0649cc49551275248791f14b25e8b85248b5f4264ac8bea4e2549b90f23e175750aca06b18948622524f4552a27a8a089a93f564c28e34344a44a4a4986b4822c1642aa6a61a425a84290f27e434a79360fa7482c67188b2ee21cae95121e30cf526e48c4d84c93d08612e4389b12a2ad2725a186908791462eca694531c14e434908951462ac9a96a44829cf521a16626c9694d0aa4a45390e4f47492112a5b869)
(k 9 40 0x22d2919626d3f12e43c2cd3506d1228f8bb16e0da2d4559552522dc5d89b45c27c558ea09226c790b5224a894529217e968c73d453826c2d4368a71562cc16a5f9229a9321224483508a5b440d3d08b5249092d25232c22c599491411b4f528a1a5270bf53422e15b1a65fa061e48788b14e50c5989a8a7a067a881a4624e9e891aa226aa691b2524b4b68c707516a869321042ac6929206d0725243487925a4a4f511431d4504e1bc9098609e21c5509786187a9591a65988f1464bc22ea293f1224f8b70b218719c9f9752c61e42285916e3d5270b531c2cc2ccc31dd3505fb6a53c488da2b28691b0f52b623cac9072f2604b69372362445ba9a5442c61648b85b1cc8d8c74a4990d25244d52d1124844d8ba16a5245584528a4b44d8bb29a1a49487a9663e80874f52326e49cbc9892d4c285aaba7a94523e45c3a90d0d92ce9a92d0b52524b4ab2364c89b0fa08b3644d9463a44484d92d1e42cc510b334c4b821c9931c208550d25f4538bb16e244950f500f54fcb329e47c9d86f0ea2dc9914639969092184448970e20c48d9852a2594438410fa434b5136524a692d24229c85))))))))))
(br 135
(br 136
(k 9 32 0x2e4658b298516a294c3032d594f48a97e4dd672760f54f4c29630c332ca189eb22286b08254a19ea4dd494d43d449c9f6744f4588cd26ebc89a86197e524bf93728622c8d87aa4eaa86545c8773d46692738c30cc502dcf51694ec938913123645d9711729a84fa925e4ac8cb47c4dc5348f95959ca18b919647c3b88f90e29caba7a246b09892d2172aa8d91335249b8c2a529f87aaee604b684099913a30cbaa4e16e9d8a491f32a2b26695129a19a9493b30223ebb9552daae8a4a362d21c48a91b176334c4929296584a48b91654cc5a894a7a1169b8d94d4574e32cc2b21c62cc408992ea604a58672dab3a7a5ac5293723e28c9a89aa765744492912a3140a71c64c86f1762cc408b916a30d3d27627e9b88f9434d4cd0b513625e26cb912a334378668b929c8a94d3d428c9a96f2be58c9784596a3d49d8c349c30c4d86f2ee2dcb696314622c9a8b326e5e49491518a49d4931c2c616a29d6716550cba8b192a3140674fc978c72be5ecb1ab252c62a462b2c0859ada32d3d26a186a8927312364b488912752452977276818ae89fa3e4a49391b25e5ad5b)
(br 148
(k 9 30 0x1b22d418e4d49e8a34dc4f49b27e9d96b26620cb189b94e16328a29ccd38c8b8bf0ac9631b20670b29faca46ccd1521ec418a311626e9d90a09da6e6393514e45d2714d0b32b65297f2ce5945d84a8bf4dc49ca922a21c9a93d2f22d4b58e307d515490ac9574fcae935292618998830ba58c749232b6514628ad9370b32da7149f93334a29cb189f5647494a2feb38b1a5e25e26cbb0b328c574ad9374ec2cca289926a938b509aa7631ccd17921c5fc4d56730c10e348991864d4938998ee334bf27a2f22d6528b534a2cc9a95d38d310b718a2a45cca29662c422cbf0bf2d4574890b31ec294a31732ec2d49395d08b5145889538c9e8b695d1d24f53b0970458ee38cc727a34863af219cab8b118a48cc395f2a62944185712e52c9b88724e4ec9f0c20672d4c716e095162ae96612a8d8224951bc19ca71572eccd2e209fa8a1dc718b316a49ca526aa4a3e12a11a5745d8951529e8599451c625c4487d35658c549792d656c9b89549c5b84f97e186588e923e2d4cb)
(br 154
(br 122
(k 9 36 0x4e986224471b29787f12e25463831c4488e518b18e655ca994b0474fd670a74dc818978c35cc5a48b0ee2ec418a8933137564488711a220c2b24e9b512222ca89492fc5d8891f42065ccb387d4bca493711625e6389b892604b886a13e24e519491022344489117222c418b71762c8a594517e534ab93d2cc2fcb88911722dc5d8832661a22e4208610aa1244b94e31c4a88d14a22c4498116626ea8b3a08159ccb1872666c4ca96b137294344d958409918eaa853a7a13eb89a34bca487715d40c1ac9512e22c599c614a1a25c8b150c13253817327481986334cc8e30b214e31a5e1ec3f8912965fc9b84f967206518418a3254bf0ee12e4088d1371c66386396e1a24594314b2cc658a2ad205f8911463c8491b25152f5245da620d894e2453d0b308722c5285992a28d43187146cc8439761dc938b70791b250c5899627a2cce307562444a461b22dcc89452ca20c3e96727a28c20c5b92727a1dc4b87b28655c5993a116a883a92a0f24684e97617652855cb312e1e481099244364c709f1666685d91217657455ca193f2c66455904faba6689113a2045443eb121842545d8de1325985f8b3206564d903d916244792c41a2468819324f458868a86514b90992c6344ae88127613a5b85995129428ccd0d931c9e848976515310cd0b120cb58b39464dc124d116e31c2248b0992e4a747c55450c528b32644a8978b2a863344a87713659d5912209d2cc274cc98b2c6565435c422c490b313e1d45f8951540f64e88b0ba1c4d90b122414acc9671e45b8a58bf16e2343b8528ba172449675240f22865889519a1a2c396631c5b8772c62244b8ce0b2ae252c3c9971b22caac88950c4f8b73221dd3f04eace2dc1e4b329c2cc1e45fab22dc388d12d225417e58858ab211c3896713e1dc5b97f3641e4a75842b21365f9612921ec9d98350c5b8774dd17)
(k 9 36 0x8ba761b209b2b29e8b14ec1cc951dc9788319628c919630549a25243e96318e45c998b510e2e45288b49c32c5289ba92538ac86ca4e60c674a322e48c9996310632c5b0ac8ee6684dd271662c48d91714a2e4bf09d9362e54304f4cd1dce305c5630c3a5e62cb48a90de31cae93314654d5917622cb084cd592cd3d196544919490fa294b597722e4ed0305f8b9a5e8184f48a955564cb0fa16249d6714a364c30cb2761668b95125e48c99903186a2813b1dcb3574978972d60ca5f87d0ba524408e31961d4244598469525d86894618e2d85f96e1a22cc9789716e3649d16b1022dc43a4e1960912e6979892924f4d788b59c2b8970d128c6393b1766185985647917e1f44b9865389d8d92e41d4b58c733412e30c4f9b2166638b724e2ba9b8918ee1bc3e8e317e29c30d492944ec4c95909a4bc3a9492d41635cc7d0fe2444387b12a25c20d4312f2045ac43a9628ca889798e2ee9f85497622c38c8d0e368cbf93b1872d66585aa462cd034c42362fc2c8555644899a5a8cb18e2dc2e8bb15249c335750bf975334ceaca17eb4866ad60819065a8ea19a3c8610b51164e84c91a1223347d0b516b24e8196204ea6232c5d8b15ac2093b6243349893b0e31162d94330a528b19120a316655c81a4e1dcae89ea7e50c2fc26451a066683b9122ae6594e16622ca19851962dc5d8a52766c8718b11662ec519851122d5511590459324dcb38bb14ac38818bf2364dd310b55dc939550a72c49d85aca19692644486f11a2c45487b1762e8b72e429c3d8b51622dd71059cb98916455d2626145c9712a2a289e9691592ae5745f96328629c6587b13228c2043a87ac385d92a0ea2247d1595445657134449c49d3d2365a48195713d5c43e8892ca544a28a55251f))
(br 190
(k 6 26 0x2e42fc538b3312654794bcc30ba27e5b8a32925b448ab22b25a96b14d4cc1a4710815a4534b91d25284e8b2988989332065ac638b523e5495313f5544c5451a245cb2971)
(br 139
(k 4 11 0x132a18b90c3176979611b255c4888d24e52559)
(br 141
(k 2 1 0xa929531)
(br 138
(k 6 22 0x4f416e91932364c797712e5acaa8b70f532cab92f2769f8b398e5943a827e978a92964cc9927632c9f0c749d593124dc68949)
(br 162
(k 6 23 0x18e0ba588b91032a60da2e48513e3d4990f26c4b0ab22542e49f98e27e74ae205d5648118a4c53d2ca2a49396b31252440d4d)
(br 158
(k 9 31 0xbc881ab22ca639531992e23d458d3f2a22e49b9532ae4ec5f9690a31724c44ea5e13e2e4459433442fd1f12e7a86f102146128246519ea59881a9a14e1865dcbf2a64ecab8ea17e30c134519690e42ce5dc4d9654bc751164ecbd9530de204594b3554276668b923e6385949d194554a92a20972fc8f86710e22ca995b27650c518b30de1669186698e2a4b512f16a22c9d8b315217e8f92a13f31c68a6e05cace2065f89b19a5752f302534db8a92a64ec989372ee9982cd7306559c438951362e45a95726e47d27564990c3081a4617213147c665031164ec409331862c86d1a226c30c5f94616a9184d98e1ea17e28d2f26e31c9d91f0f2714bc8ca10a5485a8b32542d52756448d750352cc91f3d49386d136ac89b9a211427e54d592144bd3b2e2b293216a3a8c51744cc344518cd2ae25c9389d16a2a4991965b829c6399f12e5dc6692747cbc8a1aba1729b98713630cab951266166c9b1e0bc8b328626ca998518a3352312a32c4b9772665a57110307913225c3f9231462745d84b9160a76a4458bb14617ca1ace58421c3daa625e9997726e7a8cb12f30c254910cb26c25527564748b708f92f2643d4a718a4cc9397216a5493b2c456549)
(k 8 33 0x18e25e31c4691f0f51a4a884cb421ea6693b1223a4254a92921322dc5f8b31a547c1a4a70e22442cda11d21661143913f2a45a8612955d36a274628ae84a9832f227c9b9431c630c47ca18911d22f21d44a9232f64c8b55743654912f535590952a22fc5a8a72f2664488e918ad0897aceba84e94912a2922ba2cc26442aa2ac8690c24cc4a94a6d43d434b422a4628d120452431d4d62427e2ce4dc71a5e2dcb593329aacaaa32c13e5f98627491a5e17e5187b28629241840b1222c998d110a17e4a8a19762a45c810e4c8b93122a44b94b14e4fd2f29212e4e96a0c329d832b62ce5985f8a932a2543baee32c18ea58bba7e21cc494934a32c3da3e1a2c782ba9f86c94a0c317e52aa22ec549492665355919750c2958936a32d6b15d3141f4518c712e53454aaa4ed0306393f292528b511f694aa94319653462ada14929416a204c08b916e30c4f9971b226c9ba9a47c992da2b29989529634527))))))))))
(br 93
(br 131
(br 101
(k 4 8 0x1ea5553521a2a49091f0b153c5c523)
(br 122
(k 7 31 0x5d25a52cb095529a4eca09990b70b24487109522e9a85898616e5a84698e2520d26194a2444d4b909548c554635675cc1746392d08b29e544cc983072334558d314613e488c32829aae220c9b8a52868b99929e554a896529a16422e52b0a3345f88711a1c44894116e26c518891721b4919b22863124d5175240bf35a5d4cc9652c22ac368750e252c9d8ba555170724dc258871464f4a48911728a84691f3442d2294cc9714d55d)
(k 9 39 0x5c8b70b11b22a44aa1a1629184d92247c6395d2521290aa6b4b299945c614b5ac648cb9981266594a0961296624aca8a66414ca90955745757904750c671172dc388a08b61522741c8490e26648f9792a2534ac854962868574c71523648d8951065184d97e27647ce913322e5c85c941252c694a24625a5291b21c152ac823d175049b9652ba31c94a2a4f44ccbf85ca9e2048d9692524f4a195d2aa22e1d2294a591711556533171574a1a76046ae20b15149d94318e3e91b2e51f2829a845c4bd9b2a257cb28a331225eae8b71334342949b5148d97d10e244b893527a0a55748d96507745c4897527a4d53b0949b22fc4397f12246c8693d26a47c1f84d2e2b588f894a6a45c28cd91225654f11725a5fcbe97131a3a4ba91b10e2449e93b1a44ed4d129504aa82ea2a21a3a85c91b06926ca096b22e4b49d52446d2105250d17214a9a91518e23c4a93d4ecb51212ca6885149d85ca1a27c770b65043a44f94a14a3388b9214a443573094a76b284191722c3a4a891527a5049487511e24240891524174918671564a4c70913441a49d0a52763449789d1c45180e5292b22744885b17296848cb113e1624bc9189117226c2e894946528469a26c85c85590218e948b11465a98627646c9096313b45c63890a96252b9894a6e50c9792314327a252252a1a4222e276aaa6a8f88d96915147cb1a1a0978d345d1f276244aa93d26aa28a782a89b1224f4909625c84f82447745c8685b24228c918c75c42c45a89b09b2243489a13315758c9b8831a63b88b2e659497943246a6845c2347d4a43a955364cd)))
(br 143
(br 122
(k 8 29 0x27a53c8bab21c44f93b2624dc3644918e344be86caa63d9570de588a329e5541c8b22b2248511571842c4a889512e22c25d9927a28c968d90a2449310ab1c428c449a219417159cd9244224d30b111a1ec698913124e821c892953508d14ab281748b95713e4dc3086f2fa6245293b0fa588910e2554638d12ca234988891a44f4b508f1672ae9a850d5745c2c4b31174b413555d4f2a652c63ae29489a88b9591121bcc29a91225f46a5352c49e86d18e574989555145c423411658a2e22e4886113d344968bf4d445c7116a294b913d0894d511)
(k 9 32 0xee1524481dcc71123e8b30655aca48bf2ae40c4a444a422b28692d29417e5288911a4e843a7a444c2830e48a6aa78ba84187728625c9b9693229a8b32c415229253d312ae50c9b98718e2228694a4b49e98566c25229e4bcbf8b523662440d754c47489ba9229e5757d28618eb994a4348892d27a6158d14f2525acc496d16a5449697d36a6549eaf232e52d171354d5a92965d49794332e5cc6382121a26aa889aad2116988a18de26a624ba92d0e2544a195756455d030a92b23484a4a92e650c8190d25abcac622ebe894874a6a4b48197e2445994a4f54518726e4f4d12e212f2d4444294b54d42d465296484378610a522c1553d17320657cb59792b25f4b69532d250c8d94b27666c9089727a07753c8b2c40d31f5712f254ccd9692922a49e86f5144ecc725a25e50c9b93b296294ab96d2fa21ab49491124845aa2e34458c4d54f2864ec8d98d0d15442cd6b2f22a2a489eaea16225c7d0895f40ee8b8a29628694b11b21c0b34d4b112e4589da4246831d111a45d41ec478b51229aa625c81114d54f09a96225c3792116aac9312e45c5451465746889515229240aaa16a29432852ac629e9d89d91a20453d2932a25ebc852a06166ae91725a029a2e5d4ac94b2e64b4a50a522c978912e228c9ea8a1d4544d159422c4845644a8e922cda881294ba87d30a4f48683e82dc8b0e25a46395758c6c8379d22ae20d6b14f24455cb322e9a8b18b1a9e4c49e8c721a2cd4510304388d8ee574a504a4f44b865224598a3122b288b88b94a5f8b2829529364389211d22443e97530a4349eb1a1170fa564a29620e248aaa27648422d3518e888888aa9625c84d44b9122ac2523b8690ca5e4950ba28c4f89a8fa0b715627c7759412a949660ca10227a6226a5f82e9222d2888b92d4cd))
(br 139
(k 8 28 0x969ea1669d9351a69b9631061034d46989d96646d4f0a513623caa82c65fd353226c8892f25891b206a184b44ed372c50d04e8b194f2c45a8a52f254c999373d425896aaa5244d84922a46c448a921a5f825a58a6e14f26e588184f5554296cb9552ae0ac6396522aac9034d426e2fd3525a869490e25c847821a4ecd92f25a48b10246d4330c4dc6cc773264cc698910d240c40cbf25a50d2f1411362e4a18a589b2c62aa9ba6a1b25f9030d26686694513a23c4189b2ae1663384591e12ac49413321dc4f899a6e274f514a16c968b7236574b10f51061eaa796311e644a49b212d05d58c3789b0da5888f1a646cb289d292224bf04b9ea17e5a91b1a62cc7108f30c5488125e94921)
(br 155
(k 9 28 0x8d8cd149165504a6a764cc4685b2d2868a0a4631cae8a8a52252b38a4a7a2764351519b344444a0a6a32c968294a919b534534948b919a52cb32463446392d0814d531086a465244ed292664c46992d26a3455914d14a4b49aa8a16a444668911722c44e8d326648c9a9ea262444c996f2f655c4f92f2b253452d2918e3d42947a8949525a851b0a2ea454d1081344588e91528a96f14622a4e8c38c39b244458a362ae46d9d11b2941f5291314bc1b298ad6262ac9411293d5351352226986888a91b4d47494d2ca564ab8c727a4bcc98d3162ae84d44d5574a44c51b3343d52d111252345331350cb5d48a9332f29184ed4111b282889492d24ccb395d29a56446d3125e11a8a89da5a32d0d5fc0f54a44a4c72962a2bb94f5fc16694a661a2ba8949a62e48685ad294b491aa626234c594ab95130a5d4aa9b21d4978a0a1a2621b259a4625214c5b1492441dd3d09a4544ec8d96229a5c8aca5a1334a47497525e34c9192d2362c45f8cd172348918b132c7a8598b9a1a4a43496b19a888235313458d)
(k 9 29 0x1291212fc40c692224b45cd3b0cd0d94c47713123c4849111b2629e85297217e26a9ea662224f4cb8d930c2525f93d07d4d4e90c31365ccbd89f18e2e43b9a255c5b84843b94a5f4b99451492ccb18549b240c688b1a6a0774d4699212a64ccb3997454aa8b194b5044ec338b1a52c38bf8c3a0666cb188f48c2e44b8a9aee55468a360d123c18555c8f4d4458471461a25657712a61c26c21c912cca288d859a426682e5570fe61ca28b32a421d310c32624b85252119c2cc4a8692ca564548d12a6a185c97e48c2e49896716228c2982c4cd1bc55d3308d2224b8d115730c30c6740d3d047ab22fc4449b04b99a23c689b21a22d4572922a43355708908191e4688da224845a97226a4e9411a21942a8751024c44d88723c5a84108f2a44a87b10622a5f85a99a3b83b945116254408a311221c818392861165494a16a3342d89f14a19a5f8669b2524688a919c2a44d4909724cca28c3a6210e3388da92146669668685484a99a2ae10e5994a2ae14a6c8891741dc3f06f2865888d87711c5949aa7a14a484989290b14d4518530c654c5b0a519c4b85c93b12a4c49492123c4ec30c9193114a6c89127a06a908ab8b6274750b31342944a53b1862366c88d972a484d9491a446c6c8b328a4545897e7481d8a504499a2948b29228c28c9d08a13654c3b8a61842944e91b21a48c94a623445a8a92dc206234525354c454898a5213674911162514cb0b10b10b13645c9b715932cb19554d43495128a12a9e969179222448bf06322226ab3889336634aa9692ea544b1a860d321d531632ce9993b2ee28a0ab96227c51945764529914d450c890e22d4cd98d0d294894a921662c51510325c4a4b73d54f)))))
(br 79
(br 184
(br 122
(k 8 29 0xb392f11640c5f9730a7932538a7a2213a69853859166b68d493f5043343dac213f29e919171a42e65f51730e6c9532d25449d89fa5a0564bf4fc719674d4af9531034b46c9452a2aa82c49f93b25e554a2951282364b49791a2a79731562d55729213d0b25046895122e5549d94917e9fa2a22a4fc9692e22a1666994626a1a612e7187d11e1c65888304b96aab89b0ab8fe59a7e12e9784594e27ea9822cbf16659c53a2e26a51a520b14fc819961a238c518b931c09a93a819692ae29c4893b1665894510a11729e5895325e5149d8b310a254d92ca2061068b9632a61ec5a89a9c659c59d230722ac5384d49755c408969664ec990ac972468459532c69484b96716a51848d3f12e55d1117913a6985c98e18e2e4d147c08d2048f8751365345192d26a638b912334507)
(br 159
(k 7 29 0x2ce514a488f8a991f13623c63a7a2464cc9a9551b25848a9212ae4b48face292a2ab229247c5fccd38cca8b1252644b48972fa574dc96d3566748b97528a4d4c7ab240c5fd1f282484b09551b2c585f90332c1293353d059a4629d112065049093526622221c4b9492e46c858a3e27a8a84b996206ab88fa2ea78a78c58c726626c6c8bf1c653ca0ace40c47d1711f55c65ac61a238d3b)
(k 9 41 0x13d1175144f49d9454d41c64b8c722a484918850ce1fc698a359c1628f915242aa859d354cc4cd4d0ea3a44089b1353345944355523e544a584d92d27a534364c3152a28719452044348fa7623e74a5e13d4bca2a825846589e9572e4599792ca574978d10fe34c3a8792664c90d29a3a4428d90d25144d5170b55045189b12a1723a43a8691c62fccd1963145493b05490290823cb919a3a46c87192e26c30d170e32a4518cb12a4686993345447c6c9170fa5bc40d570ce534408d30d948c3f96108108f48c29d1f4344d8ab8974cc2e4e91465048a8cb2c54f13b1213352914d24218a2642a26391733446a5204096a61a8214e3c935039344548919721725883348b17e30c17e4c9231622a4689466c83c89b19a4bc7719619a31c7f07d18a2c44190e47c18e9a891a5a172908c8a2a28ca0a96838658c3069a5216a1f53553c26694ada57cab886a5e1d2a684ea5a252a28459720ba8fa9223e10720647cce8bf2c2a7a6a5548b9890995e49d92108f2aa4ec8b87d23e3a8a90b926c6289ea8a3643649e8b32c24848fa5a04b53d30d232424ed4105193d30d1508b0fe55c5f8d923e10e8189e96619c4b8d3146454659622061628f8d11467189e8d31467489a91725e38c8191f25a29a4d8d3524910b9a0610330c29c8b32e0e6598cb0c328c1169e88f0f620c598cb1464382cd671fc4cd3b081a7a4b82cd0329630c4b9c61164da9e2ce698618b395d264a58b531cb085653d52453d6f16526a8f8a891f2aa534488e32924a4968c727652c618d355d11)))
(br 191
(br 122
(k 9 29 0x2ea6a4d8999722546c88f11753c26ca510720c388e314e2144fc7193a0961c62aa2991641c4392f2d429d3108752438cab89b14e21caf84719a61858861a7e38c6704d47d41cab0ab1864bc4a9a21331863447d32c26a8393728c27e45d6347c4eccf98b10e26c9f853ac657c2d88910754c4dcb915530c478b388e28cc704d5331749f93105d53cc295d04e132258952be26638c6598b4dc1c94913f444688a525e5bcbf01cd234fc6895125a5543b8471325cc538ab2924ec8b819d4f22e4f45594908e9993117e57c8f96605393a2943b8cd29a1492fcb49a732e58c9d9554453f0ce17d53d352be55c4ed1f13f4dc4488f93131c47c8aaa64b42ccab34c2c62e48b8cb1c6615592de63cd384eaae57c1b5a12a6584aa9513125f49994918e2b247c564b119716155d2326618129d3d25e54c4485fa9215645d691234c429d5115938c638a31969a8584988892d25254f25a28c4d4bf2a238c63a9a4ed03)
(br 102
(k 8 31 0x22e6b4c295114f1294cc5588324219d5725e26e7488687741c4dc94a764c46b49a92113b2524d499a2e4589493720ea588b94b5cc484ab93334c1669d94627a11286a4629e4dcb985b27658c5593310d2fc9787312926c518c712941caa9b218e26e2b26994e2fc48d4f33a38c22c9aa1a52c4dd33302704b693b0e3132c88868ba27a9086297226eb0a220b302c8ea264468b92da27a34a9e2625295129caa85d14657c6391740c38c31d0302653540ca72462cc8b831c8b8831d2aca7e19d59264518ab2a69a9891d2224615510ca2144a88d2ca314d30b5294bc8ae8894842d490afa10a2648b95f14648c9795d434132ab8b50d326a2e49194e8885190e053a7e57d591a6224b491715d604a99513b640c8b13527a554b98a34dc5944f51121a174be8a52aa2aa90ada25ea58558a72a622c4198b12f28c9b8b34a40c711633a7a14c9b88714e1dc1dca54c458cc394b27e3a4448d34ed1f)
(k 9 29 0x1364c4c71062d45888711538c5f8ab16619c69896a1a1b29189d8d347c2cc5a8fe1212469896525a14a8f9072ae1fc910832422448f8b52668ba3e53c9e91525e262949351322a4a6862ace1664dc9794d244b29330a545c47cab11f2c41fcd92ae2626389492d14a5f8699c648d3f0b332c2341664b41e51f0ee1c53116a22c6c8a911238ca51322c4b291740c4dc6990323e31d1113709197d2a238d4f40c53c53848c8b4dc598e32069f9071632061c49093729641d1f05fa069788b8991a22a4b795711740d2d0872ae20ea5a7609927647c29c734fc2fd030e948d31038d3716a9f91f1174b453d3b07f4c440c5b13611a688ba10d40c5589da0e27a5396314f22cb38a4a6e264279311372fd3305d22e2d44bc4d9322945388f07340c2398e5c82d842a6e2765a8991b22ac4a4bf0d132c8383e96231c819462ce45c3c8911d24c45995f24638c5392f12f41c10d2fc9a949266b18c511e08ca30ee10758ccb08b4442744088694a1b27489e93222eb98979462acd310d22a4fc69a7625a4448bade2ce1dc9992f2e653c8b88b2be28c698fe08d4bc59d2922e66c4288f26a34c9893f0b52ac889731c66385f94f22231c718b352c29e45c9f94e3145a8c70ee294a48a32be4ec2fd0d40c4f441cc70734cc4395f29634c8192355cc3)))
(br 177
(br 131
(k 8 20 0x908cb17e3145c86596247c4852d12f13b2c430d414342e490915234196518b11593354508713628c5c952132a583a5414f42742d4a592d1522fd415242d4564a09491a44843108e2ae3b8bf29647c718a31b23d4a504595719a9091f276515290b906190661d330ce11d1717296a5a5052718a2464695d2a625a4594f0a747ca58b50991468a893aae4f411a2d54148428a869215346dcaba2e25e948b60b505b30c5045aa46b3891854a5ab0896aaa2a2af823a920c34a53d12f34448d5d13d54c4bd170b52aa54c518cd29290848d7347c49c5c93d52c314524c311628c5489b11f2e407d7338cc7)
(br 143
(k 9 28 0x2ae1a624263898b0e1dc28d2714e554a889fa8a1ec9e86c9732a21f4a492755c29c8d1572d436872554a5953276364d895d33a6244a90d2641529e8b1312514a894b0fa2349d9492422945d08b45c49cd15641671ea55cd30390c75742e9672762a4468b94f55913154461d4b10d28c6891724253d2f12f64c2ba2c53d2422f2529172da27aaa95129e434a497d5ac4f429c52a0655ca58d131253c9f97d48c2a29e967312162a2898afa2ae9084fd5926293838cc29552ca364ab93d24e1ec518a91565155931c2c51729e344469021a622ca899330e55c638a30b91224c8d115638c34c639ea22e4085c93111262a5a1b211e6989e99a5ac31ca31214bc3b8639ea14654853ca50733351717318e29c4c8f516aab8669171122fc968b113a2a4a89212964fc458669464ec9898f2465244795615693a520ea3d45a8a29872e6b39230a333429293906206398419af1123a46c94a16a538938b52ac264448e91b2244a29231525cc1b87b1569787718b34c20697a2e12740d5711a24e0832640e4bf13d1742aa8b956484a48a540cb90b9a2e2544c8b511e5acaa93d30e1ec558538ab334358b90cd20c938238938ce518870ab1dc5742d6c399711e2d53d17254c8b8c397353d032c41a62ac6710e55ce306c8cd1161c4ab13208129ca529221c5492717238cc74d415549d3518e2e42acce9161467185aa9618e24e41a421dc31d5712708b31ca70ab2d69f8668991ea69840845ad6276c498a88849d3529e1a25f8ac9624a4cb)
(br 113
(k 7 19 0x908c30a914529d2d2aa4d43b848a6227e254505212a6a489e97211659cf519628c5ccb395526a20c558cb35e4f4699574ec484ab9531964ec8721a2c44689929e5349a9031ea9f9931314a43d96b19628d9710d25a3d4659571a622ca595361c0a52c4cd1ea2444d87a9724b4658c524222c619492968884c47a91628d15)
(br 167
(k 8 30 0x4d4a51294c440c24681957103524cd92110e0252758530c3d83e916538619b2186518529292a423c458c31465a8918c5252344cb0419321523392f12a614b0a06525270f663c3b9331a612f295212a259c524a322a24e2649498f2661f45c9b21b2be89a9965f823cb5146888988b2a4e4bc2388722232c6193624e8b8bc94115228ca995d28a4a4889620c32ca1329a9412fc8a84ea465cc398b52924441b26a5272e650449ca532e47841ace1dc49d170a755c116938f64cc22cab897a4e4d8d395725e45cd308314a51a1a0339a729c22c7b40c22c9390a26c20d3126634e3984c45c99d0f626cc097e438538ee59c0ce4fc9994eab8908992f24cc989a62ca948869d228c09b49d313648b99a24e13149c9e916444cf91525257c5ad2325e22e6195108b59c33445a661163d84f4b397d11a2048892349c418852a230ccb0bf11c132224408cb2922545aa4e30ca31171dc4a49f92334cf5)
(k 9 32 0x30c2c5593365949936e156d397d40c3d8e92f64cc3a50d49ca894512752c52852a925349499f31e34c0c62fc8b1a60c323c8a90d19a05863a464cc27a638bf0c35545a853a6634430c8f1721a61ccf51b21ac364a31d21353d5314bc9d89684b52f18c3644f4b79ea4a4be8a527e5f88690a25a39886a22484295532964ec27a51a920c64bcc70a50be9b24a4ac8b518a3388b31e52c23d4925a48c638e78e64cc23da34c4364e901a4732ac4292126662c868a918e3a55749d670b504c86928a3a56713d34c4fc4499a11ed1847a623d4a70a614e8187b2d628c2390605f29c23c29d352d228a988270360dd7308343420c8715214e908d11d23649d87b29614c3590314662daf0b985294626a4f5a712a938ceaa61b2c381f4a302c344830c311c4385316764c3d98f1a65ac2ae26a64c61a4eb391108b434988abb4e1ecb585320653830d2731c9db2e1152665f8998e61ac3d9871dc27a818d32665255f10d0d324e30c6c92915752419c8f34614e7486b2a64eca588b59c818c72d68b807513d31c5f8170c620c1a8e959d2f12f45ca72da584989490ba1c4b588f0f614c9b05186744492207528cf510a4a49095640c438489030ba2145197e102629110a70a3554b108d2a419c619d293859d352821e4af9573162c454a1a26ccb)))))
(br 136
(k 7 23 0x2ac718b312728c5a4812f21352e50d2b24846989aa06172a48c704ca4e47c9a9b20892449509ba4e6282e8f526a5653d13721ab682c5351b25d4524b318e40c8693d242264aca821ea4d53b15757414d2649693b2743d4b922a38ca58910ba13a9e8c530c30c4ed0315631c40ca71463d4264b31274d49b96a1224dc538c318e38c9b)
(br 88
(k 8 24 0x9384d49fab215628d272da24e9ba3e62c28d6111f4ec9989a8951a64ccab9611353350d086a6aa6822d3541c1a68faa226aa084cc6725a434cb0950774d4434d91025a4be89aa8232ca892126c1b2939d21270b65649da3e1a49989b29a504598cb0991dc96a7a10d5646297d5145193d27e939331224bcae89991224e8f8690f2096b08d91025e40bf4cc4b9932de364b48a34d4a0ab224e4f4b488116a5e4ac95d63c49d7d0a0a4ea994509fab2969513d41b2ac97d25e52c49cac85d4cc908b92a234d15)
(k 9 31 0x1034f5270aa254c498322e34cba93f1d20b527aaca5e2769b96d28a2064fc97a6209b2a47490d1a64fd4d05522a2a5210a91f4a8830ca716a2ac4889b1d4668669121a26c8b287904a6d4d0849c914f43687d02c9860f2504138a590217c45851276186558b549c49cb32741024885925422c9b0530b5204cd2a219a13a4fc6c95118e26c815a4334409120c32044d9570f29084a9d21c654a6a2621d4274790d22fca893d2f25a42fc429b22b28f88919a534f50d11861312745491716a408f518a514450548755643b9570aa1f4188391ea254a48891d234ca884499a2e8b909f9361465985144fd3d262225272141fc7709519a8183a84e8450963653517359c5654516a262428a68d211274851a6e096b291531e1dcbf04296d1d259c8a93b49c4ed3711e206598772ae2e89d9c622a504ab94d26a1dd070598b795f2824dc28d6727e5f98522a27a4098f16a2d2ba97949ca29590b596f49cb998330a5d4a29570e65344089b1c65e4ac8c31729795d3d43329e89a9a24ec4c4f52f22e48a8bca9a55c1ea53c2fd312769385190213b49c7929a55c9b93a41cae804a1a2b29fa6617e6989994b0bf27eac8c714f49c9b8b31152141eaacad634c19aa0a06514bca2e0962743a8b5a7a1315acb98bdace574595811275a4838d332617e97a6a2ba6389f9722d2869452965e4aba3e1724bcb799329666cc19952be684b298b2762149996d28a26d5126418929a2acd086949cca96d2764e9651b20f519647c4294d10e15445ca497e4e82fc4c90349c3b8e328a4c49e8852443489b11f3643650d09925429cc70992ad5911210e45cb90d10b9274998bf27a11434949604214a92f2083a7a34ca6839564a48ba5441e5612423152d))))))
(br 170
(br 58
(br 88
(k 8 27 0x3344b89d11e2c8894851f04493649d3b1964f432c95066a424446909f8691024587731255c9395d1220a6448ab3d422c8892d5e419a25c5187312249c1a6488cd23622e8f92d09645a6a5443d493a2a5e49e91126432ce903d474a0e5744e9430f51642d8408f24845aa2e1a47192727a1bcb597d1966184d9b24b43e9b219c9786c8ee45c3a43396b16e2649d0d91fc888ac91128c5a8459a64dc624890f20d22c84b55918c6595724247c14cc58a690e3a4ab84aa2a4852702dd272a25048b8270ba47c8b0b412e25a61ab232a6c86193270449d910c35e4449350a70d24384d45316e5048887712a47c438e31560fc3385d3821644488214e698564590f22647191f112518da1b230c308d32ae45c5395d2e253c5a8455271645642928209b11623ca18a726e535592ae32ca09d25449082c8f2408b088f8d314eac89da824845657909b364484693350d)
(k 9 34 0xa71a223cb895d2a61f4698971364348d8c71562446691716a21a1f43b893a621274c4cd10d2dc5049511726c3355709b31d272ce55c488b50ee4c48393727e4bcd994d0d25aca995d2e24ec8a8b71369e89e94327634cbc89d0da52cb887d18e8f88b8bf27a7a830c564204ab18e818f549ca89710954545b9172360fa869a215940d2d264908618cb26231c5589b122254688f5524654117594cd11e30c8695113a32c9896a1125b8951a24b47a8611361462dc7a81c92e55c6984d0aa22c668f20a31865c44a92d29c3b93b1ea484988b52442d4389311865644d8a331c5586186653d11f45c2f97e55c2ac7d0da276868368c31221cc559312ae5392d1171171dc448813d420c7a845c772249e95125a2749896e17e46c9b15702f2fcac92a11f09e6684da2e1e45b8771a64b46198e1ea49c9d91f12a6893218618624e6895723e34c7a9170a25c44593b16e3c8b50f554463889156a4a6a0a713a20c4793745ca891b17e4f48a8872924849884c92a244659d226205f9563d47491f49c2fd4f0ae50c4b8811121dcab8870bf46d35171206c789aa5a09526630ca190d2a255c3086f3064b48d9912ea558e910e1f44b88511265840a2a18626a4a8871964556b04b4952acc709d89dab28695d2923447a9151a621cb73642929098a0a34341e421cb52f2264434d92923148194118e9394327a3d511))
(br 72
(k 9 36 0xa909d18617c4d4b3196184268e313d2a44d9072fa2ca42a4e2b2332524688614d53112f27a6284e9ea334a2854a2a1964d58909393a46c30c7a85512a688f20f526e688a925e41ca28ab3644548fae21032cc558b523e514628cd45c748598c683929a2064ea62014ab8150818ce1e44586645a88b16649d5929655d1f08127440d531d29e8d905f8b514127a2e42e8b52cd273d43d46d11f5e43d4abae2152ae82a459826a625e4b51b28d85c87aae26247485aa0e8b856436a4e4d449c9d18646c8b9a20baa28548a0aca8a93206d564548c325e1662152725e1fc5489b0fa644c09a92f2688ab22e5c49d822e0ba93ab24293b0de5c8c31161846c89d0b94d4990851448d89b88b9eaa4854a8a1544a8c54b4b084d55931a4f4558c514352454a42025d9547c9b97219c749892ae1344494d1022d46597d12d166938cd1332a44f53b1b21027a95d07b1ea5849e8698fa4ec4389718629ca193713b2a445c470771cc338a316a02cd892e6458a308b58c5a87747cb08a925e4dc47c9ba5aac89d91216a47c599320ee74849c8fab23a4969611123d48d893b122363b9960992cc5851b3653513d2664dc9797315255c9d84b49eab23a54d2fa62893832ca726645c90877564b892a1724f47a9272faa280869a8c332cae8971a64fcb991b29a5f44585525e2648b9431173d4668951b25149da8205d3a5152c42a49693111718f1c640ca916445d890a95745acd10d129a408618b1364448ac9d25242b28f9314844548192117e224b29171d247d7d1a416430cc527a26c558791ea2d421cb90c3174ae84d4b92864dcae871a4e4ec7a94d102564b113d1a42e4ac93209925e4ece08b52ba2549a9574f50309b36511)
(k 9 26 0x32c9789e1acb514e1a4698b7146121504870ba3349686692a0b499a3d4b528a29c2e92d18a45c890cd2ac2249b09d19a748618551d221c4d8b719a3c8599b20793d41ea9396a1665f89a9b2544998aca5a1ea9795d0871ea6882cc989ea3e86c98605fa6a4e8a704a34c5aa2e16a4b4b296d2b2869450174b912e534595171b26155918651449c4521a4287a93d1b22d43d55921aa082ce8b95324eac88721a3446c8390fa4c43785d45425c5344b90d24e428b52dc49c8b91526c40c14e434a596d1b234d5947ccd0aba3e4f4b894122a4b4818d122e2cc5a85d10e4a9322e44b8459ea17d1725e5049e9271b228c47c1fc4d43ba2e7a93a22a3484b91201c8ab14e7a96628c7d0a321c628164f52d44d55d08b1862cd2104ea2e4d88f99a08b9ea2c8cb23e62422889135364a286ca5a1ea9e89b121334224c50d93a48104b9151a69d82e5272744c85653522a6c84096a2766685c8611021646985d1320943498108a574bea3e224515790bf2e2a889aa822f290861a5a8689d8cb23e2643f87d1a62d4132939b24a96227630c5653d23e2cca095d16225e9a9572da0bf40c8fa9e12e34c870978c34d45f93f0b32c4ba9792b252c4d52d10d21429c8b0c3524a0a4e2922e4f522a20662860c9711f27422d3d206574a08d30f25e449cc511f52430d430b92ad210968f52925046288b132939461122647a84093a4f49b05a94949c8f8792541728f92d2ba5048a89536511)))
(br 155
(k 0 0 0x0)
(br 177
(br 99
(k 0 0 0x0)
(br 65
(br 129
(k 8 20 0xb95e42f28f96a32c19c448d957419da306722c4b44c9a223ea19565aca788704396a3644c85a93a16a5c8d1045a4e5584e8b9314314d323d3d29a54cb582fa5e5446293b14a2a65c94b28623eab95b1a653c43b0e1793d41dcd90912ce56ca493b0f25c8b524234c93a2e12a2ac4e85293d2444c96515933426a8ba8619a3a89ea9a17349c6c95b27e45d4111f1dc282588990721a4be86f2b2294338cb16a1729e9ea0a53d5491352c250c4d4870d9534ae9492a24b4698968ee50447d454341e419c992fa5342c88b1a2364504689532964fc3797f28632cae95626a5c9214c4bf08509916223c458692e4318588ce1455749889090a10e5f94a3443784890214d21a5291724649c3793d0ea628a18d3444294478b12ac164438f51622e4b50a50c51a4bc87908a1d44693117e2645a88897221ccd0671eca7)
(br 105
(k 7 23 0x28c4488508b2e4a28d9276524ab9310b92348b89d0b12fc9489d90e21a6184591e21a274810c303f47c990448d223c25a8683c92d242349871294ec8b14913b22cd910d2e43153112921a428538a30ce4ec4389e0a7435111c62fca50b722e2148687d13a3141dcbf2544d44a94d0c35242f95b29e5044793d0c320e9097d1c628c9d84589517e2e44c94110a6689a8c54c447d112442dcf5)
(br 81
(k 8 33 0x34e09e874a6a8f8408b63384b0e609ca09332de21a6c87d08e2146592d59cbd95313629e38c748812b216a2794d2825c4c595b266242a192308e66ace5eca989b10a32c96b0e29a29e8f94b0e34ec999411214f47488f9214c46c8139969385890d1022ac5f9431b416e5048116a43816a2794359c5594f2624f45f8b74bc0753348b1272044c94e1363644a95d121334484b516e838204a508b3141029390d2d46c8590daa480d4b119611c4689910e29c628812440f25f9ea09526c41c9129232c5a89392f20e7a8ab09b234d1)
(k 9 25 0x9a92a6542c8e30fa3d44785893a63c4686d1b2242434ab0f212d30ca710a0ab2d4448a71866688f9310d13d42545920e2742ac6d19a21c364bf0f22246282c48130c7488d0d129c29c992442ac3d4491a22243c8589b20cc8385594e3345f8c614e8b8908b52943444d4b108107d30cb510a3d42c47192a2626c865aa645c2c47a90726245c689361212045a94a1022d4528851221224a98a242164888d91622945a972132344b702949116a4090d08127a16a8393114e4e8979ea1964346d09b186244c507713a5c83b8a516a42853907334334b711e21a524a19310a64f4428d91ea2245b8cd1322c8558b50c3274909a22763d424e26d6720e6588d18a3345292a998e611123e4c5212a61594846193b13b2d5071072543a4d90338a753d350e903d4ab0ba948a5b7a69c4484e1ad351295143d46d14ea192d2a6096ab29994d0d94a42654116a8389aa9e1622d50d0b917e29883a422b253c5a9212868f88390d2fe47d3b45c30c41cb934403ec38672dc52c2d42345912a4d4448e948441d0d3344f49d84344f52129e5156747cb5866b4e63c50c9b0b5524b284aa5a34416a908a708d2e4688bf132488a490d13a4ecc31ea18648c8f8b912a6c8ac85b8b12964b53518a12a868b529a524a091502954b50ca29891565e46289b4a416e5f9d21452925fa6623e9085ba768ba7e11a29e2fc8f08f2945c8a70b547c2556b16b61c4d8ad987122485070b51622fc5c8d217e162478689ea1624d88122e2989083397e59c9d9110a6434428a723e274ab1212dc2d667521222594445a71ea41ccd49c8b))))
(br 129
(k 8 25 0xcc9312fa1962652318953cda96d2c246c2a57111a2b2b28408205272d4668c30b559cb095b11a4fc52a824ec2b262a422b24854928a05487514a5f84794e9395304c959316938891b2c38870f62ac24e9e9832fe65843ade24e9fa6a075314a0945292294a69354b419949c99127364449491727a85cc29d5b5349d9451355249faee0cc9492f25cd2731e4d4aca7a294564b38b90fa3146992334a5c490a5e4fca2aae2424c45292f132a184d57724e59cc39951a2264bc86283399a132588539721725a89ea4e21c2fd6b0b132c214d156414e7a87a91e21c4d4671965257147c14eb28c50ba1c43e8890f622c4782894353c4a8b527632ca48a524e8884085894b352524549832b29a9791a65845a8c518648517)
(k 9 31 0x4c49e9114843687d0734d45c89f97e17e4c89a8bf25e4cc4f0671bcb58479863d43da4e23e2942f93313d49cc996b11f53c364f5115242a191611e0659569394329e2945f92a23815626a13c67246b392d0f60dd2755c26a3994f18611e5cd331ea4bc3d9571963b8908cb17e55d1b06192722d07041ca522c5f8b11322acd30589354f4a784a9d2116a187710a24e838909c60ab4d4718694c42a48d0cd26a888589a626a3a45f8e320e52852a8a2e44c4c31ea264a7071a6248426a5484d53d50488a4e5144f49aa9e19616a47cab22250d570b51dc7a8ad85a8d2618294b541c314d30a92e4294bf5240f532d270ab46c69aa618a18a908909624442b69393f2629d89099a50c29cf51861862c5070b1222184538850f61744c9492e49b03c84c97e20e5892f24e31466a6656c41ca48bf1860e49d92f52c0b93d53355c3d54f1354fc8d89a89aa86748839494842e4a49a627e2963989a92d34c2e5650a55245a94312f2fd1f45c11e16a6587b2542786594e5144c85f91614e668b90b130ca990e0329324b4a482727623e5882d94a3d41e49d0c69a95f22233462822cb12222fc49ccb25a4ed2111f14e32c4a90226a238315212e24c4448cb04e4389695930c31461a0e12a2a49e8f54bca30ab23e23e1964c49e91f49c2fca74d497822c9953c1d4690ee21c839170694ec4683b8a30fa50c9f92f2764b442893aca1a48b8baa0e22c2a84c9562925f89a8753641a46ca2a6189383593d23e4082eab22ca4496a11a454a91350993d430c651c61545a9152e4d1))))
(k 9 39 0xc511a28ca188da7a10a5945a91708b28a2f86f2ce29c4396513225c9e881b3a2062ea9e27e5a8a2a76364b78ada5a52c9996111711e74a6a26aa68969a212d264588d30ba54c9ea0e26a548c509ea6a10323ea78bea765e4b12da1945aa4227a594a6a365c8838d21b23a47509aa7a5cc7195b27e2cc6894320453c4d50745434417256468a9e1969a8aca765dc83a7a0ee3a49f94b2f28b8ac9b20b2932a690a2426288b96510a4fd2d0c52cab6826696a0ea28598d1454be89d88b12e22a4c9c66188393d1072869da822363644a8a90d92e4348c50b94bc8f84d8c32746993f29a5b49694552459412f594cb97b40c59d3f32a26cba9591021a4b687922a3149a8752ba1729d859a929e95709e9328f8951b288890891891935564ba98129646cb693b2ee08d564b312e4853d2ae41c4d51703ba6a7484ca8a364a099a08ba9e52c43a6a27e9e80ea9696257421a3e28609c3589b0ee4ec50d0714323c2fd7d2f248c2648713503f4fca188f2f65d4a593b20e8f83b8a185d11e81a7a2065a8a722c48c6888d0f61cca68830b389a80ea464593b2cc418cd11f38c9914b2ac5382aca59674d51720e32c5a8ce28647c6ca5e14b14b50ca986f14340c9789b45c4390716a1729e8fe2861568f92e1661628f8d920e254a312314f40caf9791365dc4b9072764bd6f04a96613f48cb11036a41f4a71c632cbc8a1956534838b555c0b92fc96a6a504264b31b269848c96b32364690bf52426a59a220d153c889072ae45ca4897454f5))))))))
(br 139
(br 129
(br 136
(k 7 17 0x17f0b14fcad93b12a43c14ab2a722b2ae8ada929c902ac89527e5dcc097f29e5c46b95d17652c9da862de2f25bd2733414aac8ac9ae2ca524b527e0f66284f8cd2545744a9622b2968b39572fe32aada769984b4c094e2caa19570cd4cc3355d0a748c9f8b3a7211e9d8538ee19a2d4d715952d47)
(br 88
(br 46
(br 184
(k 9 28 0x49429a548cd5b49a92141ccc84f8a6296c18ab09e4582a48f0f26288c8f65842acb90821563b897083a8a5f85f9a6041c8b5149689126a074ad94a1649091932613eac87547c2fc294908a947ca395b2b24ec23e5c89c8fa382bb83731663c2e5351471642e52141c2944888399abc8c389721e1ac49563584bb1211073350106c9190f22642291f18a25c2454522c5c84595658420c4b88b1b4244bf09120454a86272484276b28cd0aa46ca29792869293325a65cb9881052a32ac853d254d42a5010915845f96621e2cc0b2b193b27e59cb09452865b4dc9790d24894d1024044fd1916a246ac85d54325e4d492a4216d3624bc3a94d28a584928812b64893b2de5652d1631164ec4c8a508648c48d6512e1143398729a5b4ba95925e6c896925242624bc8b19221d450cd92ecf506b14729620e0e69194b2448f031a0e46ca797e1328087b13923258cab1352e4464b309119a294409454944d4669ea13b4650f01c956244459010b25d86984594a6281e48d88b2e64792e6184ec359061fc9294312e2ac7a820d1f09f41c87a320d65c88395b28622c9913910651c8c96128614c8791a0f229e908f52364bc2b89905e2e49108d1162320ee4f8fa1061785287646c25c6b0791724884891908a294f518c2ec41cab2a4af)
(k 9 28 0x5845994b2ea60c152b0a0251c51d4321e9a9b91b25b4382a39ad31650c5990146497883a6605928e2a444ad28f89a880a8641cb689a95229a598b925a1127a91f4844d4b09334e45cca2a023d483b2259ca78c50b2202ca88124223ed289c96f2664854d15e6342bd750f551c10150c9ca42b68838a28af47ca3a5a18f2422d547202314a69753625151913923287887a5e28e43cba8b52424d42c96110f49ca904ca5a4d56356414746412a57a5aac8ac8e628e1f45998628e5356133612a4857f12d58c5c969052a9a115451593345350f272bc8b1921392166b49af23e2eea193929643d25053c5994a34d190a94942c8bb08c92d49cbf0ee20c5c893a7230c838a595b28e5145c94327224a839912b29a82e53535a4951f14323e314af0ada6a26ab09690d25344d4b925a25a51c5ca32cc892853d1916341c6292521e618a90e647c4490220e5cccd05cca1ad252c8394f2c22b2878359221325650128e9a96d2f2534495193d565))
(br 51
(br 131
(k 8 30 0x832765d95e65c3487905614c69a460cc5486f13b2ac3994b0af46c4ec5904194a358378f61564c82b92306b34c8b08e0af28647c6ca8a538132b1a8a4ec3d8ab24424a558289164f8549011452444e91b23c11e5298a03648b2948d87b0fe2ac578791322444fae224660c9994b25e11e9a8791142953b1352764e8a795916409c538ab1b46289a97113b2945152518a34c3907b2b29097214e0c52bc47a763a8ac8bb1775148c96d27608a695650a51ccbc8b8ac6404cd0910834ec9093529e50c3f82722c3b97603c2ec9f0bb286b584586e1061c84188f18c3c8a794e0cd58d732ee12227c7309f0fe238a395e0ac9161ac539572d21e46691e0e43fa962963d84e84a95e246348272ac23c318d90aa3786c889204f508b08d0992ac910ab12222cd302726a0e47a86d2e4204c51731e45cc58cd32bc2ac3688e2b2156919762e62ac9d0b908129c57863294c3)
(br 143
(k 8 22 0x2e627d631064e56919129ea28578f5404dd8b4a5e05230eaea429a82accd29e4fc7a9235d43349093328aca96d2f252cb391914f1ea96829e9c972202a282bd454642ec752e615648c97963334334484b18791322743d9432d65c8af4d42026696b176298918cd06e202a794325e2ac99897a9659c58c96a8a7aab213958c5489128a4852509c9161a420c234f5494a5822ca587b53cb18231253d4b92022d23d5210f54b414a0e67a85ca9e45ab213e364549571a61b85c8322459729a8c50112949115d2664fc96a3229e4bcb588c9565783491925a1e49c8d31d571)
(k 9 33 0x812320f5244a197313b25ccd84e93b2945c9330973645b4ab22c2448f21e124f50d22945c87a82f18c208531121e44eca188c9566c82281c8764b89d8b6418489471566689188b30c04e8c3244b691e2344a87d09e5048b023c8b12a30d191721e42088929428e2449a9870a64599a29e2390f1eaad81c8d95ac1222028c8792722248f0ab3346190f28ea588086c9228d8b984192e2ac6b1191b44ec5585b0d62744687325a494a905b11a1e42386319a3644e8971dc58c4c8f60e6254d30224a50a508d431025bc99852a021d43683a8aa14729453cf50d62247d1230dc4ec4792306ead97708b30c30c7708b3345497612362c5d891a9611c3c93e1915c413e4d409d652e46c8a9494335590b2ae24b51917130c93892a1e2e214a92a8a06ca7e49d190995654d0771353d452a8221e52ccd97f1765045598d2f246c4d52550c494ad84894a12a5d94129a20d211190b9a32b2a720a21b43e91b0f62c29a8d31762324a8450f52ac4f8991610f254a0212a1e42ec878a52027a8de03ca9e27ca0935092334a521e58c2c8528ee5cc494d4887a32404f51652e643c7aa4e0f2404c320452c9d9612fe56ccc93f29a514a08b8a5a4d5332cc114115672bc22414a458c34644654b08b1cc30c7909f121464cd06195929a4cca3ab66c83b14d2ce4e4b189529e1b4a09652e24d54503c92e30cb913502da8a8c9a60c5244b195914a0f2698cd12a1bcb30b2a4a24ab89792b24cc4650f28e28e1c86f066a182e5391195c4a389526a58cab05987d12a204910d627c9f92f24e59c99845a8e24e8c848a1e0ec1ac790791163984792e12e618929567a86684594a4d4244f51665a4978990b2ad68c9430f2175464b08530a522c6b09130c4e4d30a525d0108d2a453c6289725a22c3a8a91ec56caf0a0a4a2545287528651cb68b946ca7)))
(br 61
(k 9 27 0xbb09a408a92425149c8390da1544a8730fa2e45785651924a514a084956550c27c95272598b28af11e3354708c8c78a95943c91e5649796b1662329680a9474849ca9e163494a796b09f5a4b090125e1714b55926650c2751927218a1bc66a42255070970c3204d69390de2a40e4af11653856cb314524a40892ae61255c49093915d404495730e42449c9015943d54705da325c4909390f5404a390750c4a91a2b24cc494af2ca2e4808b2a728facaa1a3e52c418c324e4ec5a8b885d9633d54f0625632e4b4a4a23e29e29636525244ce8956a461c7a88314c44823cb8a9edb8a708b0152b65da0e11f1ea41c4a82a4f85ad1f28629c418b512a22458caf24e9c822d074cc624495715bc2e60e4f520e3343c92718652d4719314323e5788f12a15e44975036892d487915249c6a54b11680812ad89632867a8790fa49c2eccd1bc286ac8aca9e47c938bb31251cb49251122a4810f516630c3b86f43d350479ea11630c9296924e2747d19a104b0893a721b44e4951d45e40ac6f1522741ea9a9412724b5630f21ea1bcb307a8de93880a5e2da4048c8c52046bc8c9861d54d)
(br 71
(k 9 28 0x19a2d4549455c4a191f13923e22483a6a204b181b8de0cd1643aa8e27c2746689528a2a44086f14c06e668d625c30e4891b25a1662388d0772745489505525aa298b12e2fcbb12507f53c8c8b607241858ccd18c20e9d8b323e2545487f12e204ab123079534a087d26a2cc9c8531632e44f8bf236938a084892111957497965112504464b3334335452722545489ca6a26a418971212ed010918ee16f27e9194b0590772e444a6a11680896b1e246a3a9e16f48d9b14b1e42453f16a55ca0a4616aac9470351fc22c6912e184a18570dc41853c8308e0763b85712e1642708314d2444b90206ebd83485b2ac2acb789f10206e4593f0f23584189f9630fe458452f61ac1c8c61572ac6f04f96658c3590106e1024b85da0e2ac2ed4305d8fa418839892ca2045850128e50c91045b12565414ec504a792f31a4849692528e29e9a94d49cf50971522743f84193b12e4e446a9e1bc2a8611121dc5f80323e60c91837166272224ac84589f14f2ca4b57127218ca6a322fc112b1a3e25c979220a1a7652c8b2ae2725391f19a2fc4b8ea18722c1fd2341c4ec50453d6d24614448c911ea2768384b94e0c68f91619a59a02152364938b946ca509182451f1ea5cca195b2669f8a091f272515011276dc5f82c92e4585b08b27cab82952320c24e5987219a48c6f2f609a88322c971271165987720e1ac99a761162e4938a09234051b1cc1dc3f84e5352024584712e29e4088390148ccd8adaf60770d62743b1169d8405230d94951b08b0fe2764ba8e1165584b4978ee22c4e87f0a62c6358472ec1e4204611251647a96611a2ac2ac9729cc3)
(k 8 19 0x878392ac4b55b24e1645146d296a389f08b0ea2bc4fad62a4224b524a1063992520e5594b0ab50c5480cc09c913d4a08cd22c47d4f0af56c29e5fb062b6938ad8878fa61a6a2c63d4950ad9ea1525587d1272bc3684599a16c298559a61e46f08315e16c6989710722c4fa7609d11f2e41f4a592d3221e4911861ea50d014d48c86f12a598bc9011122e44a92d28e8d85a85a83caae0e64e8a70a67a85599a2d65783f89116a2bca588b30c9d91b03589f1f41b4c31452545c83b12220c2ae3596f0f2254578a929e5391b41d23)))))
(br 82
(br 154
(k 8 25 0x2b6549212965244493b3165bd250a917249c448d643c4953906b1565bc93ae64cc3c8a48d72b64ed4314f4bc35cad9210ba1c4b7971322ac8a493925424418c9d12e2044f93b08922cbf8ab18e1125d97118b16550cb93d427cd09252465044c88f30653c548710611742a4bf09d4cc9c8952cc17111e7a93929ea58890a631c3c93314919c5d92f2ea264d90c3282525471572b650c9084cab224e5a863a9613253852cb525e4784c9861ae2ac5d9b220e4ec1f4c31e43643387aa9623c4a8a92726d4c08ad965264b305f0864fc23d4f2fd010a488931e928711321b26b92128e4cc3c9712b21d4cd08911a2b62ca7a8d65dc17ed69770bf484b297617e6985c8d316a594578bb22c0a2448d92b21e4a39213342ee1ac572645144591e2424e4a39632b22ea4686c99a5585ad4318558c4e97305d53c3a925163334244f54bd1f)
(br 178
(k 9 27 0x4645c4c741c5a8b32d6cf8a3b0a03ee59b506b3645c4a9ae646c4ed2529e034a92359ea24a34c4647930c1e4a2aae132a08a1945266504b4aba0c31762bc5ca0e1ea2bd430a1ace628a192531c5249f0a2ac68f94f4bc2d65ecbba8623c4f87720e2eca791b6642ba58d2f2b659c4f8b330251ca791f29a5143c91911935c5342652d1b253ca2ae240448c97947504810524aeac647c9396723235d25062292bf99917651ca6819c5d8af23656c5993f23e35c6b404a7891ae21e44bd2d14125a50cbca8aba83c91f27e5249994324a4bc8094124e54813e6290f282094a902da5e1e5491493d413280b322ec4bc3130a0f2ae85da72ac89c9190f22744294109f09f2743c8a08c6a483592e2824647706b0ea50c9f94124a53cd325a07547c8c93325e495710772ac1142e9760b930c494b346c11e5992d17625c53d012a4bf125092877504d918a2fc365850e214e4c892912292ae8282599b22244c92f5dc2cd6d12f53448ccba761632051f199564839452661e4cd)
(br 172
(k 9 34 0x52c9dada4bc29c2087d0620a45f85505d8ba5d47a89d05d1e4391160f220c458bb166488950792041e42510710723cc50a91721e4854b452c47c6b93b2742484eb1a49d7d0c31024c85d92f13e1ea3888fb0a29ec588f033a3e6284eb4234852d2f266ae84bd631ae5a4a3a8625e4b45249d02e93b485750d750c174911795745e4bb33a264c898554c50c978655794b54d0a485d0623c9a90a66647ab4a50c4e8651562ecba8baa9e2fc628774845e58d0fa2d45f5950f567414e3c85210a40899aba23e1a48f091104276a48815345c4990e23a88f99523422c22c79045a666696f09f4ec4b8a59260b65f89509f51c47c7311f34c47cbc9232debf825ca3922ad8b58bca3e4eca192716656c698d62b6276a392d2fe5ec5f94b0bf35c939860c351cab09093e29ca48811662e4458ab2b6314489061ae50c8f9232ec6c48d46454c4bd1f0e256c1a60c5072ba35d79119254464bf176094a1a8a0d48e24bcf532a50c549455042a433a1e29e18a52c5d89935a5c44683147c5c92116d275391432762da1874ed9525e58cad91f29225ebc8bca861560d297aea28e2cd2348450cb50b514d2053f093b0aa284a8fa23e148b690a0d24c8409995045b5394045249396d2666a4c89792b647c5c94d29e174c295d147202524951521e4d9)
(k 9 36 0x464a38bb48435879332604d095d31a64435d530b32acb596323614e9189916f4b458ca7b0a5e46c94527e16d1a14e51928a5a4ba8d32c646c9f92d25ea58b7a4e2da53d7311924e4055b08394f08f4644ed5b14749c97a425c4bca9228e2425a4c09910f256ca48d90d749cb19752ba2044c8d328a9d93f2e6634bc91b1494bccd12d0bb4e4bf17110251c9193b12d52cf514912135c176908d7276b397314753c3e85a8c723c494a48a49ea5e4a7a9614e66892a5e0cd124b317e29e2a44485492541c53d490f551c9d82a50725466835a46ad84956312535c990c32922ecd91074e448c52d5b29e246668d70598cd52497a4e20ea289f91b2fc9ca02a081eaa38bb2e629c5998d17e2a54129e2643c97f19a28e41cd71723648c8a3a7643c5246c94b5c4978558b49ea54c5a9991b20bea4ea094b524b68d72ae2ecb88a099a1ea9d88d0f23148c9a54049f83d541232ae945272a18bc8a4a722769688d15630cc19671a91b2574be8993d43649513b4bc5c84aa8a4fc9391919a9991f))))
(br 154
(br 58
(k 8 31 0xb19ae0809865a93a8396a53c8f8530c650c3e9161eabd861ab613a398494c31fcbf05f96a4991b0f634c5ac3d9431061acba92e20e0e22866c84128e1444096112e124a49ea5587a9392ec41d3b05f8912d45588149c2d4c710723e5784c91a14f2b650c8f8f517631cd087311a2ac20caf122ac9892d29085791213a3c81ae5d87308249ca48b219c3d8811222ac2acd925411e46c9387710622c5793a2345587d2862545f91f202224358c710235ca705faca2927a87a93272423e49923296ad8aa9495cc3d94309109f2ec5a89941c41cd314913e2fcc314908f8f5594a69231c4ab0c70bf05fa92559ea6c8a4a9e0f552435030c9915541ca597125eb4881176624468d924e244a79216d4cd)
(k 9 34 0x1592d4d70ee664618b23d414b5242c89128e1dcad91f3d4839752e24bc4a8f2334558067524bf9a12cc4e859ab247c335713d4a3865176404d9047c9d2cc5d84d156684248914843656903d97623c938971ea2ac539120713644498e29629e598791262eca914f224ba9761ec8d8971162acad8a70d6134308711492821c4d908f1e4618b30cd28ea584f94b41cb0854ae2152ac88327210727c4587d1a650c334208710fa22c364f52ac4b8a909f1642687914e25e9c90f07d20c224d704119a1c4c88892c2da8929491eaa5847cca9b21c8b88651ea114a59665c87a91f0a2184504212b24e45985d0e24a813e6c9ea184838552c2494911454043d45c8914841667a8579220f21c44844f2e413d750b952c46c8f24e2ec618d72748d17e30214f2665f86b1865c86bb422d2939070451f49d8b1a8a5d424a35d07352614538bf28a47cb992712558c35c612b61f49994d29e66811f334619711ae43c48aca929073424e5b50ccaca6d4ce945504134a906b94d266604bf0bf41c9d93a19a22c83ab22722a4790892543346a5253642e42ac2e46694d09a52cad9165f84f92e172309470b910652c6c87d0f22546709f6441ad0f0b597e6b8274791165984e9910c21f4d685d0f23642ac7124427425c244b92fc668951642e42e4cd1ae578b494b224f51071ea2aa16a53c8b23e55c9f95b2fc4a8ab94b6d41866b89225c3d461a5e16633830c491e4364c71a62b25787d40499))
(k 9 29 0x6c99aa086195631c20e6697619a5988509f494548b913a143155159236a496a25ca78d10bb0f552452525143554a7897a0e1a4910a5a4aad8669122765485393a286a3a82408b28f51e49988091924a275390d113a9691f17e0d14948c90f2aa53c99883ae2092aca53c1bcb316a2a4938939b26849989f5043d5192fc8f84894129e554504bf4045ac8c91f2864944946894f52d3918e2bc1024944954318e2a4968af5043c96929e47cd98aaa725ad2f1722ccaf21e25c639012fa2349c8751a616c2cd2703c9190b262c8093929c3b89f16661857a820af13cab12f3644589694d2fa22c5586b28a3649d90f12241ca18618ea5049ca96119272404b30ea13c57859102514a09ae1ea2721346b2e449c21e578b31e4a907a9231acb507a85b0964e8d709d2446995d0b2a325a8a915b1bc6c83c94d2324fd010a92021569ca4e25a4054507aa5a41c652fd59045a9a1165f87d1a624c51cab11929c164575331265a48d92f1dc0e84514d5146386d332214aa9651715042d481172669322323345145943c8ab34224e5f8391072149c8488af18634ca69452f2aa8938712862e52f17516a3a8d91394055914d15e5146c9ea2e266932272a48c524a2e880829c5984ca0e8096d2c22faa48bf2aa2446b8aa92311a5e45fa3620e3d4a4a5e02ccf512235c9d8bb2c246c9c94f404da9552f22a4adafaa18578cd1d44e9335049685d0f5464950af19a0b32aa1ae5a86b204d09b505a93a448d106b8a72aa4eca198311e2cc5792713e34549494255690f53342486b8b3266548bf272a09792324048f8c517217521)))))
(br 119
(br 105
(br 102
(k 8 30 0x133504949212325545554d10d2ca5554526a13e62822c5d94a17694a8620e225230852e427cb31352c41769483aa86bb89c8b69351dc94a9612630c538499762e4598b124659caa907093434a5ab2139162254138b314e22cb58810360d4348a552c27d230b651ca9a9e1661a429cc517e54c24c298bf0bf30c4d94a17e1a4468811d4294bb172a484884a8772ec5993510a8d84d45d1021542c4c326ca68b611c2c84d09e194a38c514a13314c4d91614a4983e92e1361365d8c51861d4a391b126244772820b62ec529430de1cc3148b12e3389c9352e2484b48791d2524999192822343289318626c7b0bb28e4a84b9471c41dc3e9320bb2c48c89b2e44282049b0ca14c238730b12324f86f12a294b34ec1624d44d53b2fa4a44a56d2243888513b2643595904f9763e8b992a10a5389a8892e458caa9532962084a9291945ccb30a54651f)
(br 97
(k 8 23 0x278a589b2522743f86907628e45897893116102909765285d9565542c83c9221dc53c9293325e50c1dc58525246504a592f28a28e8c90d10d4cc90841a8628e88a7658813a4d9572861cc3f8912944597e0772c44d5110278e2528588915bc2ec6509112c2943d03f94a24c6709d1642449908d2142c5152e42143389917229e58833a464a451442a8e538888b155c888531dc398278f219c388174b11a4228631110ce4cc3897922c1dca703c8ee08316497a764c8b29352225549d1115242e52d16513a4983a90a28a94a7212926c26c850fa434468591225544c85b11619c5d8ab27c12620ca51d21c4aa8530f61625f9390da2ac53c3b85b1564f88890a1e41ac428559d22c42985b1265384f859274c5)
(k 9 32 0x27448c77254a495524a5f42c56516f534498650e20810fc7485d84bac2464bb0831e439a7612e3087f13624ccc89da923a44e8d228213a8c8e21165e427d0d23662822c5da764888c8b8a4a484a396353c13b534b10b1594ac9413642246c8629225252d29414512a2e9621ccaa8590fa2247491525a5243a4a4a3e134498770f62753508f88fa421628c94a3149c87b2aa8883a4aa94723e9d8951b21ec3b8c52ac42846474a6a174a69591354dc8d8a2a8629a229532925042552d24a6c8710792149089b294aa93909a1d227c5b18a444b30a79622144b8790e614c4497b1362aca70852664b4bf0ab09b8ee3648886d16f554b283b91a1b2a7962156b182c88a4543287106722442823491274a38559260ab2c4a794e10a19c690b10934454d0ab0f42c48893629e1aca50b102347c3587312652c174bf2422423289ca9e2cc2c49d1360ca3483591f1c4484ac8339628c834a5a2764d490a222224d45f89313617438aaa29e4d5152ec0fa224a516629c3685d92e14aa388b0f6554a78e90f22144bc538ce2444b2e409f2ec4183e92e26ca50f6554175892924e41dce911a0f64e826c9291f23258922116a38529261d21ecab0971d2628232ac8e929a5291111a388528e62147505998f5c4364b11125e4a687115626d290a68e92b25c88888a29c6c86b0f22765897522a4945589f0ea254504a509120c99)))
(br 141
(k 9 38 0x11127650c4984d96e3145a8aa84d8524b34542e8490ab1d4b088d1629395d2462ca968a0a4a2929a9212fe1652cc629432aa2e53b058ade1ec6898d3061bc278692222644b8969722d45fae22e23a4ad9832f225c3c8bf2424bc628b129419c5c9261369985984da6a1dc348d933491099534948868a92d25b4b095b2662fcaa92f29a2e458c9da421b29491512f2424a46681cca511e5b8915245044d0771334ec558972529a829535141494b09550ab484b688122a4a49306b12a6bcb782245bac60a4a584909a5c4cd2aa126408971415b4948b1a9e2c454c6926c2ca528b94b42c4ad96522a2fc94a225d84a9432424dca793b0f23a4c18532665dc6683382da6a4ed65286574559491361f45484d2aa2ca428b50662344e9332b64586c8e61528689a92a45429652a5a1e452d4d1414841e5112cc127504ab2663482dc734bc4955305994d15c0cd4132650c258b2aa660c319332422343a86913223c7f09d19a45426d412223d89789909952c5293330611a748cd2e41d225a6eca991553cd699115226c2696629e928ab2424bc4488d0d21dc88a522866284a84dd410ee52c9287b13a908bba5259418d2d14b54c9989b8d93344452f1334ec494669212224b44a92f65c254b1a9e14a5548a96509a1ac319352ea2cc968772222ac6f2ecd7)
(br 97
(br 93
(k 8 24 0x14b1749d274b10925eca585512626c9686b0fe25a4890634435c9d8e22ae5c858c5d2ac464494b1a961a4cc8b18ab22c968a69a256c948930f52748f08f13e24c528670b120c5309d116c38338710ba2b259d872ea5dcad85c95653c70ca5ac64452f04da966684cd6325a2ac4e92954c1ae56c4793a4bc358592521745c85891613a6889330e3347b02c45c9ea4e8908d2174584ab1112443f8650f5156478458d62225245c93561c4452f0ab344484932ea33543)
(k 9 29 0x51424543232524275210994b4bc89aa2a4a408e5888b5945f93a1623482443a9164c84cb221168685c8ba172bd87a87a972398770914b40b64c94e29a2e4854cc274a593e1330fa234749071ea2e42f8650ee24c428990f24594a15b1fd5309c8f50ee21a5891113b4648b022d152045c939222282ad8bf26a53c58d07484162a1a4a296979752d44cc286a594a14952c459750825a8bf14e26a8892912c19ca19111ea3585c84ed332c45293627616a7a91917e558534ad94b22a1acba842a4a4b41ad8714b58c564e910727cd38465335ec8b08b0f5464791191333d52121a53ca1a462c612c7a87b2da4a4588a530e27c294832b218725ab895509d4ecada962b2a389b55c07722d4b2521c44687b0a5214198990a526c27c4d9290e2214469ea11c2c45b12608b2c47d2ae1221165a97e1161224996629ccd0b92b62445289096ab783c8b092210d51c8c9ab04e8b6b2a76614244bf1a226c4642c50d1472c65342d90d13652d1156c274a58fe1192753314b53c4d45288b11e13a2765287514329ca0922276298a585d0ea6294f07b2fc4d8a188b2ac23c4d91a345490910b34ed531471392c24894f28a4d451d992ea1cc86888ac6918204a39231364e8339725041cca50711062643288f22c6890a27604115b29633a224589f16623c4bc65058cba9069d87d1572ccbd95b11653c5b1492fc2fc9790a2424d44087d2e627c4c88f25e5596a2964ec5f91914b5244d8a48fe296ab9753340ab2753b4b527))
(br 93
(k 9 25 0x1d4bf10654ccd8aba9a4dd630bf594242b18ce14a17e14a5cac61d43705289aacab1b7a242b6822c5f99aa086ca5219a4d822ca516e4843aa5a242cc826a6ca82242a48388d1564a991523226a5c96529a2fc48496a522d4f50225294849794d03a8e2528b71024e8a48f523e5949799916a4b42824a90d23254c2a886a5a52412241a5e1166694a1634bc9d35c1b21721b86c99a554cd85b58c8f822c9ab0e19ccd91f26e52c2099106948419cb91125e4949193d4254b70379ea64cb383914a1b4408911061d49d0f6588a184d81ed43485110934d45bd4d282242ad8968ba93aab8ab92d1ac4856713523e669650adaae50d2f1372ae2aebd9472c42543797519a11c6b92f1163384b84a88ca5e968ac96217466a6609f36660c16d6f08b3649985891923c4654d2ae504b30a54b48894752c2423062756f23e0ee4b424a6624c524911211a41ac71294162ba92d23e4ccf517526c26cd111f2aea190625e5648698d28635cbf95527247c274b10e21624a8cd2b62924e5330955055365ca59932ce5fca185287341c4985892227c2942251f152274499552dc478d111f1714946c95928a4cca695525a4d4f514b1360ce4e8a90cc66ca5a5e11f5a4ac890a924e46c8a935cad88689692211a2c49d16a1624f8a91264bc5b15523e5c816d6f00e1cc5299f11607c2784707319ccd09792647c41ccd0d748413c3729659ca389792d594358479662c4a99434dc4dc5054323e4949a87a9590ee2245484f19b2945c937122588594a18b32c4c19970d65659f11f3444dc3399a3784f886aae54cb282a8432c42952f32e11a6888f96e162a0856c4f1535b4d71355bcab58d3b)
(k 8 24 0x27424e4790d34e06910a93a86458730d65fc838a50a6314968939722dc244e92de14b276b591f244d39161fc4f90d16e14c8c9370b292526e58c8b2e69c96f2a656cbf84c85047330e594a69193d45f9291622320bcaaa589ea9382d99a0d94ec9394a2761fcd704893235c52a5a0d75242995b26e12a4dca0ac20573a43889911e488b2a3e282aa8489371b228a8f9622b23d4a292725228a6ba321191ea488f633e49cbf22d3307b1210b9a82234652aa4e4588cd0a62fc8b0530ca2fc5895b49c22d110489631ae48422ccd08b2d435c7f4ccb89ea17eab93b29ea189c85c8d926a4b4a084d1eaa5925244ad85326e69c8b2de54c4987f2fe27c6b0465272e247c4f96f2fe488b72acb30998b6a5a46458ab10a24c4f8130420bc2447308f12c4e85316b35c3d966152ab84597e2dc278751064d897)))))
(br 107
(br 79
(k 6 24 0x2f64b57337e54c5997735e59cc982b2fe4fc3c88f0762760e913b52c8f3648a91120217e9485aa4e2344ccc50bf2744995322c3f83f30c19a998a61562656b0cd26c3d8af)
(br 141
(br 97
(k 7 21 0x4b49089d2943a9071724a45d9712ca49c9a88d52453d2f0854340ea9a8da17e2e4d912125a5989293521a41c6ca7622a3c8a78558c288d1222524d4999531dcb09010772aca528e23cd920e1b25f92d14f29c4d9d20a52fd11)
(br 89
(k 8 26 0x1110cd294d9152152364bf0b22e4594968f212d2fc99099102c88a08ab0c5a4a0e47b2c25e436852a5a5c4bba962825942fd3550c14a5497d2e20cc2e87926a9085c8bf132484bba66066a4aa08791491b25f94b54c4d42693329e1e43089d21a2548d14b14a2649aa9a2968a8a097519a5dc8687716122a6444ca764850109b19a29c4c92d0ca49cb689d12a53c908bf15e948aa89d0850814948ab1e6cc435a115e5ac235350f2264104a9133594c286512a1022b9b2292429270e22ca5488695e654ba9691774dc505611295744a5211611b5434a49a51325d4aea762522766c9372960e4ae9491492fd250d90995949da6a5284ed6508d454c097920254c908851352926c92208d4ec5284e90a364579724b4e9)
(k 9 26 0x334469755cccb9a330a868998a650c1dd011074a44496109552c29260507172214b093b4843584cd2926a49cbf046916244548430d22542d8bf1022148a89d2424b43a844a527483b893aca928252468c62645f8264be8ba1bc2bce914c9794b242242408b71614cd5315320e0862bd210635cc14ca09124cc8689092926a33431857a1a4945388f266204219d20992bc548b5122234219211ac2a4578d91224d49506324a1ac8385321a2d8b18890a69794b17e5289995515e5844cd6d17e49c9da22057a1a455353025b49485d4af41c42953296484968578de4cc1dc810772c6434b916d16a8882bc99404404b71632fc4bc8094b28250c88a4e15b1dc9693f2c224ea9a4a3982648b08d04f4bc948e92422fd330bf0bf4cc888fe26a488a194e2e2558af04093a22c5949912a2425484a97e444488e60a510a264978e90e61bc9d9352a44a44595e2344bc81222298538b70bf1746688d1222144c93b2223689a8a90af4442dca50e63a4468c64d8908a69d89526e4a4c99bb066286cf852852a8626c5c8912bc50c578c619a468949214cc48492a5a2ea50cd908d6442665946ca822bc8794760c50c555774d44846b0a52fc0a55b5211564ecba877444282b6a96276978434348a0902378d93222348893b12a4bc9b94b53c26a9b84729e4448094714a15226e1a4a516a404631371366693b29a15e948669371bc19a559374942ac65d7f54c8382bc9da6e2ac254a90af36433a8631e1491dc808e63654b03b8ab1724dc4d99a19a349911074a48892d61c2a45281991e1ecbf58cbb)))
(br 97
(k 9 33 0x1194fca78f525a184a5222264b99bb10a2d4484332ce27e27847ade37605287162c991732ac22d7b2920d61585297253cb793f11a47a961632ad2f08e11652c5c9930f60e52708b1d22c84192612f2950f10f1e414b2648888d14add87727e4841f8533265984581064894a4b46c8594bc1f9071211ec498b624e22cc50b3172368174bb26c25e5294125a4e48a85da421064c89317221e5994726a22c4793a041ca5232454939b251c9685290a7489697611e9086c87726456cb504f176364f508b1d2484978711323c88398a102265551872e616caa8c524c3d46d13629c1c420c5a8c52762ec2f87d13620e458851264083307e23c9d0a516a2744d8e943413abd8230ee364628391720e68895b0b652c4983f25e49c318a51365f82944d8bb204538bf0da8788797f2322345c8b537626cc990d17e59a662921e42745aa322fc7489b1764347f0850f50ce29658c338b3294468b908e14a5593b24e6c880929111244b5091059a9656c398630a616438927364238851023f80fe2e48b3a47d0a523c1d22cc3d8f527e4a54b28e23c4197b276484409261320e655a5e08b4648a93924a4d43d8b916a8783646729c17223c88871484bb136252294c504d4912cc628da2e61269087920e1169d8bb07924a51c3f84da4224c2c88f1723644c8d220e13c6d04a0f219820c81083484bc9612925c42987b0ce1644986d0290f2598250662ec479ea4e826a6c8ac9353d41387d22ca385509a86926442947274478912921cc498791721553d5110c626c628a52fd43)
(br 93
(k 9 28 0x26a16c378ab0ba23c2482823b90643cb51591944d94d166409470a090626c4989d6243348d0cd4e48c84bcb511a334891193642345995e0820da4bc8d2a40ce598951ac5949a9724b4033902279062a4458ae92613a334b304f1242023392a4b44bcd915917419abba6a2da1744bd6347c1dc20c8125a22c59aca2caa38b184196643ca987126e12c5486f1561dc4d8d61021ac194772a6364b72941dc3596f0772a408a279414845048b07b43c4783312614a2e86d26a0f6599871011021263b86d13611a5990f334530978485632de464b520c19c930f561c224529721066c8a09194b453c1c4f54545bd0f14111f4bc530572cd1110d16a093254468b323214c668598e241c1c48111e458668932b25b8c393612a20e6c95219a5c92f0cf8674844785d11a4ecb392f12a25e26d0d1a906714a8f8b31222a44d88f0ba3347716758412970ccd94a83841c9551c51cac8a39562ccf508d3361124a9870fc08e8390d2a623c7a93701f334cd92f3645744597227641c8f8912aa5844789d96a22a5c8b31363d45558c069294f519a4dc8fa96111254488b5172294bf07116e156224c386f26e26cb285a8950748104f43c4594709523247c9c94d26a484b0a760a51c4f502cab23a89486605767c3a97e1723d48c8aa26a47c1991a23c9d0528bf26a15c3a8ba504338b70a50ce978979724845989b13a252da9114b533)
(k 8 24 0x9519a2940e6409d2286939290f52640a24597e4b43d48884c8e902e83a6c8830a61d25585515226cb09411431062643cae6458bf8ee16c5948ca4e0748ce45a760a53642a95b276a983f15c10216c5c8ba1c4318e91fc504b28e91454a4869390de6c86c9352e4364a924e254a09161ea2741f8e61b214a464e93065f4295670aa5047a83f54c2545289d23e2143b8f5204264b5094916464938b93343347f11527626eb28830ce8885ac2a4e923e5291119a3d45a8b605aa862a48b15d16cbf11412c4e48b29a4a4ad9352222550f0770ba26ce9296124b387116c669270762aca182ac27e2d9370fe1dcb72867491628a398409150fe4289b90d2322a91f0993d422c910930a66d4a18412ce334388990ba274428f50ac2762d87719a1fc3f0a92548d)))))
(br 135
(br 97
(k 9 38 0x3d89da325141eccd08e193276b988cb4e404b795322a5149f9ea26c5f9660c590d4cc3f2b214c33480a764a422d195fc48d571194bc59d7b0a59191669990d2ea2bc359012ae14ca717621a8d8b996349416214a8089393327e8c8930a629c9b0ce2ecbc8710c7264428809b214a4e86d0b12e4578b504ea3262826d3534440453a7204f2944c8a705d2c4358b51762bd0d05d0d62ec588d13061f45c93928a5e4a3a4a04d2446fc9183d3d43882762ca69112f65b49993924e5143653b0a59b2808179990e228e7aa3209e5148a9595fc132174b125cb39161162589309912e9783c8991ec29858822cb125c9b03da324e4b09572921942585327626c3881e43112e26c52a5e24c4293a1b25eca70f52bc5847a9490ca4642a89d25e164318531721ecbb1011b409d104d916524ca48af10a868358b531c52c5c92f3448304294a29c1944d98e2d4579193345343651914e2d44e84d11a14b4049326643424d251a759c4289a87f13526622c9d10a31ca29150c74945a9ea1191e4888852664d852858a02534889350a51549999a2028d817d0124a4447a8a72a660c8a8d105e59caf2cc5641d53505d0d21c46688516a5242924e87b19a6044ba224542649b1351d426c4e87118ccd86d3d44456d0995144353911149c9789aa4a10a5285c9692f2444a4a362b23d4d12fd43)
(k 9 38 0x5c8b2a7605329573334b08950fa344ac89113614a2c6668912b261c58d4312a4691114b12a7a85c4b08e64444a96211a16d270b12ae1eaa597f20c46c6f046d0d4ec4d8ee29658ca691125256480ace11a9b84d93b31c8c89391114b3d4bb9371fc49425266a3659c8895e0b1101235732ce2c27a95315e4448a858a4a46c8c92926e4587a95922250cb92cc4a4a485c4ac9d25e4cc9912ee404b695312260cb495d2ce4447a94b26e3344a93f2aa52411aa49572ce2c4ac93f4a4b3232ad84984991a26a44474939252495232323d4a70a1a7656c748ae1a44ec9f15b2769785481cc9b2cc334af0af1dc4ecb93062527489da5e21a5388b1ec2cc4a97e1712b6869255143349a91116505b3340f24688516a2553b05f94a888c992224ea189da2a5544ec9908cacaa28a69112e49a8276a68cd2945fa1a0791fc3b8a73325e46c8451724645a93f0792962e88b12a14b5257714a2fc534990a5aca3389aa8a2928a84caaa59c2fd7f14d54cf514b1352449d95b272464296ac9b22dc19d0d25213a535111454dcb11592ce232a593e0cd4349491146cb3052ac246d234cc13512a7a916334388668772bc3d4869252ea0ee9988359c9b8bf0a514c174b91652743d57725e21a8d88d9232dc0e612d332525d43588315e3d8136458b3222344b48b950ca49331432748c87108893a1ed2f29633433456c4d8b122251c8a89a8bacb8d12bc12a4e88e2464cc4e8530f61368c8ee2665b868a36166153434a511652c589471434548d8668b10af2eaa187316e9a85989b44412a2c466aead18a58cd60d374ecbb))
(br 105
(k 9 34 0x28a1562444186712f2862865d92d23e5cca38c79564a8a19531d426d212c41ac7b05b92a2784c8b2048cbb0e2404a389307612cbe9412543da8a6c8a798e1060e62461b248c9524a364b10372542594103f48c19d2d0fa45841a1a11cbb07f2641888f8f20fe488c79561c42d65bcab9471224d4b1096264a18ab29c4b49b0b6116498850b19764dc2ed3928e59caf0931162ac299530ba26cc51490bb47cbf51452cc70ea5285d87b1624e84882fc25906106538a29220d24994f14519c8b1372bc264489150c52860f4868350d2454b126c0a2a724687115e3389928e214979560391161562e9621c4978bf2ec4e420c8d31c11f2ca1e5591d22648b24a4d49b9570e89621e54708317651c9aa9e21422c930b14344e45d9210f29185d93616ea98ab25e529720a52da1bc198b90f626c489770ba574a99bb141202588baae22ecaa89922a14a9b8b8aca494af18b2dc8686d322242a694b1028d862820c2e54321a31674921294a985c9321325f87118a26c8b08b52414a19ce90d64346292f17e244850b11ec294930b129c2b24b4812ac2c8116589474cc3c92911a55ca18811b229ca984d98a24ca48da0908992044d94e8d8af1411632c44943a94910a4d84898a24c2c44c94f22c2b23395609b2c4559763b82047b0e222c5f93a1362ac9a89794a639861631655644094914b4d49489aa363b82ac7310a2245f8a594e2bc94a3e26a23e5c89497e23e2c4a717626c2e5490fe4589c9350b12ed0d0214a70349125b91646c55844aae1168687117e2bc4d94a15e1562ec5b86b1a4a39230696241a4450ee09b176948772961d48d04521451c234a395e9a91b0bb1ec244ba945202555532544e43a89c8a7294ba8c52aa28e58840ab22aea28a5a322369a8af534cd)
(br 97
(br 141
(k 6 19 0xbb2424b462a525e49a8751224ec4d591172364baa4614a2463e8b62520814ed4913a2c4bc96917255840b0612922c2c491129214a08489472bce91211014a44a54916328e99858a765548a9351e416a458b12fc234d1)
(k 9 28 0x7a8214a50be454a290d0ba4644989d18a29c9a8cd2e64bc4c95e0b52ac1e49b11629c418d11632e4c70559061989a84191a19a4c9671d226c52aae022c8311e14c4daf65d92f06611cab9732c42ec589350e63d4538478f52ac3c8852e6408bd9630bd9064bc772ac2780b03e26c244471260812c49d08325e528332ec4f8c38992b658ccd1633442ac156b2a5e63857857a5e5b4a489918e8a88a92d0bb58c8b15b0978d158caf5cc4bc63897ac655cb98c516c31ca391526a61c35e418b155c6688b18a23c4d8b908e3c8ab82944f8912bc8318a4b44789b1722c6459190da204e94ecb786c8c713224c9684ec7d2945a8830ee344628b913a1221eaa19352722152112d2b623c5c92129c4045655b24226a4589d10d2ac5d81d442869564d118a578ac85d93e22c63a8219a3648c94114e27496850cbb4848108b16311612222c8f1414ec59d350da1eaa184f1292044ed190773641dd0d10d0ce57976023c8b174911642981c93229cb1065135334e948c5f8588488b1906408b910a23c29cd117e2aa3c809e2d922554770499025a85ed7327c26a588771ea2140bf074389b22765c9324a4258811260b12f64ec258990ca51c3c8913166c89f2942c4c508117e51c9c88512627c9185f8d25249d91927413c294830be24c4e86716c11e5f848906558948a52922049d9352d4162418a49224e44f8ab4848b09909d2c44285b096204528e926c58c55c5287d2c60ce07761cab24258c36833234489832c42c47b13a24c2944b4ab0339022e49d06907c6c8334bc2424789114a43449a462422d82ac478912c4471213440ec9f0b111948c4f89313a16c238a526c1ea50caa96558ca29191b261c712ec26c4784588f61c3d84d8b631417c1b9560ba294bf07a9169a8a733533))
(br 93
(br 145
(k 9 30 0x1f41750d09f058480a8218c8f8ce4a84f91250c19d6507323653c3f90d0ba5b89d12a2b9069d9410ea184408130fe13e1186313a2dc2a48908b112b284a892588968a18d24d8a09265288f979126204a19220d614a58a6a09d93519cbc90d23253c4edab3320ceba819cb14941b2a093529a2484a96e2764d86caca5291b1a22744891a1872c658a5211f2a420c8d13604914534a53ca092a5ec5488b3062de5b91b114489372b226c5040e6b38d61292824a9060ba4d8a2af22ce60d591392456306726e53c3b93e0a52dc41b625884189b1124e8d12bc47c5045492913e22c952ca20c6c84d93a3445a8e212a50d211430ba1d4248528e2364c29712c2644c184f9215643642caea574929450894d4a684ea9615b12a449752d653c929372765c4b095d28a47ca69352b25b98908b59448856c8908d3641082b0922444e88089a9124ec6c92a0d62ac470b89b2bc81cc6b48419c4a8d22521a4ac8d90a211c590730452ada304709f53c3b04a894ada8f86c8ee1842c89113a12ace90607d4a42c86a0950c620c9b87f2de664a28d65e46c8470951dc4e96e2821841a9330fa55c9d94d28a4d49b1290ce365432c40735052929a50cb50d9344f502744a92113b28e50ca79895644d9621849a8589221b41f95d3d49c8932321c4408589523444a4b523c11e2aca287f08d224349432da244274478fa11658c2494a0e6318338da27c18445936588468ca13e3897208f27c0d2359252ba4e49a8479229d92909668c5c855a8618c1d83583593e2ac448e613e5287f0acb4650d4f08f1b24a858c6b12a5b81ac1d93e2544888e1352b2254f514a2345c88126c8d84d8950450b22e4868ba19caf04aab24649090d1c4cd)
(k 9 33 0x4354508b296668b71522548a8528b1ab252c9aa3e2ac11619d8712ccc85dc8b2422fc58ccd28e5054916317eab814a978bf102564558b75149308b26c1564084f9b223c1987b16e2444d9b52aa1d52d12d14a2b229433a520ba66845a4222a5581545d26c4b44b1595542fe2aa6a2ca12d47163574f50589470ea294f511e1ea259b525e2dc4093a1751452e44e91a09513a4e4b289131eb18c72ae4cd4108d26c5a843447a82408a18af16a1dc448b730626c9b8330b627ca59633342968f8472b662c868af3360671b24082284f2242245d1222e4830732ac9b82353525e50543092ac650ccd0570e60ee19c8313e1064d8e20ba2824a9591b24b4a39572964984189c8e24e94a1b252cda8433121ac4084e51f2b25042992f25a4cd6328e0e65b8998d930614c2b94a14a3e8392aa434a193519c2322246c94a2784aa2a1ea488294672e4244348f613a3684493630e5b87a91e418298a50732daa592f19a1b80fc4894113a4a87728619c3d95e0b22545794102a27c52c731362669a8a90a619852d3332650c1b8af66c14173c968a0b6e36e97ac64d537026c578868ee1b240b861722b8f520cc589aa86ab81748f88f13a205430693d48c83915252c5c95658a7639e19a4545253550c9487709d9569989b8660cfac639a9622a494b90ab4842ac630692fc9683d9268d8a097129a50c29612a9692f60ca691b19a4dd3b25216d4f))
(k 8 26 0x2e23340913d4b12b21333d419c8f3344b52114e09d25a54d333a48b13625aab85b2de09aa8a4f95b28651ca086315222c5147a95b2541ad21099664132a39452eab6847cb12de56c4896518a5c82f8388ce6695e1ea4849a9410f52945496f40413e4a9012964844d87512620cba92d1654ecc70af0f22bc5b88f2c50125a2145f8b51b216c404990b13342644b2920a1956669414a4292668ce0b126c8d1654d42bc9306720248ca994125210c2da8e04d839aaa9d9433325e4339623446287b11e29c6c94919a2fc498b524454c8692526a234101594399569d97712253c5f8b1294096ae2459222a4529721651b02c4b931a3a44ccf517e4bc6699b2fe1169c86acaf27c2bd01066246498579060f567d4311b13e4d88d89f1cc1f4a188325a5047498e5597729e5547f))))))))
(br 136
(br 119
(br 129
(br 107
(k 7 15 0x14356c9393d13e2d52124e50c485411272cd3b2ca1323d890927106264b289f2321eca70470f64f427d3b30c4d4acad624e6c8358a19161865a89f2ba1ec3c93d2f66aca892d28c286448d917212a5a9510f65949e8c32325d8c4828c4b976a085d88e1462d87317216a4fd651732cc4f4570991ec146b287b3151b)
(k 9 27 0x149116b599728227221d471165a8e325a5042d4b39615945b55b1475d4429352aa2aa214978b526a27c8697e0b515648a9208b3065a8e62ca56c589660ca4d4b094723212a589b216a6385f96b2426285a8b12b61560d22acb513e5ac9da8e16a8c8e31663644b8c717e52a4e2d6504bb09f045a8e56cb1852b1259c2d4b349c8d84b976166b885a9474bc58cad89159428ca3aaa2724bcbf18e1622949d9712aa2c6b297725e1ec5a94b0fa62a9e32e16aa494f5749e8154528c521a5544284893214e9ca5e162458628b50fa214588a548c4e5351394b42d51b1231234f49691b5b427d1915b2f246cc1890a8e4bc9193b09728eb58a493e1165a85249114a55827d0d68c59d1949c2769092f2362863e8c72da4b4bb08b13956ca593b15b5dc56cbf09f5c42cd1909f51c50ca39c62ec2451b1771230f65885d10a9082ec7d08524425d350ca3145a92328e97a9e5c83144385526a14c9d93a31c27a9189d1464d43d96b2ae5242952117e27a4ed2f0a3916124cd86b0a6194be93b2c29389d9663385390226a2722746709648c529620a527e4ec2aa8e8c8ab16a1472424596d2ba5f4485550ee52ca08a4a762ca59d2f0b916a9e8b089e9721e4b885d26a4852d1350c54f4b116313a2145192f15653c5893b2822d46552124e1743c97d48c264588b51242c493a320c553cb1919294910a8a5e49c9d8b9a7a2cc2984895730e5446b09117e28c429692aa4d4a0ac225e5ac2da920771ac5988b13a2fc29a4229e4ed2d0a717e5589e8a5aca8c8ab9270d6464a527c2ac4bca516211c9083e96a15c639192ecc3))
(br 141
(k 9 28 0x9a8512ca58c499150ca26cb909b27650c698d91262e85891e214558a796629e2382ccb115c2ec9518a2765a82545984f0ee9d9650ea1764588511e5282d4b19722544ecb32645bc52a8209d9761dc978e313248cb18932e4264d30bb50450c7505f61cd388b19c1624ec629412442e4b30fa26c5a90e28c2eca08a52dc26ca70a30a714a2aa58922292c184bc912fc2c43a9192522549904492f0fe25c5f9225a89a9729380ab1ac4a89958c8c88712f23e5196a4ecc096d2860c6224908bb4dc4dc5b866066558328e221c184950b7364948115371561fc389321e4489460844b818c979763489091e1763b8a72940d64849d9372ee53c4889958c3c88713d50cb90212425dc948792326449e8b92cc16a4c8a51294842ad2f15c2ec2dca30ba204429af3220844dd2f2421bc3c86914e16c558970e64f44893616e12a5d4b31ec097983031484b594a1444b85b28c399122925a83d90229c488590a74a4348b9314d7)
(br 107
(k 6 26 0x2ac58ca8a5e418b725a214448870f22e46c87b09750c6289f24e9d8a712f2642ac7304c95651855d3b1464fc930bb26c27e9d9660feb7937)
(br 145
(k 9 25 0x25449c7a96a3644487712626c116618a78b2887594b912a1e46ca7ab88ada762c6c48b195b4bc9386ca820ce116ad8d311e58834a3e27a4bd192443d53716e186638698ea1a62e45b8c724e5589e861861a9ea58a5a4e0d319c9390d23e544c987729e9d8a8a6e4f8c38c501f57924452d2729a544969591b20b153cbe91f1b256496ab62b2618448ad94a62ac623e5b8ab12729e4645288721a2545b93630e29c5887534c6394614d2b64294b1121f4ac83e9621329b86196a2864a871a3e1d48c84a9362daae8ba2cc22c9d16a24497834d594fc238b696f15c1bd5b13e2f2b189b15613e5395d11f1dc27e8ca4e16a9b8750a32dcf50b518a9d87a8a18f5674bca829c8b18a318e0b153c538ab1322824bcac89513e4e43496a1627a858a32053a864588538c534c714f21c31cb929693886a7e24c12252c258ce2724e8a315622a5887518a27ca09a621a27c5894f4ec314194b387f14e38cad8b39a662c912de1562d56313e1934f45b55952c23c69a760ee2c4a59ea0b622c8329e24e8684198e276286698b513e49c49d5b13b4f49784994615d2942156552c52d150d303591e34c8b2c269cad9430fa24ca789f3d452c7a96729c6730d47)
(br 147
(k 9 30 0xb918a4e87d10a17408ca30f6124558a71320c48694d08a272c997e29456d63045b0a66494a9e15629820c8b1942d256d6129e0b95acbd92d15613c538a314a5f97325ea389cace14b2c48716c9912a204379a70ea50c5888f275431725249696305930c448a192215c2fca726e4584d4539621ec83099162bd8274c30d61ec4189511642823ca71cc1cc9b0c32ac30ca504c97253c7f0b128e1552c4a38ea56c4d49b0909621948a92d12a21491156518164a30912c45c98a0a31566283384c89528e26e449165882c48b2fc3fa8214651c59414ea492130a5f88f1362aa6193518aad8a79792eebd8619560912c5414e4e312922a31e1cc2448b31a2965c9630950f453ca30662ac259c6122186c78a7156274c50ab0feb582ac9d20c30ca50bf2725a81354160cb3026ab993a52c9494130c484b50ad986aa94912a2ac28e61a7226c3aa76364132618b90b2294c70911791d4a094f30619c418a525c5249f)
(k 9 26 0x9e8972b64a4a887512a2dc529370972d452c2dc64cb129659c718b34ec5554316aae8bb9475ac27a4dc5d93513e314d32d61a652aae07aa7252490869a7a4d44f972172558c51762d5870b92962ac9d88318a2953f039965294628b531c1721ed5921c58c9b8c71762d4ad9462ca14a214bb9725384887b13714e124911ea358c70b185e51930d4b16359d470a5ab21d843aee2c69c82727a97217c7b093274564ab0ea1564f9a61eac583f96a16c18e6197625c574b993d16a4dc5b8a0844849972244b517730ca186198e16a8c8a092a5d85292127255cd28c525a554970a516a4c8b9a7e17230cf54ec0fa698bb07d26e528f50912e43f89d09929c9b0a58a196718abd9294ec9c9470fe61cb18871223d44c8a72b6a7850c529862cea389718e2aca785b1762dc5a89b28c264588909461725585c93a0da398850c21729d8ac8a71ea214a794b26c4a8b714a2964ec3586111e28c4a8f513620ca098e08728628c529a62744f8ab29e5f82b6699723f8c504c8ce50cc338d2f))))))
(br 113
(br 129
(k 9 28 0x244368ab2e49911e28c658c71062cca087524225e5889518a1bc1a68d97b29232cad88b24220caf2964d42e53b12f4cc4bd390af12725a4cc9788112a1d42bccb0754d41d4b598a31d470bd94725a5b52729e9c84c99b4ec3343353550428e4a8792b21126284b97216951d3516d4ecb105f99a13a51c628b130a4cc4c82fcc54e5271392e45e49c9334f418a5892f4b418aa3aae18a5551b15523631496ae218a5253b245431272724ecce92d17e31449c55d492765044c8812449a8b929419656cc594b2ba5449e9352be63d431595ad0f1651431434e441829d6d51cd89a332a4b42654d2ea938a3a7628eb595d46425e1ad3d11e1329d99d04ea66628b32aa1f4122979972ee484a495e14e528cb21e4f82c453c668ea214c289914f4d4504a518a19a418a09565742ad2f26629eb58cb18ea38ac98918a66c999712ee2cca092f4ec2661bc498870aa18428871132418978ea5dc3149989d10e19c692b20af20d850af1644bc7d0f650539043a4e2cca088b55429e9784599a2648c8cb27d0d)
(br 135
(k 8 29 0x52d1912e27c5189aa3e5dc4c8f214a4e5590994541b4852521723352304bd430a548c8f88b31d7123656c132ae827c669729a84bd432941ea529661863495b58c1acaa88b1664a8669020a731c890891f42e533135286938599352d64a4ae86199a5548f84285d08a294ad91b19a25cb918749c10a5caf212a2e53315512a4cc7a8a323e2cc6593e2ca29c6185d0ce1ec658892054906114a48852cc30793d4a387713e5644588712728cca9792461a4b592f274334ba8c315113a5989a91656c8d8691122e4bf021cbb8a52be28cb3524c518912a4e48d92918649cb1)
(k 9 27 0x27a2862866395b0c746463ab24648694f2b62ac588cb22c2bc9d51c21a31d4755c3987f04d98e97827653c4595ea3afe11e7a8274b92525648ca660ce2bc5c89908b53c4344f1864bcbd89098e50c7a929282938bc95907a9594f45293b51c9796b2b646499a7217231c9d9a60b22fe4f96626631c5657328e0eaad8579969b89b94727a26634ccd13a55c2ac9d86293b4e44ed3507d5550d1395e46594f0f62c634c3b89d2aa4dc599162762bc6591904ca7616c5288b17e15c97a6a1ec9190e29e18958d352b24548c9291662c6bc93b49ca584c84a89914a5798e25e2acb287b1620f65989987b15e2645ac55893116b19592464f84f5336a4cd98d09f13aaa81f5632f266cba93b1a6184c38b70de48c5f92751c265712967a83889d1562c4274b314b25e50c939552764549a8ae8f62c4558bf0d62949909f1f427d330de5c8a593519a34c5b8811461d4272998a587b53c418b71667a852d6b51c2e466aba2961629992a16d2c4b487b25e5c4ba89d1125543798a0a31661ecbb89722c8705355c2e4c70a79431624595e0a391660cb135a624bb83d8de2ad2719129e27c9b96912621c638af28652ca3a7690a3e0a78672ba32c59ac64584f97f4cc979431770b353c3595d1965aca5a7219a308de86f4ec49d5552422c27447ca3a3e9394d25a4f4ab88f9661b49b8771025884e5334ec5554911f1626685894e1ea53d4105791f3d49f48415b07a174b10de5dc3886522a215212e449cc30d324e50d2f08b2943e89924451c52527095334628c32ba1621411d460c4d5752c4334bf0bca4ed68770b14ec60cb70b130c48c93a5ea384c9362cd0d09d93526e47ca49a530a314b2b066b4979752e252c5f8b729e0f4598c329430cb902454f2bc6688116e2e4144b30458ad8972e4bf8cd53cab96925e2044d5292762cc869621662e5714851b)))
(br 129
(br 134
(br 107
(k 8 23 0xbb186a7a76564a89752d632caa9632b64fc4ec61a3608b4cc5f99b19616a9face4d4ab8a78cd594544bc8992d21325c9192e6644ac9391ec3344853b27c4cc53ca893f26a1953b2aeaf8669650b962416a4597e2b64785c9b23265785f9460d6bd8518bf46c4846689513e28cb28f61352944a8b52724ecb31962ca2641c88d97b2fcc349c27c5a9391271a45f9330bf5944985198614a5c95114719a8c8a7314067292448ab97e165212725649f9651324d54115b15918a9d9411661acc896b23626aba8cb1864fc4385297e0a528c950a32ed2d)
(k 9 31 0x27c55573286614a68af2a22cc9c95b2c651c2e6ac8ee19a329352c22248c86155b48c29c3ba361b246cb29352b62ccbb8bb62c48d6d2666042c2a388330627cca9512d630c999a90ee4fd3b1771765294d2a26142cd331321ec5a96228cb889f2ea2ee624df8bba5a5a52109093e66896aca5044e53f0a54d428e9d8bb2c21cc638b30d228cb896529a504b398b2d64fd2314324651cad93529c59c5ad2358c17628d432925fc4f9390ee12e2644f8a714648c8f0e62949d9833163652f07b1664649a96525e57cad8a724627c29c772bc484b28538cd2942ed7527e176978348972bd1b02e4bb4bc9f967276544518951b229a59aaa17246c318538cd22c598a32fc13a5d8478f63464596327e5ac1b45385390222c23c7727e8d89c8b625e5ed7308716aaa8c38be14714a3388b2ce5d43b8b50b25ac62a4617614c9f09f2fc46491b1627261cb330d4f12332c17b61c50c5791b14e4b84b85ab0e518a1b5e48caf8b5b3625e358a18a199a8ca8e0652b223c4b8590fa28c8b19a538390f614e4843e8da5dca195751d5b0a715ecb8b0a762b6c5811650d4720d7316b162598adace0ea1041e8d939a19ccb9573066fcd898b11e654bc9672ac5353305787551ccb0b1a9e4f83a8b59430fa4eccd90627c598d92b6156b98cb5541d44f97e08f236116ad853156a38658d62b6c69bf326554be93b2ce2fc599861720a525c629350fa274b10832bc29ca304294e6185f0a394e3584aaee2e656cb309536451d2f055a66554ab94329e5ec4a96b2fc294419433525545f8ea06b2fc9f0b529a57cb68a50d6564aa8b317e59cc593b21c2fccb4e527))
(br 158
(k 9 34 0x6284852d2be48cb12762ecb89492aaa785946295553c9d26a0c69789d8919964d49514f31c2c5ad33630e4f8990539225989198b28652c4895d041a9e2b91917629e4f9491651148d85398a2ca5a9572424d450c5f88f0b52aca88c50a753c5d91b4bc4bc2d445a9e9d8a79232864d49dab618a03398a5391658829c9f2725b43d8a7aae2ac9d84597699897a1e14e21c5887b17631cab90f26a29e9d9665c8539432ca56cae95f1662649a84cb3256497a822b654418a918629652d629c558b14fcae95b48c2eab25eca58a359c4f84e4c532c29d812661652b6918919962b6a3862a3228e5887b09f2ce99862a72a785c8b388518a51caea9e4e56d06293eba8524c54842444654f0d25244fd3908e25c6385f2665a8a7aaa2465d8acaae4d405f08f22d4f51c5993f26a55ca8a36176554489932c662cb586b1a627cb98c1956978978a793e13e4e51924246cbf0b3ac660cc98a326625cab9472aa1ec9a85a9964650f051c8f38a11eaa97f0872ec96a9e4d453d5721e1ad3b30c0cdace5e4b591b58ca5a8e524c582652312f1726c8b118a52461d790ea5645aca08f6a78caaa228eaf82ca4892f28eb395b2369f82c9613825046ca9a29eab8599760b953ccd95d1865045d8955b45d5190b328e58d3b0b5055ac65756512a3145d86f1165345991950c4fd331231662649988b1232965386b27c2baad96d13e5e46197b1762f6a19490ee4649d93343c4bc55d4f2fc2b62e4b093f58c3a949352286a78c72fe1dcc089f047a5ec58a19062fc9990f4d416aa7a426688d8a893b14614662986276a1896a322763a85708717e1e42e95506a114518850be1d5650b559c51cb2abe16a4a82e52127c5249d8695040a75252133451c9d98b32220c5f9732be5bca789f4d41469d9b25644b5390b50cb22c9d93512a4b4a0a6606912e2bc2295f13e968813161165a8d919a18a6591b12a4d53f15943cd7)
(k 9 27 0x43d592945a98d18a2545c86195d51caba6631643d7d2fe5d451d4d13f2bc5d91b0a527650cb2a5a2a29c88793b11e5d4588af23648c6692d196b6827c5d899a765283e96a274578c527e1964ecb595b2de2bc5d95d5f41025b458852aa2664c348c545650acaca2cc3e87512a314be8af27e21c66a921474e54d147272314b593f2765f46594d15ea189d95146c4fc9d94333a714da96129a5644ecc52ca968a89832b64ec3d91b312594a4aeaa7817652a9e14a2eca68cd2ae878a708b2e44cd3b0aa4fc578c293f4b428c9c92d2ae4fc3482e97e204c5062d6522c2d88728e2664fd6b0aa534bd9572de2bc9d96a2723585788932c3d89d98346c62496aea6b8244c52da029112528b91062444faca31c5985290e0338c559d3928e2e45f89f18e1d4450bf0c41465958327e3144e96720423ca72da2e4618992362745a88a32c5f8912c21d4ac93b29e58814ec28991961d44e8bf114ac8d729e96832aa68af2ce628cc8ea5644c9492da2c84c85396253cb68d71b428e588d90f627caf89d2d253cca8b518a1d4b095925422c2c45912a29ea486d3340d2488a48ea1144c96129a204ca85527e56c4aafa0b327428c6689f16a30c4394e2fc6b84e8d732c4e4c294714a2d49509d30a2a8628a4aca30c28ca510e51c2c49522c0e2204a494a254ca89d0ea3c8a48cd1622544c95e8786b8815d527)))
(k 9 40 0x3d426e9384a939312524f516e36422caf11f29c49cb514a2642bccd049c9132d6525e0fa47d1b1721774cc4189324e55cb187b2d6294b39550a547c9b8a735d350a746428c4fd6710e55c3595524e52c9498656c4ec618b7045a663d86b9962bc2d44e9ea2ce5c88aaf226e59c948f54fc27e4ed775844ec991765d4b48b89292c659c9eaa2252a689dabe2325388c93b1ea59cc4ab629259458a7255caa82443d48119a998c31721965395f49c28c5d8cb2b61acc49752d25cc2b299aa214eb8979066266c1893ace4a4aa9572be1ed1f167167464524f523e5ec0cd5249da66ad95f17619a3d894a72554ababa18624e99824e999592bea49a32fe59cb89ea654ae95513347c55cbb1332b22ec6696730658d370c32c44ca9615d1ecb68a4a665544dd8907757c4cd1914e2644ed771628d827d3b06733460d6525259c4c87d17e29c4ed4b31232c5885d9ea1368a82053329660ca69571329385a93d17e59c8a98324e4a4a5899162595370bf0b935cb392722a61a6a5982955d1ea2ce5944389e9332da8d89d9960f6938b095d30a5558f29a4653d3665ccc69692665e4a897d14a594d38bf29666ca496d2b24e4b38a724e2327a98624e4ec8a9192725344c96726a32d371592762324d4c360cb30ae23eb586925ea18a68658162659865997b04e94330cb988918a24c6585714e51c8b0cd2dc4aa7a26cab96b2764bc8da4624e0992aa4ec26cf515e2ec3d4a52926044653913b4d4b6a86276948b3a4e166669864dc3b8b1a3e13b2d48905d96a4a81c4a50de4dc448b328c2466192912a2cc4591f1125545a94926e49c9a94e314c7))))
(br 145
(br 119
(br 156
(k 9 36 0x2da49c6990327e4c9513324bc7489d16251449c7a9b2a686d12a0a2332b38b25fcd6ab219c228ab1ad1b4a59711593d4534d92de18ac281745aab25e47497224e4a893a8a26c66a7a2142b2818cd28a4992d0c32ce4fce097d28a34c4aa760f52644d99d3161f49d96d1222dc4a94516a688b38cd4942ce61a820912d4968cd0993446c885342624d697d18a494a2a6216a2c53709e962909352864a410e33429c669864696d0960b93342787913a28c43828c7d0e21ac1c4cd27a21c3b88f0592e4c324a4c8478a752c4181d4c326c2e49f04194629cb70b94ec27c1d44193a5589a9d213a4a82e4518cd2761567a8894d4bc89524a1a4910364f510e2549a89f15634c9924e245410668338c315650cf524e2444a848a6a274991721f4b50b73140c31d430a9396a20c2b661a6a0d24aa062e41d45a8950ee17cd598f26e5fca397b2c699869833986a285589d3324d44a86937666c09d564a9a06514b18e362cbdae621c40d4b16317126a61a7628a4eccd10327a28c9a94b1b29289b2c50702c65885c9325142e4872daaca061d49493b19a4c51f)
(br 163
(br 85
(k 7 23 0x27cc35753d10a2349116726236496a5e24ead88c8d925a2942d5313d4928e904f92f2d50d0a650c24a6194625e43440d311523a4ba92124a5fcad98b1b250d410b547c29d29052cac9167aa2a0fe30c9492d106186b789f41c13a5388f1122549d9a61864548198a2c64fcb705a921244a69720ea1dc6294b242204748a923e4f468915112464949451434ecc7)
(br 69
(k 9 33 0x1652525ec1f5190cd1865d4a694330e4ccc19671622e50d16753c464a28c71a62a4a09431726c93f0c31dc41d4b10d18696861a422522b24a5452e24fc5ca3e16530d1511f21a988b2a4e16216a4c8d313a4dc3c91e2444f945464a78b927a5ecbc93112a484d38932b621c29813cd316a52d0728629c8f92716e7a80619ea9f89d31e604ba89f282bfb1664c1f9332b634cbd8c714e14c429432424b452c8709341c988c5a9e1933d496a4e7184642c5072f61c43c84f1a2484a59861dc438434c31a22542798129e4f4ba97b24221c83afe27ec998315920e58ca293d262254908f52ba2246c9224b40ce6190d2e4629270c331c4983f0a624ea191f1522dd3b01b84f18a838a724e21c23d4b0560a51220ac4e986bf8a90c324c53c3487e24e41d930a70b149c5285f10e518588a611e0991795648f2e6434a791f0a60ec30c770fa589a71a214a518ae93b22427aad92729c6c8a91263387a8c328a53c4e8a924e1dc2c50d10a1c4988991a2468264a288514e338bf94a1e44389eaea2ce5fc8d0588ce41c47b4e11eb09932e40ce9d8a720c4ec4383393314b30c628b514e1e4419271464797327d03)
(k 9 34 0xd6518938698a08f528a3390d20e66a0612c939862048f84690a538519b223210a8196521a6ccc584b24e47c5194a146388262819863b853a5a0b6448489a22545345893a1265a8589520912945891f31429a6990d04f4c3264938a540cb904c4c323249c2986312a274548b50cd1221f4a31263144c4a50b10ac30c4b40c1863392d4348391f0968d65045a96559c59db316562c8f06724e0ec259673661d4c59870562a4a78a320e3f85c83a94524247c8c8b9334c716e2c6232618e93125f4a89212b21a214a254548b9464b0a6229a5c4b28c50be5445282323264c5b8ee14a42830d31152a088187649406b3145b8b5172b1a0e62c13e2e44b364564c5a3e454294334429411a22245c89524a2742745b19c4896308f4f48f91516a56c1d86320e2dcf506710210758c4e93f2c4638b718a4cc3f897b1630c2667aa2a4192752c0d63348fa9641c9394f2e64b449a5213a4346992d23e41c499c625a186106b385c9a32a24b43e8d11acad94f1260ce11e588d91328699306523453c48a6260c24c4f1528194318a10650c20d0331c1865882994a69863a522dd3b)))
(br 79
(k 9 31 0x9d8b393b4cc9697b10624cb786b11f52c29c9d9362cc5585356f40c29c4c48691927653d6f0fecb85bca70ce3b88c8d328c1621163fa0661c3593b13325a7183f9561164d853986266a08ac9ea5ed070a59c640cb99532de2cc398539361dc558a32761b8528cd1ea2823d4b0a4e26e62d330a33161a43994b0b629c5490d18a2d45ca0e4c428d210ee17b28d2d051916498b7a761164d89d8cd14e4c47a89916730c22c67296698c389687aa822d45c89eab224d0713d47c20e3588e06b61c2990e03c8a529cb688f162339251b2224c982b16a2a56f08b0dc5bc62c59873106a588725e5348f8b609ea825bca987d18a63ca690d5aca799b2e61cd2701f5ec3d4434cba4e0bcab17f20e3b8a089935e1dcae92526257ca8a7681ac625a454618a74a423c3648f8b32424b43589929c033ad6b791f61cc59192e610eb694518753cbda062062d8730d31fc22ca306c99a26d6715606758c6989d25a53c47c8b3d419c698ee1163d4628b51725ac8c94f22c4386b2be58ca9925282364615650671cc53c7f08b26a504a304796241845b364bc5e4a5a7a296bda0614640d2d03387f62c9314b0ec214a59c618628c5b0f501f30cab08526d07133019c7d06723c6288340d0715138c4989b1661165584988616c238589a629641c8713d5ec23d6f10364c8f87706e9d8618d345571)
(br 148
(k 0 0 0x0)
(br 177
(k 9 30 0xb119c19cf522c08c5c8d617c258a08e60b169cb792d0e69393b0de54c349930a72ac1629389919a3145c83c9661cc6991e27e34c93a5e1560ce9386925e8a8930b326c3d4c48a924a47ca28e924224cac8ab28c4948188a9652f24bcbd9852ea2e4c497d2b6938a0a5a54c498a0a764851b14f0671b28191f1322d4ac8472942cc2069e8979b29a92d27647c2c29aab254c3a869141315310a7a362764288f16a22c979451723d4365311264846995923e9b8818b923e34c628b511e454770d909940c9097d0ba1d45298911a0d623453ade51449893a2a236968468b10b32a45a88914f2e4748c559424d531034bc4791f096966518818d24389a826a818bca4e66c6b0d2664908b94f452d4f02d86b0eeb79a725e4fc99b1609eade23c6b56c56d7312f59c5189b10a2ce19d3b14f2944d452a4a3a4c3035962334468a310348456d89141594505251d21d26c89d13b264132459522424ec5496a14e3345b0a32422d51b1212363649b1452e5071150fa2c29288aa4e5446285b8a0a4e598a29865343d49299a0d69a8a50339162c50d0e91a43b859d0d1ea1dccb8d92a22dcb7a761161868398e2b29089d94b1222dd2d0d910d31c9e8230ee1b2748b726c41c930b522a24e528f516e5586ca62089434b38b747c19d8b14e66ca994f49c8f892ace1e4238b5afe64c9785395925ea58530119624785396a1b22c48708724c2597b09eace9d86c95631223c4c8d214e448558ee11619aac8a52a206c1589d1123642585b12683829ccd31c244c540c83)
(k 8 27 0x9e853d97126538a52da0a740ca9a6615656ccba5e214a092502c53d1614d45589b61cba997135484f507aa7a29eac94126a4953b1594b453d4508b2825ec2064d55b10e9e9530d34bc55892a8a26c96b4e50c2b218a9e93513551492a0626c24c1729a87d2f654c993d426645ae621452d410935d43d4d90459869d8ac8a528a3d52d41d352965bcb98819b22323594532e5ec4d8ab25e232928a591e5b420665cb125e5eccd87312634ca989b3d4b2892a7626aa08e91652144952d24250d3f0cd0cd4646893d15223c5589b3024d43b9a712614ab692d1728d88194b25a18aac94328a54d1f0439210d29f94110a3443b8b51c626c499331522ac8d9352b231515))))))
(br 113
(br 128
(k 9 34 0x13d12f2bc5393d0d2164b895d0a70d627cba95326486ab2619812da2b24088d1962ac5b8b31120fa54853caf16626c8d90e10d53c3b9532962cc8d96207726a5886512226aca8551662b22c48c939102528b7a7a52d3b12d1654ec9c92927e54c85026cc711a5794107122c408b30b3a76ab94b2362b29f89f9591a24295304e52f27a83a5a12265854857a6a588265350852a50d49c14e4a4af1a2908a094f2c25742a53b09930c9e951242604b69592328a89d83a8990ce1572c53b0fe2243c84c8ab2a42c4410b146c5743ea521212a49a9591562cc388792764685893b1544888691b141264a503c9324595e2149508c9212c44a88792114e196338991665794122a214f50ad95e2b2939510a943c5593b1964b49c94b27a46c489532ba4847aa6221a4c48d88c94a0d6938ac90a13f2656d0af4a4236ab92752c3449aa7621a21a2d96210a2c54f0d132c1964646387f0489964099d2764549889332aac8890af1122cd3510a2a5210ac87d1226542295e1dc950908b14fcb0895282124be84c95e244a984c8fe2829389faca4c49c84ca1e27e528893d4b509d95e698b28a7a524c45951b23254c618f511b08131d4d0d32b2184c09390d229c5794d4842545aaba0af564b087d0f2224a69392ca41c8d97514a15d19c939570da295192c430c1269096a9d90d159504cd)
(br 135
(k 9 25 0x27a15d136b996131e29418657a5215b565671672729398e52c62cb5a7e264619273561d44f92f2bcbd99d31e52cb0a2a1152bd25033ace143564c747c334929812c249ca69072b610ea1aae0a731c31cc324e1454f4838875e431cc50d609950cb317945452d1f24ab282ae9fa8a58850ca6aba116438852969891b12f02e2528b1082a289d565430ee1625356115959cb68cd22a49421c66855d594bd310a1a8a8f91b43412513e5892927aa28751022745a8c3262658b284895b4f450d0d23e2e4989a22d627a5992516b25e58858a9614a2c4a6a8632cad9313d41a217225e98932578f511220494821c9f2944bcb515d1813d4b10672cc2d4838f552c2bc65a4e2c22baac9752e20fc3b95112652c4e9291964a86896b51462c574af25228a9894b1592749395213e098aceb595e1b44093d09a29c499271272cc6054b0b64348f99a12955c66a3628a0e259c3b91f20e5342d93d56497898a4e3343394b31d35)
(br 156
(k 8 26 0x4ec4ecc75c4cc9452ba4bc132ae99a494c71165b4bc9410ac8618f26394a2ba6289d92926a1ac3b9412d42bcb12662664e8d3122838264c72522746d15d19a274b69872d608b5749f94b10e5acc72825e44892a19a5982d53b2b22ae9aa4217325e30cb29790d28385a98e5ecc38a52764dc4293d25a2cc9fa4e24e5044f93d24a5ac4e8ab1962c4565351274cca58ac97234c27c8ca8a24449cb333e4fc96aa62b230c5644885788a2144593f26e2768f89b2649284ca962d49e9213442e46689d3d426531)
(br 163
(k 9 32 0x3c9a24bca98812ce4c45b8d30992d462875156254658cd464908a90cb244a793325a2c47a85945b063a324c9292a664c2765895632c458d32bc16aa6a4e15e204668951524bc4c9652da49d1b11b11661cbd93329634c4f8c72623d46692750454ca509e94b2a630c4f97163c5ed590935cc668c724a4842b2909ea15eb38ac94d26618e618d128a484ba8f52ba9d92d2ca5053f09b8469574fd590af4a416c5790e296588cb0c74ec7a863a624b49294f47c25e0ea5895e18c368870ab1861b44f05395e4593113b23649ca512d4841d45a90215e29479065858af6579062762546593f1a224e8d86d102ab820caf0b52944789313a0fca788524e0672c48b2422045b033a4e0ce57833a36668579410af2c4a9051497a7e55caf3364ec9f0a519a9983480b63399324c990f227c9785a906484c70548450ca1a4388891264bcaf0c621ca78d11021b42c4950ab27c3c8850af22c464a694549c464831254c4998c70892948d0ac88da9e5888112d49c2754d09f11646c498a715249cb50956542bd3126631c2c44ed5928222c4a93213222ccd1650d)
(k 9 35 0x4646ac9d9412ce2ae618b5a5e232998b927a9f92532e0af5653710e29cac91925259cc08a915666ca697b2ba514bc9372a62b26896d06b196438911362e55725e4f5070a72b221c8b13b23ea584ecaf48413f14a25a1a4cc4ed212965bd4f0528992c49a92f10e53c598a734c59c4896f2be47c979452ae2bc29d291964ecb28d31567a89481e557232244948b525e2e4439322347a89b916204bd94b1414cc55cc314e34d1509da6653c4381ad6712630c6588511e29e5494b1332e4a989d25e3155713b4f44596f020521232654baa0e504b2895276488d305c9622651b05d294484b318316732e5fc699753064ec56561197544caaae29cb99292ca5049693516e4f4a7a7e25e17546c8392292826d4f12a4843594125e24c968cb0fe22cb791918686863d07282534868872424bc2949e94126a4a54b1214fc9298e1a22b29f89da6a27e12c9a95731c5646b0af43440a3e0c34fc2a42649b236594929212964d465a9e6244d51f17921a8c848ada2ce9484145447c8a822a4849294f116578a70fe4f53f27c5b9353d44343129a94118a4b4618f52864943f857972ab858979282494978830fe50ca78ce21ab789a95252c4593327a4fc5049aa2a27a9482c49f34d455c446427e1eab38b297f4349e94f23e634cd8b32425796f09912119cd309b23c4fc8b11f52c41d3309f91f29e5045995e9b8a714b14e498468b32142ae575071261d49a8c521a50452887242204c727c4851b33498927)))))
(br 131
(br 154
(br 128
(k 9 23 0x31650c5744095229c4c8a794a28c264ab2420d681852b3a4e40cb40c3e89f2ba206ab8bb56429529286618588c3057b3a3e8b22722ce53c9f242704ce8952865a8282ac9812ae4f4908a730c4d8a931c0752d632c28895564af04c95e2dcbda762d45d94b15268890861840ab24f4a88a72ba112a7a061fc5b8c712a344294a929618e4985b23c30c5483b962748594ab8ab952116a9b1229632d4f18616750539048ac255c6192d56c18625a5598759cad9211025d59d0b21523c8c08a52642bd371814f423c53d5b2e64b4ab99d26ecc852a520af61c5292918e242579a231cad94f12a238591022c4ab8a713666432cce8870b63e975206ac8589d293832cab95e4bcac8ab37663c498a318e54c2c50f47c1125885894652c8193d055664344c30f2206528aba3e23ca18aea421960f229503116574a58ab5642c4810990992c43c93b2ae52c4792a08d344b714f2ba504618ccab25d8ac85897628c408b712630c968791127049e9b91642bc1c4bb12a949ea12130cd3)
(br 135
(k 8 20 0x2a25144c92910d0faac8591990b2986ac96f50c2ec771590d60a730d451755cc408a51322ec2c94b40c9295130cc58c727a65c9489b152254c196f2663356713b0bb1c44ed4515954c538a2b1614c4ca3e1592ec8f96e1592c4344791122a44a84f4af4ec8f94b32c32ca28bfa761622746593d2be8f8b525e52c5149ca8628a52ca71a249430d6728c0cb585592be2cea994d3164ecab8a294d2a65ed6f30615e948aca7a52d27054d393065c49e94d17252d6716b2761765195347c52dbd356272cc89e8c350c54d2509c8fa59c689433122dc5c895584f5)
(br 156
(k 9 29 0x2aca531652c3f8d32b61865188f9164b4294519322445889d19633a6448f96129a1a6a2a062b2ae88190e31632c3b9361d2a181545c96130c4e8a5362504499893065fcb795d2869084399a19a2825d87516240ca889d25a32c950b108216762ca18992e25bc4a9832ca5748fab2322448aca8228a4856117b27429c45972578b515b09d2ec9688d1722ac5b8cb18e28cc289523e2b2a29a249430e63caba662ca928a5b563065c4b38c71a2126ae8ceaaead859c31caf55d290910af55d430d14b4a889984eb3a494d785198e54465a3e26674a760af30627c13e658592765342bc8d16216226922c383eb560fa538c5a062b6206ac94d2de59c8f2ae14e4cc5648f664344ada5a2ce564b79ab5044844fa523a5271570cd14e30c4595e4eca58cb16e0f2908bb0951242c84d0c2244294a691226630c8faca13e264b90ae92aa18518c327655c538910c332ca589097647c2244e92a1325b85597213a969a22661a661a5227627ca0a4a11f17258443ab252c9092f40cf5)
(k 9 30 0x17647c99894aba1625384fa4a25ea785d94f152748b796b4342044c9a22d427c948438d1162494adaae46c998b530c52d8b15b2ce574ba8b7ab2594748969861764889927a62c8d93350427c4ec8faae4cca59450f224440d8b29e13e7490d33456c748294e95145bcc31454cc3c93d10346cae8c895953c5758b1eab085bc27cc32ba4f5591363a4564d309f5144f4a910326453d4b09f4cc564d12365c84f8c59ea9082d4638791625c85c91613214831cb95ec31d4b13d5849985a8b228c6584c92a20406a13e478da368aa21c8fab246ca09624943289916a0672e42d49928646c518cb4f42e5b90a79721f44d8cb146485890c2121234f508197232c8d8c316a134308791742643c902254910594a41721864bc698a8b32594c4b168196703ea0622cad96f1364cc61906172908ab95e25423cc70a2932868588b520416529286668488b295e1324585916e46c658b534409331c9f3a426c488cd16a2ac5784f906104b083c8b92c4a08b71323a43094a07229448822a7a0b2408a316e08b294949d21842049519624a13e52c8195953c16495151534114b2a660551dc529d24841dcab8a325a2bc749862d4b10cd24a1f4489ea29ea08d12ec2c4a78810b57446889d8b2264468b913d504d09292a4544484749625944c84cb222b21c84104c9866889eb2a2b22c840c4896f30c408ab12a4bc5894316e2eccd282132244f51a96045a8eab8927))))
(br 129
(br 88
(br 184
(k 9 29 0x832d6172464a29391f428c870b211c27ca087910221c298ee146308a08de2ac53c979412725784eca294a2a428d851569985c8d305d2bd651332725044385314a2a84388d07d46429483102106c48d49525e52503a233a8a4944086d0ea21c8b0af1ac8d94e0fa6589c96a0af4ec1f54515634c5c98a1520ce3682e8a32bc659221525142e5252ea5942a4c510e2d43a9390b21e4404a323c2ac1b52521e2444588f1065643a9321722d4a0a4233212527a4ec3e8d6514912ae134910d2544c490130258ca28a52f24e48f28234c0acaf08e11e558478a629e5382c8a53642b2359451561a46c86294e368459191651d42052511e468299720b22442388f16a1f49908f0a288a564a6941242558a50992d43c81c85d314298cb0cb21c264488d929c1ccaf17b4bc770c51a62ac5183682596a6748d86714a29c9105aa32408875b4c313d0b527a494b78a728e53d19125624cc83aab227a4953313d484408d90aca764850d16b24aa28258ab4bccd1892f25042a947296364ac86929a1062e44789f0d22d4bc8519220b51dc5048b0fe2bc994f44f52101fc8b2652d0d932c362ac829204f5)
(k 9 27 0x46819ca52a463d452722643125e4bb2729289c90128e20c558bb1324784ecaf164514910909221165d9990826a44f840a022f29e87d0b2494a288d2fa584f51392426189e876481494d90a9097a9eba8a3a3226621a33b0a276a58c2aa22669c8619964f40babc9c51224e49e97d23e4cc294a95142c62ad470b21226585394729e4f890a022c69c86652d1f4485333145d490a8228a4c8b593320220cab88f28e674a592f2765b459cc586f14e20c409ad2c25e4519011b2a097507914616440a5a25a8f8a09320b23e98528a7aab226649c979412c64049693d2ce4e42bcc519a2b23352108c99a5a83e8892f22f26288c99a564809215b42d4315390b553c4c98166421e114af2a45444ec47947464998b527224e908514acad6358bc9455046986150111a6184789c92722ca708b11e27c5384f9466294a25a2729986694a08b4e48d8ab49c2d53b28a30a49c999525043152f21e34a3a9223825e4c29012c27aa9a1b23124789c9511122656312d21e4e45aa4e10223280a9e1196649c9c12a24b56d0418ea29c4682515e664a78a51324655906d2e4b193d25a1e43f8bb2a22ac4f99619c5288713a20c2389904523c468b91674958519916a4945288147c4cc9e8813345054507514a0cb5644bca71325782c976312928a89722f2564c50a534c29cd915933430c999852de8c9274340a74055909920c5651f322534449892f22e4a29613d565))
(br 82
(k 9 30 0x488968f20ea4c8f511f2a25b4e69b124e5bcd195b2964ccb594f1c45489693a18e4bc5d95d29ebc8cd8aea8e2eab889546456cd909da32808618d8a7228e9793321a28e8ca420f528c339122bc4f8392b22a43e8691514946b21a057946ad8b510e40499a7628e1ea5d87153c2042ec6b1524349d8760e222c5a9591523b84ec8d87724a22caf2424bc5316721a276a79590fa2448314e116242548810b5434850928f50ab2a4af0d41465d939276638494ad8a32d48f0565011f4478c72669381c53930c4049c8a913a12a448912f223c638b51064949902ea5dace5e454a0231ca294f06b10e9295d3654108cab21a422d67122264ba8a91020871ac4189f0d25d886859d3b1ac9387928a4484394524e1d8458a91026449c88914c5645d8ee15e224808910761dc9393362c2ac9d87731c1e4a70a323c5154b09f2960c45392d3145bc999394840711f4a312106223c4f98a4cc3b8388d25044844911b29c4b54f2ea2824c851927266504baaf21466c9862ba2f2ac92115258c9394521a9783491927666a9a1a6276868a908722c5584397621a20890a3243c9c8d918a5c82246b1455746282291e2966397510229692830d2f13c2241147a945574b68448bb204188578c32e24c8d928c5c4115395043144787a94b2e46c89117458c2044c9ea5b428c791b24645cb321162e446cb50811ac1acaf21c1e44645d8c5204969852f221d5908d95e2e4408c71252ec4ec891474644bc8ca8a43c938ac8bb30d0d12533565)
(k 8 28 0x3d4d1080946494b897525e4f42754703d447ab21f49d092364ba9452ec244ac9564354107d11a4f87914546423ccd04eace5787a8d910a5143a8cd2242ec9523e5e415e5143591911e15e8691a5c45185d25a494a903e9525a84f48c9652724698e2e40b930c4993306b1e43a9415646383164799a5e4a2822cb947c278790b9174228750872753d05c8a899a504cd8655642787910e58c4e94f4bc2ad25139344938a723e4348cab2214489452a221c9e87a99a4944588311251895049cab12266d672765144595b0c30ca1d44a8bc9261fc6988d13e1462543f91f22c34ccd14eac92510d274af02e9722f243a9646c54c4395b2964bc4a95d29e2bc3d4578fe1065190d2d427412f24e579ea24c4e880a82214d12964f44185e4c329c8c82c96a14b2d48f0d131c5649692f15653d4508c91e20c3e99a28a4bc5aa1aa685592721e0ec2d94f16a22c809524c8c5)))
(br 134
(k 9 28 0x364c328e13e9d90f045065364a08852f626caf16e2a43a91b1564c84ca4a2ec534504208438d249c879815949288796e1064d8791d211a5d93a4842764e8c30fa544b8aea2824a84c96a3142bc2145a89d21e26c5793246c69879176494b906190a53cab9853344cc548790fe5bc438ad95e31c4a89b28a3a4ab82b6449194ec9287f07d5145152f09d1126345a95214625496ae25d8274a89713a4ae95716a31c5789531a05b2eca32ac0a92ece946c17630c63a7659ca1874a8a878a792f1d21e4b90e9143544cd0c31122e466a4204a95e518b198e28a5ecc299515e172ae81c9524842052d2ec27446aae18622c6395616550d0f0793155916326621eb2a4e1166994a28e364348772424b4a69410cd2f23648b28a2d56314a1fc2496f13219c4e8a912a578730b691646c528459462c63a94106d3a45d462ab228e46d6f30c54d5702643c94f2662a474ac6518d927c274b905c89516a50ca9892a8a1b466aae2046189da365ecab0658cd58c618951561acab91b0fe2bc9b1a60ba3a4534a928a2dc4083e8b20f4368578a5186464408592823a419c9d114112528922e2478a29b20d95149501894a614ba96b564494528c21b2668229462322e4909612b25044d13b0b29d261889352294157565754649085953b5042bc95175334750772d45b4579965d89996549c2bc3648f97646c518629962b24a84c96a4bc5152543cb1)
(br 104
(k 8 40 0x47ca30a311caf861a8e5ad6726e50c879571394eca787aa4e1ea4488711e20c2bc6510a18653828c42ace5b84592611621cacaa61b2a58b2aa21866393246c244cb0f52ec92849cab9512c66a56736a634478c714e2dca68890494af10eb388536a24c8d9321f449c1864cd67196114288750e624e578a74e45d9812fa4b43495710e7a8578c70fa1a43a8870ab49cab93323632c4e8bb60c2659510117625aac92520429a5196d54c1ea4885193250c9795918ea5a822a423425aca89c9ea20ca591b10e4c92a2d42e249499282a282a249c5395e2548d9324e45484fa8a4945a94b4642b614650d4129e2668c87a8ea2b2978aca8a1651ea6195130653ca72641464c96e32c43c8d2361025d94b1522d492aba10e28a1e44289926652c6386915e46d4d25a2d4264ab24a5c82f2be8a929ea09612ba49d21)
(br 144
(k 9 26 0x16a4093d1d25e541172214c28a38118618d6ac8b902ed4724e29c48916106408b913e7a8254538d6b78202c095e5054d011a82c785787926e46c77069936504254ab146478ab8954cc3d4619330c25344707528225e4e4c31262e47aae229a7494a0aba9e27ca519a4f4b684d10a2e4c508167416e53ca508e23c2c86918a254639331d25c4295591522e41e4a08e930d2d05489d504504c318a174bc99618624e50d4d2b2604ab86d0ba97d18aac92a204465331372663b88f14b1862fa9992f14e7a8b8a7a186968a78c311a1222349b9965c4a18b527a4e4ab86d24ebc81575f4ad896957196235792da29c59136244c69390595d4938a556541049ccb17609a2ec5a83395e1b4ab8cb11a5bd795042394319d314b091927244823d590b2314a686d16a4f49c9193342865289f18a5c89388d08a28c1693316a2ac5295258830a9384e4592d4cb2b267440855aae1964e4c50af1cc16257946106528c70cb4cc3152d0c546c254d31432ec498408c70a51c426cbb12649c1e49d0c532c32cb108311e50cbc8af2724043b84993e31cb50b1674c308d0892c4308691762ac6195913e3a42d48133458c47adaa09b52022f2a395f12d56c2e9ad11a62c9b9a50ad9761a4b785b90223457d271a69e8468b16745b58d16d17951d5930a28ea0ade3588130e5ec938c315628c28d3313611d672be29c51d8b14123c66d6d31a4057d1271a6116504bb08b30d4305d98918654cac8a328e62c408a52c46999d0d350c2c52d082644bcae216e102588b5112668c49432de634ab95f2a6564ce9852e2335393d529)
(k 9 28 0x2c98609f30ccd171494548b529e2321c46c8891b29487712660cbb1523140a32b233a7230ca515126c314590ceab23a84c8b51391365e52920c4a5251195d44954b09499a9e88f8a895b4e4a7a5e0cd30c79094a762ac668c317b6742958b1795344d826c9323c4954b13723e5e5572821466293eae92725a19a47c30c9f18a2d45488f85294613b16556d1f4a44d89498aae8618519362525d94124e52cb095b5644e428d3d53496ac619a24c116619b22a68f8bb15e4b5010cd1861864d88516e2b69284dad62244a8c5152252bd8b50a322ca58a19762baa6a1e2c60c7a529d9764bc58caf0de29e9697914f2769284ec9924a22cb697115d2769494b092a765d9794e41062245299a5a8146528d9306314b29252965349ea7632aac9791062d541040a525044ca020954040d9404a514f27ca311e1466689b14113640a4e24a264bc96b1522d445a1e29a09b28c2f8770ba0fa3c8cd2942c9010672324f4a09650ca4049903e92f19ab19574941764da1e29a264429061021c49792d1d21343c91e27a15e949412d4c359c13227c9d852aba2d450d450a54b4878bb0826192519a5c8114b29594e4b58ab296514369290b22244a8c510253cd3))))))
(br 155
(k 0 0 0x0)
(br 135
(br 101
(k 8 29 0xa913b2525649897528a3d54d1a21221861864c4d1276ac8689362864cc489ea1244c4598af3641e4770b3a1a9381b23c88d2444d8932865c43a91f276ac88b24a4e9a90929e827ca34a428c938ba2240a32449f89d0ce27cab82c8f2469522ce5d82626c939286688a71292a45992a9a822ca91662047a96e15228a948751a44d4b28a91ea52cb51d215e6282d42a4369220d657a7a224a8893a7217c3651525224e2d42bca7112624a89292722dcab9af33a9a8591273144a47d040ca728e1664d5672ba5e42cc5789d28e314a2a7e45434a7a4a4c316509ca7aac8690ee224c495b13d2a4bc9294045647a85715e224a399f24ea181a458c6f16a5141dca918a224bca7a4e4a897d2525ac950a19014d4929361354f4a595129a4a4ab9712ba4949f8772ce27a2549394513d1e4449ea4f8a1893a7a4a4a395b4ec748938c32c225455c938774d426d451522d45e45155d186579254345149e90347cb1)
(br 143
(k 9 30 0x2f61da761a75fc5899722cb19670ce162a58cb9675945fc5b0f554c1a25c8952da4c4b19970b13d43d55b07324ab289299a19a9496e21a54d5713e14a166529896dc8b0ce69cc389f0b70ac31d8b07614a3599715916aa3852ad611243863a9626a4896714e057ab62d8b9a7626a8699a13b3353d0b317331ca595b10e988668af2c427c599ea16631cad93111a52c5b8b51526894613f2c44f8ad92a2a42b8ada1a51c2865fd354ec5147715b55c2cc4189531c2bca389515231cd106896698831ca331452ca19352e43144f85198e498628ea1a44b08d17f0d12dc56498aae1a28683f1744081f8b72944f54313a05290e9a93b266494b694b0872baa293d262274ad83f1c42e69893b112948e9146162a38690b313e2a4519251a25949498e5d83d56712617258ca714665cab8c728e5145989c95952cad89c89c95b1522449f94b32e51d5918e64cb195718b4d486858a4a5456513533430e575395b414b294ad957564cd93d13262455d6b1a29884393527a1dc5883f2ed03)
(br 89
(k 9 30 0x21a4f4a18d11454d44d5250f5574b18cd1274a40f52f24ed3d2364c8a5101584a8915252494a283c84f5291ea1643c902668a99270ee404bc9d224a4e4a2b121321253a4a54344e4a89722285c8a51ea55cb090d24e4fca59295649881ad351ea294428310f24049918a2d46684715e14a4e89b59c4f4a72c215719cb28a749452cc724e262bd90d0910939166acab8f5127136439322e4628730fe29c4e89394a2e224c9f89f9eaa589395e10266a860d91e47a98b2521fcbf89d24e2989389e8f509eab24c4b79514d4b296361ccb9012064fc868a1b765841f9572964a53b13b19a8d98610315e458f50b6132ae8cd15d13a5284889926c2869aa4a2b615e9ea5214e3d4b715705521cbb0c74ec21a938bb16e99840d270af31cbf92914e0fcc309d13126a50ca31522ec1f8c70ee2dc869251352caab8ada06688a1a360f22645c97f0d1152808345352443f8638ee59c5746892530659c4a8cd55c22c5b8a31d2264a713519a4ed1b09e84ca6230c2f0e22a52905bac6116938aea761f433ad68854c48089a9a2494494f50c730c5914314e146638a51271ac5b9672fe0fc3b95720c46cbb5cc8d1030bc95d14e9e8b2a66534a295315b2dcf515b49c9489e9594d43649f89126c564519292721743c9331364fc5b99a3a422aaea022ec136a294b2b6ab8ada1a2ba2feb093f4ec26ac593b14a49453953136434c30a72b68d8338439b20c48d92714654449d7914e3169f8e909b435432c42ec55c2ed3524e4fcbd87d18605c99ace19c2393d21a29c1f8533164ec9f)
(k 9 29 0xbb3446c8af0da1162d4c70c724c1745192a11617210a434a5122274ab86692a314748a30a32bd4303a5875acb710d5e44d5250b74cc274ab9a20d910a2e5431434346689512210cb18af0c30b73d45c87524a454d12ae21c9926c224348991461d24942d8af26c7a93d2c44f86394315e5484d8b12ae21d3f04a90d0831a24fc5790e106519970c319d43162534548b705da8628c8b5fc2c4564a51dc818ab9592c621c42a06294a6868a6266c30d351ac3b87a93e2a4294c713524e868950b10af1512ba4e4578812c45494629aab8a556c26256c8693d29a3a4b1ace2c4a5a5e09928c5315750c1a2618f52b62bc3b8b112c30c06b59cc32649e8532b62c4b98e95ec0672c49a92720217c5a90d10e818c71272bc428530b150c988691d227c19ca522c14a55d5b08d2bc6188b13e4fca59262dc1126386110e1bc4888113a0cd434514d12ae3d45284c4929350f29793e0f24d42948689e2987a9461a24888693a618b918a2c4748b71524d94e27627a15e2c4a315253a5226a2a414e9793d1521a5312523451b))))
(br 143
(br 154
(k 8 23 0x1330372a253c53c5f61c53d0116a13c9f84195e202518274af32c2d63d4549753024fc3d44190153c5c4cb1634c43d58561c870e8b4e28c115016dc4fc1ad632024b49995b112bf95f26264cb186b1320fcc58530ce4cc9f97315656d872fe3b8a7a8a09988725ec38bb3d4a28b524a57ca89974e4a9858cc487153c4489314e2649c8ab1011632ecf52f65d458d310bb5fc27258ab61725a945196ab8294a2ae653c598833166149e852ab62bcc70a72b609918e1e45c8bb58c4398911253c13d29c4498958c6b2b65d49993f61cd38b194f13229c4896b27e34c498ab55ccd)
(k 9 26 0x1563d41725595e194a8855a62254ba8d9152122a28579452a22e55b0a753c5a84a87914627c5785722c2ca59c518b1966b58a70b623c9794521c4e43d4ab2a651c57531266434a799b28aab84e56517929e274b914f5f44a8d92a22a54b13129e56c5189531c3d44588f13e28c6c87d2ae34c4185b2964b4ba89129e2d47513113925e1b298aba2d4575512660694c4ada9e2b24bcc595b18e54c9993f10e545651391145952d12d4342b2a389f17655c4499729e5d5450950b53d4aea9628e5644cc96a1a5c87a90d272266a285155952c5787aace28a5188ca9e36448ae22d6262a78aca660ceb88b51122ce809521ea1ea97a4a5288c84f9190f54f46888d1522ae9f93321a4b4a28a297628a34ab215d4c48c87531c928c52044bc9284fd7127a5e42485d91e51c8c95918a5c8574a54e44c86b15614e4945c54f13962c294871594645c53304526451d3d0ada8e53c4595ea28a791922465c4795714c4b424ac38adace54c5d8812b2b885308b14e4f9572665145c452d3d2aea38bc9455f44b5891471565945da322ba809ea29e2ec358438a71767a90128cb104894e1644f4950d61f44490121a4949c996043aba538b33362353d565872a631c9f95714ab1819d3f404465891195f425eae9312ae4fc4399b51ca78988bf94f574a896325e5f54b165514ad8979310c22243e9762b286933163494cd))
(br 101
(k 9 36 0x914f49897528a49424e488550fe4fca888b24a30c3e91a22429cb509121ca78bb012293aca2aca3a822ec869191124c4534f528a144ba86196a1149695128c505210f21522e89893e31a224929652bc234950d92324942e94f0fa21c4488311e22c5a89f1762bc3c8ea09114f3d4a69712c2435412ca13c9f92d27a2543c821c8d1666c97913d4e45483aa3210e9293a098ac65c5590fa15e808539461ac5588721a494a28f510d1525445597324a9f8950592d4244890c310e4c4558753644c4bb1014e413e30c6ca4e1d4438ba9a8c509384b0a66289516a274448538d220ca78a284512a2a4af2a223451493a8e29c1c9450c61b4558a9112254244af09e60cc52a26bd19048a8e999410358811e4a08a94b424e6289e96a514d788c8ea9c99d26a0302a693f2da66d2728a53a7a2f2ac8b8a9ec585755924e122908acac64b41bd9108a18c30d4512a5e4a093500b2a422c8908120c8f0b1a4e59c2289d12a66cc697f2e21dc4e57d2a25984cd472ea2544852716662c9c8b209129e14ea3a4e2cc3b93e11930c9384112a2242ce1dcafa7a5049a9514e453d47095164871472ec4b49a94111608f2ce488752325e40f2b3ab21225982055925a484c50c51a52715918a378478a311a13956c3c92713946453c5a94d30a9e92211e9a89ab022ccc3167296154a68449194e4369210454b49e9755b50109aa720ee3c8c50af2a4448fa0a09864cc910ce1fc3e88d10e4d4598ab2ea4fc4f9812a22a44e8d912a5145daae0d92ca20d630c353c5488930e27c5d89cace928b88a713e1b2a38969351640b2a79761b25e55713d56c51ca78d21223658907949c1e44893525a808312a091e4fc4a85922430e55ca395b35ea68b318b564908bb1594cd1913515929e808fa157112b1a4a7a89f85a8618eaa394512727c548d90af20c5d957434b1)
(br 89
(k 9 28 0x2f2b39190534314b14f49296516b505672ae27ca28b8a7648833459cb926a5153d152294295192ac15930c5292d2fa4d4a08af24a4882b24d4914f4999412ca55ca894b5ac9db0e4348d8ab81f9572425945b12a21cb5848a9612cc38338a707920c8b141296624b797925ab3855d352ca61c4393e2de9d855c5b56429cf52c4a719a14e46cb92f256427e9ea9a1974d55b0fa4cc9114b12c29c29d1b1dc4f452c9159c46c9a87d2b656499a760c49792ce1f4a69453d48d922ab85ca4216f2c4b295d2f24cca593d464868276b79792a2ab94d28a504438a32664f41587d0a361cac93eb8821c5c9622ce52819d671745047118723410ea892125a2448d8372665149888d28c28c5889511c59c7704b27c9a97f06f07d5644d55116a484688b28d919a9289aa8a204625310a50fa565410b92ca38aae5d85388724a1194cca0858ac64f45c56707f21c578b891608b46d8709ea9656c4b0a727c91019c870b63d4869255c43996715e9d986a781026c8b92ecc703d56719c3b9972966ac9d92d2a246c4ecb385ad672ec99a9e534a289ea6a26a6390d2b65fd5f046a7a048a32564f52c44f95725a5049a90d2368082ad6109eaceb591b10155c2c280a7627aa682b29ea6a2d4bcab614158c6cb1a2945ac80b0a4cc2d4d113d2ce2824c9013d4404a0868ac22d69a95731a2e4998a529ab29450b59222346198935614c8d9611b255c4c46692156cb3a9e2022c25893128a53d0d0b12fa55c90a320abae6b593e9389385289515b264688f511a2ac9f8772ba4585f2965fc5642d4314b10ada3252a4e0fa0b2ac95d234cd8a69590ee5fcae8ac9653d499b162b2b185646895f07e55cc595d594c49632e4a5ace0f507aab24c9572da59452aceb8845a8a186a8893a7628abe8b2ac21624ed250f54c42ac9f125316514ada822d624e5597b12762c5c945276484999512961dcbfa6a2ed39)
(br 83
(br 154
(k 6 26 0xb161c4187912a4c44388d13a458810b93644349908b0ec5fc7514621a8085195214a3345c96a2bc52cc7098a9661a9e5ec23c6b18746c9c8ab)
(br 167
(k 8 25 0x14616a23420cab9622e54b0b165c9121a368ce64c0f9b314a14c9795727e31c19d010be21c3798614718d4d12f27c264ab92f1463986189131668c528731069389889127a23c4e95718a2c4d314b0aa27c9394d1b25cc34cc35ac294438af05532e2e44384781e2345481716318cad87ab6e364a38af18b14c4f4a093327e514968550926ac0cd6349c4056b1a6588504af11a2a45a8c5214162cb94711a21c9f16b2024b4909330cd20c3355b0b151c2089994124e10480b164f449c9502928c2c8a9262339160a3224bc8a50529326193d1220b13348f179364548a58a32d41625953d4641d45a8a92322145054b16b4bc488fa1625c8478979462e4c516113a21cc8a4a0a5132808c54c51b)
(k 9 34 0x22d3d534b28a68a52b29c97d21a51430c5194b14b2445353d0a532a24cbc9414c4c7831cc33341ac2e4588a52fa4797902343493ac6075334488a30d224c49ca531e234bc833b4e4c48b0a50b122caf10d09149c5c96546d470d31722c4939ea1a951c6697d2825c43996321aab823c52a4e2d45785290a15c298c72d614a1d8589461cc294992825c4c59065bc9284c4ac9633463d46721a1dc30c4784613cb797306720cbd99307e27a20cb1a4e17c808b790e55c3993f25e1322c539302574b79752e6204809b328cb89a732654497858828d6525e2c47a92530cd98a919c5444e52762c504b5af61864789394a21c19c57ac6186122b18f552c19c2143687730cbd92f18a6ecc985f0e62bc1cd6b31669830d3155c2aeb58b18ce6ec8690124e9f85886d0c60c666906358404b118a2149c88d1722bcc9853531336434ba96134664cb9886b165f49985aa829383398b2b628cc69511b2575650cd172b882c48c8e6a58ad9021414f48c90d26266cd994d2b2594c9a8e21c8b09113d58c7a89fa32494a88b5a6224e808a50950ee344639212e24f492a82086bd84c4c31723145a8890ac9864cc5a9270b5534f50b12044183b94a2c692880a1a9784bd6327eab82149118ea3819a3398631c1f85f10619a9fa9655ace163564d59452f6404a58a310224c2f8b38c52da2ac9796328a2a45a8cd1ac4187314b4fc30c5a9812ea5b4be95d2c220c908d321a4949996514656d8b0736cc30caf18b05b27e4645a89524a484519812623595b29658d6b0428772726cd6715e254a5098b0eb98a58b155c0e62bcb285f2d656c988a359c8b236bf89f)))
(k 9 28 0x2647a94651c3c87a9012444e8550fe1dc0cec593b22c24451a4e2dabf9730d3a4e2045490d24a51d6308b1cc49ca3a365142ca4d48b2e4b110114a534ac9792665148c84695d172a38458fa2023985713b1dc929bf2625055b14727a494ce8b937e316a0833a764bc2b94b0671464bca3ace0fa438ac91911a2c8504b1112494c288d2de0943e85310e0ec529321063986d12a668255012de5fcbc87f2b6664ba95110a274689272c6ab851d3b19a20c5182b25891628e5186d0fa255272624bca582baae2745c98a0909164ed0114151c15d5b08352c46c7309127646c770a591b404451014c446ccd0f55fc5e48dac62e4344b1aae0aedf8146a0921404988950b1464b881390652c275570aea32438488732a4bf862cb394b22d63172c4841a5e5a82d80b6d99af056504833769d9a305b13a439ab06e2445498b146046338630b11cc3b816231466a02b2a4e5cc9f0b690656c20d4b31c12712546cb125e4fca292d262488aca822cec588ca964d422c264628812323348d98b1ea14cb1404368d1091274468c70908ac9025049692f26a4c49114708b3350124e2326394a28251c8d97911a4d422d270da294688c728c2644598b18e344b689d0d221d6303b899244298d114a31c469722ae4f98628e2e42385b13a1dc638890f225427c9118a69826aad9ab2364ec1983b9861a43396710e0ee5642304e972b99452c4418459021b4234a30ba08d504d10a33341626ad7327c3764f88325a344bc91931c106588cd1a24a8988a32a4bb))))))))))
(br 148
(br 119
(br 131
(k 8 34 0x7a9410a38669ea21458a42314a8858a72618a90a508a89b3d49a94d0f523cb1126176518bf125594a08668e61769789904094a5949a92508d53c2947710a1e47a8b592f2c45f89930c538b718a18a2e292a722a5330830fa558b124a30c2ed79286998749a61ac2d87117e56c478b714e254628a929a21c4d8589ea136b79391335c455957514294e3061906a981749087910254cb585b0f52c44d892a6e2644185d89b0e65f8a716b2a47184e98a998ab27c2942ce528529252744689b9623349a8f5061aaed59412ecae9392a650c27ce34ec0a94653b31c1869da4e0e91565049295d11e6b4c893d13a9d8a315226d1b)
(br 156
(k 0 0 0x0)
(br 113
(k 5 19 0x116518a711f34d471335fc598731564c4618b70cd31c3f89709f2a44da324846291b)
(k 9 38 0x6910a0d714b1ecc314a11514a61ca18d316255c6ca66133294928c72ee4f4a29865d87a94316e4f4548d614f25a524a693d2ee5d8f526c1ea6999a14734d310668f534c334bb26235c9f09d27e20cab0bfa66ad88ca4e97827409d2ec6bae221c5c4d32942945b879524494ab0bb23434c991253342743d9521764a9274bc34cf527e22c6394528e9d89d8bb47c2324ec969765bc628c733656c5193f24e50c99a6e09d2a64eca78932b6494a19ae34cb30a50952cc4bc770a52dc8f86c9460ee4b8a49572745492d0a314b0a31369287d0b61bcab8772743585d0b3594364cd0f22249684e8a30b726cab88f14e4b42cc3f9270ce55c218b59361e4478a70961aca99bd52c388890b347ca525e4540fa264d90d9294a08890ee16e4692d25e4a83024f4d90b61bc4691f2625b4b30f22542965985b6548a8772a44cc6912e14a1fca587316628c29a1465994a11a29461364bc88f2622963b85292e23e388a18a5a7a28c2346f25e4cca90998890f626c4598f2d623c4a92d1667493511a28c9d2ecd708f94a69825c5486c9d21252745497628c979ae49cab131136498a79622141664d81e4b316e4f49696f2ae1ac2647b1167496f2ae63c298a90f22dc3892d2944488f1560812cca599a292a195d25e6b8b9a6a0bb24a6ba3e1163a43c93325e3344d09d07d2a43d92f0d223c4487916c176ab98d12a5c42c94f38e65c3c89954c1365fca197315c338e6296334b10b324c24cd310a08e5749e94b16e35c5482f2663344c8a99620a624c21066b1e1e8998961ae2c8670b60e2698ee13a1ae2664e8d225e388731261344285b1562645492e26a93a7625a17729e30e2396627e7484599a4bc4e87b11a6c85b0ee1a44b90e1310a553c3d91526a2c5572fc0424092f3151b06986b96d4cc5189314f2c4a093510e2dd1b27a3144286b9562cc9b8aea3e29ca395910627c7a8c314349d21))))
(br 131
(br 99
(k 8 25 0x1765045a957061b0eb38ab866a3e565630bb3a44645248a9212ec8f88950c30d2d1191e42c69293214a0f26695e24a9b855d2516aa984789b1328084690113212c9a88149c9d92a4493e116808b58de19c2025797912c318358b62765643393d2424986691e0f2334c304f9864089095b29c1e44c89f1ec13b2643c99a1265790614e4d8668b195e50c8d056ca522a29c4189b2bc469460d2294b738c14a578ad94e2d45ad1f2762ec74a1e2764949389b16e4dcae91508347c878a736413e5796f2f655cad89523247c4652d11f1e438d0f0ada029389da7a24e2d5432422aca90a534c23e204e321e56c1652709f2a411c879362dc5384f94624ea19212022acc5)
(br 144
(k 9 29 0x4584792d29e3347a9352ae5d854c8b25a0712ec618379472f228c3c93a204668b396e47cf50f5454254c50c329cd3058d672f654d432d24e4ae91f14e978a38ee1162953715735cb7842a4e27c658b78b18bb32c4995934a66cbc87f28621459c8b061ada2fcab8adac6a08ad9472ad7d14320cc69850895e4a98ada722daac9ea1e4a78588a318a2244a8749ae9684093529a2dc628bf15617632cd76442042ec448c33d46287716e2c4d31671761fc3d89316732c4d861b364f85d845b2266869845a72534bf97108135cab87f12ac38454f54dc2944e89b0cb35c32ca319a938254104f50bb26c9685d1d223c538c294a156518b730e4dc30cd32042dc528f228ed28658bb27c13a5d8d72c6674a78d2a5a534ae91210266a9299834ca514e2c4af09513328e1a69eb2a11f35da506b96a3d97b0f219a1a452aa627a53c35c5f2fa4e85d91a0cd2ecb11261472d4a49860b69025a89313a2346505a896aee1dcd716d30cb595f2f6c282ec7708b2bc8f8cb12634ca98b116950c29435cc34b50113316a156658a32d62d6458a50954b42e89315e6283354f0c514a8090a27a47d3546c2be2ac0f4a081eb2a0845a83899655cbe86290214ab893546c9792735c23653cb4852a82454d72e25acb688225aac8998b2236295010d727c28c87162234538658a52bca90771564b4498b70d232a579852b24e42342d5272f24d4205010da2829685a8ee5889f0ab30c2547104a96229c619360d28a87906f19a2dc518931361c424cc324e6284d8af2a4e3)
(k 8 25 0xa30b611c58d5f21e5d86b96a4dc4e89b10e13a9784318714a5595725a21e3c85da7a2c624caf24e15e2c6a793b16e2d4e308727a35c52857a1e4bd530559ae4eca092750c35cbf13d24e24aa99913126945291511a8d843cc32745482a4d733a5d8b12ba1ad591c62d435c8f28e32d271ae574a396f2a21ae8788a97621e61887b0e4b4274f559c162998f51c69281323ea1e9b8494998a726e4f8e32de35c38c4fa1e6683d89da4e24eab893ad629d1f0b124e264bf11f15259c67d2556c404d305da3e272404d318659d430a19493345fa362d624e8d94f15319638c61861a4e1526ba7623e699431ea9e88f869a8624c969571ae5bc5ad1b13629e5184aaba4cc938c33a535)))
(br 144
(k 6 22 0x28c4589515e4fc9d94f2f25a95b30a1a4ce9434041625aada1869a8b69668d8a91365647a93726620c4f927)
(br 105
(k 2 1 0xc71ec9f)
(br 138
(k 7 23 0x49ce32762926592f17e2667489da6e152438998acaba6586b1d24697715e30c4392f17e314d70d70b31863c8c516a38c4fd4b25e266b38599461c6438bf13f26d310579962664d8938b538c950548458af2545195116aa48bf1865d89393b2c438c578659ae674cf98517364438d6717e276589532669a86183395263a1e3d4a7943)
(br 153
(k 7 29 0xd701ecb3364a2aa66042cd1b0e94ec214a30b34c45fcc30339b2b389b9c61d229c3394a38c4f9372625149287498a0ceb385cd3b28c5ec2e8771ecb325e1a414b16ca52fc2ccb50811521a43d8b725e0b322c4089f28a544952ec26c4ecb330c35c97a36a4859854ab22d49d8e929630c4f9271472fc5899613b1375249889f24a59c5183c93f16e11a8d874aa638c81045314a58c30a291a3d83f96a2c4b3176668b18e317e9aa1e53ca18f5)
(br 161
(k 4 13 0x548a528e4d4a08c32d6494ac9372ce4bca98c7)
(br 97
(k 7 23 0x2149b116294c70a616a3385a966166ab833a6a26224c7109a8c75ac4c8a7166578214b314a628b98f627e29d1b38c4e8d91ae0a7166a595d28a4944d86b12e2bc718a316a6588c9620989ae3c8c706732c364870c7334978a313d2c432cc50cb27d3b43ca795b)
(br 99
(k 7 27 0x1451494c4b28811492a4439272a61362645295e47c1ec6b43c5b8a298a4ec16b2bc539c649c4c9160731ac4797710f4c42792f2b627e2ed3b2963d4ab8a70af49c4396a25e2d4a99650d62a48fac64e429d452ee4f4ab93b38c7488794622c43d5110f21c56caf2ce3d52508f93b14e2bc9f83da4e19a9294b0ce2dd0f0ae5ac41966504a78ab)
(k 9 28 0x49c9887117e26458a02294cf8972b220ca985a9574fcc387a8b32bc9f17e2dc27ca510e1cca498d23649c5395b464a584bace236518a0ac64bc2922922d45993b404295310fa202aea36564b394509da7ea9952152335350bbafe9b92527223e30ea885495127aae96b0bf854cb54f4469660548599ae9eaba9a89aad62a613d35cbb9669284c53d56c294989d21329788f9620fa296529311533643d87328e24c978b10d25f852851aba25c9f96d16a4f4628af25e2fc6c8890d25e4b582cc6533225eab87b2da1369e8b595e51ca95251b1312be17e9794e2922e6aea8a59c5746c89716e1843785494e2145f8af1625142d6a587313626e3e8bf1620fa8da6a0a935d67054a965655b0a313f4f43d8e91122fc589454940a95753b1572624ec3ea9618a448a29352543da9212a102598b12740b352c8d5e426a4a8a311251c9f95b2362144b88b095296548932d4cb09b08b2a64f44e92f19659cbb2f22d45f8a713228c9f08b05293eb597924a4f456c498a996d2f621c9a95e22c9e94b14b2cc5ac5f96d296ac84594e54859a36152494cb0f60af4fc3591b2a65245288b2d6254a58cb0af314438a726c12a5288f9525185646587b26a4949b95221c8f91b1462fc970a98b311656c278674fcb10b317e14e2bc9f1961ecb538c30ab58e32da5e48c9312b627c52c26d875252704f8358a7166a59530f616c2cc9b2b623e6649395b2c4e304f82596a16ce36ac38c9f87f61c52ca3055c4d93e16c329c65b46b87b2b62cc3186929229c5195e08520451897028cb325e1349f9026b85996e26c2e85994a1467485298a2bc5f8d90d21e4494b113115e4c8a4858a6a5396b08d5e51b3350f))))))))))
(br 129
(br 154
(br 141
(k 5 13 0x4f4544579323a9212d23655515d2ec334b916f2a24f47191f5244c4c30e351c5cd71)
(br 85
(k 8 36 0x1721c4ce87d09f4945d989099204545772aa1623aa3e254208a5322224489392665c48094129a274908a885f83194a31d391022c42fe8f85ca72c4819ca72724ccd90d9404574a8a7a09f544c49a53225f4b987d2429284ca86242a09ea52429caa8bb15e504a4a5a2d45485149e8a32a21c4cbb5264427c5753d12e614575395fc61ca89531226459d15d23c4f4e316b15223d071510754f49c88f33a334b7ae21725d84caaa23e9687a95527a99853a02242a194906e2d4a0ab22920bf41c408a919a4fcab9631b231c5c9011deaa97b16b4f4a3a4e03e8e32bc308bb0992d441a3e29ca4848972177264bf05f9322e45a8a9316aa85f8e3404a19272829884e40e55541c2f8492a2334d187717662cb89471b2514b18f5107494bf93130c0bf58c528bb1522248097125a4e499a3e514a484cd5549c5786c98650417249d632665052512513330c9d29a24e98a1a2b2494989732925154b)
(k 9 26 0xb193915e51c809731ea38c8394928617e988a4a8a54424a4c4af1521ea58841922514294c316a25c41cc397e262b1843aae099555270b914a2345894324a4c42656310e53a1e4f41067a98314e1063389118e12e2544ca6214e4944c926262548d90f5162518488b114629cb547c4b459453969346534b79412ae51d272b225ab18f51af484405310d621e564a78b1a025bca290d1522e45252d1b2a187a9262626995104196314332e53a1e9e85a87d1321b216a57962152638d30c714f2645485889929caf84c9a62d4b90f529e99828cb54043d48147c25c639492aa4c4bb84f9727a8b121a2042d9a312e58ca708d17c48441a9e1ea4e4ac9de51496831cef49c2e438c4ea1eb984b9521de4884854736e5dce38a913249cd19972bc242779864f4224578aa99a50c4a89118e15ea48d31262a45a84e8b128e5949e9272e42c50141c0833d4b12c61d44a9070be1cc989771b224c6384896a2a40f2418539625dcb1889126264548c72bc3d4810a357c10e419c68fad63d817298853a024ccb493928e1024e55515950d210fa26455c5fce31570eebb8c710e24a4c480b1626231d431592aa52466a0e14341c7b43c494d31594b45bcb295130a4042eab98d611c3e8652fe1ecb198718e1dc478b1a9e51c9698615d4c54552c0a52fd0f28e24a908af14753c15f5454f41c2de86a8205893a574408d91229290f28e99841d4f21a4c4809472d24f4bf883ae61511f50f2c64e4358d930c59434d2110d30cef14f1210fa5ca5a12e43c61a8a14f19a588a529254ca192d2aa5a4548b8a4a12553c589892d2b98494b897353c9c95d0f62442c4668d9184699470772bcbb95958c1723e90127a3653109d19a364750a314a4b44b8929622745490213958c2a84e9725a8544ac88319a5c98517141c4892d0be554bfa6617312e5f54f25a2946995d07d2c54547cbb)))
(br 88
(k 9 27 0x1671254ec2bc484c333a4e4be93332257429451d4d1b25d50d1213bc295a92a22c692a9e179295430839a91862ac418b1a8627c9094d5047790d24a4e52717d25a364c88c512d4046193930a574911790af14a86951514878a08a795d32262c6293b28a43ca896b24acaa7a2424f440890a4a544615692fe2d2808b4a1e1e4be8d93345c85d5210ba204a297d27a3324c8d930a574a890f1727a91f13d12d12c408a928a294a199d30a59c5a4cca0e16719aa0a1a15213eb4a4a2363c8b4b2221a6c89390762424a5fc549015a44087b28a4ccbb90d0f22748d94b1224b51f0e0ad22e8a09ea2e4574cc94d2fa634a294120e51c87aa223e9caca2d6099a1ab589690d5ac52a4a315070bb1dc47939514bd8a729624a9d853a421864e4869de036976929332964b4bd90d47c2965054551c2ce86a0224a4ec86a8608323e2a4539475ad3d077a4a2662bc43420d1f2e40c22e8ee28c478b52ec15e5153927aa394b0ea38c2ecc329a272504a68e34844853b202a7821a51cc314e4847185395e5445ca9e8d815d27ca7ad62ac778770994352514e5048d88f29a236a39012fa484cd055c2651f27c6c8ef12d29d6b09d5f45290129a504909ea24221e2942c99123e485691b23d4815c4ba94d322504bc92d2a25945a857a02a785a9330fa5d8839a60bb53c5b33629e9d880a7a0af0aa19c4f9652a21d44a85b2e6a793d29c4848697e20225a869c61764ed8b07b3d449c9084117e404668b91de3d4ab1270b52bc3589130a2945f85a9ea4ec3e89929a16a5d853972594c895128a4f54317b13b0fa838bb2d64e416a5dace8785594f52c14a4e4b289127a5c8aea8a15e5585399a272514530629723d8669320d65a82babd99b31653d3d1022bab89211464045a866b0a4ccf547d59)
(br 82
(k 9 30 0x1471312ecb18a930a0a92d5212e62f2a185399a41c51c9927e7a9726c83eb1a1b2c897f31638c3d50716a274a899930a435391430a72865f4c290754486a1e2621a63d4cb85b0f262cb58c512e57c5f9694849c9861c69393b0aea729984ccbb27624241d4707193349d391b25cc2fc9da1e54451d791eaa686197d20e29c6c91f2726144843644c88529cab12218650c9da9a2ed010274b9186314488792729093f19a534a4890a76b882ac878a90f22bd59186184938d91125f49d88694d2925ad392665454502bc47cf5186524ab10d2ecb78e311f4cd590ab49c8093b2869688681528f8711b228ca197638ca88c5202534cc8b5122176909335644c8a724ea789c82faa3a62644b88f52de242808bca0e314c288f97f5247188fa862c6a8890a9e2e2998c316312230ca7a5a53447d390b9a025750f5642668fa8a2429da960e31262acc2a0251cae88916a2e238c5fa1a2ec968ef46c928a78bb2f2334ce97320228ea48a794949c0a317e30cb5a02a78bb1de8d811e718ba90d12e5f8c315e29c4e8ef2ba8d94917698883959152525430bc889435451470892925f44195713e53d27296534989ea13e17655d6f13b484a795108924420c992929286b52536a654bb85f882122669451ea15290ae22965448d95d15650ca28cd3643d5395045e417152cf52d62d44f92d4e4a894919a15d53cd58b1ad659c489712663644c97927e23c7a883a961ad2505da72ac85acf52c65650f0a896320e8f8a70d6514a68d9332564a390f292a18272b18a32ae54ca1969176564a2a3e5c43d54929e80892a7621e4e5271252e2a085c8992a44b430c225012ac2ad4913e43c58d250c32eca6933125152a086694920256461a9e17643c4388f286264ab963202292a0a760ab58c929490b1b8a34d3b29e2bc3cae28681864785fa1a28c5499d1a6a7896a3e2ec524ef46d65)
(br 144
(k 6 20 0x85334aa95908d494da830c81274554a48409867a84a9a2a091f2025e4535390f212a548a7a621a92357117e3145c85d)
(k 9 33 0x34498827466a3638ca18c750430c52ca743c2028395609393a614a291a3346395525a8684a88795e548bf18a0a4a7a8d9951120c346d0113d334b39431ea434ac96a29a43d390a498631c7a9791b22fc578cd152928b923e2725c447c6142e466a3e194334b50b91ac214c316962c87883a769e8ef5642e58915923ebe80f6ac93b534b58954342c61a29c93f28662ca6ab25746550f3aa19443da536a4ed31057a4e53c1434c4c296751c4a8d95ecbf9552ba4ec9e85396b43c5c9715d4b189f272674c689c8ea55c3c8559b22741a29caaa156699332ea2d6879850c69564685aafa5355924e2d6618aca767a828eba86b0ca43ca68c3564aaaa20af2d6172b18c356441d2711f24c0f630eab8911a629d5921e24c564c706b2d447d631869c88791f286316aa9772c62a57910f6ac8694f1274ecb89515941a247ca79755649889896a1569f88f90d2bc23e9c8b55944e55127621e9e97115280847c41c868c31a255ab221ab5845049a3e174619ea21e4085790f1ea5449c8a94042f26ac80a3e4e4878c31c6554a7a8e2cabe850d0f312594be9674ec98a8a26221e23e5bcbf266554bb8a929aac8ef0ab31c5554f2a216a8090730a172a288faca23eb893b186a584c45f90d2ca364bcaaa34c5597113130ca8842a025cc328ef46c0ee20c2e5072ea3bc344f516b2bc408c30b9272868b389d194a7820cb9156a58bd9a62555908529a548aa9832de4cc499012a25c53b28629e8da5a4945ac9e9730778913351b13d2029d8aaace50c58c46c8149c4949dae221a28683a5a2d641c668af0d2a789290d5142ca5552727a2541569390224cbd97519a2d5590b3a4e9c861861a3634c4188699a41ca18c751c1c68d83a97e0914f4ef13e51c92967286514ac8834c41892ad2727630ccc95d272564a39713d45c54b50499)))))
(br 119
(br 141
(k 8 30 0x9e89da625949691f2325242c54f13149c2c4d31413143647190d22a4f42d5310e634cbea6a525570d2574748b12661228f97325a5e45456524253cb483aae22a42c53b18a06cac653cb297e2c44c53b13549c205491d21562a4c504799a5ba82aa8308b5162528938b12e42824d45c83e9b232e8fa62234be92d2e22829d85aaca1351f4b10588c25b8a489da9e99828cb52660c24689b8fa282988b189b162575350d91123a4a513347ccd09b0b5504d12ec2d44e8144b54d4668a50ce09b3645dd1f0a56149689128c1d8398a513247c9d9650a36a44895216a5c89a8a5051b36a08a927625c3386323428c5c9412763e8a78a32c699828c4e96e3d84084694b1dc5c89d146364a987d23e4b42e8a6853c972322dca89414cc519632624dca591f2942d4ab873292364ae9334d4bb0a3314d7)
(br 113
(k 8 30 0x69a8255d4b1562a443937172464a292524e214a492d23e33447d4716b13327ca50b91524d8aba4228e49cb115950c19d5b0968f552c3d8ab29254c4da9a1269a869a761863149a8932861ec538bf1a62c45b85a98e2863f8969461062c4548a313e34c998ce25aad8cd8a30d6a38618a32ad0d1191263d44294927647c4cca51a61a658869a8e4b490852a4e4885889d93146448858a4e4d496a7213216a2ad410830ee528b8a9225a9a84189b0b51fc9f0994e4334d328e2c65546992628c0e6618c72aa2e4b493d22a4849c90a2c507)
(br 105
(k 8 25 0xd22e4448e933a334b99532a2529491323649e93928a11e3a428e1acc30ab2744d82c922126524ad93d12266ab228e988b297613718652a7631c6c8564bb1221b4b90b2a76564b12728c8908f50b65a46c89928a4f49c91a242525410f50cd52ca19732a62245893d2a2514b29494d4294850670f5274638bb18a26a5c8b1454b8a9e614a49a330e574bc8ae8b954c988f50409eaa386c94e292a193318a214aa88d26a504a29635342e45d93b1628f8525651635642ecc314e2929981d53b12a31451496834a32528cd14e16292ae216225a494a49632429d8b5a6a5dcac9316a422a58b362662d2524acaca0ba5c9316344ed551452765653909b28a4c4bc8224a54b48aa8213b484b189f5350d)
(k 9 37 0x14a2ea8c8c72d6624bd9412d25244654b09d1c43594a2545a8d4ac63444b47d2ba5549c93d10d2821f4b10b15453b11924413353cb18e91225dc499495c4b299a04ed65295192e4524c388d0b259c478cd0fa4f4ae89506ba6626ea889ba965249c93d11a5753b2aa58c68ab22a24b54d0589594ccbb8a32822762fd631a233483a4214b2d43382a29d973594c298d2ae574c397912a484cc92d2724f4669554cc92977153112b18d147c58c8f92d2b24853509d11a1726b9790a95051512d1154d42429da1a3454308f88694a9993728253c5052519a344d59752a210ca6a8a11960d310c70670b631c2952516224c21aca2f64b4bb12524e58d3d15b24aaf8b2a7e2aea888a8d715b2c45d8ac9632a29a93921a214a489aa5a2aaa08162b9a769388695b5345c4c289da4a30ea495b26a58ca6945282176968851ea28c28c9b14e11c5f927295331591710bb4ecad94f1a2574a48a314e8c97728a504b188718e4e49894d27e2769388526aa584cc869252aa5d4bb17e61c93852a962c42d4ae97524aab8528bb2823f8a31333d45f51515b4d463a4209d24c5295b17621a96893907524524a39634844f486a761d25a48a9351a22452529614631cf50f52c4214d750cc3))))
(br 131
(br 113
(k 8 26 0x6895e8a95b23228ca68d321e0af28229c5a885344be86d10f2a42786349c2bc9329610f2a4688b7296468344ac8952825aca194515b2a4af0d62046294b31c968ae88d0af2649b127049c651a68c9323148a92d24a5c8b28aca8224e92a922320a315e6393312231455ab2494cd10d0c72e51f0b294d282868a2a3e21a92863a321368788794d14e5049989d25a34c4355b52429c5793721e4cc95035a765bc4c94f24e16c9989d2b613e4d95208356d4709388ca1e63a0214e54c5a85513a34d4b10d2ac4894a1492352105b8a0a76b391f1462664f8a92a618327c6198538a664ad9432a618c5496b12251c9b96f14e34caf29643cb14b4518a52fe5c4af92108695e5588728626c31d4b1722deb58d321e51c0a743c869272bd4514727cbb88a8879495149692624e2ac4f99a2b2998d58ee04da1e70c6694f1565792524e4858b16b47d35)
(br 105
(k 7 21 0x28a4351f2a24f4b385ca5a594aa962574bc95527224c47d351454346c84a9ea292b28b94cc3d4a285554f4d5530af1722051514953450c25a3d56710a5a4448d922a2548116751457a822422c43349546424c3d49a92aa59251392640995547508f9ea2e54b13520cc7)
(k 9 29 0xee548b392a0a64f93b4cc4d4cd0cd5944d414a99a3e1d4ae9191f457814a418ab0a50fa14ab2ace1d2b88d91352e45049a93e998cd15e28226a99a4a5650d14923e594b50b50a5564c712d5344949a94d2425648cade13b2ce554349392d2544319792d64e82e4a8a664f8cd28a574ba8c715e14a5aa1e26653431d4150c4ec9a84cc29a1a418a316a24458ccd1525bca190f1b21a458caf2425884cca491924250ca52e63b9654353b1725a4af9472f253cc1899ad626a268529472c4b19431211a49d10d3644357510d154ae8432a22025785a98ebd84ec2749d94f2f63b90f11a2fc6c95d1629989997260c565730b3a66a19ab0998ee4848f96758cba8cd2a225a638af56c26a4a95907d2a49d899a8a242a18b514924ac39ab19a5d4a895d2c631d4b0515330aa21cb19726884c818c63ab23d4a68a6a4e3d8a30af2ec435491354b418ea6a324842ec35a8218e2eca52b62f61a2939211ae1467a9562f617b1328788d19a1d44798e59c318d712225a5d8bf1564d82ac99033a4e264499712c68695d0da21aa285955914a714e49bf18a6d4d589334260c8c93931a2ed2d0991dc122aca02132a893d15914d08f2956512756c294810a54b45955104ca1e4647b31c4e41dc62a5aa0849d414941322e45aa1a12268a2a9d818c2049d4342343f0f22445a86c9464d45784d8ee3d4b113b041936969390d229c4c89a9492742949310a49c6c8cd29a0ce1765552d1264d47aa4209ea98bf09d1874642c9462821ea9a94d25a484419631364f8338b293a8784f8f21eaa889c8a0946534ac9191721569389aa1e21e2ad530ab1dcd14ccc3)))
(br 105
(k 5 19 0x1352368f8b399a8693710e51c434c72a6534a089b1222b2908b914e2648a93f)
(br 161
(k 8 32 0x1d4043a6a5785189b24a2045a85ca6a086528b286929a2046b0b552c6898e18e629c620cbd852a760ce3649917229a428f527621c2e98e0c75eca693b2bc26ca309614e4d46c90218e5a85788d2ec2ec20cd109c176468992a252c4884c9a231429c9d0c72d45189e0c39361c4518af2964ec26c6b0ce6394a14a2a6b59c61a20d6638bb06b2bcb18359c6b384d80ec9b31c132359a221a5a86395e9f9860c71761aca38670e61fc3d8b530c4184d95e0d930ca70af2443d4a318a3181b29a9452924cc4e94e224234b924e20cad93b18a2ec6d0d126a1327a94d14a364bf13f1ea31426caf1a2214a49272623649d92a0da09930cd91ea588718c70991ac928a99452c6b28b514e1c65c85391a10a5189a9622fc6c93b2a50f24235ca08ab)
(br 147
(k 7 27 0x8788543c5793d2c659c9cab6454a08594a92e69f88d8b290aa586d1622824a887887a1aab8f50a995e9a89aa5a2029d9c626a31c5391b2f65ac9993b16a23c2d54129a1365f9a231657a1e20c6288d97e52c5a92526a2c44d4f52d64ec998d925a23c3197b28230ca313b27c65cac9ae53c908ab)
(br 138
(k 7 31 0x5789a87321e4c8264b95fccd98d2e214b4d4c313f5542bd3b28246c1328da027184d4e32365185a9020b5a7e1e48c98528a2e44a95338c9a9672422ac8f922157564a994b30a574ce9652e21b44a8c32762dce32646889d10209d43cb894b1862e4639011229a8970e34cc4d4a31b22fc5593618ea78879ea35c588bb)
(k 9 32 0x8084c4a94fc276b289d9522e54913b0b552491091574554aeac651c434a3a6a8d886a724944348313b59c2ae2bd0d26e52c9f026a4c95e1123e89a94e24a5f8c5102718b51762a66b86b8e924a46d3309928c0d715e54d1b13338d351355f4348852542545d9b226a5884e93510a314a68b116a494b193f59462cf51570498af1ea9a8d61511724049ea6a52c629360f54d54914918b3d5330b113a2d45c8f666c5d84cd4b53421c578972ce16c428c517e5193e24a4c49a82d9ea2bcab8578d654c4389730c2362d54928a4e49e88313230d3b053a3654c419650579492944c89894e18651851af25acd71534d4928a6a36464de8cd14e2e44a97916a654c28a335c929552724d4a29634cc46cb106ba365f89f06693619a9295b15b5242c4c31572b69889886346ce30adaae136c5973292132b58b51722fc6c8529ae5ec5dace09b4c456c294b54ec9a8a72c651451a6e86a1e038ac68682bd5d5144e8811524945c9312964eca48912665581367ab1667cbb95732a244a28358f509b435590f64dcad91b29a13526c868c328e52c4095b2928793916e7194d16a25c5195317e9889f9260c323687a024b4175564b29328c886a3e2325585aa82236a784c54d266494a288f13e21cb28f51725646188315659c5a8974ec5d9a213204c8a5a6a6698b1a221c628a91352e403e62d4b2b698830d4d1525245c88121456c4d86686b1724d4b28b5a8a29a34ae65241c8c32bc2e44a8b509b10a2045a9867a9c62ed0f0b394d26a0395cd3718a2ca86818a4a272218df8aa2ce16caf0c314e56d4943c5248685a8c314e54d3108949443c4f1d415b1e4b2a1e5342193f15e8c8ac8c32a29d957294a792d156504c70998c3272334b111b13b5044da1a2e4a693126a29a8093f0fe31d21)))))))))))))
(br 133
(br 97
(br 131
(br 117
(br 134
(k 8 23 0xa12e47494953c46ca3052a92b78a48408bb28e22ce924c53d7f0e9172af87493e15512227ce94fc4fc589432ce57c499811ac4fca189aa824387499a2fc4ec2ca999d227c5f90a1413a44cc5f96f29a5897528a624669432a21d2a4ae628211e468528b14d42455513e2ed610a4a6650474a4228a4545f8b12425257909aa2a26a8dad222a29290965564584aa89da6a454a298d2429382f25f8ab0ac8ea4d43e96224c5e46110a2dc3b871264628589022845285297228e24c508b114a2044787713e519610b9484554a0a922ed2d)
(br 104
(k 7 27 0x12f5249392d14219ab481723294f5647a89393a15aa08a128625eb49510bf46c2829793b0f249d152642929789aaaa1ac3d54d0b24cca88930cd56421c9d0f250cbc8bf0bf46c428ad1423a8b391b2b249c8d0bf1d45189918e5b46696129e939571822ec5384c95a27459c5f8b662ca184caaa5e449c8d2d23d44994d40428521)
(br 99
(k 7 26 0x9393f0fa24e29aaf88b2b24f5290ce29c608ab0baa49571292d50110133459c8d13f2b2234b699d3165bcb99672c255cadae22529d83353f2b21f4b996d2b648452ac650c23423d432765d850a2a22a5c80f2a488d22a5049f25e8b89793216a285551012862b2908592aa2844693d22a334ad)
(k 9 30 0x19a3045c87d3166fcb589335e5c4aeafe5c42e8810ab62c4887d1722c67493b2da4cc4ca7e294a8810a29c7a98b0ee9f8bb07923c4e9274a42ea9e2529794107487d5fcb893d2b22449a9691755cc5949aa82174aa8ad172a48ab861ce92f24bc4e8972be5ccc690117694a9a16e5c45593325e54456829d2953c9a897176534a0973126555451270b74f4b58a1276174b69551325d4b9a5a0a54d56107728c3a4ac8b927e53c14a9aa9257ca68851425fd6704596a4bc4ea2a172a385292714327a9488714f23cce8772b24d4c795f27e2b24a49e85697251c2525293e2b2aaa5a2b24a44a4a12145543152d50450d6f1552b297824e27d4d11e24e3081e52910a5e4afb0a11eac9c11464fc56d632941d5411412b423c94a2a1765c95552429c4289f235210a3a2a574a295919a214908a126624c9686dc8f58c569870b128e2b4508a519a4849689311a3386b0832c616c199870be2aca388d4fc4859f2fe08f4b55f2522921954b55916a5a47493b2e2594242a39732e29a89aa2a29207a29ca2935294295591262ecb49212da9483e9353340d5551150a14a4564a713a1acb6896ace2e49927c08d27c5d8a74d48a845a5a5249485321c2924f8979222925d94709d59c53cad23609f4d53b167149185330614b44a424ca49d24d4969594844bc53d2926a29e42890a9226ab3ad214a2929783ea52252748b119a46c4bc8727614e99afe4085687496a2446988303a92f4d4968792424b822cb521c1d25294e29a508528478bb4d4b90991474d48d12110e1e4c5097a6a242aa99a14f27c5d92f132314ada523ba2e2522b206927429491156a49650a55fc669710912d45687117225a4c96112d132aa93e0ea2e95b0a551c5885889a5744fcc59ea322a189aa36454bf))))
(br 113
(k 9 24 0xd925c46c165594849d89e90e44c4fd1508b1e4918b9123264979812764b4c28b528a5889913b4545556527a5045690149c21aa08da236ae8aa92f1162ac812ee5f4b695930a1dc2acb510a1e4508b94854909712d49ca788d13246ca293b1275245c9474d41632aa11aa094e48c244a117222a5688096e93866a366882ad411812b2654bc9710b55a42d4b10f20fc5ca421a22d2aaa6a264afaae0c54842e48d090ab25149d9154d49792327c4bc4b9010f255c8991b29424c4f97f2be264529432762b46689089d99a264ad94911e294438b1336634a191b24e4b84f49f14a5fc9197329256ca18b124e9a92f1b23052909914108f06f2dcb687922a514b98970fa265292461325393e49c514524754d427a4fab214248c8d0a19832da33496827c8522a4083a8e219a4ca522522d9132aa504ad12d3042649092725a50cb19720e627625eb19270ea5844c8f22b2898cd26a434a50b1a5a27a4b4a0a4e29aab943097abe5bcab89313e554a694352448d5d12933456521404c7)
(br 105
(br 104
(k 7 23 0x15629c12c992d22b4508b90851424684cab611ab08509572024cd4f12d5b410eb38bb3d44d4a7aea25ea48ac88f1ea2e4808f225a28e9a9492aa2b4a315525a4d52b05b9325f89aa361694d4ac99a05d9eaa0a26046ab29aa4206929c8d9330e622cba8bf1462eca489d15a1e45c8a125648515)
(k 9 30 0x4a53f1065fc3584b92d1749184704fc972c45b8a484b4c52da949552262ae524b4ab24086291e2522048d0b90c67042848d12d65451893295211152264f4518ad05d2529695d29223c428f52fc1265f8499d225c33881246294a08748ee4c829a1e54f5cc4389f88f55c1f86f1565a497840a5a5fcb78bf1323d4a29494d4b28a78ad06b0fcc38a7ab22ac4b97f2be2ecd098f2aa2442c48aa422be264b79332e64982c521174292a7a3613213258a5a2523345c95f15625c49856ab227e90afa29e17c999492de24c2c5591722ec55a6a27e26453d3551c95811cb112d3644291515a25a5853f2922c24683ba42132af89fa522ac5d8a109717c2842f9631222145691353c17c670732f64382b45897e3348996705951c9aa564582f94a4bc0464389794224c4589092e2342ec770cd46c529330bb2dc5250113f51c5fc53cb708359c998971595545145ba022f8ab92d44c28a5045f4ac59caa821c294e92849f92f53c4892b19a9a9028b83b86c845a565885894e1451dc37a6a0ee5b8a5052916478a095928a5f92f0a10a12929a85093a594388c119a26a5c8c525a2146c8da2664d48d92119a4fc5652d28a50442965292aa848cd91712845396525a1546696911e304328c50a14d44289a94552428a5d9711d21944291a1765284b88f1a45c44795519a2ec499221b260496a5640a1a5ac498c12f25dc478a70469ea3aa526046c8690a112627895a2e156a685d0fa4340ea1542088b25656a5a2ca91856ada1672469789494925a9594a04f14623d292642b51306f11e808504995544ac4acf54d42b44b5294844fc9e85d22a11e2dc8aa5e44ca09210ee48c4b94d26a2643490d0fa24c6c83eaaaac8264a72e4c7))
(br 99
(br 148
(k 9 28 0x7913d28448ca70e21422c8528a71f45ccb507915c136529632e6264d90cd14c08d514bf92d2ca1153d1ea1021a4b519a1ea558b38fa0e2ac84699511e528b8ae62b28b82d57f26a674668bf982938d619a19a1e5675b42d4a493d24e4d5210668fa2ce5294611e504142b395f2e657460caea762d6a49173022929383d4ad9650e4b995f58c6b28a1468a8b3aae2b21d4c08b50c25153d15948413e1d430ace56c9788b33455c1e41e48f0e4519210e20aa9e91519a27aa288b2820ea60af248c11e164790ee204a704f88f116334ce85907e1023b8d645c55d792463056d050ace4c95a25a28cb794516a58c58ca7246a18b393b2846c8358de5cc3b8970b21f4d996b4bc4589aa7a0a54bc9e9352d64c81a46b30425e3596a13e0511ac6f29255cb98992b44bcb194527a5384fa4609714e5ac8aa5eaf8a284fac66ac919353025cca4957116d78a296f1634fcab935246a18528234f5342264518a506b514810a529c918358a34d4cd05284c96a4549a8519ea5089b2865b4919261492e6b18b1a8690a5602983b14a6693e1423b94307e19a2f80a6529154bc669462425b84b92326c27c28c8d13625ca712f2c6b789795a1151025088b2ae2b49195926a4848f2ec4d44f4f5282574b68b507aa5a978509671562ec129910a21145b9570d6a2847ab208125655c5b9ea2d4ad0daac69083c84844f126524cc8a74bc8b8b388a104458c2a46242958aca6a50ca084b88f256564c089311627cb28f51325194a16a13e7a92325e26c5d8a514e25c5b87533501)
(k 9 26 0x1595344bd2d27627a0bb59d4d16a1ac564a50a55b4b082b2bfa4ea493e12f4b517028527534cd04794a5c51314913f5e52104f90249cbc9432ba48c8689e91a1824c9210a52d468a822ae5cc9d8f50616242e4d92821ea3a93f12f6cc284a510214a14aa08c14b44fc9e8f225aa4896ade5f42e4524a54852b0a693f28209e96945264214792922ec90aaa0518ea4c8d91422e4908bb2921025a92b45459c5192b22e12d59c4b88b2ae534919b24092b294ae8898be164b48528f210237895a921491a521097a82524909132aa25ea28d127c14aa69424f46689096a3050102ad4522e469273122ca4f54916a27a3a85a527554524a507527a4c85048b89324661d2f40449c49d0121a102b8917286264aaab23325a45c8930bb56459c9f0de0f2358aa9ea25eb991e09e2de959550be27c5d88f28c28424d014840a127c8d16a544528993340751a49f0f22e43794911e0ea4f52713f4553b4d41651e4a52764f44f8992aa06f1dc470851642648f1494541843f1132424683a89a2567a852972284ad))
(k 8 32 0x24e9a92d2924cc4292b28e2345584a4974fc5684b8de13325cc50832dc48c93ace554b496b2e65ecab9470d24fd3512209193319cc791528e9a95613a284970a30d2ae851a421424984cd352dc4ccd594e1465684044b902284c509493a1e419a94ace284538c54ac14e28d410a34a5631413649f09f92e12eaf8e610e0de5196216a3149a880a528d856c6684393e2045556f08d57ca28b189e939210be1bcb894112151c9692314626a95860a6613f524b38cd26a2c51b0b15e42345189713e6ca1a12e093a6a1c49d1ea56c899631b23a947236174564b119a2d4bf04094e1e426a1e45593e5182d8e620c28427cab21c1e45f0de2826c8538751563b8ad0692fc4d51b0cd2dcd1)))))
(br 117
(br 139
(k 7 20 0x1e42cd352827a97f11a12e588a394912e2443d55753c525450b145493a9a74a6a52446c8d31a5fca2874a822941661fd5514e4cc9f96214f16253ac62cea382e54b2c2524c597f2e696a1a0b50693045593e25c7aa522ec2c4948b31421428692715a6685d89d12e978629292829089394726a25cb793b25e3a49090e28e554c7)
(br 93
(k 5 15 0x11e444909731d268cbd863206434948771061bc4f94f)
(br 99
(k 8 28 0x2825689093514348c8a94e2420ce808ad1ea4ec9794a13f07927c4c8770c2b389695a88891aae286948608a0afe554888ab93221a2983fa8e4a52712f27a4f88f28a22c9693f2be454939010f54c4ad1261dc4b96919a1f42b4a70933441ea569820f225aa49212464c4a109e9232424549f2e42e428aaa20251c9888093149c3f85f27e4c8404a513d27e1dc9188d2ae65c4bd312e6214ad9270f221c8a9212844c87d18225c2345295b2ae538a4a86949c602d481404ab88f13229c2797327e435272e2554b3)
(br 161
(k 5 13 0x11b292444ac98d22a4c490963088a7ea783aa8e29494897)
(br 75
(k 7 21 0x26a528b1484bf142594ab89927646c8a92953c328f527a20cad8558532b629e1dc56cd392f076554af8872fd030a711eb982c4bf4f41dc810bf20c282818b521a21c429492524448b14f14cc795f29c418bd89e21c5593b2de4bc3188b0bf5cd4706d10d102a78670a62e4b702996e5bc1dcbf11657c9e95738c101265551421bc4685096e59a4e1492422940eaa49214045990d2525f893a223d4178931462849d9570ae1fc7193e24240d71)
(br 95
(k 9 35 0x6e414a2645c8bfa065342e448a2214d0d0529354b4b09492d651c5bac6122cb888a9e5c4568710f24bd3f2e62427195b03ba7e2dc518c190e23cc89412ba1fca89352421743688b18a2cc9695f2d29e81225049a9712da2e4990f25847192f2b69f90313f4f45694f16a5881ac388e32965bc9995f2ba484969492e64fa521494a45290d3a4316a388725e5545686d1624d4c08f52c64a496a3606d59c4a49f4048a810a969354fc3a9a213e4e8459225cc558a30a616e1c86114e1dd110ba3346284f89929419c5194718c264750bc8ea3693d2b6147264e30992cca08710f20435551b4a7859564b496210d555212520791d42c84e9622cc418518c6292439a70912ac26a34a822b2388b51414b424825eaaa6a51453d4116a5b4b28818ee4c9691494a50104ca024b44b50d34409951c2749f0ea5848aa1a29a52848a4222c369491661c4689290f2504850a52b4244a484fa9a264202ad9492c25bc598772ea6e4a592f13e103404b087d17245458a9e20c56d4d2ce4fc8d88728e9a9293a5270538791a251c5b89f2ce38cb98ab27e26a0aaab24e8ea1744d4b516e51c9917f3345c94505d2152718a46c7a96322a0a4a7e7aa522b531)
(k 9 32 0x4d48691115aa78b124247a922749e88d1024a45892109a61c509111212ac4345309f2423b89090a51459c86935334434a31650a1404c10d1132274e30d12b4306202398ad0766bcc3a9e5542746f14614c1f94d1561ad0315f16e2b55b0aaa962fe3447912933458888a422aa818e94fca70484689223044c8b119a4b4518530a783393eb985329a23c55a061323589690356c484e329c335111163f80d629c4c93e13455afe13e3b855a7e2c4418e310323c88850ab620621428aaa13a5696600f27194923c88a6a4fc4a57f27c62a5e1212964fac617f05fc40a5a53877166234518b516221450ace4ec909110991a24445995a22c81a4e43827a478f52424fc9f2522c4ad93318ab88132a792316e604c79ad1420de63c56c772c228496a1a52c2824d54f4f453d490d12ac4f82145314265cbf86b2c22b44198f2e655c4f9d203ba06ca8d110652501099a1aaf898842a1a718205030ee4449f89f484a70c64ec43890a5e22d47)))))))
(br 113
(br 135
(k 9 32 0x16b17e65c948d914f17513a5a5671265dcaf93f2c669c3d5112c4488589822d4a4812ed38ce9e87f15a15c5dd7f30e29432d4d2fa1e4c297525e32c364bf4ac4bd711ea404b09552922469e887172234a58919311721e47a94e1263d45c885122614a493d51453d650524b290a5542ae4c8633d53d29e1ea9884e99624c6c85a92e6dc52853b2eac894a2a0e233421c4b8ce0ce1e45f9322849488104b8cd55ca50bf22c29c8f1b125e5245f9972d429c4b9262522fccb4d416b4c5352da2144895d1692f22ceaca7a58410d4917253c4b88b51c1ea9a93d17222c8a979292292488d90ae25694897025c8a8a54d55719623c7a9971226dcd398753ca394b2465651127c2d233a4e1264c46c8f52c25548085f95753ca185d16917236494961292454a18a1a9e9a89497718a2e2aa95f1225648096211e21c9495d1722352307f07f3652713d13219a94943122564b692744449c9494f2225248a93109eaae2aea78cd16a3049899711649ca48934d425c25d111720e6ab94950d2b04f5574ac4986f2e65ec919452625fcc991b2862345888761c23ca50c110a222948608b1204234990b124419d490cd2942649d29cb316504caca4c4c0a9a49c4acf50f2364a484c9824045686c8992925289ea8a45452c2e4499691b20ca4ac994bc4381a52b6045cd1516150c264498d90352865cad63724556512f2fe23d270695253505386f33a2d69794225e528c1b025644bc930b9a6ad786088225e8a8a490e0934056514b25e6684396748c57452ada29649cb190a18729cb69972fe60c5096b33a4553f05098728aa695133a4fc3c898a5e9589896b1424bcd94a41432e53d2d60992ca43947092144b797d2ea1729a9692ba294aa8a74bc4aca699a15a3189eada10e53456a921c55254b09ea569484c95948c3d51524e8898e031ca1961236164670e622c8a95129e2cc3c9422741a549087365351222464284c9722b4d1)
(br 99
(br 151
(k 9 26 0x24c2e87714a2149184310e0ea5345284090a4454714d28221ca4853a5248cac853a963644287319c2465389490a6689497324e44c9d8f52ca17451ca510a5e42c9412b21c4b508714e5c807552d350de21c42ad2364c39792be564a08b95541f453867102344608b72e223c7f0a126c2464aca7086554479131821424ac790b507c1749b05d0791d4b70c38ea5282e92b09b2d47f0a121c5c9323588f0ce1fc4d85d2920e66c88526a0fe2143391a52c2d45285d07c2d452ae6282295230b70fa4f41363aa6a3c837a260362951103a8ba3649910e0ba1424c88711a4446c8790a1214cd0b19426884ac498f228e1882791e2962346713d4b4a703191a5cc9d8872be0fe52873296264538b52e49f2865249695b0e244c8a92b3d45093d26210e6684528a094902479571a2ac8379110fc4a461c751fc3443d52950408655d292824846152b2921cc898872e61029194b27c1ea948a12465944287a92322a34442b2a2b28895b17f1045c5131595bca182185ba52a491a1422766691126427c4788d2823044c8d129c44451c8d2e406a4b54924649ca293115d58c9f85ca2611457d8528e13e9594a5684f45b8a526256d2917326429c5b19357c265230f55646894b126132868535574ac14aa09b21294b45b89329a27c868d116a3049595152458d2106ca4e55cb88b1a82544a58a2a5a524959214d501)
(k 9 33 0x11e89891ace2d69595d15955ca48aca7658c4f52d08d484116958b1a429a8a686cb1e4b4af9552865249d9355942e252d672ae9493b1ac34897167334335232c256cb48d917217490889a9a4342354706b2945c490a862b227a94a6201d4ad4f4599b5182295290c6544b08b8a864ec9887d24225ca39131e448c51d3d4d42055504fabe5c459d232aa4c87a898aaa8a82d425cf54a45247a985286554a3a7a2523a890a7644c4a4a525a5048a8669b295a7e13d12952c2e9132565553f13f0cc9a915033461cad2c654452a525846c814a864d4c79a70ba264a09472969f9152aa40486896a26d7895b3608b4ad5f12b21cab9735fc55416e29a40885056234752760fe4cade4a4538a089aa522341d4a513f264a693b0aa8fea48ceae607f4050d5fc2b5470990b51132944c8c115948d0111a226d38aba9a28e908ada7e4ec4d52905b8ea5343784ca8251442aaa1452144c4a12b48f04790128e6bd7f27e1bc5c8b315a2024c52910e0de2de4791312968cbc8479325084710d26a4f52308725c5304794a1424394714e2642945d2b628a3c8bf99a20229565101434a68809415542955757c2feaf86f28295a4e24e434a197f2c65549d86c93d4b451d5729209f215211ea45419d350a38de958a58fe4a511))
(k 9 25 0x1672421e4568910994ac5c8968b61fc4997704e15c2564ca1a2565984b52b21a46c658f52c42829592d2b227c9a9212362267a8cb2922569492e12927c5994a29a256888558d91729a9630b34045688692b4b49e859a821325349a8b916a5049eaca07f3649e87913a2b42c9412e65947503649d28a1f4668b94d46d0915245252911121a22247a420772c4cb0b325652a4e0b1242489012224a40de2fd270fe668f52e2574234888a125a4a452a92166345350750d1204c12860d1244524c114a26466947252958408d146c33419a42935594244cb11b2c425c930992849685fa9228a2c4c14343441d4429024540f2ac92d2929a8bf1322e4528b32744f94e25a1b411a264670fe4549692314712d46c24c992228683baba5c44350115a5392908a8ee6c8889822923444987714f2845287916211117e869322e449c8a9b29a85245091117e4b49f8791724a4a74844f8b525697812e2629d929484428ad0aca4ea39710a0a42405492045c8991b25745f89e89192113144c658a127652c9f2c63648da7e28e0ce26c5389d0692aa14e5885a8ee3a85dcd92641dc3f07723d270991fc5244b8991b250421d690a11dd0108089d3645897e352b889f93e868404812c690a9e61c3696b2f2654b694514a2e44c8f52ba1dc6c94b236ab81328089d0ad1cd272cc1fc5643f88d25a44ca394949c5989f17268829ab1a7e43480929304b7)))
(br 129
(br 135
(br 136
(k 7 17 0xb94acbb93317e5b45e45ca9e62452852ad2167534ce8652c22fcd90b529e31cb29832a258cab93b5642d29594b266594c5058d2b2ee9794f29651d5512b32c4bc65d4f2e655cb1979266594a394b2b259d490d92769389913e334284b112e624ce8d90b12cc364cb0aa93e9789397e1722d24c8fa0a353ca6a929589e94f16664cb596119652431ae623d35)
(br 152
(k 9 30 0x14f14e49c5194b25e0812d628cb387d12e5dc99166959c915d5e4b082955d5cc3648d12f24ea48cb0b3927264528cd1465ac358c725e147264a593f3966e44f88d29e2445c86d0b218ca49270d1554c194e32d59032e4c8b5aba5849394e1bc3f945196958b91b2246ac9492de13d0b5172ac8a349cc38632d615948ccb0b90fc3352b53c6bcca9cf14f28cc99b72d622c4bc6b38e4385aca32b227c4398f25e4b84396629ea597727e29ea386684ca5e27a5c85c9b2524ac94b28e23cc74d40b2294ba951266554a594f10e2e42e96d306ac8930a54ac6c8172514aaa4e4f8572ee2d44ac9718724e978bf8d914a584b98b55343645c9691741015ac990ce1e46c90e04b93e4bc13aa788b2c6b58aa9b232c6454d49cc58872ee545592964fd350595f426a93a92065a9e21c5cd6330213eb094d11625e5d4b08cb4acbb89728a52c9fa6a116b386289796aae852afa332b4852a92348aa9a25f84ac23d4f3723349f94b3825e4b596932a2fca293232a53a9e3062e55115558c2658b09951453c9b27e334a594d1275fc264c728e09953c8f09396b2a2a798b56448d6116f29e514a38cd296b9828c5c947544a68cd2c2dc89392b2cc12f284b9aa2b4a6a32a688ac85192f0f24fca394b2a260c629551a25acb6969205670bf32c26aa78a32f230549095a9ebeb1209953c5994b27a5ccb696b2c229e5f8590bf19a514939330d24f44f56707e33259c5f97d13e97a5625e2fcd914914a2ba6c91a2babc8cb69c5245dca4a6a4bcc782e52b5f4a594711e5653b)
(k 9 32 0xac829c2ccf548cc389730a55c9d9691231a45647a8590ba2b45c93b4bc938b194f24e204c516a588c712727c0ceac92b2d25f9650688c586689d03959c5197e31ca28b50bf1952f2be2caab8689662ceae89b29a0bf59c4b05394516a53567204a3832a9eac93b01d55959cd48ad1722d4bc95128a27e68c5c86d1a2574a8a9e918598ad0b33d49d9330634bcb11234ac204a28c724c990a15242aa52c5d52707d48c9e87925e809450b993b4f42fc8082d52708b06927501264538cd13d2049f8d95542443ab3a29e3e843a46ac8ac92f2e42fca79af382674aa8ac9b23343e8a158427a5dd232aaa885fad222e52c9797f14629ea689994b29e5993b5242ae2c44393b2cc9f8b094d45d5935e554509911173166bc508f23062fca29552e4595b7159524cf9511af17e21cbf8a752c33a8b97f3226bc2b8a72ae52d972ee61d4f0c1afe998a4b2617e3588b8bf26c64c5f99a5ac29ca30a74f4117275732a22c4668974bca39ea0b199d1d47a97727e55ca48c111a5c45898b166ac969306658c713d17229c4f54d0c65545185a53d2e213e404bfa9a202a28c5aa24c8c58f51723c97709925c5159d06698e6c829d552fc29a53a9e29a2646c90149c2d25c4bb9272aa3d43a9326748089d1f4364cb03a8c75c4ce8a5142a48b48ba8cd31ca494f12e2c53b0f51721729d94531213e6c9772de31ca49331962fcb34ad35)))
(br 139
(k 9 38 0x17e4f8a48995254f1261fc9d88b0ba1ac43897165334f52822fed587724e17e5c8b514209953c599b206b3d4a50f55a43d49b27c5255b0a594ea385fac29a8aaace26a0bf3654f282a685c96319153c509222aaa284f8608f553c8d1762b458c62a422c44bc73c97a6a5845894b0554812b2978c115a2fcbc8a09d228462897962534bf85f85a93a27c2f87d0e930429ca129a242bb9af17625e574970a718325d5716517e6985f9b29a85f897142594b794116952c18d630b7afa564e996d13a5952713522cbc8c52942943a4aa9028da9e14a2e69a96605693a334459662ae4b85895f4bc478c14cc21c12e40a5e564d697730a654564aab1225e5888d0909592aa5e52f2dea68a0b422aa2b250499a92be899a9658449d6559c4984854f08f49d47023d1b504b69612aa684cb89926649c5889328e5bcbf858a6a9d893823c5f5751825044592e24eb1847b3611a5647f0fa5cc23d7f14f1dcc394b0d664d3515a17e5984babe46cb7ab626a55c14a9a8d319a31456aea55499a8a808ad89aa02484c7)
(br 99
(k 9 33 0x869322b4bb9551ea5152f2921329694b2ae2824052733e5fc2b511172538518574c3871075234688d314e3356915a11a60a5e54419a14252a62624b890d3641846c94944429ab48872ee57c4b8a315a222365492ceb585245094a3c80ea534a2a6221460880aa24f45a9710a713c3ba46294b487d08d34c0f86252311c6cac69783a90d0fcad858d315dc96829b3e4ec5049da220faaf897ad617c990a68930fe57c3e85f264b084d8a1364be84cae256ca4851a5abf81eaa3ad2525570a51115244c93d28a1b2a0a4e0a74bcb94ac10d4bca594113e538f559421a3d4305010ce5ac5187f2fe52caa94e67cab96f16a2e4af8bb5640ab0ab171262a6897092077294992842947d0aaac65a4a39452fa28ea88550825383589b304294f504d9325aa5e0ee29cbe86b0ea444b893d1821f47913d0ce2eca88f528a1fc2f87921c2e60ea29c4d8872ac26d2316a9785f0d6668a387d14a304c095b2ee3d4a315128aa489796b0d6364b94ac9693b2b252c9084d85197f4acb598f25e93a6a12324e016ad83a8d6484a71010fc569111761449d88713e5bcaf91e1414ac91973156264b3)
(br 95
(br 147
(k 9 33 0x712746c8a30fc959770a329c3b88b0b5164244e9046d3d21a504911b24c4c48a30c2164389752ca2accd08f5a43e84c4cd27a2744349885d098b1209d1b21f80a94eac89eaca27ac093a1fc96879116164b28c0a9e808aa9735dc5dd5b2d213e2ac5d4d418c4b1d41732ee164c88332b69a8a7054259790ba5a4d28b319416529cad97710e22c8692d29a28d591662ca2e9a21d243432b0a29a5545193309d4f4689a121a6149690127e0eaa09a72be9584041c9730fe25cbb95b1d41d52b04b554249670a32aa6686893517575135514274c28a2a1a3448513f27a26a12b07d0d0a62588508b1dc4383917959427c310ba1224051b173504b52642d4538ab091334c492b0fa0fa748de09f092ac9452aa59c1c83590a5c86684f93a5948692b29a56c539891565a57d18a21a0c192e8089d0fa2e4b08d90e9244b48b31564fc58495a9a9a8a6a5a202908ac8ab27e534404b56144054504e88b1569a87925a46c9f874ac657c908da27a4ac8098a5883c8564b1b06584b292d2d24f99d0c216468d551561f474a921494042749f2e65146ad211631d4405410972024342512156c5f535046c9940407c9f2b6538a494d16518d771412922aca69660391d229aa4b4a9594a162294ad048a9a2aa9a8cd306484bb98d25a59c55427462a9a27e6c85ca5a504be92109118aa4a5613327d6513f14cac84fa5e12d07d5b1492b511)
(k 9 28 0xa5534484969492da514589772ce28a2944f94d163484b083452f554b6888a9e364910b112d2950112f12f53d33434568809d23d4266565331565acb993e2c51112613e2e94d28269c809812da3d4a29630ea57ca592d4f41d2565012d234c5c84fa7e24c4395515a4cca0a6256c69c07929c518910fe528b12e24f52f14114eb583a46cace5246f09134258c378850a529c1f8cb2e227c458ee0a6aee979260b118a1e4909312aa2d451ace5345388e14a2b84bc9914e59cb48cb16b174a48b921c2faa89912821b2aa9492ba0c6909334444f4a6ada0b24c49e97314d16aae86d2d62624bca49691315ad3f02952f18ca70889621f89792618a29cc489f2922e449a8a60427e48449945222a692d5dc0f2c386d28c5a56d1964b83a5212d610eb19552c25449993d3025b45c94925aafa561714bc09f4449ea5ea799b31a5fc21cab3025dc3a95f1262947496d1ea514b18a5a024c59704cc751625249e97f0d30a314a29c2c64393a2ac25c7d0975a458b0e0eeb787f16a0dc92ec39725242c5454ac1622952165d2f03a81d5213a44b99713a5141d458ab20eac98d921a1554ad7d1720cc2c9492224fd2f16622c910aaab2524959014b5350528202a694ab38970b221cbf856a223d52f13622c368b303b8a54bc7a9622ce968989634d46584c53556d1b))
(br 202
(k 8 26 0x658978a6ac65141d48086f554cface0bda0260dd31621829996b2e64f43788f236594b592e1643690d29a344294ba9652d6918b319c12e8085e2aac68c487958c2c4a0ad24454f15556c0ea30a1643e92118c1f5af03b4040ee4c8b6132918265590fa614509111b418cd153c48c8708f32c2c49ea7e2ad4701caaa26a434518ab246304a38b3162ac89aaea2aa428aaaf229a628ac92d5942445994a12288afe14f1d46283c94a2343345091126460843ad24f8a295a13229abf8b4a9e25d2b12f2aa56c4d8a389e959244a295519625e4d84891ea78450a79224683f1213144387f10a14f18a514a08ce404429553341962146716621c6293e00a5596653521a164428452641e4a313546c26a3a9822b4e9)
(k 9 27 0x19c4c9af4045691b2224d4a68a0ac615a27ca2955336d18a6b7e2aa0f28096365c35e978b926a5249d33e2d69589a85989f53427d5914d554569115fc27cc10339562cccd91e51c0d6266bf8cd1a42c8791d261ccb0378fead85f54714d1bc16c2ca97b06444a6b5e06f25ec38166fc13a37ace30a304338b12841bcb309113e2b4c292b05b4048d8671666683353c07f5657f29e5e4598a124259c28e1a31d49f16628468979534b98ab09921453d412ce314a2a6216614d51d5919659d0d09e94f1352745297d142dc92119a3a4629614042acb914f2b4122a7b1e91891967053c7518a67ca2ab659c96a9a60c2b6d792325a46d351412b456d111964aca309885317d56d4f31e2ac53c80b5216b53d850608a153d3d14f65c53c80ace0762ac6d14d26c29e14c992d61cc179492b623caaae6122598cb14d4ac4bc9596511e534cd8590fec192e1320b11a25f5592f2264c4949222514910993041d2315593125e458d6914a5148899a5042ad311b92b44b874a8e15a53d8309e9569583795956d3f0bea0229a5545898759ccd8dd9560b635897b3e2b2a38b31652b48883993e2c66584fa561322c648855a5648ca39834fc87))))))
(br 101
(br 135
(k 9 30 0x60a6a062893a62949662f2538608ea2b45a85397316a5b96128e554cd0a71a447814e9a99a7a894a9225619a9488f1ea564628ad28e518274669272ca2d4359494a45b9752f21b43043d49d0c128cae8b515aac8d91351a5010f5165334bc8d928e2dc4786b2b28889a92b2c4364aca861b252448d5916e68815a988f214727ca34540d22569391514e0692664fd352564883aa8e4f8948a20ce29c4785b18c1d49707a04fa56b39770d6564a39015c429c9b10624c444b728613a3f8348da28c2e8851313345694516a2c4bf0145591232dc318970104b31e43157909f284388b11822d5291a20f23684fad245498a7e1672ae6049d9632ba4fae662cb395707529c2fc911270f268868aaa2ce4c49f94f30655c6d27650c598488cd18c27d15564a396909f28c27cbd843122554a191b28e11a6688f20420c1fcb311e50c5192e11a13e349821a22e859a2214d4a48a86d0ba244688b32842e29480a75849f654c18949665c4aa893a7613e4a4a3286455591421c8949622d53502149d0ea305291ea182a289497e31446c9114d4cc8a8b51460695c4345472ce49cab88da9a2d5355244a4a288518a2343f8a696618a57ca89450fe1c89a8c528ab384f8ba29a989552862925f8b14ad3d)
(k 9 31 0x1292565147492d22a44c1d49a89f26246c66949434908851132d4b18ad11b3441fc5593b0b613a948a113620c3a83f0b71634a4558ad0a21314a43893b274aa83f8ea18a1674f43887d274690998fe608669b21662dc16eb98fe4ec41a921b22e93e1552ccb1012929d3d27d3519a5ec4d52109f0ca5046c89b19ab78348da16a3b8908a218c5155f276808988b3098a465390e14e19c2ac9f23c0ce48c8d4d4809551421944294916611c4193e23c628c116a18a304810a72c4e905344348d13059a021665394d1221b43b93f22651c2aaa793e1d497090a929583f94f15a8d82acb104289729c8115a4ac3a83f1cc19c2052b2928885588313e13e234770820b119a539362263281fca721c32e48901102234732e64ac69ca692e4ec2dc4b91e13a2c55f43429a07f4d44d49f97b266634ad96328e9889aa1a594234ab0ca26a2ac869214044294e4ed591422b4534c103394e20c5990d13627c509792424782dc696242484d4a694e3049d92b242a48809b268855832e869315642c4ac9b21c474a6a25aa684fa92594a084f92e1562e9a709f4443c812e3a93e1443f9453341d55f17f4a42c521099963086274a69812364888d9b2504c89690fa164d102c49d2924450d2b6514b188319a344b711112e5a85590a2b4bf49c2045898f0815041392b22225c5585103ca6a4f85d11a4eca3))
(br 139
(k 9 36 0xd79772d2614ba95518a2148aa9e5b4a3852d352521dcb69471354544051b0e948549052874a6a5ecab92924255455c94965122315011291e44c8949622928da9e29eb08a7a8e1046896d28424486a7e2be998930244b115a524930a60f2528589b246c42842a52264bf04297e5cc6ca5a14224cab99a17e02354f32662ccaa522b4869412c25a4ac94e4cc6c8934049693f0bf162364359854bc5854710d55445a8a4ec29c4eca78bd86728e25c29294aae4cc0f94e4084a44c9472fe588ad1dc55ce915714e668a79a22ae29e97abe4b4458c08a159cda96f2e62145a54f2da6346287d30a175572aa264b09492ea26a4bce928e292a097f27627418a668e94045750d0b19066c93313b4549693e09f55c4b8e925e5fc7f13514f25e5c4b488522a52452afe514b39472da5fa562fe21a4a4a731c43413b4349f234968c52aa12e25a8696225a2eca50bb53c2e4c728e2b22e41dc96a8215a2823b962142468c718a9083a54d28251c4fa5614a364bf0bf2de29abf95f27e75c5083aa762143092f25651c529c1172234b494f26513)
(br 99
(k 9 31 0xc12623d42094912b0d22642090255c9f8a31111e44ad2129c6c84c9a22224548506b234aa8710f513d4bca117225648418d111425684f52110e2f85652322a1a4a28a5292b285052b4349d819c4f8d92565284798217c264d12aa0ea5083597208f2a2644a293d4bc459552464849693127617c5589f0c2284ad44c4c490911079132528712aa0f214a4c9420f22f8968d61425642687907a34460881222264309311a421a919212d244429d5715752451c4f92367c5dc86afe29689886ade17c670908fa44c1246b16e28c59c790be2564f89636429c4c9670be22cb95342843a86f2620a755c989632e652cb39652b25044b16e344478358b90922643c95a08f48c671dc2624c84ca568081d4a11465dc888f51a214cc289f12e30424c50932978650de22c25e538fa21c3fa560a74ad4927e4843055906b2e45545f0ee1b28093b4d410e19ca109e22cab87f0de0a52042c8691322844f41649f1e4524a326a24c14a12609e56c6728460a5e2225187f13e959210ad52c4f52329c4ac438be4ec336958ee40529)
(k 9 29 0xd113c3f9571061a245421a1da4644496841afe3a44994e1593453109f1d21d53f0f5246299730589060432743c8689063a45298527c344a10ce8985391152444cb908f1d2344ad0cd4a4294989351622e4262a49d224c6892d484344908d60b38693d4748a4afe244aa92d23644c98a7e57c4d52b0ad3345185d0ee13e5ba7e4b45386b2c63a4a283449f454455310b74a411e948912aa11c3e86b1d24c56707a93e4b4aaa6a1ea8d83652f4ac0d66894640429c2c95a4c894a4213a0b72563a8cd1d29aa1a0d21269582d2ba14d27d0d2ee51c30859d111443e9211461144b85d0f26289f9132c659c2e92b0f21b45194f0d25245692112e5c89592d05a53cb48712ca44c7a895a521228894a13127ab58c53261d48989d09f0855249e85387623c3451308f07cc3a5e04447a8464b49e94926aa393e16c5382e1b23146684330e29d8b07e25e2985bc9f28cb982153f53c3f842a1a19a2b4538a51463389f92b07e14c888889b24843384c9461342b86110e3143f90111e29c5c92e2523b829c4b8c510a2e49092922229456a5e1dd7718c1d21f4a59510ce58c809451b44894129a444628a514e24cb12fc4444c8484b71a43f94507a1326684b0fa4a4488159622e41a24c89720c1325b8ee1263d4a286b2624acad22c135454bf15628c9d92d12f44cac82fcb70ee5649d92d23c63c6714723459d231132b42649108b4842fce912e25e95868a1a4055b))))))))
(br 91
(br 117
(br 128
(k 9 32 0x135059a52166ab9653369f9632ce26a21a50499102524558c12e255ca689ba529682fcb35bc10d24c7aa6e52450aba2525a8ac8b88e94349494916a4d4b7a66137262554559412920a41f88115a4353f14259cab9332a42529f9331020b1254509a6a78305292de9d85350d2824b4498a12764f4a98752ae5f4b88950b34a44dcd311a2051b14129a62c549732fd0d26a58c434a31423a49e93b2b2234498811a64c4a78b2a26a38a484c9c659c9aa5e102614b89613025ccae9552ce2c4a29132623d49d90d3345245945b4a293113114a898a71c6968cd07e3d53f126284b993b2ae4f85950d14a25e9a9312e613f3065d4bc97d1565c4b191b14a51c669572524a9ea27c96a460f54d4bb040859a5a0d28d97329e2fc91a6e26e4a92f31426a654528b331e56c899312b2334498a14fca79812765cd2109a9ea0594a4a293d262584a395514e59c2a5412fa08f0d27a87a9669a89a8ea5f821cf529e304aa8b5254ac8a7aae4cc294608a98a3156548b51c65e44393f166a48588992622d4525592665f4aba1a23440829c42966184748c116a2541f85b0d2628608b32845f4448a14843153b12310a1564a49e9664c49099a9385247a8e915234d3513224c9d88511a5c4508b52ba12a15934c8f0d32849d8f513525ac58b50a95e42fcb993e94852521142a6859d352044d4770caa428d8264a92944fd650a95043d4498a92d653cb98772ce5744688114214269a261794b4c50c52ec484cd41c1d431422412e4796a252628a2952a089504496a9a9021129684a9822523c82a54153455c438f50624b45494929a1523489518a564598791594a44b4ab8b51ea1e44fb0e5e4a508714a3044a96722651cae9552a24349894211e11e4992d2ce2241521488b2ca25c4094a2b4429550b224e598478f22ba4a896b0228226d7312d4c4294a112f12a28496a524c896947484c7)
(br 93
(k 7 21 0x9327655c539552c68b854a922c619a29c3b9634cd3514626689837a7a26a988a124645408f5fd172f24f4378a12624352d12d2521dcaa93d15253cab93b26222ea4a5e29214223c24a1a4f49889ba5262911047a0e27c9a88d1622a43493b222908478a0a2616a2549b1110fc204ad0ad1fc468a505305aa6e949112842f844ca127c1fc4b89f22e2344792929268c6f12f2a4c7)
(br 86
(k 8 26 0x99044d3128aac8850c26384ecc745445c638930fe2c4b329e2829e88b9d21262149f0b122c8a93d2664dcb316a25c3f87b1562143c8752fcbe85154108a4fc2c8e927a205650a0a7e66858a422b2484a5053284102a092129e5548a93d11a25a3d449932284504e919a5f44a912044879156899161794fd331422429789094e3065a84b4c719a2fc8a9328884bca50408f55043c9a64444bc9994515646c8baca16643852a6e2e25f9311423a54912d18e44456488a421325f97218e454a9)
(br 79
(k 9 31 0x45d4b1ea4f49891112d1825f84724217e4c4ab91729e26c6f02fd7f2aa26c4349c42841cbf0fe3d8614b58b52ca0fc8a97e4a4a789fa9251cb988895549c26c852761fc434cc8b91625c4b449c9d14a2546093114252cab8b515259c3f95d2e21ac1122144e96d306514a089908b4b4528772625f9574fc4b87314b45d131111613d486a462665248989f9352525f8899724844ba5e0be17e4a8773161822a43996b2ba254a09292464bc988f52642fcb527651845883a9626c8883726248c9305f9173d41e4851421fc3b8970d624cb30a5a2e4fcab91127a59c7a92708e48c5f891a62126a384996658c5c9212aa5384a51729658445d7f07341c1d4bf11251c4f56313528c7484289aa4e8684453f1ea45c5050d25e89883859a2e9d88990d2c25cc9493529e9187a9234c42fc89a421355cc9333416a9f89f9327182043492d45c3988b8ca284aa8992623d41d48f27a58c0be0b35c46f4fcbf0b114271890a8e2243d48998b2e64f42d8851424c4868771ec484a312634644c2a98f1621b48b91669822a49cb50b544d4b12e2241b9312521131cc4b93222c0e6d79492c270c2c9310ca12c2d87b336254478de11258cb795737668c1d85f2764a42b95313262c3d81f13624c2384612d24e8992f2764a44c8751134f48694926215cc587b12626c2f8863165558717f14226c2196f11eb984d92f48c08c398fe11e69852c4b95921a44c919410ca1ec9a96a2a44d955222234a38951120964c8b938c16a11a4ca4625c5c8951355544487f0b51ac2f289a22242c6898afe246938a98b61166994759cc7)
(k 9 34 0x3145fa423044992317e4c92d2ae5244b83ba9a294468810a52242187b2b6132668a314d38c5085898a27e439712764dc49866a468681329997129a21cd997e5ccb192322653c408b9916b3838c8993f25460a5e24269821c950448951fcab84f2625cc9693217c9d86f0932ac6298e127594cb9673024549d92d2924dc7a97329e2424b4d313f24c53d3513358c1fcc70de8b825a4cca897e8694d22a53c2fd111a612a1125f981116a488b9ea1ea45cc10b50bf2226686d25a234444b11d23047a9235e43353d04ea7e0d26994f0ee45c7489319a4ec2c48a9170ee5049a96b1d24f49da4e908998994bc33424c893027049e8224a5524254f511744c7188b9824089a8c121a988594812842d44f53f1732641f84c8fe17c38d6f0955249898e13222e4dca89591365bc8d89311727649c49a824bc8999a1123c89aa9a2e69893d22a2745f84aa5a25a1531c628c9ea5aac96218e7a8868b51a646c719712ba5049d8f527a4bc63a2202fd352750d112a48434791124c4428771d252463a422224c44a9490952c4a15544847350d35258cca8851261dc639490358f228ca50933341125242f92f1c624ca095551c478d21629e8e9262628ea4a4598a9)))))
(br 113
(br 122
(k 8 31 0x951323648a95d14a1dc268550ce2145686d0ea29c698952824197e14e498538e630424e58cbf0ea2344a8d31ac17e5496226d3f044a3e30413e1cc529a649c9904f87f254a715d05f4fc498328e62c6b582714654c3d84f1b227ca916314e3b893899246a085f8b12d6504ab92d152aaa6a13e5c84684053f23e4c8c114e5245c96609727ccb0b4a821a6a795d05d11a2844e8a72922c4408c12cc2fd5517232c6105353d4fc4fc52a5228c8a94115a284448812ba54c6096a0b50219010fe19cb52049394b1469492d10e2520de224428a11528093b129184a52f2089294ab91527a1b4229710b23a84baaa4444681cc3787f2961d45d4870d944cac8b5504ad11314149d471111b25e4509692922a55d01d4a549d3512947cc7)
(br 92
(k 6 18 0x990a331c30a7649cac83526e26a8f84fa6244c9186993151c8a9a214f27ca50c72625692d0834844d5110c52cc364b1)
(br 137
(k 8 26 0x5048890d14a2144f84b8e623d0115a1e42f8692e2234888112808e62b44ba8216a10a4c93e15a0a1404889712fe23c1749f09f1e4569324b49b28e0a52d4568a11acc7079099202639460e64e84fc3684c95a27e468970d22049688094a126a38a398a47c5098e20c589b20414fc264ad12a1ac1bc8708761c9686713e1e47f04b9322b42f8690d6202a692d2a42945a8a30ce5f831c204b521a2fc5484d8dea089f32c1264549893b25a2842789711e1fc5f94f21c3a93f0e618e809820ea1524283492a1264ec3a8d914247c47c852624c84fa2a1b2264ad1272d4d113b03455929a638850d22841d93f29e20d2f052a624f4b884ca2a51c8888927c21c9511527e2845889514a838bf1074843445894b2ae184aa91126e9681d511162184b39470821542f8692623449092d1562551f02946f27caa887434d3)
(k 9 24 0x1dd0d142274b19350953040a4a9041982538539960c1504c70c7132568a082ca6a146ba8c10c71d431cad0c15342b52d344184a78d104b29ca386895a1a23b9372f6c3825cbf1a23045394f2cc2541a4c113a2a4298ad03b15a1ac409791a228c9918a32ca38ce1a20892d52711a2b423531102689110988d22d4990950992d55931c588938c73144a4345271e43446f13129c46c4ca9e13e2d42a8ad14e4448508d8808ad49c949152645646f09e27c2654118a2c4d90991423145886f51420c4a8a116a3145994608929c9d0cb18a11e5a92e08e4044349518e444c126c2ba22247cad0a127c4449d9635044ec56a0e2769698e2828683a94753c262b1887222434bf906132574771472362549484cac65f84fc8694d15621c3f93725a5f97f2a418e939660f234ca89570ee4448d92712925434d490c72cc4c54f30a4b4264bf1062a58d131016c58cd931c364a949c524a305548c86a82284b58ab9491b2a295109498e25c588a313e544b296a27418e448b11529684ca36292a793b4042926990d16a538b1947314a5))))
(br 105
(br 92
(k 6 20 0xf52c65549a9321e45f8871464545592323e22a9093716225a1d29a855058a5a29458d3508d53447d491493a48b0b1a0e2b49d9554549782155926a688ac8a54dd1705f91f1150d09aa3e5989098e18e43511)
(br 122
(k 9 33 0x23c5096913a17d1314e4a456883097254668c29291b95e51f14f32c27c304262669325a453c5f1568f88f8d2112aa88f91e32c40507147234254a108094294847c51865a524a88d25e264aa9472744dd2d13f46c4bcd94d41122645d84a9164a535226528a088f93230828c41c26434a3e46c954d441c9f95561c8a92d1075ac25e4caf223e4fd651235341324fa8236427c8b5c459c4a45649d17f2c62742e9472c25549892319623c9693e46d352f218414f26e9493b0ba9a8732f2224438a3226594a10cd2b42648b0995346c8ee04caba18b47d8110e3649f9294d4c3907099124a686b2364549696b2f2504308cb15aa9851ccd13a2261328f85d0752266687b12a4544993e534428ad03493a2b42c9b2154438a52fc15a4a92f2362fd491710568cd1421acd4a3e9488fa6a19cb597f29a132aa9410d923e8085294e524b30b896328e4f8892aa2843588729644c8a91b2462b4a492f0b314e226278cb1414dc209490692fc19a4c9551424188911f1ac43a7e2ed1108f09892d25211229495504ad26a12a8f83a8d214151c5198211623c9f142638224338a38d2b49a1302404b8a3e2fc3093d102544a5860a362b22c84194618297a6a21410260a9a282cc913166454aa826aae923334518ce97e2cac4836b0226ab890728227a97814f564cd2e28f86d10a4ed5714752c27d4d1660d28081d53546c4f51313b20c40487025a5e8a9320808e64ca5a1590ce59cb895b29620c8391312f5349911220e21c4fa5a454b4af211f4043a8731062145051322a27cd912f2464f443883176254519130349329691528429a4c9592f6574a993b23617e3349194d14e4f84a9769882351b524d1)
(br 102
(k 9 30 0x9f196898aba36234529531234d426e8695524c4d4bf1134c41a29789927a5649aa760a79314fcbf13f4dd2913705f8b114a5043b94d2c24f886a6e4a4bb9632769f9531374d44095b11332c35a221625049a9230a54a49d883171444b30bf19690894833ab1947575592d24049884a55d51417e348a3a6a2b2aa98548457453c2c69aab244c7528a224429292642aa4044497d53d0d1455e45d4b693d26a2fe86a2217f2524053f14a544aa8ae97f09358c8899117655494a6ab288695614e2ac0965a42aa538ad0ee674baab23a98d10a2c60d62ad3d51c9d9131354c4990a72ec4ec692fa4049090d0ca688b4ab253d352260eab18c8862214ce96d1592ec6458914a1a44d5211565f429e9a9d22ba4bd290e96345683489a932aa89fa022c64d455955336405450d10bb5744f8ad28a5d4908a520298852a1a1214a48997725e684c288b156344ba9892fa55486af24a84ed2913553c539668f823ea7853d1f5553526e46c4d53d2da23ea29132522424a56315a404a688541c058a425648694526ea093e226558589215344dd3512e1ac434a713b13497886aca14e2b435926226528499322fc428166b2a025f4c09632e22949a96d28a9482b440a528385282f93f29e5fcc88b31760d67499f4d4c595329619158d2912f2aaa284a8992ca554688b32fe2ed791291575156d16528a5fccd9472aa264ad1554dc574255452ce2b49b8852fe634b699b2fa5ccc297528e555012260bb4d53b058a6a2950d47d17)
(k 9 31 0xf245c74880831cad5042c88b3644e823d3718e5986711720c45d4f21a202a688697615a13a3b93e1651a42085521a2ac9898522a6883490122a60819442aca27aa293147c4552114528443447c751412b44e8aaa7a2aa968d9196184184a109e8a68ee2292f1421bc99121454b11410638ea4c8ae95a2ec4bd0d11f4851108913b10d0ee8b88ba5a1fcb117e23c658850b14442ecd91664c4608c712d29a5084a9a210622a214d126426ea096528a1075052d27618e988989172fc2554f1552b290a024393305256329e8f90728e2ac7488f12a4c4a8a8a9a896a8217e438a7a9a132918c723606145d130bca2e2eca992329e1069a9495fc4c48f8872824d52111323e59436517132c68484a12823a85b41175cce9322284bfa6a4c420c9905f31d1f26e4cc11711e4f9471a44c9332b24bc8f8d910a594a2a261124d44c9472b696a761b25989887920e45cb287525a0c72ca6ca262caa28e91122c45095a1472762848d94d574b69612b623e9084fa6e26e998bf17654c9a94914e88816d1711611311325a8bafe0d24793328a2cc5f93e214114458f2113224a78bf2b61ac478b320e5146f0a129c52531434a503785744a8a99028fa2e23e459691462b29a88fa6228ab988f2b61465f93b58c4c49ab6e2c63522fcc388f2b69a9d223e3a85146b0be63841cc74dc58d210952cd29))))
(br 92
(k 4 5 0x24c9f22c6287b14615a28ca5)
(br 101
(br 122
(k 7 23 0x9494e13cae8731762cc328750ba2142a4ad22621ca08c70a72542cc970c718449c48c599071bc878a714144c8d99a13e2a42c4b32742042623488f2a4b5042a3613e2ac4794949c8787316631c254a69522d45f84052744c9691534425c59859a6a49c2b4c71272d511)
(br 102
(k 9 30 0x4a4a08c710a21c39a7e49c315210834d43b91b09f2cc365110b31e41024f95a0c71b2a088793e4d84295615a4982cc9710616c5d8731362fc166514aa9234fc9a8a644c939630c22ac1fc5d9792229091b4cc0f28781591d29aa9e1ac8104325c469131bc4d52713d4848d83aad22ec27c372f22c618a3c8921023094118e28220e998e922647c6388522410c878550ce53cac911176282ba91b0f23484d53d23e4442c98d2f246c452541d237a1a03aa663785b0ce47c8684d9761668783f91223e4191b24e18443899926234b108d03f9012342546717e9484aae24441c84487912a348932ca5542686504fa6a19490869114628ad10a1b44390d09f8e92629195504f10f17e14c9f2aa51d3518a2b448c850c221e13c998592248d8449761263b8ea2ac3994e0892540b2224438aa8d21ac3984a98e24c814d44454107218e3283488a1123b8888c22524285d1131d424c4b9561125690d16229c4d9791d25a84d42c94733aac99916916714e9195328e24c418410e646a6a9e9790ca1b44f4852aa0b2599133120f24084923623e6c81ac4391a2149d91211a4d813527d830725048d1565553121a26a90848c5594710e4ec1a5274d49990f1061591e46b069484b891b2264c4bc92a2b4d1)
(k 8 29 0x5088315a25c23e409591a24448315613d630ee54c808808e631c4784495a0aa4b8445212740c520c9526e6343a84f0ee25c8093105531d2912346c7496a17e404a48d111a8685044a4b52222c53f12621a999232ae0e92621d43c88513a4a85321a17e9988f0bf344344a092105e4342592d0d1404b998e938308c71a2278aa856a4e4a491a6e26e23cbb13b246378638b52524cc8089f97e2c47494d43c9b083a661832549d863a4e2fcd127c18a176588ad10a53c9b18ea28b315227e2ba3a85d84488151d4129e404598a91a218e21c1ccd11364685a85da428f8345310b51b2888791525684a97e2b247c969450e950428e5a8bb266908b30f2364274a92c4141234d12664fa260b183a92a4394d0ce9390f13e0cc5d821cb5344499451662a4a7)))
(k 9 24 0x14125e8084789f93615ab184d8ad48c48c4d8f653468a4e09b25e93b3606f27d7f12f2ec49c5046f13251824e969512949f95613e1bc5091f2e62ac5d8569322d4548d10a545c27d9b0bb1a41cc434ec45c930bca5a5644b49f14a56456a5a3644d89331e1a29d81cd670b24c95327a27aaea8227a25ab397b1425d8a684b126184a995d2d2514978b992d56450a2e152102a09792d26049192714654c9e8934845948d1651324ed1544c15213f0ea808ad2644a85518a2ec5948d0a14551321a52427d2909693628cb78be2829091f5c45149f98122645c4f449cab11a19451a3e2ec979731292465745d9454dca584a5594ec4a46c93b5342e694a42434cd09922e09b4bcb18408d949d132a22843c84da5a1362a8cd2921368692123eaa823ea9a025fc404979a92ee66c9dae6142918bb13f334b88934d422c175131762549e88b92d24c2b48d17328a8f846a2a09f5cd3513727a4d48aaa61761acab0d128c0a662cb88bb5049a8a32f21644995d19a344548449822525093d0a523e24cb540426c45d35554f5))))))
(br 85
(br 99
(br 117
(br 128
(k 8 25 0x2d51f25e9494929a1a425e83844a2617c598cd17ea08448bf29c30e9487b0de51c52907292174b892725e4a8214a50e24f4908a712a335951412b40ea29c890a72d4c10574cd29249c449471025394214129460af22822829f92910a28460952948692862cc4a45f13616a124530ae1fc12a4094e0e23043915d1eca68a08b54d42684a8ba1b450453921214525271296542d4539411d4bc8ad564292408408c1224549a21232963049f9832ca34d1f1664b423eb197e50ca985292d2622b2574b8a3e30469a2614b4d46109512f2fc4d9272fe818a112d11348d4d0cea3e4bc255434a499)
(k 9 27 0x3448f8d122e4bc992b29a9792ca534a091313d2d4be91104aa3e44c89099214345491423142344a8a50508d122a3b8950be40c1dd231570ec4bc3788126217c3e88b14c345432640be44c9912a5f84698210d294608815242648a89312a4f46094914217c888a522e50c2b83b17412a888992d40e23490d3144c450c968c5182454a99272fc2fd3d2ae5bc9f8a1a5e0fa7a8ae84c4993445092311a1428888694a2b2264b50daa6a4b444a2e112564264a55e4444d30d494aa4a3e14e1162244b88d1571dd1f0fe14eb985390214ec989e9a609aa98b514110d5b11127a1112252117e20447c990994c426498a9a0ee69897a2a898eaa3823e50db52b24c9512f25249088927a214a69412264b4628a141c948338cd1323a8712924842e88747c344570a1224609130a70fc3340b8a12e645ca4936182344bf0898a712e18c3987ec983445093645c60a5e17e5fc7aa520d30c654c9789b3447b11f2263f84d9131420be6689514e83826c6694e5a93e28644c9192724204698826579574428b54449383909216aba92d1115c48b9452fa25ab28d147c9e88888894a4b4ac92f22e2d4608d126221d4908927e5148a907226664a491725a4f46884502a4c4249590feaa8b286a226204669420395648d2b44fc6088516a2fc4c95225228ea090725a252504c505544c51d9911345c4c448ca10e6224a70a508894a4488b99a5357512d11f4a453aa21434a45f8508fa0ea59c979710da5442486719a235415e414a5389f0fe4bc3791317eac829cae86725e52907088aba50853a2ea4841d2f0a518b4bcb3844a260fc7714e1bc0672548124c0fc3790e27c2196a04992309529c8a86f13e3482a9129a84305317c898538cd504968a117e688448bf0a72543888d107624ac835226284689312b42fca92ec204b3))
(br 129
(k 9 41 0x4d92315a51c4f95f2ae098aba4d81f57516a5a4378aa16ade8aeb321cc26cd11311313655114129c295770a52fc19ca8a6a2bea3a5615115550c5fa5e10eaf957276ac8a49312462be3bada0a094733e5dca493b27a978a8a6a95a8a0ce2b4d300ce53875176215990cd10c3093b131624379690aa1a49a9954ac889a92ca1742795515a27c8693d0a712b08e988ad264388668dea08871411f4908a09122a429466ab21734c4a1af2132224b509f0a52a4338ad2f2574538891b251cac84fa223581dccd2426884d84d99a364b29591525e4448d10a921cbf0ae898ad229cc49234acd19513224d4c29551235cca19652b24f4bca8a05e69a5e17d630692424c4688b532c2d4c114928e968b315d07d15d13e2ba0e90d04662421932668c117e21c27c4c96a16a29d6525a2c6335452922a44482643981ca7a484a48c156444af21591a4a48a910ebe8a39a21b2b68ad2e28f8a08bf23e12f50451d3123e28ca511f32a5a86c8c515a2843791f2fe2d49f0cb17e47c538b533423e4ac6594d1d45692d3442024387d28e5fc518d123e2a4bc89918a60a4e13223e9a92d2c24ec93a2e12a28458c3a965294a8834d0129628ca89120ea29c5f9825145048d11736424e989a219f5a4938b317e9e84ac9e98d2a2a48d14b40694d49ead23651f0895e41874d51f2da59ca896129a4ec9e9792aa5246894156423e9a8b317e304bc92b2624f4a913d2d4f5)
(br 105
(k 8 26 0x15a224888c512a204d92925e4ab889a8e2268b888a3e292ac8898d215a4c8988ad29c5950721a52856ae225644ca493b2de1fd4d0898379125948394a234ac93d14726468877196524538ea34247c91a0228e14a0ceb4a565c4538d122a214608a128a0fe28c9923e3e836456a8245d550730be32c9f046823475224888989b2295130695643b8b32924385a4671b245c4393b11f2cc9f95921a22483a6a16614529c8ba5628c9088711223e9d8a0a0e9483649f28e52c8a9132221bc2546c9962cc47ca712b1b227cb888d27a4c4338539a29788984693ebc8658689b2ac88a897a56a48be83a92f4d5071130d93455502f8b314e41c9510e4f496844982504a293129644d0111328e47c254a72b42b44bc9a88b58c598cb146404505072ee54c9d8874a4f5)
(br 131
(k 9 27 0x25a9189317e30e252504504bb22e2d53b15f25e8085a9792b24047318712b5159313b55c5148fa962825748bade26c24696a4e0674bc7f0a0946574404932fc63521095a8a24c9da7e528528a9a564d49e93f2024844aca32de47c3f8bf5fcb88ba8bf27e48c9f04d490a7ea9aaa22e13ea689fa424ac2955d16a3442a432d212a248c9796507d0548fa80971116544b294322e968d118214a568808ea2ca50c4a89316a4ecaa9530c255c990a91012465b4a98752ca528d118232d790609329e88093f29655c909431761d5690a52354106892715a5c490a828aa2608b4ec8fa52624b789b2c2154a583dab260d872ae256575511292d461c4a439a3e32c9d94d296b684c85f34422c959514341a44922649c50c9a8a98a9a6a8f8a99a24bc54d2721a25295a7e07d0de17499142434be8a55e44d4284ab880ab26546597914e94a4208511f24626cb54a48693518729cbc8d119628489b3226a4f5753342ae0ce3e94a4d48b8931162fc54d1f31a5c4504bb08b5742049f2aa2562b4898a18ce5a84b52916a45c4997512922cc59552ba389690a55e42024099a1352244b52928445cc389327a1165091a24e1aca715113522a22c752ea5c4b294d19a2d4969792b26888a93d0674a4ba95209f204a591716a4549e9132e2664b49792b22b4548bf304f5)
(k 8 24 0x13106713ea29150ea13e4a89198a2b53f504b2a262820aa9e9313341b266a6a1414c5290752fc4fd1108912911309fa22669b2544a487118222480a823446110112b07d4a53129a135365471011bc3357922244cabade1a219a3264451307524c598898d92b53f4ec14c899113d41a29f92d202314a487d10a2b45f8c11122047a94e31e2f6a3834a4256486868a460813351125aaf8bc9292261741e9552562b4408a386093e2ccaa8c50d11ea568cd0812a42a456a52a085246c869204548c132a1f4bc8a14044043349f1422a494a6a0ea5f8334a7445270959471d4224a492924e3d48113515222555054a2626c1c4cd0f444c3f8971365683a89594919c868a39ea8884f2d412e5a89f25a14c2d42d420461c1192124e4a9b12762d4d113d2a2aea6a2fc308850fa17e2d5292022b4bc99a33289851a922a51f)))))
(br 117
(br 131
(k 9 32 0xbb17f11759c9f88b9d249c468a31324083b27a4a4a990107305d0692d47a88d20c4785b14244c5193e11e1bc51d0118c504ad30427cb909f29d4131a5c43f8b910e34c2250110a1a627c750a4a3e2e55914206927c50a5210234c8d0b92642d48f1492b44895522ca68a51130bb434aa98a28e2ec9705394122e11e5d88f9d2202588b9314869551062449a94913e23456a422e218245cbb1262844f4f509f4cc305a931a5fc8a8850e918a505011012945cc971012d4aa899172244a90ad90123e44c978a3204a48b906f11e8b88b090a025487f2aa20c5689f26a2344c8ee22e2941a690a52524548831222b44689f1324d495069a2e2e2b995b2865849391b0aea3e9085a9712042857f1212ec484a502d53f47ca1a521554d55111f2aa49d4515a18a5949d9552a22d4a2a0216a1a68b927236634bf9712428689a8b50ad1d451d2111a9e89089114254c45894a2e4349f86f1292d44c88d1012945692a668448b909f0ea8f834aca0834b4991355744cd2909994e4a8a08435332025349791524e4c92915a26aae8b610d2824c90a10d1d49a94610d1a4a51352a44b5132a613a1d2948a51525e42948523e2e45689eaba28d491272aa4a44d4a91760ea8f87f2f229cf52fc2025a94914e284aa89519a3045f860a5a46c8f8b4a1a2345c8a483489391523e438a7101254b51ea1024cc0fa4a8930d25ab520d22084392730449cbf07d28c3049d1a13342d251c9697e504a88772644696106691a544b90bb13228c488610992e42054911f2fc808a4a2a4b5714d44b42028f9551769a9170b94345685512a44d590991765485c8bf484d1)
(br 95
(k 9 29 0x4a54911b4b45250d05d2c45fd3f2b264cbb94a56ca98a31c650c524a71165749e94522645498a8e1414b53530226a29c99845a7a2cc29c8993e88813351cb39434fc4a8ad14a9692922a2e28895d0772a49a981264b9817288a6a7a8ac87191121cbb97310d29c98a062f214729c13253aaa4cc90899a065cc53452a8a8695b0a524280842a2a27e98881a7a27a948949ea1114cc4787b25e28c8d93127a38cad95552459444d112b451c978a74d40a740d351652021749925a2b4a397f09d524139290751bc2a4a51494444fd131554854149c202939430a487a901265274d463d132be26a9f97d04e68888861d0d206539592921631115c4ac8bb2be51c2794e594318a9166a188891e28c5dd2f08b11b29c5645d8910e22d29e8d21dc6689a9d23141f4a9166434a4858d3f14e51ca195115a4c840c339322a49e9214bc2645d4390de21caf97d2aa98aba1354344289d15215d51c4392f20c488ad31a14e8084ea5a1325994a12d15a29c9f9a712a5a444af24c4be91b27a5248892126a2a52709114313e19a0a89d4d42890106a1541bc951765f4139a213e13e29d5d4a4244264751751f)
(br 139
(k 8 27 0xb918213e668d1089484529350d325a1666682f982162908a528a8f8668b316a3444c95a31444c688b92ec1664fa921133045484897225a68961292294f50ad12251d5b11f1a22e45988511648483135162534a089b0fe2d45d896a26314498a52b6478335630b14b47497311e2cca38c11062ceb8aae6ecae95f2965e417296ab21225b4529792b29f844a8a14a5697f1355251f068a6ac985a4c11ec504435354cc314689712665052112d26a8d89f9335341623053514a4ccb09412927a886a4e5389a8b110d3a51502251f1ea18d633264cca989b1a62cd29)
(k 9 39 0x4f443499159132335012aa099304d10b15cc294b32522fe4c4b909499a52ca0881292c685992a2022b4a49114841324455525252460ab607a8ce22c3f88125a4c4179324a438cb50e22b4748832922a44e8438ad1673d4c11121bc5d84f8818c12c45a9011022345988512214c2c4d30f52644a90d0b348440cbb04088511a9e9213a4305490e92b411b3045da6a27e948852aa4844a9125389093516a38c418bb1112424d45a90d1c6668a92e41024f9030a74d45490d24252488a4e0750812ec2b93e634448a10a748426469a1a22c2ed550bb1fcb890113a103334ad29214e598871523b8588539121742a83a96a1a446885142254568a90538ce4c95512214e5c8569765dc3b91eab9492be224ad91b27e24c368d31162844e8a911a1049d87f24e2e45194329644c29c5490e1768692d13514e26a5194b24e13e8091330427d2102f93f4d49390114217650c8094e6684a88716a4885a9492f22a45caaa1325983a95a6889083b9762cc5c94a8f84fca19590e649cd39232fa2d51f2ae5941dc589662e434833a1a57caa961136534a098a06738c40cc1019a53a062444e8e94d42c50d10a0cd4d4b525a13e5d87492a15a3b89aafa1629085a972099262acaf25244343493d1762e4a48f512a214aa9214442e4748991353d4298e30fa525710a7172698ae95217209f2e43ba6a14e5a8bb37e5e4a49a216a52a3e03b99a48c4d50321a1ec8d9112922245481ec9f3044d4d11432951f12156c47c5f18b21c979131fc01f1dd1f1034f4ae98a50499a8e0869622d45985a88d9435553513228656853a928f88f09f2ecb792f2a624e819332822a497))))
(br 113
(k 9 33 0xce3485b40c2189d1160cd1222345288112a2d44294e10c2d9432ae9f89791252429cb118224c4086b0ba254888a517210d0310a2745a88b2645485382b4a73345c93b2266888f8c125c26a23e5a88b334898891722944e8a91dc4d46890322225ca30993640be55ccd25240c4b85529222454891226ae84c9a60cd29c608972cc14a2224c9291125248692d13a3048088109e2cca712725c6c85d0d628c699131fc28e4344a95526a4849597f29c1d44e9a2244428710ba14c3d8430b650c338a30b1574548d312e3648703052f1322944a94e47812223d4110e11e5a87f12123451c43b0e11aaf8a0a22292bca4e10e24e6689b1ea4ec8998727eab95d25234c6c8a31526585a98a06727e664ba8c128e22c7a9012a250c9912f47c9883653f25ea685350314e5289f8b92e28a92d292484264435271725143f827a9393251c4590125a485790a74c47a8aca3e21a8983f94ac3889893a0622c5c9621472225448a91f434b394327a5189fa524d41f48189f897a5647c908b2a261323899a2262949122223e588bb9473d55d0951164d4b795f10651c5989f08647c338a921c0fe274a515225e1822452726449d4b28e12f12a4c94312751c4f90d28c1a4a28a921c2a432c912c44d52122a25a1fc51a2610e24e6691322c4fc295274a4524448a314a5748990d1323645995913e50c9ea221b225e4c9872ce5c4ae94b2922b44898f1265645292d13e4449495b28657ca39133d5412fc25a4845ca26314588b528629c8a92f23e5144c82c5212ba254cd0a7242948899465245150d1291722d5350c118a478a393523e434438d12965244d51525e2e53b0a929426a3f8a716a4a44fc9b21a47c9786f1322944584d4a7202668539822e4478c549d07)
(br 101
(k 9 30 0x2b29386b2a610e519510fe688e9162524a28892224a4bc86f15a14902d48d89f18ab1a82408808912c4162818fe0cea683d5030ce1fc4d98227e63c4f9a213e61d330b5214266c38438f51123454123e4e8344691124685a966101564988f521a444bca4620227d29068aee4348d9221ac959471823d56304f21c4f98707d1121125a949142818448750810ea488d12924e84fcb38a11822d4690ae5dca29572b663d230c12cc999294d5271a62ba019d231821dc8fab29388f9111628184a9a657427d291a42aaac9312562ccb4a821829991b1275e4cd0cd3a4a71331ea4acae9430694c46690d1263441521126884f94709114d3349c4994307f33437929099a4e5383faba9a813a998ad252939591123043795d14e88848859c44a4e4e8cd1b2222bc8a90bf91149c2e84525a54caf9435644d55d0cd1bca28851353d468a0611120624c9116221454a3e09a9113652728cbf03e9469d83f833a222666c8a323e59c398d32ae2345a8d144c2044694518a2746093b1120a747ccd1b24a457cf529a21c5491325c344a284a8b515a30428a0fa4fa2624c4a89b16a5484f82f0ea1ac5388712a628899a24354108d16a34418aa088516a4543f8751f4538911424482461bc3f92b0ea454899a2a09ea080952bf9531821127a9470aa246349af0939a23f91b28a2029f8c792e57425c1f49f26c1a23fade0f521c6f1272d427ca74d41a24ccb793f4d4cd09f24e8f81ccac90d1129385a90d14e2a47f09f28c26a29c9096f12a4349f91316a93b0e242bc82a42fe548fa4f93f142242bc90d12a46c3996f4cc1fcd323e2666696212263ca395928a2144f89389f1125e42e84506614ca90c64fc4983fa263345197e2663349f92b23e146ae86108712e2a49509f29c2922a47d14e2664a91b1a65c4f50a95e4574aca421ea49cb5093a4227cad4a507)
(k 9 27 0x3344c86715a4048684c94a2b2969210528e67494915925e2ce339494c416639af22628d86691a2562cc90a5227e58ca394911262c9790d4442ec3f0990732ec599220ee1f4aa89a9322444690d2c42244c8c514a4784589a8bb16226a68ac64442c50d1664acb90532564f4448b31d23d44e87a9824fc444ad11a0d25c866a023441a4748ea21a588be0488bb17c2449918a5388f166166398570bc99a888669161228993b1630b12644a8a31d25246c88913523c2b9471474ec2ae5da2612a56856a620ce3d4910a72cc62aba18233444845932244a49133442ae2142b93b146668b32f29493e1032ae4ac868c108f2cc4f8339a24fc1f898a365384791651c2b8fe0a519a3146094e2f24c8b10b34ec17cb922622c97095ad25644c92d242404a482e55947c2b25ca6a0ee94823e6ca262e4b30b913c2fa898b369c3344a8d11132844e850982226628b49122fabc88515a19a314e90bb244598d90b126425e4d49fa3e404b99934a4a493e1722ec2f94a0e625c19c428b910e2cc358a544c7f02eca547c86921060a522523044889932225452a6a2343042310a132568d11725043050d334294b30cd172438568b33a414a5ca922fe8094e0bb0cd2c4628c10c21cc488589721ac47c8d09f21c5285f44c5991526a4a4a487f1ec29d1b45c1625c823e5d9011221125287505f19c42b3e296bb9161452ec48ca1122224a089918a2c49512f1222ec5c90e0732ee668489723781cccd12d21c8101cc972b22ec998851326694727e08d514ad09f8be3a817ccd5bc3342f0b11bc770a70970bb1cc48a2e0ea8685d94a19a4d5210cd204a08fe26a2e4d10d118a47819a1a4438c14d4bb10254c4889588f524528bb9321325c86692e23e569ea28219a3b84bab225a4288f117264ae8589423d413296aca4544b4d144d07)))))
(br 117
(br 95
(br 129
(k 8 35 0x969f83914a52ca183d51f0722948728210e97890a9e2d4504a72fa10e1728fa6a29ea6858d711125ccad95329e122b392f34e23c2e8bb31a5fc8094d15a5053d090a5e4fc5689925a54c2e94f65c2a28f94511629ca694125c2b45da2224225d330aca3e9b874854d3508a4fce935a72c368792be5144a8992822ccdc8b9a3e3155916122426aacb022c2504a91595a4564a094a5e45846a559159604c29b92ce5e4c69692bec496d0b095b4d57d0a9ae64dcbe96d2be868af93d4845052d4045843d53d534265111412b527)
(br 122
(k 7 27 0x14125227c4f41ad1f24e2fe8889112a10eae91b1724a454a7e25c555452964fc978992a2a78598ce5c460c4ba0e1ec22c550a6294404950975744386110715d1224f94f0ce3e88092d504404948b94cc5d9634d43043049f0ce2b42a84714a14c4a94e0ea264dc92d2f25f44395f29a564888a6ae650c89933169504254a797154c8aa8e28e12254a6e0d22a449d4126e5443e854a5246cb5)
(br 136
(k 8 30 0x13e2269f8a72ee38d27226304ba96d2e656c6998f2f61ac664909751c61544a95b22d4713f59ca8850513306544a68971c656d2d1472668d95d12754c8a8a996129a9a89a8691221694d40f69095951c7530644cafa3e27ea180b64a8b523e8984d2ce4d4c18d31272827189fa86116264698830b24549a9224384189f4bc9481224589a93e4ccae8ea4a4c082d2da1a4a98b94f445452966027c3a95357d2131260c308b35549789912a454ad0908b947c8697611313e2cc5aa4e59c949152ba4f58d)
(k 9 25 0x306418a88555810fa5144543499a6a21ab89b9086ae25d57913f15462816ccc9324a89fa9a28241d2107d2942f29090d1e40de0b25e44b11e2742e94114a86841c4b48443426b2224e4a92f1954d4a984ca6e4cc9eab213e1a4b909508350c9e9374a427c1d438ca94f48092d0660671c6348c613e899432a234c5c420c870f610609920c28ae23489509f19c1164f8950a219c5b12e2d4e325a0fc20c8b1d258c51d5116364c6308724427cbb14502d56720c48b2a224be8e915264d011551120c638d5906929c254991d2244750830138d23186609e5744899929e1229e8a71d22e5431931c67043a8808c60dec8848b520fc3c8e92a2298ae8b889965429c9f12e18c16ce313a0fc0f93d05b1845c9a617628a809a92a227c03e538410fa58d4f24e38d294d411607271a6a44c2e8c51764044d0a79c61015643e97908f047b2aac8acaba258479722b2628b5afa27e58c80a522248b08306734ca7014e3a89d22c5c86d0a6315590fa4a41513511e1c82748b11e2ec4387d1bc44ca50438751649487d0a705925223c43916274528bb0c21f4691592b495029c7b4d452952169053ab2258a922c308b90a91f422d291120e43789a90896825ad650c748a93825f428ecaa6a14e5c850d452a257cd5a9e5745a856426a5a544ae8a516a53cbe94b5e4306ac8e332644d271592869b849d590674fc4495d17290a1a8f84c979122020aaa24480a6a2b42aa3e25a434c515911c134629291762744d8550c44f91512a294b3))))
(k 9 35 0x4d41427189094e2cca195f27616694829d21404cd0a726a58c8109a9210d24f88112657cad94551c14e2aae22541d49f0e65fc8d9430f614c27c8309a91250d012be538539ea2b4518e33041662053515a2944594325a25434c6f25c4d4a90b309f0e34d45999a8684c8e340c2cc5388b21c29c8f1352421614045cc9f2cc1c6608750a218caf92122a4a54f22615f4445991529a2849da1a1823f89749c4ec598d32e434c404b34dc23c9f9215044f53310d2065049494d0f624cc514f26c4fc8196a08919cbb2a621a4dc528ad26a06f29c29e53a3e23e2249f0972b4264a10b323e22cb934c5a88684b8b347c8994715a66860976097182898a726c4dd150d31769481e49f09f1025043488b11a26c4487528e44ccd2362444c8ad0f656c5c8b526e454f502d27a93e26c449373044b8ad0ba294468b51725548f45c09a94738c4199a45c4b8b52064dc438bb14f23c54a3e2e46295b2864fc9389b4bc2ae4fc9317259ca98a312e1822e50d2aa17245c2e49f9471828686694a14e408a10609a649890a52254b5a3e1825a82e4449292fa56428487146504d312a54c34c4592614e9f9570d211238c4b98917251450a1a6286693612e9d82ae8b84709a438a10a617ca784b96a4cc9097623e1028b8c523c29c4d4bb2a42ec47c5088e20c3792d12629c9f16909628c468b929a4f48991512e2d4309293d507))
(br 113
(br 131
(k 7 22 0x19a5189494e0a753d0d1275142d49f08134d2924657c3b8b513649c514a714f4fc4894122c29ca51274b432c950cb2a4498d910d19a60827ca79464fd3b0939963044c92f44c27cb912729e4a49a83f0d244c5095727e3648f)
(br 135
(k 9 33 0x539353d4b589510350c4495b2aa5dc4d481a8a47c55cb311625e478a784ca5e574a68732c24f4469520ac98930e17c448732b67a94e57453c9f2f254d2309aa9e55cb09232743d49708923e284a98b314e22ca30305712c2cc828a5399ab48a7b122fd2b0bf27e29c3e8892d44dc2ba9a8a129e2d4518812e21dccd12e4d82d4a902d4a93d52b2f227eac89ea3e26c5f996047c594d45aab2a881d4990cb2d42d55928a1544a92214e3049b89710e1cc518cb0cd26cbb8b530e116be9790cb5344895129e8d816aaca060a94049e9a92aa1dc8f95914229e6592f19a9a89a8f55a43d5791355152712716614e356598cb2a226c548c126aa298509f2d44a88b11e2fd290951662a49f8938fa174a885fa021bc5688b14652853c6688f2ba544b095924626c8d92f25255d3513549c3e8a536432c598952063043c88b1522444b8bf24e6288d81149d2fc5685d1662442a8a314a364629722ea1034d497ad26244084d9120874d4b916626a9e84acf561c3d55114a256aa84b90357494859af217e6c8448d925249ccb04ba9e2066688f3145e43493d2524a84a8f556511)
(br 95
(k 8 22 0x141097a2227e8f8a0a5a89895a7a15a4fcb912d2a434c5aa6a2cc2e458c569325345152d0994443a8b540c0fa9f94114e4bc8184fd13245212522d21032446f1792b24592912b30421c909032525689a8952522cc8993f2642829589591f4844ad352523e821c5649d2e6364a2a9e868a087e5e4448d91224389aa8e23e8997d0ba314969521322544493511626a4454f11e17497086921244b505490d26a4ac6706716a1d48309e1ec94996182122818970f60963394e0a791e8185aa1a2cc4e94a29e29cb949c404a390d2d64b43d886955444a894323e4a4505351265c4ae92146cb58a70fab0a4e9a95128a0954052908b61c29c80a061dc4a5791032d458c4d54716a4055d1712ba488459662b42a49a9592c2544a687b1664044052915aa98438a71964dc93a5a13a26a6c8cb18251c4897125a2d4ac95d5044dc4392f1661dca389714e17c9f12d44c25c5998d444f5)
(k 9 31 0x7357c8192126a0fca39964a44c8aca6a5049591124227c4583aa7e1471d4d3654508b39352b244583099222d384f91157cb8881a9a1a651453a5226a6c827c892822d4398770f620c4d93f32c2523388b28e4099a28e4bc96a260e63041969a94125211c1f48b0c22643b8b512c3d83d99a14e8184a8a94bc29c608de2aa4d95d2a6364f50a70ee528a58899a69d82063e84aa1a6095508616c4e8809162440e6538f614e56829e609462b49492f4ac17c5193254c29d210ce13e28c9694123619c4e9965ac3355d1b23146990e18a32c398f524c334938a9282264aa90115a4ec699660de3344d94b2362644e8379820f64585f0cd28c27c9590e36428d5d12626a598d327629462869aa644c4d52f4dc0f655c9f99a5045a8691222364fc630d34dc3d4c127624c4386994a26c8992e2560a327d0325a14e9786692e294628d92e40a340c12a6087521c9f80303a554468ad12e938b510324646cb89410c21bc519224845995d27626c529131b23148f))))
(br 101
(br 95
(k 8 20 0x222aaa5623ca18654d92b28684fd2b454a984883fa7e5345aa421b22a490a9e21a28e9092d47c4ac5343a96324446c8704e90e174a98a90ea898a68870ea868438da0d9254948c22561fd3349c24493834d131525445d8fa12a378a6a8a45414d831075c419c4525211319c8727c21d6b5048f90d26e5145ad4d0b55f4808438b18b51d5350b50e42d5111355dc4ac9f15a14d1d53340c4ac26aa6a060fa5494743c0ce8184392257c3f8a906712ca713d2ba454b88932224b48789992925a46c8195d4d44d481a8213e2544389329c3641f53524426a8d97625a308948692d4f5)
(br 137
(k 6 26 0x5518a4aca88530f24ec9e9372f62f29993e5bc448a918214c6689d29e49caf8fe5f46c83730e63d3f1212d413e51aa626e398d306f47c1bd11089574478a796612a3090d)
(br 131
(k 8 28 0x9f095890a6a4fc9f33421d410e602ec7d4d494ac657cb093729e62cab9595049e8949892d25ecabaa64544a53f1351ac9f1335543991b3d42664fcf519a1acac8a104353c8f9b219abc84f923236266534409354ac9097906e4884a8c21463349094e2422662ce312ca92914269cb4a6a4f93b12318226a9495314e43840ade13aaf84e8a726695862af209129c518e626a8f84f8a74fc2546112b36527053a4e2743793b08926c499790b23d44896a0419364f86f02f8fa1460fa938bb0a24f89516a7a8378e65489a858c3794e2a44e88d29a3144989b2e651c8a8951065c5590c24ec5d8d909f26a5c4a0a662d50d)
(k 9 32 0xea21caf8792523e92705e09649c8925a06e9e89515a4dc4ac564a315f404568b312a27c534bc91109aa3e5e48904b3a4808af9032463a49081f12343418a91a6e30e808ad5641e42a86318a454b32449484a88f93e2b49b90d256608ac9115cc47c49c4895912653424e4f8912c24ac5653d40d35286112bc8b19454a458cac92755449c5198a2c28688f96a10327c9f8ee0910960fc3dab21bc3f8a12d21f44692925624cb33345a4948b316a40c1229a92328e40cbe89510226a809527a94e1550ea5e4568e9122938c22c24d4908aca223a494a665c453c69a7604b16c9b97f00646c0f97326617c2b5230660fe3d8535231354cc33e3a92220440c8715212959c8689516c9f0e64d84ed3524615d4ac9d94e4fccc9772ae1524493b12a2cc9b853ad2364889594d4a389d923454a197915109f4d53309f40cf509a83d28aa795f32a4cc3b9a92d2364a893b2aa4dcbc91e029c9d87726e549873d46ca6a3a480a36112256548d933e5d49d87aa2a1693d5452c227ead90304fa566697909f53cac89a8752769b88aa863a44ad010a746c9b0a392b4d481a3e2b229a3d4888d594e4cd3528e29ea285123e4048a899abe2029d97949c5348a8c22465e48d8a919a5a48f92b048d355648d91513657c58d2b1852e2bc88fa8a2044a83c9460c65494e2d2564a79a91422b28088913323cc097949c29ce906f4ed3d1030f529c9a93b0a725444951222334b5137014e3fa6a28c229790fa3148099d1763049f0c22d4cd0b527e478734a50f13f09fac61cc751462cca68ad137204918a925225696874a8e26e8d881a0201b5031d5950b21cc518771022a44a8b3256c785992b2522a55f0af8ce164ac88748541))))
(br 131
(k 8 25 0x5d92e4b425c08a268c625c2887f5c48a8a507b5644c94d07b284b904dd6b2b228c91a5a89853cb906345c1ed0d0ce12e508258e61743f87e1722446f0b90a144c8722c5c4869210554d46285394a21c9303da3e285570949424b9512825c4a98510fea28bf0fa1d4b483f10e274488898a7142968c11324a889856a8a26444c952a653c25d2922a28cd904521a4b41174d474a8a9586713a4045697527a0a14d5150b948421c7d1352441a9551590f66287512a4a4a08ee045d4f2523ba3e44c5282f82954f28e8f83f0ee4584a51f2660e669c53d0d18c9784922e0fc9f8349821225689929c29d5709905ca3e46cb894d2664bc5183f0e64b8a527a44c6f0a125e3d83490e668528872b21a44880961ec8b266434ac92e668450874b4a086110d3643784b86f23e2744a9411b24b47706692e1843588b0ee3f87d15a28c5388998224c81)
(br 95
(k 8 31 0x2952d43447cac8a667cb789734e0eab585ca5e47d2d11f19d13113574ad85caa651c2d6a287723e19c52a562baa881645c96128a969532f62245692b28e9b88fa9e4040ee89a7a0b90ce96a4214a0f69095d20253c9e90d5345157d0b92822b4909852ea3144889592a5fc3a9011714f5031374541ec34a522a21328193f1161ec14e5c91747c5992122a4a447c9f12925450445a5a1d40ba5c8c10ce4049e92917c47c9d4d445c45cb915a3044c88724c5042a2ae941242aa8992524cc539031665d48a93511321a4ac3093525247c5394a8891b)
(k 9 30 0x15a4fa521165d9792fe4848692d2224dca38948753062cc19c6f14514f4d4b681b4c991224c45ac628c4a47912b16660d231955fc48891a02252bc85152957c14a9495a53833a7607527a9aa8e25613d0c2b2ab193b25219d3527c4586b14624c9914514e9b99a30648488972166434a78834d53d1d435947222484869010992441d5b911a2042588b09928c485291762cc4989e8a3a5e3185398b2524dd5f0752522ccad33453d3b12a0ab8a6b99451261bc518a795a51c7484117252ab224213e9a8b920629ea28a7a564b494886a0214e5289517618464c8b25c5745653d2fa2aaa8851a8a4bc96a2604512620ca311a2b42a92d15d25e4f49689713d2649f252b881bc750da1227489aa524848a88112a1325990121a14524c468890935545292f0fe03c1487529e2cc2ee668c61264896128e4b46709799a1e49f86110e2e4c514720260886822c1bc7708916c55d47055284599765cc0d4c50be898485591591dd1f15754c8a859a521b21e45087d0be4bc3d9472c6225351260b305c8985925e1a4438891d21dc2989920c4b43498206a5389d86f2d6564499032a62aa252ab92f47cbc89a9422b4256a08ad30a5d50118a15947c5693548454ca5029569484c4a261451dcb9829c3c8ee4bc89971624958a14344d44ad290f24049d91321a504b30a506f29c9d8910ba0b25988f8f22825689a93b4ac8986a6693e044a8a08fae2264450aa51c489611713a490841ab29a88f8f65c89a93a404ba8ad12a12a155410ea3042065c98a045434b482aa022566292f2262b418a89a420d63a89d95947ccd02e91f2e44c8d94b44b49089a9422e4868ad2944ad1506320214a4f87b2821429b8528e60ee3a89315a63441847ccd2ec06aa293531a4dc4d0a121c514691b24b52925d17)))))))))
(br 97
(br 139
(br 119
(br 138
(br 136
(k 8 23 0x15952cbb28e4bca49814bc43991142485632f254c2523b93e10e329591ea162a092715a7589b175242918909355845256d05da5e25e7a89b2f656c6095321e2bc4594724e205550aca522f65a4c096d0ba284be9634842c6be9412aa0a156cbd9ad2b422d9b106938b1a6a2525ed4f0d34bc24c26ac58fe53cc18a75cc4a4bd94126a3285d890aae7a8aca1e2c62fab096516152422d4129e2425d8f50bb4a45652314943c9aa96a1861d492424bcbe95d09f34c5f5570ba5c49a82ea1e26cbf0695694a4a19272c62644d4a39431326455d1ea2d2d48264b155452d6d1223222c4b913558452c275352fc6657503e8a118a21c3594352cb18438f55d453ca18ce13ebf9a75252b)
(br 148
(k 8 26 0x3d419d2f1074849d19c8b2ca1424792721e5883387213a628b717e0c25684589d1143d451050a86564838ea3324d4b285b9764bc4f89390e2fc8795753c54ca78a39d64ac9a8a121e49c9912b0bb22c771d21591ea4e8f2147274850a995b256a796524621c748a3ade2424f8a195a2fc93895a1e5785792313a3ac97a4a0d713e51ca792b156594c08bf274564ad1d2315490bb0bb2465bca598724e55c6ba4226a29648495a925a4b684daca0f658858b8216e24ca48a715654c871472149d06b94297899169246564a487911a514ad08b644749021591d255d3309d49c588af15743c5b874a462ec979821772843b95328e2fc588990bb2f654c5f89b2b2a79792da6844857d14328e498a790a3ac52d2514f2bc4952309d0e921d2b1454bcd3)
(k 9 28 0x6b9d229651557049ce92854f10e28aa183ad4724c5ccab94f2c2aca6a13622d550978b5264b496118222c9192729e52d410994943a581062a4e2860b71ac4e92b2ae5d4598359423045c8c99a625630a34a86a589301823e8eade87f2b21275fcb50912044799316e55c285431662e42043e92616a759d29a8c7a4aa482a643856a8649d592bc3022bc9929242827c538d107d1164999129e17229c77166122304a115e1424ca6a26a91869a5e554929791e43a41dc5796d29e126959322aaa994b09d34c628aa95a26a5c8979411449288528a5f8468a1a921d424ca395b15e142a79414d415aa4aaa26a564ab89d52c4d57114f48d210eb29653ca39812f65bcba97f554ab95d564504bf1331e44bd712d2584a4925149484a288d15e43c5d92b3d428e2649794b0eeb89771022e44ad4f2861e420e998ab1d643c8694b5645552714348c56c8789b16321a5fd6125648c3b8ad8e92561425c943166a7850d635a453d4b12b2ae938b09594853512b2d22862422e5554cc5792329e2dc409ea0672e45a5650758d324c7aab23043d47912224643c7a94f2ca54c488a125657a8a2d2484b092f49415b4cc698912645784ca6a0be9794b2a60243d4192d24849392514b352584928ab08226c176929261b4488d215ec48810f57042bc4d93508f2ec3b8520e4204491332aaab87abaa13255cb7504b1)))
(br 148
(br 117
(k 8 22 0xa58ee2742a655d2515d48c4e9212b2a38531493d424d6d16256c3eb26ad8e926a5c5470e9574b49453065ec51d532ae2cca592f53c54c1e54b46422c1dca710e24c5893530a514b692513e19c47a0e2a609d5c42084f2fe33460a92484748b318a2c4ada661423d4484205491ac668509821028c8ab1191c41ad530c110652c8c897a9e2346689e266b688c87f182588a795e25e335252ec564b68932466153904e94e25e3f9ab0a593a3e98309f04e8d6979230bec38c11490bb3d49a84518a6684f91615d13e53ca594a7486090e1164e4b994b06755c19d870da1f44cc9d07514c4d4991763a4609620ea3a4285392ba48c6084998a106c189d2bd2b)
(br 105
(k 8 31 0x6916262d5730641cbc96d033a566696724a3048c895953524284af17e26a588ab92b51c0952d2caa299b0ea2642929587b15626c5d92d29628465466a9a25e389210ea52859458a8a4843895a2ca5a4ca8770b621d8d02ae588cd4d5454e4888a18a196d2ce4849991918a6693948c4e828a56af6534919952e6272629792ce27cd483d8bca86a38b48bb2a629d071574cc4d8ab1194b44454b0ee13e304628ad17e1e44d8e90c1595491672869aab205294e958979572ec6ad3520e64c5ed431432bc296b8aca2ca568a4ab216c0ee5d8f651c514a3aa62869c85d94b3562b52d1432b214252ae615e918a58a48fe4585097d14e5e4b39072b229691936a78408a494a59c9294127229e19c1a57324a59d2f28e69c56497a660ce2d87726a3164992b15344414ca28651212b4a791150cd7)
(k 9 33 0xab9472de114d685330641cb12e652455c8534e5fc338ad14d09929a578a10a12ec43c2f33a5ccb78bf90e22ccd1571573345691110a24c528810f221cc19ea1c42fc9d04e88b1ed4b04e94228a5898213a5152f14b10e6b8e906b8a794208b274f552c5f85295e1ae62833b0e1352ed452fe17695816c57976538bca8e1e41ea5d97f28e4d4cd10a4e413a5d8a119a176589410ae294748992b62fc9585d93528a5384e8da0b24285798a30e1b45f8e90f2295ab1471212ec569ab1d229cab0669492ecc10a720423d4b166ab812c8b062916614a6a223342054909d35c55c7909d5b452d4510a51c22cc11fc10628e45af61cc30abd95a19c3f95b182514a58559ae9385d9870af4e4a09692e62843389d1ea15e9095f1ae49a8617349c5744ea9e50449c88a9616229d4512129653c8515b33e2de958ad93a2acb385593e24e4595e0af2b69388b18262c5597126a27cae94515b41c2b54b13646487ab21272bc9292b2963a4770ab15b51c9a9990e65fc4f92b3d415ebd9269185794b4b41025942754b14d26a48ca39624bc4bd2d0f27a93a52c919ab2be5ecb98b32f25b46b8bf1d22c4524ae8814642055b081176b88ca8f22929a93905d93a5cc5f84e916a183f932ac83587a962a284f8a48c6aa65b4ca9072fe4e45f93a514731870bb0ee27c539ea1e4a49211435b4749422da41cac98a09d2be5b4f513e1c4b98791323146b8e917e958958a49350fe27cb89532ce08e5d9392ae5944acc561c4d845ae666c22d5f0661165f85089f2a651c4c8b72b226cab99b2e60cc53a0e48c29245a320f62d87333413e4e92b0990e22847494b0b33148b21419a24d592565150f08caca1672e661ca195752d4933213a5695b1620ee50a4e26a5245088b1490ea5d89d30533)))
(br 153
(br 88
(k 9 32 0x4d45949596d2aa9c8458ba1ecd329a584478a50eb19c4d83396a55c434b72b63265d8ad21e1164882095933417262af21162fcb318713922d1303b8b522c898bb4849311311e2dc87852aca122ad8bb10f4ac2dceb1394342957927450c22c5fa26604759592422b45b24e12b12b58c2d49318a48d3914a11e434458c521e5c8534773a42ed811132dc5e49c9d60f253845932508698529211d62429c9264acad94b0ea2cc86a3221a0a12944094321e1b466935594315390f2244a0959256a288c854d3921e52c5a843483a72d59735c4c0883ac256c4095d10d5042c68cb2a0d322d59041ac631e9ca9a20e3c8b0a4216134d1309caca4848693a102534b8aaa0ee1d25b8b897260483a6a9d84d53b077564c10275356642aaa194111a41cb28bdada15a6695d2a651487ab22d4564c115916a899b909d32a235792562c651c878bb2fe754e09873425842d4a98bb6149089d256665190ac9825384e97e534f5)
(br 154
(k 8 22 0x4e4908a7182504b08cd1d29c96ab190d11630490849a8635c750754b4684bb16110d1d2294754ec2d4868bf1d6cc84e55749c14e14e508b3172534ae9273a44d03a8bb3ac7f28a60450c1a59556422c669ea2c650ca284ed073aca5927143564c08f505ab32564bf0771a226c508f50e941ccd0ac93b3a5610669764ecc394b1169caca090a86b09670b251c9d8a1965234a59551021d64ec839322845ccb294b17e35d390bf25e8687aafe49c2fc9ca564e849c9d1ea3aca28c38a12745b8751a219c2e92b0ee4b4e48bb52c6b1d217322c13c9d24c3a4cd0e910629c878bb58c27429467296534ab92f1632ec4f9a60d23a4334750fa2d4c10672b259cb89612b626cb193b1592dcc182291e3c8528b72fd49)
(k 9 29 0x25a10711614e8caca08525a538b7166135550cd3d460846495aa64e8aeab21342c87d2ce6d4d28bf04a1747492b2863d4652e44ad270b2a7230a4e849ae2504938c11025a8a689116a3043a89d19a1b4408f525a308979411823344ea1a272214a1264b085aa922c622656c4883aab2334335495943c9951ea4646091a2ca0cd182b28f55045a92d2ec0a7504ac91923545053a5a628428c52762d49c9190d26d468879172684bc89d0b9614ae92d1ea2852106901d49159401491e26c3e8d223438ab24e83b9024851912f04893a17924c5d8a4a76908b50915941a4815657d08c8790fe2d44597917e12c3b95d1211d5591267a88c89215311434d5d24e4c81e4695341e48504c8b292622c3aa3213a838bca9a244958ac84b0721dc3f8bb2f2a4812648ab2ca84e90209f2045d9ea9684c9420124b4bc84e88a1c4a692b286284da8f52c2574249950f2308af8c385254d2ca9688d28658c4d9762149187901ac9f19c5d89916e0c44281288d2866b93a34a8795d2560d226c4289334c43cbf2e40652ca43c56a921dc7aab22ca968cd0bb19aa38bf09113a13a232b28d234c4c8931422146b09d1763d883af653413aa48cd26c5248c87a8488f50ea43c9d32a595590b72fcaeac21710ee2ed5929a58caf92319aad8a6a864aca71650bf126a48b2aba335450ac9494b5411410b296a2444588110a8c9d20b95344845855906944c524a14b41045d08b48c48d5d1d2654a090f2565f4b298a29a22c308a713a514968a6a922648c8ad852c4ea323589789b35ea48a2a0e2925c44c99957429235a9a1491ad410499762e88c91628eb085ca261a62443f9d2172274bf08b21e2926999ab281a6348b9524a58413322fcc5434a5)))
(br 163
(br 98
(k 8 29 0x45aca4e4ab85b29e2d43f95b2963ac6986d0fa24a0ba53441a7219ab29422041a4ab0acb2e2ca9c9221a629ce907717b54c93087116244b9256588852922ec9689d0a4a4252c899712466ac49c53d2d2a61a45f91330a594a58a492d43429c3a96517291ab215929a90962276ae8615592ea55cbe98129e584a6a8a246a08a18af3a495874858aba2042054928a275252944950f057886a72939212c224eaa890927272a0812a5a55c50cbb07f29c4ec4854334c50c4ed275245252b14343d11)
(br 88
(br 136
(k 7 23 0x50c9a9a6c2a862eca58bf26aa68812942c8569c126aaa89ab52276c49750c128629e9a9ea0d22e56509d9ea4c89a94b4ac868284409210ee664528f521a634879591226a4690692fc6088f3825a85650d10d4ed190d302294b49d213065a44c90d232bc86a4f52c25a458543382242bc90d5042d2d496d2f250d39)
(k 9 28 0xa28929712425344e55955cb68a592158c2d4ab24653cad834d2322c50492b0216350d350c79a62ecb69354ac2ae899812a653cb68b511e434ad9352c648d731390b74d4ac85b21a758c08b0aca4d40882b08a2b43c9452322ae66891182564a08bf14e9381ac49824cbb2a64ac9a87b34d572865cc4e92311621a7594f24e3f85694f1765648ca1e17f4e452ca78ad5c458d691d202dae22056546458d4d16930452c8c96129e918879395645a48c9a64ac2c24d49d19a5d46097325625636a4e11334cb1828539334ba95b2b2116938c1302584555690c12c634cb4a321a624ce91dc2dc838b93ac5d4a689ca4a2c29a8eb4853b16911a44c1741d48f0a111e3388310e29c0ce2d9321fc2ec8b13b56c44d410bb54c19c790792c64d4911dc284eb21e10f1a5431574ac106338e911617e3d86b14e54c9590f286938918939412c2909812aa2e21e5251392647483a5434d45847493943448d1915d2722baac8ac9d22ec4e56912527290846852a428ca7626a5549294128a60c43a56279421dc219ab0fe0ac3d98b2de50420ceb11661c478a72be2fca991307b1d629c3595334c3ac1d45d1a6558468830a549c3b922142274458912ec4e493a1e28a958c62ea31a5e4de97528ab896d1416044359913953c53d5d21e2f29089293b2aa5d4b68f2242a689ab2a1d2b483aab21654ecb48b69d25348985aab26545394521e8c82d87b14d4ec9283ba6a54ca19410228ba45a4e0751ecbf12729a28a8ca562c95e13b0aa93241c4ead29a96d24a2d2c28b51432bc485b92a644c2652b05d51450c412c229661ca187f2264acdc97248c4957914546444c91a9a2563c85e541276ac8879592425049a8eb204f5))
(k 9 26 0xaba26a687a85aa6a909410ba12b2422b51131a5d4b39412b2d08cd28a19ab2890a9226a3a90d0752b252c8696d36a594a48b299a9c9790a5a763d47597b0b28c113a9aac611abf9952a6514959132f29289aa5a24244425688a268c83884893a4d41d48121a0d2a48b7092242568a1113061484b91415e45242d4b91744b565069334a5056caf484868a0a9221acd8b2a323d4565452ba28a9c893a4a2b69698b0a511e4e4928b705610c4445b58c334ae9454ac9a8958559a64084857b26a4e44f8a29a6ab8918222919652aead9431d260d2705657c418d319c2ac95ade25622291833a1a13c2d8b71ea55492a962224b4ad9112ba2dd4f2c29086b0ca0eab285352d3d4aa90d15b1229a88689d52c58ca59214941ec928a0a0e5fc5b90e10e2043c843a6a5749395b3042e6ad8aea4a48c4d521334334aca8a0e90fe2bd650c24b4b090d15a53ca48a12225345c96d24e564a2a722ae3352b3ac2dc5082ca9650c9c8a5a4a16e50d492324ac26a4ac3a91a5043e89111e1345b8ad182669760f6264a593543ca7)))
(k 9 31 0x52c4bc4e8cd28a25e29666a6a1422bca5097aca4854112f5e54912f2c4898979a115e1947a8a5a561d4b298728a30e0cd5244d92b52c5781cc9d484a78a49431422ac4899915ecd83e8a114e26c5b4d426a838a5a564bca783329a16c4d96254c48513047956534b794f2923349792b28a11d3b1a4286b48af2de2929099312b61cba94d30254cc497b2f215e51541226af8a493b2ba868978a49d6444688a12569689595f28a3ac286469990ba184499871369a88896226a3f89a92b2ac4ac8b08b4ec44452c5d30489897a1a12b22ca29491d60cc3ad35276969721362bc22c488ee164478932223342953b16a25e5a4579112ca52cac9621d6868a5aba54c484f506b52444d452568c8294a7244812c241c9d851048a1a529795941a4490811145fa5a2222c89692f04ed7133622cb1a96b28bf2ae0b2a22938d31425d5435242fc6991325aaa88892f08129296a9a1490b944d2d2aa10ea09070ba164bc8eb19ab7824aba048a1a0d2a494aa284889d92d2eca0a4213b2c6ac90715e2b2ad9432e29182046949412219a104671a4bc98916a214750b92c62b25145094d56c929622922269692f4ac17e889490ca1745093b0ea1dcb090724a574758bb4e424c6b943116284428cd15e624ca9572ba514a69552563c80914eca08bf15622c2e939494328590c21c440892a96272918b916a122ac8852aa5356525a4ac939213a4c516124653c5f97b27687899)))))
(br 117
(br 131
(br 148
(k 8 32 0x41962294334116959632c4528c128455892a7e09992e588c60fc20caf05f4e4236a79392ca2bcc50ab0a125c6d06b09e5d82be8d9330f61acb18c11265bc4193f2924954713a21c398bb2565383145d89e17c7488b0960fc5796e336102b195f0c62bc9f93915b5cc2398d236478b9a9e5093f26a5b4398d30bb334608991162ac5a8470a1314359392ae25c33487041ac697897926147315590794cc56c4b91e13f25e2dd632724d45a91512e314479d233e494b694922a24c5a8a49d211c29e4fca11822ac2389916a418b711e8d83a9591d2a9843a563b890858d2f2ec29297a5629ca79352b21269f895a72256a985db5e454c709f8850d661c2b99a4cc4ac9912b1d45b8ab0cd464498711063045248f09313f4cd2f07d1064bcb295911e4b4b691914e7485d85b53c49460aa61d2594a09452fa4cc9a8a72b2235150792b254c9587d2744545b5634849f)
(br 138
(k 7 26 0x322ac8d12fe5e456cb19323145c86b0f255cb9847a66282a994714f51450887048ab63145098d2f25fc569632a67481155930a53c589450ba284be8d12ba51c90aaa14f4d50d0e929e8d82bcb113548450ac21d2b68af8e92aa9582645a8810992dd2f4941f45c8a115a48549)
(br 153
(k 8 27 0x16e4e8d31822d4c78ad1322ac668468b193f3344089fa4213e52890942434a713f50419c9a89910216c558771069784e92f2b655c668a725c1722b4a095727c5a90d15622c5092b59c2949c8812e65b49588d21a584b39195fc27cc392b19a25e6088313a1ac5397607734c4889a8da504558c116a25c3188b3a429c4348125e4e445962149162564b892f1569f8d12421624b92b15a4e4ab903176b784bc7716e2d4b794110a2742f8539024344598a1bb58c58a321625c9792c224ca494111a1b4688a2a1a242b793520c4658b1672ba5845056f29255ccdb1a2de59c234b12b61023a44689d66c4592e11a14e4ba721761025896f14a334cd91b14e22cc695608b162419352722ad731416bc2722c4ca8eaaa85d93e0c22c44648d1ac08b25cb108b2ac3589ca5e3d44987713e4c85c8910e6304a48851652d44f83594e61c6689d3060eaaa8c54fc8f)
(k 9 33 0xab955045abe34c23d2f58cb790328a5885d1562845b849a722bc958772fa08d0754d4408c52f22aa4ed6921a1034b4b68c514e8c858a8a232ab897a4aad840a921629593910e5d813c6685c88c8a7a5a514ab92ead8732ec9f84891e3a43c88b08f15c1e4488d619a3a4a71391764989c84ba0624c3e8a11765885d49731c2bcad033a5e4192b29456c688811164e85f13e2640a140c9f2b22e45687753c6088507d0cc6693912d4345290335e66c206358c11350f26693e0335cca780f14a6bc771a628227d250230ee8d82b45b08d57c8729c27c470609021f49d8b51722b435847176588339731722943b8d30c62d42386b0bc1222c56310a29e8d8ada6a59c245252762d45d9061ec4584098a27e5582ed0331627cae90d18a5a4ab9ab1a6494a991b029d4953d41096a9e4d4a49ab1a62ecafa7229e9d8a9ade4b8a48c14ac2e62d8811763141b8871162c40f95f0a7ac64949a95334c9d8470c51621e4972dc1825381229089e2dc2c4c118a22c5aa7e2642389724c40c9d0628e919a5388da6a1a2958931352e4458471422d4102284458c128a5655f2ae54c9d8f50c118cb10a294e568ab07910a2749f15916c29c11b1a4b98b70b14ad5f6cc239452e240c2d8ab13ea684b9062f835629c469534847494a5142b48721a2d460853a6a09720cb10a72641dcab0bb14e31435862ae62b50308d34c2c49313a27c2ecd12bd47))))
(br 149
(k 9 34 0x33a5e1154a497ac6174489472922654b15a4cc968499662146989718222c29a0bc4b94222c3f96f2662cc8c85d10a2444c8d115a6693e19a2984988d96622c2ccc11322e4568be0b527c508ad21c4bd5b12f17f22a65c6728e2cc24cd31824b44589713217cc70cd53c4541168a8bb31c4b860a9e25e2945d21a2cca393320c1dc5984fabe13c4b9551321429788722a53c2f88a9722b4790cd142244609412de2b43c8a3a9226459aea27228e4face11506725a444464948be2144bd9752c1788729e4342e56717610ebf97527c8d87b0a656c9d057d150831a624cafa5231d2f28e48c5995e2364bc579950a103893e2045985a8be2363f88724c4bc9906b2bc16a4f98253d290932e45688a9294cce904594a24c2844642852910a1025a85d14d1e47721a21c971712e44e86d2be15e598978d648ca598a1d21294bc488750ba4ec5d8c525a51c9c89907e2e4868279164cc5555f05d1063f8af25c358ad2c452c22aab9472f64e4bab3e2ec9490d14258c208c52b663ca08205291151574a434c5352c5d94753c2844e8971ec5bc298671ac3148a9475fc4442363f962c184f91b21c232998a3962284a78c559c2c48a94b0b14b4a08c7a9e4e44a5491290fc8c98317615517c8d97d14a9984e8f6314ad83d4b12923f8a6896a6a524948931e55f01423394a6744c94f1661fd2914114a59ca390d0fe53c751ea1825d858c995a42ccb114f46433a4354f56c0fe25d290a11a43a8c11222b4aaa9214a6299a2bca7)
(br 89
(k 8 22 0x7713e0b74cc9d84a4cd2b62453f15951427d4d4640a113a4449693eb1a9e14a276acace14e9085284895e1fc5b94112e6283349f5fc12908e242a7ac631c5b94a1d229eac94524e4849f1212ca4942c91b28a49c9d9353345651105bae216e9f97f4cc4cc5d5241267484f99a86887052963464b114903c93e9994f30659c3f97f2ea2326692529621c589ea083564b19712b65fc7494514a2c4ad01749f8b7122999623a45794f2924955516309f3d45050d0e94d4564ad2aa0f256d110e95fc43844449aaa4d4b18b715a58a2a2524d44fcb125a2bca48b28913145c8a10e21449a89f3a454d2929e09430921162529412b231e888992aa43539)
(k 9 36 0x5891126a524a58a113e09e949034bc9185899a5d8588ae5bc17692a421623f856cbb174569392aa03f89e97a2a17612e4895513e4e50d0629623c85789f15a5549c858a52748508bb15a206588790a512e2b96719a7a82bd1527449c232ac88ca961671e51128e232bf9354cc4d5410a51473a4444a493924666866a821d2b08a38cd1945fc5314b4644b55943428244429a1a34422aaa13e1a227eb9a822b69a8b98ea5842829f8b293ea58af4940ee7491953424a2928c98f52c9f97515e5fc9d081179292a3a4203f8ce4e45782b07e1942990d16e1ec47848a065295531451c8c9210e625c4e8cd2be1fd2915b09f4cc29652a4a5549a866a1a21a889292ec5247492945444423c9f86b2be998cd1422341e49916713e2bd2509d11e2bc6097619abf83588f27e2924fa322668a866890ac6949ea048a668c840a7e3d4a093515e45494947272554b09621060a294d26a67d9128e6bcada5213ebc94b1222921429497646c938aba72344cd1254544a44557917224aa498d0b25349ca42252ac95512124a5644852359c122204a08ee484c50a12aa264485792de59cb291127252d0317112958c48927272344908ad2ce2ed1908190258825c194cd0eea39752d231c689191022824fc9a97156458d4b22a4e44f8af176868a38a10ee8d92131e64ca583f0be1ec8a8b70fe23caca922fe9f8a5a6a2824685912955c9683b95e1428184f972142608408b925a6289f93524427eb18c512e2e44887f2f240d3914125a4d49f94b2728685096228eaa8ad0c5464e953c106a385690240c689272ae27c4791921ca7))))
(br 107
(br 136
(k 9 33 0xb915a4284088b3143147f2ba2849486c8f231c608bb1291532ca19c8d93f16550ca0a5e584ad94a045314b50da17e3653514712b4a44acbb1b24389a965132ba849d2f2b253831456a325941e5670c52fc4acb50b518a5c8a118225e5d96f2b65d4bc93552426c9593527e256948c118e4bcad87f12b29c5d96f53c25e29d5b55418a8d86b2764acad9472662cc18a5586529e2dcae9412925643987f0fa26c5997e05598a978b313e2fcb918e2ec264b29334d4aa88d83fa665a85d9820673145f8bb16651c5a8c711652a1a10e2cc3492945490849853d2111e5d8569822642b52f09f29c4a52b2ce2fcf513b0913144384f0be23c638ab16e18532a5653f2f61eca994328e2ad3f0d64bcb69532f21c43c88d10e244ca89316666cb49610f68c93b0a55d42954101152d24e4bca094a6292b364508204a52ea2843b9612ec2ecad0c55546085692f27e2cc638a513249c9587f2d41561224598a4f80b33648b18a9995516a27c528ab2564bc939032fd13)
(br 82
(br 148
(k 8 29 0x11b2425d84f2843b95f08e5cc9f8278d33641785f0118ce538ab0d61fc2ec69ab23d48103b94f14e2793f0a134c9390f0be1ac3f9060813647a9321764993911e1631362724985b27e594559011ea4b52f0d914224c8794f27e64c9c9430790a43644f25a51c5590152c4b4bb09fa869088f31c1429992b2b22648d87f1ea5a8418f52e62ac1a49b06b1a65b87a932236388b52740f24e819c3593a16c9992114249c1fcc72022dd4b07950c364a187725a53c4dab22d4b30978568f24d4b487724e4842d8b5202a592b20e23c9f02745d87713c4ca9e3144995f0f52326c852cd91262f8339331ac1e52b15b5fc4f89091e23246d0f22c28429e3f8a691618cc89631271dc998a79651669f85987e0314cc8f0a74bc4cc5588f4e4d903c9a629c4d85b24e4f8b50a1404e903f93a27cbf)
(br 178
(br 108
(k 9 29 0x2322921031ad3952ca394320e56c9d94f2ea06731ca18359029793f09c88a4bcb495b2c2604a493b21e9f94b13e5bcb08bb21e57cad9692924bcc0881ac63585d29e9284944098544c4f96316653ca689298e2743112f4d42069286128e53c9f8c7176284a194d0c719cf517922622697a8203ba4a0e5392e258440d490a241c1151907f1a66044790714244c819192041154d0a1a4aa08464914cc292102b189c88a9296120e4292f3a44fc4fc2f9812d20fc299d243c2452f08b2843a43f96e1024e4a794d25e42824a35a1e40ccc981274226c2ac218b3a4999132ba585411351d22e88213f3a49790f29e514c0ab209d95d52c749132f65e4d289f14b34d192c26e4584691325c481897a66514ac8f20fe0ee2992f13e4cc818ab0ab19cac9a52824d527029c81332604bc9692865049a8bb49483858d4b2f25dc938bb34a4ccc097130e2294d1ea8d8458a1a961d2b18791430f29783b92f0f246575236808698b08a58a5a7e5bc33ae214c839190455145c4c711e126a0a262324f8a0aea0ce9d91b1131769793529e5652d)
(k 8 27 0x2061a69989b21e1ec7a886a36538b508156c3b82515d44c34c5d24a2843591909e969630b61844888108651ca78d32364e48190f2ec16e5d91610213b23c4d87f09140c4992d08a3591b1422e40ce459a61192442288208113c310930339224088b1e41163c87117422c9f314126a59132cc40c3c91331c4cc0d6266afa324fc9391b2b64d4149204c5494a7a96296a183120e0452861c4358b720e9990d0a64ec47a261331a4cc87b2d234c4c9354bc44c3f099a9622c2984591e4f8a590f1161ec299072ea494a388f26a4bc9314908d4d4539713d42b28c84a0ca20c3387125a3d44983f1725d93a079077245330f62ac8d94714b27c6997e14e133206539a646cad8b53a4206604b396128a43c489394d43a5430a1a5e8c89798e26a5f8204c71e44e5130a5a9240c5f91313b4e45093549c1d2a4a360a7244a38bb2824d4bc9992d25143f89343501))
(br 154
(k 8 23 0xb75a4364b489116a4b52f0d950413aa1a022d2a39912c229649499a7218e1ac8393b1a640d5913b20611e41c5b92f23650c308d2494b492d07113a7a849142103274b94844cc56c809332722e47a89f25a34c9391b4bca3a922661b297897a021b29396913951c1acb92642068094f524a192525653c2d8833065bc62c22d4b1fcd908b0fe9392f1434fc27e3f94e08629c2b87f46c2666c9a60fe4fc69a8e272404a787209122c9f04a13e2923b8a12d4e90808ee0725994723634cbf)
(k 9 32 0x8d8d598728e40ca4a76272a5a021494e49791b3148685253b272664698491721e56f14b4fc4652714741c9580d280a922e68694b0c51d4bf890b32264a19032569981fd3316a34ce91192564cc9789ca025bc8d9b20791692a66546918e9099917234ca187528e3a49392b12b364a5b1a0e94e4979432361ad790a4a02ba89792725621a99a8a20225624d331a62d4bf13b14b13e2fd3927e2044fd0d1215bc5a8c72864bc958bb24e898979ea202664818751851d25e495975133405491ea364a2ab6332274228a70ea36452451256684a58992720d952d1911929252d7902e5b3342284c8891176265331713148c93944d2d07f08186929e2d525524868174c54e444d472d225e28a6c9320d92444110d5742e6868c71ea5a4818e225e3641045a93f28634c8193b13e23ca791b24ea5853b52724388992664082ed492da4ec939951023d407149489976b493318a90829c8112534cb694d2ba43438834d33654ad8b53a43149c8628d25f82ac292a58d2514b39731ea2d44fa5e29293818b5a6e4d4893b32292bc81886c9021fc5aa664343887a9272645f8459d24e5015044cc458d32060672f24c85d93327e339033643498d25e1894d44c56d7516a24444d5d12f6143641d11351c4bd4f28649ca4823cc512253c4f93b24e4bc428b318e2d4d0a322065386c9ea504266488a7a0624c9c89993e136a18339722142eca71661766385d9ea2d52106704693e8c8b325e292a19412723d453975022916524c511336444d6f14f2ec9d03c8a1a4244c3a8a72ba23d3311316a53c3f96f49c4ed750f572421e2657d4bc5255b11968424e8c8c716a6447aa9a18ec684cd192ec6554128a364810d93a456d0d08105d13e53c5a8bb2de58c7a98529a40cbaa9232eb899909d10225ea485d2e22d4749991b20c4a094d4cc2869389f29e4ec979390392d453cbb1430813d49c91624ebaa422722ed0d40559))))
(br 98
(k 8 28 0x5b452cd911b5946c85090e52421d912041a547069082358208ca20e968364811c42845b92625ea286c8fa948c087d29a49ca296d22aba84e84794e4885592913e1dc204b51443644514d142276caa4214d27453943256574969392da5143e9210a234c458f22420772d5491b2434968932f24643c8ea24a5248501c49d22c499450a21eca18d31362ac3b97e44c09f274a192108a1f4a68d91262d4839021d44053b25a21486893a26ac841cb51745c903)
(br 148
(k 9 30 0x9311b2dcc11ea1c49a8ab1b216716e3d43d5591566c8598fa14e3f90112f0999eaa588b2da1164393a0fa609320930821f44c91a6546c96d3a42340fa7490125e6389794527e27c879263d4b38469161044e8bb0f25087a86b0fe5a87a8d32361dc958959071d26c87a89e49c13a7a8fe1ea4f81909343c0ca6ca4a4041dc8d96a1f4bf2420a49a64bc4994d10e3645d9670bb4842ac9f284b287f2b20664e85f91624a3c89a9320e95648d94316e2643c82d24a31cad050a6a49c6395315a96824d330fe1e43691b09a0e44d8a714218c5d92b12f15a6389a9331dc1dcb73d418121c279422b45589d13222cb29592d4750a38ab1361949691b09f3640fd0713a6990f03b9013043587f14e2ac4ea6616e8c8f50479425d85d83a8bb13aa496a13e57c5f8a713a4bc87a5650c2748396e232558e91434ac2dc930fe46c1e83f8da4042487b2fc2ac771061e4469490fa26c5091510f2ec484388bf0d61dc3f8bb2d42024d85d9152844047925a609160c0a869a8439264bcb292d2a61ac3c8f50fe2ecac8455491065a8d931c690a70c124c808959664643b8c71495141a4351072324acbb2a612629c750ca14e928ab07d0ee5a84e87d11a1944d87111e16a6094f166515431432564044792f24a54c998b71812eca29650b721c1f45d96a26650cb692b3022428a92f24a5949d0550ea3c94205b93a438c122a4bc9088d16a8d8509320ee4ac296a285a484928e916a104ad13524a1e49387720e464c89a90d25944d48d09d2964396d0ca22a9789908d51441cbb2b26c811aa588333613a3c95330e51c9a89b2da22c5094d46ca288f13f50cc884394331c4f89907f2d452d5904596d2752114b1ac12f22a5b49a97f17f524732748d87f12150c4bc8f12f284958538b313e4aca294d09223c458a11e5333d481)
(br 154
(br 76
(k 8 24 0x5cca19164ac365031361ecbf0b73a42cc4ea3611e338748e608b2866c9010fa49c358730f51dcab04e96e698398ab0ee2445fa5e166638b391b28631c8389b25634c870b72663f89787d30424c6c9332840e940c911825d45b94307722c2cc9d20e5a48d92f2561fcb509118227640c9d1421fcb910d2565a48d95920650c498d30a5a6634d0114231c14ce91032e421cc113653a963d45a57f286554a793b2de624b38a5b0231c6088d25e2d42c9911221f45c8e92825c525)
(br 95
(k 5 21 0x27c4883f25e49c3695b0c25a49591b0fa454a18531361743d8ab0c620274877)
(k 9 35 0x3e9013644f8ab14e1b4048190721042694924e16452469154b49252ca1845242dc6c8b30da50ce92d28a8a4a821143f88ab021ac2dc2785cca7a5eca9652060aa9d9270d62921647d04d90ec082ad4920e2cc5b88a4e82ec1ca921654504e86b10ea493f28251c8187f11e22c4f8a132231cf503482394e2dc3888316641c3d49b2742e88a9d2ac88a8ca14e53c4d87f13e2ec5992210e59429c55a5e1b2a384d16606504a26cad86d08a32a048814345990327414e8693b13a31c8189b1022dc4997614b25e5d89312f6b52506518412b52cb945425643a8625ec88699251164cc4989d2840aa1c49d0b393a48a0210e2062045981791b2865352f2743e84928aba85d8959a646c63903126838524871a629e5390326625e80ab21721dc818a4a662846390110413a1843b8d24fcb489f15b22a979031661fc998933041b23043e891312204819270390d48094228634ca72361825b88aa761163584cc9318e29c8096616e4d85c8912ac3048a8b7184e90931072565d85da661a6808749821941825083526c1244d031ca13a4438ab1b28a85d8a122c3048a8c20652e4910d91ac56d251662663647f174142438810a113e1dca29411264fc5b8874bc2e9ea4682594f11e174938350aa51c638490a73a44886124a9083b90729e4ac4849d2d22843f8b2a5e5a8508a1a2a1b42566c8f520297836a8e4cc292509761ac3f88b13618213e3489b0f52045587108729e27c348650e21ac479b24e87aa420b7274498390821a4274a71561dc4dab207aa5e6c8ba0d92065089b1021dc909220c737a14ea786d16e1dc9f88f284b2895b5206d2849f0ab3644d83b9221fc45846ab2748748a71244544d85093e1161428d86909e3b8a49561d2b48710a12ec4084f8b210e3f822c6927423ca49472b61fc34969236494838bb40c4ec50881ad2205212d475)))
(k 9 37 0x6542743587f14e30a6384f8a725644d450c756c2746510d2ccb9206304809750ea3d44e44b42ad1325a1ccbca6613ec290f28ab286caba534535550d94bd590d904f21e4bcb92148d8998fe53cba8999713d47482c8754ac3d4ac94e0ca5750113309990716e5d43294f0feb88b2a4e4044cd3925646cd92aa2565384398e10a5c8499828684e49d2d420e3d5596044bca295b256b4851c8194e4ec5a812664c8b0ee57c8792f13e296818beae20725387a95626c9da660ab5944d94b49c96ab217486a324c829cb92ec434594b952456c28a4c8c10ca2323aa9a2d427e999ea10aaa88ca922b45d902494909150853820f52368a8358ab122349472ce11511ea593a22a90a922663884291524c2924348112133a6a48da2a1023482d5331c45651324e4ac0692049d15a40c4f8d3494484455250d21749116428e455492e64cc81825e4e92b15aa49ea149204aca1a5392d0998348b513631c8da5e5948190213a898390b51c5010ac8b2bc84945921a9c8bf1253a42d45947a899903205010624fc9397514e4ac4292d1552ca8687aaba34c6383294311a5d4aa95b0ea5694524a16a609320f52264ac3b9950d2764979612f23a52535a5c4a285d04a0813d4488ea14e3284c90a2345f95d25a4e48a8bb365410850d9264a1))))))
(br 129
(br 128
(br 154
(k 9 31 0x2aeac96324e5ecc98af162514af83a4acafe57c23c55452a4e55c58d712fc304c7149284235212de16257ab605992e5ccb7ab643c578ce2ac4ccbb16f2fe9182fc8f2726aca2a962c62c423cabab22aea28af074ab6504aa89f49c2fcab0ab36456cc108d2ed610970c723c7b060ae626c3d94e51c26d3b043c4d89723d7b03d8975ec4f9bf09b1855709b08f29d4b02c91ab284d89b52c588730ce3a4918af2be5348f12e62c4fb5621ec9821c7b0af3a42f12715c10c4d89611a49c7f04d84d91a25c2b95555c3a47b16c2ca1eca70962bc478ee0e916249c8f07619ca682f2465cc2f8770ae64c8b03fb2a49cbf0479d23045889d1a631d471950a5102304ae8991422bce908f2c43046129617e3b852a421622bc8d56c0864788d0a62842c49b14a11e4082f09b5ecda9ab0fa65cd18d30b143c3f96f09b31c5bc5f12327ca38c594e1dd7f02450f1d23648f1422d4308770772bc6bcaa92e2b2ad9471a69d84689ca422c4508772fe48c6c976a784d85d860d73157182a594e6544787b0fe2bc62d5f09b2fd4f1261ac9386bd832e6bd8cb8ee684998539565bd2f1452b62b62fcaf9452ae27c56c9d14aac8acaaa5d4a48aaa5e5745a8a128e14e2c4ba92f2925154f18b195139584ce87708f55559382908b7945266484b0b5e0a5162304bf9772c2bd89328264cc386b2925d45ed5715630e9d99b11648c55d7317b5bc5749dab62de4bc5fa6615e295213a507)
(br 164
(k 7 20 0x9c8812665c4a51ea0e49385f52f1ea4ecaa82ad2759c8395b15b14e998408b2a08a093924c2723c97e24ea284e54d2964cd192825994f2ca51c9d899a0e0ab5052f12f13a1e49091e1332954d2aa2d42d44908d164234d117e24ea28e9182ac819c2448f1413a48c8c526651458d392942ca749212661f47a9452aa314cd0564a719c5795b20e234438590d6554478bf274244d11392765089d8ab2e666c9984cd3b41c8da8e30469)
(br 170
(k 6 27 0x3445a8688912ac5aa5e0d15652704593b5051329651c1d4690a71f42fd1b3024c84530a574b8856499534564791d2484a28cd18a30450969)
(k 9 32 0x3454516a22c4d95d5642589d2c62ccbc96d1261ea20e272b294515e52c5face2beae89b16615aad8931595b42bc2bc992c65a859d135d54110713ea3815e2c4b697313e839750fe2cc63a82918b2a36282282b39a531a6549196d102156ba8b308a6145a91b276938a702052f504e69af28e5d48d87d0acb527347aa462e23445f92f08a1995045d0f25a4d298d32abc8589d26442c56d1715145095d30aa784ed6717629c9c82757153c498b3aba56cc89852da46ca39332b2a682ca1c9235643a8930ba628bc89d9751665bc4e4af25e1ea348bf13941c25ec2a9a235591d25f5210a7a825d4d89c932260446d690c2284488899021143c889b0a0daa72a79811563568994b1ea2729d97f166342b689ca6646d4d13922611b16a235651421e4488972ea484e96a4272b39322262269cb320c744cab9632a65344f8cd2962766654f35a6143c86b18a284599b21ea176535852d24857917123648c639271325a55b0c589f0f251c538b32c62bc62857a7629a9c8b6a9e908b3a5e0a46c8e913215e90a762ec9797d2b65fcec9cd322194c294b0a627227283b1612141c6b1215cc59ca70978ee1a4a589f14e7144095b32a6283e9ea11e5f97916622889aca25ea08a3aeaac89782bd712eaa78b32b64cd4529409f29e9096324e9d8b518e2c6839650c5614598a717e2644854b0a694b2ae43c5f8d315e54cd496316ac29bd1226243a9c10629c8b293918a3d45910714d53ca58a7204ba8579392da53c9d963514165990a71661d45589ca962fc5d97d06a5c42a92115a274d114519309f41ca594a5ccab8c989096255d6d2725fccc8c14cc2f2a6891302334ca97d0ca5d45a9731ea5b4ad94f296484b88810c15655d46451414d4853329646c919d72fe234b48e92ca2ca9c8aea822ba5046d119236938aeaea266a296228a534d10f55f561))))
(br 108
(k 8 27 0x3b9272cc2951329a5147a8c5594919712ac163595251253025c53529a48ca2a9660c2ad7b2364ec16692ac22825d84d48f524be95918a48d4b28a2ec3d86294e5342ed6f0bb5ec1667a9573524944fa7649c58d1b2264e54f2da2ca4e489ace24a1ea125295130a5505652da24aa28bf2360ba9395929a5257913f2ba25e53c5293f5944f892a9225e494a48812ea4fc5fa8a25ea6848ade5650714105d97325d2f2a652ca6961166524264bf26a20ea296f2be25e4f87933243c9f8a71593d53313520e5ec8d9271eaa384ec9294b2ee565351ea2ec83814ea08bf2f231cb4a4a4ecc392324e564a694958ca291356c2ec504bf2b64ecb09754442f2748479621625d8ab1ea1e427ca7a76276938589454ccba887a9616228ea78850d6584ba8791ea49d73074a4ead849d5b28a6682c49f87f4e48395f44c4e44f95d2a656c8394f49418a9c9250ea514bf0cd52519)
(br 153
(k 9 32 0x13a13f23d592f62ac514ad167314c995715d2ce2d4bd8a5ada54d712762ca05fab2524d395d2ca55c8f2fe4ec338975c55b056ab63da32534a08bfa6a0ad464a694126a748514a99574649da72232a3823cf52ae5fcb69272765142e93928e59d550b997f2fc5289118a2c45690f28a5c4889392f649c9da5e15521e4e4a09112fcac8e924c26a5397626ca38d14e427d1927e12eac9672b652cb795f0bf93e3f8528ea2cab089caba1a72fe4f94b4b4568af8812ec3b85d8a510a6547a95d18246955097176a28a3955272a08c593b0d6504b797b13623c23d4b15555cad87f24c13b4649691e08a5d9390fe16c598409365882b0bb05db0a0da4da7257c274d11ea5344f89315a5552f09f28e2b2a099f15a5549c98f48463c4fd7f1112440581b0b604f5fdcf32657c16d570b5162b08bd87617231452ab611e558ab8abafe2942b03f96622cad0ab4bc2b5552fc5049794733e24c3382f1ed1305f2f64e44f8790974ecad8528c126c29c8116a22c0ea27c5f132164a389107d1ac568a113929c4bc56a424e87492f23414e4d53f2725ec5a93b1161981324e9562e46095b15a1dc470ac89727c93026c971825dca6a5e234539612aa4d4ab91912f484304cd28e56cbb16728a5b45096113229c9a9192b61ac3d88b28e2b4559621652ec589453365c4484812aa2725c4b99612929a86089d176538ac8a69629f85db5e282568c518f2ce74ca084b1165cc35819c332ae4fc9c9672ad4704515657425c589164d4a495b1021ac538cd15a528898c527c56c9323c2ac172478cdb0e5d899047a6aaa8188b62942ec931412b4bf82925591e4d5475bc4842e5592ce4e42c51916f17c22ce918a147564a708f334bf99f48c4b41d5351212c41d4a29134e427ca50a53142c4ad2fd07)
(br 95
(k 6 18 0x1d487831892a962ac8d92d08a484979390f2b291b24e4b4229211563b94a1f45a89d08f4444447111921427d07)
(k 9 31 0x630771e43a5492962144586d0a50d6534368510a50973a44785d2045a8528e22149f0932c4444929191645149d92f43cadaca04f84b95eb294a2cac083909614a2e8930e212e408cd2b25bc9687d16a484428a11d42ca46449a4a09d93e7484b8cc91e5745393f4645656f204b08b913f5e42943da721194e58512517129c4f92f2722c846d071d22729288f13e368ac93b4844e4a293b25e8789292f28a1669c8932364b49084fab22caa689b524911395544b4464232588b518a4784b92d484234909ea574bc9411632ea1fd6923629e5c9550f55244654509d972b896536e6a43594518e29e9094130e2750713b66cb18acaaa1fca4a6a05ca5a4d5212325382bd132464d4a494f4455b15b14153c56d5f1695bc638a715b524bc92d28a92844ca527c1753921e1674e492a5e21cbb13215612d2ec55a32156335111755042ca538a105b56cf504f12c182ad9160a62ad270af0908ad8528ea53862976335191ea51429d4153c43c8b3362ac7b12d52c25a7aaaa04b91e5fca717c4645255b296358aaa7e12e4b53b0a51271193144532e1e4508ad1022324c83451966c5c53b0bb27c4e45d95b4442ec4f95b2ea4e8749452e2664688ab376574b39ab56425c932aa50459c34d5d39e276d3852afa5d42c5412aa16293a422422f94b18e898162bfa264fcd79411ea554a48ddb3e5bc9395f21eab8908ac94f28a52cb394114d4b4a72729189087a94e8d82c4539ea9a8a097b03d452a822d4aaa425d8c516346cb68790810791425545ca423a52d040a5a3d44f9612aa5256503c98a59459d593025b4558b510e8c89ca8a2b29f83a4c54ec34c9185913e46c9c8a12642e29d99a1d25244e9af3829a85d94d2324ec9f89944c242b88306b891e2329089dab2102748a714f2e4bf8af4b429eb888c8452d4a284598a14a51463119484484a74e44851b0e90b09ea5094f4d44844ed351b4b141d47)))))
(br 135
(k 0 0 0x0)
(br 79
(k 8 29 0x10d29488a662663f8a115e0a54cc6912d0228a12422bc9f8e217e4294f4e42887505317e488194712044e58903394a21428af215e27519314808888ee1791011f4bb10a27486911234136b98ad29e5842b4390ea624a286294214d4e50d10255495818a348875652d24a14abc8cb8ee27280ade14a1d4b79552cab48888f215e5fc559013a416e3b88d0b24bc429691d2284969252224c82653b256b192f2325b49f95929e674a9a521b2749552ea14a4a58312350428a53caca524bd01163484294a0a2634c14a808bb1b21ad792de51c3f94b2226384a52313b4ad3515913b4d4bc8a72528a8b3)
(br 89
(k 0 0 0x0)
(br 131
(br 99
(k 8 24 0x485632b65fc5c85d2f625cbb27212158c9a97515e334bb2322944c8b948c2bd391164782ed291ac2f8b1a5e26aaa95315545425eb18f52da6044595725a5d4579154ac454b198b29a174aaa7e0a729297923156594ba894ab26982348aa864b4a98932824d4aa85aa56748ab91929a17c9f8af0bb564749392c69d84bc8d12e22c4a5391d220c335230e954c5ecd312f29a1ec4b9152b64b4458af2464ecc18832ea3a45ca5613b286978d1504d90514a4a564b49c8e94a4b682bd2b0ea6698326a53c568969ea19abc82b42e88b50c9292d3565fca98933164d5652ea15a5fd592424ecaa8f22b609b2ec908851a61e4458979265288325614a5685f1562bc9f8959325551314f24625254d4314344c4e5c11135044859514f2b650d350a996350c9096f4bc27289afe1635148a95d2ae95848c4b2bc3343a9215a501)
(k 9 36 0xa48a4a8a5646c8a286096e0f20dc931952b43a89d35666cbd94701f4b44193f0792dc1ec2e8d913cbf0ae15a1745f0ce13a4b8999362ac4cca12c44fc13cb7234515231764585892326a55c22d493342dc4acbf44c1144189119a2344b47512e1944281d49a91524a59c42b1666caf83a9b220c669132465b87112d2b42b89b14219c5593208322c339573562449f8ad1361425d96f0c629c8991b25e2654f15e12b226558b782c44daa663c569572c6bd9ab26aa78930d62465d8b985f22607cc396e1320fa2643a8b70f6504b292914217cb10b1176b183e88994248895aee08ab684b5135642ed4f0ca24a4a49a84b0f62dcb182aafa564b299a0752c49095929e2ad5310a0ea56915085163244c5147147334a72bc16e4d453a8e24cb196f4fc3364d49b31622c62cb74cc2ce132749752422444d88d0c50972c48a899504594cd1151754f2562429f9331264d51b1dc2ec2b9332c62445692b12619c1f95f0d65284a5430b65cc3b96d2824d49193323214ea4899949554568851260b62ca4ccbb4bc4552b1452820ea949491564b4328850750ca5689491a0b14054d14f4d42b4b193a14e528cd1453144fca2a662f85152b176252bd8a4ade55c3b92d24654c9991b1062449f9b20974ccb99630b62143b8ad0ad17c439532fe48c17d010f60d255ab22024cc979191322145289115a2ec6ca2615a4fc4987710629c53cbb12d1b254c499352ce4cc41a365b82425d51b22a594968ad090a36b898353c59d531065cc46c46a8623648c968c12ce2dcb696f1265cd5f1433348c9631164d4a29332261ac95a8e4084ac13c80976468af17e24a4b41d4929673649909797617c811012ac2fc5d849a822844285f26a1592eca99772c6b799b3161dc95a664fc28a9aa2a46cd1))
(k 8 33 0x20c4fc3b87e17c9593910a57c5046888b0ee4fc4c8572be2449585b36429e2ecd92aa2b49f85e15f4ac929191a22ec345391222b42994f2742969f8ad1ac25c95a8e29e16e9f92f1364acaa94d21c4ac4ad4f4043493f2e650d7f25e5bc2c8650f665ca78459b22442b49d0e21062395706b52c558409361f4504d10b71b22f85b056b16444ab9ab3364ac2dd7929e00c2b96f0b62445589b1112ec770d92144384da023f84e84e8ad444ab94d28a4bc929210da4b43e90d0b61b2494ab9112c495858a0226c688a52fc4fc3f94129a2fc4084b89a16c3488507f1562ec45a2262851468a461b23297528628e9592f2425542652d05b9628680b224450a8e2ec958ad1dcb490d2fa9291110a2944e8c52bc164608a51722845695529a26cc7)))))))))
(br 145
(br 119
(br 88
(br 135
(k 9 28 0x276534959350f52762bca696516a9e9811394443d4a694b18b5149d84396a5ac52ab21475650d0b90b096e9da662c22d4be8b89854e4718af2ca2945c4f510d624e08a21032ea439452ca13c3d85513b27a4e4ba9112ca2d55913b2943143c85aa8840c872ca9284949c96516a564228f55c49385787f1822b44e8b529626caf86d1ea2e23c95921c222ac8b528aa6862a1abc8234369730d2ac9251421749a82d2ca8a8ce9130a591e4ec41d8b069574538ad0fa2768689ea7259c4356516714d4350314f2ca4cd9d0daac92538213d565791423a812b4f5992ba704c88ad2a21f4be8b22ce664579511c64ad3509d2cc4d4453121ea332434592e417b564e0a7a1f45693329e62d4704d94b3829e98925615e9a92715a675151471ea454599423321ed714f4568b31c629c57845302544509432fa49c9987d122695790752f29c8b893d0754e409eb88af14e1ea418ad1666e4509815e4a689aa1a454a8aca2b20fe9a8da0f55744892b296604a790d19a1a4368a126a4e52515909d28e7a8b54449914527a594b987b04f29e9d843a226148100a46694718a5188b14a4eca111e6945997924a0d24e9590fe4449e89d98209294f1ec1ad2b2762c89d2ce29e8a95e2d65ecbb94730a5e4b995924d29)
(br 149
(k 8 21 0x1292ee2524a58121c8895118a484b084d4872e51508744c4850308990e9c841894862c9321c339032763ea322e626aa89d218a4444c9034f43ace3074a7e3ac698a12062b8465712c2514a094d22210e3d45dd114a44650314d4845153911138c9e89c98a18b1f4488c52e4a71111421d22851525214a9085fc9d92f34e63cb997b62c518d315a29ca7a321d28189d98a05a2766294522a1167a93d1d25ca8e0b9454444992ea54429d3f1615dc4a5451294eca59391d2a18a88538e929a21c3aa7a2b6a08a6b1251c528f5132272928a88e94d415e4ed812e6484498f54a507)
(br 86
(k 8 30 0x464154b69a13a4d68cd4f459a06274488993122845c8b7a724a41d4949392766b45c5194942a281925294154929652da334d68a5252a08818da50c295591650790daa297514a284a19592824a55d0a1a8e2844ecd344c4e4508a5252c289d9034841051505b2521dc508a51321b4d29132321149d93944446471851a661168a85727e44c1721848b2425d4c28a325e0cead850a2a2b2a18b2a262e2928eb2741363ad1924a514ae9412dc3b8a707b2da4a4539652862844094133428e4849294113299a0e28a1912051928241cc498228e819ea1451843d4509132864587590e494528478962b63ac7f16633428abc8811664883344ea724a4909111b44942286d1223ac3d57d26493)
(br 148
(k 6 17 0xa791511e495715c57309d204519273325751911550c444c51d22849c93516f18a2828a8a519a4d4b8a422b210622d4724e3142429c8ea2b2ce8b999a3047aa0e14f4548893534c18aac96d28a49565)
(br 156
(k 8 28 0x28e2dc59d6f24e6b4af0ac9252eeb882ca8a56c93a0604895eb890335a6a45c8eb2da534a29274642bc929032ce1d4998b3ac63ac1f45cccd2b659c5c98529a3aca2a3228aac85650329a6296d0af5055d565595941d49135a2e6be9b50ba534b68b919a2343e8b312609444c5530a465990b386716e674b7899166b88b39c626ca8933147464ad9274ec3ac40d5d2be75471973103514c28819266644e8cd1b4226928c50da614a1057a7aa186689b1564ec40c9d8e324e34ca196f27a24a3d89b156594ada8a1d4245ad0999035946d13a2e2a699909105790e1423a93b122b886d0962ac479853150704c93b1d2504518b21d45082bc593344384529a13b28627a48913083264591425756d0673ac938af8ab10e6744c89d1365c4a1961564c296a0593151114118a2263a93d31223444d7d1721724ed4d1a5464315850c5284314a6a2290856c8196124e4ec4892541c2852116650d35)
(br 163
(k 9 33 0x17134a594468591022d51925e4f49288ca2a24c248288f24445289d12212caf0fe4cc9f91125e24c2985b0f652c378eb0ee4184e98228c1a45782b97922c928f50da1dc2495602c88a8f228ab26281ecaf2dca080908f0b253c8709114f21c5295b1a62dcaf8a329c2e24193d29a50ca092715e4444655d2a240ccc90d0ee11e0ae3f85f22241c5190315e08b20c7710e5a87a91a2761144690315e1ec3c9591ea0883b85229c3d47d0831ea50c0891115e43414a2a1b49918520630a2a84d2e45344c94214a5143f88d22a24c9286d146304a894d282284e909107f13b20c488a32062bc5109da9e3348711113a3e828ab650410627851a8a14a5c88c90216a2c93d0833d54d0931725e45782894624a3e8ee172464a704889d144578932224ec4083b19a47875849a760a6a762c90614ebc9070910b28890305b48191522d3f27a0d4a7eb884d206a5845b0a1ec538291414cc13d5b1632bca18eb2227a8a6875a224947d11513a5c85c9251b4990a50932d469925182454e90e91652644853b2065144354d2b61545294233840cbc8691644885c53d2645d5a53826d423d13082584a88a506710327e4cd5929662c9d8488fa8c8464af14e4182d9032265449e8f22f2465250bc94e18227423cbf9162bd190af20c9291328613a838539027a82cad49592649288315d3d43688110e4842096150411e1650308711e518479221223e86d24a20ce91411715649092527a15ea188718b5ec4654b0ac95e11e1484914e1b4409561ea3c850caf57c74a2a24221a1164f5032263a55931e5f440d65312544929413141d29294d28475)
(k 8 27 0x1214d45289e98a57cc28b524a818512da2ac23c34a7651443447aee0b34f440d2525e5843b9792420aa499412865148690e2424f46997b1564eca994310e50492843a8a276b297541c41d1313b38c8a8ac8c524a4d4a088b0a70ee4849da7e594c482c92120e584ad9530fa4ec86965464465152bc0b540c1ad0324e5d4913a45c94534e5e4164af2ce56d3d0b348486820d3d0b5595110afa7a464ad99729e8a88a942232122539262320a72bd152062cc3e96705d24d7715b11e0da5c94f0753a43c98a22a7a81228c90329eb894121a4d440d672a29285c8c50489d24d951040ccd4f44f54524256c518af1423d4a88d6535070464691723a44991634c758838ee29c5194d1324bc22ca122a3d4afa66b185793322241cb7)))))))
(br 113
(br 136
(k 8 28 0x50c2b49d90e09102e14c4d87b10651c8753d5b136484b092925a50c9d94129e52c8a82acca95b2764889d226568792ea295270af11e2ac770158a64f8488a78ada4eb29292b24ec4e4f50aa24e2e494a2a338a789094b2765d452a4e3984554b0ad49cc10286a5b0e4ecbb99737669cb58732f61ec874ac27a8a95d10a5d45e4a1a963145084f5712a6614ba95d2eea78a513d4a4488ae93609d3d44ca722965652713d4ad0f0579324a4438a512726c9589115653855856a969784296e087972116568b72649684395e24c538429421422788aa424bc3c8b2a2621e4f44f5711265345098521a44ca0ad613d454551475d41165694a22652c949190f614297a5615a53c9b17110a285390a54ecc709794b2948684290e4548c8a69414ac1728aa7a1594552104c90e284c492b1562e43c93b2b429a428a14e416f2b4872761844e890a7a4ac948a512152c8c92f3d415a7a92b304eb)
(k 9 43 0x4e5674ec3493d32a24c668752e62bc5387b3020d24794133a2dabc8b30fa50ca789ca6207d5050d1315d42d525022663a9a9c8cd2e24cc3e92525e8389d8eb15e4f889a564c89593b0a395d465653025cc4ad4520e19aa091a057a2652c9927619a869331665146292213244cad08b2ca624c79732f22045c8c528a4ad0f066495a9a21c2dd1311951c135852f227a5c86d04ad3d14e21c89a9a282578159822ca759255c4991412345689d3d42ce15e15d5e51320e9e87d2964bc43ccd12721c5948121a13e8c857ae24c8ca90d2343449c89ca822b4575a51514f53b04fa32ba855043d7b15e9e96b16e29caf87b1564ccb094f27656c7594b133464569ad3d4574ca8b718e52ca88c124e1dc34953172244a391335a34486a621ea1ea664a595d11a5d45753110f604939951a24349785799a2ea538870f641c9953412252c938832642d50d1a227c5947a94b24e408ad20e4cc87b0a51462ab224a13f565192a2232a68f515e0638ea4954718a5e4b08392da1eca894510628a4649125e1fd130869323d5410a1932958a39274c4568c49711315650f04e93e4c4b929414aa397115a43c9c93d28a164688c51e40a544cb696130a6246250d09a21c4685b4995e4265071a22044ea9a0b25744e86d2e4629450f250851c1750d15a4aca54b4614508c548410e31c992be4fc2652f28649c9994b07a90e1269793f2b650caf8ab0ea4cc9384f2b43c94524227e8c8851424ad1500ca9cace494a7a0e3ac9f93128619a24c334acaca5bc334a143c3355b0f52b24c4a193b2721dcad94125aa58264af4541ea87a7a21a9785450f15e95883a429a89294708728e66856afe1ac24c5093133229c3d8338af2f666843982878ab041c9926a284cd1ea9c83350f27c2b521042a1e62850a561823151516514e454ac8eb18a1e49d9430ee484968f552c3d49d83aae28c82cccd21e534a5887aca284968f529529))
(br 98
(k 8 29 0x41c6989d06944c4593e2aca50b22d45788710a2840cd146bf93e51cb896f1a6948408af14d40c898948d2164308a116a3a8ac86917221c9116308b1221f4228810ee145471294ac4784093a4944385927a2145c8f21591d25288727a418071244558d220ccc8a13225c4989613123349995124228cbc94a86840a2a14f2da948af1226e4669892ea66452d6724a44ca189ea56252a890d22a63c989792c240d0f03a521294b290d13e2e44293d22a164878b51745c421c1ac9d1224ec5b8d30f65c8a70512bc244b51160a24ec2094a1842ca16aa094d5646653d3123483885920c2d449156051165290912524282e94206927c3b8a714a0b2488d3092104c892921e4083b82c90e22ca39291991a49784fa26172c489128295a2209e8d2439270ee1241897d1564ec148712e4909790c20b41c8a68fa8884ad11284c287917d2442224e8a31560f4258830c21c49088a3323a8b52ba50539)
(br 138
(k 9 27 0x1630d12bc7a8615190fa0b2a092538243468868a86a388c87514e1f49f13d23223c352ac8912ca654168b3574928d12b43d4b906895e5b5510a1a7a879321ea4cd5f0ad1e4748564bd90f01cab6b193f07b31c939321595e44793315950c8c8499722cc928e928a57d650c726c758b18689612eaa38611022749094527e4bc5994315a1245c8e914e55ae60688a095e2745c91951c1b49133a11e4f8305414349910216a7490f28a584908d24ac5084395915f12716553c7527a50ce90751225783a8931e42844e902126c489590f296244c48b8b021269e887ab22e68694328221a7589598e2b2939320a12645c8e92ad350b30d11aca187d21a42851c8c95b1425e49d10a634ce9651433a424229e7a84790250c74ab2146498a12b4464c11454943a52b19d0aa514a39432fe3044f850a5649d4b0a10f287a524fca726cbb94f19718eb58eb0d22e23ca7a674c58b191e1f45dca794651c5082b4564cd8a74f4b5b4ea184fc4f5955e45c86910262436a961722f269c2f092244b1a5e13d2b243ac2172544ab1431955455b069c8d2e44099b31a4fcb88ac8a290855a4e163664b095d0996e43e9710b91e4c499d4ac54462ca19211261ac4fab20fa95a522865e4182cc932624e096150511)
(br 83
(br 148
(k 8 24 0x13d27413a8c97d24a2b65793d0b2a392b2722ca2bd0f0ee31c514408f505b59ca18ab1364acad12510260856d5921e4c4930f50a5946a794208526a34ca882933214d43c7512b2625293250c5cca2965296508b31ea304cd1a914210aa78a54b45347a84ad4d29453d5d27a90831c933a45bc9e94318e5fc398670ee3d4749511264b539142204398c10e95fca3ab613641863ad615aaf8ab0669452bd2b0ada8e4649292b16f2845689e9d250cc99330b2142514ae8e92a24cd6b0338ad2669caca2ee4d9a628612d2b4e953c2b450935087514a798d49c4f8a793d43d07)
(br 153
(k 8 30 0x15915b07924a2fa595190ee26ca51d43d8cd16e28c464850791242c89795929a4c49e9210ee34c5192d57c688ad182284275391592065349f8d30a326a6a4cd14a5e48c8ad102468b914d26a4e43f88314d334af88c90a2b45c8c125a7482c69a9d234cbc89f21e4b46089d17286841d592724d41d4cd50419a8390f21e15cf50ee4d4a695127e51c3987f147464c594f13556cb898507a49d5915912228e8c9260f541ca10aca1e5354b13f3ac9282856543434c8387b1362846690f166528ad834c6b1d65293d19a3a4be90a04a334988f50f54f54106726a26a9c8852fe296a68b3aca294a084f5595c4244eb0a5272978e910f33453ca58aca32a38ad09b2624649295d20e2624e49388528262c6697315a4bc759195ac9f40c99)
(k 9 34 0x13a43c59d591115e42e485106704595430ab0af2069a8d12be48866a822225692b0cd0751645c887ab2114114b38a319a4b43695d3d443cb595113e534d108561466c47a0e21e40d350aca1ea183a95a4ac990a5a1e41c8892b15a4082ac4891a3042f6879a9135544488b7264908cd2cc4440479eaac93206d3d4b295d3722ad111652b56716e57ca88b3a1e33449dc116550c535074e41275956729e5e4488ad1715d4aca3229649c2acac89129e5e5632ce26a3d43d49593624ca5a1e3329c8938ab2e4968a6939214909194c42829691904515914b0ad26c9f28228c758c734e3a87b1562044d4c12ce214c69850aa2e503272748a08e923253d2528a2c64bccc86520e5c4c291927e52c9c95129e49c4fdaf1d250c4645641f4b28f54649913e20c4bd070f519aae88c8b22c649caca7253c50883a5a3a45ed4353427a4caea03911a10a6698f3822844187f13a7aa62172a28bc92d25ec5811a9893d534eb04ca624fcac8f50b22b4638a3264328b70961ed3d2a24b48398b28653c758a110e3a42a88528a40841c979891d24c8870993343e83aa5a20c4889695a0f52ba81898aea2b55913d15440c8512d5142b539286a08a68a6941594508850aa3045c9454344352503d44e8d64095d024a06488931423a42743108113a228869d61ec464cd0eb27c4b44c8ee2bc232978eb0f61044098e0d65c875835a9a0c4dc95f2e2514748a12e64b4a794324a3c83592d0f68394a07503c919654d2ab23a4508b9282529850793d52114b14a4e4d590d1312721ea52d592e641c990a562ca792543c56c5445588194b59c5b90f15e2843050d1ac294ac8f225ec58818f64842ad4310d49c655b90ab3ac56d4f07d13a167464a79432949c8b9326164908a10672dc2746992127c19d0f53417212242959264a30eb0eb1ea9e84ca1a654409591595d45651929e43a2213153496911242514534b927a50c839254ad47)))
(br 160
(k 6 24 0x338912b29793d13323ca1a0e4343493b2ee28e4e44186d13e1c49a9d25d47593f15e266344aca42334598568cd1d64fcb718e21c89911)
(br 78
(k 9 26 0x206ac8f514d41c429321e4a89612420d603393eac8f21ec3f8710b923c4347513226c464839060a35649116e5283c95a43c2653904094a21e7a8d12322dc86a6233213e8ca4a24e2dc5649c92d2fe2849da0e4bc869214d46648c82768ca9a23c5adb90da5e4b909926a688688cca6a4b47aa6224e5589a9060b920e468831462ac5a9132324e4a3825a4388f3d4a392708a2d65a8b2b0a20c59d3b26a10655932ac85e4cc8f5664b58eb276332ba8d313f272b28910850c56702d154194452e4578b89062ac2e4b50bc9393d49d8ab12211442a428884c48c9064083c89a9723448391910253c204912565e4418ab26c2d46bc5585aace1b5112ea4942a9210f241c1687510a568938ac93e4645684ca1e1ec235211561044784f28669cbb835a2244cb305d5670f2889072261ecc29790ea1b41794e44f89310e28c339164c84c8a3a966b4c293b43cc12ea08cc28552de23c8c87b0f22142293313e15c929661325692116d20498822c4ca1e9a8349212325e4598ad26cb74f404c9ea34c4788524e9c84cb0a9e8868f52222c9793120eaca90715a5f4564664228889434e4559590676145347527613236a7a1ea6890d59406d2645a9214f4911470eaba8444ad312408b19394d44ec56aa220e5292b56c44413d4ed0f59443ca309990a8c8551651944f5a52b614aa19310b88999028c9ea0a159c7a87b2623ac5b96f4941433d4ad21e4c4a787aa4a154529c507aae23a8c287b20c2b46513ea589e9912b650c5454f21e49c4658510f2222cc410b24c4464695110b256c9893d15a21d59040acad688a2ca5647a8da14621c358934d42325689b146284d30b6846ab24ed112fa1142a8a10d256ca69330fa1d49a92524e9c8ad8164af1563e8a51351a44583c90630428e578a51c41d48110f26c2b649d992842643a95a28e4e4d341c4452b14714713e839392da29e348a113d5c49a92b48529)
(k 8 25 0x8caca5ccce8d32c65ad59171584b790f27e1e45353925a1727a858d4d434ad9251252e65ac4d95b21a978a6a7a4d4116b084eca5464cf9252a64bc9e96f15927a2ca9a8316a6a727a945276ad89a8b526c1bc5a8675ac4f50f41c1e4464668e929456838b022dc27631ca541c1c5650da16411a66902102438528ae99a50c9e93124a21eb29350a341c99056a0e7a83a4ad4b415452942948b194725229aac94325631c668eb2624ec8c93f21a9091309f21e4f46386995a4ac294eb0a526511))))))))
(br 131
(br 129
(br 88
(br 87
(k 8 20 0xb19472a2614488b51dc4982298a9e88c9964bc9588ca8a4b4c494107728e4ac9692f2829083588f13b51c1d42feadb0e674d88872762b6a08ee2b6a28479762ce92a720f6234a7059242508ad8c58875653501d547564464bb18a2844e8930360b45590f25686811c164510f22448f04728c1f4a71a6314398a51422725141447925a24c3e83aab2504939160ba2943912124a5142e8a5142248485192ac4650d13abc82c8251af2f2434e08252322854713a0f42b23b9352320ee869252563a89121e26a0ee3a89d4042720e96a24c99)
(br 83
(k 7 19 0x14f13669c558299964ac3b8ea26ca68ad0c5494494ab2443d83a8ad2324ac4d982074ade3794d11a0f8488929564786f1224bc628ad27223c7517251495843a4a5b41e4f524e51843848a9e6c8438ab33413d53c7525e4ac4ad451ea564b589b0f62ac9915927221c4c8cd1b21324ac929825350f)
(k 9 27 0x16f06f04351da31595ac92855af21222c99723615c498bb0bb0f6a784c9b21461320ee3e93b0ae24c6c8751b44ac499021d83ba1a03b4bd8b09d14624c530930de2446b08d102164569421762a21bc928814bcb290d1b215c3587526c68d1b25a5149c8432a6279633365acd59973162842b89336e19c3592725645819c6f0ae658b908b0dd99f102a38c3ab62e4bb13209c51c40a3604e4d88d8bb6fc4cd8b1472e29d8a28750ab4d49c8b9ac662c5156d23613a9d83494a0558fa5d85915a1e4608b508d28419c990ad2424ec910258a55c45a93521a56c488ea13228c5d9263b8a793b2c6644469451ea4d492902af822d5b01cc6756c7a8ea0ea1b9af15b4cc53d4715624c468de0afa025e44e4c556ccd8ab28a504999972c69381dc304ab24e15c2edab146cf83b8b2346298d195f24ee7840936544c58670bb24ccb90e15f2a23b9c10f22e4398c50de24c9399726651c6689d55c27a558af8238748eaad833b163224d9732c61eaa39160e64f4a2a72116464129793222443993913c0aa1bca39851476ac3e85722c339730722c865c3b21c1161d4e90721cc7a8bb10e518b88672425c9570672344cd27126c78488ab08126a2d4bb0ab17657cb18ce0bcac653d3d6ac67c61cab5cc1d4590ab49c2449914f2a23344e8f61364984ca4a978294488a78ea164609d21765c9211ea1824383a91a122164558690c22949288d2042042c8f21566686093228e55c9294d26a53c558352da4847a96a2821e42c9211023344c95a2756f23cbf89a81ed711222846088f15a21a62d5921c06a439721b2a688693226a0e8c58620996bc2585714a24cb583b1722b4ab92b1142b4368de09123c5099935e55c958d906d2e4628ad1642ceac90232d0f)))
(br 82
(k 8 27 0x2045592f2ce5e49c92d15e2da4d496922478408fa2b41d44845791b1d24ec912444096f0a64bca89452ca4943899a08a5189b25643cc50ad2ec2bc4d4a79752e2334bc92d404a10ad0ad22c7917226a4c81464792f2b24e4bc81d405410558773a4699412f215b2045dab22e49c90f15e15e0f697932334a70a324c4645c93a2824e43c92536426a27680a56594bc92d03e9763149689d0f2a788cada13b4aca3093564594cd03f48446474a1a29e3648ca662b2276749452663344cd2125e0f2968d92564e43645b4bb266a08a22664e49aa4a1d207e4d94e175464908712be5fc508d90e9534968a692d5e49593914f2029a89da4a3a93e14229e59c5092b232808b903ea02bc88c91e2021a828c29e409272c6115011f4a28552764643c9253646690d08f594c7)
(k 9 39 0x9a8b231c4099b2fe5944f8ab29a13e909410a149cb08285014ac21d594d4564653a440453d9d2da6443896721a4e83a8922b2276d4a7261453c9595b0c12729e8bb3826bca69673d428456c811d21f479055ce935253cd288693329a654ec9cd0fa59c23d3d564b18ea614910b29755654724a514514d1029c911d45597f21e4ac2ec9f332624348c72a2284cd0a68f5274d90d92141043a95a0608710d2204750e927c405892ca2724898119a9a9992c646ca389d2d45448695e5e48c8b90cd0855644f4f533a2828090d10d119534b389b0ee31c478409ea1243c8af19ab284895a2b22b54518227a508538ad3a4928b90ac9766249589121a31250901049ca1404e915925e9c81fab615e3c8558e9272494ada6615628c2849d1261243c95b15e142538c710d2ec750559d25445d9450f232a22d5953456c27ce9335350cd14227c8c95933a3a42850d18e1943a8ac96718e1dc4daca2e45349d3648d1350a3ab2a7895a4a13a2f223ca390f29c27cb525611c568a10999810e2544938473822b450af23a9390a746426a23c5094ea68614a695b28e53c9288129ca08473826ca7a29e56c9292b674256538b91562b43a8b52ca4d42c98e14f56495a1a10a5043284515609f29cb915a2d4e908b11e2b42e5471421d4998ab16ab381ac534a1119344b588d29c6391b13e59c4993b0962ac4595e11e4ec458711b20af3d4979a226c4bc5393b1365ccab0a728c094ad0b39ea508a69595e4564a08ab2e627cad93d1362b42c9222b233a9a8a69354bc7d12f26a56c21d672c655ca88914ac4d4e909a8978b2a096a091565194041f429c850e223c164688710fa3a99d2ce4348c8a124a3045789a9ea2b45a99a4c8c5)))
(br 113
(k 9 31 0x3c916116ac8ad95e63c8c8a787955c5c9391290af1324cc5d4cd1720561cc790871941e50f1334bc3352513b2d44848b13b2a29e88794e9a9871220d2b69131615144a49aa824f8999872721e45c81c49087916ea78c8ab25845c8a525e56ca29434d460aba1594d53b5fc628b932aab9772f24649293d11661c9f28e1bcc79452b650c63d6d22618f2bd272be43d7b057a1e1ec6595b2f65b4af9450b644c5b880a4ea996f03c89d99a2a65b4bc9192864ecb8a9a1361f43a8650b22e89e90215e5682ea820f2809252645d8ab92f0f212d1f45348b12f50c1d4af1654ec2651959c2044594324e53ca108b23c1154508133426c9d88b0c21d4408bb0aa50466aba11e9294a1761329e94124e43c3a9252342b46d24221e55c3d8ad8a52caac84d99a4b45c93b12f27a5d8575594e45c5214d42ae22d4f37e64c938dd89f6bcbd8a2abe15a9d89e93b25a544bb15927a9c8669791761429ea1e9498e096a52604bb9410ee4d48c9168d815759caf28654caf94f11e56c5592f16b5bc54d270f624e4583ca6643c8d9322e231c8d88daba2323a91a139514cd0aa2b655ca798b2de5ac6393321e22c12c9f0f632cb08bb0992ac4685593a29c43d4306f2e44982bc994bc5091b4d44e43c8cb48496835a4a68829cb10bfa9aac99913328a978a2b1225e1d57903a9b2969250992942bc99a322b6334a698e24a1624cd4d25a2951b0b7ab2a08b78bb27631c5bcbd8bb594ad94125a46c99a6a2a65044f93318e908a693549d0d)
(br 105
(k 9 28 0x1421ea478ab04f5ec4da52142294539d24ac8c953047a521d45d9161422c84684089b3d4ba8ee2564984d48114a4649c8f5172c78408a531419a9488b18a2e4a088d21d2125e364b297f2de09b2349588b15f17c9a941156256948810b230480845a9e142478284772b4c7016ca72344988f2bc0de4589a8a5232ab8c524a514b28d92fe5bc978af2c41429a8b10b121c3655110a2e25445588f13a1a45ca5a22caf86ca560b1364af05d9d2a08ac9191b26289694a31d0d12903105b2ce579b25fcaf9010ee1b45954f0a12dc4048111323c4044995a21c4e8570d6244a39331624c828aa687729e468ad1562827a8a115e4b48c851822a02574a991b30a2ca3286c84047d11a1cc458793d4438c712f29d3915957c28e96a9e0caa885b8aca8ea284b4a7214286aca3225e2025ba660f24bc8f2645050d12f2322bc4390d0ca5d880959334908a78808a7286242b089316556c96ab24bc668a1055ab24bd330ac976a289ca5613221cb94d42e4898d9494d1)
(br 99
(k 9 31 0x12128226aac8ab89f21e57c3a94f2ca11e29c879362f650c1595e14e4acb190f1d25e47b08112b3a4b515f4b52904722c4f4529271825583a55f2b29d82beb18afa5643c9d94f2ce948c20af2423044da524ac7495a11a3344ec4f94a24c226b294528454459052a3240859ca1256434c489f2425e4688ad4b40ea53ca115a7483a54f1212c6508348a7942544a195f31a4e4b897b4b44d4b3a7629a4ad4509f0621b42aab229a4eca18b526a16c3a9a52426690f4a4594c08ad25a11a16a4d43a94d2de668b1a422c65149325a43d291455644b5792329e8208928a6a6a4345d24228c4ad3d1d25c9760aa59c7499130a5f496a9e534959bd2a207525e5743c8af33229c95942304552865849e84cb024e5351570f626c5588132a2ed65129504208ad0991945356d0a129a55c968d12424984c8af1421f434a2608b0f64c89b15a2ac5d8555646683c84ca5e2ec5c4cd1264acb191312f08a9c82bc459632844998f0a6a9e968aca5e908a7871102a0856d211295c497899282bc84e521464a501f5591423a8ad2ba58c958510e95049793d29a15e8c9790b2baa020af10a4c8a284c887a86468e929c38819c19caf0b25643789f29ea284c8ba1a2b28772025183c93619a1f48109b21a3a84f4a7146508574cd102434968af1a21d4350a128a2a8949765045044e4cd0ba2523a9794944f4749720d11d2584bcab21648c92d14e434af985106404959251763346505ca9aba86684a4cd204bc8410ba0fa13656c8128c28cb908b57450c2642b8fa228b392b1e426c4048c87909214c338852044f8990f62e52f12d2820249d95d15d5649489b142498464969272b25e52f2525382ec809364e45c8ac88a29c1d294d9)
(k 8 24 0x13e162182949472b6b18870a21142e88330e27c5688522c468ab2565784f94e146c9893aae16129e9393d316544ad8934d42ba59c29ca11b22bc568578fa24c9f18a5e4a38b143c59c93ade0ab4a5394d4b89450ee5186907d29c6693e2b45a8a1232364bc8c51625bd33058a662bcaf90f1425e44ccc50ee5bcb70939792a228a9692116a504928c516e5889f08d4cc24e58a321252c50f26a868458870d257ca395708b5041bc7711a1625789123229c8690f0da1d424e589b24d51b0538b191a494b7946146af8928ba1a4608a115a2ac5047508d55c29d3508d0a22ac929190d21d4508a71822b4b7a662dc2dd1b045ab2578808a743cd1)))))
(br 135
(br 91
(k 0 0 0x0)
(br 129
(k 9 33 0x59c2ed474f49f9330c728e808a38a611e2f8b38fe132869450b12949a858aae49c6282b82de544d186f11ca5a7a5e4ab87d27e2948693309953c629362d626c7b0f52eca70a79324ed110d12bc14e3d89b1164ec868c524e24cb316526249c7a94526a4ec57a7213622c6654f1263142c4a518e2ed250b113255ca392f0ba44423cbb18a24c59c4d94e5c8408b90bb31c68dab1322c42054708f14cb598b0fe03e9624349890126c5d85928e1363d9a31654442994e1769c8d114f2cc578931164382647b1364fca387a8c524a2945c8b13361cc1596b59c5986393d2ae62cbf9392664fca392f52c53c5107e0ca3a95f27624c459b205d8c514e4d9332f251c888669320cc398c98a716c93867356176258538f226240447a96176518939160a6b5843966a792f27c29a14b2caac94714a29626d012e24c8b12da58452d1121a5149294e4d43d8bb27622c4f8d62022b45c9971261365d84c98e2cc2ae97866ade4f4bf84c88e52cd91392bc31d670f50a6a7acc89b3024c86c94d3d4b594f04f932668c11469a8b190e14d2a21e53527ec484c8a6a7a434358872ce3498518b0992844387930a6743e96706c9325d4408d14c4868ad2344284ca4a29a5296d2c22da9c9451761325c8265352724345286f19a214929455f42951129c29cc50990993647a8bb18a404bb95f2724ec459629580f523cba9652a255ca2ab25889f13327a4e4b189b1422d45998928a594c897519a2c4aba6a04f46693e28535256494ba8ea2cca708f1ea0b457af21311e4bb9a70924fcb895f166434b69472ce234b29450d24089c94531419a4f9b22721646c8a7444cb)
(br 99
(k 8 22 0x1825985b13e29c6887915a07924ca51722ce9483ca6a0995344f53525229ca1069115136949132b22e487033aca1264d8928f22969a8c393f3561a5293344a4bb15129657cb894d176978668498f24bcc58871722ec7b0a6ae252c5c9352a258429d7916514ac08b28f22ec2e47b63c4f45b48f22a234568a5252578b38a195e2d6d387b2269581664c8931e44588313e234438bb0694f42625286727e21d2f04b1165784395945452c4d94d14a29626449531272564578693345d84129c2842e8a50824e4929721325c5130af49cd916f14b087565152723043c8364a8a9eb285799a2ceca8a7aea2942a2a7a5627a9492f14d49d11)
(k 9 30 0x142057ab29385090221c564a7087364308578a11822945391a8693d0f24e4ab84c85648f06c90e2c4cb9329a8a5a7e49c3787f21a0f626a5888d266514a796727e52c2584394b46c3350d29c2ce4792b144264a52cc24e4ac9f8cd2ca24c9a96750cb588308612c158533264bc5d8a52ae51d531390af0ac94e55c9387d264468bb0a123c2b2539960af2624c92729626c9e89d19660a6a132a2985099454568a28a249429c850755e429c8134421cb9095ace0ce5384f14a33458859a8a49ccf9592960e24d4b987b11649c9891e16655d5328e948b284c9661262cc870ba166408438fe214488ad07e54c5d8d112922c5c8510ea3687a9572bc5a93d28a6dccba6a334428a68a12e4274790f526a514c3a7213211a544929154ac9e94b10a6c88994b0af21c9eab22ae0ed7b015a56bb8272b58c526ab39162d64941d95f29a12c6290d11e2d459aca07652c3703896a2445693609b4d4468ea0965646c97b2d622ca989b15a4089a8af2ec0964c825a7a13c4884fc991663448a92521a0ea3445c95f1262843fa6a21c8d15a23c5d94e0f232a4cccd22621c56847a7a2ec5c8ae132a38594a89472622e44588f0964345714e528988535311575149c933326668bb20223c5454b0a29674ad3f0cd0bb2bc42ab20cd19d3d28e9489a853929106214d90ba15c2788b0e21ac408a683f2844e8c515a44ccb27c25213e9e95d14a454a8a565642ceae9512b21ec659a72365d4998b12964594724e23d11))))
(br 141
(k 7 27 0x3164c96f18a81848a3238d0d22a29a9e8d908c8a392f5350315657ca72861034349e902206368a69664c429c80a8228e5b871a7e93853d03102b8840c40a4e568a3aa624e22c831473ac15e16e53a9a494d10ada4e9a8578d148416e6c9762b669929)
(br 99
(br 113
(k 9 29 0x8999a9c8690ea5d4b094507d4aca085ba4a2264089c87d29464cacade10429c790a528423c6088b2569685948f2d64ad3d1794a44acb30d950c5690d13b1821164449d888a7205921488a7a4c84ed112845152917613e50cb91652b43aca2a56132445410990cd4ac8c8810fa5288695708213c3e8a1252294b51454c4132a29432622d45693f1724b4a08a50f24f5751294943a8669294042322e48d0672ae56c9d93210a888a512b14c66d9302b52c4ecb744d4711312d444988eb2522764ac5a9412624a44d96b2b63ac5d93d5441328692d3221e49ea8a55ca598d202a789e95114750ca595b04ca22959252622625d939051d5736e2ec418b667ce58ad9b26ac27cad94156495895a222a2c988715362c0864dad64fd1315b13227a5d8b58bb444a593f25629c9297257c294869392824ac7594b40427a59ceb2720b6899731764ac25652a2214a6c8a589e9d64ac851594fc5655f17516a989254652f09e9132ae5f4ae92d262a393b2824fc868752322ae8085aaea9082d4538b3242494c0ae20995c4ad0a990d265013362848c8b92564a51509f2964fc4055909f2025eda912d2ecab99b2762e494879272485350af08f22c4391112f12f6154b0ad232758569191ec226809364ec4448c8b54844a46d09ca9a5049d9a22321329ca7e0c14c48c92125a4450d051c99252418b315a1b44d8a5282a289493d27e4349da2a0a14546c90d262204468b914a4b4a693b4d527)
(br 117
(k 7 25 0xb7ae61bca713e454d3a4e50c5a8af15622c4389090628450d4d404464b7ae258c4d4a19762062949e89f1424848ca5622a4f51114304ca868a8a51310e9434b895d2ce25aa189f2ae4ac335112422ac8a94e22a1d295853a82242a1a02a38404a7121454a58c1322564669251114f4989194a4454529112524344f8af2be11c5392629e5acb387d12b50c56853a8e4942e8e910e143464eb88f33e1744396555c868b70ea4bd3f)
(k 9 38 0x1a24944288b16e4b49f89f1722b42b565095936528a12765348885f11e1470ad294dd985176272b28b1a4a978a30811bc8899b0995aca58a08d585caba2d4868e92faa097113d0a56154d151674295910a694a334688ad16a5d50158c9085aa222dea58545012de4f563055ace228b929cb99ab07752c3892110ec58a68fe27ab58535a75143657717351d2f4ac27a4056329a27cc098b2d659d9f19317c14e4f4559112ca54cb59325e4439592bc14653ab611a56c8f1115b49d89593d0bb29c2043645391a17647850a2207b29c9912f14c29aad8b52229ea8e1715cc9f1352564384bcacb762d84acd91d23045a8ad1722649097926c30e4f8ad2422bcac85110e6ac47b1613ea589589594e11ead96132626c9e8a594654c5d8b183fa8e2b29095d26aa683f90e8084c93d5ac9da9e13511ea796d2ee4e4cb945276564b385f09956c3649c98b1d24342385f2355f0272484a294e959674bca98b910a234928ab0978a894a3a4388ab4accf98f1726c88713112f27ca79212f22b45a9251d22e4b29592825d99712b5bc2851114f23c9d95b2be4655716607b2724055b2ce2b45984d85796f26a146808cd56c5985295a4c853d5969c438a3abe10159cab2224ec4fa4e8180e917252c4f5390b9364a3a5e27a6692d2b62bd2b12f43490853a32494c097709294e1fc5a8bb15e674aba82584bc80996447731627cb584054d27a29a228a32d6484a72c256d2b15e63d3111e5948896d27665caca062cc93147099405430bc93240447921276304958b91428a929)))
(br 105
(k 6 21 0x6c8ad2a61fc499332563148c9151d64845291114e15b2bc5392b1d2314529211d64454126a2564f8b10da16e8689b)
(br 159
(k 8 34 0x1ea564b597327a57c9c94b25a494a291327c368ad11e718759a2484434b110d5944d94310e2728187a94e27214e04c95e3ad392de5d4a295f32a5853d1361b4cb88140c5b88193e5cc5654f14729417b38ca596b36ea6979161594969210e365c528719d666c4d8b32e659ca7a1a50c4e5131652b5271592265eca589b1b2484438a71d649c748f52da2cc4e4cb2c253d4105653d2ee55c4393b2ce3d49294316250457afe9a8bf9192264bd112660b2445290758f528e3449e9731b28c94525a494a088714e5945884e52b1d6819432224d49089b5c42bc5c4868b35649aa2a02c48891928e658e911626cd799728266c9da4e13932ca79195ccc5849d3d23265ca094f28eb395740c5b8932524cc8a8f524a4ad63)
(br 137
(k 7 27 0x5e4a288b3469393d2a22dcaf2ce4eca08ee2b49c9712ba13e9585350d2eccf832c8a87b27a4e4a89411365c4ae8ee22d930bb55c22d7b0404af49c9d97110e51c2f92b12f5bcaf83593e5ec8a84f0de0ee5d92534449c688b92ba5c43d89b2764acb78bb53c4bc6d07f25e4094b)
(br 163
(k 9 36 0xbaa9a5894128a614668659a22dec792f14f29488a0652c2ac88a42206bd94e939a72a61315643d90d1d2444cf92f49cb194b34e4044988315663d5b14654c992be08f40c872e25749d88b0a529a5d823221a4649c8cd27a658a72c5031032941d5411392b25e4ca8871c62945395728290886a2221a1ecab8a30b64c881911116558bf97337620c5390d63c2653b009914a228ee869c65057b0b11c6a98539a21b71dc485034bc56c9095f29a5ecb895d17655cb72bc514b29111ea4943145ba1a5c4ae9532762ec458da053a065d95b59c0a221c7f2a6344978b99bb2da4f4658cd16263ca294e584a08d125e44471a4e54cd38512be4ed4f106081a9e538e3484b885baf622cae96724a75869c3ad7b49c519572e257c9d8bb50c514ab94f1ea3ac908d94ac242658c516a2b4b0a823d4929192fe434288a311657d9517652c4193b2e22941754c48c8b9182294a72964ec5d8c51564f4d799711e4847a9011065c4b9a9a21a7197b3162222946c95e1712dd5317f574465672561ea4643a50326449cd127c44497a2a2024f529)
(br 167
(k 9 38 0x14acc9d681a026143d8cb296314655212b63652710e1d6588808cb18a514a889f1a25794d2e215e5d8589c60e32bd5d1214542dc7194313ea989ea520908cb1033a43d883136304c595b6545a8bb2e213e578979c614e1dc9e88716a2c4998a131652cad9320ee8a94d40432cd917235e948a69a250d3509aa0659c659531624a449c81a423688a8a7232cd838ca19414848a8771d22e48c8eb0de0ec23899136103232ad99b25259ccb93318a2747591e20c3149f29a45863c752d6214a28d9131534978a526613e5796518a56cd38b12be464bc8d140c7188315a50ca088722a2dd272522ed7f0758ac9313362844f94b22a26c6c88714b38c45921404ad9a71212bd272e2504a685b9768681014d4b28a51b2314588992d62b61d88f0f64bd0312f1ccb395d15b434a59a72e257c518bb29c458ad935127434b895f10e55c4189f16e2ec6c95e4549992958c20675a561154ac23d3d28622c6594d2521324ad0d44402d27ca281b2f22949998d132818af2b62b44d9292965993b)
(k 9 34 0x4c50118a2e4749795344ad4110327c9685444c9971063a44797f2ce80a6a514a58d92ca56c26240c40d67242514af14652d0d2661671c65dc749532964b4aba023149996510623cac9d626c3ac819792e656caca221592023050d0a758c3d8ab2ee1fc888a311e3a47a9572964cc4d96210302656711a5389d15a38c5d8c54ac40d591b22dcaf0a769c1ecb132e5dc7594526626cada7a14159c7593126a55c4d95b4941d6958f52ca5cc4789b2961d69293327a444908a34542a27188524a28c629732f2454a595b11e2948696527a4cc5389b0579c6ac9211628c8758da09f27a2b44d8d121aac8cd1ea514b18a320413275a862c214e5950d29a4f41dc9d85989d14622ca087515629d5b0992acdc88b1024ec5aace5153d16727aaf8ad8ab15e214ba8b528a2948f0aca7a53579059ab256ca29572a622c5a95f29a3f829cb38b54f4b116726299823d4d3145ac9f0a6a7259cad9a732a03f4f47913d57c4f5332f23144c4591a213e409962ce5c82649f102194978c514a2c4a29b220225e9c94513e4d83345984530a2e4588852663153d1325149c86f25e56ce909ca822c4ad09794e13e62a1a057ac62b53d2622d4a990d27657c8740c435430a69a209f4e4988ab9663442bd452764cc56c599322b44850140c5b8bf9361a2a19530b143519065a429484cc9095325e4b4a08ad40d110bf9968a821a4844589e96a2c55925e52cab98d30a4c49696d2fa296ba8baa8614e9c8ac94a5e4b28aca3226a94941404101484a589b15e5b8470da3444899728622d531212b42cd1138d27)))))))))))
(br 119
(br 129
(k 9 27 0x11e4bd651495e4a6995276102aa93521e1723ac9da562cc59c87a3227ab1a9eaaa5e1ec4d8959ae194bb99b12b56c5298b3025b4758a7a4e0554f4cd9730f2ac89ea960a153cb38eb2b2272939461464ad4d0aca5e2b49a92b2fc4fc93a3230652c4da1e5382e5130f2234b397905594a16710228547554ba97929c29d350b94ed211752ca69ca594125e0b28983f0675345588ca762f28785c939139114b682e94a2452b12f4f421a5649c8592ce5849ea8e5e4564b5256908ad2c42725242a2b184ea9e9a93b16a2c52f3222f22f2aaa7a2aab7858ab6272a684e4a893d30224455a6a5185ccb50b566c558d34840ee5552f5645745a97918e5bca8971242564baa2609a90d08a978aa534908a310296828c6329a2acb48558c217918451a92274a51632a24f4adaca27a878878b52b629c479792ca4f49ca325d8534a3a725c41a52b2aa5e4b78ab05289127628cbca425b4ac9670ca43c9f94b17ea484ec694f45249caca14e2fc518772ae5a4908ac956644588348e2292508acaf249d2f2a20ba4ac4294912f6545657d08a0852045883f122654691595942049d92f146565271641c49085645911e11e3490f24e4895110a2889c8b694a214288a3322584bc8a14b443c4ad1313d55c5452f13b12f18c8692d2da58c525592c22560c6978d625a9e8aa9515dc9c90f51c18c428911160b5210d5a8e5585588b0ca1a56707b10a2444e8a329c144434a49852b224d2f0e22d49c88508a0e22eaca1162563b87f156589272e4c5)
(br 137
(br 113
(k 8 28 0x27661c1065bb562ac4ed9937aa389b2a25d42a9871724644848d0a0a8ea98aba9e2a2bb89c96e5949785794a1722052d2ec10c87041aae4b4b794b0c61e44389964c2845d88d10e63c3c8652a65ec4d9932962e44c97710a4bc2ed1916c2ec5dc6288f2ce2b86710e3f84857d11a5948c8a525e4b49104856b52c3b94725645860c8b1474ac3d89b03f5dcd599b0af1fc5583386552c968abaa62b6978c2881295270368852e4204ad11a4644c8af0ca2942e45554b4ac2ec5688d23224c4c85520c5553d31c296959472f65e4b793d2b22566393b24e4b4c1)
(k 9 31 0x16a50495a4234c4682d1461953069083caaa20460a7a2b29d89cb121ea11634c568b31822445a8b712628cc28d718e9e9721025555109f8872acbd87a9a64ec498c74bc434484a6aaa9383d449c40aaa5e4b6a8e121146aaa562b42488d0da4bccc9855a42562d451d4d544b095927249c4bcad1224f446a321ea328284b512227e52cea9c108a534938652aa4349d5945e57505aa8e50c49c4853b2962dc630360fc51d3f0634340b565159244a0831a5e5289792b272594ca975166204ac9195c448443a5a9c97d1025b4bc93d0da50c228290722ac2494134a54c2a95130a28e464c297b30e28e6b98319d56c2e56f2724f4a094f4ac1a5711512724652f12b12f465750b94b41511545689d1625c989282124ab95d2d24e41552b1020aaa69215542ac348452e24e56508116455c9088f05a9724654715d4e4d8855b0e276a7979139564a18a8a8259411a90a7a2725b9ea5d828890a7255c4094d1561028c92b2142ec5b8ab09d0a255ca596553c5f8939211462acb114a24e21a9c8aaa9a5c4691390691c4409216141a42c9574f44bca10a10a14e52b052aca56c4e83916e214288a33225e4228a14b40e29caa20bb27a9794f12f55ca6897a7e5bca58d192f4ec2762dc45ae64f5210a7a9a9389e956055b52b89853320ba588a113b48452a565c98a1ea164468ad122434368d30ab8d71264fd2f2565753d0854b44ad2718e29499))
(br 135
(k 9 40 0x9a96b2a2704d69992f6694c6969135574be94d2321acc289aa8e214ac9152da5e426a5748ca96314d298529a4f54917726ab28caaea26ab38b51221621aca496516a565390ba2fc1195c4ca98329a2d4ba8c11624f54b3d46b8a59472ca4545f96b26a9389389aa9e5e4ac9712ba24c9eac626a9f9610b12ca28eb587922a18c60d4b3164fc9d9711765449ea8616b49ca31431595aca393b32a60cae9711765449f93d5540b15a4585154d40d75c45399709261caea2aa48539760872964fcca9993068a8a213a13521d152866e4b68d731a314a48bb27e5c8614b12aaa691927222a172c189f162174cb9951321629a93f2960f2a6843ac610e28cc72ae4e55115d0389a51325dd832fa5ccc896929a54c6758135e55c6089f4d49f85894a214358c52925b5291514ec50c13a438b10a35546649da86276ae9722a6a48a194e18a949394f45dcb59272a24fc4fd8709d55c4a47129a1ac2a2a791550cc78938a3296a993d2fd2b)
(br 149
(br 107
(k 8 25 0x568c54f43c89e94e2de8a8629691324386295117655d47155272272a88792325249e8544bb27a9d8f528e2652f1192ed2f15a214608a72ee1eca18671321e44384cade28d830c509345439b361460f26993d4a4a784f49c94667cc895713d5d42f8174a111a5d86f092c385381cca718a1ac559633164ecd34fc4f453cc522c5bcb584caee60c2485f2fa1bca78fe306455270174339020ba498a30b25d8870a513621c8a94e22a568538d6292428948e2176489a10a114a244c508518a102948722d410a21cc507d454b919b27e1a6539151e42524593f2de17cbe8bb2ae3f85a8c54e42b45c8c54f521)
(br 98
(k 8 19 0x871722eaa238c5f55b05d10e3b8439560af58d5706306953cab8a35a4172a794a171545950aba9ea682e8b11025253d09d29a6a4535494a42a2a796f27a624a092960414b1065054f60c4096b14f2ec3b894aae34ca9ada2522c43495529a4b45c92f0af28d4707b27e2fc4993d1a651c5295b1561243b91635a624949711215a457890a920ee978aba7227a43a760ab29aa4860c24a9a909550458e32fa58c1f9772a6c386969c28d6b1836545253b17e5049681755b4e527)
(br 161
(k 8 28 0x1993d40de7a9c6194b082e90a0f52e25858727e55cd2a9e27ac894b25a5045f438d912969a8265352741bc2753d2962c4b50b11c69395518109931c545470ab29ce49770eb584c895709d4d49394b2aa8a8304f52ae49c4fcb79325049a8b6aa228ede852a5e58cb08dca9e1bd51c5d97d1462ac568bf3021c4a59512d4c8ad20b4a2a9096d51cae8eb2fa644a693f2ae5c4a8935176c389314652c2745dad618e978a716b58c51d415242427a95526a4f4a497332218e97a760b10eb38d6f2a231c5d87aa7e55c9393b26a52d3914d26a5ccce8bdb224e4b895731a2421ea15d4b29255c5f99125e29d7d0b14ec6053d0a327a54ca6939292484b98a72d62fca78bd98eb685f4f52924f4a693514e6443d5392ad29)
(br 170
(k 8 33 0x4bd212de3ac939572761c6c098d0b59a1484c69ea5b45183eaa20d21ed2f24e69cb193f2764b4ab95b2a22ac9d0349725c4c68a12a23e84587d17455c9a8c20d29e83e94617238838892304488588b929e27a7a9a725a5049909a9624fc9d8a336a69cb898d0bb4f4a096a12127a27a349722d4850a71763049d8a316240b521e42d6a88a885d2c49f897ad20c2b88850a2204c692d282c482e4692ae5ac488ab1025c452c991424fca893d0f28a8115892422968a96f27e5057d0584c18d25b5475340a2a88ad93a1d6a689a9022b6d88abac61c6938b8a2a2a24556b27616aa0a921c62ac5d8ada766344c94b1854f46149fa9a49d39)
(br 158
(k 0 0 0x0)
(br 80
(k 9 24 0xba664be8a8aea214529892ee2963ad4d3222baa489fac24b428c5885ca5e4fd630b6a529c85896a187614c895d2c25d4a4a6a12f31c4bc994ec5f452c2c5294d453c56971484ba8b513522a3b88a92214e528a49562d27a8a59692649685aa722521764a57754c5a4b092d4fc2c652ca71165bc29d830812ec53d3f0a71dc4bceb2a6a889cada2e69d85592126a28c8a8b513221cc767426a4e8b50c22928a8992d29392128e38cc8aba58ca893f1631634bd4b0f222abe8870a5a2a4e8b1a9a4b422d350b5a92ba85d93510a1ec2e9720f2518759320fa2eca692613a52527151177454c885ca42294b097524e53417494a6a132204519512c25a962d78a582bd4f13e5dc458c74d49f8a69d609a97621c6089127e3ac4e98d2eab1a5e29e4d54714b5b451d3b1292da30ab497518e4bc5ca4225e14a9090a30e5dc52d472ae27cd3853ad62a2ba8aea422429c89ca5e7a8544979ea5b4b092d2ba524a694728c162a88c72d4156a48be853a9e2352912f3d45c9831632645dc5dca728e4bc4bcab21c21cc74558b)
(k 8 24 0x15e13a30ea4a8e2c68a89cb4e4fc2d48507765ceb2d61473aca88bf2524389b0c8a2a538ba921306b682c54714755cb79210b928c2f88b0f65ac4852f2942a23b8a39624a4b496307e5bc21d6b12129c5bd8315726c4f8a5a5e25e519ea1369d855c524492d229eb59396a4ae95312f58c51d472967a9412e617e63c9f94b53cb48a4aa61a653d6b14755c2ae4a4eb146978da8a9b0ac08978870b919c71119176264c68d325a2bca6ac630a30a21d354555105f10e0925daee1622ae578588a752c3acbf24215eb189110a2528a8388b1172c285787f21ce313512f132ca94906a4fc1547aa522ba544164c8a6a304a4a2a26a468911771244d48a8ca10e5a8338bb25252b3a09321c146758ab0719d6b899f0a352c698a3afe252b483f2e628e9f89fad6c595b2c615c8b08a92d32256ceb2ba55ca093915752c52d630a54856d0ab19b1a6ce9474ec7d0b90c14547198e1814d527)))))))
(br 147
(k 9 28 0x28419c14e13222a1a684c69d61e4b69652f20eb29e4195b5344ec8b16158c56d2d28225e9c8a6a922b4a991551c2b6b098a14e2c48a9af33a23cb296718a52c56a5216b25e52cc52b62842aca7372264a69552e64ecb08a53062425644585285e5244e853aaa0d25a85917b2b662801f1146722cbf0b9326328aa92218aa08c9a5a10d565390c559419c2c4eb4bc2b2b0a76a382888d14a2d4a08652aa568524ad51cb086b0fa162148b515e20c8b2c6124348aa9792641948f0992ac22cc514e16d2c2a78412842b44c94b2fe2ccb183f90e1ac628a71565c8634165472aa2bc3c86922c50855ac61622e836932488484bc922bea2aa188692930a1fc9c96546417ead94b2e623c3c85d14928e2ac3d92d1954ec5257925241941057a8e8c8b1887075a9641a9e14e2bc598bf1622944d85b12c3069d8eb1cc08f0ca4e97b0f20ac8c8a515614260a8e2bcc987b22c13aa389aa762ac7588b4e415b534c18c531e4bcd592910e339412f64ec6094b15645452a861162bd77055906275530831563f811e5088d14e418b931c2bc2843487f13a22cab16253c4c8578ca31468d3b147292c18a78a7aaaca842a3225e2acb188c932529221562522cea494f21c21d410bd8b2214a792f13a58cbea4210a9c82ac515542f68a9320915249084525a5f8585151321947916215e264d294a2b6ca8a4a76569c60a753c8c88b27629e51d152a65f45096721a58c6293e07915b29d430912acba853a5e43435953136464d7)
(br 117
(k 9 27 0xfe21c5a8418b92fa56cb394911e46421c2fc512e25693a1725088a9564ec1324eaee2a652c5f96e29421c558471025248c8a52fa1249d89924417e4eaae4e45f93262cd993f11e67c654c193f28624cc3ad654c59c9108708ab4e2949fa8653c5c89eaa2ac8164875dc50d4b13d2ceb185f94756cab8ad9552dc11cab2720f521c52a3210e2dc9ca765884b5470a3454429771392dcb288f182948a483593b4f4a783592662c1b8358fe11511c8327c27a2ad151dc2a25694f0c22dc608b50d6284a48a531c21caa84395a10e594470ba24420c43b4e2963984390a1564f94f14b2e42c46f06f09d10e1948306527c488b290a29e2795b2ae52d4709a9620b2568730a584319cd39530ba4f87b25213e5595b2fc0b643aee087132234ad1fc1e4a508c922294770a794b0b24e94109d4f4529492324a452d3b2b65b81c5590c11e4349291322948c98e1ea17e2ac854e4e31592721c628e3b8c718c4781bc638c6a18a789111e1f8a79432b69d9570a52dc5444e87125a30447a522ee55c6392916e9e83ea322aa23c8c9560c628c5886b2b665cbb88f2ae29e3b8b74d4bb)
(k 9 31 0x31cbb13221c90879162274488c52aa56c6b8294b98c61f4b383e8912acb48e58d21564c88758c1bcb1a9e122328538bb1ae3d85d8fe1763068a92926a1065294918a14e4895b52c32aad94929e18a9e8a7a961e46089eaaa2b64e84ea5221c328852ce9d824d430fe7a8544bb0c750cb387f30e56c8a96354c52d4f0d21ec478d88a13d4a198e0f6428284468ce5dcc296e07b31c50c792b64ecb49193043e820c9c9472caa59670faac89c84388ca9641863ae661c8aac60c1942a58e629e172484c39390f66394e0c621c7f052cf527251c9693d2ce1949d8852b52913b31429c9308f0c21fc3487b15a1745c8850f25285b96222a214568b92862943d852b0e4ec99013ca75c49d8aa8a51449d0b1a865249d93d232294ab1150de4f809a5694e489c6099276634ca8f513a244b89c651c6b8c535e1c6b3871aaa132c285cd7156c4ed3d1675242aa5d8de15518a1b4bb2924d44e9211ea55aae0c7096568912ee5ecb99631ae4ed3f00b25fd3f156ac87b2f653d432fc176a193928275458d510c559c176b1856a2a5d46293527219ccb9732aead85cd152b65d4969912824e47b06522a5f9b308d05d564505152ca1561993536656d3d1150872748c8a73d435c9b1432ea58d4b0d72c621c3e8c51221249c89f3aa2ec29cf527a5cc2b45f16359c4daee05350c568f55f4294a11653063d43d4a9a524d4a393d272284a8a922fa56c96b5205d14969cb8845564d99a90f528669d7d26a55c3d49eac660d551552ae5243c919162136b38f513a21c63a762b64f4588bb13d554629992426148a93565459c56cd7434d3)))))))
(br 129
(br 134
(k 9 29 0x9992d26a504a48872aa24cb78ab4bc759510a094d2e25f97516a4d443a561392924849695119a2acbf3145d8264539830de19d4f256a3981147176545592da28eb193b053ca72761ad470a12ec52d791635945a852a2626c5998e56c4bca68c519a484b38bf29cad8c116aca8a6aaa18a9c88b3720f42589f063274d38539472ac29c3f0a21352ca12c9d25627c14ea69612ca56c672a613245a661352645fc10a4ca724d4248aa9725f963135334369b217e4e44f895a8e4382944e54d1b2564a715b0fca984e8ab18222d3319126451c871350f4258b52c424229a58a8e54cc186b10e59c3f89d13e2ac51d2b2262cc5f95e1474acc7062a569da4e2fe0b651935023ca51c44d8b50a505128c1c85913e44c91052a42408938d26285188536427c534d91662d4bf13b2fe49817e4889f2b25d4968b90d360cc54fc352544ca9752ca4d4d928e1fc349591722d49905fa3643828cc50972646994e1464cc4d4bb304d7)
(br 137
(k 8 30 0x13e1a427527196bb96b2de296ab8b515a9982caa615a3093d13f3649784e86224c27c8d8ae1b24bc770c52ac4ac2ccd921c5946c97529e61caaaba165256504ca85519a564aaa5e63897a8e05093a1f456ae26644984397e1429387718e574af05918a06b294c72ec2bc1a4bf4844ac598ad24e368598b52044642945194d276999530930c618aa693b0c54fd3903f8bf4cc990ada7eac862aea50427262a420bf3151b1334b44fc51c99972236ab8ad276534ba8c14f43144843f10a50431a4e1660da4e4c51822b4ae9215541424096a0811fc484511822d44b82895a28cbb0b5132439ae18760c9389397e2b4598bb1564ec3688110e484b1)
(br 140
(k 8 28 0xc50e2a7aa78cd2962d44fd47147654c08eb13d58cac84b893294a78bb14f314d705a32c18c6297e06343c9f89719623c18d5d0fc35cb310f26435cb505d8c535c770bf0c52da5745aae2ab86595951c0a227aa7852ada51c5d8eb296b893e2ad330a50813145b4ac9632922745457d2f22cc4293d1395350f12b5dc14a9f87e21c5594e266364628b110e534be95727e59c4e52b4ec5dc4f50f2bc28e5293d30a63854d4f56c5449d8d710f314b18872ee2fd75062a762ecae9792b624c4e8af16229d1b0878bb94f18c4e8930f65ecb58c2ab213a4c957196998ac9622b2a395b13352c8d8eb2c621c5594d15e31d6509c98a51c4cc652762ac51c990a32045244e4a70b91026294a13f28e2954d2d24cc188812765b44689d2c22e4559b218a5a852835853a8ea696115e2649d96228e4397549c3142e5712ea1ae2fca503353c5d85398e2bd2d)
(k 9 29 0x282c183145555129a5254f09d5acaba1e266758ab18321c2c5632b651c2fc5dcb3a66504b58b58c65bc5c9892d24fc53d470bf27c4841c86326a504b58b12d25bc5996717e1e4af0bf144d3859a1e6546449c93209f2848749c58c931352ec27243cc51761e44c8b92a217ca79572ce26d3b0b8a8e0b921eb8a9e242ca8932c649cab93f0c52fc19c2952117628d4d14710f53c9fa76090a9e43c468c6538309321461763154f1665a49d9492c64fcabaa214e3c8484bb21cd70a796212e8785d9391565dc4f983276578b194709a184bb8a798a4ec5c8931dd2f04385db1aa39390f2214534990ca2d4c710f24e2d62c49f94b2c65d4b39352aaa685faa2162558a898e14ea384f85c97e2ccb194111a6b8ce9352aa9789989f21e5bc979a933a5d43893218e27c878cd1629d9b212b2921a68d95b2e659ca98a38fe11b524ab8de07ebf89917e0b546d4f14f0d29f8a7af216d55d3935c668eb15e2caac89582ed3b1a63043c8cd2ce264b1a8e63c579532f25649c94b16629cc7010e57b0e1bc630af0af4ad6736a16c53cbf0bf3ac4ac4e4bf15a2565386d1022e4c89620a731c9b063053ac6b39a612246c758539765fc5592b12b26c970c7142274628b117617e334508c60a731cab122b984c84ad7118c578871564f8aa8d92b29da5e1ae4bc2fc9ca9e3ac5a935176534c092b2da4ed3312f2c62566389a95e13ea68a892e18ab68b929a2ccb396d4ac2e4629ae1fcc298355c478a895d2aa55c4f98133653895ae62ba554cb17129a4d53f16352c18a25d3b2baa4897a661b25f9790c54e4b295328e53c59d5943c0a79462e9ae2ec658870fe26c558b313e3349a81a4d718a5a8510e21145688111a172538bf0f2274588af4853d))))
(br 105
(k 8 34 0x2e2638ce35c4294b28252a261b22c896a861b45ad850c751c3b8c5017d2b15a574a1a5e23caf12b13a4086c96e18a9085797656c498b114e0c54acbf0a71574fd292a625e4f4aaa921364ac9f8b717e5d4a994913a56c9e8a71622ec62a3213f11e4851317e31451c9f0d92dc44cb11262eca492922c31c53a2a1d622a638a72a64ec3e94311623c4d95b17635c5f9ea2de2269084f8d70d74acb1a7e256368428ee5947a8a7292454a9a6646c1ae4ccad86b10e2dd1313b25e6c85f8ee554588931762bc638a743431d35)
(br 117
(k 9 34 0x568932ae4199b2e619c5a8852842f827697aa24f89d87e5342ec870a5264334bf09929c5981a53d4fc14e9f87d2ba19419a6443d9852da484c729424cb50be98ea78a59c6176978c126a9495b0854cc27c2d45d8ad0c69794f10a29c3e8b32c61e448a2a28c29414a5553f22a53c450620fc238710714d44185714e13d38cad88314e4cca695313f51d571691729082142a86f16a11c268a5106544673763194319628c9d0aa96a284528570ee11c1f87b1464544fc9329e45827cc70b951c5685c93230438c9312222c3e8999664544e8cb1463f8539192722d45195b2662864e94f434116154438a74fcb102aa8693d62d3f155484948459432de53c9a9534acab8f53025b47191546c25e27cad8b52420f29487f2664543391b11628c3e89d162434658a716659d2b25c478116a3a7e38c9e9631665b81624ac2564596a998a50ee69c1f00a14cab8872b615a2ca4c9550d21545884c834a569a8b90ee21a4aca538c51d6b04ccbf19a2c4ca9394341f93524221cc18ad2865ac5594e236b785549915638ca49651b44d45bc3b8ad0f2a38b32042fcb29354fc2b42cd3927e22c8f25e1392928684e8a351c3057934e17e5595325e4f89595903b88b2fcb295931e4bce34644ac2fd210b34d4369491422ac409954541c65e5432a60c295845a2a27c559192d64fcc71154ec21a2fc438a39c64ec978ce04ea1a9993e1429f89c96631c569152dc27c9ca5293813e0f54bc27ca512f2b587122304e31464fccd85712f24cd78bb12e2645f8949669585991b50c27e6394e0aa8914bc4c8bf4ac59a2a27e4590d1622dcaf)
(br 107
(k 9 29 0x97881294479550b24b436aa22568684e50d2ca9989590a29a434349692b25943395304acb925c164814fc5d98a2661594fcc54844bcaa9672ae594a389c98aad89989098a5d431cb91820c72ecb50f22653d0b5093484958ad13227e3f8c114616e314bf0b2926968bb18e4585296608b21425e23cb69410a62ac9589931c4ac7734a55c9994a2442948107f2dc22c5b2a61acab8ab1969f9410b220456d8f133574ba8c72d64ec8689fa561bcb304c90aaa8a885b26620caa97608722cc5364286464bb1ea364b5826c65a664ec7a9752aa2d49a96631417645862a5259c6083497229a1445da661165286297e2663d49908b1ea3c894a5e136264d90671b232c508ad2522d4528bf2ea59a56060aee315332b25e4b79650c14a47a8d91763fa1e1162e4bba925bc6e58331e584aa95732a664a793f0fe50c28a7a18cc497913f4bcb489e98a1666c8598814a44acbf0c7565151130ab4fcaa85918a26c6588113f5342fc8b0ab31ca09210b32b626ca38a11164cd4327653c4fc4f8899b251d2b2525249a91549c252978a50fa244c08c522a18cb69272b22ec31d192663d4438cb29c1532645c8ab28e314519b255c58c22c9e8bf29e56cb787715655ca398a14a4ca5621a93895a824ec4352d2ba17e9a83fa9216628d29052a1a524ab94f2ec5392f2424551b)
(br 91
(k 7 21 0x6383650d46c43442921434418b10fe4086395a4a49d96349c31d3d08546419575056a26528434a52ec0ee18d0d12e5ecb3893a722bcb89532c65549e98a2964ec9f22a169654d488f3361fc57933282604b89214d40434ed2f0c65ec4e87f12e2ec8d8b129a264949353d4598bf)
(br 144
(k 6 32 0xc705c89b31c5f90a27421cb11135d42bca587b26625ca12565a4228cd0d22ed4709a1f4288ab15a2c44e8bf2b27a86d1662045bc9f04ba4e6294914e4a48a935)
(br 89
(k 8 31 0x14b16315e29c4a4c71322e49c9594f4aa8182a998736693a8614f4f5151393d42f2a1b1e15e2ae7aa3687861c9e91b12924e55d4f0ce879952e23d4ad02bd272da53c3391b10223cb194b14e5dd432e25749e9221364f94108c87b26a46ccd98f28629d0f4cc9695b03f94f18e4a4dfa9e24c3789c94927a4b8f519c6cc0fea78ce439bb14f29a62cdb981232a185fd83296cb8a797754c19a638a786721d8714319d5fcc3ac618553ca489ab2a9382bc870bb82b10e639875fccd86f14c1432bc8b12ec782594e28608750ccb97760ccd9290460fcc7863b2a3d857a368787a94f30e2644e88727c10ec384a58725a50ca59555b47a9152b629cae94f18eab846d6729e4b4cd8570a9a1e4b87728655d3328295895a1a2ac9d96b)
(br 134
(k 6 21 0x1392362c5272762844c93b1b28d971272554ac8b129e11b49c8b13a544af0da29a5383b8588da2bc669412d65c53508f29e53429a21ca89492ba504772bd631274cc2c4810c72ec4b49f)
(br 137
(k 7 25 0x8624c4399311e27c3d89b2b6272b992d4bc558bf0b625c458544968ad13e5bca698ea997b0a38c513a26450a565643b9752ca2ac528810c550497a4e2322b45454712218e4f8bf3265342ca63a7216c6297b5c41ea4ec61c4788626c2d98e5945f8971165ed5d09f24ea585344397131c9697b296314bb056a8e8d933)
(br 157
(k 0 0 0x0)
(br 59
(k 2 1 0xa38b9)
(br 64
(k 6 16 0x23c508428a14bd290962842949929cc713a25c438359763142ec5d0c73344bc4a52b1ea18e8a894a9249c8d9330cd264ad43c588ab)
(br 54
(k 7 21 0x994a43e8c50a25549c8144a498e9791b0a25c89798e18c5d98318224c508274872341ea4f8791422148a93216722c97043a5e53a5607629e6392f0fa2449991b50c5dc6396b0c51ea554ae949132439472365956d0b398e9386c86ca562ecb289122a32c318c5149284478931740c67a94f0a226a9489724e54c3289118a46c6082895a66a1e26a588ab)
(k 9 33 0xad21ca79a70fe314b195b14a2848a94133663cbb859d3d0a89eab495122a5845d87f0872bc22a4c93e294cb93d4d42885454f162c285dc25d4f22c6653d53464443a5e33430e27a9793e172c48579b25bc5344f12f69cc1ac614a27a5cada2ce3145296322a52caaa4e26a0764394e9595916b29a52c1720e4b486914e7a8cd10a1846ca5626aaa89a81752b2aa594ac8b29e83352b29427a9a94f24e4c89e8c29ea49d1531c2eea694b24e14d4acc72f22a68a8a52ca59cac9470494bce593552427a4b89594d27c979274cc3d44b94f18327abba361ea296639271490b22ec5289f28e52c8b2f265458d2f0854f4998992b28ca1e12f0c74acc88c093d2963347a9912644ad6128e26ac49792d2132aa86388728e9c8a58da9eaa684e4995b41ea639654641248cab20994ad3313546c10e95a9287aba05f8af0674f45288a8bbace54c9e93e22a9784f49f12f59d6309f09f3d44f0670cb2bc5d99a0cecb8544a794b292b185329a2946596d17653a5610e1ecb584ca5e5ccb68a72ca294b0895a9251c5ad4f2f25544787a8a22c64d84bd631ea62cc094f50c4bc294f514e2651912b454c70a7aee8d88c8a52d6aca1e4b571021c9e9492364cd35296304ca96d15a29459c359792fc3343c9490a231c5d8ad16429e63aca2c6a381c4af14a62859d3d4bc3141c4a54644d4b109718e8aa1e27a2955913d32254ca891913651cb29152b62c4a592f2f24ccacaae292938f5286948ab011625d4f060b062b45ad2959c2bccd27a5bcdb843b0e54c2fd430a627a6587b0874bc4d52714e9594711e5641eab895d1994e45ec7b1162868a8bb04da5e9e9351492eea789ea5216750d6b31c19a4f9434cc1f51b43c63)))))))))))))))))
(br 152
(k 0 0 0x0)
(br 136
(br 88
(br 117
(br 95
(br 151
(k 8 23 0x5dc5ac55513071a56155572ce54c7a95908740c5692a2261328192e27a53d791552ac26ab492927e2ac7a9392b25e54710349c12a2749a85912e1ac2294f40d3308f8e32064e49592a9089f947182a78bb0d64fcb795f4ac2648727a2525a82c92e2ba8c881ad62ae9984ace3266564bd94b2265751f24e2fe51cf5094a562ac439791062b4818970bb2664a4a588312e21d1f1a69093e0d323656c90a7e5b8575551ea15a8c8a8aca49c5d84a8aeaa25954b15d2cea3895a6a0faa184dab616a8a8a189a90e9e895a524841bcab82655519c19c15c81aae4e4752421061ec90b0e26a555270591155549092225651d290352d40fa4daee1c6b38472bea7819d3d2424e4ad843aa24a49706b1c61ec5696e09d1f4ab3bc0e353cef179664b7943143594ad84e4bb15e25c4e96912251d350ef1844d4b522a2ba4d4f52660f5665131034f43d49a89d10541)
(k 9 31 0x1215e4a095f32a4d449c94877932252c4a5652c242a1ad62569f8d31ea27257495a260694ad3d2ce029d2122cca8e3069254c4a4e4f49595d12b264264891434d5550ad0a1aba624b59131122d4950d64fc11c254b50f24352b14e8f824eb590628221c3c95d44ca988f9c62e44d49909089944d4d1276e447cbb053a3e9e871aa23929c893a2a2728c92d09503a94d1ec3397f22aa78c495357451cc390e2265a8a392750421ccb4ac2565ccbc9532b252c93a8e464cea521322264354d2725649499d27a4653313d40c2428991f1061cca7895a664a4b38a715349c51d6b2069f88f1ec9593935629ca89292ba18cc394f34664c8c91526a5bc1328686910d53c7a81cace21a898b792e32cd799d27a22d330609330e64a5272e6b58bb1c60734e42ae99a564a41ece309921c4e5470e352c4cc8f0e332c89a3e0659161cc3d8971328f96b34c49c4b88b10e2ecb795127a8189596722a544718bb2fea9815c538aa9162ec38c6b2069596721a77abe4f81f449cb52a6154458e325469a3615528e4587f07e08b47d5d14720c55451c1a83d0821848c92a2642e87d07e13491182274155225212662a81d4a993f5553911f5d41168f89104aad69c9611722aa4f93d29654c50d332829a8999761554844e8392ca14c8c8990c256823d21122464608ad1322322e51f0994a4f515924e2a24d53940c2e49c85d2ce54c9a89914e4fc94815a45a8e54c51d7513a4d460a4e77823e9aa8e3bd15050d472268f8ef04aa8e939331212b51b2ac2549484a95515a464ab10e0595549993f1765fca99ea25647c4595528621c9e94123660d1503f2944b96615a2e49a82d4a6a4e14122d1315a34cb3a8e24e2d4aa9654e4304e30349591c652cb391b51c4a9ea226ad893a5a21aa891525221a8c84348c93949cb309f4f40f6a396514a5447198329629c608992a64548c8b526a4a444c973bcb7))
(br 105
(k 9 30 0x5e44fcaf96f2fe1a43585314e1bc4987b1122e4a51674d4ba95502b25395522d1715f13b27e8b85699a2843e9211c64f83a8e343429c4f94a272294719192cc5445293927a2e52347c2aa8ba2a04f94e22d1709f2cc2a26692e1bc5549696f272534b915d4ec322b49550fa5b4b38633045555324615d5449092d2a656ca693d5d413e59a2a2cd172d2584dd9932e64f4ad96f0a625cbf85197f29aaf86f2a64548d83392650c7f0a74fca0a5613e19a45c9589594a13eaa87b12e454318559728f86b11f14c1353044ea3e454812b650c47cbc93527a5aca093b26646c91853484b084fa2638d4709491529c4b9192264384ac8b97f28251cbc95511254c918a127e23e8993e21c909152b650c5c93d4bc29c22e51c979725749d90d2a227cc496955448c872522cc1f45392b25e20c4f895a2e21cb49290ea1692248b99121a4f4cc8592aa60a6a07d0ba2744694d102434ad9692ca1e4c393d07e6088d972116aa92f14745d7516933256448939226464599322424e44f88729a5744f48b8490f2224a6943252554755e41232864bc4ad172ae26c671665c93b25221c3a89110627ca511726a46cb587b06f4bcb49592864f445cab2521d44188713e8a85741549aa2e2acbc8a72e45089594a20c4f87525c29c9a85522e4544b96d122104b08a52d24e489a827780fc8b159044a566147195927aae92313b45457c9dad25e44d5292324f8b332c4549d8992ca12b3bc8ba6a4a49693f2862c63a91927a4345294125e57813eb283594a22e50852972899512524f45995322a56c658e326a434b7)
(br 138
(k 5 14 0xf62247d2b24f92715929c9193347c598f527a54c948b7)
(br 101
(k 8 23 0xf52dc2729991f2d65050d10d574378c796332a2747a95529a59d2b13954c0a74342be90ace8f88f84aa425cc5194d2666154708b2dc465652822527a849d5f2324b49c9411ea24e91a2607548c939471c628e3793d2664a4a094d1ea958a7aa64f89d84a9131c65345188327c3089d8de2d461c13e909392322eabbaba2769e94d4ac435650a715e47857827ca71062284faf21d4b08ae8a75544a4b509f44cb288f92b435470b52dc27cf5121504a990e06d15a234b294e4ec22c9993b2549309c8a70a707ec291220c4a87d14e4f8a3a52276c8a3e5cc4d96111f4cc21d1b11e04396b0ce4f9272668f9c63d49e82ca1a2dca9a6a11f29c27cb72cc27d03)
(br 96
(k 9 33 0x9f95e26c9f0fa56c154a711f2547182462643189330a4cd3f0552d4b689b27cb2a323d42d5432364bc0af13e14c39943276b494f0af22c27d992e61125593308f28c3688147c9e89396e33286a6a13ea98ab90d0fa50496899a5e3d44aa262264f4ad9232664348c85596a4d5030636342642464ec438690fa5b4af47c29da915d16a8c897a7e4b49e94d0254a889f47cd495e5b52909f504225271364cd2b0a726a2dcb31192b427c3e9760af27ca38792fe5542084d2964ac4988147c8308e2344e95b05592329e4ac2ad1947ca70af0a747c8703f9552562644985d47c4e8450aa44c530931023e85792b18c4d420d2908a18c2c91e13551cb713616a464969652b62b28f94725699827d1f1024646d0a094e5680ce4f8ea20cbb11340c4ac8f9290a7464b31552f24650d0302b491922447cf52bc149a92262dc4d88f1661f4bc8c09a92f24b52911f2266a4bcaaa12d465591471062cc991854cc9545c27eb18b72e6204c697d2da54cb294f2b66141d46d4978b70f54ed4711e4644d85a93e2cc5691b14e1473d53f5442b229cb68b711e26d232c6a685793b18551cab92f13e28e7a89b4ac1d45447d2ec0ba0b23a99930aac88d15a46c29c8c88d0da2f24a93b3524bc5691218427cb51764ad3d04aaa2aa826c599ea3c89e9a91a42bc38c4acaf51c4f89b09f2ac568a6aaa29e5d8aa29a8b83d45a89f256a68ad49c25eae88129a594a793d2f215d564bc97511245c4093b33a46c9598908a3a88d16a1b486955504594224a895b27640c9391b3b245cae838d914ac4dad22cc615c12824346459918967447ca399d13e4bcad83aa9e23c28d67042164e084cb322cc30ab4a867a81756907d645551891e49ea6a15e4ec8b8a31364bc918ab16e0fa478b306924628c5993e2f2ac98d4a4ef)
(k 9 30 0x4cc4d416a3d49f0baa328689ca4255a3e2fe4e4a7a7626c8d91331a54c3a939296244ab2da4ec369210f54d4a994d28226aa785649f26a114a7a1a14ec689f98723e14ca7a26166ada2e2d62d67a89ca4e1145a94f27625c830871354e49197f12e634a99c626a0e319c3c91b05e0ce4585d0d61645084122e8f8b52c250c29d3d27e53c3da8e16613e5595a11714e5994a24227e8b93d4bc0b20b30fa38c3c85529e8f8a54a49f0a11a45684120426a2ac9c90d0c61b43a8b50fe25c568b32368f9232a65189c88b88b94729e9ca665d48d94127627e97899a6a14a908810a52cca885c9592764649a88f1667a8539190da5749096d14a1ad2927a5b8574459330869694d4baa2e504b31176144ed3f117294a98ad28e154978990ea48c3d8b54ac11e1ea16a958ce07c188478f527a5ad2326626a5c8339664844d93e54ca08432260fe1ea4348f102284b68b911f53c2995b09f26c24c9715a14a3d4b345cbb0a3a2e38d03))))))
(br 119
(br 105
(k 9 27 0x8b850d1726e52847ca389caaa465170458558aea3e8b89ba069a97203345c9f06707d26a1065449491647cbb232434a50552b445c870971853b15d0bb2945cd172522b4b2966272b6955102614ba94d45c7195b2ca4f413e45912544b49290c26284dd17173575791172fc518c10b49432943b9590b21d4b09392aa2b4868b31824f54108b0d950455c751562bcb29292f248c8b9362aa4345549e9832722ccada4221a8d91923e14d2a246427d471692b2a093f27aca8c1574504282978ea47c9caf225e29a4e49e93ec28ac8b9282558908a56942ba55ca59512aa534bb17246c5f919272b28528b90aa1663ea4613e286b38958acada5545049ead6a38a08c213e9d96f0ab4fc5555723647c19d2f0b925cc50bb2463129596f2aa0aa08947cc54e41d48faca272978b2a3214a6c8c145d130ae972aa93d23648c4f8ab25e534dc8d92d24a4ce9192da5646094112226cbaa76179575132642b458ca518a28c438ab206264a71230aea7a1dca99852a2274369ad2aa568aaa966544385854345d15)
(br 95
(k 9 32 0xab02ac91364a79752961e43d8254ab21a5351b182314948418ab38c5ca4e09d40c9f10325c5a89391625e54c2648c95937250c4f8ce4a45a93f12e1fc4d9ea20652871aee1ea4984594f2ec1763e8f52565045a88b57c2d6504959212ba59cab9564a49e85731e4dc5d9772be53c4d49494127e4dcf52bc3d48192743c0e322c9594e484568912724390d1b20b64e9192b2242bc82ac9954c5cd6b0830cea589f49c9b89394343c5287f0ab2ec2d693ab624e9787a9262d49fa8e23640c499661431431ea578b92b65d9731272cc484ab1261eac689f14f5544550f18a4e44bc958aaa4e46455937272a99472b28b8879412ee27ca39392b213a2d52f2dc2e46155527e0d95545455d2f616a4b84b88e0fa81a5e0b2b283ea9630a2accc98a2aeac8bc8bb095554c284720612a95a7a1a755422c594e44bc9ca2e2064fd430e313f4e4a3a1a2561654d1660e35547a8b514a5946284525e1c6a68958b21fc4b8629661568189b13e9389595d1794bc9f93d15a4e45aa3225e46cb70af12e2ec51d5f1471764f838d475ac136ada2e2362b4448471664fc4e8c52ac19cb548513)
(br 108
(k 8 34 0x578451f44ec6b2ea2b2b28ab12e204268528671bc868910b25542446d07b1d40a519c408ab0aa5553b0fa15e4f87f1224a8a184d4a1a5629e8692f23e5cd3b0fe2e47193d0de5945d0c21634ac47c9ca2e22e9b89da96276ac89da5e2768188ba361554ed4114c2e446d171dc2868b8b92ba38c8192f2ca5548f0752b4bb0832dc918294b923e46c918ab122554a087528c5540de3a93b14145c4bd3905792a5597648c5b82952f172b289d44c38ca708da6a4382ba0ecb79595545c9766146556529a1ec4984ad3b4d4578a314e1725289da52254439231564d8554948ad14e9589b236565150e32aa938a191f27e44c418ad1225949e852a6e4a49c95522a46c9388b94f252454539272069a89da8259899)
(br 96
(k 9 26 0x22d4725e4ec558b512e45c3f86713e13b1764a95513e5645385da0648cb291516a2ac454ad26c4a5430891324a4539034ac4acac93723247c9489913646c318ab2865ac4f92322a2d4a309930a574a88bb12746c9591f1554d40ba2ac4d83aaf24c89514738c4184117627c2a88d6641324aa7614d0e32b69d89f2c6b496527e314b6923372454d49796445b47902ac4f91726e44a6a674628a0a1a594615511856a44a9552f25b58904a9955d4d29852ca45caea322866649aa7a30643c9191b17645d291270f610f29a5945a95d664c597b35a1ac9da4635a8c89f13645c4dcbb156554c2ab25781327189b2bc568bb0bb45c3d82091248c4f8a315608a2645751916e5a87914d27a3485183e91223c4b95513e2d48b98a13647cb344d3728254c5b94f2b61693322542ca563e8a685aa329d93f2ce2a251d2f0ae9125d4b484921e5b4c2965236c48a39512b659c8993f26e4bd430e35e41365d91b45c598a68af25e27ccca4e2ba50c939371162648b9471e44bc89ab20af38c1564589b52c8787f2362cc9f96313e28d2315927e594af8992ea2a2979372464ac5a91747c25ea8941352204b495955456444a2a2825aca78b514e52c21c992b62468d84a95b296554a3b523329b93b11b4bc2a8879362ac2ac8911f2ec958814f40fa959470bb4ec9b99d16e614aa93d29e7041f4a7072264174290b2132cc8718a34bc58d171472b647c9e94f25ea184c9669a84d48f95513a4f4bb2b248c538229c60b24c98529a7043c8811a4f5)
(k 8 30 0x49c1ec818fa4fca191b0af0a32e4e325228e9d8298ce13e0622c92127c890f4af296518550962462d93b1f438d0d0da20427c9506728415e519222068da9e1162449d9662424a52f02454f38c3f8c204392f2a6294e325256ca32463784592e23c40c48cb329c0b928d4f15e38cb701fc2d943276899772b21a49f91f12a48c878a726e2267191b1135e4af0de1225992916e4983a87d12a0e4378610d22e41890d0da204478b32ac16544ca695b2b24544890f2aa4dcaf29e46c948598ce29cb98772561572bc8d96e8b8a7812622c870ab49cc18752be434a69464dcab8b30624ece327e1469185516e2945387f2361a424c958a3a2e5948a9750fa664aa93d2b24dc2ad2719953c224a303191322c3b871a7625c438b70f60ba559570e315551d2704a2268b89da36908a72bd411390d2112898b70ce29ca788112228cb5)))))
(br 113
(br 135
(k 7 19 0x95aa60cb1393149f53c599792661b229ea993328e1dc8d95b2325c87aa460f526a4cc9ba562cca18671b351c4b88f0c26689a99a23c4b8a310250cad89557c578bf18246c9194e28e9384f8669692a25545d8bf4ad2f12f25628c598bb1965445f8c512a22c9c93324e8185f88199a29c5794725e49d59)
(br 143
(k 9 30 0x28e9584984ecb691932c248691122444992f18a3d42ecb192f11a24451d210923645088916f3154f1324392a176116a39561ea53d231a60672b245833a960ce0761564d56322ca5a8e4ecb7828c338669962ad630e6151334908a525e5d84bd4f52c32d794d42295919a44c488669131d48c89a9ea52c3d8a5172ae8ae9b23e865a660c3a42a58ae1b2256998ee0b195e2953b252274a997911614a4d4cd34c3d4169335630d31b257a6a4c93e13512b2c65648995e19a5d89d27c3d89a9b2314a784fa4624c6085d8d91823143d90e46c30aae1631964f94b2362746c9832da4ec488c50f618489827d2122c4c8c12462948f11926a4e4aa95112a1e44e8a78cd0cd4d44eccb2bc28c5dad61169984194a15127cac98a1354cc5289334c53cbc98286844d212b24ec7a9334dc29e4ac9aa8e4ed2714f09f22c529432b213e9a9271ea156564b90b91ec314951330f52ec938b93061ed210d309f4d49918211627c87126184970ab2a646c51c4a44893922643857a5e2ac44a422262ad0d07d2944d49c8ee15a4d4b913917253ca59321ea59cac8ad2a64853302e456a9e52d472669380c52545697d2de55cc894b1224e48753c5c831a5e294498ab4acbf01dca527c2462ec9f3d45583353325c5c8930918fa439370c22649388b2cc4cc578bf19652cab85793226a938a79332be654b298f44c21a528612aa1547aaf209a8dea78c525e3d5210b32e4b7)
(k 9 34 0x12b08713e81a5e1031f4632f65bca695725212a0fa5d8c504352f06f4ac9529a1551bc752ca29440cc52fd130baa5e18caf304aca5e2b4a586b1061ec5584913e4a93204a8bf1f51323c19540c4c92a51c6109f1032ad330952365b80de34c81a262b260a5e08195e9794a2441bc8f25218499ac601f5030c54aca993934a554ab8ae9a62dc40d1b2bc308609329793335a51d3b15d196244a393313e1820a540c4ad0d29a614a584349c89f2a25a4ad93d4bd4710d5942065da662dcbf1a620665a26266628ee1b456481027ca593351d132be45810357c5b97e116a9a261bcac9292ce1b44093b1324b844c818c14bcab9190aa5ac948970c22944593326c4bc2fd032e43144356508a4dcc28a5334264f509797e0a794146cbf2ee1164b889aa660c8727628c0969783ea366288192f2ec44d3329a2ac1a49b2522065c894aba08b2fc5b9032ba26cd319a9086284c87d25653c4351b4bc368812961844593348c40c1f53727259c8695528e204458f54d41033044d8d911a24c6694b14a2b451881ac634d2f2da32c9987b16e22c4bcf52461b44089f156538418ab22624629cba95526e908a097e113254c2a5e17e24631497a8e5546c8770953041d4cb0cd2ad0d10d11b2fc278a32f625e819372525047b1031b414e919412aa21a4a8bf25e272b38819562b47a93757c0ea869020fa4345688691610e8187b0da205530af043a4210d21c5f9122947a999087314668791032e5470953648c93914754cada5614e2e47a8c519a32ca98a325253491a6610d23650c8186321c6c8b919a1dc3688113628c998a725c40d3b12317e46c378d91722bc314c12dc59440d192ea5042ac8ca565347a93b2462dc948b926412f53d032aa2dc559334d52708d96e2fcb3)))
(br 122
(k 0 0 0x0)
(br 83
(k 7 27 0x2d45512a4e5190cd4ccba895a6a1cd271b254448d3d087a464f4af048a4e09399a1bc3e99618ca8921272a393d2866289393612a598245271669b89314a2e4978991472328ba0610e2069195527a4ac598992524843d8a52d657c498b925e45d1b0d32fc8f8b7)
(br 89
(k 6 33 0x2dc45a262b43389c98a57c5087716e1643596944c614d913b21c2dd8345c45d752b65542268b92e4f4d32521a68d84f9762e49a88ba3e23c4c94f22a49c87895)
(k 9 44 0xcd3145c8ee26433447c2e85b294558c11221f4224ae97b2be1bca092d26e2b44088d33a5841bd7913a15d2249f09f2ec9d88f8ad25eb396e5282048f94a4b8409420623e8458b2282368ab0ee15d47d5545c1541ec08314d1f2dcb588fa7648c518ab0ee17c8b0fa0691064e44e5852d6298ad2821bcac96713b1f43c88baaa6743b8ab27c4cca390223e9ea4214a2f24fa060cd2942a8991822e43b9362ae57ca692d23217f45d330ae232a388bace28e8188304cd1722c5d27e304398b988b23227c359371364b832e1f4368cd1021a45093e32e4d9570be1ad171fc534969212ac20c3589b27651d2f2a20d2664ac8b99553262987b2be4bd411464f4c50595172dc3042f93e40c6c89b0fa5449e89921c1851852949f8b91564496145cb590325a27e978b2a3226c6c84f91f25a4dc3592f2ca5444d98a4f44c95e89899ab60408ad0c51b44c9551174fc9744c91a8605d917574369370a6a2ec285d8af2a28c88b972364ad93d2428993f23e264baa5613245d1b06684d8188791224dcc491223eac86b25e2725088f97256c8185b902176b18610fa528284b755413622e4e4891424f8a32b65445c98a21c2aa4495e0b945d2b2c22723b83e9b28988fa3686817c4cc9791715d24245d5527c27d0d0338ea3b93f09f1745784587725e614ad93325c27ca38912b44bc9b1472740f226d1713a4bc2449f59426c3e93213e45d030418338fa1bc2293f0171748c8ad27ca509f07b1d452839ab64bc56c6f266264b744c5951b2fc4ed3522a0aca8e56c5a9411470a395e9192743d0317e15ea994315621e9a92104589f49c3da1a21e4d89990f4dc94851ca18a3a325949c95d0de5798d26e2b4b18d917626c9193d21c17e81a3617e2822fc8693d26ea384fa6605597e8186d1025556510326e378938f613e6292344c43462a3e2aa9d8931332dccb)))))))
(br 119
(br 117
(k 8 30 0x484719550bb28e0638f2a78811591d4a48bc9126745286b11e9785da324d438c4fa464e46f0c74a4224ad0a79c65549a838caa9822144b8c714a2e42e53912956c56a5e2828692d2324c8a3a7e132498304aa8c71422f252893272979231325a85c9132b65045a9160d21e45c8a3a462651508b0a15544ca362924a4aa9652365bc4f9352e62cc918870f226aa3a2e03f4f4b18a112638ca0821d2327a2e449a8e28c428b52ae4fca495b2aa46c5288d2424d49c8ad22a2eca70ab12f1391845a9212ad130b65bcc386729e5d8b91821cc5788b91524c2be2ad1329a61c57aae25e42879016a529769794626a4589ea36126538b31775cc4c89789eae69485d85759f29e9794126a46d530bb126264a788515e22c1d9bb3461acb98b328e46d3b0a74fcd7)
(br 137
(k 9 26 0xea9c85c8af3d43488d27e6086092a2145282bc9335c99055ac62b5410551161a4bb12361c26497a9e0bb31c35d411bc51d4d066cf53045c87911227ac288f8ce4fc49a3627a4ec9c8ad16624c6b94f4642762b42652f54446842a7a4e4aa82b452aa25542a8690f6234309191d4554bc8b3332a088c94146c564979792ecd912f0ad1824e4d8a9e4e81bc4bc895443488b15952c6b89eaae5341a53915e46c55d851421165c89323e6285d88d94a27c1c93f27a0ab2b64fc5185712e1ec508af2724498a31aac8508d218a5c87923e0c50ea4f4bc8510c246c4687922c9308b2752113d055242534b28691655a49c98a3d451ca514612f2249c92114627d1f2b24644c84bd9b30a4fc9e8750511466291914223e4bc670bb5649c89913e6b88f8c53044f49b2d40a326437a3627ca588da4222ca384d96a5f8294bb175154c48813324f42955915a0bb2f20d245887332554ac84e90228c5998a2b45f9192721e4314a10cd97658c9cab630a60a9e14a624b093f15a4e4d70c524c5e49906b95513a194409325b431452a9e2b45c9b29680ea57a72234338732ba2466c9bb2324845f8c10af1b2a08b2a9a66ca78b30ab52c3146b91f56c314a5a7618a4eca382252d27652ca9ab61cc468529852ea5749c94711a6c89da32282608f52ec25cbc95b2aa18a1766ca8218aa7a5e26d17)
(k 9 32 0x11f22a17251848ca5166274d905998e308459ea1152e427cad94727e7a94d25a4a49d98222a2bd41051a3e5a85c94e15e2468791f31422cd705043d83da8e2744f91f11a4e521232176ac89698243c1ad4b132364b387910e9d8b90348b90f227453ab64a49b45c18922ca988fa2e26c435410873043268b8af2a260cab9ae2cc4ca7628c5c95606709ba82b18b191f2aa4f46c9296545052d0b55642d55309b24c47d174ec5187913221c24cb914e1067a93f4bc08b26a518a70f52ecc292925a45ca085e53d53cb3820c9b4bc11526d4915e2a85d88325a5044689b146559822e426a8795d25a45c948572824544696629415ea789da2e2d45398a06917258cc395b25e43c538b53146709b0ab12f15631912464a4ac64ec3d8b99061369e9762e647852aa614a6c835ace234284850732645c81122ec9b3361ec208830bb284628b511a2e52f30416447d212bc4a48f8c527a1cc4a5770f6304468b91324583988321c25e47c365412945c84d2aa1b43648511a4546082eca5104292a098a2847a82d94e2824f48a8c52d4a31551b221a528f21ea6a4408451422941a42291615e22c750b51241d4c10b221a47c578f50f623e4192127a11a295790831145048b0b21126085a94622e5397637629c9909b1e49505c88d29ca092108b294b335c0e60f51cca989e45454c952323645c9ae276a58870f248c598832b43149346c08346c6f0b90d64c84cab21b24286093a08318e9795b11a364a30b9236529471390c72e4a389d48c4f81bc7a90d504909762824b8638a61b2304af09a98e3d4ab8791062545791b14a3643489f47c1763798a1ea1cc2eca314a539c60833d41ea8d95a4e4599412b222c8b89f28e43cbf)))
(br 117
(k 9 31 0xb317f2920e62b2336594cd4cca093545c908a3062d17304282b3a6619a949632429194e24210d2429394929cae94129e5c4b19961ae53c4e8cb29a21caf9272465392111e5cc4d8b34351b051c13ea6afe5ccb387b2a656490a66505271665f835d1756c093912458af2b24ec8d8d31962d46691917e1464f923296949ea28e6383d4528a117233469a2e4d4908c72ce1fca38bf4bc0519ae86a362cc638f554424217e29e3aa1a9397124634c5c814286a8e638b32c6464e305048b1a6484a99474cc948c715e4fcb19592764bc2be999731c64a46394b2c64fc9d92f53c28cf52a227e91a7206b98226a30a8c99a56cba9472c28b8a116a1427a89d2a231c658e30e348c9306ba2e56c658bf28251c45d21142544a789996631cad046ca5a1a4b49087b2c654c9a9412765744f92f272718b522e24d5508f13329e5d4b095b35c9a9392825544cd0d066a2ea595110d51c434a707321c508a3044a2e4d49492d13a4cc97a4222e4f9731c632c45cc72ec0b91823345189b15a62c9f8b553c35a464eca095b2aa59ca486ba6a12a5389d12f2fc48d3313355c4fcb34f42ec2650d2aa59c8c91b25e1820a5224ac91927e27c3c89910a3045aa660994e4b38592d246452895242304cd45c242a0aa612e22cb91a619a6588ba9e2c64bcc712f0aaa5e4647a94b29a57c668c11ae4ccbb54451c97a462fc93817ebca8e46c4a91925a5443697b2c65c4698810d62844b4a691924e26c5794f11e4845ca2e48c27d2f09f242b395319656caa93a13905caba2cea098b2c654c5d8470ea0ea2944a8de9790d2962ca93893a9a24e909191274b4c71962725f95f0c14cce305a97634c668b91822744a98b2be4cc458bf04a881274a3a7e1214fcd74f4119334458ad12a31c931325d47a8a5272554a9966898938cb1ae1261ae508b52962745c95345c3c8992661c629c93a464d515)
(br 113
(k 9 35 0x51d21272182348898508bd851d8731c51d272b68989d1a6908de12127237a7a2462747704a53753c9f2be06f44caa8a157449c9b94a226b884ed471a626d0d12713726d3310d2fc10e8695b2ae13e299212c629e9e97310d55421a56d132c6b3891a6e27a5794b0ab246485274bc8c831427ca894a454b28ad4ccb188718225432caf18e8f85ecc72e42849d4844ed1f29a4e4609152525bc99a9e14731d231062265186593b12c2d86b02d1ec698ab17256c6f090a261849691550444c9b17e09d98e2fcc595b53c8f8af4bc26c21d4126648c53caf17293aa611f2ce49c52d4f127434c3893a8214f26d7b15e14a5548c9291364dcd692722a9d897840a2a44c0eca513b1d44daba63828ca52543595b2662ac52cbf2642e42e44f54f47c3387311f5e42e55d24226c47c612aa434a09662764cca59270b32e463a922da2821762b46f44c254af24e0d24c84c94a2cc5ca3604f97214a63895156484308bf13349c658bb47c4d92f26e505350c71020a7b0e28c9e9512be2746991f44c31d2f2de56c938de2e46091b1321825f85da4611f4e4b32927a8ae89f21a32c51c9c96315a28c9b8f517229459a4e4d4a7)
(br 79
(k 8 36 0x2f29989e845a663645987f0de454949ae1422668b97628c14a4546c9a628c5dab213345c5f9752aa5449e93f52c22c5f99a1769185799619a19a3a8a51b23143f83304494a614458ad11e1dc792aa0f2398af19a1a4509a60ea608c544c0d7225132a65f8950af1ac3046b8af28c334cb11727a275230a52ec94a3e0448a10fe55c93146899720bb44c2ed413d43d44a5171173346c85b0d643459895172454991331969389da6a14a6394f14e2d48789b)
(br 154
(k 7 29 0x8945c9e8d92729d8c4a4255c17647c8b933254538b7a2a2fc908d946c5c88788b8bf14627a3f8574cc9b96614e0bb4dc8f8b345cf511b19aa08ae9332aa47cbba5e4cca98f53124dc9c8991723649fa7655ca092d2ce2fc9092f2c656c53a9e22a4845f92f27e504aa9562764cd0d0a3a3693822c9517626c5786b1b23d45399617347c9486b2ca504978bf266434d335ca58c7)
(br 101
(k 6 25 0x8f93d2ba19c8921a534a893313d4fc558a12ee24cb288d35c34cb30a11d42cc9d0d73642350f29253c638a7)
(br 107
(br 81
(k 6 24 0x4348b27a24c6292d26e49c17e66d0d2b62049d91f4cc1fc4c8c15043656712d24ea98968c563c24e114d92cc5044c93319a308969272bc434b513723e5d829899a5a34d2f21e266a792915b5248a8a7)
(br 139
(k 9 34 0x8f043484bb19a4e49494747c2f95f25eb197b17e1e44bd9913361c2792d2aa0bb27699a320aaa5e5856325a25e534279654cc8c88c90e25e6c96710a3343c9870be5cc6708f91617e6ca7e2de4cd0d15911647c7f07f13229cc106d0bf1372fc8f96f5955931217e3d94114e65424c5399a2ca29c4496110ec18aeaea116b1b1624204e54ca50ee5d89b93f25e1568fae608b0999168f8a10fe4b45387b62c8512d66c47c9994d2ce5846caf614a29d0d0891212ec4c8c119a2e4508930da1dd3b0a72765983c921166434438bf554574b695925221cb095517e8a9a612f12a2d53b182434b39591723649489927e4643c8cd2bc22c4688c9492ed0f06cadea781165da6643cb98bf27e2ac9b24e14258c8f9612aa5348c9593d40b50e622c609670a5254b08cd4dc5597125a49c9d88329a29e2bc608cd51d632e6176998b28c127e51caa95b2d249c21c5f90653d0d0f22645c8b309797e504d912f09b4b4939330fe2cc90aa62665b4d312f19a54ca393f2d22844c8b34a51b0d30ea584a995b2b24b4a694108133446451c9c8bca5e4dc0de4491621c8f94a1422c95919a5d8498ca1766085ed390af8afae2575650f619a8c83a8b247c8b16d2b24285ca1a6544b57513f56c9d8b0a82282409b206ca7e51d652724846d09c93b47ca3aaa0891635a48c976564568631822645796a13723e23e9c86d25a449331023346087911f264ac92a066c8110656ca511e24cbb14718b4cc1653711f6acb393f2b623c8b0da5544289518228461cb52a627e578fe15b13324c469162ac5093b12a304aa87b07f47cb3029a528935eca397614a4bd6310a3045a8528ce12c3f857a325cc32855a7e2fc4cc4bd791265cc9f8ab102564951426286c9532822cc178430ab1cc3d94714260cbd87f49d13)
(k 8 35 0x25e5da8225e9c84495e534969270b20bb22c62851d4127218cb08bf25a49c9f8aea3e2824388f2942248548447cad1821e446851d4124c2d53d1211b4508990cd1a62ec938b918a4dc409b209695d59427e8d8832c24643d86f24e1fc4fd5d294d911a554908a118259a261b221a2b66cabe27ea092121e2846085598a49c5a85b15f2ec8d84fc892946c95911a2cc428b529a4599b0a546c6090f2ce0d26293d0d93345f929089a7e4c8a10b610d44c4c85518228462926bb8234ab25251ca89632b249c8c93d23e2b450899126978528930fe3055322a998608a553c05791f624b494711a3045c91224c9f847c998b5434309562d2508ac95a4644c93d16614a6ca261b41765aaaa3d446d4f22a49d3b02ae448aea3e285210b54cc59a263d49e889ab21132ec5a9534e45052d0c51bca7847d0d2649781fc23e449764bd1325a53c7a93d0de2651b0b349c8a9292541fc8aa921b24d8a7)))
(k 8 29 0x1171b247c296b28810f64eca0835a665d45d81ad5f2b22c8ac99947c908b294123223e9faba13f2965d45195f47cbf29a242aa88f91e23ead9160a58852322bc40aca4dc274baa7e15aca845b0a485172be53447cbb2ee4ecad9551ea13a56d411dca885e53323e1e4ac8c1172284b08bf13f5748b8850ee23e555511951d4ba852aca22e4ccd94349c8ea4e8c10f62b4a6921312504cd8971022ac5793b45c508274b92142a8569760ad45ccd0a11b22ca8f94a2ca368a09ea24247d5525ea38ae8574a54e4aa95113213952cbd9630ea5547a88bab2b2855a5e11f294a38990ee5d4578a590606b2944786f25a5c852a76554294358b92f6979b26383048b0ea33450941176274998854f447c47c5289927a4ed3910608313718e568bf5948f87b21a204d92825d45055511f3d4b3)))))))))
(br 117
(br 148
(br 107
(br 122
(k 7 27 0x20ea091929251c9f94f0d22249d3225644f92f141242a984f1812541ac4f8891324fc469166d42494d0c610224c1ac9d07329c1ac9912a15b274b58ab29a54c8d09d21c2541a52122c5cd1b13e5485d0a12425781ec598610fe19c5311e174508af30629c4a89f1162c622c578b318ca515925e58cb509908b12a1fc254b52248d8a488b16a538b19762cccd)
(k 9 33 0x1851de604bf94716653d252854f604a38a92d226cc286b27e4e43c82d099334a69794dc9384cc9faca5cca684998a2d49ab2a12649462aa6074a6eb28c513a52d410e9154a2866ada142625211250ca4f8126c0a6e5f48a96d0ca26ca289f25418c178d4a6e34c8d94d1de2d43bccd24e4cd2f0a10b51d21428a8950954849c9351a453c5524a644bc96d28a21c66a0e26e26eb98b2aa627d5909508b0533a4691531dc468749a65144dd2f13e1d21dd2503aaa67795e25e34cae8bb27e2bc24c20982027c93564ca88914eb2952132b68aca8a3345aa320fe14c1d22ac4c89d25e1dcad89524aa995e52c274d308d46418c9f2662cca504dd8518ab297908c8f2ac83cae214ac889b9424845648c98529a4e4bc9d22c62a9411411634bca78d341c26474982232a283dada9683b8668b550419a2d4814bc1dc7914a12c24c7b03316a27c3f07514a1546287b03f94aa283716a25ea694124a46c90aa62b22243a89b14e2d44d0a50424544a85a93e5484bc7713e18a8c94f0771ec1a8b61022948a96518b4bc2954b081514a10950420fc2d8b328203c5a86988f26625454d2f0f23a4398931662743f8211dc6107712f294a08ab1151d5270cd03ba0e4dc8c8529af5fd652826144cd2f19954c3bd1b17f49c5943b953302a58a59534942849b8a52b24bcd30871c152c52d2526e9a8be92a0860ee22c9f87f294938a711e2549a85d13e2ca39863126334e90a59813a515052b0a1cca9a4234863c4bca12943c96d28a22cd6862ab21762e9411824d474a5a2b627c3b85291b242a98b52bd49))
(k 9 30 0xaf09319a779230a134c0a622469a6e538314ef1632469b95953c18ac494b6143bc9b8a11641a6c497918a5050711554c1de4995718a2bd250a10ea1649a89716a18c458c520e2bc4994515255cb107f3345a8a51422bca794b2b24853734a614a280d245a6e2843b89694a514b68ab24e2a62998a4d40754b42bd5d3149a9452da33495034a6e504b686996214274869a5a5389b82ba9bb6a53d7320e2bd250ef55d3918916a16aa78a135a41cc288d26a2ae929452a61573bd4b0753343a4b130429e628498a99593153726c099335372ae284578b53224d4c29272da5149291e0ea7a81d2b995928e1ad391392ca614508673566745955932a63d3725a604ab8a7ae25b48a8f52926391908f0cd15914933573162998449360863bcbf9d213341c6b0890d6a983355326652c53a8e0f51626692d0952845786b48c5248a91931c2c68386094e494a583724c1dc929a629e55cb2a724f8628e924252c668264a492653c548a113a304ef0a5a7e2c48394e31d5b02986f09312a479210d6294315330c133457a6e153314a78494a11373143795758c3b84099a10e4bc4798227c5793625e12f4dd630d668c1ad3330651c14d210c13344dd4f13e2d50710726e23cf508902d93a3b8f515627c224932f226c53ca1306234308731520ba23cc115e778b28cd1822544694e26e3d5230c11263d4b12ec4948c84a94a504bf8ef0ba1ac4392104993e6691514f2c42c4f50674dc2c4c518e56cb3))
(br 138
(k 7 25 0x14118e0b531d5907495a29cad8ef1364985897252418b4dcd34d4a48ee24c698290f61845644eca91a41c84917211a748a0a5e1524a89295a2b24bcb50952bc3a4448af12a2b4750f26b8274412aa5b4c08b512a1a43c9491724286389d166264a997d2e2254918a9172564f516313312f2748111a2b47a8af24654c5897628e41ca11592aa2cd57069162284c5)
(br 153
(k 9 33 0x4d4505071d251c5644098223507176694b097931a58ca397f1de498991192c4464b32262145094d26e044a6aa4883841d351dcb0ab25e4598ac8e944c508992a61629b860a329680b15945093b12a60a8a1a41a5991d24d4305490821d48ca1a16252450a421622ed6d08f25e484a69591d21e44a8b114922c898b329418a8694910a4d44684e93e5c83f8750b922cab92711e2c69d8a50755245247725e2ec42a722b413e0f89c8bca6eb18b313541c264592ae1474353f30e0ea608a48931fc1d53b0a72b49088396213f504908b114a898ac8a528a8c84dca510262841c869822b4529212325d87790d1728d99a12a050ae2588452b4469530ad1dcbe94912d28aa094d26a5bc5050d03b926284a483f92a9c85689d2765245396609d1668993e14e27e9690709a21427c9d0ad24c4fc770b113a2ccb7a6e16289a322722241d4a7276378254b113e9781429b94908b2921dd2d26a3f89a8ad4fc4851313ea39a6276352664748ad0ea2e42b6428ad152b892f2b24642744ed590fe1e4428d31363045c92f1393343a44e8a925ea693213a24c890932ec12686902b284c96a28a2745c959302aa8950951d221a4799f2be27c778cd25e59c5da6a26a90813e13a97ab25047788912a4d43a50d2645395326e484b091917696812727453a6a5342eccd2044d4e92421e44a8ad26e634bc93f2fe2e4a9885524594c5165226116a99190891321a44095f26e2ca458228fe153484a5a5a0d6898349362ac9d1612342828990a2264f84f90d0fe2ac9b91325a57c77966226214d328a4e42248c8a58cd1364fcad90d5945588ca4219a468951d25389083bc690eea4a6a2b64640594d28a4d4a495d3224e45aa5e0a618c3496f1022749b89b14e1fcaf88d2eca50a6a7229c4f8932b65544e92d284d7)
(br 163
(k 9 25 0x1824fc2545ac992922944dca08e909e5656712655c509a62e6ad93e4fc378ef09e1fc9c88d14a53c1a6b595b0f650429a6e1a69291b24e6b8c98439ae5d93b03ba6a318668a092141c4a8bc8933bc29857a6e11224c4a94f13729c6093f1a64e43c8991726b8a115f16a2545849f26e53c529d22c24dc2ec935656309089311a21cd712a304504cd54c0ee204204e914255c4a87493e6990d2b61aea98930bb3bc9d0cd2b217c2996112619a3d5410ee3042350d0d326e4349093a28415aa095711a2ec7a96d29e1042f87912a284908a519a408c748c13748418ccd2242d8458fe5c4595590bb27418c8714e3a45086712e31c4a8ac83b84994e41c52ca295727eaca8249c494d712d292908b294110724d71204c50968a5a72699492421d25949393b2b64e8539ea3bc4b44e942292b192321a31418a3a4a5246264698c6a68a082252531e5d89c9255cc4e44990d054a4a4dcbb2b22725686b8ee2824e8d35942853f08d14a284aaa422427a8b924e2144ca260c5504a6862a7e55c9d9611553d44ec530c548c41d4524e4b42241b52d12d254838753045cc4f9072c69a8508919262944a93527655c968a714514229c4a9125844fa72242504ad1851551d4b086728a15ec094d31e5943685b12d12a5394110722c5c89695a2aa4995727627cd30ef1822a6299132ecb1)
(k 9 34 0x22611359431456d412925a45489712a5d81163c8bb3155905098a3f8a493b1422ed3908b2e44ec11918c4aac622c9b8970fe55c2d98a6694a19a16a4da6a1422bd7306283695b14289aca5885891a1021dc242468c526a2542052d15e2c4bb1d21e45482c97249849843913126629351624e85792d12e14512f25a3c87e4489b28a1ec5c8a1116574d759435ce2a9a232081594a29491726b8e95c444d2103491610e116449ae25d3912a2c4a50ef164204524d7504c50408a112a1dc4d84b3143a8629ae4986b91aa98898a11621aea98e612d0932364bc508b8a5a4d47aaca2744a8a90e658aaa049b06664508d70c5534aa89a8ea09b2c5530bb2755b0bb44cb982753524a4344586292528a3345a8839561d4338b12e63d47485913527481504c108c9760ea4589cae258444d4f1de918b191308124c5895a14a598628898318850f222c9b0bb11356cb19372e63d4578a62723d8968e62a644c4721a23c5694a15246852a460a12349305285511a4349c976b7854a6a5545998e0811392c4598851ae6294e34c4f899)))))
(br 119
(br 137
(k 9 30 0x364b12821b25984e5652322346510a4c94715a66c5f8b51821ec308b119a10a4b4d90cd1393644a8d117e2c460a8215a4d85889d27c22c399060933346b8c11b21ec4191f13a44821a66a82534688732aa4ec508b525a2fc4e8c123e2823d8b11d5330334b124c6c8850d22663389d25a13c41887314162166568d70ea2240f94d18a27c8b09e51d4b04b4429ae5046692524647ca794d22c4188918a1d45f84f13e51c4b94a0753646b883182344968c50b147c25a49a76294af04b54b24a52857a821a2ab955159274364969552a64ec3595713c504528e61a249852a9a4bc4b8c38d109e2fcad2ac4347a833a5a14a9d82a4a512e55d3308929a6087a8471424bca296534455c7a9552ba484cc89d1424ed2510d1528f89784cd6529460925464294c50225250a91029687b0460d4568a088e314d2883ae22c6508d292e5749d94a2341758f1253d41a55923e434d913b1a23648f89d1429c8484cd16a554b2899a1a189334b8a4a21a4cc830553044a8a113a1254848c9ea1ea2843486f26c5a45495f25e4cc529211b28f9592c4bb)
(br 141
(k 9 31 0x5349a8cd0b63343c96110a2544c90d2c61ea53d250a54b4b3035956398598c626a9086ca6e0e6979533066b84945f9b24dcb69612b64344b8c112a8785cc6c9571cc9185d14a254438971822fc891372c425a59863132484a992325e2b4b90a54cc11619c999b259c5685699a1d44489525e60c90a760cd252598d11724989095e07322a4e8cd25a5b4528b512f2529995712e090a924b45289929a4dcd71827a88795e266588931214ec3d4bf1723449b08a9ae2926696910e2aca78af1723d44cc9d962aa8294ab2526284d8594284d94ec4a96d2945252115e1365886ca9e5c44bc908612d24dc66a9a242468a493756c266528978359ae6c98929226c57a5a0a7156284d92c2274b494b12a2bc296a486b25e2555b1062c460d934d4524b689aa5e8a853ccd296484839834a44d4468b112a5542c8c52d22a49492606b2944684e8930731ad352f212694826aa59493646095520c2c4950b114a909153d4bb)
(br 92
(k 5 22 0x732966b8b111a458588ba598cd18254caa92d25e55c4f84f12e1664d8ad28e1a44c8af)
(k 9 32 0x8c88d26a5646889aa3e19c54845a9612a969990a6a92608a110715a16c498a90ce4b44a8a14a461c4d5634bc2541ccd919a25aa081cca54a468852d872c654c5092f2826b84a89f305450a986660c5089314b2929793a2c6564ca8932be4d43d89f11a2849b86ba3e9084a5592ce4b4294a09b221490867c8b14e1e428252b0e6684693a2841145386716b2754b0a511a504730528e6a983993e1163d85298a3045f9660499766685d92f0b6a5aa595930e3044a8e91633343c824cbb46442874a1e22cd726c334182669390ce9989b48c17647cd587b3342d8830862a45f84643c339233323144e8c14cca58a106e5889c94d2aa254a994111a26c990bb09c97659cb99a52b626cc694158c909192da4355704d8c123e6687325c3644b8be28aa784590e2bc294ab0d929611a2725897512a2ea2c52124a4b44cd3513528a4b4c9a6e19a6c81f15706c88d58d372bc0eaad8b19624985ec932424b5af06bac6274969572a64cc470d109d35cc99ab2ea2c49b9631333354b08d26a558a683a9624b42c4c120c1ec5896d47c32e4f98a0a59ae4d4b090758cb895734a63c36559163534a090d24226c484a294121aad82829795915a22cd91069686b88f90758c8694919a9983b95327454c9089525a1246c98a529761651262745946b12a4849c87b2a627c588c5157335332cc54c9991f1262b454d390bb19c9687913a19a6288f8b329e5cc24c6922c266609210f22b49c8a11a220cbd8a510a2bc9b1532ac3988725c4d41825d8e916224c6c8731a2335330cd48c438c52c62a657a1e10f10618960d350832944f849b164cc2bd9b0830f66b866aca09ea6835c8352c306588a50a5254531371563348788311a3597621d4711f13a2c4994ec47c1262de47ca58a59b214a3296d58c4e8588589066086c95954ca68a98d94b44dc929652aa305412ec878b34ec8a92925e2fcf5))))
(br 107
(br 105
(br 148
(k 9 29 0x2d622c5d85d8ee2fc419730e94b45ad3911f2cc6ad2113e1372ec2b5211565045796f27206ea2830b0e1564c92a1d22fcac9a31065cc578b98b30dc185871874842cd451ec5bd3f08b08b3a4a6991292514116aca0212a558534cd2ec4fd070a511f1e46689d16652496a3214f564c08a12922bc3d8b360c64cb192d59c2ba6696718436456a4a1162ec2790e25a254a48a6a8a294bf62c1ac364a50ea2fc4f83f92a2d680845a4a076a781b87f2cc364831bc8c937594a09472fa534c89792ce4b447d250d94d48a89691f5242043f0892d24546092a13f2324e98117e2cc4f8ee14a5682951f13e4dc0d8928e629c4a9672844dc3528fb3e504af98f3025bc3d84ab2268cc596709e5d81025087717e2244bc9510659c691954941dd1918d2fa654b89653265a44ab022b407b1fc1fc4b13a47cd917e116448b294e0fc4a8bb294a0a9e352254c489f0ee26e54ca3b024bc1684491a14a558a7942534a09320fe22454c6b2f263c508a71532540f62b51f2c62ac8a8bb14a54c449671b24684c97e24a43840a5e5341752d282a28a48bf10222447d4f2424d453ce910e2929b8a7ace2cc4d57329a2928c84c89a668448ad06b0ad0ec2f03708b494bf153135494a293f0be27ca08ee08b6041ba920fe4184ea32534930a4aa610225e4188c88322c464bf1664b44b4771b26049caca29e292c092a0ad2728fafa25e2485e51f5144b54d1494d48aab2a589f8198b58d21dc54d190696acc882e91a69c8b1424e4b78c59562de3785ad492ce9783f97657c5249f1152325145094d2824bcafa969984a94f266534b28b3aa6294a08a499a4d4928a796629e5f8b3a964bd1b)
(br 154
(k 8 31 0x524167275012b20b0aba8093f304454811723353b16f1fc1fd4507f2b24ec499852c2284584b93644546b10113b4dc92ac66fc0d24e857a025d84f915163524b78bb25a5549294e0d656422ce93365286d54f1592aac48cd47c0c14044848f8ea1345c8469b2524a5a76116308448da1cc4849d0c19b2b28bf14f334b585f8d66fcd587f0e929d730d4a2a495412e2584b49492ca5d4aa94b14a3653b0de132294e90da2e44586b27e2fc9287f19a0d65d94520e29c53d1f282a382e6b2845afe4ed1f13b4344549514922447d550a52fca084c8ab1b28085c8cd41c4354d16521a5ac9d9072743348397612a2cd4b24223e484868cd27d3314514547ca492526e26e6c88aa9e2bd2f13f1152bd1b)
(k 9 35 0x14b08b10a99aca2bc9d9911b25c42ca44c2bd454e45f96129e41d4d0851452644e8a1404266458d90d95352d11f1b24ec979710d23688129214f23e42859537514448b2a022bc114ab09d44c2caaca5a4e4978b2a768c880b2a25a465750565392155505751f082334368968d22cacc88532a2e2aa87914e36440901292435591423a89524a1ec5d92108b5249b835082194218470ce17c3790d0761164286b13253c9294e4bc13a14c448d206ccd8ab08699a104908790d65392f47c14e8f853a662b4a28892424083f8459123d84bc524cda3eb288518c0d65651913e53ca68bf15a5982cd1f06b29c3189f0fc11247c9292d04a2cc9d4ec1654648b17e4ec3d89da42494968b60fe204a115d0fe578a694912d0fe53ca2ae22ca9b91f11f4cc34896ab22960791a5195740f22ba448a12921d4e90ba4b49f165266664d0971125614ca94d28a4b43113329a4089f87b1124dc51ca294b2661bd390be4645791f44c614a790710e5648f91a11927c8391f226564a293924a2bd2f364226174969121ac29e57c8b27618cb793323e6c899a5e1129083f08faca5688d24a16c578a121a5d85d92a528a693324226440a3645429c4084cc992144349315e5144ecbb09f1021132657932a6c94f0cd52426e44d47132ba84ec9d2ba52466a0201f8d2265332f22e6a39452ca1322b4cd15e4e5550a49b2928569014540a62ca8a9131321d4ac8cd204b49821372549793329a2f2a28592723a4454d914a0a51a4598490b21d4a29391262550d0d9264454a49825d44552523541)))
(br 137
(k 9 34 0x21a998869765d4b08d4ac6b297b27e2fcc097313f4ec0ee8095e5d4aa84690a154204cd13e10a2549d1012663a84296a2b42253919f52d411420955052708d1422b4b30bb4942bd190bb4849691f06508f11427e99a5a1d49789f11a4344a8c116a08b06f56c46a66a091905f93f4cc4492f28e3345aa9a4943652714220222caf08b1264184f12d03aab26c8a91723349c84989393315a6c9811424b5450931654054d14151c21474a322024a85796a2c62ea7494547c1cd252ac4cc4e88726e1bc4f88f95e53459a764c84a8933144048f80952f28203491236441aca1549d8a116547c90aba5d82ad5d19c27647d5d3569988fa9610247c3f044976c888c94d2664048f88724207758c45aa62053f12f26e494998578bb47c2ac6b0c24684489d08b08b202b195e234224a90af1b24949697123e23e1125792521a5648c84ea5e2a56510e15e22c928a92346f54b11f15e2a4670c507e51c9d881534bb1142ec51c4ecbb5043c8a125a4a8668af91f31e6c92f16a1912bd0118c47c3b81125a49291909223474956365632761e4af21a11c9b8bf06c91f2bc830bb564a58950c63d8b289d2cc18a50446845a0219cab17e0fc178ad88628e278a129a60c4bd3349c4f94a08c92d04a2549989d11a2286f07e11226eaf9761b2a086c8f627c5f94a26e26880a4e0d62a41ad41214b98a10ea27e4b54d15e264116266a093f5944a8a694118220c568ea3142ed0110d56c315250f6284908a6a5a2668f822d4d5ac2e4af24c7f)
(br 73
(k 7 20 0x26a28a3028a9391720ee6693523443c99046a1a4e4b5abe11aa982348b21e2144a89b4042345f0cd4646b44ca3e4845f89f14b1410af2244cca92d24a8770c514c4ec41050902b295323225e4d45148d53425490a5215b2820ec5792a4585682993666820c8f0ee26a8f95311643c504630fe308a98ad11643976096a6623433a821029985e2bcbb17254cb68611162668f85f27e2645f8e90e629cab)
(br 141
(k 9 26 0x12a224892da5a8cc8ea9494b27614a868508f619a3084a5492766c92d12931456c5f8892965d49092d1b22b493a8211ab08a4aaa0bf0e69488d4944044a44bd4d56c5f93a0d20d294a2a1272c6a495528e494419154d426a4854910e3349694112a51cb092521a4fca70730d92769792d2c2484569670a52fc9aa660b60e64e89495e2527a87511a4d49d8c522a8389b86549aac62fc57a2a5e4a98c52021e44c8978af20e45496821d493d4132a98808bf1a48a8a9a1e199352960cd40458d2f53c62d4107319a92a52252254398f629219a4cc7323414e4587518a1b422c8120c13a3345fa662844a87b11a20ca526c3f852865cad92d5bc9294714d1067aaa663c4ec8f26a2dea58578e62764d50f149322534cd90f2824349296511aa78528ab21e66853d532b6979370ab10114a1ec0dc9520c9a9251492042796511a1cc1bccd30e0928de4b46cade41c870a52de9b84a9410f52343b96519a4dc8f16f20e4dca783352c2942bd2929a5549a92d4bd6306f1291fc878731974bd332ec1652944093512aa586f21e54cc888d26626a66866a02132a686c95326625567242087524364cd2422544c96d25a948999412fc54c9487b1532e25242e96d29aa597512a304668a4a0219a4048d242554235153d4b3)
(k 9 31 0x4086132a528ab14d2a44c85d28a14a8f8a1045a6e5248f8364a51e44088d17f25a3b94a16cad8b2a3e14a4b4d915a204ca873274aa89ca0225a534c299523e404b09832aa5150d1590b2a32548550c25545c8ba22846a6a1d28a8a59194a4202524968ad13274a8226a1bc8096512d564328468f24ec4d82355f4656706b06b1fc9f08d13a5549b9412324b48f89913e6084e8a525427c45a420851fc608a29b227cbf1352322ac4d89529a2da184a2895306809290815045c8c13340412b2b296328a16caa91535a2a4968d604f94a1bcad91527243466aca5343188d1e4508b09d225490874a6a4a4a094e0c120e408ad152534c388b08a0371635bc811824b4339a323e418b7a9e2bc53d53163242c984aa1e27424244857469204438349524340fc8f86915e2745bc2992f23e58456aa618445081040ab24192a31e59420c6f2fe45820d6f1372bd4f12f26e8793514b02d9021788b21e20c5786f13a2a64a8f65289a85515a08c6086f26e04c209650c121c2a54d09e2741546b19a0a64d48b09c90625e8a9375048d12928219c9a813a2994a5645488d1424a4408a08baa5844841d992042e8230c620c6c8a14bc08a54d4b5144b41a54125447c47c3648fa0e97847a92282af847a6e5948c88c94123e90897aa6b185bc811164643988f8ee67c8399a0832542990f08b334afb0e12a4ec3795f29a27697850b024dc58d1f14e1d44e91925a60a665d814b2745385d2c62fc464a91148f9671562e56514226c163294e92341fd5512a2ca9a92114b2724b44e4d92762ac4d88129a484aa93512a28280846972ac8538b2a7617e8095f04536450a4e0fe0fe3c93e142264a093b30421e4687f33419a1dc2691a0a50ee4e9391493344509d4b4274850b2a1e4c84d50f3645f91614e404559414a573)))))
(br 135
(k 0 0 0x0)
(br 147
(k 0 0 0x0)
(br 122
(k 4 11 0x20254c928cd296284aa93524247c8a929)
(br 92
(k 8 42 0x11f1d2418530ee588589125ac5790d1421064c8ab0af15a06b0774941787926e569992424590d14f2cc5f9624bc5787b0ad25c264a11391351f08b11a3285888612d3649790d12f4e44ca661790569622fd8b26e304d599b1714ed1f15e3a4b58a123231d47041aca4282948f8af2c422cd90f64484688f92d0a62248687710e1b4578a112e589891321b29783bb363f8529568980d631d652424344847f2944b0899b203595a20c5094a2fc58cb30ee34436aca43490afa0e9564930359624e8a79590e9264a709f82ca4e88a6b45c4a2a0e5648693332a4b48b0f61743683b84a29e598869065883511f27654c652fa14e47c852922c89c85c408a37a765ad2526e4bc9995902a48486892a720d4b155414a434908650d65548313a31c59a9a1852c4909250968a84e5334d4d323626c4f8c5)
(br 73
(k 5 26 0x22662cad96b27628491a0e809212962825d85f13a51c8f857a6a454438c52522c45393316646c5f8cd)
(br 67
(k 7 28 0x5142ae4b4929555045d8c71164342c8771a2284d9594295471475346083647f0468772ecaf25a58c3788b2f64fcb1050ad64b4ab88327e2bc51d3b2f64c92f44c4e52904a95e2ad530d92fc2fc4a99a05996220c3385dabe13c2fa264d4978cd252a580b25790d0fea7a362021ac8d94e2368a9a62b48f89b)
(br 131
(k 9 35 0x14a07312e254a50552346682956522c295792ec48c7f0a51ec2ecab04aa468f866ade0bb335290a11364189495e23e4c8528529562849092923e52501096976564b484b2fe5544f8af2024a53522a0ce96253c832922145f8a114b1fca514e12cbe98922a2241624bca517e4e5295143a82c5452524e43b86948c2c95505894a4544589513a5543a8831ec55901091a9e15eac9552da484bb05d86f4a51b16b04e55d29420494ae21022f8464a556452cb0a921b43b8d121a16480a8a3a45f91b13ab2829696863a522fc22c8314b49420d3908b18c9085da1a528590ea4544e9552364047308f829559252359690ee454539551562fc468b1202a293215e4cc2585f0e62f2a5875202164b99492a646caa8a2ab23a54102ed4b514919492422fc7490d2aa46c3b89d07740468933534296164b587b0c66c85683d9622723586c9324fc9795e15a3685f09931c4586c9024cc08b2be12d651ac3d85f08e53c3654725e31ca68408894cc908a113a2fc5789692a52a2615e15ea794b4d42ac978a50ea1192528f89c94a5255909558ca784089492a132568a522c3d85e491a525249091212a23e9497627252ca7a6a08954caf16508d5249aa362922ec408892aa2bc80a9a0fe2045d88924217c9188d15e1a4538972665ac3d91b2c425513334d3)
(k 9 30 0x1662b4b684b8ba9b9191821a43689c8751010d6578e91661b427d0d075276a68a2a8e15a1a89d139284b6aca26ec28a0aea1471d555147116908a289183b95e5890d1549b84961cab85da4258c9f8748aa1fc2f86b15a1e4688a12f62749196b0992ac950894bc2c43a8a08aa408a78890235452c44a8514731125b4ad0af1a42083b83e2fc3084b0be2cc2c49d056a8a2557d1422ca68a720ee1a8115451121a44e8750b225455039ab2908909028f83a8d128223e0e63b89f2c41b2224b12ec1a94d12a9682ca4b48094d5648c88111f22ca38950c2224991940bf1a499102254968ad142429330c189ca669d9211010c11dc952f2134434af0752644283b98f3025e4469551668f91933413922c4f94b119594c796b04c8e915e4e4a3ae25953b17e274968a121a0a147d791452ccb10972826c97d49416327e568d620c63820c8b1121ec2c422c8911423444a6e8f858c831124088fa420891066451f27c1d40d6b29b255c2f94118ebc83591f2544943640d24187524a5f4328d947c5943f9121e5390b127c25547102484e907486b2324fc6c9624945a446aca2b29092d282264af03f0d20695c43a9694e50d0d91251e44c89f14112c5585f12a1ec469661393644f88921a584a090a2762ec4c92f25aa683491f0532bc6c8752741622251f13a264bf15d2422043c8c721a254308b31b22ca4c841284a5)))))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, true), (124, false), (121, false), (109, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2.result
