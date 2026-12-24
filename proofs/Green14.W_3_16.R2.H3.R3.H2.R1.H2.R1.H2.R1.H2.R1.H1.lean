import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 4 partial colourings with cells 110 red, 112, 125, 127 blue and 126 opposite to 111.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1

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
    ClosedState 0 238 (0x50004100000000000000000000000000, 0xa1118040000000000000000000000000) ∧
    ClosedState 0 238 (0x100000050004000100000000000000000000000, 0x100a1119140000000000000000000000000) ∧
    ClosedState 0 238 (0x100000050004002010000000000000000000000, 0x100a1199140100000000000000000000000) ∧
    ClosedState 0 238 (0x100000050004000010000000000000000000000, 0x100a1119142100000000000000000000000) :=
  ⟨(br 132
(br 109
(br 90
(br 103
(k 8 24 0x1561560cb0e63aa622745343b86710a2de9d922494858a7a4e8d8bf10b20c42c9f28e24a24eb18912f25348d87d2de54507059a4e2ac83a5a08110a4b457a4e7b82cd1b27e54c9d9272ca56496a1e24a2b6156a9a4e2cc998af2a29c8aa883a9a5e4b38b30fa594ac95325a4e4858830a7112494358ab0ea2cc4b85ba722bd2713e7188d9592a255cb990b13143c928af10f4e454d2d07d4445fa5e17628e5953f1671129984ea5e28e3e8b389d61c4452713b2728784990f46c5cc9d97529a61442833ace49cac96524421e5791125e32d7909d21e59897ad2898ea19c4991b2d228e939712c622cab8bb2aa28e4f8a88b31161f4ac95543c44c831572fc5583394e2e6838ab897a265b8aa97321e2bca30a332c0b52d051a0e2cca69513dd0d)
(k 9 29 0x12312b46c2bc1268d9de99886b0221e9c86aa961de1eca68e61bc244bf04ac9d4ccac92f2a224ca693f17e48c8690727c1a4b712321c57c51c9294e4b527069a8e434a883da1ead84ed1b2465949695b28649435451d0d13a1cc12e4ea1e50c24aa3a9213a978a4aa22928d94d41c8885f9232f250cb789514225ca98b30de27c5b92b49c24493a661262a23995b2ca49c5250f28e0e65b9390934b42749f12d534889de5d83390f14d2ec428cb0f629a5b91132a15ead89996924c4388897e10e83a261aa1133548789314255c658a321c4288791b2262545096e13a4087510f17e4f85b8e625a43d5311b50c49d2542c10e5d81a5071de5389996e55c44caf27e32cab12d15f25a2aca3a4e0d246d3f13e29e2aaa39431662752511b1f44e5532b21764eca191b24a24e3793f0e691891a621390fa5ba2616e4d8b484a8ab48caf2662be46d2b2a22ae0e622642a4a1028d88d8ce126ca892ad213a968999462769c8428a349c495591132acef0b742ce31261dc6594927e584998a32a66353110a49c4349390e16d60d69072224b585a52759410a54d2b24e6550b0989c6af82856d15e9188595332a48d550871aa50c428cb2664bcaa865a6224c91a7617114357c9d09a21ea49b50d55d4b48caaaa20e50c85aca2ca9d8ca84d085354b28951421745e46921c5a44ac9d24c1665945d93a434489752aa4c4814b45d4ca89f2665548589da1eac81d5552161944484710e5f42246b2ce50c5983a94210e498b294627438c9b25e2c213e55d5925a4c4da96913a86824ce313e274af03a8971a4168bb085174518718820e44397d13a1457149448c5790d2ca2246589316f42c43c855441f4a49072fe13ab189b0b65f44b56914963c5252f296224a897312655cb28cb1694ec9f9331312bcb8955534f7))
(br 78
(br 97
(k 8 25 0x4fc6738c5091e5d88711b2bcb8891aa25144589f9464444d8b311b4c44452b0bb44c23c970578e329a29a969512de52cbb1664c48893e10e3f8b4a7a15e5f811c508bf13e44cb7a4e2cc3988f42c48cbe96b29654c8894923627a5784293d4ac3384b96612a2cc7f13623c858a28af2fc2ec578b35c441ca343c2e29590d2a2254a2893a2624e9d95f2a61668d857a7e48cab94d2b650c929471c614e85a6613d2fc931251462bc4b49594b2924944183a94e28c98a4e14e2bd4508316927d130af24c1c4bf0af14629ca10e32ca194988b2a7a8887193323cef)
(br 93
(k 9 29 0x29c388ab21638c898a116c778a311620c3546f03d8b6478469651aa23c71871a7a24e7790b21a46c8983dcd529c770772fc46c7792611a5344a8ca146678ca89a5e5452725b4b495129a4c438c959634b44b93d0f7434a796729230a20423d5b19e134338750a70ee18c4b90a534205491aa4ad0712b14e5e4b393d2921dd871310f71dca789f20e9389294321a59ca494f5c44b4950f742c41c4190b24c42c6a97e2768985fa2225602541d2d12d254938d510d54cbe93d17e44c88931292878a8956438438810872c61c4cb9674ec16d490c65349984fa4e2acaf84b50724e4cccf21644c3391b02da764cc3391325646cef08f10637838c8f13e08a4b5071560ae204ef08722c4b43899e2da194488d55242345990723644d67081122cc8ee083a4e9691b25643cbf0ea15b52c5f9592263dc8593324c23c388d544448c1924f8ca254228630ae1d42cc7b1121ee49c6f09f4ac358870ee4283a84291e5144a942398a793928e5e42492f0a25f4b09590955b4a68ef32a12a2288f2a208a3253d2365249889989324e21e6a96916623c538989c624e7b87b96525e4ec9995948c51c99a3621ea48ea10a8689584f14e21ca494f2b64bc558bf0f612525042a2638c538f729248c8d90d0c94958507b0a25084789123624c338731de2843d8ab17e33d4514510a11e21445224af)
(k 9 39 0x879592e653cf72561bcb29492a625c49ae2057a4a154f72de5b4ca9311d4a18c1a7a2928884f50f44c09b514929ee49c9ea5e1252bc469112261dc4186f24e204a289356c1d55109f12624a4ba7625e6b43a8fa1eea6827c57a465348893b0fa71840a360ea256256929ee53c2b9430fa44c9891125e1ee9387723625631a1627243c9894d2760ea978b2a264441d49291112627c89892a624fc4487b9364ec1c84f2bc44c3a92e0c2ab644cb3262938938f72ca418a2a3621e8585793938c4e48f33c1c449493136a38ad82464f9ee2ce4ac9d9232b64c52725e26c8d89d91e4441ec4f95e5987b91a50ca389328c17d4c50f22624c2b87729250c8592f35425649c408328ee4c49692f30a0562a96623c5191b1aa1cc9109119e538b29272ac10a14725e5f5332f64fc4cd0f122164ab899a4e4f48d8998d68992314621e4784292525e958f714e2663dc479aa5790b2866485789399e29c4189b28642c7190e14517359c499112364ec9792b33a62c4f92514e20c478550ca50cc93bc83895027d2b42cbe9232364349c9312a24f419d2511e21e578a70932344945513d226594a195b25651c918a751419224d0b354bf0af0f721e46c3254510622c5188f1de1844090a24c2cd250aa10e5144085512638c3f92e234538ab12a41ca1)))
(br 146
(k 7 23 0x1452dc8289f3dc4593b1922bc979421ee6583aa7a15e7785398644c4cd1b2a624e2dd0b15638c18442c66ca994557c8290705d4348d82bc5d1de4f44489f1ee4bc3f9450944148d05b2ac3bd4313d20a49942508ef10723c448e308f54c9192f156114858b31ee2bcac8710ce3a8308ca21c249760d2678bf)
(br 100
(k 8 26 0x4bca32ae9592725a7b91319e4ac8992f12b3dd3b2aa42c3dca10d23bc47895a4646c4ac852269d8cf1de5e46a8a70ca2a20946a8cf594228428aaa2821a7b9224989c8a124ec085989e90a29c228ef28a2052d073444bb0a29de1de8991b0f21fcab93f1262cc859860912ec214858f714e49ca12a21d4679160309aa9697d2c225e9c8790a32144695323633ca8a0e2260a14e5072ae444a292d27e1b48d93315533cab08d25a5f89b0fa0d636a6a85d25a694389854e50d222534a282527a1cc256514f724e5f44d92f2144e4a288544c23ca691325a3c86a8851f49f87b88f3bc434930499225581b4429228d89e99e114af)
(br 80
(k 9 34 0x14628a40843a1a15c4d83511e7b8a2a0a53420c9387d1367196e1c641c3b88111e2584ac850d320a6188d25e1a4a714d0f42dc9f08114e4bc3f94d1c64b89e8439a61c6618732544987516eb092a1fc3783991a308410956d4be81505a1052543f88d0d42c8498621eeaa85b90b12e1fc1cc510c60c28297d15411e8291226242c499072aa8d89e88f21443c144ef2ea1bc4b8550ef4149e97d05a554c325e16e1a4308951860c24793d07aa28214894340e649d3d12624e9686315f30c43c7788f1269d94d2041744792303f20a6192d1120843486328a24c16aca1ee21e3bc20c7f0a65b93b08129c1284f04b2f21549f05d0c441c8905a24c2148d08291a2146125e0ba3489707a2681fc174ef236184858e62244b839a0e29c4782d0d22f830d070733bc27cf707317c889230c346c9787790725e3489791e3a97608f5b43d85d9a613c4493d21643c9f95710b3dc4b87f14e26c3e88722c28c25e3bc3d91a236618938fe1eea98530be1dc0bc970e327c5cd0d053a8651830d9f2724f42d94d23c21a6182d27a51482b0a0ea4984f84d4b4bb10e4882dc9e87f13e29c1e88112b224aa92d26649cb28752ec8293f2365587b99607a01cd3d3dcb2a5644d5314e24c2b8859c610a8687d0c246c20a48c5da1e24c7194f2265348da8a10a978868d324e4ec8893912738c9193122646c9794d1d45596626623c30d1b25a5949193f25e1b44395b08f51c3e89e88f25e262919ee24e46c898f72624b49e90538c5584bc7525a868828f710aa2827a42a4e2267790f06a654168692ea46c44c93a0a4bc1d53107191b1768292f5141d50d134af)
(br 74
(k 9 24 0x4ac7b8204f707d38c489431de13142c778e329d2717944c52461aa20c69783dca727225c3993b0ee56c4d9432263bc5787f34cef2be23425c870a227c3dd0514f5e49d87713616e698912ce56c89a1e15e3a8cb0a31a648c4895714e4ec65a0e1c628c2dc7b87527a29c3995e4485b956226498858972fc276c687ba9a1de14625e558f716e988e3184354a1a7256446d5511351417e9882ad31286778309ee2d28981c9610750e24895e22642896aaa0c249af211b43d4912f06aa5a9d9472b2554b088529243ca29131262928da0e0a75e49696f31a5ccaa9432a68583387f12e3aa4f84443552d17e2ac8da62524828c221e4ed670288ce1a4d091112257849d75292a189693b5141849310a9581ac40a5641cac94d17e27697857a3621e858ef28644c614850ab24c534715441469d8e316e2625545f8a3286b08a704ed433bcab12d5cc4b55312614e2b287a221132ad2f18552449c338939562389993b11153c8f0a742d3d0870ab09390f20e4bd491ad2b1230af43c5b2b642c49cbf14e28aa797914923648d430af5343b8979263027789994344449c535390d224d131430ef2ac8794f28a5553d224bb)
(k 9 36 0x9392ea990a9588f25e4c4414772cc9d86910f4b420a98a4646c46c8799e2240ea599264fc8989791b25648caa90f08f2567b871a4e2ea5550d10f24646c8993f354af06723656ca495513629c9792d10e3dc87a8e08d9c64ac4e47129243d272f2554309431664f44f94510626ca888f1a6618a992b2de24c4d89f1aa38d0b07195e29cef1491c68385797e25a1469e94d0d210e4f4998ef38c21c9f22648c9392b32254c8993321e0d45f95d2b2545652aa1550d0a325c1de428ee0c6b993123614d46c7189f10e11ea993152423c8da0a33c1342d0a324c4143915611e41c2a830a5a0aa5f87705d07229a21d2d29c879aa20a2924f434a1e33c2144d21a5344151b0a324c168391492ac89a8a0ab46c87913246164868970f628c3889f23420eaf8cf27a54c9990515642caa92f2e623c49d1b22643c918ea12721e434918a6a5a46c8990a2929788988f33c16839153236498bf2cc41c9395b36a62ca994528e0ee49c91a1a2ac27c968e2272a787b94325c4b52f2662aa9894927a20e87886a9a33c514559de0ee21a3888329a25d1312d20a48c988cf2b654c469270a625e8996b28638cb30234853dc41d0f0ee4f4434b315621a718cf28c44c7b92610a2cc9793326243c6786a9561aa5187146d3b0751aa29c5984d1c630a3545d17e3bc354a4a0a2269e83895623c43d550d525e1c4448ab2b244c42a462ca969452bcbb)))))))
(br 119
(br 97
(br 93
(k 9 31 0x9e87180c53d1ac16d491d44e9224c45c9110914b40e5852fa534128450af514514a115a29a2cea1955266634b095928a27615e9398912d4cc4cc6113a5844b56915b24c8894d025922156a9a3e9e89689d41c55455971302284b092d2220aaa5a5615649d3110722e51c938ea11f12cac8932564443f9271b56142489d4e49509d04d89624cb487f1029e8330820641291125a184248a1172b2b0620cbc931272244ae94d1a61ec4589309126c4f4a709123c6483094232a5697d04d86b4f4b90910d62689ca8a0a24e49d05cb4eb28358de4283a84a93a174325651944ec958a592728a2ac4787b08a27a648d6194338a5959274638b720e2b52509588e43c5381fabe2145b863a9a16ea586719e2ac3b8aca0e2a610aa69590b64446792518e1dd2728c45c29c4ed170a21542495b072184a491e2a69394d26215a55849d5316e4a97d095584698518ab4ac1cd4504a8ea328508ab09127a479452c2b288f89538c324c706494e26c4589f05a114498ad0a20e45586528a5ca0a13b0a75dca38c713a4e4ac94b2ce14e5ba3e51483aa21562b419d6713928413a1acb694b3262449e8b2a28951932b61f89e8a654c1ed3111f10a51851ca35dc4e498a2203da8ec99671362ac4f9772629d898a5627228c5355349c1dc998baa8e514b38a2a2e28e578508812b21946717223e568c29174ec254a59472ca88afe11624c204a30ce6389d8af14256ca894d2f231c8792741c5348b93d1262042551f24a22c5696e1562b42b47f17241c338c71655144c51150d13)
(k 9 28 0x5584280e64a88a56a4e24c2b533085284338b2a261544fc751472ca1ac539591134cc5c43f8511e449d3b056a4e5c4be8850fc44c932be285250cf0fe5f81c8512265449e9ad29a0b4534452626542a9720b2a6639a8a23e61d1f28e9597129a13ab588f12b142584ab12b5ec47d1308724cbe9671b729244d3f1755444ad8b0a757c49ccf17d2ca5249688f8812a29594714223c3398b0ee2dd4b12b5148384294712747c3b8a392629c9682757115a57c828a127a92a665188b93b28e1344f5110d228e2e4348b71922b429ca127625429c5c8316544885d17d44c852ea10a82844d335442753109d0a325429c5185d1224296b1425d4828b916e8f816ca75544f4999312da3aa1e127274428670ee41ca894712612c679330a593a26c478650e6408409221a42e8c90b88ea4b4888912aa5d44787920a254ad0cf2fc514ae92d11e5449893d04243c428c932a5345689105a554829722dc8b15b12609d59c275592ea174aa90503593a4a9651535453b13906b49d6b08f12c3f88b14524a1cc6484195a9585389293a488c184aa6654c4585b04912c56c7f1d40ea4e9422765584944a8bf27416f2751f26656d3d15a23e5088b2ba8984e48308664c6bcafad623eb78afaba4b423c48a4a2be3981db0e20e45845ae62e641c4b13b2569389391326654c3f8670965f45b8b622624eb9ab609520cb2a22222272514aa89387a4fc92ab2559c6578594b3a4e03cab2929871568f85695b0ad2ac4d95144cc1892855ad29e8718a75d423e929420ad47d0509d20a988b9092a7258c648b925a4154508f95a38d55089a3e2b50f31c10a4ac205331174141cc65302262ad95d2721d4508c714623c8392529c5594b2a244cd3))
(br 103
(k 9 28 0xa582ec914bc245310ea0b54c57517e176a289799217651464a4a0f713a26c3dca2a2e4448d9312ec26d2f23e22c5581cc911ac1743596a29c3c87d4ec15b46c8b88da4e27a8f8bf2ec8297211f11727a25ca89454144bd251b228c47d271531a4a793b25a1222e45a92f2be47cad97310654c5b8ba11e4d85185d4c41cca793b20e8d9761f4538f70f29988708f86b32426cb716a2661cc9f0b523656c9e87111a1ec4d94518e5184e85196a2445c9560b5106518b959c4142ac9e8c7494b091b10626ca895a1566c8888559b25949e90524a5f89d1929d87f1061dc2c8b716a2b4519172a211f4ec8b96d4e49384e88123e46d3309d9472a2514914bc47d4d27a28a0b24f97225e4e44e8972764ccb491b2b64984991f266bc89d82345d10a5c8a313a988ac947102594a886b27a2dc469450ad59cd917516e1ec5193d2ca262428ad4444ec988d926cbb44c4cc205270ea16a8f94711f22cca97527a414a28ac94e16a9287b0b52b66389389d21c2b65691a15a3489b0ad2265c81a46b27a4144387b1361fc5385193b44c9f12715a8885943a96a4cca890527a21c4693b0f64c453863972444ad89b5542d45195615a8d85a85aa961e4938710f623c4d89295a46c538ab28a4f443905244e3)
(br 100
(k 8 32 0x1269999d2ce1dcac9250d249c3788723e57c4f92f11f4f44089e9562851311a23e4ccac88f25e31c9b8552aa4944d96e15e5694b2861ee5f87f09f0f709791e488bf0ce4e84d92e1a41ac479562dc2149d8f708f1d45591724e4bcae892aaa1a4a109394224c8b9592aa1c44889295612254426a0a2fcaf05091e1cc8b8af0ca31c5d08992643c938972aa12b214c186512e31c26c8f0731ed3b16e46867442a8a18c45c931135cc25d6515649cb90852aac08428690e224e27414c8f2662049104895632846a5631c414b947cbb0bc92f28a17c4391f0d21c43c87d0ba235132aa2269c8c70bb1945589e8ea1764d8bf26e1134f5275341452444ec9d15e2845f84cc914145c97624ca70a2a664bc8fa3612b554a584e8bb13eb288718e2aa558792ea29cb392f26e46c5f86544408f2144f84297213ea184787b54c2152f0af11445c9312510424c9289e2acbb0f221c2eca70999765b8bf18e2b52d)
(br 91
(k 9 28 0x57839a3e09547c569563dc47c4948889e8a145c1cd6508117c0e6b4a3e2aa8d9514ac2554d1532bc4784d94529e584a48af2364145196511212a41429c8f2845142d051a8a54c730510951a4490ad495330399462ac348952f21029788d89a2a67b88f2d4bb051a365c828a999426041cd311162bcac95112a2668d92f2ae17627d1f13144454d3904d2b49e8256498ad25c444891365c80d25da3e55a2612a24c1e86d0ce3dc2546924a1e4458b510e112508b911347c58ca711e1765793751c2841cd1f2de544438509ee2265687b1724dc5593d25a638235332aa4c43e93f25a17ca38ad25e2bc3484526e21c21c9b87311e2042288d26c214931555c445d4d11625620c569172ca559b228e13e12ec184fb3228e9581e9720965685b1561054acbb0a3a5621c7b47d7916a28c4487d13610ed98b914251cc38952ba5441ee2ed1f4f42153129a4e44193f28a53d5301f4d94c4c689f1125fc9f97127214295898aa26144cc9515f47c5e55911f15e9e8348a116a364ad18f0e621c3088311226cce9314942d48f8b1a4ab28999312562b4b944c47c1152b1b22aa3988d2ea12b47ca30552e45553118e5951112b15e55c9f8c7266414b594d0f65144d83e9569b8c3897296034aaa56a4a838348b52e22545692b46ce3)
(br 85
(k 9 30 0x1430731224dc459b2554a885189d0409229595f048a268b89389725624c950a99463b838aaa256839760bb23e3885d8e64951b04a88396f12eac92d31e24c910e61dd3b12526e2553144c4086f17e4ac4182d0fe4942a84513a1b43a9052fa2489b10e0912eca292526e4fcab8750bf46c12a44c228a320a224258e2959310da578328389224783a82292a2045787722212a4781dc71234829a61f42743a8692841b22049108a1943b84f88f12254cad95109161c5f91b0ee4a85f13a1f44d84e95e1bc2bd5710e4dc7b08f90522646c9897634c9e9110555542048f0da2bc3e9720692ec478a112220cb189313a5384e87d0f66388d88f812a5daa69393f20e4bc9b94626c438a71221f4418750d231c2e4d32d45242ec8b87713e25d3d1395442d4a312546c2eca126e5e42449d1132565d43a89513e444d91360ea4383491e16a5c82453d1362544693710e23c5c8250e25e43a86d14627c50a0a12a2364897d2564444d8b912621ca72b412e5945a8910691bc28d4915341425d2b29a5149c93106924e1dc89b1e5d88fafa0f6b58518fa26c25c5689f26212c9e93b20a1c43d9452e42055709121c21ca7028cb547d3711312212caf048946498969372928383893d08a63c9b89d20a26c498a310e16a11cad49425c9c93d30e34c5187d0ca21cb29372ae27449caf444e3)
(k 9 29 0x15e52c4e42ba8e3dc8387538c3b84b0b64dc9289b10e4ec3f89885fcf713b1dc51913494399a625687869a2e2e48896a5742d47192e2be22e9b8b90d62745197e17e38c4495127a47c6c89d1724e4a70bf4bc9384a87b0ea095214810ba12b47c4b52f1631634cd1729e25a47d271050ce28c2da8a5c9111420ca254690d9035a565c8a15845144ccb91264d8a395e12a17430657cbe99b45c8113309c16c4b033444378f72ee2fc2fc93146398578a38b54442bd451472564985a93d15e4943a8851121941cc530d22551f03a9025084151f2fa97a2612a1422861d4952045f8c0a264442e8b534c13a288578ea07a41c811451a42048913628a0e27b9272441ac4a91a0ca1cc330852845a89e96530a494508ba28a3dcca94d11a2d4b914b14257c234b90d29784a95f10f5149788d16128a5ca0a9d815ca696328621415a8e27461da106625433848b3605744cd3095b0ea486995e0ee4ed3312d28613a3d98f25c414a30710693dc3b8a120a0ee9985784a11a4b833143254214a31710a6514a193b2e450cb193b29a96857023a8e9583a8852aa888519430f6398489132d650c98aceaf89294e27631627457825066214518b54950738c14c0f68b96114d4ec47d8f2fa26c2d4b913a0d22e5474cc3791108620a19ce309b24e9782e9a628e38c979ee27645c889261724bca323cbb03a92b2d4ad))))))
(br 123
(br 106
(br 113
(k 8 24 0x9892327c11e9d8af07a2893a918a32d24f81852351ca784f92e262544a496a13b2450d14326c3497614648d330a30af20a2fe9193e9582bc2794b1022249f0918ee22ca38831462d4bb0c225c27d130b6214b90388b90ae19c3785f0fa23c3487f47c9191a20e246968bca624e43a837a5616c5793720a58ca494d29c274518af54c12a4f9471592743792d13615e868a721c21c11e4391f2be262579762d52708312227c308892c628ca389198105b1535ec3988f146578612ba9d857a0a21c5247504f274a588d12a4e493025d3b2d444c9b1462bccb0bb1792bc5a897089434b1829cb50b45352711f21c4b55914554454d4908f8c29884d9514e425c8d12b414b7)
(br 101
(k 7 25 0x7522e4ac999a10fe214af2f2184ac89708f42c4085d9365442628591729c23e4b4be8852925787703f45c2e93110e1544090b0c23d88b90b2fc33c3a9261761768f912488b70a9a2e10222e5ba564dcb193b28626c4ed0b22628c28c93254638a185394d24c8b88ba3e1024aca196927e4dcc387f25a45d5310d22e41898ac623e518a6a262fa1bc988b726e33c519132bc4b45795943cb5)
(k 9 33 0x2e495a8a2f22753114533c28c47d4d2ca5a85baae5646385a9125542fd510988bf44caf84ea3e22cab92f14e2148b8872562dd3915f4b444c6491a52417e4c4a887711e24c5394d26e55c3a89d2d44684e98e12d28ca494d2e4648cf2265750b06788996e5aa960bf44c9892d2924ac45c959130e68588550c18e4e51311629d3b0af93924e16c3b90548ca588511622424c9d29216e8584094e45c348872761d49504991f28c33c4f07a23e5386929224e578852761d49592225c22e5a4bea922dcb398f1174b4518af2e615e49c20d3923ea98e49394bc2a6b8955544684449512ca8683a8af1474b5310b8a3e4c45f92622e2628fb2a14958cb48af28e54c49a0a08514f4b4aa8af45c978a311a24c98973515632ba64c938af29e3164994b2865ac4e89b19e2be8392f2d25cc8b92d1062e68782594918f5553919123e614b08c2a866489394351c112ac939172644c48c92e2192b29612ba58c468488ea5450d0a597363ce295521e51c96a620a32c28795525a225454ec4b457c5f8830632bca992b2c69898f2ca0574ac57aaa2be16849b4e23c4ac57a76151554a192d2f261428840aba5951f11f3424ac5795d2b2634b28894142b6989831394acae8ea2ca4b51714512a27650c4293a2e6a884d0bf24c4ecaf0a21a4564c913b234514b916e3025a91f0ea83a46163524988752a221c428b713129cae9272b254caf8cf11e1dca584b53148c97895a762aaa7a16131175554245732962965cd07086a3e584c929e60cb490b4ec5b9471361bcaf8bf10d45c4192d28aa684ec590d648ca18b3ae61a4c090d1265e48f89ca9a57451c4d8a32f248c4a8519260725b851a76134a1a6226229ab996a13b48d5913924615e98a4e899761362265189d2ce53cab9650af5142dcb926e47cac84ea721466494320e554a888f10748c96896a5626ea488b94e25d33)))
(br 103
(k 9 35 0xf6929555645687509d234a695304e8e68b81c95e15324457926598b71173245a8b929e1f53309d95b10e2444d9792a2524ad2961f49c89f11a274be815a48b024e9664f42cd8509d164468894cc5a9a12be574bfa4a08e9d9790faac88f18e3245c94d28e54d37024c5197318e2e492a7a9697609316a4fc598b72fa5c4a294d32ca98bb4c42cc43c9c8c72de9e9530fa4dc9894b4bc09f2bc5ba6654c3486b2621366c92d29651d2705989e9461664da4a0a32cc9f93b1765ccb18832664c43392254c9385d0bb2dc3e88b08f18e54c41957234448638b32e4244c90b345c2144f4bb14615aad84d9254dc4386f09b31c1bcb914f3243e93127429e4e89291e176519170d25a810e9297129a5944dd2d2cc4587d2621accf8bb10626c9d85188349c2e9172c64fa162664bc4f9451665449c9310ea4dc2625aa1e2669385c9922342ed2543458ca583b9722dc648790fa2349c93f12e5348686596a5148289328e43c8b97e0418870e623caf9552ec938a313e55c48886955122514dd92f2a2c58c7041976879331922b42b5374ec514be92d2de2fc5b86326e4cc93a96176a695341c10a9984887b24c598bb196072245532d20cb4cca795357c54d951456144cc48aea14b2d56d0b51763290b0b0a8a8b95d0af56426242a7a28a2a82bd453644344889d28a31c4ccb927a9d85d5312d63248b8498b32d25744689b434639591d416624cb988711a52c5f93a2ec488ad18e1d53904196a0e6434579762dc5f90b0c713a5685d8ad26c2b4cb0499762bc910bb27a0d6499312e451453d332cd2509110252c468c717e2e42a8ad0ea1945a8a5a8e28a6c8a3aa66548593b4dc2145652512551c595392a6534988a9a961a49b8b549d13)
(br 100
(k 9 34 0x16632c5089f30255c47846a661768f8a715a2565149987d15a5749795e2aa9b85d8aa49c2ed2311331c65430a1a0aa5f8114611942edb52864cce292b05a0941c93d0b31fc63455372674a2aaa11a2297135a174be84d123544898654e42a65c4a79074ecbe93f28e5845b94516615e0bb1ccb88a713e1950f2aa51c8fa5613b4f4a9a4e15e9990d1451424f43a90d23e49c5995944c51551089926228bf0bb31d651230af23c408ad08a2e46390d17d5158509e9720aa6594326648c168488ba176128134bb0c22041685d0d44dc9f17909a4dc56893165604a114e1665f8c74b44b49b92f25685812b15b41c8505a2352313e49c2994f0ea4f44f431d0715347c4882d11f1d446a7614548d4712b4bc2145512b45c2150b143434bb26e20e42c6701ecaca8a47c3a9170ce14c32891a4e5da262165f93315a4e89593b18e45cab8a10e66045f8b715a5844b8af0c7154ae95524e56485857a664b57509d25a28a4e58531a176a893d14544c4f50b18332c2e6a28ca12d15f44c8f976306498a11472fc578428a12dc5993319627a85aca0aaba848c43a561fc4f90721a4dc2151f1963068589ea4e5459508525623cba95514e2cc9790d0652fc2a89ca3e2bc4acb70b94cc858cb5c42e444c29d2b2aa23c9e895a5e49c8f9762b457a765182cc45ccb03994221c349765a53d0a148c3887d0f211e5149116116e2cc979332461f4c0902176204b895723e5a5430ca5642bcad07354423d3712b2fc47c9b98e8286588d22655432c594af89d95e5d8bf20a2cd1f16e2e4a29370cb4b410a5c93b4cd4d)
(br 79
(br 113
(k 9 31 0x2749d8872c64fcaf93317d2d46388d09d1552ec2ec870b963c4ec7126e0d66385c8c717652d3108385e5b85384b9764ac5ba1a07115a9595f0e631c998b927ea184191e9289515915e27a12a76ac8512aa414578de21c205431692864b90d0855744ed3915f59427a1785ca865e5a10a48de4e52b13b4c4969762aa4997d07510e568c195f2dc458c582ea765ac0f4b911618c3f89315a60c95a9615e9b815a3dabe2e4358a31765c4be8b72ca24c4598715e50cc747c2762aa414b48b52864b44b8b912a5d8aaae224cbe9330fe1765b8c393b52c458c747c9b89b28ea681ad251760d69e85da625dc262a68b524a8f8a59316544c4873062969f857926262509910ae94557c3d8a1172534579572d62bea387915a4cc498c74ec58ca3a6e15a29a5ba722965c45b93f28a59c3e8a128e4dd690af2fa2dc3194b10e95a2617225a0ca9282ba8a5d95507a1f4274af0675742e41a4732b431c7510728659cb78572a20acaa95d0ea4285d942112544950bc90a10a3a89d1762e4a896a2fe20e5fd5f2264cc9589b05620c5698b52c2441ec3393a29c429550a60f49b8ad12a9c8235312dd2303a88511e26c215830fa0963b8ca8f61228288109b21c5148d48c5d89721a534b3)
(br 105
(k 8 21 0x10d07521a0e45d96a1c4598a8949262408408408b31dc911230a142c2d2c6979306654a683925a5aa6e10a40922364ac82124a1bc048250a20e54508f0b55449509529244823cbb2724cc9289125e14b2cd4508f2249ba7a0bb284868932ae4ccaf8a71061e46c94923448caf895a2e2464788ba1a494859132fc2929892d13b4ac2d51708516a5985aa4a10a4485f91a0ba24c328b51514ed0d0b544c176488858ca494b0aca258488b528c1f42e88f04b2d44949591a2fc4a9052dc16a45c9786f5a43888324612c5188116e5749c88911a29cc7)
(k 9 24 0x5c82e8aa172226b4840a4e1132e24acbf52cb527a23416a4d8a32b413c3989b24431c8908598e82851a6621426c5b9b226e2763650b0fe2b4950214a12dc2890d11a4dca688717219449cb52cc28c5b88991a204af93728626e3d88b10e4ec970468652fc1549286320e5247329a28aaf82887322c2cc5196a2164a85192221c9d9330f62b442881274254928b52bc286638d91222745f94e0631268b88714928e47c53a8629221c5706217e435831474b42e52f08528c50c499670e658d0716e34623e35828d1f62c59c1585721e8688392d55457d610914f49885eca328e52c8f09529c9114e2748f8c711e24c244690912d468443d6b2e42de8f91724e24d6311751d43050d2f41c178868be59c4a94b26258d8305312623c3794b16a4d8342c390224cb18330a323e43c6f07113a4b849b1e136a38a194e95a7609143428a9d9174f4c691f0ae2246388f2f2508134810725984e5431651451615953b0955c446a0e2c2494ccabe28a988a285d05d0f4959a110a13a2a8954b405e2b85f2fe59c538770572fca59395bc4e4a2afa131286af951039abe4bd390d24b44789515f6651f48d0529657cae94d2a25bcb095528e2de378b526225424cbf0b3a6260c5b97d2d6564b095d2a252c31d2f43c4ec98a4e15f4c5230cea8643cb89231252fd651230b32e45389d0b92fd2b42c10227646abe0f42889b0ba22447cb913b16c1dc930772d42969d9512b21448b94d27a276a289d91249d750c71a415c59545284584a691f25445d390a10d658c9588729a24cbc94324e83a2610a44c928912560e22e8a121a28a4a8392bcbb10d2850712a398428be47c3283105327457c288850f4b892f18e11e5a8898b309d2548711f1dc1cc9308f21a21a3b97f27a488b48d25d88304a976246498b32bc9b88595a4cc75)))
(br 92
(k 8 33 0x28c34c670570d64fc21ca325e1fc2ea564284291623cab821d2b29c4ac4b8af1020b42888722414610a4da5652c4b82d1020e49e90b0aa144afa4a25eb181a6438a32145795f05a144baa1e15e0e4ad05186325c9795f24644c5788b2ae29ca6a3e2ca9593f1c64cc9392323e428730fe4c44495725a154c288b18e2bca683905a144b185d15a42cba8a713451c85821c8103585b0e628c9717e2247189b1148581148534d2b09586b11216c9724626c3f88b18e28c6706704a534a286a0e425cad0a249838c8313d09723e0c4248ce14647c49896041aca4b8b612e1e8c0931164c6a5623c1a64094e0429a6a488f2164483e93d43c215570e326c2149e88305a4584998e146578ad41424c0b3524699734ac9724620c5691304a10a8589b06231c8d)
(k 9 28 0x17623c988a305d91325d530811e44282509a08132c8593312312e6984796a12e89823cbb2468f85a926176458309464a8a995ea391325658c499710f2144258a31270694f417695a3e1f447d3914719c9509759425c318aaa8e23c5512b514ac82ec9510e91831a4a0d25388f92b2a22a2988511644ad0538c29a38c5d9124bc49d7926223ea8a1a10628e7189522e0de5d88ba561762e90b25e4141768790223c9b16608f21c7181a4e30fe2d42689b2a22a24f4811142555f02a10e1684bc874144584b48708757cb590f28e4fc9988b1474ac598930764bc8b92e15c0692549286d0fe4ac414932465ac479c60b43d88b13645caf2b42148282511625c1fc6c95f11e094a88971147303da3e11f08754d3d27e4c49c889a8e4bc999170e323cad14e55c91847a1615a4983c96623e5188b10f514292349a64348d0278b526cb288b03d2ec5990515e24c9c8611125145198e10226c3c89702a0b63183d0870d456810e2a91a2ec7190b07a5ac318e62bc3e9ad0730a34945d02890e4e4938250ae2bc448a98e64bc9e84ad452349687d07a3062e90a1531c6aa82a8bb5145787d0b43062a95f25e54c494bb19642cc704d1021766396a32a4782466991a2f25548535a1761692d153174c285da3e23c2049707f0542142515e31c23cb545c45c0542055f4f43e82531a4a84ac9297d3644b85915a4bc5d86c8a312b2ec91a8a24657891a6647c638919c68284082c839a7a4b447d53017a56438a291e2bc9c854c7f1767185d82a4283994524e364c38c70d624c250851e45fc2cd3d1465a49687f19c19d250c20b22e8a29272162cc0f83b0c661c2f85711e26c638871024948304088361c2d07367461c61c830c231c7d06385d0fa47d050b238ca993911e2ec531611a4524b55942143648794554c2d52f13951c5d9130852cc5153131a3062cd25434a1))))))
(br 113
(br 131
(br 137
(k 7 31 0x2ceaba722ecc995e2b2998a2a965d4c89871395742bd252c663c15eac857a8e24c6399e28a60cbb96b29619ea3ade28e3787f16753c5fc91aa611a59c59c9d17221d7d1332ba5d45a85aada644a597d2c6a88618ad13e58ca987532251ca114b5a44ec91abe2b22e5791252769f89c9591864ccbc95f29659d27051af29b8a39992ba604ab9852ee31c9f9832a663c498c2a765f4b495f2da59d4d13324a4dd1b)
(k 9 39 0x58c5252715e4ec9396f2f25d4b49612ca54c8695d2a22a6a48a9b42534b597d30c15ebda8e12a524a694723e4f8b89721765a88d0fe13929a4a96e11f2ec5bac613b49ccf59c50c8b18e21a698b5a7e0c34ed1b0b8ad6584c89532722d68d97728e27491a664dc24cb390d5149286a89c93b24e15e554499b24a94326e12aa287f0af494514cf0d92b412a4b427d3b292514929864dca393a23e4e53f12758c23e354af4cc56c4791f0f62722549698f4ec2e9511aa24ea689d91f52448d4517b51c254970fe53c48d6b19550c51429c9558c4948f93e29a49ca2a665d855c659831166187b1022664f95f19e58c2b45392549c2453f0cf1fc33c890c31aa544af87f1021ec5393925414e6592e2464fc931e421c928d91235148d04090a123224a686910a514478352543e89b91a5b85b89131e59c4587f29a2044694926e13cae87310a58c4b94f28651cd307513a5145386916e24aaa87d31c2744f9270bb2acab8d3126224468d527e33c5b8c74355905d896a1a5f4b584b2da19c10e488b90ea234429db1426bd231a72d4c385c8fe0fec1847c9117232c4392e4dc23ca29830ce214408b526e4ccc38b9494ab93e4fca992715a01fc6b1a44585b0ee246b697d2eca987d0772e46595624c11e919a603e2e45088d09f43461d2516a4fca992712634c5d09f1e44dc9c94d25a176a384fa464cc2d4d314f27e534938e615a4a844a3e2e4b70b72468d85a92733d4b08727e364428930fa2bc156929962844a8ad18e2e451cb729a0b510a2444b87f27cac87b2ee0fe5c86715a032c2d27c3b92219c229630a21fc399761722ec8709f2bc5c4c71992725b852d592ee5f42bcab0fe99a3e15a9b8488b90928af2ad1f18ea989289516e4685d85c9562b5270830a28d8928c192d14e59caea760fa2ac3fa9649c428871252bca28408cb4342b51b14b236a384096e234514c733ca3))
(br 143
(br 103
(k 9 35 0x5511e22c439372be0e2634bc9511161e55929a5f49696730a594438c70aa0f4753925c4bc94d2fa594a891b1161855508895e3685108f1144e45d12528c31c8133a15a3287d2960a61866389d95e186a582bc751e49d0cb2361a44b8731861943d94b0a61c41bcb30b323c2cc8110e6a84384fc6b13f24c8d89d13e12c3c95e13a32c2e86112e5194b116428349552dc2bc8d9b70850cb25cad11e2cc4f87d18e1464084096e22cae99d296828d990533a61c519120972962bc5ba721ec4083e828d3b2f61ec85ab22e2a588511e4f8b88a58d63a8a58a38795c49109704e5649386b59c2624cca888f072174c0ae249d751750f40b725d4b1a4494a89372a657cb282dafe534bc89d2d2272ce8a3a62146b1a261222043488504a7142264988f1023a92d153654ad2d42bc52c1f42788925d1311e2b428d271660af13e122cb8ad2224b87b1ac1ec772c62725b8a5aae14622505116558398b30f619c5b83b0a2354a687d11614c4e91a08924a5795105527c534b50ab2e2a591125a1262bd3d13a21cb9)
(br 91
(k 9 28 0x4f95128e2b45d8730b2134308810d532a19525c870e627cbe8b3ae29587d2ca4940fa20497069254b896a0a22ac12aaba9a184439262cc29a29a46cafaae15e9584b25425c7d095256558732240692b44f52b1561f4af0f2204309650a68ce4484a8b527c59b061761765691e17612e4385d95a5c419c7d0ee12c2d49f16607247a960890f20e45692a15f4f4bb296574b28612a24c4928730fa828ab9331862b48295d0c224c9e8871ec1842149e8d20c4a689f0e64682c8ad27a204369050c224e4688923610e3385697663827c9c9b315a5a84b1860d25d85a95e1540fe8294b27251c918972162cd2b10521c4f49515650824a214872b49584695f15f27c50a7a1251a5130ba10e2883f91226e5ac9194741441412a9a292b8843872674559b227227ca38250f22142255f2a654427c9583f1564a82985a1dc598af94212a1f5050b513e2547b0515c42148707d0e64683997651824d312221544488727a2564287b1020fa6385784e10a5682a91a2acb9)
(br 70
(k 7 22 0xe66384aa8e48c9295f2760bca682a8ba1c41dc5c93a12e1dc439220e26393e2142463389124e5086395d2a246c9395329625c8f2ec12e4f88f1561e4b3012e3588b31c9586527c22d0511e46c9994b24e254428911662ecad10b18e244a987d15616c509461ec2b493)
(br 99
(k 7 22 0x4397627241442c9b93b2464f8b30c60f24e89f42c13ccb0ce1b4478bb13a49c2d90e13e4595a17448c4588f2bc2848288b13e89851d7514222c1d92d27e494828c308a46ca98811664b8599260a65187d05689d0ba4f87d14609f2b4a896513a1b4272e455428cb92245d4b5)
(br 79
(k 9 28 0x3588992e5a92310a1566189504b96639855916174828204b52222249e89313a42c172af90b20a4ec38a6e2163382a95a1e44289d8972cc1dc91195254a30b90b928c8705196a2143b88718655c598ae2662142ac9d03a92e1fc5989d1422142e9862b4d90af96a61c8284b2224f4568870ce55c5c8271420f43495d1b2a38488b59461e4ab8b58fe15c1e8670911f4414c32162144488b14248ccb17488855aee12a6a92520a1bc2552327e2142ac7730627a9d835a8e1565a893157306b48889692ae1589e9111269589992319c4f43787726e19c7308726e2d69d89d0e624c919475ec2444ad6922c48c9d96626e156338b312c44c9993728c2acae8a312e2b4b92bc1aa44430c4f1464b87308884f2542e8a321c4284385192e5c85196a28425c5a8a32d62e47b0b95ec57cb59491334ed670cdb2ea584084ba7a1dc9c85d14311c968ab0770ea58c258c304d21c328470a31745a97b56428c6f24412a4f5110974ec2385d0de5acb392d4ac4cca58a590e5ec578439720ad23091aee272b38ce06b11c8988992e5f44ad052860ee1225c94b1022745a86b0664ecb5ac630ed089e8ce28625d4903b9225183494b21c25c9514b48c48caf51cbb)
(k 8 33 0x2b23a88712219cb592315949c952ce0ea21c93a261221c5050871cc5647f0ab1dc49c8b09a12a4e865942096a387923612328e49c55539254928870da1642741c49192a21c938aa8d551c911252568d83b93111e24a38a0a012ab24a99605123ca130c51c30cd50e61dc9285249e8ea5343492a21c339371745aca389519649c8d848b0a4dca884d0ce08e25c9188b0a2284bb095a7a4e90a08712e6591b24e19688947147236b5867246c189189194707a1441c47914246ca6821c911422e97d30c48d3707f274354590238ba429110ceab85589692a3e829844c7532c4792b20a4484384899649c9d843a465aca388b2b45180de899232ac4a96a11b51c4ac870d525c449371462ac3392613b2d661891aae23c3391b26e1f45a8a32cc4948986aa0a59c2689d15a4f4b9))))))
(br 149
(k 7 24 0x558a389baa65bd3d2621f4a59512a64444c5492724b55f1652ac1fd0b2dc28c7b11324a4b49e90b30c1fc4dc9e95524a544b7839a0a4e48694357c5794e2de498af93e20a918919470f624c4f9512ca16e89a9e11b2dca39234fc186859132a62d4a58ea5c428d3b)
(br 103
(k 8 28 0xa385bcc0a8e5fc515392ea224aa94f27a26251c5998126e4e4aaa4a21caf153146a596328e61cc29ad2969b8790ce5acc897116a274ba945262a48a3892a3621c4094b2c693a8e6345195b2c61f459955292262a884793a5149c97513121cb393d24e9d889844d3b4c48288b32c1314ec5793751caa94f27e4f4a48a5a4ea684894d24e4ec3c93155c4e492aca31659d5914d27213a98a224b44b4051a4e98b1e1f4899591961dcbeac6554bf96b07911b28c899274dc24a968ce18e5b85b89896a5f4b597f2aa4189293e2aa8885c8b52aa4ed4f14b5c50b04e4af1475945353b09f156a283e9722042d4b70b558c2bc5ca2223424e9895a89955089a8e49d2510529cab851a924f496a6615e2362ac2b2899512a64cc4797f11b534b513b644ba865aceb984eabe2264e5712d2226b185a93e21c469572aa4b50d)
(k 9 30 0x8da8e524a18872b22044d9532c60ce8594b30c558b19592fe5c4aa856a1614b4c54714e26e4683392a15e4c511041a4e24e9294634c58c255472de5d889a1a236a281ac85a4e51cb79112a659c5995526224e9fa7a13f28c5a9712aa34d2d2dc2dc2551b23c0af236a398623ca98b52864dca58ea11b24a4345a95357ca194925a4dc4794b2c620451d0b1562349112515e4f85789b8c329a939712d652d3910b27a2ad3b093ab2544b29450d664406aaca938634e4a29471265bca887544c3550d10d29c594c311e5c49d8b3a5a262a5857a0a2b2a18658b527c92a4644c9b96e62cb38b5166544aa9451264148693924a1d4988578ad16629c4e90e1ec4794327e27c494a288b1222745a90d2864c4b394b1769192d2e24ed4f093893a9651451d3106349449d5310e2724f431976554b8856a0a28a4158f1665b8910ea122254a994b11e1fcc88b31725243993930c4dcab14e4ec4f94325a4b85acb72764c5550ea2baa3882a4a1845d99121a0eeac96748c48d3913158cad8a3aa6126ba843a861312bc44cad172284c19852ea55454d670ad4144155f2c650cc30af28c27d4d29227e9e8aca5a13148d110b793716a27857c9f14644cad8e618630889a7e85851444caca7e54cb3861193116a38bb48c4b9392ea4f54f09897542c9c84ea262e4448b51462341fcbb49c48c9294316a4c4569271462ed1b31c0975fcb39111365b8831865bc488bb13148c16eafa9e13e828938bb2ce52c82a8e2d69f8828ad46c4fd5315f2463a88f2e24ed33)))))
(br 131
(br 103
(k 9 30 0x1270d630e4ea765448f94d2be0c4274852962b2a294713b2d4488c728c3484e972276568af0a30c70834340ed5506f59c3b88f4ec258538f609d28c578650ee13a4197608f28cad1590d928c57aea1222046a8c71ac49d6b1726193709117220c209272de514868af11e051b163649f0d25bc5d10e1ac63a5e06628c618618b9a762d95b0de20c13c7710e5ac3c86b2a64dc93035a961765787f14b4e4a98b70e6172568a718e4dd1708706b30c8b047ca354c9b8d515e3243550f28a0f28b90d32c1221166185506254caf85249132ca692d0fa2bc5a9464bc4354526e45cab14d28e24cc887717b5d46398f18628e868a494b2b651d532de2aa354da9752662dc5c8c932a2d5512d6296af89da4e0a32ed4522e8d8558a591f25a518b910e13e5d92f18649cbf1250ab52c9394f33a24aa38b90ad5bc56c8d22e46c4942ca6624a5f4b091b25e5a42394f2da4e93706b2ca1f45f83795632c5ba8a2ce2acd496123620c618bb11a49c35a9a1222744396512f0d6428b711abc8878590d62b44687d16e4dcd912f0b9a7251d331470d632c39af25744cd631b213e9289b94531c1f51b1762b4930c9a8a1ac32d6754513)
(br 105
(k 8 28 0xbb28e4ac4396e22c5185192254423c972b212237892861a461468d88b25653887aa61428b85d926296658919670692ecaca9e09692b30c9514629c2885d2f25942689110a44c3e95e0d221d2f18e0a7254328bb2fc4bc32a534952ca5d956146156538af0e215451c650fa5c831a348c21943b9450621b4bc879172364428bf18e55c4891a11311e5594b09e20c459550fa51c438a70f220445c6192a10e6c86caa614e4288d26e31c658ea11a0553649b92d24a28c558252661a4498390ba24a539392a25b85392a2a2228751fc2ec878ab0de2bc9c9472b610e4795108a1943a8a72b21764882292e1e44ccad81acab2dc950d928c2e45d9652b61bc6c92617643c53959272544228ab32c638bf22424c998a70bb08729e17c4293945c8d87d1062668691313349429d0f15e5b85d88f15ead8538ea1ccb5)
(k 9 30 0x204b710e324534912b647c57858d4b15e0d42eca70c2284af87f16e8688f92621a5a8ad14d15e2d5370ad14b2845a8952b6544a69452764e448aa60a98911ccd90a7204868ad30c27cc732c2b49d02b4c72862bc428b512a4aca2a464dca493f0d927e62d251725d4d394912a3651f1122342148f93e246a89370d94b44952716a9d89d89d98629c9b8af4cc30c2c68f9962ca5c89516aa6860d3f256324998b51121fc4693954c514b71331b21fc9f94d2a62d48fa965189195116a1466ca5e16a3645792f14623ca188d16e5144a85d972274bf0a718e5e43d96f2b62749296b0c754c9189fa9618e534c917e45c31c5f96f0fa49c4287b0ea2244e8ad2966c88d46c1b25097125e5641652eccb1121ccb78af0a22dc228870cb36436a8a234568c916a50c2ed39172192ad87d17e142bc86193a89812a448af0bf2d458c872a61fc17e5a92631ccb012a999226acb49764ac3c89325e2fca18731061dc9393e12a2a25f8b724e1e4a988722c544c904892a6188d2262e44e9aa27624a5649d88d1aa1d41530de4b8c732cb52ae12e4a84ba6622c938b9044ab257895a362965b97328611231ca188b0e691a3e44ca28a70569465d889a5e14b47cbf0bf2741465d98655947)))
(br 133
(br 105
(k 8 30 0x25604294e22e10a979660fe3b89584d604aea6e58445cab0854f418eac88329e2e88915932c5190527c2848d09f2541569b9262563089ba9611e2625242395922220c5988f5844994b25e54c8d97613e9289595929a52c9696f2b64945581744891b29d1730c24a4f89516a898a594f2264f452d372ba15cb086125646cbf06b45c3b9112462ac5d9672365387b0e222c4194b2de44c4988f17e2243e8b524a2cca792f26e234b90a6a622d410f53d170be48c958a32a24c431c3995529a52c9185925643a6e2565586ca260c70e646ca988f1562ec4190f2d436a222ea1753d12b26e52c5f94f10a2cc8993d1144f4898ab2de31d650871569284a8ab14945c898bf25e10eba91a0a745c8d8c730c1f50508520a5346384b4a745c24d2f0aa52cb78ab2e4b7)
(br 101
(k 9 29 0x58cd511e2d427e8f827aba22496875266444418c924a146c099e1dc29c6482d4a72a2574d50d22243d8751510a32443a9050d21f4214ae9aa26cb099e8783549112a694c0a3619eab81d4829422265a98e0fe33c4790527a46c278952ba43c6494d2dc214508b727c4cd4f14918e27c9591b10e25517050875574c08851922444a90519e1e84897e21e2ce43c5698e27c1e8852562545f8c912215a6791b5bc3992d22621ca492526e24c9e9532443f8429922543b8c715620cab94f2de45c0b4752562241aa4888729e45c9692b0f25bcbf16e3084152522253ca88852624ac969752ce33c9995912223e5189310f46c44c56a7e27e6185b91b15a8b8428c714644c8909f2545bc8d98118e5f9b21063541aa4a8b32463243292d43cac8a31262624884c4951122446491e12a8d9250b18b894617c3f9aa19c5989f27a24c5086a96e16eb7a3e33c254b50d544c286648cf13e5f806f58cd49130e223c498b32de8f8bf3544f96116e45c9e92321c25644d1754c2848291314621c47c9331c45c8792d2761c44884890e28c3a86514e31c499432b4bb)
(br 108
(k 7 22 0x751045d8a32043488d0fa4c4339170de071122928850871d43586906f26cad0a32fc2ec5d09f30c24eac8bf2aa5449993f10215a9b88d2625584f91220a4dd4d13717e1e43e889136614ba8c708a534b2a5a2fa2443a8b315a43cb895129a5b4969652624e8348ab0b25b8988a98c72b49b93f11a545130ad14661511)
(br 99
(k 7 19 0x1164383a9314147313a1848991b0a9a6e46cb1949494604a311f4f458c4da5e274ab16e594448b916a5cc2ac8b0448e62e4a72ce1aa4949b0c915a4ec4d047a3e1025398621e598519592ca4bd1113d44d2709d1122d43b85a89d44c2748d15f23c4b49b22e5d88f8ac9372360e6928a306919c47c772225698511244c6a9052ca1f55d)
(k 9 30 0x790b60914dd3749d1f2fc3993b1020ae59827c912145394616726e51a6616607328c852b404e5f8572ca19c3e93b0672cc538250c218828cb31562fc5389120c2143787d1342925190e5f4da9992d62b44f98b2764f51f1661469289e8ce1272449290f15a4ed311274cc1cd172266181bcbf0f61d4598810a32146494f15a8d82b44dc8510e23c2d9132742e94f1563247f051881117087214732cc5f8670fe17e5587d0ba20c2d91a0391aa49437966244770d221e23eb293d26e2fcc28c913d554baa220b62ac8883d0de1dc3497311a44c8910f10e5c89b84dcbf1868f8a716617e268770e61a44289ba2253c2fcb92ae458b709393a03fa6e5993e15a0c83d09f0d627889049cb321ca70b323c49c8311b4945b8938ba2662b52f08f93752cab1272fc47c9d97f44c44c52c4391324e59ade03aa1e1f4b32365cca99631252b4489131122dc85049cbf1f427d1f16644cb18a715a29649c870621124945688111e46c9b951214a32d42366186484b08543c3a8870de5994f1122e45589b97e1374ed130b92262cc928bf13427469cc3172988b70d214d275110c91061d43487710e53c5b8b914e4589f26c14f4c4872ce2aca98b78b310e28c5595549423d6509e8ba2ac9d8a311144d2714f1134449d8a7a62554a4abe27a4c4bf0b30b7a4ab3a5a17e8d85249392d27659a2e0850a98fea486959c9884eae68782e428d635f421c5249d3545593d2760a6a988286194621c209af27a19d2712746c1dc4f8a309e4ed8b06710e43c398f627a8ba3e16a2ca898c92dcbb)))))
(br 73
(k 0 0 0x0)
(br 85
(k 5 23 0x14b2764e49186128445c509b20d6a190d262494b285f0ca5d9571962cc5c8b52a24dcad8c7)
(br 141
(k 8 32 0xa14bc8893b26e28a2264dd332a653ca192b1b22768f8514cf57c25c5b8a72565d8d51513553b13628428c9d0d523455d5f26630c478a710a5f45b8d9163554b394512a9885c8bb1862e89d85453b204bb8c33065c4aa9451aa5f45089532c56c988a113a4cca98d51374bc468d929e50c9596712a888a493318632caa8d9137414b38950ba354a191145c2ec8f8d922e274bf2461a62eca78d511e2e4568b52ce47c5f867a2226e8b8c324650d4713b23e30c5189d15a1a4ad8af222354508cb1b2638274af2a22fcab8cb0ea47cc943ca6925)
(br 135
(br 105
(k 8 30 0x1450b732c2f87714553c41837a562cc5f8b28ca2bc2565d823cb34f4254b729c9692b25e114b285d2ec1e4b32d658c518c190e2bc5f8fe246308538d61d42dc08126c5f87d2722bc9f25447ac212a2dc5f84692289813e4088f0e65d9121962157d13111e5a8598b717e50d370a895925e5da1a12a4b48992b09f4dc4dcaf2fa1944b50d36426244c9f31c12a5daa614e14727a539592661d48984a9b21c4810a125a5143a8450f622c8f12d28c23caf1455f43649992d1468684394754c514bf18e618a392d222316117214a39864dca79132a69e8b306190a998890fa20a3287b0aa1143b8b515e5c95b)
(k 9 34 0x51a92222274554b29614f49696f13d644a2a762761965153d57ca486916e5cc6c8754dcc296519208d2fa8f9661746197527a5bc2b49b9572de5253b10626c28cbb2c2276a288f8d6ac8989370d259c47c971765b44889b1724f4ab8c328aa584897e0568752aa4dc5c8f65fc3e96b16e25c27a662ec2245a93d32c2cc6b17e58d170bb16e5d48f8c316a31cb594b0a33543e92d2ce4c4ab8bf26e938ad91f21c17630c64a76868435392924c49994525a45c9e8770c62b64196726ea383585182f91f0ee49d3321a10e3789b96e55cb30c712e49c519572d651cc354c14947d3328a55c45d372c62925193f14530c9892728e31d0509e9331332048893110e5f45b9664145f94b26e9783d8938b72c65c4b32f227a4cd1f18b54c56d3f0a3b1654d3b11f18ea883fa6e26c4f41f4274bb2de56cd7ae6354599ab4bc2b6578b31731ac61a8a13a5145989da5e47d9d049caf5acbf95f07b2eca985d92728c13699ae62669b83d8af1dc9f89ca5e28aa589caba266a88c295d47c2bc6959c2345d8852a626c4e8585335142bd2708d1944e56d2ba5d44e4c30c95950d13d1aa2042046193b16e2cd4532c1aa5e49127a4346385d97215e5a89d91a16d3549d05aa769789d98f2cc2ccb710526c4dccb05c97d2bc82a8a9885949d25e2bc8690536513))
(k 5 19 0xd90a112a99a8a4445853d10d26c5988716a13e978af0d91cc1cd232728b8a3a6e31c5f8b9)))))))))))
(br 137
(br 87
(br 123
(br 103
(k 9 28 0x3d8244bd8ad2a68d8a394f22e4ed3311b10a6a89d98e2d6599260f6c983d8ad1cc8785a53b0b34dd3913716b24c51d1b13725c8787626246c24cb510a21cbd8730b30765690f12e2c55d04ea363b82753513246d5b13513e4e49d94723245c24d251ac2744b8d50e651c1ed3b20c1ec4d44996f2a6a291b0ba28a449470561331cc9893d3542c43d0d61aa4c89c95a2824a88d96a10f13e4f4368c917c5688d9663542989507b6653709d0ad4c48507b2725148da4a13a13a6a9220e62551913926e5ecae96b07346c5a9655b4a302b0ad0d52446488713911c4f94625c2e48306613cc1a4e08e26e4ec8b89315a0fab58a669c27c418ad1ec27656a36166518c88750d251c2e9220f612e2796e07b5143a9190de25446c9105d2150f26c0f65144a93502e0ac4d8914c443c3f16e1acd39250b964c5989ca9e5948c84aa4e23213a92a0e2724d53b02eafa2c69a8c92822dc11c9318f13c49cc0a8e53c49d190932cc92a365da829e9225d4b494f10e54ca885926a5bc5d8971312b4ae8569531cc09b2b41bc914c43188546c8b832a9892a8c9250489aa45ca787f2664949b83790a2624d8972ce5642ecb70ae57439a8a1222824b96a21e8680e69c92a2ecb10b10b24483991910e434358b115a6489c8ad1924cca30732cccb)
(br 91
(k 9 32 0x1390a793d2144ad270934e48309325c658358cf8d25d84d48932458c5153127a5c85893d12e47c648b95c413953cbf99667c8f97b14656c3d8b8a362725d8b528421c989352b407a2c85cd2b2144a93207d4ac9a83ea7225d0f1064b97324a1060f93d27213eae841866106d38958d629a2388d849a9a2c84d8f612e5cc8b12b1bc5f4a312b61c5e54106a92646cc90c932c4ac4e4831924388d92b464534449761c65684f82146b25c4a86f1464c8c1a1e18b2b4a692b26230a4c90d1920da588552ea504b4836a8a1c64a898a1e2843324e45d86d0f2269aa3657151c674429852da22c5c86aae256406a9ab062c654d1f0a115a928a082f27c2e4c91674644d5790b510a464649411aa26c5c895266a685689749c316b988caf25a49a87b16d504c391f4f56b04489524e26c9915a20c3184db062a61314acb916a255630c728458c448950d643d79093354458c19920e638c6390e1c68f86a8f610e4d4bb48c214435271c613c28c7312e4f4324cb17612e56864860c2e8aa9a8064ad9c62248796a508428b515a9288d8c913e2d4659aa2a255c9e92330a4cc8789a9aa5a4938939464a85187d2e41ac51932af89182fad61ec569671421422e50d2b628a20c9b23e09b2e5331450bb4345c85f49c1f45d892192434cb11f126638325455d44ccb512a27a136508b935517)
(br 79
(k 8 27 0xa3851cb926e4ac5307e5d93512a1f495a4666c2ec9309718c2ecaf8d53bc172458932c457c1f9370ec12e13d2b24a43cab87302e4e48fad212e2ec770ef16c5a4076718c98934347103b3544c8ab90a1574ac55d71326544b490f6542ae988a14f417423e388872eca68d61c63c84999322c56a7602e8d52e44a88538c830911234aca312b1411aa4590d10e1c69d89d0b61724b96a10a2742e88709ea7660c439de28c4193326e57cc90bb17217648c8697355c9988345c24c4ecc5a8e55c3f845b065bc3984c85d13a0e63a8b508b214e3039a762d84f11f45cc7071b166742ce38976354274c91724dc62cc717117148d79169285071572cc2742ec648ee1662887d07126a4acca9aa13ab48b10d524ca883b10622c4344e8e65ac518b526e3d857d230f22d4bd8330b62848692b0de20c8f93722e2cd2705317220c3989898e59c9b86f1c62cc9b)
(k 9 32 0x16909345c959620c71175945992b2624c84ec4589b12649c9e931265231172ec750996541c44c97212617612b0a0b25182cd2521c48d0f02c84184c8bf264931de5048b96b4ac7d1141a8958da2846051b0d622c3bc9b16643c63849976a288b8a315428a1263e9c646c9387712e1261d4bf1361264195f03b13a43891a1e3065084f2822cc5049d98e10e5da6a24a43c9c8a111245ca086f1361d45990a0ea38c3788b1464ec9a92218e2cc498752b421ccb04188922e174868990e622cb10fa1365f83526e32c32c8727a28c488b30bb24c428ad08a3d8ba87b1162244e54530a2ca5d91f13a13a5148524e4cc8d82ed1746447c9308687b4ec4e93310646c499274d424c1549d0d22e42e87d0c62b44504513945c3a97e142214b313528a5944885d92614c2e93715a918bc848c932764285c86a18c2e59d16210a4885d15a1268f96714213a3a88f8aa1764584d47b46cef11f24616cba95b2361d49a8ad1426389d93926647c9589124e2cc3d94d2be10a659466484d421cbb1261bcb11061628d89d10a43c518ad1224f49507b11749cb50852722ec4f45fc2ed41197136b99374c44ad3524cc88a2939176564515412e69d84d49d89da621724c9268d828c930f61bc5f9072ce20ca78e61454ec6485fa7232c6309d96513a5e4b38b90de254bb13228d0f0751394c55d09c926b583d96b34e4e51f09a96f2ba264b49454ec37abe1724ec8795f19638c51a661769383bc9313b2ec8384987e55c2ed39049859264bf0b932a2ed8324e0d62fc9c94612b1643a8de18d2ec3a9270deaf83a89338d2314114527a5a44ea7248c4c8659361de9992745cd5))))
(br 113
(br 143
(k 9 26 0x1cc2545d8ea5942ca435592d45c8658b1ace51c938bb3544dd1b13141428c2d4ab17f27213e9d9962be67845a8e58c32cbb0cb19c4ecb90cf0ea2ed1b15d1762549ea5e2789c8cf0bb51c61a4a13e4fcde93b2465c49b84aad2ac93b24651c51d8129e9c80b63893a2d44c8a16a4978508954144d46903eaba4e53103599e19e5596912a53caf90540c4ed951592d24dc4a9312f657d111110974d49fa3608713c4fa4a11b206a393b1565c8ac93113a24c638b71472623c89d90a1a44a89909f2e53d13754c46d2760c5c49f92507516b21424cb512a2469297b24e9c855a0a57c57c9c8c35fc4945a8b616b4e4cb15f434a98158cb08b0b2b592f2be49c91a8e16e1ac55892ab21564e81292a2e42ad2f2a69e83f8a7a4630c428ab16e3544f4952ec51d1b55c4cca388284faae51c4297b14710e5d93b1962553d0559729b8b28d90754141d4379472ae6244986d132284414b94f428e6aaf21967453729aae8ac97917649d0d12f13a4dcb29795f42de9e97148c4cd8113d137415510710ee2d66788725e1564bcbb2f6132458a3a762ae4bca68d53a29e8559460895f4b292527625ccb24e16a0ee6aa6e25539093832da533cb506f13a2c61c9393422842e9471726a8a3a462b251c91a7a24624ca3a4a0fa82a624881549f05a8950e61d5591574949d8cc99e658414cb5444c8ab97224a2ae9e88b15713ca8899276358b28954444951b08b1261e44aa6a1a5196ab84f326266c0899a2240c9385b236348b588284a26e4f8b70b25744e8c5a4a2648d93b1572d49aa6226a4fc33c5b99b1262645c8a3ad630c2d93b4f4ce8c9b521328898114727658c9ba621968192708b2620ea6585b2760aa1d5691854dd3914746d830870b7254bb02c8d22d44c895244ad)
(br 134
(k 9 26 0x5184dae648c26cb51d44d4ab1dc28c3f126139574472be0ce3181bc9128e2c4498890b14e4570774ec354870b10ab1f4279a10d2176bc8792dc272da844af242858a2226a284d90850752c49915f25616a2dc979422acac85a9461064d84597626236cc894d2722649113128a918458c32722ec8749c4e4488b516221cc389b1762ac3392e05ba5636cc095924a58c5daca27c5749386aa724442d44ca6a5943c9250e2214659591d4c6ad20bb27c5ccb127621c514990a396228e60c418c1ae654cc314748c5aa4e0ea264850990c34ac4897113eaf85d8875042d4a3274a882645a9364946588b1414ec4ec9d037a8e8d87307549c2761068da8e6183aa466382747d2be4fcc597b1263544185d2761625184989d2ac27cc190a0ce8d81f4b532c2749b195163272ac97128e1041686d0ba514228690755b46a8851c41d4154b52362be1684ba8261c92822a8a20cbe86922409727d4128e1aab69450f22141140d264cf)
(br 152
(k 9 27 0x9b09b91b2644e88895a30c2462850524a4f8b19472e4c71b62ac534b105ba6e5a89bb2a276ba8b1abe24451c5183a84896a2068287d1626586590a146ad89fa7626eae81d41f4cb51c428658ba59c3f9114cc544af8db2ce4ec2d5330e6654929392bab58a389910a5b89f84293e24465a8a12e8d99e19e0e65bca98754dc5e54712e9a826e4e47528e2dc5199e10a4e91b0415c42745104f1341d46913228e1e9a11722843989fa7a55cd52562ec18f2ad6337a174a38ae89e16a4d9a72364ec5689ea56091276d389d93e2acd593a0ea4f44e8b72ec5b4a293d2ba918b18bb2c44ec4293728ea885d9b20ee1f46a89915a4aca389b16e6d816a33c5d2a221d630b128e8292528a81856c4eb326b4d498926e5f456da50ea674568b51712fa589b51b24eca8a729789795d2ac8d9572b621c458bb0991565b8db1626949284d48713233c928ab57c4cd8758c1bc3a8b11b64458d1252142c5190bb48c2e6488b91862dc918990fa4d4509aa06b2d41dca691926c2d48b16d48c5da8e246a28364b716256ca693d2ae464b793f14613a5585ba8e958b1a6e12f2a651c91ae6444d693729a27aa28874e52709292226cd58458ea2d4b18a39b62ac246a3a4e10e24c5c8ab4ac28e9187e24e4185a93e2e221d5d1571cc444ab94527a4ed3914713e5184953924e5884c8672e24b8505572b25d86d92b46c2726191b0e62e45a98e2ae2224b8438e659cae9390db51c4d95b08346c214bb0bb2ac4e5232dcef)
(br 80
(k 9 29 0x2240f235ab4a5e5fc1e52312728eb0863b5e2d6a78b8a562ae8884fca9b82444a795d2469b9334f45c47d1650d5654999455e4414b28d512a32a46c9b8db16e5f46aada5154107526e4bcd893305a5146a9055345058107508514620c2785d27a16c5d8504106a28fabc98115456a0a27a208b687a20a0c8b693a28a3c8a2ad25343105046d4143e8870b21744c8751862b4d916a09f1a65896513a16ac886452739a7052b1121740f43e8ea225612d47d2825a4398210720b44c8d52ca1642e89d0c45683a9760fa2d5bd1456d40d2bc8756a41271a44eac26543e8f20f220849d952364cc1f43a85d12a4ec9b961604a78b4a7e302a383a8d224e4383383392a32c2789d27620ca082d1762f21c8591aa1a5450575952c41903a9623c8aa25630c4c8b715a104d9031162514da83caca03ab021e9a910e1a5790753645d89d222ce82aa7a9a8a093d244354a392314632c5893d16e5ac07f354b74dc28eb68d51965a45b8a290ab28a9ae210a514c716541c2ba54c88945594a39a507549cbeb3a0ef5946a94f4ec1aa28a9b96e2ad630d54bc2dc4f84ed6d2c4b50db1aa5ac2c85a9225cc0f5452225f442a9a25e2ca2d59d4cc6d44bc1d52710e1345b9aa2da9eb2213a56c6048728e19d2d2585272b6574658c727ec1911145302b28990c74eca68d94d539)
(br 179
(br 53
(k 8 32 0xc09b6938c32a632cb593b28e13c51d1b1a61272ed2310727c28e5d8a9b0658d2f1631cc12f6fd830d55942ecc331a5f4264c18952ae918918aba5e5947709128c6c491aa65cca994d4bcb6981127504b48bb2ae156cd8c315748c4fd97153634b096568c66c91af632c4bd3b12f2aea885cd2f51c24e9193b2a677881ad62fa25e3f9352ca544d78ef28225c6194727649d334e427cc70a6858d6f4bcb2a7232c5353b2d657ca395133c21ca29612a625cd88d32364ccc69712d25348193b2d655c9195127e5f4a396f4ac2c6998b99411322b4265034bc2e45d12f57c6195310e4ac41d3b2ae36cac92305ca667784d98e828a695f2e227c9c98531a5bc9d93307d51cbe953153604ab899ab213eb28939de48c274d516531c4d4b910a888b89572d654c4ccaea8225ea8831a3612a918b5aca634a28cda5620e9d8b5888a5e4ec8192b1b6a38998db2ae4fc3f93b0db46c939de186638b595133d19)
(br 35
(k 8 31 0x20cd51861243387116e5f4a38bb19636c95a829c93a3642c5810ee164ae87307a32c13e3e92b0ee32cb528e2ed351391624b82d8ba1b41063f8750ee3c828c9d21c10e4e85a855a6a5891226e12e5a8821a40756053909f5745956d038a72a69790d55c48d89ca8e5d4a89321125bc355590aa51c6592b0992dc2ac63d6325613a4b89f1962ec3482a9129a81f53913e1a95f5142249587d14632c3a90a2c651cb90752e226495a0a0a222424e9c96208a4c88509aa8236c8d8d51d44bd050732e45d93613a256b28992b25b44bd470d23022a84f972306535851415d44e44d9aa272b88854440deb585b18662c4289910e17450527246164bd897a7625ea386a99624e9591b24433c26d4129a4fcab9070914ec4bcab0ab336b189997619e36c3999b5146385d8a0b369389796319e21cbd8730b64ec55a6e0e20faa28834ad19)
(k 9 21 0x851aa1e4398cf15a0bc4ac9716e1fc4ac870832561c4a30c31aa48821c2f26433c46c9d2be264428970c316233d3b16e51cb58ee15a33c5a8b12822643485a922514bc84ca326d8568cf27c21c2b497107244cb19b2825acc697f2c610cad93b0d20aa2d89190627c6592b1224484886a8751622249d1352b41cc9f2ec13a9a8772e41746d8b283993e1de31c9b4644bc830851b65b88c85627e5052309792213c5b14d2ba8882c6558a31061cc9d84f27c4da6a2c68d8588752820ac2285b10e58ca68b518e46ccb11b2b64449d8430cf26c4b8871861365189999610a918418974d431c19cb71721643a88718627a8e276534b6899aa232c8db1a09f05e32d3718610c5585b2de40c419112829585345a53528216c36c750832ad2b0ab33c5052f2b226c63c9131a48c3ba4e26616230d2b18e33c4f8418b289d1c408cd50752649989b85e24e918890ee132ae8b72ac4280de679560ac9d922123594505351aa574a692b10a5155b0d30755044f8d50d320c4488509f13c4893626613658883a4631c6a9960ea33c28c338d52ac5b54d1960b69984ea764acb54e47d)))
(br 188
(k 9 27 0x6d0912ecd524e444428514852645644509d2d4264b10a69aa5c8388d54d41145a912141274b78692b23a8589960b1aba4d4a68872464185592f2be66c498db1de53c5b8c72f65ac4d85b9964442d44e90a4f8575630ac2324f91126a4b8c0a822c681844aba378832065044b88d92626e678870a0a3246cdb12f4fc33c910cf59461820c4d96e2c4619034cc4bd8b137266458ae8a09365ac9f13556c51481851a6a6584bc4da3291a8e13a09d36d631cc26451c9a8b746c488418b648c4388b186282244db09119ea288c9352ac6ca4e141464a893330a5758d1f42c6b98ae8972065bc9f96910e2e697a3225ea696109f4d45fd3d09133c4bd1b0b51622dc6791b49c49c4d52f44425eb598e13d2463bd652de28ac095126634cc193f1614d422d730cf72c83899ad626665893a3631c26d2f11b40c4cc5cd2f246828638cf25e3549a8b92b24f4918cb445470770fe20c4d89720e274154750ae1b60aa4a92f21c3783889530c3bc6c8d21de30c3787505a46c838829b62e88289d2e40e23a945236488589962ae428838951226a8604448a210a348d308e1bc4d8971563543682d0b241cb72ec6b)
(br 155
(k 0 0 0x0)
(br 197
(k 9 27 0x978c71395cc3b89112e5bc699235cc3889f27254c9594111628c5b8bb26658c54c4b91b20c9f84198e34d47041a5e2ac238772fe25cd78d355c0be978b61622146189927416c55923232438a393b0cb99e1dd3f29a21c5d92b16355c4e97f246af84bd472562dcbf9232de6a820cc296e36c4e8c70ae48c3b85910e22c2ec9709726412a6a8ea2fe568a6a7e156679330ad0ee08e4c89723628c678c75bc36c9149c2ac4989d12748c58c9512327c4ed330192da25ca09510061c51903f16c49d4d08346c1c49917212648824cb736e4d4a08a323634cd892333660c99899a8e57c5d888ade12e93a561a6438c73bc4bca393326a49c5b4b48b6a4e5fd3906d0ea928928678e25689292f21c5c45d8911744d4a389f29ab0825c9327454d630bb34c49d2341c28e55cb79692bead848d392beb993f16112a354ca9455c46d8831612dc32ccf0cf26ab189aa3612351d1113524664cab8592fe464af85596e51c6d91b49c2e6a39572223bc5cd3919e4f841d732a620cbf8cf2e248c63a0a14d4e4c893528e46c818db22224e8c8854bc4fc4e5230e630651cb28ea25c2ad27043a7231c8b1395c41d50507536c244cb048a4e1229da3619549c5b825547355110b798328e978db0c748c9f5b4272ab86da4e51ca0849c472d44b89793e30c24e41841a7220a779330ef27cc391b1b64446992308524e25d191574fcc789790e2acb70b722251d614ac7d)
(k 8 34 0x1065749c92735a2145b4d909b4e45589f264458cb2d636caf9a12765c45899129e13295933594505810b163416c24c9d2d45bd9504ea4e46cb1933256b085144f8b148c2753325e5c4349955645051104f93a6a89c89d13e1d4888b531a4a8a289c93313e264ca85ba8a4acc894f1b6b28d51642b2b285aa4e4ccaf91b2e2444aeb0a09c96a1e56518306da4ea092f0c748c2acd32364e81a5816842f660d414ac6051104ec712569cac216e13f48d392c410734cb12561e85849d3066046044e8ea1a61e9a1392162d8897a561863c92a9a8605352c25c841d6525e3225a98d28e15928e9caba1646d89530a214415450d5264910998ef4d4b289aa565a49189c95b0b661cb495d2da634b889137658cca96541c48cc725e2155109f0aea4e1b691a8e46c565331bd4ac4ad950b91690f448a8a256428ae96364451d851055c459458cb554519)))))))))
(br 119
(br 108
(k 7 20 0x24e8d96220c3d8892ac594928da26a2544489b1425d8671461f45685d28e1564984e4ab9621f4b6891a621ec1649727a26a888390b12542793a0a12ed7508f8a30ea2844c9563984c8671421f44485913543c1a8ad0aa6382729197d2be2ec559621464a8870f61a4448912ba1cc2acbf18ea282a84d4ad1cc1a8ab0fa2c4b7)
(br 143
(k 8 27 0x2143d85c8a10ee0ea4495618c998558f6648ae5743255f0ab2be4596313b2fa1746a8aeabe2149f09716425cad0ab48c3386acb195631c339a732659c9390e2ae13955c5a93b2ac2c8d52a657cada2e43c22d470b91164e4730671051726487712a2842e4ad0931cc5889f2be43cb7048aba27c2c47b2720a24292718e236278489562b4a304387b27449c7518e54ca389f0ab93a49caf83d1ac4289f9334ecae8771392d651c7f0ab25407a13c5b0d64984e87b2b427228c2d93a4f458a1e0fe2c48b30c126929311174f445cbfa761566183f972172a383da6a2ae8d9270ab27a5b869d3527651c3f91754cbb)
(k 9 33 0xbca8eb784c4bf49c4c4850a38d66486aa721b64b8939724ec1ad1717f13529e4f49599d2ce0d43d93a2649387704995f30ca30939865e45703593a3f8839162dc4eca391715d1468c88ba7a49c3f90f2be59c6997207d24c6985913e4482d9791463981f49326c4e4398c312a2643f9270ee2d45b9b606b13c62c9c9073542492712e122b384b8ae24e3987f1123a811c9589b06e15c4fa8e5745b89d92e43cb395f0ee13a6d87324e98a6613115c439172ac4ac5952354c55c4c85716e8d813e2657920a4944188711b43c5593b25654c8b827c99aa215c8b82b0f6c5899ace2a65b898a224b84c4972e4274254b49454f4c59532369388792726a5c41596f276324959112ca2747d10f56c534618831460ec9d89315926cce9671a613a9587b2a2a383a92b17f15913b48d4701954c3b89aab65348b9a90db4cc1645aada2e2879112742752713325c274a395724e57487a620d648c3e9312b643d452d24f41ea72588589352c45194129a0ec48a4e21c3485b2762b42e87b0a313c4583d9b625c1e85896a1463f95d10a2248d8992a61cc4f8b71565085c8910fe20ca388918612e0d64286730e244b887106b14c9d07b2b42249506193a2e4470d226c17c2744a8972220e44d45d1ac1d8690b20ea2b8b390a4f8348750f63981ac952dc4acab9672ac1414cc6b2224e49591b0ab2dc4d93d56c4444e87b1332828d92515b30c4f83b9562448294227a4d4930db0ba30c2747b09f1cc5b95b07751c828b907b2ac9ca625d89889d89e49cc7)))
(br 109
(br 103
(k 9 29 0x2cc5d9251121f44aace18c288370772141dc2d8fe13c1d93f09f49c0f23b83f88e4fc53093ad63784bd8721e4fc5704724c0ac9393624e4384d89d0f613c158cb15a164b19471654d49e82b92712651c4ca62262275391312325989c89c95113c88a5e9b8658ad3160774d42c89c94d4449e92724a4e83c8b11321a49f8cb12249d311264b82c8ad2dc3585ac5989b23256cb6ace15f5ac132c194d2a62ec648855152710e15a26cb70534fc9d81cb262a65145b8932762ed411531dcb78b389d26627c5d88712ea785b8950ea65ccb0b713c53c2c44ea663d83887707b1f443c4cd4532c9e865a3226a5685a8b2132598a296e9b8e60ce25c27c8c84fa5e1f44e5272542546d126167224c909f27419cb513924e2983a92708a4c84f89e0d6196988978ce0be93898a72488978672ec1125d96e5584985c44fd7935e5fc9754426a2fa4e03eaa2b7864a7649ca6a6e29aa789aa822063024b9315145bc3e96331a4ec5887b0fe2744994f28a50424c6716ece8a0a662da224544bca6e5040eccb29ea38850890b7254a78752325041f4932662ac6359d15a828a6a221055bc9989d2cc13ac2a4a8d82242b87f1ec2c56d0aa2dc4386903e92e28e348892b62acb51251740ea3b9350fe21c0c87d0e626a38897a4a25e938b32764e84e8a3a4e5bc49d372ce53c2f8b31962dd830b524c0791123d9924c4299830d232c9389283508a49cb116e4d83787b0ee0b54e46492e5c44381ec9d58c192449761664984e95613a4d89e0894e44d48d92e574ca96524a2ec2746d504154a28692140e6644ad94f4cc9395107654c2c9bd2ea43c515351356549d91113321e574baa620ce92842a820b1515391652eab68932650d)
(br 93
(k 9 25 0x514558d61fc19c7307f2fc2ac5f116162448c90851642758b0951c42be62c919615fca0ace02a9564496e1628d8388ab2445983688513a508818ba055d3121c298b314225cc591b274ad1312b6a984e8850d22ae4884a97e1225942c8be324d38b316e46cd50a11221fc8d98716e2c4998971564c50d0a10912625649d2ce1352363a8891421a59513561407e2c8b32144f4a885a2a69289c93507b4f5450a2a9a49c9da1a09510a49d4d0ec4f49895d30e5048c9232a6162869251394d54708910a24c3f93b0b11dc5104f9451444283d0de13e2ce49ca38ae488bf0d209f1acc9126434599aa26246c5096e0752542546a93506a5141b9222c43f84a8ce2fc498158711dc24e48a1a1125b84a94255a5e0bf89eaae28a938d63365093a0a213a9a94504ab38a2a0a17c2744396613a55d3116e2fc544a98bf27655ca789aa8e8d8a2a3226217e9a8b72660eca2885142868a383baae48c8d93510e25e59c29a4e27a8c8dc95b4c4254bf04aa4e9984596e17e868b33550f)
(k 9 27 0x444ab897818c975ccc78d50e640c618c7a4e2825358115b21e98857d2755c49cac9712765f44294d4442ae598e624c4b9394c49188919225e2725fae61aa9d8598550ea4289390e4d44d5110d540c13355ca295b49c819732224eca992326a53cc34f44c4ab8a125e4cc8d94f1361dc3392a16649cad995302434988c92ce9284bd5712e654b498722227a4d8bf16949d3f04ed4527224c998b99aa1661d48190a2ad3d2ce4443e864a1a67c4f4ad26246c4aa6e0590d51d53d12a6e453c4e4bf5cc49c56895284ce88513d40cb387d21a4949a9812764dd472746585689109f1e4498272a21dc8783b8f613a4496a13d0875fc9183e8564671225987519219229835ab69381697e14726e4894528259d3f048a7a2fc4998110a5649d87d246ab84996a2723d93a4141f4649712b64fc2086915a48d112324942fe87aa62ae1ec6597f0ee4ecb89252828689395613d274489125456516e0aba56a987725e2722ae97b0a2f2a784ba32594255030992be5345590d1261643f9932e258cb789f192a2849860d5343c9d8e626a4e53f09f10f51455d390d42324b993206b4843c4d52f06d12aa292e156ae8b4a064e42ae35b0a246b283996e9e89793d09d43c8690356c2fc63d451372d2ab9032b293858487a6a4648d860d2725e4dd450a2a5e2d43a94d15628a938b735e444c08c2a6e9c828aa698727255c4ba4e29a9b9712760fa97a1a28a9e8445374c5330a10792724fd332629284b82e8bc8ce9789ea1e3a23a95313d5c42fd650672d41f499a7e21e1e881abe21e5b89893525654c5098b49c12e9c87f2065941f47513e1c4992ba4642245aa362ce4c45f8a14945144c8cb1394c429a93aca12e4e5351a754c28a879372dec185aaba5c41e5254345653b51cb1)))
(br 105
(k 9 28 0x950152647514621c888879061bc4648891704d88e4b9251034f4ad93309d2365081e8835741f4ab15113325e45c9d15148c2ad7d2ba1231d53703526ea288b8c8b169ea7205d284bc95b20e39840d2f15646c9b9332b69888b89ca5e868a293713a48c4e5651396148c8a2a0a1743a8b52660e62844aa362628684ed0d2364dc5c96527a1cd3543cb10868ea26428e92931274a886909d1e49181ccb11f45c83e89d1961ec9a88a0f64383f8ba04a5b8351390ba4d43f95f0da2e4ae88728c274275250ba5082c4a32d45908d8aa26a9b8339051f44dc5909c8cea28a29062224e4730a158c4142e9722742665894524a15491a1a1725748d90513d1cc8693343c8912f03d0d45b9172ca414928490e62549e94707b14643c2d4192744149912516a2e86912f0aa2743494712e3a80ea1743d12a58912186278c727c43c379310ea0842c87d1724282cc998724885bd670854c4598a11514d4c59612ca0ee3989aa6627a0de4ea2e17445c4c53d2a243c4296e2a221492897ade594caa1a25645c869862ae8d8448870732549d85312253c4d8b3186ad820c9d20a4d42e87f10a2543488912221c988a116ea3897897a4645c2ad3310a092a383596910a4e8248ba06b1225588519620c870b22b639a0e044a5e2c47510a8889183893a2cc9886920a2144897222e4c4bf2ecab2b226cb68690aa4c407cbf21e51c3c8589394dc3e895a0a51425eb7a3612308e5592a0ee4dc9190f1cc1cc1dcab0d41dc8910f25e4dc4c9221561564a9314f45a48da0e2724ec398c31362ac2c8830ab2244398e0711d4619412624bc1ccab0c313c2289c92a0eec09350c325c1f44890f2649d0c725e2c44ad0726e1868d8ab2ba20ca31350da26e46c559325b859cb695f2ba434b08a32b626d6525e5d42a91b2624f44d52b07a31c4498517620c5b8c3444d9)
(br 129
(br 103
(k 9 35 0x2444c53902f9334e44e4932c65e4829110518e264899a4a4f44e5311724fc4c4325075448298b0fa4c4348b50ea3548888912a45cb4ace31c5056327a4195613112a2388910e1bcbc8255675ac19c7d10a264488c30ba3b84c4b288916a55898a721581c88b92224c6493f47c53c83af6262298988b229e5986493156c57cad06f20e8788ca8e0d50e628c33837ab6ac84bd5917441454d1f2a24ec1752f11f4c449d791660ceb1837a82b589c8b8a2e4983549116a2144c8932e44e5110932b4414c91274643549c93f25e6ac4493110e2d6499172760dc3b89792ea390705d12f27a4b92720e1bd250b908390a43c938876bc3f88931c6b14702f8b32c693af254451d3b0974c43364c5272a2b79071414943251f46c1226a8c909d1aa4283a9121448d859d335e42246909d087324b10a3ace378a395a2723551f06911b6748f88910e4a84486f4f427235a222b2598244448b213a5992613a28a9ca620de24c244b90ee5348886a92a1229c889174bb0ab0de514a096311f2629f94f1762b44c55319241c8c86484494692898a222da2e91b071236464a09452624cd4732c4bc245051622b4b39312a25342b89892e2646486f282172888ab12f4e4354a31172222729889ca1e25e6493d0888974ccb795f27a24c0b07d53c438770b36443793a13a24c4b8e61aa2b29e85d9172be2ac9997525e4e9692a24c45c89304baba43d531928f8b88b3a1e534439472765bca98ab16a8c8a3a361391f4a29790ba1ac24cd51722643791b41c53c25c558de1462c86b0ba4c48d9074947b)
(k 9 41 0x1bc49d4714c389650fa4ccb39530bb41c1389304e97649c2ba3e24e3b89890746c639862724ea8e164428ad26619d6b1261dc438c731613a5d93f1474ac24d0730c5a8b90e646c4b8991ac31d1126e1865f88391620c4d861a2e037a3e4f44fc999251324c45094d2a62ed3930c30d111264ac398b52c620cab13d26657c9592523659c5589309c9412566192541c4f517117444b79374ec4cc2551f26231c9595f0e626231c3e90527e5843f94526620c4589b0e62c495a1e4dc5c89593d23e5faa202ec4988b354c312a9e93908a58c439112a62fca691924a4c4a889914746c9b87316a2e4588ba1564482329990f18e1643e98610e588b915a16224e998a122246c9d07d2fc929371121392ac638b911646caf95320a4dc99a3e6489e89b20a4945a89e9562b46491b4bc30cb589926e26c458a32361743d88719212699861a3e5981628ba72514b195117e5042c53d1372448d90711f27a444998b52324fca093120e2444ba8e2be28cd52562b445cbb21e31ccb049c5187f1262ec5729e21c2746705345c5f88b0b346c495070bb23e5449893d2663b8c730c41863a7643d5b))
(br 95
(k 3 3 0x1922c45595b)
(br 135
(k 9 31 0x3d85b8c907d0fa4b8b327a21c8f99227c6a8b51321747b04e0ce46c6f059a7a4c41d91913a354139222b21e82b49b09b1bc4f8b51aaae82453d2a25149795d13a2658303d93125c0c83d0ce60c6a86b12a9a83254509b26e4898304e1bd270b309b434831270e61c8b38460392244a91b2a626c4b89d0b31450e47111b2440e46911b5b4568750ad122378a996e13a15c7b1311534bc86886a8a12a8c84eada1728f85ca0e20e3989790d49c434b75644f49a9452665a48d897a4e4342551916e6a976176514464988730914d42b96b2ce0eeac92e18c2455d1312142449b0b51ec9e89e93b13d1dc5b873354598254ae9aa3245893e0b54d49da1a6599e2d63648b03d8d50ba2b4515651512d49791f0ad2ba98849c9d4f42ba6a9220f615a2256b2368289392a0b71ec649311aa42846c488990f42e89d13649c4a8cb4d4cf2565184dc434a98512ec9d842a5e0728f9310ea0bb254d50659465a85d89f16a5989909d0c654cad85b08720e5d88316a2cc91039ad62144a886a3e354988b31320b6488d607308927d832f65444e8771832cc6393f0c654c9796b1469a84c8751450349b03b93a13a6a8a30c60721bc648912cc5141cccb16a9b8648970a24d851d0d27656d2f10d54c7b33d3924604f4673545982145316659c9d17613a4389c8870ce2645d2a612e8c8a396b2625eca988546c1769a93913546d0709d10a638638bb49ccf2ae4acc3)
(k 9 26 0x21cb70ea6c84910a20c4a89113227c146999561963f95b04598e6197928e4645d8d517224c28c9d139063a762ba8d86f1060890f48b8c9236558fa25e099b3a51d732d654cb48aea5e3e89c99d6bca79374d41582b699b1646c73051d1b2b620c7d2f62ac9da3213e2722b25042dd8b2ac7d15a93827d331aa3168d887232658648518d520a56d5d0e62ac2e57128228ab18b1a4ebc84a89b9274e485027455a6a3e9792362c41588520a5c456d272322b4c30b90d52744496128a2b44293b20a4e48d8ab12a5d88da4a1861863d86b1725bc05f4cd3920a64c61d51336266ad91929a0acb7817c358b71414ccac95b4e48c90549c5bd252ac2ac4f95b30e2142784324a1ac1599b15a16c418911dcb1826a3e82b29a27cab32c32d4f16f51c2e44e97617b366575334ec1cc56533192a096923231cc6b165ec2ad6b0de534a986b1835446c899a7658c60d6f15353c5bc6c93b66ca388e16f0ee4cc9dae658c53d7b2d631c2395b2a23652f59ccf)))))))))
(br 67
(br 108
(br 88
(k 9 30 0xcb1d45586997612e564518ab57c25c4da1e21e57c5589a99e0e47787798338c9b95a28a4c85d8558a38eaaf826a398ef26ec587b9c6568f307f2be878990ef445a10cf1a626c5f93a1320ea34c978699de2593f20649c12cbb139444d788112617618b235391e61c43913f1962ecad0a288a1555721e2b82ae34c9d15a2ac248558c22043888a1d43bc7b21e4182fc69859274308990f60572b4248a10b26043095f13212aca28a1acbc93728613a3a9510a12350707b9062b55916e32c5d8711260d64589b1a66b4128591311d415698aba08ab281c41c49b00a2743a94b5642d02a8e216569132929372225446d056b025643d87113624c518ab0aa0e46982d1021b4be93d0810bf1ee0f64d8ea4fc41c5f8cf1ee26c3d8e21831b498afa21a4983a9421a60e4248aa28d2502ad0d1d5370556144c9451041062d2234b282b4e49f88b2ba19e8186124e1ec40a8a3e84c47d0e24f44098d2ba43c5d86d15a444c2b3209b8ea8bada09a8ea4e80c9022ac71858d271cc1cccb0ef07534d230cf17e2a8a112341c1ec4b8cb3dc286699390f61a6468cb2da3bc7b8a145c2ac618679e642c7b8ef1c68f8275451f4950085452042a92311a12a9b91f26a0fa41ce30551b43a869a4a2ad05)
(br 91
(k 8 29 0x399420ee16d52cf338c5f8398ca216434b310d1c64188586b31c0ca418f30e64e41d9460991ad0f03390a21a878f610a164214f332c2cc5f8f30bf514838ef06731c3187f22c2846046518e28c428cb0831f42c92624a0ce1b4a59530f222c9b90d21e5b4829323cc9b0b693f2a247c219570da1e469859916a587b11a4bc308690b232c4d86725c7321e0ac7989a92e42c5989b1262843161a49fafa0b44b8794941948304b90a2296d0358d24956103ca6ad083c8328aaba871a0e2be4bc4d4694dc4e4228da1c61c83f8971161b44d96d2642342507912e32cb083927a26cca89a88a164168250aa1b4b691712424c4c8590851a4b096d16713622d37085285652b442c838ba85138c4d8932ec5a426d450fe4343696d0fa0f3214a112e22c878bb2040aa5087f20e204418c08ba4bcac91f0921a42282a8fa1e68782a8f21b420ca2a4a1645d91215a31c4b8928d22ec459511a6204ab)
(k 9 39 0x28aa99410f322ca791122e1f41d86f2649d92f20a1543a87f2cc1ee53cb325e498428569568187b1122542ea1567994f45c2b4f72466585591a15a2648b91f42c079a2e4b95a42c7b90d10249c8789b1b4af86389120a2344d8a7a061544a90b2be4fc8310328c47d470af90f10622c4d92f126235032fc2acbb1031761ec3a89299615a4d8910ce1e4829610fa434a28810f715a29642ca99322ec8191f25e31c444b09511ee14624442a624f4790c71022182653524a2143c89aa8a228644288f72721bc6387308a5185d15440c9ba0a1d43cc5d92f09140c930fa2c68684c92f2ca8783c88526cb309b4fc2ec19ccb28a4343e88125c26a5d89b05732c22961132214a290521a1748d11223e4a88697e67887848a72494af85fac62044d84512e28c45c8790a2242c8830aa1b45d87511a254254cb1ee51cd30348790720b438995136234b69591221543a88512a20caf859146568cb1567185da0e0ab2b48b89712642c8788f99e3dc494e30aa2143d89520e1f4488f32740a34950326248c658839a64149a90b23e1d4418810a33cc31d0f0d34344e5170c72ac0ca8197e1032fc951c620e5d98605094308b1d42488931c389560cab686913623e6788528a19c988470d6164a38811262543d8d311f38c8787d1e6244ef)))
(br 93
(br 123
(k 9 30 0x5e448c6a9594c427d3929a42c772a61bca18ad16e3242b2989624f4b4aae33c9a843c518b110f55c1dcc70be27c55c950d513ec9a6251416d430248914c44d9430c22b4b48d213e838c94ec05aa762446aa1e27d312fa5049c9652d24d455d7f4342dd4f1790ee8b88789a88124651cb486b15a65ca0a7641c2786722e1623794f4ac14348c9e90a2ea9894f19e2c492a320989252445a8c92724acadaae104a78cf0850ac419351625980deb29875bc2ae9293921aa78a1a7619ebf85aa6a1a4839232f219e9886792a4984d4a299e22c2796113624c5b8678ca0b11bce3131254a7892a2e31c28cd521a3244352b32c27c679072f22dc8689b49c4ec4f8b110f4d4c88ad94b61c3698512a07b4d44989f5444ec15a9e179575430b749c57569135434534ae8b115a2ccb494f30a5944a9232a250d7118b19d2b45893512a53c919311229c85895b16624c6389f0d29284f8ad16e644e28b92ca564ae9990d55c49c94b1660f6158138da6bcab834a9e0aab49874f51f)
(br 105
(k 6 20 0x4a93e40d45107274194970de2fc2fc8397243427c6926a25e8885151720e338af817d5f43c599030de4445a8b90820ac369072142545d081a0e19c388692224ec868be93e6d8e31112dc41cab10715f27ccb)
(br 69
(k 7 23 0x55cab2dc408d6444278348be30c8189b0bc9b68387f1071b6a788399621e8684d57938c32c6702a9c62963cccb24e36c5a8851364f89e8b73542dc9309f20ea18bf90721a43c4f91123e5f8938889b68588796613a49cc7)
(br 51
(k 9 29 0xbf1b482a3e192272272a893133c8f8ab14730d0314f594918aba2252c958418a097e938c18c357c514cb1452dc4f83f92b1564bc9388342c2ce31d5136e16ca792725e4444190313e7184f88345c13a4bc4992b0be2fcbca0632d0710320e45c6a8c913e26c598e316e3cc8505fa4e25c5a8c31261bc5684f28e2147185f0fe27c598b736c348888e316713a8f8972de51c33c4f1664ac57c9f28a13a6189798e0c932d1705f16e498679b619e838c18bf09d23e5344a94526209d66d430d6106518cb2ba2cccf18628655897a2e1251650725681aea25e31ca8972254a58a09aa4c43488512623e79898ac20be6384996667863aae1aa6586395648c618a188198ea3867a8a1668692b1361368b84196e256222939c619e40c428b71c62b4599572ce6db0e0c940c4bd4710a52c9a9232ca57c8592710320c9a9272ca1bca58cd8b22fc9d0a1a06588419262dc5a8850d6434598a314f3cccf25613a2ac429651262fcdb0b738c2626799627c4ac8594724a55c5f95f12648c9794341c2fc638278b32966796f0d632c2ad0d0c738c7153527227d1f08345d63)
(br 78
(k 8 29 0x5450b33c26267a061bc33c9f2ca0fcab92705f09da6236c408251dc9aa1e07733c5910d22440c2d91110a144c997f24e2051f00e47b112144b784924e52ccf3cc2154310710a3583288530c4c48f8760650e4278b512a1146d85536a0dc918c31474443583f2ae4186d84a91119236c830de2044485f25c20e25ca2abe1b44188d0b640c618db09f0a2429c605740cc71360cf1922041fa0638c8686f0ee2068f91110a27c47cb913613661897a1608f8b6679e65184f90718e8b83b89b24c31c0e48191112f42c3785a94624c4188f8560ec24d4314341ccf11f2ac4b86b12b24e25cdb22e25e0d6879e625e71835936568bf11f102444b68832325e41195928623e43ca182b2be19e41a8e17e4644704b2542544183213940d4511f1123585bca2927126444cf4c43cc9f0f330c4d867a1612b2fcdb049a6a8389393938cd5)
(k 9 24 0x18e2b424c3794b1032545199e45c919070b30cf254db11f0be2544192f21640c40d5315336c6a90d1c655c91917244254bf12f2064d88393e0bca464ac61d3143c71879a5e16e8f887a8621e5c861a0620e4983d97e26a40cc704c5532e2489452da24c2b50316e5943d8a28e6206a085a9654648393921a67aa230a62ab867a7a49c3885916626c5184ecab03b38cad1791942b55d0ab40c2b50f1aa3242350d0658c23543884927aa284d9690ab4f4599020c22824b8a312a4f4890cf20e38c2695322e4344b8bf08f9c63cccb166146858939b62d427c9515a14b47cab24441cbc9432324bc9885153133c27c1cccf3cc41c95996135262a98cb2c2dc83997e13541c1ace32ac43cb70b717e2f67184f1662624f90b20633d1f0b513e26c678ab1c686aa20412ac2acb704a96e51c6585b0de7186d19220c4ad0707713947d2709f2226d897a0626c47c8390b14f3cc388650b2584b79031b626c5189116650cad1471b64e49790d0ca49c27d1f08140c6a90733c56c8fa2eb199e1ac869230ba2fc4186113642c889571c61b4388cb1aa2045448916a30c5589f31c55))))))
(br 105
(k 9 28 0x9a92b264b90b94942146b0aa2549c8a10f614628e2849592e43c1ecef1075443bc618ee2065f8398972dc2fc5b05a92b51d1108116e2fc3999612e869624149719643c928bf2a2224468ef10a0ae1424e8cb26c4dcb312a1045a8730ca434348c71d42c420658a72284638b72ac41ca888310a45c1fc1ac5c9320c258a8e2cc4a89d0ea20e558bf276858658b91664ec4b9221512961a43596e12f2dd3913a2543b895a460eeab895a16146458b2a0e25c144339072ac26d3b20634241c9d88b1464949889b0be6585b84da5e6385583e9de3a8779227182dd3736c0ae1cc3d8990a125cb109d38c2784e9861c66388b99616a4285891236c9f03b96619613a32d3921a57ca581c94228eae919015d3928d230cb42c4351709d27c32d570771cc55c5143c942599620e65c85a8b913c26a5089d27a234259590de2e4970971a4147166b289b1464c49c89f2ae4c88d1422545a8cb2142ae5c93b27232c508b531c12a6584190f05648c9c87d12b17f1ac670f62568583f9c65084a85e2165184b9720fe0ce8790b16231c448831c64c81ac5a95f1164c44a88d2144b2dcf7)
(br 99
(k 9 26 0x11f3241924e87327653d032ea04e84eab255a3e234ad17f2ae684a896a0818b92468f86b27440c6730c5b88188b07524c4109d0fa12cb18779722dc5f9322748b27660cab8ad0649de9e81f0ea1fc4b86f26e2fc25a8e27628c23e6497509224ca8956448a38ad20c4e4b31032ca30c9b05c93a2b44d96d25e3543a8bf1662d45ba1e0be4c441823e519432b477986096598519261dc25c498d612e24cb50b309320c5193722258ca3a5e146186778a62dc594889366785188327c14c4e9350d627c234b30ad2645b8752c615a4d8b542c15a1d45f8891561cc5189f42c2b5750b524c3688b272658116a389326a4dc9790b2761ccb924e18410aa39421062e49b09b4e4264418592ae32c4488d1e420c5512e1de47c5098614710a33cb90d61545093a2fe22c858352764bc4d86b05b28c4695706b2dc47c9c8671166189a9310828884e51f32c0fe3c8992842ca5090611619c2a89d214ad08325e3a82695726e1fc8c94525e13c658850552841a4b927c4e448c9f1361849390d0d625c6584c9421163e89309f28c818ae71848c93027a4642c118392a61cc3592528214b51c932842d456916142214a306109e5c86a8cf1dc28ca082d46549464a7607f4c4ad90b29e13e24d2555c55c5b88316a1ac4dc5a89924d190930936044193b45c45c12d230ad1fc6796613224c1d84b0fe154ac89d0b615a5186929a3065b8b916a3544f849a2e0ca9da3e2960abafe5b86d306505312164ec8b9192de22e8f8890961d42dc9b0ae28c2d93732cf7)
(br 81
(k 9 34 0x47cba8d521626412645821e959ee25677879072214a109e5049e822c649393dc3f8b696220c284858c90da5444c9371162cc284b1172224af9674ad650ef1ec21a589361e642c772dc5685b08583e90221aa895d0be5894b27a5049186510a2cc2791f12e2446a99623e3bc468ad106244838670fe216589560f347c8693710649cb793d0b50fe858b91aa214978c915a2cd1116f13f57c4490d2624dc278991565fc8c95b23e3545c93d2964bc87a761964f85146d15a2465988312e244278b913e4bc9f90f15c2845520a3542855f3bc2f8f704116c928450ba194429650ae1b44c8065112e44ac5892529612c930934dc10ab29111163bcb78f31fc444ad16524a8382dc8315a2c52f13e15657ccb12f15632c588f747c5bc3dd5f1e610cbf84f13e2149784f9729d849cb90b947c9138c2c4256588931425d44c8673bcaf93b19641c2b89713e2143c89110742cc30850af95a2648c92b08fa6a214444452e44e4958aa0565889b11f1b430d4510677861a0e1c6858589ee162244b193f28a2e49788910626c508f749447cd50409c66e44d84f2a24fc8f8ab4ec1fd0f1922d49d0878a3a32839432622cc9e91f16a8182089792724a4e4a990f27a56c1e5651ee1448388c92f20e4f487a76418ad1861622c85683947c564888da26a20c9904189c92f24e19492a062b67793a16240c670b558c5444fa1616a1853f02385316d1f1ee1188d12204095a2d99216a0ce20c4f8b642c038c90fe2644891220e1bc338790c2174868590be264a286d0821f461926206388568b126c52cb30ad09895a4e83d9324f43884c8f70994f4b31253242cc308c324485039a4a0ad17d3d2f21923083913615a6187d11206d5b4b10ad2725a87b96d09e504428c313e2b90732c1321e4498610f6428b52dccf)
(br 90
(k 9 35 0x8b0ac4b9965a43b9532764649184a8a8882958850ca4dcc59ee47c5689127210d22e4acab96116252ca09192a67b8184209ee2c44dd0b2725b8a5a9e2ba4d85ba7e23e6a9e61aa434830104b729e798d50ee244af91912a20cad8e616213f24a499ee8392f09727e20caf8911aa41cbf0409252727989b12e584a396f1aa244af90721a9384d49da3e8783167984dcf72164ec8b88220c9892656c9c8732be4bc9390f2cc3dc9f06a9ee778868939aa27c49d3736c1362b44b9e63bc4f97213113e55cdb2748189f86b1721e44e87d2a258cad8a597e42c4f86d90b27241877a7624e86858d271224e4a38854c451c7b25e47c3b8428770f31a498a1e13e1223f96605325c4e8b70d619c36ccb14b58c8f87924c8382cc56a321ac428891223543e93521a2c44a825c5988257458a622743d892a0e57c126a593120c2149f21e49cf709710635420c7b23e4bc5f8cb1668199e0412dc5988332616ca588b13e41c5890313a36cab)
(k 9 38 0x32423e6496615a5b85b0569924588909586532c8d08925410a498490d62cc8f9320b732d5f05996e47cb90b71423247b0358ca434b790f0952849b857172a38254a123e588509361374c44fd2533c2845c91f3bc2625b91f0c63bca788107628453c671061963d8b10b626cb793714b51c458751227186793112a4d458917102434a29251729d89f097892a0647c3cce32724ac9707e214358772c62060cea586b2564983507b1fc4fc9b0531368785c89b49c2a8418ea254719062392e1643992326a4bcb19370de1069f90d0be1f4358679362968f87f2560fc3b92712643cb11161568387189924651c8386b07e4ac6488b24e2149f11155c508d522e04c8cf49d112a227a458610b947c3d822d1f2ac33c33d2727c47d3b09c93d19e5686123249c9594543c1fc8f92627643ca38e32724ac1f89512647c970c5a3eab849c3e90d10679a2e13633cd3891256254358ad40c43c2152741c52c3bcab28440c6788192e4d4798678b648c4991109745c25d1f1270c08ce38ca123e0e42b47f10f1ec298933bc28a2293221e2a28391f22238d572c4c30851c614224e8891f30c9d89342c127214ad2a25143b93b26e24c8190f19e4343e9310fe26c4b9b612e2e40b667a06154938939de51c3b82da1e1cc4f83cc339252c52b04f52b2c49b0f32ac49c47c7f3540dc8191f13e458678ef41c27cab9b611649d0b2fc24c8c9313dc9d)))))))
(br 97
(br 99
(k 9 34 0x13667a1e25c779470b21d44594f0fe24e8794d26a5c48d8878962caa393f2463bc888bb28cab88b08b1d428c3e93113640c930cf2cc29e819352de4fc8392e1fc9d09b38c0ce7196e1de0a24987f1b226cad96b24625c7193f0e32dc8d9170cf41c348838ef1361749fa764182ed070d638c3f8690fa2dc9f07147d194d78499761e43a8519161ac3f84c90f2cc5b86913e38cc1a3e22221e28cd922e40c3a9a609d0fa9c8a31361a44089c90627cab052d1f20e49ca38e30d624c9f1661165da1629655c8d84d1b213c4b8d320e16c9d9030ea1b25590b16633c7704290626c8787913e42c839920ce08149455c851311d422c348ba29e9a9760e353c77925272364c39752dc4d49c945324364b30b3146146b689710a60cab8831162dd3d0bb1de45c8187d1161bc3589d28e0aa718b307e17d4109c9c69f8819560e35349f10f13a6984f9412964f4b693128e34d0b28433c5189aa222cc8f88b08b11f2643f8670662dc5d86f10626a8889b38c0ea7189f23e508858ee1424648f86943c1425d935065444604518a10aa8f8771651a4ef1250811323a93140c2748390b09d38cc195105561413c9b22e1366786505530a1b42082528c2747187f0ea4f8692145642144ca3e10a8391717649c1fc509de43c8188191f33d052b41c64d8b311628c4b86f13b27c20c9329a45c07e4f86733c2b4ef09d3245d49391f24615455d2522e20cbb0cf23e51c22c4d8a30ee2ecad42c42c494bb41c276a2a1e1de38c858bb0a31364641c91b2b5050810e351c2b4518721f43388f93e0fa648568990fa51cef13b09f47c6914520e87840a221dd3509934cb9)
(br 108
(k 8 25 0xa34ad31274164d329e2368388313124420d7910750c245532fc40d1713132c25ca19561052fcb301f4990d66996e12e5d81fc991361bc4b82ac7f0b74fd173cc49c12a5f97510a264af85d17651d0347c0bf40cb68f32749893543c16e799330d61f49f9350ba26a8f9230de32c3cd0f07540c8390217643c2d96f2ca254b09391a632c43d0309741c5594222e5bd0b1650fa1d4a294713a2148792713286813a9383f966544f32fe43c3d83d9274e48f8818cb51c51c2c49d1064d8930ee2728b84c4b128a194a78790ce1dc488cb25c2742451728e5f828d390b65c487a0e10212a204a32ec3cca28bb23e41ca393521e8d89393f2164cc3d82f94626c4b88326a55826d3130245c4b84f2da1a43b8550ca1f4a28851262ac518b3434cf09709f8fe4c85f07f1dcb893905e1ec499071762742785b1161324d8951222ace3)
(br 105
(k 7 25 0x8689c8bf51c4e53b256588a30ef0ef2c5111572dc3489e90a10251c278ab2f24f4a113b43c4884293e27c3a9de1fc3bc9b0f61425882b08a13e3784f92e0711dcab0ab1940ae7786b274204b721a46c3bd070aba7a2f827d572f22743f8975444950304d93e0ae378b72068781d4ef0ca2ac8d90d13a40d5b09f1de889761421428693b11628c559112464d4989512ba41d0b)
(br 93
(k 9 35 0x8882144887e27c5096f08520c2143f839276194379c64b87113ea893d2464d4458950d626c988a10a2354a38ae15743c5d05628c3d94301a4851571c49716228c3d84b8fe1ac4d92529e464f304aaa22842d8c9086354518ee61c36d1b07f11b3cc4f8db08893d2724a8aa3244189b11f22c6a96e24c38c2549d2061ac5094310612650cb11335bc27cab1461c65ba0e23e1aa1b42985d1361ec429c620c4987f11f1dc8197223624ca895a27a0de7185b0f323622d1f0a136c43c8508f93e4e85b88a1dc2eac795a2728190749c21a9390742c1c6508930be5bc858db0d62c4869312864443f8ad0de3cc6716522240c9c93b25648cad8832be4cc8389c90347d170a309725446cb10fe107154ab09712250d4f0b119c4188392620e4f89b09b10346c3390749c0aabaa2e24e46c46d3b1795449c96543c45c9391f0ce41d0b14724e40c2389510f17c8b89110608309540d6741c27d4304f92e45c2f8ad47c20c4a8972620a68f9264e99e04984593e9a8852e42450524a1d46489501949127c28c955141dc568ba927154c393122ea984f8ce1025b8830951265888f8770f661c338b724e59c4a8b138c4ec2053126c13b0c4b2aea2549c86911623e12aab89f1dc9882aace41cab16708350c2d82fa762b424c6f13544420c6b0cf0b42864992209511c2451747c15c9b06f23e27c4d92b2e427c8889328e4e5312744c482891272254a9987179154928338b62b64e94309d5142749322e10ab784ea3e3622f81bcad29645c409561162549f284ef)
(br 78
(k 9 34 0x43d0368cad84d0a216649c558818afa4e43c5c8c928e5f9434f42fd2506e206b792326a13220c8511127c3589f9562d9032360dc2385f9224d4648632ce48c2065f96708e3792715a1ac878a311752c40c8b0f606ac5b1164b8a33cc8d94b21e2f85fa8e8f8518bf22e85824e879622b4a38a990a6d855c9f2362c48191130e56cb39172169d89d88f883236206488c928e5f85f0de1ec338ad14642c4f92612527281a0e13b0ce2e43d9071aa4d50f0be24c8b93f22247c558910d620c5190b15a99824a8f87515a5b4418911264c48c94528e25447cb91b61e49f24e16c589c614b3cc4d88fa3627c4887f15a23e8788f9662ac8587985728c5943ccb312e46c5887997e2ac5190f19c09e2c45b0ea1628f83790a12e1b89113e42c5585f15a2cc51a76041a762da0e12e41c9310b45c14b2826449885724a0fa338be244ad8532364fcbd92715a5184895645ca781e49315647c4095f0de5ac9391b21e5981c53915a28a3e91128e254b10499665c84e5272fc21e2992e8199e0ce0ea589072844e44189f27a38c28d670a9a4e8f95112627eab86787b184a28a3a6643c19c9390a26683887a761c6508458cf27647ca59560ab49d171650394d44989908a18441c8509333cb91110f60b64a92509a544b7826aae0564991720e2b6508378c224e5189fa8a2ae47d330a143c22d3b2c452c22d270ae494a290714755ca890f2fcef)
(k 8 25 0x7790b01fd2729643cef0ae184488b709f42d1f1474cc535070595474cc9192621e8d83b92e4ec27e859960772222e4878931fc838ef2fc47c24cbf40c20a4f47d0d647c9893927e49c61216488a88be17e1b84c95615c38888936132114970d521410332c9fa8e1024b9351de42c1850707e28e79893a7210255840a222a24992a07d1849392526a3bc4c93d0f617c3f9111261c4670991561e68d84a9aa1288c843c9520e47d9d24e21e818792165c47985b0710c4929390bc9aac6818a7a44439055a7a27a339512b425cb10b1434cf))))))
(br 57
(br 99
(k 9 37 0x2dc3645b8754e44b92327e1bc9d828cb313619c2b8f720a48d0f1121b27785b91613f4e43bd1f2de559070ef16e43cd313f1a63f86788387d2ac930d912671838c699250ca5b8a32761d46793e02ecef20e5c45126245c1924e1fc8f8931960d48893527ab186329a5b85b27601927e264ef1965349e95634c1fd3714f2cc17691a1e0ef3645d8f71d43bd0509ea726a85d90710634c9f09340c5ac9c92705d96e919c65084f8a69c61266790f2222cc4b8cb0cf40c1c64989747c1169c85634cb517e2961c64586b27626c47d0f08d2ec818b19a65c82462ec1d94d2864ecb79170d649c9f09f2ac6a8b52848f8771961764d8a311233c5982649f13666c699724dd0b04d95127a165632e24dc5186b29e4fc48ce316646425d310e310a3bc3a93b1b22cd8d07f1322ac15c8b1668f89f9352724649e94f1c622c58c2ad0b47ccb10b45c15c63cb18831665b93b26e1bc519ee1b287852d1f13d55c47c6b26a58ca085b28653c9b87f071aae4592720e2621ee9e87526e53c8f9272844d51122e43c8c8359462ac9f0ef153234378430ce214a7855a0a45c988cb24638c3bcf71361d45190f2165d81bcab40c2ca4289912e4fc5184b8963068f8a08b71942ad4308d1bca885d492a3e988328b1a4a4c503097132b684fd2526e9d892a320da1543c93f444214b507b9b24942651f0fe2e49d90f4d4cf2b40aa518b71364fc4f90f0891e4508ef2224f44450b26e2169d84ecef4d49189caa222c2ec598ef29e1bc5f8b926e33ca690d085464f706f19e48c778970892ac33c790f722e5f90324cc9)
(br 123
(br 93
(k 9 33 0x4089d12a2b92324a5ccb196f04e13cc19770de4d49581621f8c95349aaa623e9d94310a498429420772c43289510a354659670d22055f0ea23e2fd1708b0d22144087522e24c6710f2b448c8b93611628c7b13926a57cef0ef41c59891a1628627633652c4a9812749e86f09d4d4589514ec5989a992cb89aafa26a2fc6486f162b292757c0fc4e9791660b4198939921bc47cb117c4ed8314316c11aaf85d12a16ca113b15c215190850574ec8fa9a0cba622f25a53524a574a284e822af8afafa28aa889b24e10a2756516216c52ca13cc032b294d0e2354328b905990a4e8b8a3e464248b11442fc5084e8be1a49d85b29a41c7513127a594ba94d24e43449d411424e45453515160c95ac62b22748685b17210234a1628665c5954521a11f57d7d29a5045152b19249c9c93b45c1e642c3b89b15ccd93b0de20eb994b23e4993e0ee2cc588330d2284568a30be43c8590611a0aa5e4b28b2a7a654ba8b486a434a112324c5042ea6a0da26aafa3e16258d2509b23e0324f89311679813d1742c224650835346a96e31e16726243c83ab246c6a86b0d225452c9316750c43d351929d8b30b315329612a4d8b390f514378932b22dc56a6233a928a98951a450c4a93b1aab890d32c4d49295156c32c8d97353c52ca195329e5149a8b34f42742de92a8a614a694f26a2546aa7249c5149e95b2e21a43b8b71622969d89326ab28b29271aa54ca693b1275145989f12a8b85984aa6256cb3927464cf)
(br 106
(k 6 28 0x35abe1949393f17224c959230b75343d8b18c90ca468951222b68f85b1530b67985f93e1dc2565c9c60826590b091236678b289f274a31324ec45957)
(br 105
(k 7 22 0xaf90a5a41a8598ae274594770960be2d83bae62549f1de22c18cbf09d1bc2042592e17e8786919605893127a5e49182d2ca4d5450634345c50b0c238ca10ca114a682153d083262204879b24c96e1312dc9190b0c62fc4689d16625c5897207d1b25891709f43427ca128622c4690b0f621465a7613b55c7786b1365cc3793512a25c5c8d919628491)
(br 108
(k 8 30 0x16645c2c4f32361a8721225187d0fe2c4418852165986f0b11321acb39530ea09cad1961a44688912a0ad1bc9b12510a28c418b10da14c348950fa4089b8b125c1bc27858a4a7984c82d8b128c5d1370d64999e47c918ef03f19e174168690de25cad8a323622456c3792204a946488b11ec28c5109d43c419170cf1d4458379365f8598f328428ce309c9664ac7183b0f632c458610d210a4d84d0da24c4b845af220447c890652342c819ea29532364d4369321946587b12322e2cc5fa560d64ac4483b19626c3d88125cc68215455c419c79926083256518972342c88a0ca5650f0be9250bab191f21e5d4bc9352841f49a86a08d0645c495946494368650832143484515453c8b9230814950b03b166114b68250ce0daac89290a12691842a2e22c4d50b2b4b7)
(k 9 35 0xc916e2622dc31a6a0ea1858125cb98b289d24c8688124a5143e8b11450fa1d43f89d2240fa5b973264594ef0ad27c25c770514ef0a61dccc99e1fcb90359e61543d8cb1de8f90b0958ad2dc188750f642c9185b0ee33cb316d20c2764e93609d2e45985d1321a44189b24413728a2441c8830fa2044e89f33c972545043cd1b12227c958670ea1242985d0f626cad88d96632c4197e26a32cac89b0b927c4184b95a0d43a8952821dc918912767184989296e3bc7185d11a1dc4883512a508598b92140a0ac65084ca7e4f41c8612a6b29354acb686508521e5c96e25c2e4c90b9a82468508f642c1c6959452c6574c098f20e5bca187b2364dc3186f2a64993b0b62744884985f0a64643f92b0f22342a90b1922143d85b27c568498ad26e4c42a89126a678508992da2b44892b0f642c4f82e565256154b789f31e9e89d26e25c2d9661e60ca9d8ee0238d6b291f05e1c4a697310618c4b91b0de2da3089b1121fc6785b0ee2744887b15a7789289c96f514a187b23e154ad89b26a5f828a9a99e1442e8550fa4ec3b832a324944088910a1fc5099603933c2e90b1123bc2d87703648c3d91f14238c4c8f31024a80ee9d8b724a0aa50a8a16e8791f19e32ccc9625184945b166ab85b8992ae2c45984b9e626c5085ba4a1d43249f09f48c3253b06a254718912162148b)))))
(br 119
(br 93
(k 9 30 0x1dd532722366d94317238c5a8671922b5570e34949a827d3124a509651314ac1ec6da662ce67856d77066594a998f2225cca5833d5f4f49a84b1a71ec332aface50c3787f2720ab5dc508910f61bcb38821b51f07113d26a15c2c94128a4c4519650ba214928911423b9672661023389b3642366c9732ca15c8f85c89112a2224e95612a6d86c97e09d1721949a9412ca43c428913cc2e8409462b47709d10c1e6518ce0ee648989361e64448f93e1351924444f94d0ea4144a9561e66d9332841acad93328647c4f9169382ad3123e66c3a89f26a3ccad850a9e4ac9994319e49a7a1ac6784b2ce1a45c8750864cc4282b8f624ea18670ba3241ec6f0772444ccb514226c274559264ac5946c97e1563f8ba95f356504a28afa4a49c2192b2c61565093e23269a2e0ba2141422042daae1ac8b8ee1d432e4cc9f09e4683ba3e114b389b23650c418930f61b62d47191f23626c6f1560de4f49a9332a247cad0770d646c710771562385dd1f2ce50ccf4ec4ac9393911645c6d88313a2b4518ab11726a3f9431452726784e8db2ae2ac71a4a28633c9317e1466ca0e11215b4442d5352849288db924e44989f0a620ab8919083125284ab0338930ca9a8a0a0a4948f9190ab4e4ac94d23428c5588a4f424c6caa209b13520c5cc932820d48cac62049e8592a2568b19312ae142bc9591261b41a925179414678e329a4f4b28450ca5454508922cb7)
(k 9 30 0x13108891b13f4aca89532dc4894613a41cbf0b72c653c3d89b2a21fc9f1511122748d92527a1fc4f891214284c921e10a3cd270b289d0fe1dc4b94649d3309d48c25d3b0f345c1fd570cf19245cab87710626c5b95a2ae4fc8d93b10a1fcad89b1c64cc509b622c938a31e64ac3d95f102234ba96323624c4595744483869276264b386b12e2b4508b916e55838cab1c6614a9925286329e64ecc187b2964cc4889f15a1d48792719e14c348950fe55c4591747c11238c4991928c419170a125c28c950891d425c910951264648f8a327c33c839190a338c5b04e92e41d3b0cf0f346c568751123485351123e4cc8c83b9c656c8b92349c2dc8b16324e19e9c88320e4ec6d9571162727995610a3cc8d8db11124ca99512ae2969991723e3f8939331462ac8b93624e46cbf06d87196ea692526a54c919172224ec5f8ab4ac2fd0f2d42a246cb295926a584a296e2ca494a10ea1450eab18852344987b14548c9d917051932678544b72ac4b82f0b622c3885192a1fc25c9113a06f0ba46c3399e939b21b22d4d3))
(br 103
(br 108
(k 8 23 0xcb2b442c4d9622ea5981069c881a4e26cb112641c9d0831e4a883a99528a9883fa6a20622e4e8a30feb889390306f4e51f12ca295326628c3c84093a15cba95129e4d44989b1031dc839221392c4970b794f58c4e51720e5c44b87b1362dc9a97e17524a859051620ee9a91127a2c6a290d2725d8568b8a0e8d856a6e2c24e4d097d2e25acaf8b717654c9d84ca3e5d42c53121a13212a4d88304e5d42986595a2ed3505da6a26c2996d0d25c4ad90746d0f04d88d976938988ee47c1e4970bb5bc2c46704da4ea283b93a24c25c358b710659c4e9461325143888906a234568592862444a91f19625c5189d4dcf3)
(br 93
(k 7 22 0x3cc4d88110a5149f08354d270f3544444570fe0672967987b28611c418b717ea7827c5187f3cc3b09e2cc504798ee14626c3b99609f47c64c7723259c47ccb43c1568f93328a5045994f0b35dc88a360672628891b2ce234b990f16e6d88f8cb45c4988f8b308632ca88831563268b9434ec1ac4ccb295b33a6ac224594eca8867126232a19632361264d465af249d07)
(br 90
(k 9 25 0x15f12a5689309719ca18b714657d3f0a32061584e89542c27e9caa26840ea093145392744e5514cc15a51a0e12a28c790c58534cc1d44e8812a25693e15113a0829fab21c84e9aa12e04e9385319941c5b89c8ce4189996726e57c8c93123e52c1b87f22e2729f87701f25c4e5271021a46a9221021263a93b2a653ca595109127428aea1375449d95b10627c5991f13b27432d190b340c5c8a888343428c8524e27640c42aa62664ec839272a640d3905ca3e4dcaf90d6650f13734a2c4b589d0ee18ca58690f64b8a32a62ccada1e40cb4848a8249c4ed252225351b12705b28c19d6726e15a214a794b32c1fc471272cc8d83ba062fc09f4dcdb24c28c3b90624e4cc40d4345c50cb3a0e23641cb713119628c838b720654d0f58c4fc9d89511b534e485b8fe0fea885bab6056a18b3a8213a9c83e9b62cea586d85b2ba32ca09752b619c359252ce8c83fa9e20c674194a08974444194307f4949c91949cf3)
(k 9 27 0x1432ce1549d93923e4d432aa2494ad10a1ec3e85691a2442b53d16608f9669e8ab11a938244b35e433a544910e42723249a87b06258c498832ac9b92722230841d0b20658c8909ca4e2cc3e93d2e24c44b8bca7e47c3d9371530f640d0f13e58c47c879e61e68897e24e43c991052724f443d370b64d40c482a3e0f616cb38cb04a4fd3b07b594272cca4e44446d252c4282799071064f4878792da2221e44486724a564b691923eb288d0f60e43085511f2c4b70c90ab20c444f30832b4a08298ca13c4885f0c93322b446899106504488ee21a4ed4f0971ec0f64dd111561dc3897710649ca089126c25c799721b63cc0e4ab1fc222254b11254c4a190b1111e649cb927c0ee9d8db162878328648588ce17d0306a4ec4a94607b2c43391b21652c9384ba0656c5584f0ca2443ba3e3540f65c90a1030ce9389f276033a86ac99b37664c2d89b2ee46ca993b43c69c770db103276b3a9e13b40c570afa065188f93b4dc49c9b91f42cb307d122254238155032cc4b8b93262144f8531368b826658a722b42c96321e2145c8464b10ca2549a96328d070331c62ac4f856a0e3547986d0be36c3c8951464982ac4e4a329e14c2b892a362e5032e23cc3cd4b2a22063b879a3e23e8780dd270ea3cd5b1360e236c9308da066a855a2e26a495072fc9d))))
(br 95
(k 8 28 0xa19311e69f96f2c626c93a7a5cc3c91b0bb34c3e879aa21a646c4d88b4dc2348887525c1314f4db40c56c8197220612a5d9220fa50c8913d176498b70a593f544b51431a40bb27aab8ee4144b8b50ea18c3487b26a49c5ba1e10f1762455122e25c699960bb1570672749884e9265742b8912ac9a8b52de4dc2c51b0b125cf30b117687832e5daae1f4868792d624c2d87b16a4949a93926e4fc8793e27e5b92716622d1f0bb15616c348cb41c22e4e4958971368188d07b34c4e89316e49cd902dd1f1221fc5a9e623e4e88f93f2b64987b1aa3248789f1992ca23e488832561e6d599d1376042e8c90bb27c879735444b9271b240ca3)
(br 91
(k 9 30 0x2e2142afa0e4144d89f06aa22938afab618c9e8991461320d917c236958b512e3fabe414a689395128c20c9293541c9c860cb52224f84fae248c1464f4a28d52b222458abe2b44d85a8b1136a684f13e48cbb38c1fc4dc9f0be26436c8320a22c498cb1665c5571764192b0c61ec6584526e1e4a88959462cc4589b12e1b22d4228972b42ed0514d4e449c9f0bb55cb88de24e36465a1625626649d4d10728c8293d13d16a574cd9231b652caba1616a4b88b2e22b53f0b183789727c2e2b5a724fc8d8509052ec8592338c5988b2b68f84999215f36c26a508b50f648ca98832b6594408891362b48f88b1925d8d943c0feaf91f21655885a2e2ca2162d2b399b24625d3f05d16a204c18ad10a2344ca3e2cea585094124652c8c8d212e26c4d0a356c21551032a3e224770e30fe4f847cb52c42ad571454f413257c558328a147ca31722b4ab85092e14c4f5191361a4a289f93e9b8328b527e15c3689b25613ca589f13249842d2723ea788f84da6e45857c8c8db29e5d45694155ccb0cb0d656c5894b24e4c49e8c9136464a288b43c4fc85a2e14138cad96d0ca13c65882aae2d4a2847c552628796511f5440da5592615747c3295116a338a899227a8b84f91623e2ad0b2ec0a20fe10549c5123e2a9572b226cc287d12626457c6758c2f29a98323e8d847d5345c4b82291707708a4c50f1e452c28d6354445c9396224e53d4513528a4e49e895aa229eab847296594298a5a1e19c3c8cb0ab25c4d89312b23651a6e156458a094b22e4ac989372a222c5da166c9e61452366c89f10f224b090b21a2ec29e45c4dd5f13ea28a5a4a4d41446ca0e2723e94214242d3f03f93e56cb509f12b2649c9c61624fcac96121a1f45a8891764588b86b21e5c8af8a125c0fa5085da2e0fe718b512b42ca888b32c1fc27ce30d220c6c99d2ea5c45d8b52b688841d5f2acd3)
(k 8 44 0x34c57c9e87f096244bc8cb3064fc4fd0326620c498ad16a8b95324e43c15a878a10f62d4339030be1fc448d30d24446589336c2c4f30509968f883972266648a30d338c0928552841ec5d966699a713950c3386b2629e834c7726e464958a111945ca5aae2d6b388b0db25c2753304e9b65a8b892b42c45ca88854fc55d2713b24a838419451a41768b8285172c44b8b52a222c999272ac2624e95a4445c91f01b6ab8ee2463394b069594a18a891f4ec55d1113d45c2ae49d3d15c0ee8fa1623e5089b2ec12a5d8fe0952746d9625a49899130a674bc90535e544b286f246284be96f2da584a794324a4348c9352824e4a297626cb394b58c3c88f91620c5693727e25c4c9e611f1dc9386f28c36c9303b8f32e253d5f0db19c3e82a94224cb18370ae2e43c86f1064fc4cca317125c9585195a26c8588f9334dc2e48b1a671855cbb3249f)))))))
(br 77
(br 105
(k 8 26 0x5c8bf12321a1fc1f8868964e43392f17e22e4bc9707511725c87a6e2644947b85b2e41ec37a0617e8d96207b1064fc9791129e52c868a112e32c819372c4e312b07716a8b9560972acc70589170643bc3394314543438d3107743c9197622e434b311713c2869d87d0ee5aca38e316a1423d9231667b93718e16a2148313218e5f8589564f845c20cef1de9c94b33e63cb79370fe58c5597f27e46c770a60f68784b0ef2ec8182b97e588a318e2144893a1562748184e942214db)
(br 149
(k 8 32 0x6c90d2dd3f14f4dc4885896a2ccad8932de1fc6a8a393a32cf322e58ca5933093434a89372de5a84909e594a28b31022e452c9d116244468990b8a1a4dc498b313a32cb78751221322787f0b73cc569390bf48cd9015d4f2dc4089d17228c5990a22e16e408b925c17e8688d27a1ac5094f13a6a93b3dc12646cbf1421ee8583f20a4ec358b30fe25cbb0b896e8785f9564bc16a8786919658c4889328e2dc2fd0b36c1311712851b2dc2fc9d0ea17e919050b70ce25d171532ea5a8b905a96e79846cd92642dcc90a13545589991127a6d85d93f4ecef02ec4096e2b48d9ee2d4bf8d50f328c648b908596e9b879a2216a3d9532461ee8b8b3122274b7826e5b9e645c9715643c25cdb2764bd6714502b97622d750b54ec9c88510643c9789922236c244bf1690921e44493d0d6244888991065449c9270fa36c5f8b93bc659371564f903)
(br 39
(k 9 37 0x1271b6434508ef1063388b2222e43f84997e32cb52762044689d0db24426e52cb71025dc319230fe42c488bf12e4eca302341a93a1acb927232c408b7236678990b52ac36cb307f17e05d33c5a84b93a888d50970913dd3b0772642dcdb0b52ac49c9d96623227e5b8892a248c9e8cf262659e61262d43dcb922e1725b8ef116204468a31325683cc6d851a766787d1966485984d46485d1022b53b19649ccf0d228a7b89a9122549186596e2ca828a116a3bc5f89943c36c5b9331c64f819c778570fe20c27cbf0b52e4678b31352b45955b0ee15a8d856a767b91108d2ca08113e8285d2ea534a127620c518b538c132508891de2fc5c87725e154828b513b5b50f0831024e87b9962ac27c2b8a342c28c1acef14215cc931c0c72ac9f93b0de4c4a38911469e93313243c658db1922fd0304c49323656cb393b12e43cf313b28e46cb19471dc3586f2321c44486d10656c9c9433dc4b84ea1a2769283dd3b2a252c87883232b38b32ca2ca8b8aea16678658d553c33c879471266388690f2dc2ea59c8b88333c65992216508878970be1ac5988b0ce1fc5094f28e24d3303b8551125ec6399e58c3f86f28e19cc791716e284a8a5e27246c97a221051e62549996e7183f8a10c922c4885b09132c31c7b9170b6b1865aa20fe4987b96a4f89882354d2ca5bc2d89d2842dd1713133c9d8989e67788b89340cbb0428ce504499590f61dc9d8cf0b33cc9a8350aa28c3f897098a6a594359250b61fc518712860a2598991265684fd4742c4082dc5095a718514b71e6829030b73bc31cab0ad20c1b4509052ec2cc910bb0352b4559961462acbf0b31652dc7998d106244718811f415a43c488ab216204cf1e640c7193a069156678bb254d9)
(br 160
(k 9 33 0x4e4c716a224494918632364bcbc92722e2d483116254b70fe0566586c97e0672721b29288b222254b70fe45c2493b264364cf0bf24432c750a30b70acad0b524e4f81ec568932a21f4719de07c9e85526e45c998cb16e19cab06c97e4e8c9049c6794d28cb713d4443dc9c8752a22745f96a3249d8cb3cc49c2dca78cf13952c5a89f3dc97911276598364b70cf2fc6488b22e2d44f83a98e85820d3928a1ac8b94d086414ef2a649c19cf326e20420ca3067434b70b61fc204b30b322c24c9f0ef4cc0ecb50572666a86a92a13e2d4910ef1226483dd3332c31c9d21414d2843bcf72dc9d87f28645c978bf0e222231cb28ab276364cf0cf2445989d0ef324970b71de33cdb0559b228c378cb19236c9f82ccd92fd0308b99e28633e9d93516a28a2843baea274428a30561b44191b09353c28a52c939352743489133c53c9897f12e2fc4714d0ae3585cd4f10a5b9ee1fc53ca3a221e69789888d9424442dcc72a2778868cf04727628a5090d3dc31cef594274508971aa49c4591b4cc106978772a62449195113a3dc2d84712e49c5c46f0fe29e79959276354e30a290529e564b719e4c44a8bf3643dc3dc9515a5ec5b8b52462fca98a126627c458c729e45ccb10d22e49c284ef11731c33ccb1aa64823a060a33dc938852664bc45d3b15b40c6c8972ccbb)
(k 9 37 0x49c274bb18e142828918c72b41145691927a7b8499321ee262778c721618c568c917e15c679461621766a87d0aa5442e8ad4e413d2843e90f0fe33c558bf4146113b25c6d89d89713236c5b84f88e1e4558bf25408e284bb09896e4b8c713e2ac6489b8a12b44147d1123541b53921a36ccb0ad18149c9c8971761a4b50c71c62ec2751721e81850c9d89f13b3bc878b521ad092706136c24d0329a0b536d3959420a4a8a10cf1762245f8c705a4ec508b316ea296521e274868ad2ea6c81ac4e97627c598ab18e284648db132594568b11b28885d415c3b93e798750da2846594b11953c3cd1b09f0b42850f2ecf70ce21e9793f26e142938232b293b2723cc659768b88b99208b9762849d86724c5993a1e64193305d93e284ef0f71261849b92725e7187b95a1de5184e9561de3dcd910f1de5949f8670f218c3f8d91ee4b82e4971463241a89313a11c2ce27c32c7725e43c7795310a20c54c5724e9884b86f17220d430f70d6b289d8d511c0ee28cf727432ca190f1de8d8989b25d86a8a3106176498ef13e5f89d87710510a6c85d09210a5c8498bf46cb309f1b23e86c9566782accf1de1fc4f8e31723549909990b12e5a8bf36c49c71a064883b80c64294d2dcf703b9ee214878b733c1ee5b92326e2341f80729e2b4e30a32442dc6f06f3243bcb90a696e5a84ea2e27c5f84e85b8e321467156266214338a11463dc4f8bf1fc658588b70fe1b2978719de16e24d370f750c1f8428429464e42b91a16e409170ef27420c3a99e16a5c8468bf244558429923085b8cb13733c5f8bc9b21e6408868e219e648b91561b23244353b111044558672862145686b0fa2845a9171de4e92e1371de24d330ef284429b614743c6487d27646c5c8ab40c7b)))))
(br 92
(br 129
(k 8 26 0x147222414429632564c4ad951050d1f2a24c49e9266392716a3549990f1c60418978ee19c8d9770671fc9d1172fc930b649cb38569510833248796a12c889252f6324718ad13ccc93f2d60932224ea362441064e8b62fc2090525c38cb10451ac2ee2649121e4449e927192598ab011c7b0452c41c48d10a4e8353161fc274b515a12e4f48b94724e50c82a3e27abc84b8d62c6274b305519224cab15928e49c2e86b102414ae93d1662b45592228a8d8a394554424d1115910251c2ea625d864820c8513a4992728e5cc20c991121668784c88325c4454b07d1ac2ec4695a2d4c733c1332aca391b102b3a3249c9585d2ec428ad132286638638fa43c9f86797e22c518d516a164494d325e5e507)
(br 136
(k 9 28 0x17519904282689993a18b223329b8af885584324490c75cc348939571768c8ab2e2b284c87a65433c9f820a6e4cc698812d4275990b2574b78bb38217434871316434bc8992e251d650b5225750bb4ed4d09d10a16a32a621592d4550cca626a824b922c40992144908a2324e83388b1622645584516e1c69984c9a62fc4f8c76644dc10aae946224588ad1562344e8ab88a27c63ac618e34c4f8bf1569f8799331922ac4f8ad28e25cda8b1b4a534959192ba634d0931312584b88a352c1466a8aa16ebaa7a16638c6a90b2664fc9e88b1561e6ae8bb18e2dc6992b0fe1a4388b11329a8678ef1c61c63cc3cca307b2ed3505d99e52d610554ec0ef57ca58ab33d1b11b1de49cab97e1de95923046ccf4d43290b11627d371352cc3cd170ef2dc51c5348589f49c9d9172466388d923266574419171de699710ab0faac81341fc858e31a661c348b21745aa6a2b4c686d07a5c53116509d07a3cc991921920a90d2c2204468638ba6d4595952fa2caae84139261c348b2ae21265a84eab22b41290a08928cd50208622044c8190926d4d097146581)
(br 143
(br 146
(k 7 19 0x174811261b413e2a91a5d8a58f717e518850a32642fcc91172ac2344296e17685838d571592e24f98e5a4991661bc3d8ab1762fc6489f092204488798c2328938ab1265a44b8e323652c9993f33c28c7b8bf18e51c5689f2661221c96a0f72c4678b51355d44286792227cc68c717e565310588f33dc8587b07f27c1fd351921662fc4f8971c66792f27433c798589ee1ee33c7988b27c2b89713a062639570e34cc89)
(k 9 36 0x324c74144485516e574a69a511a1764884f83bc5697649d0527e45c5b84f98e2c5592162cc5f861c599334145699e0ababe33cbb3cc61c970496d42d25daca1462b5950b75d436a7a2d42d51b0512743cd812a2674328a38cf2de48cc39372361872ec2ec9da66e28b28154bb1eca39de0973cc779591475443f93a4fc38c77a4e19e638a38cf0ae4dc458b51843cc67a1606b24c4e87b11628c3f8690d49c646c028c92adaf11b0b513a1dca39273bc458410ba28c4c8938af9e65ec9d94727e22c9f0fe414919372164881462acac951192d79271944f8770fe2b4e28718925b85a88b0d227c38cb70fe42c488778f62365593360c1467989719222c498772364cc5b8c72cc09328c4686313e604b4899091274d798309e4fcf317956c4fcab0d25dc5b87f11631c9397e9a83384c8ef31c598f32365444e8b521413e3487f18e21a67a1e10a61c244d516a56ca89ee2ca17528e19c9f88b1664886a84f28c5696918e60c43c4f8559de33c2346718e15ac1a0a9e8b10610e44cd512ae27432ae20468812a25d83392e5ac8d87b2b6316498690ae2649f9e61022be469ee19e5687b8fa2b64e86d1232141ec4e8632d43dc8b1052c43f820427c9104a22c7b8972ec3282b0c227424c5196a13a5887d0ae1b44c92310a354ef0ef1aa33cd38b52ac49c678a342c26e828d523666cc683b90a51cab9271ee48c58cb508108d4143382b0910c26a8b10da214bb099946354828fa1ee5682d49724e679c62ea10a828a38f61b4469832ae2b46a89f2dc1021f44695113a33ce326a2d4368ef21e2fc598f731d31))
(br 157
(k 9 30 0x194f720e46cab94f0860773bc16a3b8d622c34877a364c43797520e1c4c79673bd5f03b9dea394f10a35449879a8642cc385883b898a164f8ef29a63c6488529e354f72ec2321569884fa4a20c998e31aa5d8a3049976a390b29e1c68388513c24a7ba7e0de24c7d0bb27a1769898727e46c859252de9783dc772562149788314642cd30f74dc2649790b0d61f45a8d527e27c5589345c13e2e63b93326a214bb0d648caf93f26e4bc55a1a0434773dd450ca4649893526e41c2325d9353bc25d0516a26a5689e88915a3484bc9711a2b485132878498bb27a5fc27d0b1255bc4b89b9c615a27c991074bc2ed0f11734c1acef31c077514828d50f62d4429832b64cd0f22e5985d53324a43427531133262434ae8312ce5bd2f0ad0de2c44c8ab16f3cd1b0970d28788d84b926a38b30f31c61a449a6e45c13cb2879845c9d2ec1986b04f2cc2e8891452c4434ab0ca3544c8b509727c25d4b06124c7b1dc1261f47185b27438c2ed0f1de41cb391709f4cc7b09d2cca588604f1432ec4293a638b288693109712651c87993176419076bca98ef12531c1c46b1315344c55127a45c998773dc9f82b4b505b2744f90f11b2cc9e8598aa35427a4b8b321485825d3111b2ce7b887a862cc275171aa5d84b9c615a2ecab24427c4c43d9de43ca384485b10a2864994f2ec929171352868396712529a514f70f743451c3da6e2668584c4bb2ac31cb360ccf)
(br 171
(k 8 33 0x3cc929072ce4cc358ee16a3bc9f13a2b45a8c9156358111aa45ca788317e17e9192b06b4cc27c27a4f9e62446a86916a2b45906a1e62ac4f95109f43c9188e59c0eea28b13dc4bc5591724e4cc42a1a50c9284fa1624a8384298e5d81569884fa661743f94f25649c6a92324a41cb3976264639c616a0f30f60ee6aa6213d2752f246104448832ec3dc9910a2b4234b109d1769284c4f72ca4949191712e6387b94d42c998244ef2f28285154341c0ca7b8b518e27c7d08b976558988d620e25e418f315a4ac4884f1de7192604b8ee0f6194429767990b24a0f327c9318e35425cb51564cc3f9661260764c8ad12e42c8792b1621ec558f32dc57442c2325b9ee4941ee4fca889d265651124142ccc720e4287b1de2fc4886116213a4b8bb1562d4d3)
(k 9 32 0x4d4f30bda362369994b22e0ca1acc72742463ea320f44dcc193319e19441d8b2142962147d3dc2c441d352ec1f5990cf0ce9464d4e3176828778f74ac1762fc85a6a3bc7191922e2ac4d47d20a4886789f122928a584ac67a8e214a69592467b9952ba46cbb82154718e574229954fc9a88d8994dc51c67a662ac10658d472ec5ed0517b4bc3dd0b4c425c51cbb020c455149f8cf29e5645652522e7b85daea19e99892a1619e9a8228ee1ec2fc914342ea5d8b71c61f44ad3f29e4bc6784126642c1f4ef10a20c359071326a8122779762dc638b309133c7181fc651aa13ca583f9664cc4f9ee1763dc1284d162114868c725c13499092a96544ad86b21a45c2c5231252ec858e308c9ee95892a7e29e51c7192b4d47785d9470d642c869251ee9983e8655349d09d0ef2ec558a31c62dcad0778b71f4f706a1ec3f8934649f99d01eea6a3222eb196e4fc6b1122ce38d251221a64e88b1335e425d4304b86f24649c9b96e868ad10d2043dcb30e31a6858a78b324a6489299e1e63dc718d32a248c958ef2325d85b9270ef3244942ed2720c4dd0d1a62b4c71191de6a90a14360c52c2296f6bcbc84d0f6204448910bb41451cd526e5742b4264a18f31666788b1c635438ca30610f65b85d94309ec185b943266698bc98e4287ba5607f3dc858c71a60f74cccf2be0fe9393762c4acb0a6a9eaca07a2d21848507192e28e20cc71921846a89f9e610a678bf59425c771760629885693e2349a8ab1a40bb27c1ac4d49baca4349888910a21a4e99e48c9584e8a20d62ecad04d55146cad9812464ac4585f9ee7983ccbb28c3cd0b0cf2ac4bc28eb999e3dc9b92325671858cb49ee5cc4e90721a9288c96619e3bc5fa2e13e274c724cb5))))))
(br 62
(br 90
(br 154
(k 9 30 0x2c4bca9a2fc6d8ef58c5585e4e33cc38c890b213e4b85093a5bc2cc3ccb713e7b879aa21e6ad8858f72369589590b1c62ac4f927162b284c4ce9427249f95130a594b48592baa3829a0e32dd79284a8965604558b34cc4cc8d8b9a8e58c3a99e0931733cdbd26231c378670930fc4f98f0c70f45cc6924e24e654b1ad21c6a384908420cb28a12662acb386724e1a4698c720e2d858c27cd32847710b17e04193e254498772be4dc8dac636ccf12e16233d470d306789f58c9591b10257d276544dc52d2710624e62d0b12e51c3c9e68885cccf1ee49c598bf1a648821a4dccf51c2d91b0cf3cc6d84f91648c598d314731cb487ba569d85093b2ba5a4b29612221c69390d27e4bc638b317e0a34cc9391133d390c725e216998db27e1de698f31372767b9275642365e4d313a25c598c71e62fc67a1e16216212e988b321a678bf14634c839650ca2c228e4b9594cc1021e83213743c4f04f3542c42b15620e0ea7ba5631c2dc679c609733c87a7221e91858d5d42c7999619e56c4e48586793e2be799bd133544c38ca2c61c66784f2de24d8304b9e65984e5331ec5bc910499e65f89999628e9f8798cf24e534e8933151122bc8cb2625a51b18e0a33cc5f87b1de38c588c70652dc999ee1e62a6b193f18e30a9ca462be2be5184113a4e41592707b13e0ac9c8b73cc5f85b9163bc638b143d1f)
(br 134
(k 9 39 0x4c55d13e6b457c59544ae9a11b60c4755b43484bb321345183dc9322424c9d1421ee488d08d56f43c8b10321c6309b115b6241d45bc9c88252c5055d0cb68424c250f227458a62302c89276d419651d315e40ea51c939772a62ac4095f16e36cbcada184a8ad25844c5590d56941562fcd555c14268467a62224bc8ae8ea19e878989962ba79b2a214196354558a316925c35498942a09272c210f33c71a720b5a8263cb195121e704bc8b124e2058137a51cb0b5a06a906dab1255c0eac796b2be49d950f322e49ca3951266d0885a462725b8988cf36c504850d556438da5634504ad9271aa51cac9611624e4d684bd0b655111592226551f11f2163dc6789c88227c939692f2274b091b2466846d95f1514cd8508d92f3027992710a216ab8a10b738c9d879a2e0f357d1f09722e2dccb11727258cd318e26218e4193b10a49c57d1f19e7b83dd95332574d8855d373cc48af2162256c08cf282214b489116619e4b8ab1396944107b8db126c08cf2821d4bca661474c49593b2e6a8836d1b1ee53cab9171a658c6380ad1f22e444b094310a58c6d8fe56c9386713e3325455f12720c2c4718cf1ee5844b9b528e162a8a662b29787b91b29634c63927266655790d2c28658a127647c46d7916e36cac8793554d)
(br 140
(k 7 23 0x798db0a30ee7994b27e274930db27c6a9070b62224187996e2accf09d2cc41c6a97e09f2c4d30931de2744b8b317eab8850998d551d030b72662fd2b09731c55c28c932663bc4cd2f0a34ec25d3112f16e638aba4e27628c3f93324e6784dcf316c49c988c740c2dc3bc49aca959c613e0ee2628199e3cc5b88543c1c61244a89f0722c44c48122e5b9370ee0b43a89d1661e65f85b9a61266389b91b33cf7)
(br 136
(k 7 20 0xa6a1647cb09e634cce92325e4cc13e558890c21e5851852de5e4b099d58c266c2a7230aa38da8ca0ab26656491947272c58798d324645cac867a729b84e90628e3cd6159447c5b93954c504999aa2b65e45fa362c6de86989c99e3bc2e91b1aa58d310db13142d2b)
(k 9 27 0x1a52be31e32db538a1968784e92e40cae8ab0b12f2274a891f31a2149f09d1622ac6aab20b619e6589d1272c4428a109d35448d7912b56c4ed0b0c740c52ce30d547d950a389d2ba6556d2f26342e8db2ae66426a8210636aa385b9de28eaf95d1222e69790315636c296a399e47c3dd2711b7146054107bafe694c68c716e66c158412069b84e9aaa685bd5f050a9643c38ccf604b086593f36c429510cb574505031031aa544ae9061aa68caf95d246504bc9515cc38ca888524eab85358131a8f82f23a99910ad28b15641d41d4a12065cc5058d1062745891f2a22dd9d58c2b2196a38ea27c558d58ba0ba8197317f55c1d51f0837540911d420ac651c418b17145758d1576549db420ef1b642c7516225c5b93b0f70d299ea392723634c604b723e4ac604ef13b54440d791aaa690f4cc24641838c832c49391f3cc2c50329e2cc67841b061063d8419a6c2820d2321e2cc6784ea6e2c2c69cd6640ac419222963028fb6e1de23e25e5b8b299e7189316622e8183c93b43d3305150423ec2ad2106c485cd33142664a096936ac88b282e6c58c7332a683a906c0987069a66b09b521e48c316c08ef30ab48c09650ea6d4916942146656526e48ca08755740ca09d1569989717e2dcc78b31235bc43d535955911f13a639b567445cae89d38a48ca399d0ba2c41a6c099d695d10779231c649cb1899b1ec08a18cb4dc5b8a118e674aea0e0a315625e5b9c643c5f8b316333c56d0304993a40c56d2f51c13e6786731c1d4418cf354658a3a2e13a22e49a6eb685b8832c263ce28412d661c9995d14d1c69b84e9aa43c32c6aa4633a20d594c539)))))
(br 95
(k 9 38 0x20e4f87f23625c77841a220fe7983124c9265b87b21e2366585949593213a6a99510627caf89c93107b354910ce4fc4b8b713e264b28ab11212aaf8318961fd1f0b29264e9412967981ecf343c1322ba7987b3dc4b92f15649c418b625e3dd0b23215d4d5111653bc544488a293a27c9c8350c215446cd08893544186a8932544e48f8da1265595f33c1327ba0e1562721ee67867a0e4887f21e659461166d833d4b24e23e464ad90b1461ecf715623e2651b12736c8794511a22c6496609f3dc558db196ab84c44e4a32a21dccf12e324b784ca224649588b40c6147b8d51921bc8390b08b27c4184f91a43ca38971de32cc704999e49c34897079a6a5944590347c544cb0ea464ab8c941442c3088311231c3f88b0f625c489392a2434468b71962548d90528a55cd309a9450c24ac36d5721e28a8d88f91620c27c184f324c192b6a061326993a29634c4e4951565742ca4ea062063a84e91647c1e8611fc659052c44e46549c83551409959467a724bc2c4389260e2c68a2b2a6149d016aca488cb2161ec1151b09590f2650512b0f645c9711628a2a8256328c7264489120308ca1648ba8a22c4989721e6343a9112344144144689329633c2c8cb1de1ed4506a22c2a96e0ae2749501e865264678cb0aa2448790b434d9)
(br 91
(br 105
(k 7 23 0x31c508919571427185d28a4284532a2043d91b3646590b18d4340ca4c88310246cb09592ba4c497a220d40d53515f1541069c838c554d44090d232444369620ae45867458a722849a86cb0a45c8694d0d232c8889f1160d48d0e323631c9788d09e4c4878ab93e22c9a8cb4144e4ab03d1623081669594f0fe414888830e34dc6391b1b64c89f0c22ac2a93525c139184414cb38c4acab21e20495)
(k 9 33 0x594a691f0721543d895102444895945588121a74408833ada2c49889ab2a4c8350aa23e828d50369ee4dd450852660d61de448850f613c3547f38c094830993dc8791f2842841548fa0a4444f8652a21c820c589de0bc2c83f09e18c3b9650fe47c4e4891353cc7b86512e2046110b11f061444e321e28a7b92a26e0f721440aca2ad0728c1942851f26e1dc8290b1624446a8ab2cc07928a4c9511312143083903f2c4a30f62ac3487733c2e66948da563bc1f91719e07c408b326a0ec3087b0990b11ee9f87b09e41c1e4ef0e32548591b2220ca8f84452b4bc3ccb291f25e41c998391561ec3099e0fe0f4a393320e4bc4b91f284a30f71622149f04511b1948324c04f38c4aae24e4858308b212ac685890b0b243c4f90d126414891111e4a884d0d21dc2c51f13233c8d1390aa6485888115647ca086509e25c2691122c52c38c1e8b88c222427d0b31a508a8a720ce6783596616642cc90cf2ac28c4b86b2962ad1f0b29328784b91663820a4189f2165448b89906b2367b98e4cc5889521e4ac3d8ab1e622d571b60449514d49c8d5126194869650f67b8951c61dc8588b1562c44f99609c88509e574858b32a64c8812f264565236154ac9610f222c4693118e161574989421711464c8a59712ca48c959c6256978499661ac3d8cb20e162678589de1272653903f88d2be204449611142a8a132a5643c8593dc4148b5147144c4595712a2224e30b21ec658cf32a2842a93711642d0d0516341452ca42c4087923635932c28a084c8f31024fd450654e42c83dc3c94120a4fc40932418cb0f622c5992e1395951113943cd9))
(br 109
(k 6 24 0x4f9112ccae93f2e655c7794712a2443488d11624c4b8c911240c3244187f1223545992b1e622cab95642c7189da0e1a6508cb)
(k 9 38 0x8fa06104c724e4fc42d0711a23e7791b26638c9584f92a22c698f307b93e1649785b21e1dc15a6a1bcc2889055a6a32c8b86f08a2a87ba1a5948d88111a274309a626441893065a7213927c7784f8f61a64dc8796527695827d072ac3dc6110626422a6a1568884fa3e51855a4e04528cf31350c220c1ec5590b0fe38c4193a664cf07b1e64c42691b14247c4f8cf1ee0f4658ea022ada4e9310ba4448d9831962244c88d40c1fc559272061b46589325420c4f90b2464ac7985b276234458ef1322ac8f96709f2569b9170cf41c28d1912a1463f8a113324c28c2b08946c2b9274143cc4186f19e15419e989391a624c918772b2544c69851962048691128cae90f0ea6c9621462649710a0319ee4c89706a1843a8390aa24c3f814643d3533c19e2c43f23eb281f9325141594cca99234e49891121647c979b2222358b891146c4dc18c994ec4ec859111022c55708593e0b667a2e10622e204cf24c2644f92e4e8a689d284274589160d93cccb0b141445c8595622e04b9ee4e8b127c3dd350993642655b1174bc2b86f0fe1ee8591b15622e829a612e2848d026a87a3e6787f106444ab88d15645c4990b11632cd5058a664c43288123255c2752707724c8f9372362ac1e49911a22c508d340c09d43d03082684658989b222c4b92326a3dc6982d89319e25c3797125e45c3648ca062461bcd32362ac990a12348598e22225cad9532764bc6c87b24e13e85812e6caca2c49a88d14657c979e612e379051332ac6a9034acb311f08113a19c2b95722e49c274990fe093594d92062141d46593e08527cd309f4140fe364f32064b8679565986c8559a61bc8188512a508519c613e6a822485946838ef244162818c721641c2084f0f22cc878498e222c2e8f31960af9e69a91729a14c3491905092ea287b0c720c3cc6586328e42c279164fc3789f19e4ec778651aa7b84b90a414c9)))))
(br 95
(k 9 34 0xd5036cd5275312ec2ec8d9572461aa0ee4f9aa28c8d0ba1ec3546d106988b18f349433d070f311c48d6507b9573cd430d522c1aa1c4275652ec7513724a8b86a8859468287f24c1352365cc4587f1924e9262684f92a13e4b8328499aa0590e49d12a5a85144683f28c3f85512e2d44583dc8d0aa4f82d06d1d42748785d0ce1fc938b536cafa1a0f66985d48591924a25491946236679570f643c7991712e1d43f83a8932d424cdb13541c699962ae1d46a89d1a64c8498679962ec3093d1aa2648d8d217602b93a4dc8d926ab87b13e22c55d0713d28c348950ce49cab01565196f49c2b99e1dc275170752642ed571455441464c4cf1644b8b519634c9ba0612e40c2643dc2e84e9452ec9b95b3123295d24c828b51161763d83d89f43c55cdb0db0f612c9a8670ba1843f92f34c3dc6989919e8d87ba16236558a32cc1bc819170ae55c3b94711720651cbb1276d42ad0b127127274a291b2cc2c93707b43c49c0752649324e5987f0ae4ac8b84ca162545bc7b10622cf70ab28a2349e93521e42c77867a6ec48a189941c22e329a60a1a6e559960b30f62ec878d324ecd9814342cc818392be0b4979171a632c5d84d0da1ec4689520a4b9b21e616328c6794b51c8d846cf32169b83daae11b28ccb0d21e63a87996a27233cb309c9e68b851a4e0cf3cc9706f0f61dc4fa1a1fc0b33cc9d07728ca39170ea2d41949703b946234268530ba55c658970fe45c3ab120ae4f94b24c2744d4b326442c27e989aa56c4b825a3627ab88990fe8288693f2f65bc4b91b29655c93a4a1466c88b0a59572ec3292529e50c9f9271754d45cd7b2a24e4b595b0fe22c868d912e22e5989ca6e2462089388b2d445c6d09315c6591b08d8d511b53487a6a24cb993929e48c0da5da7a2ae4e49524a13aa193f09d4dc5a8cb3ccf709e849946798bb11652c679272ac1b2678af9464bc4b9572de1dc9b87f1162cc33cb540d1f)
(br 93
(br 103
(k 8 25 0x3635411f40cab1de22e6c85912a27c2b45f1754ec428cb28e1064087715425c174950d52ac9386aa8e27cb50ad2cc1024b825c5527c1ec771aa2cc27d170ef2ac93a8a22e2064b8b324c26a2f22aa8a4e4928ad0b22ad070a2a620de6a90f07624c4c4651662b4255190ae5944ed2524e4e4f703888349c29655a0e51cb286a91924a4c45185740c428cb0ee10c7b8b31261892f4ec0e94303e08c40c7790b15a54c8307628c1e63b8be0eed18ab0328ee13c9f0978ee1b89890f15c1dd770989771e628c4f8d513c5b1030b2354a1a0e2066d8b7851a0e36ca791f22e4988b86609e5982fa4e276276798b30b250cb292720e7b93a11f1dc9789285951c4c43f95a15c1264ea0e0ae35832d4d0f61c42b8c925c1ac54cf713a2068385f0a2ae6364818855e44d531093354a311f1aa55807c930f61fcb3059a3249456931282354428d949d1b)
(br 119
(k 8 24 0x27c072388c90c91351544f8f6284568799460de4986d94514611a798ca0798721a9832e24f416917232b284d47b2545a93a10a3485d05644a8f64e8830ba2d45188b15a364499020770b64e8931b22245085d10a22c750649021c4971451fc3cc4b8db26212e5a8a346c27c3246515a8281343fab213e3b8a110234c3785b11613e3d8b512a20c1b6ac92e28c569c62b224c2728f89316a254409650d24b9255649c9052da5e4c79812ca20c959272b6464a094512a4ed1726226a28c2f9420fe83857d1f1421ec3490511636c5193e28a494b29351462044a88b364ab)
(k 9 31 0x5a8aca1a38c5e41b6a89072724ac9996543c1d4e315f246b18155073543cc41d8f4ec2629d94d20a25c869471513cd2f07728e2cc8686f05303ba1eac94708e494998e355c9d14212e2463cc4b97b20aaf82a9961c6b18a58ab8972ce2a2a394f2f652ca68cb57c4a88e13a8784ea6a4e411d3321a8f89e89d23ea193e09d27c32d5120e6484f49d09f5d49990d45c41c6d91f24c47c1e68f92e61c568831b224cb18a12ac22e79a1621e818238b30660ee4c49d1174bc208830d62844cc6da1a41c13e8b956174719a606b1c6175070ea3544e8ab21a4c45091f27a42c698f322c41c5a8ab46c4bc07727459a3e48c6d96503e23e2191714261c458c928e7990b20e214a990d23638c6c90349c08b3cc1bc1bc409e614c8c8271961b42b9461e64289724a3b85d0931d4a1917047c970ae79966254348cf86a9853545513a1c4a309d0b42e83247720447c9524a236ab88b0388ee468752560968b84d11f24c24cb30d232ca18f60de8582751f2ae46c328299aa42ca191709d24c2e8cb12a1a44f08688b8ee649420a28f64e9572164ec428cb12e13a50a9e1aa1bcb507711f254ce9472ca5049284d14b0ec718ceac6544495710d24644954522e0ee2544c51927aab835a860591dc4a8ae2624943494728a5049c92b22e50c42afa27a4d4a28ce902494a883b83d8710ea1949524e4949d0620775144d07759412a4d49286511f1c48b943332af98b0b62982551f5f44f4690752a24f41d89531e51c959c64657502f8ee8682755f0ae47cb30e327a448ac8850be3543aa0e09d194868aba4a4d45a8750774ec4c4d523e224930752849f11b2b4f7)))
(br 119
(k 6 19 0x2997925c204ad156174cf05b20c8788b0d51c64f96a1c66986989d0f62b43394226234c4193911a1ec458d53dca293d0e22646c8a3)
(br 89
(k 9 35 0x16b47c47d0b10d0f31dc52c9285aaca2643593e15c9c827cd35141a64fade1b25680ec7f46c27d1f09f28c0ee12c1322792679849a362b45a85504f3644093a1b2939533dc15c4f8d328447c24c3cc9f2362728f83b3dca79332a643c9792e05d34c87a7612b29e62c4f92654c4691f2be4cc5191b21e34ccb06594f13d47c3d8932ca0ce248570ba194ab9ee6484989ba8a8d9332e2a58673648c95f2820ea9c94d0aa7b88307f296b389f0f728c9791f0799462346489f27293849c7b93a4dc4f90528a28d0f0f70f724a4090a26e1264cc8f95d29e8d94d13e19ccb17d26e2146588342c26a6c92710a1ac4c91f146a98072b79652744089f0d6266658852163b846c989ee57cad92f24a464b38830ee49c879390ce69419cad13a5a8658921b21ee1b2939e61d49c89f09c881364418612743b8ae01d932105371261ac9c88321615c999674ec3dc3652727215c8f93b45ccf01ad251d4b19532b64f45688d16a2748591f11646c27d2719e5589781d525274535450ae55c9390510a1453649393b2324c4999572564084e49d14255c9594f10a22cb516f2344e4a312746c2ac4e8652ca2644094d2622143a95127a5bc3f87747c5150f0ba24e649370ab34d03042a1e49c5085712655cdb)
(k 9 36 0x12523e1244092b2624348d92327a4cc85996254196234e32861dc4289327c4dc1547b25c4d4ad1a519c15a4b91b0b41fd3707f3dc134771651943c88506910a4a96a2340e24d4ab2ca214a30ae1471840ce278658fe20c2d4970971dc19d1f20a40c42aa21b42690216a1a48909b8671023dc8d81f0b64b8f325e1e42f9630da5c4388951d40e4448851263dc3a85a9024f8559374f441cb89392ca2254533c27e24c9a8f329e3dca38558ca6786f0ee43483824a1c99e519b20ad15671a4e19e1565a85a9e6234ba9790f3514b18530ae4343b85a9ee41c8587f10649c4fa2e0891060d42c8f31ee4c45684990227ccf0c21263b86b0a649c9d03165aa6e2248f88d2463649c8819464f4a290d32c4e88343c1dc4e88392e6984f8ba02acb50821b5391e65c4a391b06a4c42c89f1063dc8299e1c48390f28a4f432c8394527a43c6b12a6a827cb51aa5080ad25c3387b106274559630fe40c40d3911b43c2e88513e594cf1a65a95709d13e93825c878ad26a49c5589d06a354b513e34cab8530d6998a12165148693d36c07133c4087b0de1071946b27a08e4e88311f41441c9321a284a31aa25c3a9171e66484f8d915645899))))))))))))
(br 97
(br 105
(br 119
(k 9 29 0x12307706155d1912b43ca582462649da1e2e49894b2664e94329a3cc959352aa13a929050ee9e88797e095a7a2e49d0ca2051704e9170e6578ea22e48cab1752ca8882790a16cb99650ce5248395715e50cb58a2a56878968999728b89192b22e9c89892d12b41d510a193a9282e5450854c5191192625155d1331b64785198e1cc558a2a769199926a24c8b88bae655c579490854b43a89d8a1a2e4e84d8b92d6bc88b95623c43c9695715698853c7349448d5d042972275191171569c89d98e9e8a381d52318e8c8f31564ec4ed55256ad84c4c290a21e9a93b2b28894e0a70ae14e95a1e24c8b92522231c398ab2965089d92515e4c49a92b12524c3b89a9314444d55b1575442a22bc9d1514ac8b87741c26a8895b2a222c839232e44d498a9612652c4c8952721e89e9562a2495050772668c892893574b112b2ce4e49d89e9392b25e4b1941292aa94320a56ca888c8a70ca1264e83aa0a2bca7a6625629d0710723c4153126a08f1ad1109d0ba4152509528419c889b627612a286aca7a25a6d8a1aae266838398812864cd4f08512a26c4584a25a12a8c8660d29a89da620d241d2b0820f329c4f1592c22e8429722568289ea221334b4a143c2bc499111022223b8ab12b41c508672c4bb)
(br 131
(br 177
(k 8 30 0x53a7220c4890507d4aca18514b14348c83790d25617d250b126414e27a7e14e5089fa6628e25691a1e07d2c4998589025b8a2821d2328e45d4f20a2449597610e3655328aa895d31a214a79492f2594539412b2151514bb2d65d48c925086a462c4a2ab660c5150f27e09d13c5b95d1222143b8492b2998358b10f65544e5511e44cc9195351c306ad92b12a464ae90f28c365052bc2c44e86910627e4b4a7176264a789520a2dd0b14314e216868b72324cc132929622568297212a5145553920a4fc54c91a1a28a2752522e0c28584c9532c2604b994d16e20ca490f28651d5d10b2e42729192522e81886a325f860cd9125414c7)
(k 9 27 0x2ecad95113212a5886510a60c6390d2ca49450c872a621a495331174fc4b50f21612a9a82ec8713528658a46206206439720b146cb08c72822e42287521a48c8c925216214a70538a0a3645d5521e828928911e4236a38872ca5f4ca96120a4349a97f21610e51c3e90d3162645895548c3a94327e27eb884ea1e2368c95336c53419543c2a96248d351330bb5e50505d90548d5b091a0a214b395355413559d1b27e54cb995b2565b4aa9612ca48cb8a8e25a48c82a8221c9995b2fa5dda7146414414af2fe504ab9532866543993f15617691a3207d2c4544db2be46491a1a266464a7923286434afa2e24638aa3a4a057903232a8993096a1eb7962414a48912ba5f84cd1b17e0ca1bcb0a4611e5d88102c8e62ecb114d5d44b5671424944949d117236495470bb1622750d3654514f0a32a656d6729a4d43e94315b4b4819772da5949590f2a22fc91a7210b0559224789d1333642ad174944a9511471768c892ab613a54cdb2d628e8188588cae24e53f10b22e86828d2d43c42c43d554d44654304b547077504bb2662ac4b5710873648b843af262c494750fa50c28a5da1a2665150514543c27487a6a11e14e4e8bb1564cd391391b243c5d8af146aa8204bb12a1769c89c8ea43c8691915f4d4b148d59))
(br 135
(k 9 33 0x27a07b2bc11e4393a1cc328851422048d85096e11e48d650b74cc11c9f13b55c26c5f2ec4c84e97215e3f90505ba46858c713d10e6c8671622221451472ed2d40c1e644451898ad6b388f4cc4b53914f55c28eb5a7e57c4c44c94f48c4f45842292a2c53b0bea8a594889392463646514727a4ed350f330a6643c8911422c4ba89d12a4ecb297d26a31d0b051a625249a93b18e4fca3a3629e3a8ab85da7a4ecb28d92e65250529c2aeb38b918e464a99230b21ac5b87b2363643e90b45c232438b10bb29c51a1a22e14e27691931514349113322843a860523222b08538791461ed4513222ca79632ae4643a96d4f4214a12f64ecb58c0aa24449aaca27a4b498a8e151464919655f427a5d898a8e2629996b5bc29c4c45dade5f4829b20ba2e4b104e93b4b491aa626a48caf8d931e414a991728e8d81e4a714627a478d9167284b58752366383a9330853646389f23245d0d50c2462c49d08f364859470ca11e82896a6a246a186ca3613d4143291b28e4d4b912d5245543997727e604ae9032da54c9196544454c919654e42c443a1a13648c8d87b45c4b440d452ba46d192fc2643a8530be46c4094911628c268b912223650845c851464e858ade53c4d81872ae42a7a69d4514559c5c8b3a621235150513d0ba5d89eada2a2a794e13a2365797e1176346916526288853843943262584aa97722e54c5ca7a4e53b04e94513d2dc3385d0d2414a717e2668693e2de584be95f272514b29670ce53cd396b2468184e93b0671d4429310ca46c46c9520a6c8cd842a5a19c21c1a4b92dc2556f0b722e4fcbf42d2b)
(k 9 32 0x14e27c4394b1065cc0b15545d0964ec42ace244a489d12a2041fca7ab253851d2512542c3d97e12b15546c42cb929c5f88116424a2f94212542c9f1394cc14e3cd672aa2aca5826d4f20442d3313316453ca12762aa498a2a569e8a39330b2284a5953126bc82fd3d48c3e8c745c45d110798752fc13d25a1ec63a2e81a9e5cc9d86f13e4ac59d330fa5448d88f4644f42850b56c29e9e95e05fa8a13d204a718e8b885ab241429c53c5f87d1164d451a165c91112b20a254308af2ee5b4c196f2f25449a9332328d95b24623cb710b272988db0b92622aca98af2b251455495a362149a93b2720aea161cc9c94d2925948b97e888a8a461d451d1912b26c28e5fa4a2844648b93922242c9a92516b4ac275671194c45083f10323c428a310b2dc408ab4f442c8b91110a4d49293b142364f326626263a7e12d42c2b285a7e4d48c95324625cae9311764e4a293b2365443cd3318e36c5795b4342923649596b28e5bca983495617e5c8539621bcf30f316c5088ba2224c45d0d20a4ec9a92d26256c479232a246d43))))
(br 108
(br 113
(k 9 28 0x15e24a52d1f0ea51c9c86b0418ea8684291b23c52d1108589921cc71451fc4342bd1b2ec2962c52726c2848b15624c2c49714746c9287911e2044da4e47c3f8b31561ac4293922225c7990b27421c51ca10c742c9f08d92523e22cb12161fc4b88513e31c9ca7e21a05da3e5b43da1a5890b564214959652824b4b69234f40af12e0ca4cb022144fa3e1a42886712650c3e96d2820b16553d2b2515051271252c4ac93d29c44413e222ab8349768f89325a0ee8d8a111b23ca096d13d5244153f0fa1d4af1063cc444a728a42c9503b8b19492bc4e94727249d1f0fa19c499430f22cca092d28a4c49591b10552c798a7216488174af05792a9c93f09522ca291b08a1942bc1952327e47d0518e0a148ca70a3a3ec181c92e28a6552708720ab28a084891f142968b190e1d57502893e4284ec9520421c1d48d92a4e90b10527656caf89707a2ee3488294e122429451029284b8aa8e65c4a388524e20c9c9321222ec4b4a108a1944088509129c4f95f1328685d86d0fa0fa22c8f93f2361592ec8f13224e4b92a16448caa9251d41d448c7d0b449c5d90d5b4494578812a22541752d1544948d87127e42cb694323e534b1a0a0ce539621762c44fd0512327c929592dd07)
(br 121
(k 9 31 0x8b8b71421544f96b0ea2148593b2061bcaa96705bc9752ca38a123613a514b12c616250ca708f56c45c539764ec45858a064cd251172ea88895a6a2b210a85a6225627ca3092a36828929112625644a89b1229f85d9270be1fc4e95111628c81823d170be4b49713355c4954f11725a28c4d88b1564f8495274ac4cc5b95b2064ac2dd4f4fc3796b12d444b193b26a4c53d05384a8a127429e4a9624156110a59411e4dade554a8858a5a12d2fa59c8f2ec5854913132c254999752ca8b896aa62b24b4b716746d0f0588518a727531032c95585030aa5944c87510a132b789125a29e2c45193546ca485985d54f2864ec3d8a727e51cb10d64f52513154c49d4508da4a53c4aa0a67827c28aae40c929332fa154810971a43f87508708ba5a4d4952444589e94226427d312ac5985d0311e4a790f10f2c49d92708f0ab11e85821cab444928ac96240c25c9996345c0814b51726a40c8892510a0a6214559030f64444b93a53ade2062be40c8f0ee5184f85453514e264a688190f1e4be83ca4a58c9f95712eb796b0fa2c50513b09d25c8893524a4c45187754c2c4938bb12a25c54c359464ec4f8a733c0f657c59c5189da0a3790329c4c8988fe22c0f8330fa26a5985b15624e29c5596209529c82a1e07f14223c45aea244938a32ce2149f9051dc53d4746c49456d1b11e26a4f49c97324a16c4b88111e4c8b88ca24aac8692dd1f)
(br 129
(k 9 27 0x8b8692764445648f2c61546796d28a2fca38a304eb2a32c5992328e5153112355445cab1055044c4bb15b14e45c8898e27e8d8598ab1d451c2469e93b43c5d911236938408c389d45cba8a30ea2ec8d955524594a28a6aaa52539127216102aa88da7e2749189714631c508509760a71412fca997f2443c93b27e2846388f12e4f5170be963316b2a721234fc8b99613a33c9f9629285f9312724f49d85fa2217ec78931111f491855aaa27229c98a1e13f2fd8b12721e4b84fd1b5145148d94251d2b04c4b78b3aa6aa86510253c32ca987d2deb1922284588558a712e5d8b193a1768b85d9312fa87854d6321e93898842855292494acaaa638a9a8e10b5bd2b0912c6154958c70de1f4428544a4afa4e8aca9e156a68638ea174a39274e42aa5f53117612c6388128e8da3e17e1464891f0929231d4a68a1132162a28651222146f49293f2a24aca309129c5b57d23e9c82c55943c58c812361464e45faaa256ba8204b12ec43ca29172544948f95931d07)
(k 9 31 0x4f8518ab10e4948f830a8e5f8850ae1cc4a8a110f2dc5747709f24aab9171314cc4945589110d47c4e86708728c445330bb4b455cc08851572ecc193b17e28d1b0bf16f2e6488b129e17e4188f16693847c9a8753164e847d4354c47cbf2fa32c8588fa2219429d1b053a365749c94b1761f44f82e88b10e25cb109719c3a95524e2153113d25a5b44297d2225bc4d93127227c538bf175274b29320414d42a89d9321a49891b4350f10f0bb494479272c24f4b68930fa8285955913d49cbf97134251c9c9112c6534be94125a194ad90529e17692885a3647c49a2e6782753124a16643887a962ec5591b09d28c8b86b20a56ca798e514494a095529c9c9330d243c458831252bc3e89729e1142447512d254255050911464142bc832ba4e492a8a14529c8532c5d8518b197e2549f1392dc4792701f4458e65bc938971622ec2dc61414868a309298e29c4f94d21a0f4c287909298e27c3b9530fa43451272428c082d2724347507521c2565185196249c3c90210246c950a32445149d89329a28c8f28449429c832e247ca190d25a43c9c93216f32c5793327e1468f8830cb43c514bf0a342c5b82045f9224f8bb11e49ca1ab20a293e518a113959cba8970ea4e8489450f250c54c828c797619d1b11b42c2448b12521458c5d8792d69388da2e0bf0e211c912643a88321e24e20a399452bc46c53ac224a2549393e31c494146929174ec8d85192a2b253828c735d449cbf08542c8793a09e1ac5f8ac94e1f422c650ea2bc5da1a28a54cba88b2a251c435171592c254d252de2728f84aa162a6be85da360fa1d44aaaa2a646d0f06f414b133d07))))
(br 99
(br 113
(k 9 29 0x1632725c43a91f564a39111661548d8bb08116e51cb69412764d4889272ca2893a23c193526d4248630690e41a84ea622163a84d882262168929353224b51b0755b442c55039544792b42bc7d07526a5049394528413a989512725b43a945264136568bb2da1f43388328a3bc9397228a8689189f15e2dc5c8bb07947c8da3212d29a27c8505a1a41c8a5911246216a190d1763029caca08547d1910b4c4495750c224a2a8859110c2aa849d0b4d451d450a493a47c3985693e24c5b95512e2bc274bb1064e4a782746509d2145ca2215e86ab20ad49c498af1d4554b297528a494ac8830ea7790e1722b22ec4190e4fc2e4aca164e43a843a1a4948391b1740a5aca57c1e85510e1bc10931214928214388a742c450ea56827d0b2e48c88312715a7789d85690e9184c47524a4c84e88f93f1de6c49195a20c5d9690c22e5351275b410e91a8a2c626a889272da5a4a294217247c8596d174565394f42f29a834a7a13ea28612fe2eca694913b564b18970bb1de5c89da821dea589294515b2eca5a3627a67891a620a22ec98827c4ca621a44fcb912e1742847515e2ec2aade27ac28598fa15e4984f8792961f4598af2ba5ac5d8935651f0b904ca3eb191b46505)
(br 119
(k 8 39 0x2ec8c8a727a13a1a450c8786110f614b911160450d4d0fa5049c8b2a3221e47d672141957501ac9d1568f9551320de29d4707a12c41867354354938fe272498968a5a76464a08ab0fe24ca7aa21762142ec9ca3e6793d2be22cb197d35e5e4c39572e654cb594b1462ac50949274a894d2824fcbd8732aa1f4a787f12633c5ca8a27a49c750ab27aad8498a7414444879512f2594a385595b2a69e9451464e4a594f1434b53513b2962aca78791722ecaa9350fe24ca98cf10f49ca29052a256c8ca6213d4652515f14521c4c8b6a9614eb384ec8310e47d1911917413253a2214e21c5b8a30a21cc9c9262ac15a9e94b1d423e4c94f2b249cb88ab27e23c6487110e26c45963296184a287d1728285395b2852314313b33d07)
(br 129
(k 9 39 0x98a9ea284b0de54cb594d22242caf847a2e1c41d47f05925c2b4b3ada15a274af4f4648539265d42da3a891a624449691b2846a8650aa1f43b853c859174f50513d296928b907903ca2e42c889192364945c94e678ab12d11e4e4bc8751925549884ea4a52c3b8ab56443cbb05c84289929d3d13d2bca598109b4643e8ba10f19e4ec91ace20a26c8c85528e2bc67a4e14e8d87d31617623cb987d272bf8932a652caf9460b651c1943789e8cf20a568590fa19c3f89308f2e46489915e16c4b8a153c2990e09b0ea55c9295b10f42ca70fe33c5c8ab27624c439532962968b95f1ac4f45050b14e4ec48d5b2ae07948d171314444154923613d49d250792464454f0888ad4f482a3224a2e84b50b21c648828cf13a5c86793d24c27633d0f0fa1fc3a9251263241024e94e554ad9315644eca5891a9ea89660378ad07d204cf246518930ba324494b912e2724c8a10ea8389389e92715943c56d4f214275630bb1466a87920a1464149394215905d5a4b932a604248792aa9289e9052644b42b56352c51c7d155246594a79053243244f5275342b45086b0ba324a49a93024143e89e93a3a851828c5b0632b657c6b156ac9250852ec3d85185a1843a85d2aa1044c94f09d2b62ec4c90e1769e8ad4e40f254453ade46c5784b0fa1955552d07924c5249d1a75d41e418ab20eaa68aaa8e24a4f5394c51f)
(br 131
(k 9 28 0x858348552b46781ac930fa49d3b2748588b12e13a24c810651161544795a1dcaa94612e1f44589a3063082bc358ab24a29c5d93a2b4459551aa1a44184a0bb274a28cf46c1a4751232162b44587b16e0f21450192ec85ab229cc1925274408b703255928a16c9d3064945b88118ca304e86f2a2324358cf0f2204a3154184b90ea1a48516523e0c609d2e42322e44093a28a3e42c3688f8f22a226a8595a15a5584988533c15485a4a554a30810721688f8971342e56d0eac889d89f2461dc3391b12542c9903e925274a29420cf28c5643494e1265d86b09a1843a8a10cc214858690e21dc3e9671162b2678a11263244185c976184a784d0ea2085384f95a2c65443599f32643c3d9552de23eb397b282276968ada4e5142b52528c33c64a3613a5d856a2e15b47c4ca4611f274a29421462e45d8c19421a43e8932aa2643aa1653c4f040842cb924c3b84595a518308d610447ca11aa1d434aea0538c222c4986513204a679192ea132929462e82841254114126475135236bc8a78c224aa485652559429cb91355442ec8d95d2824943887d0b924d192a61062e4cf0cf51505)
(k 8 24 0x13a598a311f29c5d8831725144d9363c90a444c096d0fa5648f89f05608c264a311626a5c8a291f13e28c8c90e1721f847cb91a426cbb50c26c1f49f1ac28c9e8b33025dcb696313627a939172ce28628d3105552c5b5192b41362b48c94514e518b346c8f4d50f2c61ac4d87709d302538671661468d96d28209d4d46a8878e698835a1a49447d5704fa7a8b8538770fe1a45595910e3a8a5ab603292d47c29d3121428d350850f41c96f08fa624ed4b12d5b452d2528209e8f28f92d2de1bcbb96d27652d572362961e5172b426a3595929a4f427c4788d90a5389904726c3f8519564342644e8a71562e44591b2cd2708f28610e4e89b0fe5cc3b8ab22e5da1601894b2ae5f44d9252361742a96b21427c791168594526a23e29c8d8ee2bc499530fa8294f)))))
(br 93
(br 119
(br 135
(k 8 28 0x5d4564a310736c28d190ea59c5884e9454c44b517172262a58179112922bc9c8ad1171ccb08c913a55c4ed9b09528a988b129629e9a8989692be1d4a794b46432498a4e09d52ca9af212d54c79ace08a2b4518115452145891126a4c42b48b50c4b44285d26a444829729e808aa2a5a2ce5788b9421834f53b12d41c4f54f13b26a53c5d50562c5149a90524e958af93b09d0af565174e41144889693a254d6a324c449c8394925610a9e9315858328e4c4bd94f30e63c9a9712be3ccb597f23262c2789f0be4ac3d87f10541c5b9160314644e8855f42149d9729983a8445272d612a2b5595bc5194b09d2c4214b91595c4828acabe2b2c584ea622bc458938952964ed470a715e4d4959775f411ea996e8f8254a716e2fa579452560ea428999672625549c9352862b851a0e0f61bc4d8a716e2049e8852e25241b64e88a3cc519ad2ca13a54cad0951745ca5a41551)
(br 131
(k 8 23 0xc79c60b14ed251271612548294f24a5c42e5491055053317d28249d4309395e2548b96f2ac49d2d0ac8b94157912a9c8853165e4ae94d17329ea28932fa24e968558d655449d432925055b1051272552b13328651afa38c4896d2b64ac5c96f2ba5e4a194d2925a4aa94126a4b451a8e1274ecad9430be2dc4789f256256a39b60c94ed5f2a232a24cbc9650ea524be9412be28a82858a4a10293892a8e28c15a969b60b2a785585fd454cd170e32e519)
(k 9 28 0x49c9d8af266b788529658c3b82452754c458559c68f81d962094254938a223e2b2a894110626c4597906923cad12612a9584a96e24eb0810d2714e5c86728a04eabe47833ace2cebc823ac62ce2d8589454c44c54f0910af2745c83590a5245e52d09110451c799332543ccbc94617233ca09532ac1d4a3b3a27a4cd310a336c2c42449d1020e64a8db38d2709da6236c1ad470a32dd2b14724c5f4b289ea0a0b649ce302da665249eaa609555c93a5a11649d4b12d4ac54c5898b4ec54c9d8e312257cac9a73165f56712609f2ba719312fa4ac9da8e0e65ba3e8c84f5632625b4488932825841dcb927654c959450ceaa82dd570ae4ec49898a4e29cb08672825144948f2840b48e29a9625b4162958511274b4bc88f1e624e15e9ca3e504951352e447ca316d5245051909513528d311192aa53ca49315642e56514b32a296b286909a6148505959921412c9526a23ed89392da564a7a7a256524aa92d2322f2ab96f2ca5649893d11e6da220a74b4bd8832be53c4895d26252ca39252b220a38cb09412ca10236c8513a4c4a48670ca1d4ba92549c29d3317559ca894550c2965148ca4e2aa4655317550449ca29e624e3289e8620ba338488a79470912f29e92a0ca168a98ba122568a129212a8f8b94b427a228968ba5344b5632fa998a993d286214b08ad1752747509d2fa554a2853ac61d433a7213951458c9109d1d4568a159427cb293d1362b41ac9d0888d65589eabe29d2b05589d19e1dcbe96110a2dc538a11aca28ad4942ac9e9552722668f8852be5246492515a27620c9129e58c2552b06b1645095e276154338aa95e50c958a10a1aae8f85153d4cc2551104513a6b4a685d0ea9c82bcab104514b92c41422453327620ca99752c24942192b0ae58c4ecac842ac6244731592ac58cb941517)))
(br 103
(br 131
(k 9 28 0x578a19272744286a857881a3e1a42751905527d2d0ea28c95145504276a2a6a2b29c808e4ea8a1042e85791f2443ba6610f08e96ade0d54cc2753510216c2e94130658c429391465bd8b1592b4354a29472f256cae8a3aca5c5192d6302a082d0821a42e94d4cc9aafa12ab084185515e27d1702bc950d213a288715644ec9382d106134328754d41cc8115125a1ac9d95a07e4e4b786750c275172ac28696848a325c8ac88727662ca89632c253caa94315927653d1f42c2744190b26645c198411161dc5789315617435a1a13b2b623c4190b25a5941f8af2742050308a2142044d0662c23a8690a3634208438ba10e35a4a0aa09c9286d0ea6bc254390961742748103f2ae478a793542c4b4aa90f13345c869192cacc857b0615eb683b90e0da06723c9d10e2e44582708f17440a0628a51826a86588558af13a15a3b89109e11c53d4704760c2e8189462142550f1268d851893048ab2558850911062b4af09527c5c89a8ba2c505)
(k 9 33 0x479652b22e49d8d513627c4cc7723cb586f29624c26c8190e8c8410ba2c25f440d452be5246a8af05f15a96a624e49a8b3885a4e2bcb595728e104498588ba25d252aa2622fa5bc95232354aa81bc8f42d1109316b49c4b95724a51d1b04b12552c2d91b45c444989061e651c8d89722e86a9e43c828a30d611915a5543a8832964d9472724d449d3310a28c3595f2ae0492744a8b109126c26c8509b14c136418d2878a3aa224e92887a0a19c26c4ea2e13313e2c51913d51c49c9d2a24785884e90a4450d10f22e8d89350c26ac583553d26a524c59391dc55c5326264c51855ad627aa98819220eead82988e20a8d81f0a9ab227c9c8812e60da9e9632224d4b5a4e10e9d84395e0254ab55c578ee2745689327656c8d89f1462784a8a308e9988da9650c2b4b39031461aa2f90d0a646c4ea1e09d15a2c4579632d681847043a062f98b1535f455c530af1dc4f85ca8652c8d90d51c0812c42723b8e213c6a8a313914c5c96512621c82a064b811ca306b21c2795706512d3549f0a313e4a84f92e12a25cb10b122c49c51a361628685885f12e4e9e615940ca38b120a4e45783bac656ca193b2968b86a88f15325c1bc3595624c9882f94615aa788b05f2bc5644a91709e1cc9d21a10e878aba3652c1ad4314721e54c4b96712645d3b1ed1f))
(br 113
(br 83
(k 7 23 0x4789d13e23cdb0be9681a52325412c1a9632b45450505f11e8d836d2d08f46ca124e839311232be1644d4a128e19c478ad1bc36c7f04a9224948d8a11594149883a8ad12a274db2bc0c24a8a120a434b705092a4148d90d29e27d33098a1a21a9691910e5645688f2824e4b9ace1aa5945588f1232551105d3069588390523659cb908f3cc23d3d)
(k 9 28 0xb192220a1dc55c1722249cb585950514c47d2b10527c3395e1425b855c869692724b4938b72968fa4a122434ab08fa22a788292e26c47c3a8972da2b4a289b2c42dc1d4b120a1a43287b0b120c3887f12725a4889a8c25444d94b46c0971dd1f15a46c389e613e2144f4ad24a354328750fe2ac4890225636c9c8ab0d62444351f2963cc9e93a2e40b11549184113e4f49d80f4af12e0c824aa249c25d1b0554b42bc9d8050f652d3947cd488dada2a2a189128a4a84cc274438970ca0d69993e10e0e64aa5a4ac61c2994309f4cd3b1474c412a48a4e1ec27cb747c12a8f8b72c449c5889d08e2c682a3604f92d2a622c9520a46ca392747c589e61252bc8317226d1904e8af0c20b6bd84b29e2ae9a93925456899ade56cad32a2ce4a94330e57459d512822b28c84aa8a4cc2583b8c2918438afa3e5044b49f272b1823e5792a2e84794209f4ed8314f09156455a1a1352543a84d04a95e2ac9d0af19c2bc330af104534a10ab2041d45d49c59c2bd2d46c13a1c81a877134274752c692823e9d89dad660c9528e2148692514246c970210915649a88524a5c85096e028a8a47847b2a13a3d8a296e12eac97f2c653c31ea18bba6648c8d85f2c605a5ba3e1252dc4102384aa3e3b90e0ee5c8114750c419c2f89a84b8ea2b51f0ba2dc4d0ab23625d6d0a160c28a5652307209c4d48713a11e338b70752842e98308f0cc2844a90614548c2388313c0e44392e5796227610e4eca188b10a2445695148c5ad6323e49421455d2515a4cd590912e50509684b4a11849d9510ce5b4ac81aa0a494a0a4651c4ed7f09613eb48508ee13a28250a1a2465644f96e24a4b886ac61621d442a32167286654b096d0d25dd8f2a22dc25aa3a9e4949a97f1455e45696f2c68d92736d07))
(br 87
(k 9 30 0x6a8394514e43c91891a7a12c8894126a11ea98b709c93d30621c9d98f2c2524a294122223c6d92340d2710f24eaf85456711eab829c6aa7a504a696f2d64948d847a3e2464e49a9312ca5048894d2ae5acb196f24a4348d9b623e83805a764ad4f087a9e58c9394523614c83853c53a7a91a2e13d2764954f2560d628a0ea21c1d89eaea4c449a9e4793b0a75ac0ad2b15314c4ac6710f41c43c275070551d4b10b13468d8a78d536d031734354707b14e1568f8750952744996f0a1594838568db54423cb12ae19c5b8be2be27a8786da761cc5581c9570f6588b726a53449d1f14f20e1d89ea2e43423ca396722ea9851d031035fd2b09ea068891b4cc2a64b51f2225049a891a8a57c5b8a3a4e20e8b86a91716d48ca29610be9e85715655c14c8388fa362844fac615141d3b14f20e9983553d2ae1348510712a36cb085b0de5688194e1cc868ee0d50b112a0f623d5f0beb464383bac60eeb590747c23d3327609112a8f8ab2225e48c96d2824c4a98b149c23c4a89d45c55561139122a289689eaa65ec8c955222494588392da23e9c98328a50499931276c581aa4888712a8f90a0720e2838692224943387b0b236c648be8182750f22e514838d529c5688f92727217347d3d25a4650335454d8308f5445cc6da6620698847c9891ebe93511f494b58879270ee55c5ba462a68b81dade316b08b98478ee11cbf9833265ec1d91116e55c8c9612d654da312d24e5bc0b24e9aa8382149d1aa5388190f2e69d88c95aa787321aac82540ea5883a8e24948f15a244244d51262140cea78850e24e84294e11e53c2e9392224c42b893122494538d521c6d89195f2a24e4c59552ce9e8afa561b621c6f40c3990d0b62ad5b1330a9a065ad3d2624eca093508f49423d230be284569450ce2dcab91708788fa2e3248f29c3991b20e82883)
(br 121
(br 143
(k 9 29 0x5bc388810da214459532369386506653d27c5081f2fa22ca991b254075244cc9390c246c952ca5443919221e0e4b904792a13e4b93a0d62547f0952b420887848aa21fc568850c25942ad3d03e13e1891b13a5182749713c1724784b9462b4d787f2aea3806527c8f2ce51cb192254c569992ae2926a90d0be286368c917225c0f88b08f2062149d08256c8715727a27a9993928e284a78ad45c25c2983924e21c928772c41021624ab324e44289f21a2849e88daae5b88b887102134428ad11612ea38a9a062848d95b2e616c5586f0be28cb19570ee3d86a9170ab5bc9aab21c94727240c3d92a0863689705a114c881dc9e9aa2e84b8b72144f4558a49aa4d44b90207f4f4c910b2852d03790e5c89aafa17286831821ac640ca316f087435671350a308a2186512d2b41b57509132481aa21d41ac1b43789a1ec4782303e0cc0a97321e4ccaf848946254888299420ca428972742741eca30d22842447713e27a478470912ac10a1d42684708a28c5586924a4d43086d4f47f0c412e08e11ace2ce28da30535bc13851a062061d99f46c09f2ac4c4d523650c569222e4348a124e25c43895414a7)
(k 9 41 0x5d4b398515c8589f2a65249a88b236479172de13e999550b2174509652a21bc284a48a4aea09123c9b116514988d51722b4a8a7a1363fa1e10ea5824e2e8ad13a0ae09c3884f2542749f0f611e8884386e13e3794b03159c285170fe8797750c285252ae27a3384094513e0a123c339632625153d2a25b84884884f953254b093509b4c44ccb729659ca8a1e1cc6a85ba362e45588e2764440baa79311424449a86504d35455a5a59c2b20955153d4b443c9d46421e4f49d42c23c8796e1562de96a2e21692831117232b188b8ce21651d1b29c11e12a9695709526a55cb289d192134a7172284188478aa22c4c55108216f2a6968ba262b391b53ca58be19528a5f45b8872ce2b42c8630e61b4409652aa1d49d85f09a16c4c4a111950caba1e58821d2d2224cc508b729686849d0328c19c878b72aa17ca4893a7a82845d430ab9111425949d83d88f2ce54c4b49f26a9e8baa9610a1bc8b08b2c54343c23c53aa221e8285650f40c4b481a4a2864b4a89532064456f11922e2c50d1272dc6b13d13d29ca5847a2e54477014e4450f23c0d88120646c9507512a4d96524a22e3f90512543443853aa221e518878de17c3b89f16e4b85642554533654c8d8b14b48191124a284869572c630aa59870b621d5b))
(br 161
(k 5 15 0x96a8e48d5116951cac90b23c51d6312d0964f886a7221a9584389f12616cb196f28c93a0e4443787f)
(br 129
(br 131
(k 8 19 0x14e21e1ac6a8ab23656c3551f4b447d271190bea08a124a9395f28e524a291b34e5ec9593b04ea3e2e54f0b226692851a8223e5384a9424b84ec9514e49ca78910a7514214a12aa9c851447ca711f2e4aa8a11aa2ad2d08719c51d2b23629a56d270954cd6f0a36349992a2142ad2515947caa9490931021754d0b15e40ba5945898356cba90e2ce4e4ba8c2514ac8b91aa4e52d12e5344e51f05392a21d170b25754707712328c93a822743090e24c348810932544882894212a4ec338812ca58892a8225c4b43f29a6d851d611d456cb89253061d49d89732228e8f8ab46c53ca28b902d28c43cb111b2ac4b54113b4cc428499aa52451d1f29a1d5510589454b42ad3328259425a1d90e28c53ca29412bec58a7a4a14f15628d8b4ec47c530ab0c45146b12d0a746cdb4648f)
(k 9 30 0x55d3d216376918a3b065cc4d85192e18cbb85c4db5b436d3b11f4cc23e47a4e58427a8f9392fa584aa8b952423d1109e8a7a5a28cbe83aa664793b1362e51908f2465c54517114c359050a792315b2468f97d21c9988f8ea5042754d047a7a1d49cada18329a9e9392324952720a11e266b795624a9d89385cade36cbeac629e33892ac212d24eb393b14248cad94d2824e48296324aa294e0a112a5593b08626cb09451dc12a8f9710ea414a093b2468d848c21c204918650ea4a92529c8f14f5d43185b15624611e878d624c16f1aa42ca98874b50f1fc2b6aca3e1dc53c5384793a5949292e04525ccb82b24624c5687b2b61acb130e15666d6311f14c10a2c44b92353c5393611e21c6715b4148da2e18318329c750ba5f423c5f5590878baa8ec194e27a5052325443d7109523ea693b09691121653495232c588fab64e443d452a614e5c815960d4f23e4ec488b910a1ac5197b43c9c9232b6328338ee24655891a4a24e2468fa0a16743c9b11f46d3115934623e12e4ea7aac94726648c2f8488ae5b49d94520a17910e478438972da4ec9d4648b823ec591e2384f48f55c102479420d651ca29330f63fa1e5ac21ca312714c54c7724a58c3391b2b6af89d85c84eade13a4b4b2a1e27aa28b7ac623e8d94e19c47d4720a2c4288d512657d2b))
(k 9 27 0x4186aa5a54488a9e5949189e95a28c23cb714b15148d7903b5bc8d85893151c10e47a162225fc8ca660ad4f45889d262ac8588fe12d4c4459512324f89d88f142868508a627a9384f9511ad0f02151b10e2be96a164eca291929c0de50a4a56c27c3384f94e2ce4a86929224c10a48aaa13a4b8b124a2b421aa79672be8d88d89313e5084a8a110e2b4b708da1e24a8c95f60c53cb192313e21cb28a7aaebc817c53a46504bf89312e5a56f085051a1e2b48d85f4b4b78a1126958968868be2d2a796f1235650b179106ad850428c871354ed2329a28e8c830ada2723a9051450c9284b694d1624650d051a46ac865d230fc4649312d28a2442155926aa88afa4a29e8591e49d07023ca120a5343393514f11e246af94d4b4499192920d69d82c52315aab850895584434479aa25c93a0e444a9857c25d4f4b48294124e11e29d1914549462d0d15114cbf85390621ab7893a161fc37a362369893d2964cc77))))))))
(br 87
(br 113
(br 119
(k 8 22 0x49c5588f8b626a4ac8316f4f45055d10a1b66144a9652b25ad230870ea33a5e451cdb2ea59d2715947c1ac5593a23e4f8730db4ac0fa3a92b2c51912b15a24620c872be4fc319331324944ad1f2dc24a9594f10661c23c4893348c4ac919162ac15c4f0774ec2dd6713364c2145688324a47c458ab276438919332ce33812d2327e4ec8c82b2ae5342d94e8283e86b2b435891a72b383b15b5542ce9da6a0d61e8851510ac2ce9186b62c1ad9f0960d65889391615949d7513b13b2c52512560c0d6929234142142b53b13a56ca38b126ab5845b0e24e244ae9192ad07)
(br 158
(k 6 20 0x8f5acab9191712c6ae85908551c4146915925c55d4f048a0a9889db061cc48d1107933212c2c8752766945896928eaa85b873222568ab93b16e9589da4e8f8959234e4b6945)
(br 131
(k 9 26 0x8f8952464644cc9a9394ecb28558952c6938b1af2b384e449c6b2544993a0950ea2b44894719548c4784b59c5594f56c4648f88fa76b584ec9a9470561ac6596b59c49d1f1e41d48b24a12a11f244d50791392449d0752141d4ad0d50541c4450ad1a44e48ca8209d4e43a9790752b456d1949c354568690872145909c94510a4e82a8ea5e4512b43596f19e4cc4583d32a5345587512a68447d51095104bc8692aa9a83544eac68688686b12210e5549996115a3aa4a2324b43556524a0944b44d2f21cc428baac8a688319e1223aa362361d42b45b2640ea49c9290654cc392313f5bca38ab15912619c938b725c61c32d831562aa4955b0b3a4ea98aa8ce4ccb689293b23e9184ab322ce594b194d26aa286594e9c893947464b109a979554b193f2a62aaa689aaa2634b29492e214f1d44394928254c4fc4d2c64ec1bd9d1a12ad2511b20c2649292e122a28aa93528428a419352c41d41a4ad21431a214910e648c58a322ba4cca083ea6a20c2e87310a2665083ba7e0ea4a8ad27d05)
(k 9 24 0x2564baa64d43b93f2ca5a44c55104f0af90aabac68284b87725425c508ad262ae85dcc195315a8292b4ec96947037a6a88888a4e8f945059aaa08555c4ec4897f25c2584ba228f89589749c254b70b119c14e8295a24e2ea8f919196a38968969272c69596d2625142e8912924fc51d1920ab383e91933a214a089115a4c451d7920c91a3626229a2752b28a2c4bc9332b65944a83330a25648d4724a6d89a96324e5c4a095d2a656c9994730a634428d52ca524b6a7228e28e24628ebc9252ca4ccad95336c51d8311e2ad2723e1471f5390452464948311f13a3589f43423258c55d3513a15a4a9252ba60c9693916343459d110918ea5889d91e15a5b88890d49d1f2b636c47cb19192dea394521c21c2b5572623a93f0fa5e4a695124e0e49694726a4e48885593a8f8b71b624e4e4b19552da29cab8b724a33c2a8792665885892a56c55c4ea9214726235491879075254355050b28f8b124a514418b72da29ca086746559))))
(br 119
(k 9 30 0x27a4a8910c90ea24e087325174f44f49913d0a64f89185613d26220c4f1ec1271e4518bf1cc4a86b43cc089e8c92141ec5bd3b0fa4c49314d24a45c9ea7214509e99a6a1312ce5fcb7a7641d4727411e8391741445c4b091a0e1074cc4cd0f274b7aa206b49c9e84b2a25bc8287b07a1224f4852bab58bf91613127443c9c9271225a53d302574b7951292554ad9252326d86d92722e3f88793d1b6464aa9051062fc91a5612a1174ec28d332564649d0955542753515141446469cb3a46276938b194f28a69c43a2e5e4a889eab61194ec5193124e4ad4703d1ec45c24505284d509ca464f43551914713343d2706b56c53d7d2de5756b09d4942664e84290535458d2b0a149c5d44941c48c1d47b20a49c9d15a244ce95524a4fcb397b13d4ccac95b2624643547533e9d843d3d20aa8849d3d2a21585092a2fec59071230f6258a323c46448d3d24a5845689d2b60aca392d2ae4e4b188ca4e6d94e09529c2da9e8553421a4c095b07a1ccbc87d2ba49c3f9aa27a9a89eaaa0711325349393a4c58d13d595111470aaab613aa289526a4c48c90548c4190f09396941c2d94f2a65bc13d3d22257ca893120a46487a7618549c8b13b5ac0a24ec3b8a72329192736c272a894727a4c4889194ac44448d0f574b108b8992622768ca7a4443487d142244839560e60c913a9d9512622456f28e5f44f95707315148d2b066232b588b04e8e655824c9693315a2748bade58c5195711651c274a8a562781ec2c8b714e5895713b23c9e9312669c8b193143c43c4443a88514627c9d27a41456ca493d1fc23d3314e0cca3a4e14e49c43d810d22ac27a4ea2e13a888518fa3028288884e94743c919052f213a508539231d4a988cab62b6268ab4c40ea4a89124c18cab82b16e23c3988708f0e611e4e8934ec3d95b56456c7f3551f)
(br 109
(k 8 28 0x53a7a23c569552368188da8e4e49a95727628e959112e64142fc6d17e2c4359632ba214568734f44f439a56162cb94912b24653c9d94749c21c5308f17c4ac2a64e9034f42f94729e3f91907f28e8da1e13128a8794913e21c5692b12225c429531aa1cccb1274942a614e8da8e28e9196f1aa4942a885142594438914342629194756c0ce8788891e2e6a392327e276659252ae56d3310d0763b825c8f2dc4ac4c49389f2b21dca094d2ae9993b0ae24e3595512753c4acbf087a6691893a1a5bc1ed5110e414929192b659893)
(br 129
(br 103
(k 8 26 0x4b84e88fa36164a707757c57cb30a761cc5859afe166b388fa1e13ab98a28b32e625c588774940ee414aca3e258438d62725654d49c59a3e24d6b232514cd98b22245c4b94123653c9f9330be5ec2cc9d2766a88d8b322c244ab08c8a29172326a92a2ac3b93113f46c3d84b91629c518870b219c10e29d1f29e27a8b93123246c9114744425a43d1f28a4e42c8510f222ca08a71464140f8572621cc8524a26254cad32c28c32c4588c8ea4a81747924424c9905513a5bcb09625048b925022a721163a9560de274ad0ad46d07)
(k 9 27 0x41cb091114543c1bc9513a18c648a287228a2394e358166538d61584c56153c12a99aa608a5f45510727248c648b30de6a85184e84ea1e9e89115a13aa39312aa54c3b84f49d23c7b095073214cb09d91e2b5050cb043a4649c564238cb12e21e3d86f29cb59694f4a890723220ea98ea04f20e3d89610543cad8a29963f88b156123274aa95b2be60cb39511965f4b794f15641c29d4720a95829e9e96b43c21ea293f13d45cb798548c5944aa3224695899a2225682895895a0e938a28ac93d23c8889e91720e5acb695b2549592751c49c2ac65923254829534c412a3987b09a1644c47529cb104b41c9188513232c5993d2be41434a6645ca08285172444f4ad0fe58c4f52b1334fcaa86f262928998471622de92835afe4149e94f27e22c378d52564c493053d072eaa392746c4c495895a1e4444f55329a5044f50529232454d0712b4644ad2510f45c29c6a9170ba53c6590f1164ac910649624991b2aa5f810e43ccb2d64ccd508762c3557d2de3248b8ad14622c5589c962087354930ab4ac16b12a6a8fe938968648fe162a388514627e82a360fe19258882a369282ac7f24e2c424d4710a254508ad0cb43c8d91e15b1ecba92524e24eb59470b22b41ed3d1225644793322e24c5596320e1cc9198b354254ad13d1d449c838ab4946447b1ac49cb1a1e0a3a4e6aa560ab4e495afa25a4f48396b53c5243554d46c2a6939bd1475649e8914649d02455929eb788287524a8d93929c48c9587b0a732c32d5311625c274ab0b11dc2ad7517d2a66b4d38ad2ea8d88292b49c275474c51f))
(k 8 30 0x15b06f272a984f28a1ec4390d0952725587907929c544a30955bcb113e25c0d43a92212a6a88faba1462548511f2b42442fd391aa2b44295351c29c3593125c4887b0ba1acae8670f229cb194910a2c4a299623e4e95722e21c274b308f8489314cc8b9aa2cc9c9a54f45156109da3e28c47cb111645c59a362cea983551f49c3e9561bc418472f21acaa83dad2266ae85cd3355cb097b13915b59c8f9a73325e5270abacea296f28e23e878929355044ecb797b27249d2d0999566589d92709513a264b0a1e5bca09aa1731cc558d545c2ce8784ed0f49cbc9512b651caea3210e08a1d45143d8a725a9a96210e2a95d2de21434a1a3262aa588933360deb784aa9e5142b52710a8da0e15921e47ca791915a49d3314149447d310d62cd0533c2c44a90d105214569472ba46d230339964e47f)))))
(br 78
(br 119
(k 9 30 0x4947911f2545f8871562c49d8b391f0fe1aa23d2d28e26c29c6710a2e4b694f4f421c29c16c9da4e494494ab4b42e48b1332544b4ad17e28c9188f09ea8a2e4594a31922b4850919c69f829c85246958b107f5acb98ad49ca99812be1eca89490814cc9589590a2b2a589ea2e146a385899213128d2305190e49c6491617222d3b0a68e69fa3e8c89192711f4f45f94b4e44cc564a31625bc9c9262964cca126a029d39292b19612da4649692b1949e82d0aa65451d3102c86d90e519aa14611d6708b55c47c5709c9235946a90a1aa3389194753c4ad3b0a30b94fca79314d429ca99310a18552ea8f8f328c5089513116cb6961106146678ba96f1cc1fc4d4a32e45846a9160b2a3e565912c2464989432c433c6709a92abc89588b53c47cb390a15b2eab7b2a0db05161d6511e284ca85507d254358791624c4524851aa71a4e1622e5174441165686d942254558a70e350c58d1912627ca88398954cc464a3133286514a896314617229d3b2be2ad2317e14215a919623244cd2b09308b48d4709545d0704d8f32762544ec7b13128c49c8b0a152c4b507145464a48b290a36d470e60855c41389892a584a994b09a8b64882d8aa136c387f04aa764f831a8a22c114b90a72fc52ca32922222b45f8850d64ecdb09aa225889d9452a6525194f4222989a513d2e422c5516352c4f56514565c2c57312253cd49912da4e48c94933a62c3e8a14ac14228c9d80790a26ca70aa36c2f87d0a327ca988b8fe14eac85087e52c1fcad0a727628a4c4792961f45089a25a5c8514a12c5330312be3cc9992310a5642b25c53b12a4ac4294e14e508b5aae07f3556712b54c48ca3a9610e5ac9d8f61272443f8a32562dea595a10e52cab8a32c40fe9a97212a4e48b47d0f)
(br 103
(br 129
(k 8 21 0x1ec4a87923c49ca32da16c8789728a5644444c48c8f628a8789887512285847a2e16421d251250f68f85143a90e2645b14f2b68d94e22228e28e56a3ea58478e22b223c7d0950de2b4a2805a8e444b101194e5584794503929c299112e4a71025acb18ada4e164a090b222194498850b11d45d53123616252c8b89347c4e52505524a568b29225988f8329e623e9c8a2a621d452488a4e21647d2522e16612c28c6f24447cb18a722e55829c6f24e1d488a360ea4997e0914ecb58930ea47c53cad11628e8d9172fe2ac43d27147504b184791723e9c85596b2c62048d94521ec5823cb12fa5ac4096310e29c5ca4a24e23e9c8b114c56c55887a3e46c2c9192fd07)
(k 9 30 0x1564a82d86f26a23249946276bf8a29350ea2151b106122a3867085172458568832c422ccd96712a2c43396f28e1ec870a389358cbf08b27243a4e13e1d83f12a838ad1165bc588974ec4188389a2f2bd89ca624f4b38518438a341c9f863096254b394e3168883d83d91f4ecb30a726c49d4b17e09895a1365390a27c5f88b26a46413e5f8a747c5c8339272cc41c9a89b2c455c9387625a28a9e91921a47c938539aa12c26cbf11122c4ecb11343544288ca22222518270888b31629d8850968f87f1160ea5f8a2a9618a861454b429d1f1aa28c4a8b320e29642a36878a3859a5a41c9f89307d4445c8ab12e56c8d90d1072c4a791f24a2fd1711f0794b45189517115952cb792724447cbe93e2fe408378c21021724942a8752b45fd312145fd0d08da3e4c493a2216613c30a6a264408710fa5bc8b94f16c3390717e0a62fc4d28626ca582f91607321c5887920c41d330831363f89a8911065944085113219419c4504d1544f0a318427c1648f95a4285252526a8d8519aa14e4c4950a710a22c5589517e3aac612729c4f49396615a4a89387e28c14c5b14b17c2149b1172c65f8b99275bd0f42c4ec1e483815a9a9622284c8ca1546a94558c4288f8852321fc751260ad1cc9505b24446d7107f5fc24e83a7220e45815a23d0b49c9c8952fe5c442ca70fe47c8c89321c42c9f05c88522d4702d9624b9c60b611b24a2da9e51c4b8598b2232a18b914e26250c4393f28e4cc8d9392968788f11959c1e48d8ac93143c8510b25416c43c8743456ca3053a365f8378d52fa544a998b2324cc5f44b14624e564c5a7649461d35127146c0887a8e25c43c7b0a74e42c451a1a146ad8bf03f1272c44a88546d1f0caa622ca86898a3e14e2151b0aa4f45c82d2720328723087112a1e40e47d0792645688127a0b25ca6a08719519444f3))
(br 121
(k 9 30 0x2561c95f04e4949592d2c65597e12e49d112b612c27d0b0f68f85f91e4ec4f48b10a43449ca30888ae8d86715910b584a18cca3210a4c4439c6286b78428be93940c558d526625c9d82059949c40c5cade8f8928b926a4442d0b95b447c5f5032725bc3a8e31aa4ec9105f90310a4949d8ab12e8f9332da2ccbda360de2fc43a1a04b214a68ab1034b4a794119246d4529c13642c3d92b0631ac438bf29c8d9531752368185397259c9c88b21a103262444a9a3e434b791b2f64cca3162a394b06b0959564c4a292521a46c444b128e27c40ca308f89a4b97e12e21c3f10323c445272be2724193b1c64cc42a7e2161326dd0306746c1b8a302e50b564868bf2724449d8a306e53c2f88529619c9f0bf2cc21c9b08da3e3682f8bf23626ca892e68415d3310638c5b0418d61e41fc42842a224f88f0ac9664b89690e266b182f8b625a5889993d2164ad1f11153c47c8588f1369f853a362161fc56cb1a3e52d0315916524a42c9691912a819451aa11e6489713212ea392b11146cbf45c1671463788710a4e453d03098a164e488a7a10e23d6d26623e0f88306e2624b89e85e23e1f8ab8be43424517093a7a3394e1545894b0fa4fca10988bfa665388b21646c5652d07e52c21cb91430ea589390b14349a8588b628e42ca110d2e65185193e09651c8c97e2622fca19472d22d2ac85c90a5b41687d25a2c42a93944426a9891910b1acb30254a70aaac8912622e42049d88f296a283a99214e4c4a18fe12a40c2d8539362849705b27c3265396722e5bc3d9390b622ca590312e6a8214a2ab24c4ba8359aa5985152d2fc155111314d53d06b01c8914ec888a1206538710912b42d82f88f22259823d3b1542584394713129c21d6f0a753c2a84296f27c59a161ec4e4939161f44b84084b92a42cb110b28e25c2d97e08529c4c49746c4d4b947d0f)
(br 113
(k 8 25 0x10e09eb194307e4e414523cb69592c45c92503991e8f8851222ac1324294715a5396315a4291f28208c5087d2da15a5c89128a2ac4b88f28e43a0e10e4f441c974645fd2b097444a584b90708b21c47cb914e4f83783a8ad07329c5ca0e14e9f91123e52c1fa3616246c6d8a12562cc478ad27a2548592329622c9308b12e464a291b2664fcb184286a89115a46c8c8ab1329393312e538b12965c42f8b61b629a8882990e16c2b47312e23e5c94b2e223c9c8b31262ac7f)
(br 129
(k 9 28 0xb2a723244286512a22e42a729387f29e4fc4a9192c62b53d1594448d90b0b7a7a5148da920ad244c2a3e23e988a391f5d46485d4954ac5c83f8852362041229392a5149182d28c1d48d94136ca70429592625144a88f92223247c7507b2ac444c929c262539362c48708f11f24e4641d5595d4b296d0b695a969390ad61436d4911f28435893946146428a5a8a28a2de49d950e25643585648f28aa98672da244518852c29e8478a612e5c83d8b11592fa1bc972622148591f0d659825c5c83d962a793b14f2ea4647507542c4a8a31224d84aa5625616729e91850a764c44ec951596142cc6f21631eba9114f422299afa26253d4713327651ca7a321190ea4e56b10e2de95a3e27612e429592e4a743c07b1322048f9668792b1566a821c5251f09109158d3d28a3165f53927e13d47c51a6627a9594e52c6d86496292847c519172be11e87ab21925c8564a31232ca9696b2364ad4715623e568a10ab0910ce5345091b23d6708515411e3589929e12c4593f0f62ac8d87114249c9992b2c42a25644594923e60c8f14e5bc7516515a1623aaea08a5f44ec5692b4e44887525421c2e487a3eca8d50aca662469ca4a2ce1d44a82c53b236479791452842c4871921f42f89585f2ac564a725c2364e49f9492ca56c91a5a494939b62b251d4141c4c42ac49d391391568b84da1e2e53d0de27a9591b13941c41c9cab60974e49591b31e48c8b88720e14c9888f12b2c44e50f1252e51f12511f4e49886aa1e20ea29415f44f43a8598911622551f24c47c5ac95a4e5183a8a312319c3794e043a469e9b62568883e867159494ba911282514c913d087a7a6a832a564c48d89591f49424492a2e25645ca793f324355110a70d52449542cbf)
(k 8 28 0x1fd0f10b25656c8696f28a5390f13214c3795b2a65149195f24a1448d97e50d2710b142ab9510ea09b2c418d1129a1d49394324a4b8236284ada5a9390f0e21443a87b15a28d470b14ec51cac91124a4349190b2140fe2cd3d236544568a32b650c869250ce29c8f0478a292e2151b2c61625f83f18743c2d8a7a4e83842c29d3f41c5f90e09ea225644ad231114c50f10b16c8694d08529c4b54712d5443a80aa76494a18a313f14e8393e1250bf46d070ea1ac4d90d15a2cc8893d24c21623c8d9660c623ca685712b2624c847a721ec43c7f11b1d46489b13e24c9708f51cab835a7e24e9195b28649533))))))
(br 103
(k 9 32 0x790a705393b2b29893d26a4448107f46458c4f5030e242c7911665830a7213f29c428650721f4a988b1741bc510a72161c49c90311652c9995312e3189e93949c514ac84105429c7b08510b0710c24b851d432de42c818de1022e99622c3d8658a20de9c881a4e1183d84d8c21f80e4cb27d0f16723611b15c46ca70be8f8271362364b88197e7988f9de23e4d48293923242c93a0e20e4984f44fc8d94e50447ca1a5a5b4499aa0fa0a743c6108140c1946f26a564b393d20a24d3103791b42c3184f446d1f3550f0f24e449ac610347cadaca06146c6708fa5a438428a596317e29d1f236a3832c8da1e42d6f10f13128e8195b30e196b384b8ae414a1aa621e27623630a5a83847c812ac2549d9652b24f51909e8ac96347c9c9412926a89b2b650cbc836aa6102839192369384b49e9aa194a089310e5348391912d5948293926a1aa9387151421c9384aa327789a94721692805525d1f40c64cb79391bc8186a8c627c4c46732c4f5450f61c447c7d0ae2fca985543c42c8709c86246d270f321e8c818a0a06f24e8f9252324e41cd0f11f27c3d8790fc25a1e48d99621cb19272862fc7992551c40c9a9432164148d94924a83842cab21e1642e8d510246c5b05b3bc4145e51b07a25c538d524c3924424c3690b156174504a388b04b1f44390b0b2204aa93b1651aa4e47985929c2445d0794d43f80943d1155111949c47c7112a2624292509f94e5145fa7a04a4d8939de4449910711954c8296f08f4448592513d4ecb196111f10b4f49ca4e09b54d0f11910f2a64d4488ab4f56505115612852d511514c48885b0a74d41887324e4149288546cad01f45b19622c6d12519c2e85915a20e9a9110658fa1ac8f82c91e3cca18ef13625c551351031746108b0fc0b62293221e2aa2e86d15a1ec791032161328789b1e64943c8a715a1885590f414b1)
(br 88
(k 8 25 0x1568f82e87940ca193d26228a8c88fa4e4d48887f13508f4e4369511265949993128a49426650a0e7788392e43451c6492b46c2b4479030f2858928889de5148193b3cc4fc47c3c898a0650c9c93f28a23e5b82285d36d2505d4d41e4ef29c1b420e818aa1ac1422a9de42c1b4a70ef16c51d431032b47985c49d8aa8f89a94532d0f09308a10f1545587f21a5947992b23e3e81f53516e0e6928f2126568889253bc311311b626a3bc2ad1f1f42293b05d3cc368cb06d40c1c49718414216ca2aaa1f45b84788f9de32d350cca0e19d4720e1643087905a1450f07e24c2b8ad0ef20459d6d2562dc4510f49c12823c1f8ba538a29321723688192e1e88781f4b73cc479652da42ca293b14e13243d0311f50c2dc9311b25c43ccb0ad41d05)
(br 133
(k 8 30 0x2062b80e4910772649396109943c8d83fa8e43440c6112b254bf28612a1fc9292b21a1cc4293b27e65824447d035e44d9612562043c87f10a26219c8290f4c43f8670ee5ec9992346c9393511f0810de8d9e61aa958c249421ec997b28e4cc4acb398b34a56cf32ba40d3d0d52c249c354a14fc1591e660d31326414d510a4f44a92325640cb0aa20e60735451b125574428252b41221e630a3e8682d86f24e48c9292b28623e969721aa2e440d0f0ce4fca190d2641dc5c88192a5f94e0ce5586a853a1e4ac47cad9e61f42188b0aa19c870b91024f49d96121a62cc38851962fc2154710e4f8354870fa584288990992e49d8ad11e1fcb789f26652c3388f8ee4989390d23621cdb0b18bf32c9289f2b20c2438ab2c22e447a0e0539724fc8d9332964344d9e656c46cbf0ce3249589314241cb7)
(k 9 36 0x5b81ad0548c9290d29625c9d9430fe46c478874ac568930f62442d9732720fe399332be2563787724659c4e46aa060c27983f9021325585cab203c8fe2b4798a1122238221aa1225c8810813cc558720fe52c818a11922448791e15c1265f92e05c8fe1c92310a2647996512e15c4893e09f24cb721a0851fc9388f1922b48790d12258d1b20e4ed1f0a115a1224f90f32c25611e7985c96b24e1ecef0772dc1de9892752c0fd0f10310343d8b47c508912c25b4a293b1969e85656311f14746c928b928a818b713b13b262564cb26a2150f14506343d3d09da0658c56447d0321ea384321c08751d0327a9188f91b2724ecb086710a3244ecb90fc32c3551f236828514632b2af840882a1e49447c11d470ca5c91b20e20e9d895264236818b92fca185654510f41c928cb24e2064787f29a206829771aa43432c4c92b2c649c8693b47c1f91b16e57d330632362369588da665e4a890312b24e40d472f626c11812746c6147c3c88f2ca5443168d881936878a292719c47cb759c1acb998711b57d5b0b591b49cad84a91b11e51448a661f81f9032fc1ec4b86f0fe2fc819392c243447cb728a26c773cc17224e1ad0520e4885949943c2e47b0318d643c8110f4e44156107b2b42b63593914543c3c8a125a1ccbd9252c249cf30488f30c621c4c9726043687b13d25433887aa21728885cac22b4214812721e44156d10721e4654509990535440942958568850f251c1dc8126c1bc8f3bca709389389191e4c49f8509dea390522249441d0d29c51c8291116e284a98970ae1cd3d21e27cdb))))))))))
(br 92
(br 147
(br 123
(k 9 37 0x8104b96629c1a50b524958b989f2ca2926a85850b2962cd672862ca8c823517514a987984fa92c0885a0a56c50c42a562c4bb10b41c2cd3308399229c6aa463bc3cc4794f0b654c5388b2b61462cc1294f2b60e4268b1464919072165a4b705b8f325e22c4889d0fa50c2dcb32b28c88c94e48c568bb162718c68afa4a5e46aa3604949ead28b818a4610e634a496329a83892a1646cbb09f19e1762d93a20a7787d1c69d8ba85ba165346aa6227642c9192b13628c5387729a3bc4ec9f0d54c4448e32d413e33cb698d28e5146495f26e29d3b1665a48c9312364ac6a8b543457c60c39a1651c4395b25e52c5152310645ca989da860aa5891929e2164acaf91922e54ca794524a52c5696e1927785889596e71854cbb13b20ca199e12b2dc5396916a274718ad16920428c991628d829e4285d1165244893d216958649762c42145509f33c33cb513a59a5a03b93e32447a1660ca6885a5645ca18a189a41c8c94520a0a25a89709f26c184692360621dc8d1252c42163252d33c28cb72fc14f4644ca32244d494f2ea644d098733a604bcade7993f29256427a5cca18893cca797b2d6674ac93f6643f82ccd0a32a993729604baa65b94d4cc9690721a46c27a799aa3bc15ab29c61e62149d1430f32cc4e90d2369284f96a56c20a5d93d4ec2dcbf47c2642dc5652520c7784d92227a6a90522e1622444e97616e56858c919764f85d88ba7646c3e90d28a3bc9b9922a61329197e1371cccf0a71c6524a692523e4346491719e4ad3313325638cb30cf2d4af)
(br 121
(k 9 29 0x26a9e91b29e23c8f807647c8593a0de4589f92219ca586921c21cb311f25c8d99e2324f42cd0b4bc22d4704092e20853a66222264979c623652c5d10f1c63544c8912621744f92f26c5b822c852764448f8214b75944e93f04e23e4f8c3a16292978214b30ca51c9989b0b61b43e8992ca21cd50a70b64fc9702e96e28a9a93d25e448b2a060812ccc914b23ca310b14727a53a0a10b2766789f14e20a598b722258827d3d45c1a408752ccf2de8c9472d64ac8d9311874d428d2f0cf4f433d3311923c23c9b16248c8791720a7788d96e4489aa164c48c8d51325141191b4929461856511f4cc2250527a26c4689109a1a4a195720645c9788f1662c44f8a72ac1bc4e90526259c349352ae26c1a44e99e5241668191648c3b823cd51561bca70a720a14e818ce19e57c97ac61574cc3799924626a28c2e999292594919054f4b188b27c2745388b42c4c5110850a491214e9e8ce2445683391a13e19cab34e156c582e86b1460e45504693e438cc8c911e4585193a06b5d45a8850de21c4b88f30e274cf10554c15a9a8d52322d50f1628f846487a8610a9ea2e2925e4bf96d1365849291128a52c5891726213a2c451ae68d848c9f16a27440c4e99e2cc5682e8c929c21d2f08745c23d4b10f1048888796246d4f05d38c26a1749f0d250c3394d2a658ca384505508228c3083928e09147c5d4144656502a94327a8f9564bc8b91b09f2d427d111052144645594926a444c911b13a60cb13bcbb)
(br 119
(k 8 23 0x264af156274ab94910a1fc2b94d27645c8f91b13322e09f4d46b0ca0ce82841088956568bf13d23e4444151717427c5f96a23e5189994526a28c888ab25a56d2f02d49a9462c4329562fc9d85d46c50c852ec55a5625cbc89d25e4f417623c45ab64ed1b21e3242eca711a26c5149793e3544c8b1a8e48c428de08548c8708731c10a4f45bd1b13a4d4a289a96223e829762365685d98e51ccf0678ce41c26ab18b61ac31d3b0c747c4ec9725626e578569561565a8889762320ab605112c433d1b0ad48ce3)
(br 113
(k 8 24 0x23228a232818af2225248f943216a398d0c716528c2786399e1474f4af10e204850a1acaba8229192c414e33c639072464191f4d44c433d0b2b22cca191f494994d52f24625c4957f2b22ca5b98d13120c3f8850d220458c9d8722344d442d254f451cb10a728cad08123e42c46ccf20e2b49183591a4888d8a391b28cd50812d42bc5685696a558578594a31666cc4b8332164f4b70c625a24a5791f2c442d530b72b421c8b0a32442bc9d10b27e9d88d0672ac5aa5625e4d44d89794648ca289d0b1234a385889d102234978910ca1fc6316a214888469aa174444a7048a4637837a3631cbb)
(k 9 31 0x40c4b49b13a2cc35882847c87274bb12f15420e85a364fc4585d85d27c3246f216b9a5e5ac649632cc9f86718e0d645843a0e10f28a4e9070da19c358a70fe5888fa8610f27483aa61762cc838b520c58c9906320e5685982cc5d2ec43d1f222998568c925e8d89693d28a2449291915a274a19331628b8514b11924f48b8b32ac23c4c85d95a1921925d93a15ac685690a18e2e84ea1e3546844488b13a2acb509d2ca88a06039a1615a8197645c3391b2b62c42ec8511941c9f94f26e29c31cb34140b198e3982796622d0b08520c635530b34cc4f8ab1765b4a794313327613c9b9192449b04388b11e2c4bb11946c3788fa7626422ca713e26c2ecb5296a38414929622d4b394f0bb6342c51726a2064086f13227c6487314e12511e4c5030de5344693509a16ca591b23e29c9d0bb2ac9b89b25ccf033d2d0d25d87723e50c3989701c9762444589740c3e8a713203386540c8591721e678588e21dc4c8b2a2226c9d0d52d433c5d97f0ce244399431bc20c6388f27c40ca328e5f81062764f97612227cb311620eab84f93d5ac21d5306713e5891b09f2648b93733c31c9b0de19241cab1462fcaf04c94e41c8d8611662d49a88b0de2ec4fa462a62cc3e87f11653c8388f0721844491f0ce18c418b114e27ca38bf15625c999231465b92b)))))
(br 167
(br 123
(br 93
(k 8 32 0x6117126242c28aab90d0c65744bd2d1453cc4b51b079b5e8f88595a5852529a5883d13b19423cb52ca21417b4bd792be524c6849a5a21a5e4af0a742c5454522e594d51251a638c7792b0b147ca488b10a26c0de8694e16c57ab605f9e64b4931a43cc25e5145c50d2c52512d53454d5d2a224aa48e318d4c43546921c21a2c4b8a7634c719432be5250713111f21c4c57d2d65250f12b25a594a691f15a4c4494c6957262594f32be54d190525252aa57cf323e2b44b8af1c629c6993b25a43d3d12d25647cb19430ae21c838b308743cb28b1943166274499454344ac451493cc514214b3464514b112b194859922d54d2d651c488652b660caf8bf1de54c8395917922e50d2d2c2136ae96329625aa48bc8d221a598929e65444b4a894b29245c20d2f464195651aa2ae5cc51d2d1aa595450ad136514598f31aa2c4be95513b494ac88328e988a592d4f424aa4859aae0ee589512ca85820c9b2bccf)
(k 9 29 0x12b4649292d14e55cb196e56c4d93721e57c8b93d1622444e9430554934142b51f2625e45994d2a21669e89d25a514e31aa3bc5f8cf0392a2264a396d2ae2bc9d8a7105112958989de15e588a38b322c45cd515a15e3789113112b4bc5352d12222c2b48298e12f4b4af94351c35498a7616e929c616e5f824ce30ca26c9d09115e1cc4589307a1645b8c70ca19ccf0910c22c4a89928d8495072562cca289b22e4348c90f286354648ef13b31c6790e1c64aca994721e45c5f90d10206146ccf2d422c498b521e2b48293d16e26d0b058a3633c5a87d0e21744890523e4988d256204439660832643885516a19c3684c92264cad849aae5f84e95a13723e2fc9352427420cbf26c14524cc093a47c8b0929661e856aba2ba3545888d1321b43996f29c2d44da7619e3482048d90b27647c479265743488d1363546490a38c5b9e6035085162225250fa23c2c53724c24d532be0871e642951092a86544a698f1712a2c588b2e64dca999d2f24985b26455c8d09341c604b096f26e5549586f10251c9f95129a85845c4cd0b18e928e32a65841f9932ae3bc9b87d286574a894d4ec2d4429332be4ec2a8998b12b255d254342643e96b2be1bc859171194ac28a92ace0d446979166a4851d252a657c958999512b29da6210e2e25cc9912e1329d90d2ae2329595120e1e68584b96213234a5e28e45d0f06f28e07d4acba8b34649988bb0623cca8352b257c9793b2aa1548390f16a4352d08c9671251652b21e31a9897909323c4c50b0852169e8e308921e8382b2b290a224b985543420c634449514ac4cd0f4b425a25c8521e22c4787d08521e42c992cc414b12dcd3))
(br 95
(k 9 29 0x85a2e46c8c85d92e1743786925a19c274c920a1ec5b93721a554a390320a4d44ea1616c42d6f2ae1ec33881a565743092d2361cca38971766989782744789940c4ba4a434a892326e2169594704543caa8a3a0a21e9a9624441aa8189d0ce4aca390f09d2ecb507727c1268193617643caf09791740cc7088a8e56c9b9192620cf2ec8ba3621ca888b93e22e9e8b70932324448b94b2869785d95118c4bd6713d1629186790f11c52c7d3bc10ea1803893a5247722e1fc3486d12e928b52ec2e92314e265030e62dc3d8af28e4ac87a3e10328e10c40c9d2ec324550819192ec779371223389193524a42c9b9470bb24d6f22214e45c5a87126a4dc91aae4ac1c54b043a0624cae94922255c5a93714e52ccf05da8a224329550e2414919252564dc3984e9264441bcb50b68d8338fa13d274679492ae5744494714e4188d8d522287824a1544948f40c9d23e5542e91114e414b102d4d528a444a719e5742a88309e23c368b111a1c43e85b29624c7b0670e2174329930d21043787d1121dca59172360ac3689e9062446a8db88333c4d50b2ba5253f09b13a1ccba90b11e24442ca716a51c3495f292698b70195032a645c8692b09e42c3791f27419c8fa4a52488869a6a5546a94707a4143695d1361ec99021818a6a494bb0bb0ba4dd810732d41746317315724d7b0fa0863d88fade13547c4f0d22e648c8b83893a50c5a8572165ecb793716e2a88790b2864dc8ba9611f2ec6710626c1949aa2213a9f92b27cf3)
(br 130
(k 8 24 0x24ca599e2645688b0bc99e4184992e2244da062069989f2562dc595452e29191f29a4d498827627a3e9e83d90726260441937266c689ea5e23e4489192210a95895895a5e1ed030891228d8988931224944088d0e4e309f122604ef0832462066491711e41c388c21668790b1e60b3a0e2ae878671e61f4b712f24a1f49893f38c9d8459de24442c5388d21e38c478b71122320b28b91b13142c5147d0835e44f48c94b08650ca291b24a4fc3b9e62168781887d224852642169e9312563cc71a062aa2367196511e6384c84c90a31c9b0b48b743c6387f1365944b89122e598919791064fc4488c9de1ec46d0721e45c2a95e69810319caf13e42c9e87a1dc8f8551e61244789b14e33c4b8b3103234b1)
(br 88
(k 8 31 0x778266a9891a5e8189f11b38c48cef0af24c33d5713153496a8a30243d112ca11a33c3bc9d4d44ed0d09a9c68f88f84d5232b2544bb23643c7790314b465070552ae27a578cf21a4ecad9612b25949591f04a0d4a692d20e4651704453522e6788893a43c4990314e38d0b03e95e4d45688d11615e2a96e0cf40c9585d94520622e2748f15a2a89316e594868a729a444f313342ca291910b46c3cd37106176838799664fc1dc47873166818478b31fccf0ba20416cab8da2244d92d1c6264498274cf09d41c5693e1c6578324a3a3e4348c91b25c0af2ed1f13c264a725610333c2f93b0fe2244c8858611025988709d25c2cd2d13613c9589314e2bc9fa2e1c65b85788392e29c4489327e2b2869312864dcaa88d1c64ac264b707118445cf334d25)
(k 9 26 0x1031de1de998e327a1a68b881aa24d440c4ca3e12538c9f0e32d44b48d8b32564448190d2322644b91735440d0b08d9aa614418992aa5149a90b11e494868ab91b45c818b329622e4f9e6206488991de8d8bb18e286648830e31bc5b89f25648c224cc8b54449a8354a68cf1065a4b890310a2bcbb2768382cd2d45c24442867a6285885a1a2622444793323648c7790322e7984c5551e645cd31074642ed25031ccf40c9992510324431d1f01268191709252c3788d2a226cb333cbb13e154648b70d317631ca593323233cef0538f3176aaa1e0ce25a52c4fa222ece310f15e40c38ccf3544453502a8ee214a39031a626c9194b26e24c8b93f16e21e4c8e342d3d1751f2aa494ab95d29a206a184ea624dc40c47ce341c9a90d1554442ed0b10323e3cd3f22e1e635483a1e1c65b8ef0a734c48c69879a2e18e38c7984291133d030cf1e627c5ba3216e2ec678e35142dc48d4543c1153101d85b9e638c6490a42d5510f0bb38cd50cf18e07e57879a1e19e8589722e2166996622e43cef1114d53d03f8c3a328f89b1064b44b85441aa3247c6494740c2065da0e11a8787185a9e6598b705da3e43cc710b34c888ac9deba92b1072164648182ae8fa0616a9d95f2ee13a8393726a1668589b17667864a46434222819e64ac31d0f0c745c7787990b34c38c6996ea58338af16633cbb0de2d4a997b47c26421452d2533c41871a0e2d4a28d52768188888f99291883ab60494452b10326c5b91909d206798ada1a45c10333d2522256c9b9472464ac4c9171361fc7187194e8588f8cf25c31cef0a71193bc838e321625c5d9a69788588f94b0a193f4645990b25e47ccf099355030f326c17679a1e1e691867a1a1668b8b71de136132858c716a2bc4b8610f652c5d89d34c106494bb2164fc4b90f22e47c9198b16e3bd0710b4ac47c47d3b25648c858859a63544bcbb1e6514e359c87)))))
(br 157
(br 113
(k 9 26 0x42c818b125a24c488638b515a23297863a1626a8893d11b4dccf12f2ac4fc419aa1322c50509298e4f84bca399e9984390548c48c559764ac24a1aca49674144946a8b109f48c968bb2b29884fa8624a274a88b52b224c4292d2b41ac91a7a4fc50c495574acf7046cf724654cb3abe26c498b78de5fc4394313e2368c8b527e1464145d9592329792b26a444859e612e2b4958ab28e27c4d4a28852365d8a70d34143988d8ba09916269a4614334c87025c398874ad191234448d95d2bc13ea596a20a6384c51b3dcef0b5896a465d93f29246c3bd5126e4cc9a87d04b9711f57f042a322d4a89052ba56cb09372921bd8d0d193e584a490526629c9b93519e48caea8e28611c8d8d51ee0fa828cf26e52c2c95d58c5649a95a2b69790b24a8388189b86311a8d90522231c798bb25625c919661de21c55a0e184589310f725d2516a24a5794d2e242c4e86a92519e2b51b181262554a6a9620a1ed3d0d527a2151109e94b0e62d4b893e2742151b222185830b887bb0658d250de2bc8d8b29e651ca6ad21750f699859d3358cc18c72d22748da6a0a315642c679475a46386129a4c479a7e21630e0f53154415411a4f8934f4524611333dc9f92f0af2245a89d2e25442bc4c90528e1ec8388d46c4f4b311b27e4f4cf09f42c9102a89d27c27d7509f2ac678ba9e62bc6389fb06264468329220ca4385184895e31d051621222a22aa7a2363cc5d90a1595d4b2953286534b493710e51c63b8a8c815ca326a4bc828f74ad1f)
(br 103
(k 9 28 0x12d23e45c779190b310b2ea4949b1ac26c8b1174cc2ecb527e46c52cad13224c46cab12523e7988782ed3d23e46c6b266a3843cbb1de3cc5994526a4944895d15647c458ae1765445587321a4944993f2364b8a708793116a35a064dc4e8544f317710f45cab8a692e5d93f1591453cc9d12d32425d2508913a5348f95525a23e8d84eab22b28b8410ba8685991913e4342ed1724a47c2e98e12650cab09d0869365d8d51592d42d86b15617641898a3685843cbb5ac2ea9e9512664b4988ab19224c59cb515942d0310327a2ea4ea229781ac5981750f1541225d93659429c4f4f48c8b526a434928ab26e5788189290d2e2514bb292464208ab0c95450712f1072068c8568839769688796631cbf89b04ea5e8585995e24a9a887a6e12d5650d0ad89250c8ca222329f82ed07166a588384b4aba4a2064796f29661c3795327a4c4bb1034bc8889b1034fc4b937166b383488b1352624649ea1e61c4b8af25e24c9fa3e2323545a94525e2b286897ace23e858b3a2240c40d2510f52c9f9e63bc870b31e624a4f95d28e16681911102224114990b34d42e8ad0da1e620c8791122e1acc193525c286d78f32164d88d95629ab69550228e2434458929e627c1883926a23c3d84588115120623e9a9252345ec4e92511e3889293e2a83d11f1251c4445351244f43bcaa8da448ab835206094aa89715620461016c9f24a124189030c22a88d0da2e8535455b4bb14e5883490b21a27c9892d19251c176a194712d59c2d96b12614550d170934bc9b0be1510934c51b3bc578498ee1252eca595f16a2bd631312aa494b28592ce1266389f2c64f47790d16a3253710d0b52be2c4ef15e43d530bb0bb24a5146492d28ea19b710f574a5906098a3609e92a6e4f43586517659cab8b510656cf30ef4cc25a20cb398712242c569632d25d86f2c2574a594904793a24c5889915a46d252be1269790f0fa4dca993341cf7)
(br 105
(k 8 24 0x12f4348593f26a52cad9032224648d87ba6e10f4f43bc638b38a8a464dd0f4f49786929c850fa23c4f410a9ea2e7b8858a31ee43ca28b319414eaaa6209eb0a42a221de09e87a6a2065548c91b1e623c63a4a16d322554215494f4b288592528e4d44b91b2323cca18ef0fa23c7bad228ac0a0a1e645c1de9ea1e4d420d25125414959124c82327995523651c4e9de13a8783bc993dc29ca304c9de45c9729642c59a662365d82ecef2ac4cc599372b6544278aa8ef11223c265312669e85386f0f6b395907b28c418bb2bc206ca84b8f7262262468aa1ee8687786a28a129ad29a0dab290508b1ee0f4819170e63e83b8ba2cc28c8290321e0d44586129c4dcb787ba5e2ec828b323246c81a4a15543c3e91b26620ab395121a5787792b4d4b1)
(br 99
(k 8 32 0x24a514348b514e4143e93e1ccb291710a56c3788d0810ca2645a86b14e1a43086d0811cc3e829cbb234578770a71123789190a7b85d90528a5c4368b50c225c4295b11a2bc7b28e14326e41c4494681827a5189f264978af27e4343086b0de41c5d90620a1bd1b09b0a327cad09a8f68383b2de594a30be2ba4f8af06323c47d2309f1cc2da839830be5bc91a9625e4193f28e20e8784112526c4946b10345c3784294928a7b8494838c247c9a8390fa828828854f4c91830774dc1951f0f726c8710b13a29c8d89711f2ec27c890c226c9e91608294e4c96612d2160ec4b94b15e5a4359352624649e8830f64f8a1a8e4448b93f25e1328d937166ab82ec4bd1f1ee8393d11a1920a346c97a0e4c49d1431ac3dc8315e5544d885a0617440c9913713ea383587b2d45992627a50c1e8590de3dc9893720e51c5690f246414ef)
(br 129
(k 4 7 0x14e98a862d4a395b26614e91919)
(br 131
(k 7 31 0x14b28a114ab88310d24c438b509f5b4ad86515b4ac8f95d10a2ca224d50855342c51b3dc10e58ca2a1a2d43186510a46c3d90b25ea8892a4611eb0847a920b1515050b14642c5330b39235644348f2d24cca8919162574b091f2924948299219257ca39672c6574b095b29a524b290b165434ac92322e47c8ca865d8a8a6a2642ecab)
(br 139
(k 7 28 0x2bd435149f14348c5688516920a6489eb1e54ca69493dc8891912b1de968a98b4a866a87792324ab38539432b2868a1a1614325e9e9832924348591123225ea9a1e25654c48d5b5bc3dd4b12d4cc24a5bc778d521a7b92d26652d631632ac52c5acf747cbb1661de8d93f)
(k 9 36 0x2140da58956056a0a8f882962514224aa94346c3985dd1f2664b43795714e2389f0c920a2c50f096a1e2e8725354444148515d23247d4715720a162878ae2ba1aa0a73549f08a26c8299d2c225e2584686f4c4554c792315e5aca9a3e13e2ba1e58c498959312c6114b2a1a25655c9e94b25aa68ad13a095a7a82a9209f4b4b11831aa1aa256b487743c43c4b2be23c4ac2d295a7a979492ae675451311923289595923e13ec092310d244b49614941bc3543b9268d855d2506f2de958959922144acd529646c3ba16023ade63d0b2be46c8f8af59c28c3b86aa5e48c568a191e2c48f9250d522c48c8793659c2ba8f8af18d5b14918b47c569652362c4ef3dcbb0bb027d2b2b624caf9671de21a8f853a3648c0e4650d212f434892ec2ed49342594929ee2b43e87b93a1ec2ecab2d423e55a6e2cc13d214308c929c3e88d2221342a85b10f28a4944f93a4142b85190e21e4785a91652c2749296213a25d5706ad3d48cc893512e21cba93308927a58c4093d1664345a871354aa9650d521c448c3a6a27a428538caa885a9162b42149e93a0854648d47c0c51124a0a71252749f2ee2aa494c910e978354649532c68fa0a20a12e2753359c5d54b0324a894e22c468ad0de09447a3e4c44e88fa5e52cc285146c2cc3b95b26c0aa3d89f2c406494e23e4fa7a54d0f2ca2b44e8b529a58ca591b11b4342b653a8a2ea414650a711b48d6d10d49450d0b12324a4d88f92507e46c918772c4f712f26259c8c91b55c4cca290f10a174a19353565544653d1614c4b1882a5e2968d9de5d87789f0434f7171544d18b32ecb1899292236829a70ae21cc39190f727c1764baee5549987b47c3bc5b11e2a2514aba8648c4d9472b620ca593714e4992b3cc2ad3f))))))))
(br 152
(br 123
(k 9 37 0x13f21a31e1764ccc19490d53ccbf92b30242c56926342b885aaa61263555546c6b4b72be13342d47049a362dc6a88d29a5e4a299d21a6544c95d35a428be9a113727c5ba1e2e60c25248526651c5150d0f31762b45a9775e49b90f2be128a290b14e5752f28e654be95f29a6b4ba8c21bc43842a1e1b4268ad13e2342ba499532044c8d26d4524aab1a56435479a462a28c8236ba92613e5a93a2ea9e84645f93a58848c5d92f25656ca5ae62c49f90b0934cc13d4fc4d9261943e94516221c3497934c4b830a1e828ac856976414588414b134cc693d27e25e2ec2152313e87887a6e4cc21e97849a364cd7507329a2aa918bb26646d2b0499a68681628d94724c8793310f48c9e91935a5649d0b326622c4e8510d21bc8694721e34c719232565a84383f0a24dc478ef28e2fc8295329a33c5b93d132434d505b9633428d98315157ca99052b251d4955c2464e97d2aa57c9988713e2dc24cf304ea9248c9b96142c5849ba8e0a5a9250c9b9672bed095713e58c9f8ad11a26434a0a1492ae4eab26d45258d4945e450c878ef26e46c5f8cf13e4cc958e33545687d0d52645d49d0b54645d41aa9ea464348ca8a0d50ba9e8972b227c5691b0fa0b45a94d554928244a896a2b2aa92513ac68174810fa274b14b448c4c8ab96e2d44f5052b253446c4d2a6246a38ad15510f4f52b13e21e5d88790e28ec6821cd513e8684c9662742364999e27a20a428b517633d191551465745d96213a9295e06552f29a4b4d515e0aaaa6d096e8d89912f16e58c579a115a5c459aea5f443879ab20a32dc468b348cc685ba7a0f32ec458b312e4ccba94927e4dcb189916e1a43f94b27c8c8aa94d2b22be52c5d9532ae9e92f0a59769187d13d2643cc214bb5e42ec5197e1c648cc695e8282bd1b1552a65349f97d132125052c42ae634308b32a68290f2366389d0c5abe2bc3188709346c2cc4d2a65a82c5054951f)
(br 119
(k 8 30 0x4b9e62b249882a8e8f86aa5a1e69b9c62345387f1362fc678414a32ac4ccba9a631c4e8bda8a2aa4cc2e95119e4ac5789d25a514bb07985193d0f619cac9572ba2bce309a1ccbc95147c4acd325a274679221769a86a92b2d452c29cbb18e69c9f88728a574a889d0d52d44da5e50c5c42bcbc8c716252c95a0a575231332f26c4bd97d2ea2649f92b5241e629a23e7993538ca31364cca98ab1a7244698b10b712e578c70d52d452ccf1510d24b45792b2fc2047984d99e1745897609138d2346c28c5782a92e50ca598128a09796a2bc829c648c5da3223e9a86a8ca0358aa8f89317e194a2935234a489d27c1cc5d86f10231c15e4c9a620a7987992323447d5712d15e23e7989718e5b8519aa2468d87f43c0495d4518bf00a684de85d4d4e293d2e20f49199912b1026a84e96a10ac695509f2f62bc2e99913a2649183d2c511)
(br 121
(k 9 30 0x11b26e5f88713e42c5194713f2dc828519492ba1cd2527a146919190559052dc4b98711e2445995d17e13a17e8594d25e2cc2dd7b0a32c471a3624a6785193e48c25d192ae8f806147cb72324348589b13a23ca39469985b8b311e2744d8970e64346791623e5c49794529615947d5b13a50c2748f89b14e5f89799e2b24d49eaba8786904dd232b24e851966414a992510513a8f93315614e43c999512c621c4288b0e633d0b28e818518bf27a55442846aea665112be4fa9a56ca495324651c5f8a70cf40c33cad0da20a3285390a266928a9a6a081354a98b126aa889d15f13e51d0b1035751f28a52ca188191919e17d544ab955031534ad9472a60364b81dd5157cae881a4621c4ea3e20692840d1f2baa4a5e28e11a25c488ee1b457d0b08faea4bc5989716c56c87082a3ea485691623e4e88292340ca1827c8d15a34847ca728a48c4790a2064da1e17e12f47ca729652447cab12633cbb89746c1549aa2221e2fc4789b24a42c4cd4715756c88a1a5d80854f4a39328789124a206828a329252c8593f1261252c6858732fc2648f12509943c9a88527442d2b09114642c2444c89b93a5f90d4bc55840cb11114f4971114cc21c88877102214538ab2ecd3)
(br 113
(k 9 26 0x4bc16e9e89d31c99873302184968b51a612d2b497a1612f495032a219e48825e678ad544b88678c231c4e98d12e2c51b0aa8ad4bcb590b31a564a98ab25a58ca39054fc28a3552311625c5189d2ea2d45587f2c650cc693319e4fc2dd1b46442c5551127c2dc2bd2313e9585589693e5d84589d09e1cc4944888d116569350fe18e978b503389909e6389d10b1ec9189112e5dc9f26612e8d84f9660d6558679aa19e2e8b115d10552c6a84ca8e126398b12a64cc1aa4fa6e162568979051fc558aeaee13a4385592e46c8186d10a184a310b09a48ca897b23624c27ca3156184b709f06d25c4386515a40c1bc8513a22c558912462325aa5627a469531549192d23622c1286910e25c2493524a1945a86aaa21844e8b10da2b4429760ad1461b437ad62aa22c818b524a3544392220a4fc4386f31a40c51a562562d8498972228d8ba93a10a5d84589a8fa46c5d9512c42b425c4f8a31625c4978934acb707d0974149a84509e4945a8b72462ecab2bd1f)
(k 9 31 0x4394710f10b40c24d1f0e66788b1034b421e8591f1ac31c9f1354445151909f43429c4f833d590ce20c128a7274a889b2d433c2045149d21c368852321ccad86b21a29cbb0598a72ae10a5d86147c5d51927e4950510f07f27ca393f043a16538991744f485a6609b4bc8183597622c379670ad24c41a360bb43cd510b11a28e47c928ad13e25a8593a0ba889052c442c4f95604c88f08720c929112b2818770e625e5385d9624144f93733c2f90d1362cc2753325c43ca394610ead9672ea55caf9472b22d44e9251625349a9050fa4dca999e28e4153309b2ec6a89f1461b45595e10614618ca748c0c740c8313e46c3d89b15605d236468610e62d4bb2461b4579471465f810a8598e4ccb72561034ac9f881a2250c969250e627e8691915546c4093708721625642c888a29625ac8d8a294721646c6f06a574ba88b26a2163294e1ec42c8f0c225a2eaa889aa2234ea4853a8e302b88215494145796e10e2c41885517e23c309368782b62294925a5d4308550ca21437a1e25c8c9112a646c9b90d09342c9293a29244455482a165343194b12e24d3313514e1cc3086b0fe24c29c83236434c705d2ec558b534c40c40c598b529a5d49aa3e23ca18bf2964dc29d0b11a2069288590f2742048b13613d20a4cc67a1e25c9a91f0932cc25a6991f42c9293228e47c4295126e48c8782e96a234ba92f46486843c818bf0bf52ccf2a648cb39331768d843c999664fc4d94328e55c4b8af126464828bf27c194a30cf16a5585591f35491)))))
(br 162
(br 129
(k 8 29 0xcf15e19e638d326e06209904b1b52f2ca52cad84994b274a3a2e5ac2644e8d32fc2d87b29614e5988b176798698aa26e55a4622e998a399e08b97623c9f9e659cab93710233cb1a4a21e51c4dd5b2ce50cb58bf136154358bb0c2494c74f44cd7d0452668387d0a315b0cf4f428d0f2863244f52510e2fd954b42669294719e12533c639512ca51d070d450c6785da0e544878ca1172469e9aa0bf48c5990f4ac2fc4bcbb28e3cd1b14738c4fc8784f4f345cb29472a216621e5d93728e52d3313728c4dce31371926391b0328cf2862fd6521e2c42045519532439a5a4ac3ccc58c92564cc3ea461c66aa3225645c2bd2318e25645d5b0854dc3e8979c64cc4bc43cb333d05)
(br 87
(k 9 28 0x1ee2c4bb2fa20c4594d26a41445c5b90a0de3bca30ef21c1460de9590a4984d4bb41c1549108ba664f826d1b26406b43d3d29a46425d350594948285d86a2dc41c9311e6984284890f13e21c3f9de45c4788291b13e5d89920e6a81125b9ee3240e2228b7132534b10f72fc9aa1a1de34c8792f22e21e8d947326124488398f72324355d10f1a64289589d20c1053bd5d22c21c7b8911924bc8b97e25c7d13306d176778990ef244ab06994e13c648ef13e41cc708d8bb3dc9a85124a1543787d0f627c9996604c89f2ccf70bb1664d48b9252a613c9b09320e9787ba7a1765588714e678fa41c4895d091214ac9732b6614b094933a20a13e9192d07d57cb884529a33d331514fc4649595b0926044b92d2c444937035a0abc8589511124b41b4632e22440fa464a4a0a4c95f19e8d84f9762324e8838b213751cb192b2921ad351232cc29282a5e12f2f22cd234f448c59a4a099af25bca992f1763027b8ef392828912b25c4a49692a21b49292d554e3)
(br 150
(k 8 27 0xd29e9b726e41cc090a7b96313a5645d872448c9f3dc208b709e919264419632b21a45d90ab280553d26e4ccc91652fc119594bb3bc1de329560f745c3b96224613a2c45e451594979c610a296bc89f17638ca18ab05faf21ac9f95f3062ccaca463249e8b10942326a4428bf192b286a2ca868b299e25e4dc8b8a71322ac498bf18e58c919071de0d4208e346c2f22151b11e2cc3e9a926e4ac5448b9b10fa1844e9592962fd19162a68638e31a623687887a862867795911b52456d231a94ad35091a2e41c3b94909a2649b89316e3bc3dc3dcef29a41d1b1662ac28c5d9c627a8c9aa1625c525)
(br 73
(k 9 30 0x13d1ac3e95526e5e4ad9510f714e0539de6988a10529c651aa27ca88918852ec17e23cf72dd6507b93a1326988111227c538b72c41de4dc589232b6b29772563244193d62cc799d2ee26caa9172dca589f1172ec23cf74cc234ab12326e464c595b2aa51c959514fc3dc9ea5e2ca1ee8b8a711656c9986f26e4bcb30598bf0be93a699592667b9534942dc8b92546c46d3504e9ee56464953162544a389597648c558a713e56c9a8b74344cc1432445baca184c0a0a2745888ca6e2465f91b1234d434c55a1a4bc92a0e12f3249a95b13251c7798e1e6082a66b2a3226e8b8c708741c5590d33c03cd1916695883214a589f2a224627491594928cf2aa4d49783cd3546ce309f8b141c8c867a6e2cc928b710538c9e834cbf2c623c4acbb0994942ecb308f21c4dccf0bf2dc71820cd34fc9e9ee10e41c9b8cf31c176829511594352f12b1c646caa93d25e778554f31564fc8d92321a494464c785fa4a5bc2ed0525e3bc9f93d3dc3cd5b14331c838cf45d5710718e17e868839762cc4942cc5bd2b2464e905092a8e6985bd2354c214c7082a46494b705f86f16226c4ea4652c928b3232246478c217621a959371a6564b48b8a4a5252f0d3232999ee25e6788c882a467189e8ab18e26c698f31c62ecef04d97e2569b9351a60cf4dc9a9e64fc1ccef0d89713dc95a5e26e71833ca993a8c8c195b1225d4a58cf2662252546c2367b8ab2664ac4894d1662464f4c719e41c48cbb17934c13e519622f26a9772a22662c48288f1221ac678b318e2ec9e8654642c4565514344f5250f573)
(k 9 30 0x5a42564686d4f4b28b4a321a6188e2b02224414e31174941f45d8c20d30733cc5ba6e3269f89111b25c17cc728e41c558839761374645d95538c43c6b1350f34dc870e318e2dc558d312e2ec5f8ca2323dcef0f32b2bb82ecf716629c638b711b33c5fa4a24617692ac624641d1727a1ee4f48b8ef13746c719254bc4f49ba0a1e62323dc928cf166998b8a36296ab88ba7e2662cc5f8b754c34d3711b1173cd2f0678b7102245175942668da6a0ef4d4e30c71ee4bc719792e21562aa0e0778ca359371664f44cce326a11a8d95511e2250505f8a33cc5b90715634c7d52448c4dd490bb4d48b9aa3b85b91701bd435948786f48cbc95528659c279194f49f94b26625650c970bb1e64fc91a2e4dcf708b9332ce4fd3d4bc3cc5d9de1463f848cbb22448c4c94d27e5649788d2664e8204b4a7a5443cc9faca52c3dd372be23c3cc3dd2b48c2643fa8e20a3485ad3d4bc3d80153d2a246848c979ee4e8bb1de6989192b29245c77a0e0b73cc9189d0d22045d8b32b28689e9371de43cc70f314b51c9589b12e0de48c5955f2dc28cef12b1fc2dc8d0ef354979c610722e2cc698bc9c654d052b6234a889d46c236a48bb116604778c720e4347199e13a4f4679072369287993d13733c6386a9c62567783996e24a2562929e9324dc4e8ef20e38c4f44ea320825658111e46c274970f717c4649f8ef20e4bd5121a2ecd355c85)))))
(br 180
(k 8 26 0x588f71260aa0aa9e93e21c4699e2fcb28b10da52c0e26789286d10645cc49622d49d27e059274850b110a6986993d28c27a6393613a2d4438b127a176419260aba5e2aea19374946a95121e414f742c2ed1902d4cf0d341c64a162dc5f897146594ab056a7a19e20c8509f274588d51655542c68fa6a23e41d3703493e296b1a160f71a4b538c4b49b89311e414b399d2da56ca993f1922b45893d2865548791726a77810a43c9f9354f49b95547c464348f72aa4352f15745c544b50da60430e5d4aa90d2a24d51f5944f52506d0cf4949d1252c4f313d04287d38c678ad13a8c95526a174928829ee1a6ad86d16645c8690f2bc2ec43cd511f07b25c838a72964643299e2fc698929562ca204b10e30ba21641cd32324684f4a3a3e38c4d90708a4dc2a86523228ca592531c26e968fa1e620ca393f25e4dc4089b92527e205192d503)
(br 72
(br 103
(k 8 25 0x9a9531568593f2064bc2ec14e42a0610a858bf26a5743996f0bb2166a8ab02aa064ba7a0a4a3e879033cc40c99a9616a3cd3702b53542c3f88327a26c598af12640c9d0b515e22ca688d1027184b442a5e21c7195326e50c5590b41c1031268f8e31561fca38f32b69e93729641d0509722e778969072862d4998af3dc4489f0e650c5693328e21c329051265d8f32ca1e64295d07311e214ae8870d659482955116818ab11720a578970bb11e25c4285d1032bcc909793a0e4e302a93a5a84cc7995d15640ca39371c69e9029282a8414f71c6175330b511a81855d3d49487871a5a4bc2bc5a90317e5949d05d24a32832a1c96a4fc5790f26641c9e90354519)
(k 9 28 0x12f24a554b295321648c464b538d1f16a174928ef0b542c5686d2321aa4cc5a91924c329352ec2d46a90e1de0ba718839aa1f45a86d26a448a1a1a14329641c869492324d4999768788f8af45c4f43395510e29c569070ad4948593521a45c368652ac3542e9351061bc3f8a712613ea689b12e2bc2ae7ba0a21c5597e27a0f70e49e9c64d4329661de2bc839a613d48c929331de2ac5e46a9c60ce6991a055a324f93d21643c8b82e8b52921dc5789327a42c3688d15a5d82ecf72fc9a90d134216434bb20e2bc8290a0af0af3545a88f2462cc8585aa325591717e43d0308590520e9187d2aa45c1a8552964dc9f9431de5244b93329a2ac8c86526a43492903324083a4621c391de1ccf70ef4cc134e315e3241ee468a325a328d32064e88c8929332a25d8b31512ac9f8498bb21643c30a414bb3249791724a40c538ef09338c558ad4f48685f96a156296524ad8ab176154828998ab6351916523e9290f14740c9f93d04987d414878b328c3b872266266928770bb19487864a064fc9e93a24621654487a3e52c4dd031de23e7193316a534d505d84f50b55c2ed0f47c4d92308722c9989ea0a21eae93f10f52c43c7311f4942ecef4d413622e40ca70fa3bc4e93312e4994911e1dc1690f34cf3))
(br 168
(k 9 33 0x1ee4bc398b12662dc568711767982ecf32144e8ab15e4b48787b9a68c8c720e10e4b503047c5da325a9de11f5f4b68c715447c14746499aca6558d20e2742a92f09bb2a1e8979372662d54d2e656c5356d11f50c2c8ad38c55cb288c9652d44659104e96a2a88ca0e40c3ccd548c3bc5aaf208510e2acb999b2c648d6715a50cb78592e257cbf90f1335f49797907a5b4ca95b6742bc8fa7e1aa48c839651064cca399d42c08514e38cbb27e2dc5f8f71de224c2885a5a64cae8af354b993308508133c268e31a631d0308d094232b992d2163bc818d348c2bc819892e63bc85857a462e89d1032162c88795a1b53d052cf32169b8c6aca5c49fa1a0ba1546990306a2245688d2ca274a390b5d433a6789693d0f343caf87f15e41c99a3e3bc63885a4612f42ce312e52cad85b8cf434274d34d404dcf342caf89725e8f92326621e42d07137614698839de56d352da50c3682667980526e2d56519e31c718d329a1745987d11a1042a9854646a896ae21aa4b43e87a12f0f35951921418e8c83d0b24fc5f92f40c65)
(br 24
(br 192
(k 8 31 0x5d8930b14b4b09912f2614c684d0518b313e1ad2d1a62c5651636545fd5714738c5fc67444a5aaf8c91aa2664dccf892a8e24a6989315eaa85f95626ea985a8d519e55d0d05fa3e2967b867a1a34d431333cc3cc42d2d53411a1148910b5546a8f309aa4858892a9623e678a5a1a4cc698f34d441c5a9de23e07a92aba2aa33c798c92461125a8d526e1743ea061620fa57c14ccf4d46a896b1a25a42896a2e8782c4879572662bcb09852469b94323e8884dd2541422e3cc2ec9d20604a3e8bf20a0456511a18d16a16c45903246154558c9286194368822744d07a34d19)
(k 9 35 0x1ee29d4318e2bc4f8ad1ee7351f20e6a44cd9d246096a0e92a8e3bc5944e92f2ba55cb19a94dcca8ab2be163495172da2a651d610fa4fcc688fb2224a8685689a1121954d21e44442c2062a92d554499571ee4446996515e19e19e4688188b8f73cc930a332440cad8a315a4fc698f724642cc721427c5694715e48c8b92d0da9286a95d09a144d290322e6542e8c91552350f0429924ea7a10a324b09630a2174568690214bb0fe8f91727e4dc5f9231de2ae7b8f30ad3240bb47c8d27c234ab11f28c0bb2b4852b62cc458a30aa27c5587a34d3d0a31a68787d41435419e8f9230bb0cf224f30d51c43686a95618e2bcad13e9e8429a627a778b28ca17e4e88d11f2d43cc7d07989d0fa56ca5a3e20c6495d53428c6a845ccf0de2ac4fa7a1f4a68b28ca3165a99d2929689f86789d18e9e97d2da23e9b882a9a325430b51763cc998ef22e52cb694d0854dcbe8c9352674bc9432929786a896a9223ea6aea123595070250f32d46aa1a10a1e66a87d16a5b4698650da3522b4be8451922349d46419e2dc648b522e1e6a584a15e28c20a114851ee1449304515e649121124f842a5a2669783cc3dcbb33c8b89f11211436a7a1494f48d007267a164654b05d99e9988505d98e648d316523e7982fccf06b24d030f31122293a92b620a306d2ed251a643cae93f1254b44b50d0a723e469190ba1f4268932ae2bc1e91129a58935))
(k 8 30 0x17638c9b97921e3bc868d31ee4689315e24aa48225554b42285890d1ee1b44092d1444d4409aa5942349d31a09f21a468451aa554968811640f7224d508a45cb28af31a2744d29a0f42ca4493524a2740a8350521142c96a08191251c8591725a534048157141e819c5126a42c3d81511248c9d052114168d51023282ca64a0e4dc879491a638c7994310e114928639024290508129a2c51105d9028c824c8521e0b46485129a5242ec469492862c43689a0f49685526a19441))))))))))
(br 87
(br 147
(br 113
(br 103
(k 8 31 0x3391b10a354ba86f29223e8893351c599452822ea9a97310653cb09671474c44c49aab62369b88fa7a12240d2525e15a20cb293d26654cb71034e412a1d4928ad92d4d4c5a7222c5b9a131e46c9b97941c1735650731a25c2c51b0ce36c459332a68681254ec978954e559183444819a10ad63c4e5353161fc1d45189922c5b85689546c56422d072441bc2d8ce306594bc92510756ca794931651c5b9352624448311b26e2549290d36c9eac625e51c9b11110626a8389a89aa0e3a8acab60d2a4848a6e2b292826507434ba84b4819114e52f27a684c78db16e464ab)
(br 91
(k 8 24 0xa9a1aa3959514a49852ea4f48c88da4a47c4f4950954449b89593730e5cc4d88358c1753904392a5d88d895132568ac92329e1f4419192664fca994128a838369252ac44428e2651b2c42ecd927248c2ed0711b2b42543389b2ae46c9291f12e5cc9b9122ca5593d4d4142439393542aca38ad31e58cb515b09527a464589762245592b11b2565a82851b2ea3dcac93d0514656313512b4348712526446c268392b414295a6e21a2545a8f74e4434d557c106114479623544284b89928a4bc114b12b24cc285631341143912a302448989195e42c442a222229c841a0e10a1749a8d52ec2653d0b08fa284449413654d)
(k 9 35 0x2ec8c92b0de4341b664d0d12a23cf706a976979350b31568f87b84acdb3551b12f41c25447d192b636c1f85d24a21413a43a0e4dc4d8671464bc3c87d0873dc3788f9071b619c2e8a325e4443e87940c2441d4ab2e61743787d0f226c34a1aac84389527a57c36cbcab65844655d25a4fca784ea224dc1d50d0de4c4254a111921a35545050a725746c8ef26e4f498a6a1f421c8509d08a254bc88b11e2849db3646c3c89948c25448c8723ea38272ac95f2a655cc783f09214c869612b63bca492b2224949a89d2ac9186f236214508f72242be2ac9fa364642e86304a0e4268510961bc2c86730e4dca09b61491d58d0f25949693527240cd511e41c2ad2323e2545196a27a41c3584e8e24acb184f1464184c85d4db1ee144a089527a4948f90716a3a95a28a1548c91b26a41c26aa389711222c418a3abe25e9d829aca15457d4523e378a293960c22c4a94d07e14c4b88911e19cbb2ae4ac57c6e4ad8674448183aa322ea9789ca8a4dc21a22a460d608e5da0e03a879564c691e0fa388a725628c831471462648b21c2be464872ae46c21d0723e928c792306f12f46c51a8e55c9596a0ce04358727ee28752cab99332ae0fc96a72574bc94d1575a4928919de57c9b93d2624642783aa2216741d0313916741c6f0a32aeb1888892886a6aaf97720641c51a3e2069595611b147464ab92e2b2458350771162a8869372240da33a8a2725a81acbb25443426446c6716a3c8954ac4ac46c6f11626c9b8ab2ae0ce919032223e8a39191121f52f095a3625a9c91928cdb2c421421cad12f1d4c7)))
(br 109
(k 9 27 0x27464a462d44f8b704cd37262818c92c627cab9620e68c817e9e94940c4391916e2644f9aa4ac514266ac9de524ae93b2be55ca98aba9e246c58674f4298a32d64bca99572922d4af8b756c8c8978989de15360d2b2ec27a4e9362662fc4f49d9629ba1e20626695a0a02a93a4d5332624b4378ad92b1324ec918914f4828c910e53c8c9660ef1614c46a9531368797f12e53ca094d2be4148c92b51c4652513309d2cc588872f22249b8bf4342722ed230a655c9d8b71464dc4f8c91424cc9595b2ac40c5d841498a062653323251c5990d29c21a1392744c8912cc9689526a28a9e84dcb326a5244a8572325689715b4c456c6b28e8783989b17c82826d372de8892515653ccf0598a312e54c918895bc53d0d30614c9297f0ee2fc2fcb11232ec5b86b2562acb38ef46c2625fc9989c8c91665189b0b31ac4b94729e86814e95a1a1f9412d60ea2144a8b12a61922a6568e60fcc9837ac6146868bb28e0aebfa320e6a484353725a534b49412924f4358ef26654d3b10515327651c9c88928229ca3326918bf8a30869922ec3f27a6a8298750b128c1d5230762cc1669593212b2646b05d9aa3b8988988ea5683f99e51d1b0a792d4352f15323616c218332be53c519232dcf7)
(br 119
(k 7 20 0x4d86c8bb18cd956d3b27a27a2452320e41436450a561b22c4a30fa5585894e2ce1624f4bb3242368b9ee08b9192c4ab1761923993e27a6a826d232d413918cb11224f427c3391b11e5d9372b2354d38b517728d1f08f13a48cb588b09f23e9d92b26e3545a8994cc27c6480d65d94d1922649d4cc1d92b20a47c2588b0b523d470bf882a465590e13646c8890720a47cc7)
(k 9 37 0x2ea4149795926a63ca289f272594b388b0fa159354b092d236514a096f2761668c92f0b3ade1bcbc8378d658c4b51f41c0de8fa6215b46cad0bb4450304b4b4ace4948ca064bcc1979262444828b320c25a0e26aa3e27441a8e0b320e8f9872b666c4189f12e29c2da9e0e6264a98a34342cd170a34dc4d841cbb22e4149895f24a524a694f28e47c8688b2a614257c2b90523247cb189190d1cc358691161fc3c87d16a2b44a96e23c9b8cf060d1712a4d4c2a8e1f4ae9672fe1d4c7936418732d622eb999b16b22c838a715314caf84c54548c5251f26e24a28e9197e0732465b8ae08b2be5b90d11229c4285711e2b44889d1aa51853c9b2be1cc28cc926e67a362361d4959320678ea2c69a92b1068d92317e5989195313228c6486796623c20cb724a41d2f0b70bb48c8b8d511657c4c8b526e4bc678b321c48ca286f12e22c4192529a524af90d28e47c9b92f1232dc9f09d236354278770ae2848286310e29c8b883a5627c515230fa23c8f89926e54d3b3dc0d3ab26a859a2e2b4a39192b626ccf24623c264bf26a08f2ec8b9924dc4f8b116e16e95a7a2460b120c2b4cf0cf20e4892f2fe8d89f27623c8891710e2ac5d9b21462765992f24627a4188f11f21c4ec83ab619ea984ea2e29c2d837a36276a38519161aa3249b16e3644f98e0bb0a7166398489aa58c4ecc728e678889320e64f8d90d51768f93124653c33c9b11f2724148889925e524a389126a364a78b3246a988197e23c8695726e2dc95a1e10307f1225995b1562dc2ac2548286aa3e5da0e23e458f733c5ac9a9051422cd410ad16616c4f11f55c2ed0d0f70b69b87708199e539470d623c2745d8a31324341384f19251c8888f14e354588b715640c9b2464ad33))))
(br 167
(br 129
(br 103
(k 8 31 0x9282eeb79972765395115125c598c72b68d9331621965d8c928e4e461ca8a5e24a4bc4387d41c46d5f060ce334e62cb79411b6889b133258cb495127222c5d8cb27e4ccb68912a65153d11b12a4149288726620c36c9128a51cb385993a31c838438db2a625cbb0bb3544144a8fa8c8aa85d0fa41cc195b2ea46c92831c83196495590cb2c42cd050834bc2ccbb13d25d170254970e41ecb316b12e488c39260ee8388d9161227183db0638c9134e4fc999831330cc4496b38662cbe91924a2d4988ad11641ca99af22e41412c3d92e12a398baa362c4cb0b112e648a38931165383d95f31d1f)
(k 9 38 0x8ba0e22e1cd1720e2ec950ea414b59112fa28ab097f2e254cae9630754e4cb2364945e4a29952ba674c5887a7a5343e8732e2494b18d3272ad883aa24c419c4dd3931620c5d9250de12cb89632a24c48783d93a22c8725609ea2e5bc3f8a70e6659252724ac3e97e1969f84d97f2369d9622cc09d0ea1a4b59470fe2253d1ec6988720e4948d98e0478f62653d13d2445a8a12364ac8293b12a176439aa1a628e8d95927641c9291116645c438d51769781fca387b32c398918de22c9592f13a46d1f08296727241c9591b51c928b313a4bc31d1f3242644d8bf27e45c41889236494599071161f49589516a47c648174832564e4929622ec5689124c46c9585d86f16624c4194516a5aca38d320a26c51d1b0b120a53898ae69789709941c57c9e9961aa4e49597b2b622c6595927a54d3727e0ea414ad90728a6389b882a5e1a4a289727e56483a4a71887a6621e03aa7a8791926e324b188787b29a58d1112d26e2488c8e221e9c96228a5389793221c6a84650f16a244968871aa224aa9232fc544930a98a9a4647887afa5248c96510a0f6888c90de24c3194d27610f23c752de584bf85f08c9230de3250f2226a83d94e5d843c8c89927663c449232aa2b44387f23c730bf5ac1625f87f0be29d3f0af8deb068787f2e22b44289127e224a68972a6354439964142c51b05da5e9289b9112661fc4d92538cdb))
(br 113
(br 141
(k 8 22 0x51ca28a3a1a25c4892b2645d849923504132caa6225e24c3512f4b42ed1112a1261cc979570829255745fd2313c1cd8125a4ac51c3aade25e5d8972c428426c7d095224478731061744bc790bb3dc5446c95a2224c89791f4144b49890d24a504a39110479762c64292b4bc4b1312829189587925a58c2792520a48c5b1050596ac88a6e5b85c464d2b2662554d12d57c9285da761265694712d24a4b8434f75fc8284ecbb444918569311311d459a6e26248ca393728a5044990525a48877a7e1514c4b497f292514a093328e4b43f92b4bcdb10512f2b44d9790792244589913a2beba95a1f43887f16e644a394525e4148692536c414670751161f43996223ec985d0b167c47c9509b9b649425505214cf)
(k 9 32 0x2e210e2dcbb25e35e9da3e5a4b694114e23eab89329227624634c5b8a7126979694344ed4713b31c4c89191623e54cf7045a3e9f83391126c24a54cb68ad1224c4a094929a5a4a89394bc9e93b36cb58494c09352de544a29392668693d27e5a55b086a8e54cd397f2ae2223552f18e4944c96b13656c498db27eb1854d392c2272b48a986712f55d11049aa64184bd1160cb59411694ec698b1abe2faa38b49415449189196529a5a433a8a16e9293f4ac4ac9a96527a564639472d230eae9de2222761c9532ae678928488b488f13caba3e3bc4cc699362469f88f93324a9589588faa64b8959332a2514458912a64ecf715d1a63dcb49630854952f1232ae514a088327e3dc7788b1224acd50f736c55c4899e8284bc5d92f21d8316625cbda1a3068f84393e1cc45891aae26c658abb4e34c9e8ad98e57cb58ab9b610e31cab9833bcb1886a6625e9d855c872be5ecb19392662894d27e33d2d0a293f2ae564438b512a2c46d97f0a127e564a894126a2a250449a7a164a996b2625b8aaa5656d231ee2cc67891a5e244969394dc5e451c9d93329a514b11aa264494b710d0c7564cf0ad19e5bcae95128a4e49f9472d658c3c933096b381a8bf9334d4950bfa4a7b89d9236ac30692aa628a5449297128e534a493f2665044b9632a633c48a0a2a62829d9675a433c9289ca761769196b4bc5a4318bb13b27e58d9512e196a989907324c678488cf22c33d5747d07))
(br 109
(br 123
(k 9 28 0x25624a1622cc99a6e23c3aa3264cb08d513a0952e62454d25458aaa4ba625a44c5490bc92e9688c89e25ab5895a8a2a61cc588a709e5155f0752149b95111951c25cbc98d41444856893256928958851aa254379470912d4658b70e622492a828d89e959092a3628547131554a69051aa5149aaba0b34dc2143aa66574b187302aaa646cad145284448a293a56ca081de3ea329584896f4f46a93532411e262598275733bca892b0de8d9851aa224929832ca51cac93d26a56cbb15315130a2645a9662c45cd452c62244c49d1754cc5d53d2b62369589b26a354219254bc4cc2ec258cf2825b4968915ccb085d9aa4dcc18b6aa651c3bcc930e4bcad89b0864d49e92b4ec9c898846cc913c9292d0b224424c8508526c2144da560773249599525c4ac4992d4e446c324771cc1265aad22dc46c26d3333c23c9792b2ec1d4649330864e48c92b122a98498438ea4e4968b99325649283a94212b1d4c90852d4b34341cc2be3991b1ec6594720a5ac9d8ad8c6276b689892d0b52b23a8b15cc54c4302dc7354d2b13325a4d89a8a9a5ac185b8a9a5a9c84ec9591b2623997655c28aaf9391965ccb285d1195c4ab9830554ac9b8aaa6226e31895a6a2568289a9325989892b2924f4c993558d0f)
(k 9 28 0x1932322ba24464849a3210a2f85388e21ab19530429660ec7733cb3886a8e0b790a1265149733c448d50972741b58133e48c6984f4dc2cc8f07511e588535471265f8998b114223c3f88909e2cccb12f4accf2661c4448c928a3543d88521a2cc4e8a113258cb387f12623c958771cc2a65cccf4fc33cb708f12d19e59c8c96629c6a8aba562dcc6886a8e5bcbb01cd2d4f45a89b84648f21a5fc9e9374cc2183d8ee0e65f851d5d48c25c9b12355c54d390b74ac51c2fc7734cb119321428a9c8b892e5985452b15d236868852925645653d10e4481a6a99454f4b390d0d8a7a12aa88479712fa988aba7659408d8708e59d230c617c11e4887308e2b44e9661664b811e9ea46604d59692724d431a8e28aa48478851aa2c45b8bf464b58af8b346c16eaf8118b712e27c2b8911dc4e8632762228d81da1a51d330a897e46c2f8b7266959768786785f8cf51d25058c7714e564a09534dc959251425949d9352624f4918bf41425a4e93729a4ecb196b2ae0e66988711951c6a92324a29c246999550234c44ec3b0fe54c54d2b112504bca3616e5fc8ca7a13d274b1a222321922ed1b10e4f493093414ef))
(br 123
(k 9 31 0x4c8568d514e4b48b8869064d89127a5648391921446c7323e136878509922767786f10e2c420c8796e19e1ec4389919254c498b725c324bf0b72665fca392f09954c4393b4ac354598b73064cc7793b27a278b182b4932b22d6a2ad24d497849b0e0755a55b12e43c6555f10e12f46c831694ec58d830c0a5616e6483dad22566a96f0754644353112b47c4ed2f16558cae84489d0552c4869792de0be8f8afa5e51c12a6a9191623a85bab60b74b477a2e4ed1b086a5a4bc9893523e47aa60b49314ed1b0912f2274b29192e22c4a295d2da5acc1aa658c2f249a5e08f4ed0728e43d73096a1a5c48d96b2b2534b496333657c83886a1e4bcb9afe2245689510a1c4930c616caf90f0f645c2382305e56c3796317e3bc24cb99630b74c49787629c24c9b15b21c4b04da5e0f620d3b20e494b98ee2a69e84984d8e659ca988333c21a554b294527a4d4c92ccbb12d05ba1a45cc69552765452b1360b145c3e9732b22b44795b30a355690ef12ca3858a4a0bb45d2f26e47c8387718e2645accf27a4cd390a99624f49c88f0988851aa5142a9592ba4d49c86ca2e4655327a266878998950d4bf9692dc54c7516113d45c9291b4ec276998860ad2aa18c8b8c92dc4cd0520e4f46a89121e4e4ac96b0ea51c4f53b5cc2dcc726e1362444c5532f61ec1ec770c64f441899a3259c8b99e25607312ea98d545c3b8cf0665e4142399510ea244ac9474c49a93d05b49446d0711743c46d370648e63d85b98e10c6f0d524a46433c33c631368d93708651c63ac60958d51928baa6464871172cccb)
(k 9 31 0x2546a891a0a4d4918ea2ec5b8c909527c355590bb58448c6aa8a20c236679812de325530cf0ea48c4889f3641cc224a10c620c8c8284732549189f2c4cb04727432c870b143425493133162978a994521a2664ea728388f27a4ac1593644e8bb0b746c2cd0d43c4982ed071060e66589594e2469d85b8cb1ec434b7a7e0e64988796f45c4f827a8e1452ec4f9392a64c49d92b27432d3d2c41ec4ccbb4bc2ec828671062a21c8751662445a86313a29c9d80ba5d96e9e91e6980e63d89f2c49b05389d34c5656709e22c8f8932364bc24a698871aa3248ba0a26c6798e0e61623d88daba5f816e699170bb2746c87311e0e64a91f11f4146493b11627c6aa0e4446783992f21c9e8bf1362cc9592e24a3242ed0f0714449989116a2768388b8921764a83d8f221e9b8ad0ba21c1c5232ba21445c8387b1264c8438e60b145c571162dc0832ed7517e4949d81f4989260bb54caf96e09e919170bb444b146c0bb4648b92b2742c53722226c439231161749f20a354ef)))))
(br 157
(br 129
(k 8 25 0x11b34c1a63544888b51d37063a1e599390698debf829cc74c413a6393924c5fcad96a4941464bcb136c5585148794e4bc5992532434cbb20e43c9ea5a28e8c8a70b31aa31c58a2e61c4b9491075fc5589eb1644420eb295b21e51c6aa724c445c87ac22ceb78aa94154caf88ca7e12e41d2f2366789692515650428a54c878972a267a3241445d3d2224c4af86745981e4e4888bb1264c49293f32e18d5b11e26c91a6613133a5554711223c6a92511b2664bc21d2511e25d071422624649911b26257ca388712f504ad0db4dc494989372c655867a7a14723258ccf4444fc20e41a8e494b108da5e2b4b312f12a46c6d91128e5d823d252aa9c82aa928894bc589472322ed0538c26e878888d538d2b)
(br 119
(k 9 37 0x16f46c2c4554a396312a9b9452560974ac9d34c4584b93613a4184c92624421e4e93e1b64953911b1748f89c8389472c60a6959335acd383f1ee12e4382852b55c2788c92341c488889b646ce30f72b448c9990523e4b49b88b23246c4b90f22e26ca087b1222b46991e08f93e4c4928931b648d3928a4b4a893f2ba0f68284f11e12e4e45a95724a16a8b8931d42565884b11e605190b141c2c51b0b120c4895611938c7307b93d2c651d2323e4b42c8889a6464878ad2362d4c715512e20c959472b243c4393922241c8f9170f64144c89527a27a559aa09596a6a8a121e2324f91120e45c8287193226669871a7a2544489d0f647ca290a2ba1dc3d9530fa2ba4ac8b92523e5887909231c2c4a2a362844f448c9e89e7b8ad8972ea4e812d1b27a4ac7308f29c1cc5d10613d13c8d9362ce1b64951b1ee41c8f9174cc26a7b88d93a0e29e91f25656827a47abaa384b4f71554f4b38830f647c8516f2ca22c878959ee20c5389b28e4cd393241449ea5643c8b88b0a24cc8c9072360b61884a8da514319650965883d8711642c43d89d2244454704e162274391173dca48b094526a1ec9303a9112c4498730932549f0550e623c7b8491a412c4e4839332624aca391b21e20c951ee24c910b1222254a108ba5a5248f91111423c8b91b1743dc0542e96292823c954142ac8f84e91f2aa38c5588b27c59d3d09f2849890558c46c7b88911b4944882995629c5090536c2742754512610434875122114a988f2364283d84b9561563986313620c1eca12c612242882a2e11e4983887b1265889f05513528a7b82a90a4e81ec9105a2e8298ab0631568b8db0a25b412873124c911b2b4bb)
(br 113
(br 131
(k 8 28 0x2664d41ac86aaaac9471734d5391394b451c9a89320c11cbb1830914bc9a98112a558c38695a42c55b2c2272a48a6a0a5b4a2855aae29ca08ae82c50d28a9c844a3e3163886792220a3dc8509316c978bb0a32725585591e928378868b10de2845699f4b4b48929ee2542ecab20a4bc27d1f1255742448521c4344d5812ba6a8ab92d2f69b85884793a2846a98111f0710ea9c92a6ec2d87bb1e4149b84a90e13e2ec438e618f2ec358a721432c792ba2b427cb50de24c63a461560e232d2526e18c5d9330930e44382ec7710e4dcc19692d624d2d25c32c6a92f12a2a2589692a628c254418a308558c5388f1622585d0de4fc0bb564c79476dcce88511e354970fa24c638b519e8c80ea9c9622da434c725e2448c91f264146678b12462ed1b)
(k 9 34 0x4dc98a8a9b9b6214ce95d14666c63b060a6d691912528aa38d50752325a4c08b318e57ccd92d1aa58d7513f67c4fc95322414b38b78b519e51496867a3231c58a5e48c438ab15727c33c5bc5692f2b22cd372b64644fa2213e9e824c5884b46c6789f1466050d09aaba51cac93d20a9984889a848a4a1229e93115a44461c43b06ae89f85893d33c658b325c09759c914cc27ec18e60599225a49a899162a89670914343a848a6660c1dd3f15a13e88856a36b785744f31d1f12320c20aa89692c659c9289d12f4cc54547112284c196d2824d44bd0d2222b447cb123615ca292d2ae29c6d9761952628f9814ac4b4978cb0988aea9a24c7546ca39331312568f88d8cb23e4ac4e9410aa2d44a89128e5ac428de2565186aa925a40eaaaa6e12b47d050ca8d546c8fa461aa9e824d0d23611b2ec8f27a28ca092b0d65544485da3e21448a4a12321cad05d92b434568972d64b42c4a32464f89891b26424a4f98e7b8958495632ba69c4897319e1223b95109157cb48931731eeb793f12f31c60c9f95d2d259d472d68f8a71a65049688fa46256b68b190d4c43dd571114ccb2895a8a52539))
(br 105
(k 6 20 0x2721623990e27a8b9872d648c97b261621629c89113aa889187b10eae8399831362b25993e07a9989ba8e1112cc4f90a09b2c48d8999664644392b36c27c8b84fa565cc438a711e5da1e24c55967)
(br 123
(k 9 35 0x4e49594106f12e23c47d3945c22e9592662c4ad8326214e96866d1f41c24d252be2a60f63599b0c668c238a728e63cc598301645c4788346c2be46c4797730e63cab92d25e45c41aa68784990d0c607ca493926249424cb108f54c4195f28e15c8795b27a1ac3b8a75cc25e589360c625646c5391f1ec4d96b11e25c96886aa615caf97359c46c41c4990643c9899e5d8ae9462d407a5192f0d21d4a399324a6386784294629c8f88f0ee59c318974dc27a37aca868d90ae2b4a88b50c69589596212e829312f622c47895a6e41c4a95f10d47d532d651c122868c728e5a426e47d5321c5687727a26c4aac61632145d93912e1dc8ba1e2d212a96ae621a45ccf10d19e414638679065cc5a89710a2b448a4a2b21bc648cf28c43467d531311924944894733c9a8a323e8d99623e1452e60c61dc8b8d64884f4d520c1eca10e622447c8f2ec5688392a19247c8d91620e47c870ae1bc47c4ad0724c1c44796f22e4144993125620cb108d9aa24c9b16f4943253716a9186789189191f43c4a8b128c8b8972564c812c58c7709148c5149507333c495690d24f49881d47310a2450f1122844d835495162829762d458c8f94721e62c49a2e20c9b81c96f1aa4d49293d2624dc1798e4f84b42850d20a47c1ed3d14719e8b88fa72494cb11b28c354a725e2644986313e48d3306dd2b2361d4b394d10f0e47329258c2a625c47a1e9a887aae1aa54c4791b64c55d6f1220e6278aba6629c1cc931372ceae89590a26ea084c50f29a4cca0a5e1269284ac731461ac3b8d188532a87839a3621e2a628d1b28e47842a5e1964b85194e0e62d4c088512e33ca992619e54cada6611b4c4a695b5745544dd2b4950d0c5a564dd3d13d12b2c52303996330228c879534dc95843d2b2844b89f1264cca08952624944c89b41448c434879234ac5889311e5d828c969530b132d2b0ee23ca4931266494499234e4db)
(br 183
(k 4 11 0xad4bcb3112284479234dc9993f2ce19686947)
(k 9 35 0xd513e13e54cb108792a1aa5d9672a65148d9964f4a395d27251432c570f6494889621964f854ccb4342552f1922b42d4b311b13e3249291924420c4a8b10f229c2b91b27406b1ed1b23256c9c89513a09c978d50ae2cc2cca728ccf0a30732c46305190746c990b381cc8fa0e4c48c8712545989133c4f8490ae2745d90527a264978de12a23611f1666591b1426a8d911e434a9a1e4144e8631322c49792e06591b116254cf11e1225d9650c628c43d3320a464588ee0b32324bca0ae61cc829872222c49715d51c33d3f11229c2ed6724a6d864833cdb43c9287b20e19e574236ae96221eac82aa2246433d5720a59ccb16320a22d930cf4bc43cd927a07b33c5390725c12e5750f54c60d1f0cb0aea1e6d9932ce4f46c84f20a25cb34dc1471512c421a9c89526a678bb32c4b89d23e23c47d5321e83892a0a4f436c8f89913a25d1926244427c6a8971423641cc9923e5992f21c21a6783c89526e4948296527a2844f8e658c254488a72ec20c5993a47c0ea6791120a2849b9391926a8a990e18c4789913746d17065828c8689f1324bcae99e9b87b1422d45989d15146c32cbb11e09b8e645ca389d25e54c4193d12e36c5d99e58a1e4d8a8825cb32d60ec2895b2c62c46586310628c21d7730e12e37865b62224cd87d43c8f87b2ce21e5388fa7e12e97865a6e364a39174ac28c8f87321a55c4388314e56c8891720a2c49e85726223c4d92b26e2cc9303544f9764cc449964449e93911e2cc3988396724a57cab93711245c378572221cc3d8b346c5fcd914611e4e89b1324fc49a462725744dccf25e4f48b86c9962ccc7046c8c99e27c9692a13323e24cbb2c4b284f946266ad9112be2368b8972c64fc4193126e21c8288f13648c9589989527e33c4cd17122414a49252224649593109e25c48d1f11f5749b832448a0e23c3187726e20c8b9112468d96332c28cc711723631d2f1b24f4ab)))))))
(br 162
(br 78
(k 9 29 0xe32c4428b315634cb88999b61ee4952f0990712c44347b19f494438a31365ac7793705a34c5592310d2fd2b0bb1446a86d92b3243bd3f12b26e29c2ecb327e51c36cbf0de1623995b1b20a736c49841aa60164931b611cbb2cea985d9de9592313629a5f8429461225984992326e51caf95b1bcf70979472ecd30b1176214779c60a992e604a493336c25c4284f0ee1ec1082f2be354259232c651c589ee4c8998bb2ad1b0d519234c558b311b3bcc715b0db1668d8a39c620c9e93f33c494648589a64cc2282ec929ee504bea3629c9b8919565944c854d2d246604c99632664dc9f94125e464d509f2cc4cccf18e8b8434598991569585f9a636c1e48b9652b6324ac8bf28ea68959c62d29a8d50ef4f4638cf2629c857c9192f162544999762564f8b326e13610a4bcc1a366785897e2641122147b0fa5444e53308e27233842a8e1ee4787706325c3789e90e11e3250d07d2c44f44b8bb2fc0f69995b10e4d44acf70fa1fca888912251c5f9322b62eccf17110a4d8ac9632662b2dba6e6d84ac154850b126c679511226d9191de46c5f9461760ee4c85722e2c421495147544538870552fc2ed3534c48c6998e878154534670f61644897607212c970b124c4bc4f11e1e44e4a30e309f2ec870452642c4558e617613cb58970e6778254b10aa265170b1096244878a71765f8979aa2b621a5d91b33c2ec8d8e33dc4ac3d8a10de13c3c86b13228c8d9171de34c8511723634cc741c265314bcb12e251cdb0f615143c439391544ac931662146a8ab1311666394928238a9294d14745c51d070b34641666a9062a28d85f92215636cbb0c72365348b92b0db34c1a8951062ec4894e28e6481ed0f24a45c9e93f1b646c5999e2322ec6d85647b1764650724a1ac478c913648c9b92b4cc22433d472ca1cc9c92b38d03)
(br 134
(k 8 32 0x2725889692b544e29230959ee4282109743cc095d24613c3989a0456504a09a1c87102a3644199505a21e0731f49c99e41c658c71a62367187191b20c2149314e2366c89588510643c53a4611b2c4b789319638cf704112c4509b25a6482dc7d27234caf9472b248c878bf18e32c6d84290f30225d5110e0e42682513e0d4648b208a348214af92b2ca48ca68c71c64e4698870923643389f1f4559122ec1b64ac698e359425cca9ee4649892f04c88ab78698db25e9195d0e31922fc5590704a504b493125e5d82282a4e41392de2649196260467838976214451392ac6051b36a2b24c4b8b420588fa2ec45262bc89c82ae283e9390d46d05885d8cb3dc4515641c4c8b32b22fc639231a6365170db1c62246c8bb15645c3686924433c5d8151514d4550014792461cd712c26045d8890e2564209b506a094348d91922442aa4a169594538bb1b22c43699526a154a1)
(br 146
(k 7 27 0x559c64ccad89308a2565b89f28e33cda8c734283844a364644dd3d22e05b8a71b615438d231813bc9e94704545c084930714640a962368691ac4793111723623645d2b2aa4648389f17d224489322cc22e2149e96e162558db12227c4c85b14e2cc4394227a3dc5b8db26638c41d4719e20e9c8559221444f86a2fa6482247927a128d9)
(br 135
(k 9 28 0x9546c162779372ca478479220ef2ecc913227c25446d052246549c8fa23651856c9514627c4c84941c2c44d4a99592324f45088910e6d9052be1628b86d93e2326484a9de162838e62cc1bc2ec3e87118c8b93308f1ec3489599227c8289120e25ccb069a2e4f43f89711628ca8a6e48c2b691a621b69789ca0e464958bb2c427a8b89ba0a4486910721c488398db2650315d2062fc458a30f6162254cb1662eca709511236c2ec7b10e27c9b89921436c4a8ef09140cd506a95d4cc26a658ac91b26a96a6e0faad848a061628b8b2a721aa41856ccb4f497883a322362724bd071ac4dca3a622640f6658c909540c4c9351125389c93554c4644bc2c4cb07336d371395b4244bb26c25e1f4992cccf09188516641c992a646c448cb0d621c5b89f0aa1f46498e2560b72d629d230ef354a313625c5f8c099e2568b899a324bc2d654c779672c69a851a8e2628c898abe1de2fd2312b45c97a36256284595170952c44795b1355248c8a9a7a16e98895ace22eaf89193151c4ad2f0d527c4accb19e5d854d2b2664f4af86a9462464385d93e13e4d9471072b64789919e4bd3905187310a3bd1b4dc2724a83988f27242811e48b4abc8a9939154268d2a3612e3e8b9aa21392242685160426c9b9322b62c69b89b92e3bc8c96226e10a9192f5742241cd2b2ec4149e864a6e60432d310735445d84d0fe264d536c1323989a99e2444796608d93d1ec9931cf7)
(br 139
(k 8 28 0x13d32d470965c49688529258caa8911693242ad0713e2dc5d86583e90341ccf096a7a5946493926e6a84e5030b2284c18c92c627c2b95326e9785891e26e1629e891132214499071761cc6aa4619626632c1ad2d41c9f92330623c6492f46c06a658ab2a620c4284b25e244aa8891265249e88f1764d86996627216241c8c89940cbf12d0894152b13916305891221c4889917ea993d2662a62b89b15346c12e8d9269588da5e27a9189991e1968c89596633cf7050a063248d90731c1cc4a88928e2644784b1762444f8f719e2cc2b8c71564f4d90a113616246cd309e9764b49c96526e3643d87d2ac10e398b216e3244287d1364dc9191e354ef)
(br 141
(k 9 26 0xab0cb08936c638ef282464c912b17620c1289308a2249692f1ee4dcb102a8f22889b86b33c2245910508a122ae8cf16e2fc47a6e2acb495323226cc915d20c32c67a0e25ec98c70db34c4dc95867a8e25c838c740c574ef0f72464bc458db12633c414910d225ce31f45f4206588c9414978ef1054aca0858a621225d8f725a1629a8730d21a81b69b99240c538bb0bb094638b71a638c7786320e4649890a058aba16e41a0a2445d8b318e34caf85b992192818369b61ee3d840cb10d4a68851de2ac1552d0790d29894209599241c6786d99628c4c4bf09338c19e96a063bc911072063bc919331e41295d0e62143dc4d2326a833825828c6718ec0871326a88428b10ce2c96324633c2140892269451c67a06232ae87b84b1512921246726a448968488c716e4cd3711228e838cf2e23dca4873262bc9321ee142959b21962dc6940f71b4bb1de4fca385e1142d93712b28e41d0308325ca68989322462ec8f0551c4b1041a062fc7b8731f42ec690b71e44dc4c4bb3642ec2ed0733c2dc9590a2062acad92b25e48c998bb1de2fc7b8852442442dcef04640c6d8f713224c4b4b115533cbc93722495)
(k 9 34 0x25e504969351421c4e3302544952ec9f95d0fa12a9b8a70953bc11539033a0a2a24aa5e3bc3e93714e27aae95f2b260ce31371cc26cf70b20778da1f50520c57447a6a1565c53909ab4ead85da5a58838c7328e2ed3105d8a126e28c3d8a70e68290a17f1613dc5389b2c634c3dca327a54ca393f25e82858a6212a2c4ef2729582ac3924420a698ab2fc27251c959c612b38cf717e2449f9320e32a21449b8711563bcbc8b74143c87d1465941284d165284539391326a8264851aa5982ace315d4dc72d392a656c41d2b2be4c45998314623c9e93f32c2f29b869a0e132538851aa41499a0608188529c598bf1163649f93220c7b8ef08941c1a65093e2ac6a98e095067264b717629c9f85912256c6585397e4e49789c9626d8488bb13708f0f73bcdb3021246a8da26c36c550fa5049693926a55c598b8a564fc559330ef2c4978b72b631c6599209197633c910e31deae82453325c2ac4cc6d41c1b6264914ac19c2512b1cc1b4510db13e13e5b84ca0e20c658bb11e3bc851aa0992465654712341c6d867a7e4f45fa0615f2467b95726e1fc4c87797e4fc818a399e2ce1ac4ca0e4a82542ac7d20cb790310533c8393706a1de41cb18575234dc398ce15d0d64fc698cb4147790712e4f86591e0da2c84a9765882acef11e0e25893f16e29c6787b97632c4dd0304a1cc638d532519)))))))
(br 129
(k 8 26 0x9e82455312e8f85d2b61964bc4298f0ba4e447c991067189e89ca3e9189291f166498928e329c5649189514e2745992b13224d3315a1624bcbb04acb14bc5d8cb24654d1b0aa9c68890f0952ea17e43cbb0bb38c9984e8e32d49290536c23e4e4b127e4644bd632664b4959610db43cb78879a60db43c8f93a25e888852aa0e34149951c25a7224c2e828c3da3e3e8cb0e62b49292d0658ad47d5307b1bc4bc872b65844bd1b11f29ca096f1060a338c6582b2b214eb19390fe119196558992c2b3892a5e21d3f0aa9c64fc65a2216325a24caa8992e62ead393916a1dcad87b14e8f93325e5bc4a9612222ed4706f1c65988fa1e67843d470b34449195317e49429c5998b2b61645a8ad08533c87a3e19e47c6b1472322145a88321e1ec9b0ab2846591b11b38cc7)
(br 123
(k 9 30 0x9992f13651c4c8b32b636cbaa1a354439c936e6945d9350875bca4859aae58caa8a9a5a2741d54113528c97886b2a4f52b0db4dc6785344b96a5045d5332a647c33c4ac972a22669b94712b5bc63a0a1c631cab9a51469785a8750c7264850aba565d8568854b44b49b84ba664aa322b6362435334941c655d052b62c46a8354568a75445092526a20a3995b2ec5e45cd1924a2d4589b623e2cd7f12b28c2cc2ecd5146694ad8b52aa4d563282162494ab91f16a56cb08d54cc4e92d48c13e1d442a3247c6a9352aa494508a895aae82dc27c5b8510c636c9695d28e214bb12b32c25c2c88a27a4e88713233cd517126c4f4a888f266564af94712e33c65ac213a598a38b331c56d0d2922669ba1e2462ec48c48cbb2561227197126a23c658b36540c61a4d509325465891aaa22c778c716a2cd530b10e6518ad15308528c9909b17615f29a1f59512e1fc2695d24624c978b51c626c4290609a354589420a14aca315a1464c851a1e14615aa992f364b70bb0d506aae65d89918e498972bebf858995122246274589765c41225daa61a42fc9915a3b825c1294d0b22c45985d0b123c4aaaa2a63552b0a99261444a95a04c96658c77266878ae90f0d42d44b1550b143c7314d12b2ba5890f1222b4a099621e5b8a68b30ef24c4a95f08b2dc928499aa29a5397615a4d44a84caba519b616f1532cc7312626c9784bc6595a2785690a1b6a689aa82166214499220a626c9992e2b65cc3797f12625cbb33d1b09186d9553bca38bf19626d0f0d547cb889319e2cc9292f2c62aa9594d1c654d39)
(br 119
(k 8 23 0x5b84ea5625639a3e1466d8d90bb0e620a95a661b6278c714d34c16a8ca8e08c9c63551f13620c488b51a6428718db56c9b85393d0ea63cb189316231c5a99d13a6946c92d48c0ea5a88f18e4f4ab8bb26e564be8995749c8588264284e31b6ab89b1462142dc951574e52b11e17e2c52304a93a47cd51551c66384293534c27c4e46a85f98e564c38afb2a918bb1a655d5d08b15b30e54c4e94710a91a6e12347c9696a888888b723e4d436c9726e54c6995d4fc36c28e9c93a13a3984e97621436c439aa4144e44589b13e4cc3988f2645b84e98e2229ba1e38c970e63544989b16e26a878830f60c0aaa2dc498835744e89548c25cab0b156c25d1f0ab1625189193317b4ac4f16f3641d49118e08313c5189116a31c4e87f14e354498732fc2748505b962654a68a11222743d8ab2ed1b09186ca363a8b72662362ecdb1462664189993e27ea395910e4e525)
(br 156
(k 7 27 0x306878599765bc3f88736cb58850db34c4c89999e27ab88c72c64ac558ab84c95543c6786cade58d2f0b316255d8908a354ae99931a5f4429711424cca489d38cad8c725a2fd1f0aaa225bc638d52922223a84d17e34ca896310f4ac978ab2d4444978c715658c6aa7e4344cc33c999b64348f96351c5bca3aa62c6a6925)
(br 99
(k 6 22 0x16b27ca395126e2d492850a0a4349f89b04f2dc6792f2b61262b51b14720c26d0f027c992141e9a60cf38cad93f1052b43587b1963988caa613a6a8ab)
(br 95
(k 6 23 0x27a2b69795b2ae5346a88727a4155110f65c539b61a69f8978de57c1d5530bb2ac36d371375bc2ec9309d36448d47091aa2354a98871564dc6c9471766591f)
(k 9 31 0x12f067851a46a88aea7e52432d3d2b227c1dd2f10e15b1664ccba87b0eaa894927e4bc9e95910e5385d93a19e27c538db26c36c27d3325d0f0bb1955cd6f09526a2c4478b30ca9b65ad0f05fd7333cc787f16e23cc189b4bc43cd31592aaad88712612643c999931a68885a93e36491a6e1232ed471831334dc598a313a21c9e94747c09a8d94710e23c8f89d2140cf4fcaa8bb1331b6a8865a7a0cf1469989927aa3859a5e21c91a1e6a8678cb2ac3550508d896aa22929991916e53443cb320a6044d8cb12629c279b6214559472de47d2b0a393727e5a8958a326e24cb792f2b64fd352b2504a69950db3550d24a176a9855836d552e267cd697510648cb3a364649e9531764ac2dd5d0cf0751aa428b71622ea5d93d0bb4d42ecd330e2aa9f82c51b20c0969195a27c55c5da0a1623545588713a27c4c9592f25c49e9874444449e89b51c14d1d51b2d455553137282214a498331e135a116e5f4da97929a8d8bb2a23642de88a7a2224f95357446c5aa5697867975222694b38991622d6aa8518cf5745b883256524ab83a9761cd6312328e58cb897517654c958a36049688d91127e9981d53749415a9b92e2360b709933c58a361625da5e29a8c93f28e4cc445590b12ac9185651954c1268d8b711b284478ab0912eca88993543544f92b0ad24c5b9470b7214a313523254c3555515a544969231224384e9750f222c658b132a54c5095526a60c9189115a4ad3d24a0bb04a58933392244ac82e8258ea33c3789316ec685189e26e1d49995a5242c6bb9356842446acbb15a094391ab2aebc83b82e8bb1264d55713325cd88b1a7e14227a7a1aa13e5d8ab0fa2c5510588b34ac5588b2641325689f26e1d44585699e2ec55d232a239a0a8f85d82ec752ae2645592b5045189d19e2dc588d92b251c3c88724a54c9f87312e4b4a8933434e3)))))))))))
(br 147
(br 67
(br 99
(k 8 30 0x2688f11f1a42d8430b54dc2ed9b27225ca79472c650c879aa8f8a32764bc47d430e225cbb1562cc2224790b11a4e4a39050ee56855ac615a9b85d86ca224da060679464bc9e8530ba1f44648f40c598771b258c8290d20c25e4444b9aa5f85996e11e4bc5f9592168b815342d0f14651c4199e1fc5f93217625a5988328e50cb1a961312064e499051a166349c89d0ea1a43f94f13650cad17e5fca388909b2d48b8f2166458558b348c2744442341e4b18e65944e94707913a4c892a5a0b6504a325e8588b2465688928a4348c8bb38c40c10a5b89d24a568d516a43c459421462cc4d96715b4949789291f33c3e87921a4f49b86795a48c478b714252c458ab32419e7193b1b2778858d94fc4dc9f)
(br 123
(k 9 29 0x2de54c42c5a99e0a73cc3b826cb542c9193b2564e53709b89b2d4539de26e284b794312e26aa98b111e4e5070f326a398519aa136a28519c617f2d4958a114e164478430e64e46c829d392567184b4b52964ac830e32644896543442d0502844d5072b4a30fa23c8699220a1e6a988c8a5a164093ed598f2c6464958c913636c4588c92e79a6e1cc1b27991e4bc465450db43454c5087f11642c9597f1064bca30519b6ad86ca4650c0a313e6d9934dc3648f25e1ac4595b1dc52450cdb38cb312b1c64351f0718a10e320c9708326c5389f895a1633c9795f2a626ca312b4e456c1469fa5652c3497941c21654c8128e26c718d5272b1825d2b47c4788b0971421fc4792f292164b190b2cc2852303f9c647c9f87314e23ca78a1246584f301e4812848f8d511e82813ce314e58cad93127a26c599231165848588f23256854ca5ab620eb1892a1629e7982795a1c65991f364146959925b88595b28a4f48692b03fa9e4b92328627c538d527627477a2e20a0cf41d3b1454bcaf97f14346450cd52a616e7198f06da86076479532764e49a93d2bea4828ea1a76232a499d2a68b8ad8e31dc45c4654953c464a994f17f1ad2b0f308545c464db24638c5896608f4950b041434aca4293521654cb788c9c6bc853420458a8ab28271061bc928cf26a4e4b492f43452d3133a19d6f2864e4958951062de5b907296296af8429922569a841d5f276c1848a4a1531c61ccb711950ca589511ea7895afe0de26ca493127a52c4e93b2be6a8b30e316e41c648a724a5ec9e8b32864652f0db09d434cf0a312f50cbf93e45c19ea185f0cf52c5186796627c4b86b13629c9893b3cc38c97a4624685a5a1aa54c3cc5359b4648694b16627c4148cb0e0ca4ed5f47cbb)
(br 113
(k 9 35 0x6c89e2847782b4b110258c458ef0ba1b5831072acb699928c26a2b50724626c9d0a351c4d52b02b5252c4a710d20c2749913509aa722b44d456a16264958ef16551ccc9460da5588a2161a4558a726a79814e5894620e4e92326a43479a8a06727475067a2240c3492b28a4344584e9562848392e14e328838a711e4a8db0a13543f8464a30a71e4458550ea19c9188f12e4289288390a106519230ca354ba9451560a128c4d9112469c88fa561465244d4a13cc28447ca321a4acba9251aa5147f18715a1949e93921a51c4d84952b086214444f32da51832aea20ea293211f4445592515a2568692e0fe47c83a32254b70b199e4885884a96216d0715a3642689b1122cca9a5a4f49892b2c616e3f94f24a20e8688528e20e4889d92e1b23398722222c2543f8ad36c2dcf30b125654ca38a31e636c48c558ee2149d0ab26a36c458970fe2dca794313628c599392564f4988a721a51c889aa11923c9c85d1aa4f4929111664c4a183fb1e20e9794f25654ca3a0610d0ba28cdb16e354819190aa4ac3388b16225c6f0a392a12c5585d0e23544786708892abb84aaa612a799431462cc4e93b0652765693112261c4590347cbb)
(br 121
(br 119
(k 6 25 0x2c44f8974ec54cdb14652c4196a678d509558436ca591214b1926797b11e20c359611115bd7914211653867a8e3644c4508d511e4d858a7a48ca292b21e4148b8ab)
(k 9 34 0x6c84794b10628a519192dc8f820d0b1cc5587f0ae1d42ac6b2762542dcc906c96e4b84c8a316e5144a8c915a53c5594e16245822c4d9370ae26e5388342c4b93b24640c8c9612d4142539aa14643c4b8c92452d2ea62c5892f20a4949c9412224ecbd8a30ab4c4a786b106276b09191aa5149e8b693648c4b94b27c2065389da7a19c3f89b2965d445a861564b4468ad1622549f8a716a3246a91945c26d470d508f043d43354a71462d45994b15a2aca99254b4b3845c9a93e2a88b9a10de51c6a9112a64f50b050ca70ee6a91613e2ac879b211e2cc6713d25c4b4a290f23262cbf89727a48c3f86729658c22d61156164b71530b796e50c4795628c54d0f0b71bc64840cab244828b10b725c5ed870328950ba2357516225c8894f2ae4f82f6aca5a4e48c88d12a232b19492ce414d506a94e58c5b8b795a2c42ac9710f27c355876643546706512229c8b47cbb0b71172ac52c7f10a2344c8730a74dc9e853a8a35420cc90a722c4889f4ac08c963276494829765387729627c41a7a26c449372561543387916a4fc8890f12e6d81b41dc0cc0ac6f29c2d8a3a0627a8b94b3548885390a27a4f8db2ec5088c96a17633836cab2b4298076538db2a64bcbf94b2ec918ab28c29c9b08f2c445c8f92e20c4c8d926e4ac9d0a990f0fe354398911161ac4f83797630e4794709b5bc2325a94ea18b71672cc54d9713d2142b50516328c2868788f3642cc4289d1aa8583648f081a3236ca484d1b25d8b314e24a8295753c6ec4d90513d3645b1832622dea1a220568fe0fe518a711a2645893d2cc6d8730564b32d49893d14c4b85893649416a5393a1b28288292a0e64789da8a2ce8c8318d205711e588911b652c5a8b69b82748b0e62c4388ad0ce40c2d84b332324bd86b16e2166a8468910d52544e9871665d8990733642d48181197626e6c86723c2326a93b28c22c9747ccf))
(br 139
(k 0 0 0x0)
(br 85
(k 4 12 0x17e5fa0e3543e8a121a23c598b716247c858a3)
(br 109
(k 9 31 0x91877284ac94f24a5248393125a1fc4586b10a262538cf0ea2443495713e858950b184f26e1d448a1616c4dc9b1160c6bf887a4619e2c63393e0ee0ee16d0710a5182da7221a3554709f10b20ca71072a62fc3189b1fc54d192d42d5430839461c4338991aa4dc5094528e8185385a90727ca295312226c9297f25648c8c90521e284ef0518cf0be20c48a162068394313e2de7790523248ca3833cb543c41c778691221349886b0ea22c5baa656813a5691110a104349451162344489133c3f87d21a284c9033c9f27628cb5142514ad94316e48c1fca70ee464b306a9450fe224988a143c828852322dc5985389119e2fd0b4f43bca190d2a628c5b97f28e284959071664b8a186f0cf2864c49d0ee1fc8584449d09541c8c90d0e243cbf041a1695842d0727c5145f1392624442750f24a464869530de1fc254cf0e2358274bf4f450c43ca32cc1a48395a10a2b46792e107254b709e85d5bc8592b16e2fc6a89f21a17e838b329c40c5f90f51cbb)
(k 9 32 0x23e58c106839350de4bd5b11f08305a8b72b62b4a991f0a6b19464d5070d625a5f8418ad29c13e269164dc2b2364ad2ea4346a88b2cc05a9469bb1a354458d913e5bc8694f17e20d1154c4594908b13e5a8670a32dc9893d25e1326a9612c62c42d8950599461226a89529c4e85997e25e5d88343c20ca985313229c2ecb51a50b10d4e4a3822c598a78b32ec54d0f42c828b189e29c8c93625a05e11c9e96f2ba1bc6c91128e22d0f10f47ca096350c6bc9708f15a63c9e91f28e32421e5a8ad22224a6493d05b41447d7b28e42ca312215954cbf10a16a6a8428c91222648f96614e268538d205b2c45f856a166c82cc3b0a716d6f0838b32c45f8599162146ca8a14e2fc598d615a4b88c84e9750b211d072c64f4c588b04b1532051f1192725048290f28a5bc97a8e11e988589071ac43c29e47a320a33551f2722328388b08358d430b520e2045d10723e6486484795a598494244d5274b29050ca684b48610ac8cea2895092364348b51661743897e1aa2de9889c97e88976818ef33c95923))))))))
(br 72
(br 93
(br 103
(k 9 36 0x9d0a30e21ee9d859a0625a08f464a488d0e24bd9b1de21543179096205071034cc9aa8a28a5f89690336c5d4418bf16620498a1e41440c5fa3e08f12a52423d075148b08b13a3a90b0ef58c2e896985336594a386b159414a294110602742cbf0e22cc10c85098b4666c4b9470d62154b0b556c978ada2e50c9c85989d43c53c87a662929d8ef1b63dc1542064693a2fc82823d0322c268478d236c7ba32a988f336ac84931e4e49e95b2d651c4d9171023dc318730823bc9d86b0a79ee7996326611a56c23d0312a3bca312d3643bc3790a28ea193511936c1929690b1b64d4a196341c2cc5f8a31de41ca18ba2c63dd0509d06f206518a290a1750f5bc36c1b626c9e89a2543785a93a23c810812b236ccc96f1431bc1bcf724a634391632343dd052b40d69689d1464f42065189521e55ca18f30ab2742a8b513e26a83a3e2b238885ac610758d051162867b810747ca794140d5921e2d44b89f26251c9c9350e65f85fa2e10a16c9b35447c5f9431475bc5aca394540c4c52f1490d0a92429ee16a4945d1251075acd910736c146b793117e41d3514145c524839aa1b282828d532063643184a94f204b184095a26a268519921a44946c8ba0c9534850bf3540d23794d12a3549a90b26c07cb34b51b)
(br 109
(k 8 23 0x8190710246c419190c6414798e310a2b42750d1461fc2fcab0ea98967525192b62fc2d840a46594ab93305251b4c50b06f17e51479a0625a8689e99220615aad93d2ac8294e06b2043f89f2cc0de434839c62ccc1881a7a4ccad92b4ec28c7990530a38ca592d0e62b455942206524968631e64ec428811422b45187990d27656ca996641c4186f43c2041bc591421464f87520a3241bcab0a31e698855a862768d8bf3bc21a5e51b0aa27c4b451a0e20c508a399254c598558e228e5f88d9e613528c429de2929985995a4b851838d2f0a31bc77071a924e4b293b2864f495846a320de828a4875232a790d29c17c4d06b0434a7464829072164097916a4288c94925a20a9d9de0d22143cc9732425a1dc5f2ca598988ef16a254429851c6594a78752724bc50d0727a42c4b90d25a50848d07143434829311462463b8839de1a4598f316f5245090b27cf7)
(k 9 33 0x22e2c6a19352c64ac4d56b04e1043f86f0392b4ab08f20427c8d09f1cc429de15a8282099222e4144f91f1744ac8f9aa1aa54c4fa1a1731cc478532a68581cc9f0a622ea98660852845589d14e4344b86b16a2044a9061491aa3646f14927c9788f23e42cbf0409b24f4c795928e5346490d12b42caf86a94e0d946d1f0ab464a310d05954521a21ab18a13169d83b2f22968593e2ac42d1b2de56c47c829192824bc8da8620c5f8d941c2de4f88b8bf4ac8d9663422be3bd5911654c11e18d5912a29c45a3246c2e9471ee7182553b43c13b274208e32a67788d25e61c2e90729a57c8288b1592ad3308f2f227c3dcb328656c42d310634bc27ca109f45c10b354719ee4ec6f0a1234a784f97e434ab8ab1b243d2304d4f70ab4143987f11a4e42ad3d03b2551f28a4c43584651f12d3644293b26651c9787f11a174878a9a0a778828a326c20a3dd1921ea188d9430359b25bc408c93bc4d8851433dc4690f45c11e47c9a9ee43c91a9e2a623c7704e90525a11f42d591924eca2949272504a706911ca592313143c459170e210b53c8f89d0d653429d170e247882a8629250c9193629e5242750b22e1c48791a11f3dc5b16a23e559aa0ee0ea4796613a2d45589e88c92a4bc828f70ee166479170332141dca32042de28aa4a1e52c1994d2622ad350408d64f44e8771422141994f1bc29e50d4548c47c9e93331e48c5d09e9052be5744592f28a52c42a1e534a191728248c2754f136524d514521e6c83a89d0952ac7ba164f88d88f84790513b46cc91422b4979313dc558a4a2e26c46c4a93520a4ccef10519292896a1e23e3547b887a5a25a8b93e4b896847956719e61232ac6484b46a9e64b85d20a14e4585391a102275072c62fd03)))
(br 95
(k 8 35 0x1461669a90d29e494a294322e4148394b27221a9593e20c3287f0e629c979b222c348ab01dca33dc9591713641c59a361466a8c921e36c4141dd0b4f4614418731ee57ca79372e61d48b9052ca41c4d88b1663544c50f28e4f48c93919236ca199e23641c6c88b1060cf56442c0e4f73643b93905b3249791928c42cb306c94d136354f70d9192678ba09f12a67a1e236106679de1232cd1716f3164dc6a88f2624348c94310b1de48d1b16627a6d92b2ac43c4c8d29686784d21a45c8792b0ab3643492355c36c9709f0d21ee3b8731065a824a649650ca1d49e9630ab364878691632642acdb0c946c46c5d1634144b88d96a6788f26e16316a679aa0954f464a464ad03103316684a48c91530fcab88f0ee1fc5394310322c42d372325bc86840ca341c2654b0a62b239881a1e21659867a3625c22cb5085a3609c3b88f19241c3f8690ea57c5a8b315625c2999b2729a89f28e4ad1f)
(br 119
(k 6 27 0x464ab1e646463d6338c3a8ab33c36d391194ac29cf708148c3cc719232b24e44b9aa27258c48cf727cb50e351c4ec7708c8ad1ee6792328a4e4989351aa9985393623238c4a93547c4c4a111a2648b90f20a4f46c8a3)
(br 81
(k 7 31 0x274b292533c7b92325a42c27436c7720423c8503925c36ca70cf46c10a679324bd1b2b65645696528648c4e93728a4ac1c88f13e4f49c89736458c8785144f9b2594ba88324636cf311a2649d93141416c4686790a64846a1a28456c459432720ce7985d10a25e8d89593247c919370ee25d0304099e3cc4b86d932719661bc40c419561b64486d90341c4a8d5)
(k 9 38 0x42c2ac53a164ec3e9430d647c8c9c620c5650310a083236798e30ea2ac8f28e4e4cf0719563f92311f35495855a1a0e68783c91611940d1707194729e4c45693524a4e48b99e2142d9371064348792b25c3ccf70ee13723e798d510a4bc8b8f727cb50559c64d8a120a4f44cc09b8ce3094e19e4297909a2242147526a4e44f92b10b35419d2313759410296a1a14e4653b0e31cc1dc9d94b2464b44e89515a1bc419162363cca110b26c14e4f94708118c29c771364344353b15a3cc1a48319e7b8215192624dc9ca0620633c4f9565a90521e4f4db11a2646c8524b18e328a4f48c91b12e1c40b2a323a96a42853c9d264db1b22b48288f27245c23c26e8595328a25e8d88da4614e25c772867b86107207513e594a2959495170a755c36440885ab2216364772741dd1906c86a1d53d08b93e13e4b85d25a29c8d9530d61848507b9b271827a1fc9713e5fc9a94f246414979ee55cdb08110a5a9e605b29c6da7613526e7988516a2624792b232514ad84ea6654c8689720a8787b94204790225cbc84f2ca7986ca4681829d3d0813645a8ac9c64ec9994b1b655846443cd925622c558e32a646c3288c9ee7984caca2164289da0a23246c8693921e4ecac92e1e68188596a52d1f05d14e20c9888b0a746c3595b2864f48c91f1594149991704e9b219d0f0d951413ab188321e819530799b225a9a93321e4648b9360714943c9450f34c44e9171454f446d1f2064649910f21622c3991716a40cb189f10f4cc4b08dac6718594811ee4f42a88520a5688f9172ac2642d4538b66d885892892a1627a829b230e2581ea3e4642d4db2b62ac8b8465652b481b1a1b64d44f5174e4cf06d93a49413a8f9e642c5591711f33c5090320a2b42e91a11e46c4f88d145214c92cc036d631bc4099e4349a871a7215a634ab0db2464f8b19aa43c0ea7ba561b64b96a2344c9052b236507)))))
(br 83
(k 9 22 0x17e12336c5b88527a3586d8ab25c2325aa761622dca30f313e274878ad1566c86d9921ee13e0d26a90f13a358ef1925d828cdb17e2d46c873236818324f32363bc28d0b33c33c40d0b4dc1625a94538c4f48186b03990306ab39471765692329e4dc5a8679c63bcc712d1922c45a8d92362ac8887b97e33c718444e340c36d6d06b43c1ac7198e1c62d44f91b1561b68892317e33c8b88b98e2468786489f2ec470d5156162648b517e31c678799c646c1d4428c916a8888885a9e63dc8b8cf12346ca290f1033243dcbb104264324f31ee27c3dcdb19e34846a184ac4c9394b4a6848ce30fe634b193936436d3b0db27c558338ea1b64b89d0d92fc679170b52ec444c90cf31c87a1a9a962928f30fe43cad28a43c3f86d36436c9510f22c7787b90b1b65f8398778f25a8818ea0f338c868d924a43c8d8bf25c36c9f09510f364cf0951326a8264d912a3bc850b517e5586d90f274828ac9251234d48793928a15a518b51aa27c8298e15a2044e87509d5246390f2223bc819052ed31)
(br 149
(k 8 29 0x519b62165889b8a34144a91922e5b8471534c4a2850a3650c46cb30b113e52c6b0f32b48685a9aa1d429a8690b1324148b91b10d04ca1a858a7a3245c5a8a78a79e68d8519aa21a46c4b11b16a5682d85692e5987990b1024f84b8d51b2bf96e4ecf713f0b753c8b0db27446c6c86f13a1d44f85aa2e4f413a7b8b5292858349aa4144c839946444a997e12d2c46d8852221a4568991fc3ccab11b3bc28cc90a3a8613e53cb709f4ec2750b10b16eb98a3166444999530fe20a648d92ec4147793317e4348b8d917687903)
(br 39
(br 193
(k 7 24 0xe32c4e31ee23c3993727a4cc6c96e35410646c5f9eea693b1022642fcab058a363bc5f8d933c16e5698e1325980625199e2fc5aa161ee9c86790b0f72fc9f0bf45c31d030a318e2145989f24623ca38ad14225c284db0c740cc909196e4b44c9252ca50ca494f1661468c86c95a1a428c4dc598ad364a18d523238c8513713e5a83dccf36c4d42245894653c5aa220cf564a196522253c479351aa48c6d88516a4e8ab11b3bc2dcc920645cf3)
(k 9 30 0x879b6518d528a2548d8d911e45c274ef1173dc3bce302550b21e40c918db11625cb122e17e8289910a4185f8ef22e5a85b98e09920cab0879b61568d89923245c4ed0518e40c2dc951233bc5a95a09aa1625ccf18e1a4a68ab23245c828d528a3bc9191b20664962514a38990f759cb993d24619e8c8670990b333c6f2fe1dc38d3f0fe0d92dc4c91e0b328d0f11b0fa5ec9889553c19e5888f21e20c5688529e2349d0b112a48d430cf1ee6d84dcb72d4364ef1aa0cf28cc90b72ac8b9e60bf6048191710653ca18f71de2ac6389f01a44eacac088922240cb50b720a46c8194728631c718bf5a42751909d19e414ad08116a988348811322245584128a2483e88d2cc2dc3dcf31922b44c89f1342b2858f713e2cc509232324c53d12f08d42c5587f12e31ca394b13e4149e90314220c718ef17e2549c9b2a08364ad20a46c8584b4f320a634b190b2c49c90f2061ee5084ba2e28a778589172fc2dca188d2463bc819110b12fc5192a05991b3cc9e96e254b18a11052c48b9031de36c5f93915a22c479320b136c5685899e434719250aa284429061c62dc8594d31c28c4e9aa05520c274ad0ce2dc6c95626e2cc588a117e2b4a391921a43cb193922e36c4593e1b631c819110852841a42755929e2c4c0a1613a6a9053259907196a28ca69232763bc4089f1424f45691b0ad1ee48c9d8ef1aa20ca189f2624a90d27216e8889921e45c3dcbf0ef3245985b8ab15a2c4599650b62644f8c933c28d0510f40c16248c6d88119e324458d520a7988912a2ac28d470e32849c8bf0d240c2dd0f13ea286790b20a3544f98e19527a4e48796533c638b31562dca290d3656d))
(br 160
(k 9 29 0xd50cc9e659c5988503b93a4eca49ee38c5097619eb182cccf28c409424144787d1664dc51919116444189492dc664890a10a12dc8d089264818cc828c9d0625d89f31c3326781a5c92ec4689913e40c828a32b41464648889d6648189f15a6d85d856b3277833cc72ac176cc87792a40c20d6313e5f81a49f15a40c798ab1c60ea4e8950b7224a396a0a128c638752762ac4f91709740c332858db27a5f8ef0ba6483cc7b93a10208546c8c9ee1dc889052ec638146679667184ea461768b82696e16e1767b8e3284254828f71a4818798f736c31cab0c727c2ac4a9de092274bf0a32642fc5199224a16e2ec312222544dc4907550c890859ee3bc638e32065ab020cf17620ca789f16e928494b32965e4518ab2ca5089b9c61c6a189517e2645687198e2166490328e2164ec7186925a594a19034f43cd110a3a162d4db0b2a7a828268b51322ac639deb483bd1132219e929234e41b43a88f2764cca188d0f32841cca289717e599232222ac718c70ab3bc236524952ec2545593a4e42644a8a32b49e8a78bf40cd9)
(br 182
(k 9 32 0xdb04aa5a2849b9ee27c2c4a29de1622dcad1921465984aa920d25f8ab0a49590fe4e4a18992462b45590b254e30e340c40cc709f0731e62fc5594322e22e5096243c4494927240c5350d15a5a82ad45176284114b116a4e82c434a8a4b44c89f0ba2b44a99e3165d45189d44412419c6493a1a43c8648aa1b4204cf13d13a1e4950b527c4c9aa0bf2544e8ad0aa2dcb288128a6c88884e8ad3bc8592a50c9b9391c66786c8de05d3bc9f9532861bc3c90b59432a6796525a6d90d24640c878594cf2cc0ba679231b65f85894213a6483bc8c95b2162fcb121a33c9c92d0d2595170bb01f4cf16c6c8bf22e40c8696236c50a8a26e27677a0a09d33ca19031c636c7789517e51833cf30ce2b44bcbb04599e3a87f1de2766d83a942142828a38bb2fca485f8d20ea1fcb33dc1d4828ad31e2048b93924638c6d8b32641763bca7ac24648694526e2fc419231323243c8ad1b64f88d8ef20645c828bf2ac0d60bb38c9b8cf1841acb11162ac9519226444825142364b282e8ad414b710521e1928198e13b4f44e9112324349b9031c636c2ecb70a32842ecb319231c7787b93e13a324ab0a3264d51190509e654c418bf4b49195b1aa2cca187727631c778858ea2328b8db05d9ee2dc6da1a40c5688c95643c525392d423)
(k 9 32 0x274ad0d24d45b89e97658c5f8d90bb18c3366790d26e638b19aa2cea68639322d50b0c71c6558b2a0a4642dc9fa4618e32503123206a385b9b62c651c670598d92224349b88b28638c8c94733c818ea0cf19211c4e8519764f45586714246d0b20c33c97063a469c8a48852068b8858b316a4dca192327c28e8d92327e1fc8585bac62b49989191b50c2fc5ba9e2864f8584ad2462ecb30ad38c29e4b9b61669b87189ba6636c4a89715a2fc91a727b8589111924cc828ad0b148c508b50e32ac1fc2ecbf58c4cc9f0732362fc91a2e77854c5d8d94b48897b1b648c5cd052ce10a3388896a12a2d464a7e2eaa18a38b712d4f49f97345c26e398a31c636ca18d51924bc3f8f216226428d0b1612dc1668c97648c53d17067a32a18919b63544bce33dc2162cccf2ca2320ed1107e38c338a127e2d427e6792e3546d92311a2ac9d07196e8d86485d92e28c5a8ab09736c2d49f09f2b44cd17246176829de40cf3))))))))
(br 152
(br 72
(br 95
(br 108
(k 8 28 0x11e28c9f9590d251c5d89f25e34c3dd3721a4f88b0a6574368650fe1cc9c8972ae4bc8d8bb1a64fd2510b1ee9586f1952aaa9842ccf47c51d4506f2368183aa460cf42c4e91f19625c8184128a29c870a32e25dcb594525a5544d8531761ec658d310e51c9592325e0ea859260cf0ea23c8787b10eb795d13e4e44b9030a334cca86914e236a295511a1f43689d1364c88d8a492b0de674c588308346d032d612c498a706723657c968932964dccf11b4bc32d35083274ba867a8a27e8685d8ca5580e67b9b70ae19c3b9672ae4bc3a99346c33ca713252cae93912e2eca388713e34cef)
(br 78
(k 8 35 0xb78bb0ca06a06a91a5d89946c518950db21c7710f4ac21c42d2d27c4fcab07b8cf03baae798ef3549b9590f2194298ab27a51c4388d9324989a827d0f12a6a90b0f726e4f4a38871de49a460f351c24cf7216074308490421e61ca1a0f70a6125732be2ac4388f05a2e2969571329288588d46c9b95328e564969570f26949287d0ca1fc9f90f3cc9586b32648c7b8b30baa364984392a21e51c9693f24a4dcc089311648c958f727c2ecab0a352c33c992de4e51f06123e26c9196a09e9573ccbb1361661168f99e19e498799562642ec9f0b31262468fade23e43d2b09f126398a789303a1fc4d88727e56ca393d2f64ac4f9230e66d8b6a720f351c24cf72161cd0d0933bc7506f2b251c1d449947132798d305a5f49189196a8c83383a8bea4a678930a61ac6989928a2d503)
(br 158
(k 7 30 0xaa1fc8285528a23e978573cc459431264ac43d2d2ec28d4b27225a4d9aa1b447c7514725e55c3b87314e4147b89333c4b4db0694644c8b30afa3e36cb594327e4bcab8cb5bc35436d0b1322cc47aa62ae42c3f9392de19c4594b1964fc679563bc29c55a061b611e4f9a628646447843cd528c6d8871de34c24d0314e2cc97)
(br 48
(k 8 31 0x5706b0d44b8693121d407326e8d9464349593f29627e9685b0bb32c4587f046a9a58c9a92320a57c519e656caa9232e24fc9c94b2ee8f94f0a71764b8af9967b879a1e17634848cf71d41ec9192f2d40bb0de7993f11653aae6a851b1a1468187b9de1764a83a88d36c29c6d92516a254d310b1b640c468ef1261cc4790e05d94726e799262d49b12d1e659823e1ccbb27240c779e64349f93721632c3395608d8de51851a6a22cab94f0ee21c41847c9f87b11654ca324c22c2794b0ee4d4f71533bc16a9aa1e2069784987b0ea21cbb0498a72a242c4694546cdb1032cc28c1d4bb26c28d4710b20626cc6a0a2be32c5390327e2a68f8ef25e4dc879474641de2ed1b12e4146d4f728e515250a32accf)
(k 9 27 0xab95633e14e558db12633d1b06a93e46d0f12e54cbb0fa06a1ee04e0766599e1dc236a492627c919aa534154ab12d3bc33c33c9f1564a86a8da464a311b1ee8688f96619604fa3e798a72ec1265d8d52864aca38cb0de1cc4ac8793629c4f9233dc3cc2cccf126ad8868d516a27d0b023cbb27c4b842d5f3544986d5e42d4ef03ba8e32c2d50b2b6464db0b31e616687879a162364d86a93e26a14e499a52ea534ac94713e42cf70d54ac2d44fa4a2c682a9212647cab1d414e1366d8ea28c28cab40c1ee4f9a613e4c840c2ecf72920ca8d90f09f47c2a91a554af8212a614526e518f733c4a86796a09a91a554a28b524cd31de1460aa4689316a65847c9f23c256414930932d4db1554b420a498a2a0626c4f851a3e55434d3526442c678970a347c878a988b0cb26c9593921e2648d0f32b259caf94d2ae53c8791f15916c7b08599e5a854d1f4bc3dc9f042ca30fa1fcaa96f29e8fa0a0f724c659372729183dc933bc6d9aa0ce1e6858a72ac1ee1ec7992e0472165a94e21c9788d20a25423e7991b06524ca191911b43442d2b2a65d8878c390521e464f726c3dc86865a169183d9320b525c32c9f14e6d86a89b1ee77867a0620624cab1d423629d3511e1e6a682eaa651c9788f87325e4f887a8625e958a6a1a23613e7ba4619d29648cab95519654c28ccf46c9694d02a4984aa3214633c7994658c3f89529e234a69aa0ec2487b8ea52c8688f19d21a4fa1621a46ca68cf2a60aa479b621643867853a3e558aa8cf40c254d31492cc2ac9a9c921650ca98db1a66c4d696d0d30550508285d0e61dc4982a8fa5182367b90f05f15c61d471de518770fe27cd521a272174a72f20aa0a8490f213e2ac750bb0ea5984f8b234c310e551)))))
(br 93
(br 123
(k 9 33 0x79867a164ec47897a3225e868a71de4ac4ac858868a14bc4ad5710b59cb18cf0acae67985651952c4d53b12b3bc34c858a2a5aaf8166a5a169293e09d91eb789ea1e8288292b38ca985982cccb09b0810765992629ee38a4b620de858b1a760ba478b1a6a2ee2057f173066978499633bcad8b18429663bc9da862863bc5712f2aa87859865946af83b88b12625e598ef66c2cc40aae136544ca9ad12a2b4c684d4b428c3b8ef11e4e99e29d1b1450e355c4793b25a5f44e95323242c8d88348c0be4b443c50a465989528e25a4352b10d29c564ef0a2a5aa18a188f1a421a87a760ea71855c2cc8f2a2b797f15757c678ef12b43ca194928282827d2b24c16a96a320934bc5a8308d21d41d4650756341dd5109351429c5687719e23c3b0b314e9683a93b14224d5505d19e4a85694511e2fa4a9550ea1a4811350ee0f65a85d36a2841ed4525a26a366d8c58f312a4d46592b2aa4ec5247991e59c2ce4ea1e53cad82854b58c38d572722be9683cc2e92525648c0b83f14624c9f2924d49c97d21e4686d08212e4d51b2a68f89589f50ca729262d512a624c418db28e52c4389713638c28ca692f28e50c4d9534ec9590b282828cb12b2d452d0d0a997d2c6828e31b624c9a94728220c5a89b19653c86b6a216216a894d2be47d2d19e0b192b6dc419574153d10d5e49c8cea8a27416c9a94b0f34ec29c9da4621c6590b1714ac48cb50a725c6d94719e1b60eeaf88f28e21c4285727c2b242a862b610a95a5e0b556ca58cb29e4ac6d8cf21651ca192f5f50f0a314f13a66cdf83baae0fcbb98321e4bc9d94e0eebc95309d254459432560ee08c8304a9b696871a4625e4b50b12f10a4d855c3a89525a4eca7102348af8538de6584b8550352747b07714626c930751162745195f2a62d4cf46cd5)
(br 119
(k 7 26 0x1c65bd5726a4ac418a12a646c42836d571066784296a1745bc5b14626c4ec33d1b256bb89689f21ec384e8f32fa5148d94e11b4b4978b7a3eb3836ca72ae1756306d92e29d4305d0db1dc5192625e1d41cd1b25628cc39772725584e91951c28c4d92b1424ec6d85395623c9789328a43c2e94341420a1dd1f28e28d25)
(k 9 41 0x9d43c239e65e4999230620bca696304090f4b491a1622c43d1b10616cd5286514869252325bc81821c6d90b3165f4a28a323620446cad2de524ab8d907540d0f28647847c9c94f2f6134429452de50c868d90b620c8194e978b514210e5984140c50f0d258c8d9aa50c4594521a4948c9592de40c8d2561462b4428a11b251c5387b23e534438b528640c97136018c3794711ea894e2be4085f0a71dca788316a8586b10e1eca595721a26ccb1c616f27410e1949cab24bc2e92313a5745538c4147992310c5bc312d620abe8a116a4d44a83a84335427443a1e8f8464918950ba8f9412769692b0a125aa28d9036d511b259a1a22c2b8a4a8626c0ee30e8f8691574b486967142799632de364958e329c15723c2189d1e629c36ca28d54b4b597d2922ea8fa1e26c6c8e312e4ac97a9e31a9288f8acade858254d52c622c518e310e5148c9962322a25d44593925a5f43289514e1c64789d21e8fa8e4f815d5dca8935564af97529612eb398747c544ae94b46440d6f04ba06296929394bc4655707328623c9289f2ae828479b629ea288f86f32e61c2781f06626c6594308e25c8185d1468d82551f03ba3e859aa0f610e1961a4970f31dcd50e62b4b78b31362ae3552f12f5144585aa320de1cc6da3613621c5743ccf08594e5ac4b95b2964cca99230a74649d91b1b22848190d0ae20c6d92b28655841440d1f33c6a91b1b62ac9592321a15c93011e4a90b53c2f86527cb386310650c5992b25e26c538570de4341988d0a71742086b1574142864b48f1662145a8810ba1bc8707b46cd3)))
(br 89
(k 9 33 0x6b13e3650f29626a9593b2321844b89da0a25628c27c879b215cf312f20aa98798a11353643087543410f52cd912e1e651a360d95f44bc8f882a324f84c94e1e68d9532765ac91945216718338990d61843f88714927c868e327a146508a72324149693b36c0ee3d92d0d927c3291f06509a1dc8f8e31464f4992720e6698810560a11dc6117524a4d48d93d23242c3991f0c2204a727429c23c3084f03d15a19c4e8972842052d3dc43c8509f4ec8f96a09590f15a1f4a090b0ba2849a8633dc5188d0f627cdb2ae4dca286b27612e234a724647c6983a9b22149299609f53c9789910227cb183926e564569412fa10e2e92d26a5144693d36c194ac89f2324b4f31532141d5550614940ba6d8750853cd0b24641454d1f0db0c21644081928a2645a93a28a9c9ee4986982749947d0315910e29623e9d84ecbe8f314e50c9d4bc818439462150f11e26e09d16a9ba1e09e214398af90f4dc999513dc43caeae22a23658b0ada6e5c442a3e40c9e852d0338c4b4db42c495530f73160c231aab84e8e619c7981f52c29636c755c452c5d0d6067274190309021e89a89a9264b49d87323e2788f8b515447c9ab020f713254c9d8b19265cc858a59e69a8ba8f2216b5849ae26c81d4b515a2342e8995540474d43c8db36e2b49d0e42e62c66c8810ba554504b53dca79372e238d251570752043b90a0ca32cb892510a5182e87516a2143994e16a1d47989b29e14e6d9370a71ccd684f11a2141caba0a72d45192540d1b16b02131a0b44396b25a36c38c5d14d47cb519610e8185511b3cc9e97d15a28d19040a36102234f709f1462353513532c4993910a495450a48721ee9ea0a67833c2366793919d2f27a23c9592309d3cc4389721a27c9988b1a6414ab)
(k 9 41 0x4a82325643a99e4bc2f8a10a624d3710f29624c970d62842994315a19e33853a5e19e3f90b36cad8679161ecb3a3620c4388f1aa26e0cb065aaa499430c64b85c4bf97932620c429aa1fca715a19e26a3636aa3829d1b4bc4b47b06d94f2764b81925e58d0f10e236858aa9470be2848590f2b24d45388723c2848b3dc15943ca589332ca991b1421fc4b8a99ee4bd1f07523224c9d08599e4f88589f49443c25c5386b15a2848f87b13e43ca390b10a1342b8653dc43c9d1169581aa7b9b62748d93611b3dc4f9372a64644789323e918184678972b623c4291f46c879de11b23258c3c9252b236c858b78db29c458979531d45685693a6790f26e26d03053832ca740c4b88d9b611b2b5372726789f256354918a59de21cab2d479823e29a4fc9ba364bc555950751e41e49d15754412e8f89e1b61e49794705abe89789f17446cb8a5a17129d0b01a49746c8f83e23225c6d90b59c25c8cab225e274358612161fc25b4a13f4bd2533c958a38db11b29cac925156779230612be4cc8d92f05d4ec9195310a4948f9ee5a83928a0f71634ec9f92f46c46d4b23e26ca39590cb12c46d2311e2366795307227cd511a21ce327a06a2ac3e89711e1743a89f06791b47c859472463dc8785d254a28853641030ab42d1f1ee12a9699e5d49590f0ad12e1547b8e346c91833d3529c2ac9313e1b29294510b3544285d28c0c27b92332a51448d0b1423cc9291b08543c4e8972063649e83911a28cd301954eccb216134978438610cb1d4a695712622c4aca108729c29cbc95118c5cc6592d06a4ec9b0630ea4ed8d36c184be98d34c27c85061274f705082d0d25644588132c3d88529e4fc9788f54c5596a48c1c85d11a3cc6c8a343482899))))
(br 135
(br 105
(k 8 29 0x4bc6125a5890e0fc658514b1272174658a20772b69b9b648c659ee13a778338d227c2755114e4e44ec5d2665a85889d2cc5150307ba7639815d3b5542749509528a26e81949276584869111420ae539353cc17485123414414869372221449787b8ae94e9d9471de0612c4870cb5bc4e90310a408694f32764bca385714e21cbc89d0de5d81142695d27227c2e9623bc5f89526454499a360ae10a8d86f13a32c5d90d364364179050d61843f89d0b336c8f08293e2fcc7)
(br 149
(k 6 21 0x2cc9717e16c8290d10e588bb274b883da761fcbe86da6a1769797313b5242dc690ad2145f9ee1ee4eccb0cb29c9982765d9022fc19cdb42c28a434f727c10a7b8ef2644bcd905ba5e8d903)
(br 83
(k 7 21 0x2165a9962dc8292f10e2767789907531c4286593e27a2c4f30ad26a184c08bf16e27e4a88b162414cf11b16e51cb592f2463bc3f8c710e25a799b21964b491a7212d17e51891996a28514b116a868aa8a317e414a28d91e632c5aa062060d26592e0c2204204ad2ec3cc9d)
(k 9 44 0x25c2e85d9b20ee9192f0d61242f96710618c3f8cf286564a3867a7605e4b9031de1ee2d8870b11ccbb0b13643c92a0cf254ad0658b7554a28814dc26e5b8bb10e4785b84b9622284a93e36c8689783b9111544dc950952b47783128c66458851a4636c2c5472fc32c798b78b746c7792310d21c9da6a1e613e6590a10a4bc7b88127a2b4364b120623c6d94526446c6585188508627ca193b2064c8bf31c1769193716231c9da0a25a18e1b63e8aa5987b8cb042d235c46596e27c555111234d44bd3b15a21c818146d78aa6d8991665085b82eccf0e63cd1b15a4f44f846cad364204b311b2a22048f0870ea638818a34142ec5197e1463e82787f264868a490325aa282ec8593b0fe2a891a0a0ea4f89915a364a15b419e5d9990ce0b42293321612c378a32da2fc478a12465142fd0313b3bc2b4750a123417125e134ba9624444f25a1bc4387512a2b4679b62da5989a98e2149d13b18e32ca38bb13e27410e7b84384e88a6d93313e1744f1115f42dc4e86590b16e51ca18b318e2ec4f0b10342dc6d9de1625f4228956044f8278ba1629c93303c89e09e4791b18e5f43489f222ccae21ee9a8978ea1628196a0f309d25c5a90510e589432364ec4e42687733c3488513227c25a5690531c2c4cb0f31662c446ca12b21472d49d8c70c750c50cb32729686da9e32c50c6592e16a25ab8a3204b31c5b8f32462c52f3dc3cc8d9de1ee5443f94321646c7790513e1a4678f31664f44689918e28cbf02151b33c999550ee51c4387bace063aaa21ca386f33d5b0fe23ca786799625c508599e619e2149d07f11a25cbf0f33bc274953645547985d0de5643f8cb14228a1dcdb12a4145189740c7b))))
(br 123
(br 133
(k 8 26 0x6a93d31c9f14611e5886f16f2dc3f8831e619f246c197612d50daf09db1e65848c4ca5a16a1b2c1a4a5742ba27b3252451ccb2fc1325fac625a13e6389d29c2cc658b74cc1b24789693a58ca588119635429cc729abf84ec9a8ad2922346389d8f62741ed4b2e29289529a6789b93b2962eca3a9e05d8b552cbe84d2b25c52527a2c651c9d1e6554ae8952c24dc48d335042e660c5bc638bb4955d1836ac31d3b13b29c5bd494bc5545890512a3544e8d95b420aa398311e56cac8f329a4d49d8cb2fe33ca787f25e525510d54fc5bc6594d0cb4cc5854112d4fc4fc7315148c3553525e2a227459a9229e4bc9f8d54ec6ca5609e16e2c44e9762e2508f32821e6968599b226a52c979370f629c79a761e64c8a78cf1764bc5a95a0a23cc599332862b44193719629c639261263644d4b10932fc2e88b0612046588516a3544c85d98e29c750b717e2642ed2f48d1b)
(k 9 34 0x951622b44b9352864ec539e61d46395914f2769b863a4658c10a56ade2363f8ef0d52d44b4bf02dd672fe8d92525a63c5184997e21c830e3126a38d309da36658919b64fc2de2ccaa8c19461a49695d12e2142e99946cb68930995042b427941116534968f332c364bf15b296354b393f2dc28cc72b251c6d88333c29c4988d96e274598279b215a678429e61424b8db1a651c25d254bc2b45993727c2a28d94b0d54ec7789da9e56416e56d1b166494a78d54bc4ec8d8c729ea188712327c0cb53497a363bc4e84982a4b42b8bf1663cc46cb6a86664b394f106678978d519658d4712325a2d4a711b1773cc9688708533c2486345ba36409a110659ca388da5e1a43cd2513e4f54112f34cbb05bca112f3641244b12e15a968f327e5b88d97e0a6a5e53cc094126a5451b0ea16c598a717e274bb0bb354698a799621ca393b13e36d2b08105f92e28d450a18ae9685a9c623c5d85da3629abb93f2e22b45d52f12f67458d3316d28ac08ba9955644dc498e341424c4ca821765752314716a638a292d0f32fa5c4439335d4ac92311a2149d4649c8534b525e4ec17e13a679775d44bcb746c229a513218e32d450b51763b88da825641d44accb2769a84689d15452d33036d2b2d4678f30da2657d14707532cd289d28a1544ca3212e52c8d92f364196a39354dc2829588116e33c798990ba544ac9474b41a66c8cb25a1749d8752b233c850d94e42e6564a59625bc4c8a71b210a5a8c717e32c5b8b895951cc68aca7213b2c5331592765d89ba5a4d4565410f327626441a36928348250b54ac509aa86860c4e95d2e25b43cc3b92612c3392f14e4dc638b30d51bc3d9550612dc19e9d8972e209d33d3724a276a78692b43cc6a9421765a83a8852642b47989920c28c5da5626ab3a3627cbb8db2b251d49))
(br 119
(k 8 27 0xb78a71b22acc38888b126a2ad2328a5e45093f12313a4d4a28a717e36c6aa8e17629cb511129648c5384f9b25f46a9454bc2462d5111aa638108bb2465143aaa233d11444b70e634c6a88b2f61fcc396f1265449d8aa93531c558b525a5144b93f38c15548d39276574a295113e4fc968b54dc28e53c9ba221d44b95125e3549a94530e4fcf3123097176a894541448c4ecbb4cc4ec2c4d34944bc718b7256a4860c54d7126e2c6b3895aee2ce9186c97e2a24cc952dc2c46ca5e0a32dc638bf2642de58a760de3a85b9aa1762922e99e18e33cab06996228c2e87f0f2306ae8bb0cf2fc9f85fa5e132428973cd1b)
(k 9 36 0x1b2978992b42e842ca790d073264a890b22220c3996e53c868611e42a2979665d4969c615a25e15ca292d10691a0635442c918612a256cac93d0fa1963687320a434499560572ea8584190351cb50614fc48d1904f12f2b51b31c2c612324a51c8885f2650325a1268d98e3544149793e1cc3085d0e32d442d3f0d615a6588729c2d485899206458950569c658885a660978c742c8d9c632c4c8638b520ca30c725c07540d2f27e51c9d04ca162069f82b0e625c4197e10627e58cbf15a25c999b60e62fc598b51b62549f91b266274588ab34c25e8189713a4fc4a8bf1b614719d4524a3549990d4e41512dca68b510a29c9c87524a4152f0fe50c8c93b13e4b46589513a25c998d32062fcbb04f48d94340c5390b1465f91112f51c3b98112f5249693b196214718a11b24cc2aa8892515d46c3f8932b236c4e92325e13a818a39a62546a85895641422ccb4dc46cad11127c2fc69a327984dd33166254568798539460ea3cc4d49293a254ad1b21753ccb78d52dd1b13320c444bf15632c4f8999761b22144386588d9b29b8588ea4bc254518c21464583094e27c5bc928a8a6e6385189fa364946389e16218e5693a30229e9290618e434504bb951266a797618e28c4e9750ba184564f31064f45d8d54b50b1250aa93726a4bc3085196210a4a8d53023cd1130e4cc25a9ba4a2c65d829c7353ca8a16b388885b89d42cdb14b4144dcc089920a20c4f8db0d528cb396f29631c9fa3212d2ec658992e6524519111b2a399e07f1469f84ea0622c6994b0f346c5d8ad13e4cd2b)))))
(br 99
(k 9 29 0x40c216a08c92a2979230be2a25d93928e5fc132818bb23c2ec9f27e42cad12f2ccad85d2d62966493f29e51c9c9350bb45c498831566782750b13286892a8a26e8c8a08a0a36778859962364fc918ef1ee282518890ad13e3dc8d206434498a12325145d9c61c62644e8fa286216599031963bd0f0b302ed3d26e4e9473549c89f19227255867aaa4147186a94232c7788893d2162ec42d6513a614ba8caa5a464ad0cf2461768b8890fa174518993dd6d056a061843593f11224c6c8bb1032ac9c85d99211b38ccf0bb45c4f8cb08f19638c828752ce5249a89f27e46c56d2f1568588c91b50c2648c93527253c9f92328e20c658ab43422e5d8ef3dd8310f25a25ac0871a2225c9c9451064642146049299e8d91713d14643d2315d41428cd50f71ac5d83c9962ac2ea88981126174a396d2b228d03105125206859920d227c33c4110b27a6486a10a1acef29c3647795b1c608c27cf711a0d48687d1961c44787b10e51c5184c966274d311721a544889190f743c918870c2274448bb1962166a91b2063bcb5)
(br 119
(k 8 27 0x9346c7725e20cb10e62144f9391f447899ace2846c93d12e698f714e1ac568264b12aa2b4478f710e38c538a136c554cf11b16a43c4b8a71323545593d0e61ac4789115a2151703d89d12e23c2e8588fa6989927e2545689e9b61e667858a6a16a538aa95d13e52c4a8a723625c56a1e354428734441f5050429b646c488a73240d345c6495308d46c4b90f55446c879e613e448b511b2b446ca10a10cf46c649532de49824c8b8f712e5b5551425889791b59c45ca989721e3cd0511b4640aa5885325a43c3891914e33cb38c92744149688b2a264ca38f70de5cc798678b1126a988ba1e0b15bc96a3625ab688d9a644451c13c4992d25e8b9512368c91e16251c5389738cbb)
(br 85
(k 5 16 0x36a36464829551064e44388f25648c4f8cb16a34c818db)
(br 123
(k 9 29 0x12e13c3b93f21659c3e8a12566586590e27c34ca711e4bc919171022367189d28a26423426a8784a89d2b29692533c8b92b14e27c21a4ac43a1e45c9293325e10e4e84e8731b42548b043a9ea59a625e46c67aba2ea21e9a865a4a4ac53a1625a21a659352ba11e9291b10d27c5396a07332c9788f07b33c569460d32369b867a864ac34cd91462845392e21e91828d2f1e623c9f89f0aa2b4a189526e24a9a92338cb109f10d29669a8222e4ac8d9aa21a21e2788f24a21ea294d12b16a9a94909150c4944b50f0874ac488c225a5686916f21e6584b94e0b1494388872c25a4a894929a32c9a8ad5741aa5a90f52c1628799e24aa089b92b0e6204b08e313a4944b88d29a524a194511e33c852466d8b08929c651453d3707924ca883993e196a588b92e214488d52b2524a08db41421a28a4ba5652492892a6612b2751710f48c718911aa9c8858934f434c09c494a296329a4b51714322c494772da254cf1433cc574a88cf0564f896a1e043a1e96ab626a19e92a7228a45d8f0244cf494ad93521ea782c50d12d56c858a7a2e27ca190f15d11258ca6a8a5452f08ba5e21eb794126a5853d04ea4a24a858a312532cad8f321e5b54908129c2868b91b292274d520a0869624f482a5e494e306d13d5bc87a46017a2e69d430e665ca38930be1bcc584a86a4949196f01a9028784f84389f19653c2e9352c50d16f59c238b496a2b421a4f9422162c49d11721a48c878ad0de32ca74acbb)
(k 9 37 0x11927c9788521a1ec5184081e45391750c438ae91628a5d9392c45153312325a4bcd933a09f1d50d10d28cd318f2444b82ed0d3246d81ecb1284a98514d346c2ec5193a176858414a713e364a991723642c6b0571b23e8399328785bc2c50f27e24c3e91b14269a06058a5a4648692f28645cbb11a1ec9b82a9b627c8186592e34c498d91aa2649291e12e2aa6d8690753244889313227c9295a09697625c4d4b122e8786da460de9586993215c3cc870f336428d0b09746c43d0324a354499672cc718ee85a3623cba9491aa514a082b4d94443a92527220c2d82b4d93cc6d89e9c643411d190774bc25a8791b2ea4e49d29e1b24596710f25e2b85690f21c43c970db1c63cc51a66146a3828d0f21646c4890d3241e66590b13a5388ca7e27c0b794543ca7b5e25c8d851a322a9392ca4345384dc4f27a21e46d4528e53c9f9330ee3649a846d4529c3cd65051a1e8c88a12e2746d93f2660fa719192724a8324a360c236b68274971ec539352723a88592f1e69296221e6049c93345c59c2cd0b28616635ea187326643413cb0aaa2442447510a25c4b4cb27225e8da1e4d44bd250952da21686a9e16f4bca291b12aa086594f2e627a2b91160cbb33c13c1472c50f0e6584a99232b640cd317646c4e87b166494858544a723642c348852965345d89710e658931c6354b5)))))))))))),
(br 98
(br 114
(br 46
(k 9 28 0x29d0f0b32324288f05b9ee8d93308548c29ca194f166928214e748418414e8d9ce464999230628f821ce72d45185112527c8482dd1b0c32128f95925e48c9d828d0927ca29c608543cd70bb1ae3dd1304b8fa4241884d0d223c3b8d71763884eca734c0e725cc326e38c18c8514647c9384f9ae4bd032325649191b24a44c3d93620c4389f08a0e4378b31460f728c5b8811f427c7108113ea684d8920de2dc39cf72964bc399132c21c46128a34cf30b70e31ee4ec739031a63e91914e26c9e95e073a1e29a539292264b86326628c9786f2462cc3d8f31c63dc5b83893e2bcac9620c31c64bc378619ce6c492889a423883929260439cb50a30c4a68810ca1ce5d84b9a610253847c7d1c65b838a1212e6b8978d21ce2c28d91913d43ccc827a125443cc8d95529634c718c3032a690a4984983cca70a746c8f8b30de1f48c87139c9287ba2628c126899ae0408fa4f9031662144d84523649ce31231848495217613e6b8611361ae539212461ae8785da3628c598619a62d40c344c308b323628c8ca3e718408bb1ae7b881861a364ccac8b505a9028f84ba1e236a69ce02d1a63cc810d21ce5d92f0a248c9986f15e28cb89591b4184b721252575)
(br 166
(k 8 23 0x274a92d62ec30c999c64f93713649c9587b8af0f638c519568988b1462cc4d9371c623d1312651c8f90a18422c47cc32dc46c619624bc30ce701a51301213d8f2b251ca489314228c578c32d42dc61a9e23e39ca71130e328e5a98e15e31cd30670813dc2dc3b0a230c3784593e23e5485b9ce146b592f15e50cac9473cc21c4089b1623dc3dcb309334c5094716b1ee4bca3a262d45489f1449d19c9b96728e24cb593b0e24bc4f94b2262cc5884f942126214a32862bc738538c334c2cca93cd0f)
(br 202
(k 9 25 0x23e25e31c8121e23e46ce70e754c20422d0f16a35c5189d30c31c7b9031ce1364392b29e4952312309f44c978e31bc1e6b58539233dca89032ac1a481ab214f47c878e71ae564b72521261bc4d8aa44c8118650c50cb116e2361840c839226268698898c2a287988f28a1e8490998e327c6191f1ce3889d92f0814a50f06116224a388a210aac84593327638c9492b25e29c24861133144c683d24a1eca907135a1ec408b71866c4ac8490c2604690b15b4204b50d68d24e82a0a1144494aa8919421688513602a69a1207125ea889190253c8d873a426644855310f0fa3dc1892f0f748445ada23643c81a6614e25cb50811262bc9d98d2f25c4b08712a4645811610f72e290a4a1023dc7390f20648c6389b16a2a4610931a494835d135645b41f591274275091144cc4794f0fe25c458738ce09a1a42890e2ea618baa061ec5b8af0a747c1c8a3126154c68450fa214b8a32081644c082a96238c8c8e72060a416e39c718d31865c443b2219c388b11441c8578b7134205990ab1244bca98b718430cb50b310238c6b87b0c2548798b707208458ab208c952ac8d24255d)
(k 8 26 0x4f9026c4af92f0ee1a57509f1f4544c087d2dc5c4b08e20d255825c3e8692d6408a718e5c4e707d6e462c908e30e221eb092933216ec8881a9e0d2bc9094f422c9296113a53c5b90910e50827d3d13a5483eab213d113232acb4a2d4c088a2b26e4a49b13021849e82dc7d27a144979591ee184251ce2d440aba0b714e30dad102124a898136a206ba8af2b213443cd306125256497aba588979090c30f32a4848ab10f2dc5c45494615689aba27a7b89eb3221e5883eb024845c57913d51cc4838d195642059102f256a48b56342c24089d09f1c4204e71ad13a5b8d69ee15e5896f31a24cac8a9302524151ad12625e698228a928c5d8a393e21e5b8c712338c14b48ce34242dcb110f35c30c1b4a728e27ce711b14e7b871a422d4acada514aa885))))
(br 184
(br 132
(br 48
(k 7 18 0x27e2162866987d176a49212ae176528c30a538c42cc7055a424ccef06393230c34d3b1de414678d543c3dc8790b2dc55cb78a913a2945984e9765cc3d92f18642c5ba4621e10a9588f1360f4338b719e31c5d8d744d4914a5cc9990f0f630c54c7b9ae42c4ed471660ee5b895a9e21643ccf0b731c2ed230d744c2944ecf70bb3bc20cb709a2763390b18628e31ccf38d1f)
(br 40
(k 7 25 0x10b4ac6b9132c25ccab9950b64ecd693a34c5595d07a26c4acb98d718e134ae8311361dc699322bc5d8f709d1ae4ec6384990e1327b821c7d2bc6e44f0931dc518bb1c435c618da1321b448c1cc38a3e54c9d93a09ea38278ce1a6ae84c8622ece30778f71ae2ec4d8af34c5d1a50cf10f3bc3bce318e2967b8452642a84f8fa2ecca96a13e24c0fe1ac3382d25e21c858e2114598d5134274830f623c5189b0af1b423e36b020c4a9)
(k 9 36 0x852ac310d51bcab85582a15ca18a9214858632761aaca9050458de2288f1471f4518e210a15635ad60e23d8214f748c4d85f43290f1661547107235cdc93e1560e4c311f10a5b8998bb19e17326655cad91f0ca21d1320a27c2a9ae2e6598c318e18e354d30bb53c91844d7325e31c8fa161a62cc618bb24642c6b8211dc4d847c8306990a3383e98e2dc1f49f0c748c859c649822b022461bc4988525e0e2ca92b12e26c0944d0ca1a6ba83eb5a1ac5197d2640a634d1318629c5589f2962bc828bb1ee0c704a3dc2788a548a30aa1c628c5499517625c6189f2fa1c89b0445f4b503b81986b24c5d8828d2a26484518f724a8f86795e3884516f6e49d85516e6045487d27434a828d50851945aa920311c438c438b30d72ec2d8ef18e1ecc097d13a548389322d4a48b70aa1684e84516e3545482d1b40c44e852024cef1c622c1e89b2e655c3dc339232ac24cb313b31c479130c420c450530e4439212a41085b17d2745b8c337212e0ab47ca788f3bc459571132cc4d8b7154574a28fa0b9a0a328c727616c92b020ca6983ea9223e1484e93252838c19e898e324c4cc8f0d718c908a707142c33c872461767b849b021ec4d8a30fa1b4a91a62d4618678618d355c4f9322dc55ca504216a088291250993dc7797514a1b42949f09930c214290418e229c699764353b0abaa61c6a393f0e352c3d871ae635c2966b96f0fa2d44793b27e858a716e0a438c4c99e0652a51305a9320881c65495725e3888521e264528979ee48c5ba9e30d1f0d70c6a482a43103185b99e1890a0624f8870da1c424c11033c214842a8a50da2a4970e45d)))
(br 144
(br 16
(k 8 22 0x818ce229230ba1062149196e14643847cb73dc3dc9b0a690a558858f7354498819621ae33cd30a30a347c91957206106558d71aa0c428c7d13a13a498e239c5341149d0ba354738b11165788193e0f7274518ab05a14c458a188a354388338fa27c27ce71a60d31c46796f1ce2cc2bc9316e6045189b2c4551050831ce2290b32a0b4aa8d731c1ae89842a1634c818ef18e39c8282d13e5d820c4b89340c698419ee3362064e8d513e24c8b05517451c7d113061604ef18121c2ec6993f25e4ec4992b10627c589052260542e99504a5d51929418e718499a61dc30d0319e39c34c3e9030b113432981061294738c725c28cbb0612766a85d8ba0ba354850f4174b5)
(k 9 32 0x12cab28e094a788593e11324ca915eaa97527a6e42a95d354134770550c41262e9421421f4458ab40c174c31c4148174189aa27e618550e24284945d2dc08a388c348c214ae8a70521f465040c778aa3894a2d41c4b693d2ea57cc08b710e33c5490b09a534428290ca0549d05496b2760946992f23e0c4619250fa14a2a89d18e388388ca152228b50522dc2d04f39c1c47b8cf11f19c4989b0ee1427184f95e39c1c473a062265296210a15636e64c5d89f1bc268b11ce47d3314d1f4d290314a13aba96d0bb07aae85d8a52169285882747128c2d0528fa6184294e0e2062898f7044c311f51f21633c4b8871ae2c44504e9751ce33c698c70c45394f10e216428ca0312145d8188fa13467871174134a90e42dc35c718b715e47c4ec7192f40c088ba21c559950711141f4d303921640c619621526a9231ce36828cef16e42c678e31333dc2bc3110319e29c859731ee6983898e0e24e8d71aa2ea1f4738972965b4a50928aa294a130213e40c338f710e2dc678a718638c5d07d0a44d84e87115621c4d89f1160a4c08971ce2948196d194142494638cf14a0d41e8671c4a9176828428898fa8c8518829131522be5585b91621c9792305b966a7a560ce6187199e2d4186509a625630c73a7616a6387ba1616e48c4eca313a30c5a85b91331c16a7b9a64187384199e31c52a060da0fe26c4594a14a14a8c90e2142ad4d0c31742ad0b105354bb085839284558a50a128642d0504d1b430c9d0ab214274b714f27a4cc5496110a338cf11329e34d5712f2568c8e716f0a530d0335c61))
(br 84
(br 40
(k 7 24 0x19c6b91f1661ec2786788a998e70332ac6a83b91e4bc2ac1349f3dc42c4e90e11327c1ac7395d18e1cc9325eb5829023c858f709e3499e35c638b307a0d2558774941ec4e8c20d233c8786510e1dc818e718e4d8a309311e1844d8e70ee4944187b10e5083b8f30772ec6a8b31ee28c4787b10e604188671362e851c6a95d29e4bc8792314c13e798ab1bc3087b12538c6b4e71b41a4b5)
(k 9 38 0x7b17444c1ac395ccb08a31c64ac8f9192ea4f4a5837a4a499950ee4144ec7d2461fc4d88305d27c1742d17d2ac7384788a2660fa149952f21149189d05d494a50ab065294f716d10a6a842942188478da10f35c858f71de27633c7b9591bc3d8f324638c7392904fa4639cab93f2b210a9594e2464a54f033863a065387b19e2ac89a5e0999ee55d1329e35c40d0b0f62ad2504793a0d42263788a088379252068f840c452262ad191131f414e5d8af1c639c1984519e19e5582ac3122631c858e31762bc088339061fc930cf0de42c718831561f56b0f315b33c858ab4940de229aa0ba4d82e8f68285392521c69014a598ce878e727e3dc678111c62ac266a689994a8987b10e21ea78899aa4941bc2eca71562844bd4f14a1ec3e92510e3486d57417633c598ba2842296a0a31e60d243c8f93e19c2284b21648c378348f72ac27ca711e2cc5a8718fa1231f4af1420ca24c9d03bcab13629c692143cc3790f06f3dc8591f0fa6786221c096348899261bc8c92332233cac89d0221942287d1348b02f07f12e09a1a47d38cae8831660d263827cc729444cef17635c4147721e0ee20aa78de21eb093d0ca20a3dd2b1750b4574d50f724a4fd0b105071aba5cc8296b2ac518b317653c13ccf0cf16687867a162162ae2bd13354176ae87b10f3bc9596b12533c51a7615633d0306509a1f4ae93e29e2d66a85a458818d7156226ab94311e1ac2aca31662ec7796129e1dc40d250a34a479887a4615e40c1f4ab0de294518b34144ec13d8342c23e8290f21640d2b0ef19e3da662564cc6792310547c559ce38821d0528e1e62ea8c94704d9e68294a19e898898a714a22621c9b1a435c33c7b40c2cc818c717621c7381510629d230870de8582ea678d21362e89a0d229443cd727e25c7187b99e44c38d0b35414e6a923284294b59330fa2668285da464bc2cd2521640c678b52ac61))
(br 172
(k 0 0 0x0)
(br 48
(br 183
(k 8 25 0x19e818ef21a2760bd3b13a1fc8297d0fa354528a390b604d30ce63c4b89d99e19e818c0853a0633cc30a13bc42cb743c28e8790327e2ac528cf1de434638e352492843d2b23253c818c72162ac3d8e347c26c7192523e2ac6193339c49429ce70973bc878779a60a553cf70e740c8585295621e21c8f0539ee38cd52ec186959532ba21a4c90527e5249988293b47c9282d9ee4642264ca5e2768186188742c44c8594706d2ecd50a539c678428f710b264ab10f2dcd7)
(br 161
(k 7 20 0x1ee43c34d2f1574645893d18e379472d628ca58650b6584a793d162858e3087916828879de2ae898ab94710b4bc959131568182ecb30fa4fc2789d98e0965a90320a2c4e711321e2c44c88714a4947b8b50d70f74ac878c322c18ce710f31c718959de5083dd3b16255c959450b116a738c31de1e6a590d20a44c7190b28e2ad23)
(k 9 28 0x34c978b52d651d2b24a30c4bca79253cc4ed6120a21e818c71de20643c79a3e23e9e89294b2ba30cc397316a2644293b25e7188297d25e2ae4bc2986527a7791f16640c6390d2768985b84b8734ac9d89d24a2c28786191f40c28a4589d48c28c8310321e638428ef2ac29aa390f2d6094478ab162174cf10b16143c48d0325e2467195308331cd31ce05d21cb51f40fa31d1f07d18e87879a1a5f419d3f0c744c5d8a79ee35c1f482a660fa8193d07d1765ac5389b1627386d2468c851c3dae61dc44c478899ae4bc508e312e3bc9590b4ec5cd7d0ef1bc10a5d89929e23c4b89f9862cc718cf47c4cc959192e638c9788b2163dcb708f9de43c2dd471f428e9591915d44c6b86bad6232678e320a25c8f8b755cd505dd3b2ae5ac4e8ef43c2cd1309587710a69869a4663cf70d320c0fa829c614e8f9ee47c2987b1061fc479252261b438923146284a48ef136274bb16b1320ee284d5116274d708794e2d66ba062ae0de4e99e0f743c2951f21a44c9292e39c21c35c5989924a29c1f5331461dc9d0a31ecae85190a3545d49710f09428c7f07d23e4583990639cb70be93213a6189714e1ec678831762ac2296a1232261aa69a1e16e418a50879de61843ca740c3dccf0b719e3b85b9c625e42ca99332965848191927a0de9d9ae0f74ace712327e0ee878559ee1ee7191f11f1ee5982e92355c4945091f1065b8cf1ce7988f90f1de4bc738f72ec3b1572c20f747c618e31a54645d95d28a4343bd135349f93b0b0a76574d397d2d64ac8694a2269290307b90f294a28a2a7a2d4b591f0bb38c4646f1de1663bd1312b2dd2f19d9b)))
(k 9 27 0x20a359131053cc29a4ccab80f4695bd0528a57429e8fa9614d41513081a6634c5386728a959191f42684cc9d1aa19ca28ca25251cb392521a39c8504e8de14e459252667b84949d0fa5742683e88a28c328d5094214b501dc550ce214538fa16e518ba0d343c798698b33dc5b8699ae3bc7387ba3e226718494d31f41a48b11331c4ed031132fa40c9d0d353c10abea324c84e9951aa17442c8505d0946d040ca6895a9611e8282d14b22c9d1a438ca32ba0993dc5196a1342dc651031b46aaea0414771544154f1a43e8e31662744d90d18e24a818450ca28ca510f02e9a68590d0c318e8982e93e15473828c6b8e32262e96e1132142a9750d6a68ab0993544989d14a414a114d2a64f416e4e94747c6983cc2ea7a91847a162161474152324a1768f83e8ce14a27a4e90b2d62bd6740c388a109d26447c8590a57409f274cf2c635c5d8850d62bcab94f29a574878e746448cb592531c3992b3cc719472e62ac4d8bb01cd052ba59c7d21e19c391732644ac7114a4946389fa1628e43c43cc72ba54d030990ef214a110534c46430d0f2066b9460de27c2dc66cf328c348451561f46a9571ce368b9a1a21e57435d472165bc718cf04f27a38c1c88b156578a390f4ac1cc6507f15e698799762562149e93f1a631c4c8653bc56ca68b5aaa28eb995d0e354c698650d746491877a1eab89f8bea9a48ca395b2168f8b588c9ae43c828bb25634c558a3a7e81a261562844c96a0de0e26a8d328e48c2886a93250c338c71ce2165a88999e286144878d721651c5093a20a274859470736049f03d16a2149589d1aeb78ab8a690a5d8918a11ce529eecc92f))))))
(br 30
(br 82
(k 9 26 0x9310640c1c8f724a5d82a47f38c2286b956152598338a31ee0fc87819c690665d8298fa484599160ce0d246c9f9270fe22c3e8ee6184594e0d21fcc70f721e1066b8b318e1263488b26427c9791b0e654ca88f705a48caf93b07e264e70b30a628c43cc71061fca388b27a14f31c690991166b8a7186478574ef2964dcab9472060d26b8f30733dc1f4a30f720c5d80cc278d2458348ca69818e3384713e3488f0ba544909090a628c550c422c3e89221c10f34c5d8876049083128422c6186313e31c518bb2b25140a9492a243c548290aa4b84ac5d86b4eca49131c614c2e86513225c3cc23c770fe2aca10c31c68f82848b15614c1cc7711e4383b88a07d21e698e31e630cb58b60d329d030f72cc2ac1f4b31c62065d85d2a405d2ec9739c3dc1424390b34c738459760ce358e331c35c8d8e32660ef0ce1bc8b3cc859230c62160ca6b9561ae81822c9d90b47c819662ec3bc4b98612e1c88f24a07f22c8189709ea3e438458621ee47b0610e699463082cc71a3e16c8186189705213c378a334c4189f12639c228490aa174b1)
(br 106
(k 9 30 0x1aea3893256584ac90d2ea4f47112b2cc25e59a1e0e2798a391e1de538a12bc829210831441bc650c21b44c84c84bc3110a4987f0da22c33c9729656490890942166898778512262844b95e113264f70f327a42c8993b27e5649788495e559a607b9165586b0da2ccbb13b2ae49c6b86d11625c5991f1426182bc931765647b87f0da2e83b8778cf24e2ac538f70711f43494922c4184c8c62cc368d72b22ec4240c80110924ca380911e29c148991424285d21c15e38838aba464869052ea21c2586d2420fa1bc5109724cac86527a1749f15d12712638c5ccd31ee1c6778530a72bc5ad2b1f42bd7911b52450849c7d5841f54706f5d48c90d07b8652f2284379325d4a39992422bd3d28a21e22c4f93320a4aca390d2ea2ec9e8d71542e95906b85d29229c87899256584a89192165145986221c26e1c93b11660443a424348528c5843590d08544c685452aa4bc4f59532241424d750691dc1bc4509a05d05335caf1662126787729e42c174bb0ef38c4ad1f08b10a46c9e87f21e4bc858bb27647ca785d28e7b8e211635c830ab1841349709328c06f1c54f2ba12c848850120641490e10a908378ab14629c6d15d30228cc49590444cc848a204d1264584394e5081743109a57414c1ac6f062288490720a4508a727ca9)
(br 130
(k 9 34 0x538818d71de3982d8fe0b64945134c31cf71ce38c0311cd6d30c31cb30c312430210f6056d34c7b885af21ae92869b624f46926429ccf0992ac264870932bcac81882291e1f4a907198e24c558af27c0e42882898e2680c48f19e27c5500209911e348552d64649e86f0d62bc2984d22c22c4c8424840644c9620a91a57507d25c0c46507783398e6996b1c61ac31c8b1e62ac25ca907d33c206699620c61bcc31842c4249a506126443869955424b09211ce147264589a10d27b8558f31ce5b4479521521f44c93e276618848d72b655ca78c3266264c88d89a6694a3843d6d0ca34c4c9235e46c561162484930b11ee26821684ada40c3588b0fa4ec578e729e5542da3e99e584c7069b620729098d152928b692518623ca78d318e25cb084b932ba82ae24a7196d2ea548651a424a54a8e2cc6b8c31a625d591c416c3bc6988b26438cab0799de22c93ad605343c4198e1e66b82c4a72f22ac8705b2420c46511f2465846b93e11f1f42e86730c3cc918c713e2ad0309f1625785383e98e40c3bcc310b2966980c45d35c1f52112e194930712a4ac9460c21945588711629cbb)
(br 46
(k 9 26 0x10917629c18cc30612d430c6928421c5d9522cc2845a9a610a5184f8fe04b8af4cc6190613e3f96210a678318cf10e1fc4b8bb0ee2d44f87103b87f27c424cf10a1c6aa9332a427d210a130c166678f308433d530390f32a4508bb08a1c46193339c2845d8cf22625c4f87f146114578b5166195b902214234c511626249309793d1dc5891301fcd734c738c612e7b8929e61eec7830cb527c34d2303b94e0966b8650e61fc718ef28c24c699661e621e698ef1ce3dd1b27e3bcc09430766988f94e16c9383ba1e1a43389f0771fc47cb50ca2663cc399ee1a6418778c338c738699669580ec418620a4718e719e21c338930772cc7b86909225c8526428c5a842cb505b28c2d43b05f2143f89706735c99042926114618970ac28c6b09927c73861976166578428d217639c798498af4bc898f712e28c439890a2548548da3781e648d3d1c642c898519de49c990d22d45d8778d70ce1949086112e1bc3886910644c4fd2716a6185a89727c27c69a1e13224ce708513e368699620312844295e1e627ca908195209387728d2b0d255c2d8819a64c8b30ca1ae368bb09921457ce71fc1ac2d5031320692a49f21e1849387314e1065983b21646c798c316234c2645492e67ad606f1c4b681114e30c145552a22c559)
(br 34
(k 9 29 0x718b121e5cc132b6851962919216e454818a5224240c99242518c72120c22a838ade19c288652521b4578739529e81ac27a7a3483797360448d191a113295830b1224610e518dc9e629c4b90b0de29625cab14733c33c439527b830a9214e31c7393315e30c55884a560312649790914e2c49086924c1f4518da116166518c70d2b585196b35c23d4909925c2c4390b6b22378e61625543e8dcaba372c48918d210b63d8110f5ac5494953c18e49815e4992b0ab3dc58b1e48c7d1234f431c1f50f1e60a42494b2066048b09918412622cb13020243b94b27a48430ad6132348d70310d623c1ac6912e21c4f5231ce156308093024844847d2a41dc12c7d0ef0c631c5784f24c3084c89340c1f5811ae1a4d30d31264ac578ab0673bc818499c60fa24615e498e20e4379e61de618d71525184acab0e243c7385196235c3493d1b59509318e1bca392b1ce724129891a66043694915e5450d085a8e44c90973062434524f701248c379c9083302ca9614941165494f18e2cc53897146544738c3162ac818491869264b5)
(k 9 29 0x39c5588484f851986918971f448d250ab1ee22ca119e296588518b113e186509251c639c978d719e31c5d8d2952a3814e51ada31c2c55505094619c39176146548548de25d6b14732a40cbc909246494d89324640c24c86919414b051b224843888b0c2918fa25d950ca39ca38bb54452c548390d214691a1a18e1327b8a111628e348509a643549034942142ca90919514234c63ad60da378cf06f21c4b8368722653d04b8830d2b5850a4633c4f8650de2a8132285232d619c5389709920c612aa024c88550fa5a813e12e039484931c471aaa424d88aa8c2162a2858a7a1627985d8d21241a4289522d42cc9329e4943e8e223c539211762a4d88c713d29e4945a9c9042124d88d239c2ccc309087215e9e8c725243c73ac2284c490a3321a6aa93216b26434b022aa1324f8589164849e88502895e498bb16aa888989f21e2ecaf9292163cc4f40c811042424c099110627ca884d0a62964bc7d085484588bb1424989e4340fa4ac9907214c619090922a4508478aa584718712424f4b5845962b6b2a51c15016952144368b50d310b2a47d12e044538c304206b8bb25c4f8a9655212922c4438932a228d59))))))
(br 170
(br 132
(k 9 27 0xa59133bcad94526659c9f94f19e1c64186ba4231c6986b8cf2927b9372e663ca5a2629c6396129e1dc4d8579ee55c9b8959a633c44c55caf19e5cc999c608a9094912b47d471471ee24c6188f99e14c5387b9a6226778a38931a65852b11f3553b2361ee15ebe8b30de226af87f18647c61d1b1de35d0f0d517d43c524cf1c62fa8f8b789f1561766a8a926e6b86384c9ae498638cf1f50b05d0330fe2bd1f23653c22667a1e2966b89d9de372908c782963db22624cc9472422ed1f29e4dd535ac44c3dc6b8ef242a3949057b022acb794f2ae654b595f29243d2b07b95644c7188b13230d1f09331c8d89590f10635d0b2dc1567185b8a31761c4548b98a61c63f8d33dc2850b1262642dcc30f74dc1f4548bb31d231de4c8670f6354678c316e51c9588714e26c4f8391260e6288a59462846b828c990de48c7b8831561fc2a8cf1aa23c2696f0c08ee6989b18416e34c2a9231843989322c27caf0718c234c7b87f19e1ae6a89f1560e427d2115e24c9716f2ec1f4a90a91ee30c779472e635c958a11c505)
(br 113
(k 9 28 0xc08990f34cc698c72ea25cc4879a9e18e34c6105d0af11f33c832768195916b1333cd4d0519e6264698c72a6564559161bc4845786f1423bc738f729a48c2796a2365d8c309099e1ac9f9771e630c7393716e21caf879a763dc91947162928154b19510920e45789b1764dc368a11569093d27628c4c88b27c26428d6b0de2045a8f731e684a38d31562365d89f27630ca99234ac33d7d1ec4d8a109f2ec5b8c714634c7b83095656c2a45311f52c2043487d5ac3783dc8107d1563099914b2660c27b923312548bb4943dc27d235bc4ec156a6893276564a5879ad60fea7a3eb188f8610312a53f05daa64eca3a060614952f0548408aa8f8bb2de4bc8194b27e9583f8699021465095319e39c4f92f2065649184f8b312e1ec4d8a331c5789996b2460e4929a12b25482e9769088f93213e0c427c991232ac2646f2b213e264b70a913e798578a22ec5889230d050b511621cbb95f16e19e2dc4bcc758cca9370b553c27d2b11f4fc20d1b18634d0b1370b3a5e56c2d91f2bca584187d25c3547f14219e4ec299574cc8d8678b512c4c8419a619e4949b04fa3e5184c8af22c24a4f9832d626cc395d09f20c19c4f1466384192309631c4ecb193e4dc8d9ee1262ac4d88107d102638279462844c87b2dc29a4f92f18e4842d84530e574b18873bc16e52d250b157437861031126428518d62045744b1362844c9e625e51c928c715e1744589b10a3dc418d51e623e4397616a4cc4b88327621c8185a9ee9585d8cf10e2dc8d86d30d13)
(br 77
(k 8 27 0x2646985d0d621e4388b14666c4b8bb2b22bc5490510f176798a7a164841fcf70d34ac1326392321621c798a91ee2bd3710f13e598284f72c434cab08d9ee1145989f2d6264829333542bc7990b2b25bc87937125524408c71265b83698613e2ac3d92b15e214618539262b25a855ade2b624c9d8f308a8d84988d90e2cc214811e6236ae849ad62aca9162236174a993b29a20c799251624f482882ab64c9ce21e0a93cc8785b4eca488d98e1543f8549ce22c4b89291320c34cb110f2de4c834c378622dc4f87b1060441095120a2c42295e484cf)
(br 59
(k 9 35 0x2362dd4d2a66545ad4b24a5149f84fd1f6ec1155d2b220a9d85595b0a33bca595916a9981cce75bc2362ec4b96f2b223c5b95b39d7311b20c2ec3551b1622bc779ee2e62844785a92622c5795916e65c51a421cea38cb91b0bb236b9a4611f3cd370f70e726e3bc3bcf346cae87396ab082ecaf53c0fa738518af0e73dcf316a5988d8b79612e653ca388b0e25d98631c28e2bc7b9e62143f89918e25c5a8c324220ccf0959e612651cad95d10a5bcef17620c5993734c48c48cbb27628ab986729e4ac1ce2d4bb6cc39cb754428c598e714e2045d85d95230c4c93e1765ac929ae19e4cca395b1e60a933c2ecf315614e9795b18e8f8638931a6544990e758420c4bcf346c51c47cf34ac46d3b0799ce5bcab90527630c638d348d030caa06162228c48c22a41146d12348428d5d4f41ee53cd71522ec5592f19e1ee5389786ba069084f8d32cc3cd3712b4fc152218b527e2c51f0f729e10267a361522d4932461a62eca316e1ae63a160a498f6053314d176c38caaee30e978309aa302a795d04ac612048f8d54ec2d4b78bb5ac185470d318e40c738b71069184ac829031f421c811232ec21d1b0cf42c368710a32646ab320c7146c088b1a62ec4b9232ea04a5093d10e2c4e487125e264930671e634c428d711620c6a8b7176248134a72664f4828998ba51c3588309f1b44b90309f5ac3e8a312f24c10a7390314642c2cccf2d41a48b02bd235f44587d574a912b13b574b59471162765a94f26619e3cc6aa3625669829d5d2d653cab92b1de34d235450f)
(br 41
(k 9 22 0x81a0aab94713f30c9d96111348c9789194e604485250a3b0248d0b13b09d9772d66b86ba8eb089927e57497b2e2cc40ce7091ab644c25e9ea76246cb8bb14242c4bcd711330cb5a1e1e68d87d0e72d4a48798739760f34bc7b8829ce21e13e97a0659887867ac641833d1b24a414918f70b339d3b28e4fc2cc818c748443cc315b2163cc4bd0f16a698a392f206242829ae25e33c5586f07219e6993b0d31ec918284bb42c4bc930932dc40cc3085a8e53427d6b2a64ecae92f35c30c2ecf716e35cf344d731213022bc438a399e2c463840d214bc284f70f32cc3dca995d4ec415571894fc3cd1b10b2dc31d2314b2464ec618bb39c4ccef09ea464150f53c2d427c24ca71aa5bc518ef08734c6b94f1934cc2469e9861865ba1e2c43bc7b92348448553081a0a48c9d93f16e30c7ba8e13325e538b528e48c588930f627ca796b1862dd0b0af1ee7984153316f5ac3bd5f2ee4fc8784c96e40c9d95321616a97877a461564ccf71e689824c2d4a7ad69790f2de4fc998f746d2b)
(k 9 25 0x878f7152538269161a67783e9e62dc16c3cc7d2bc1667994610f1f4b503e94e4f843c7788b10e2d4599a628c99039cb34cc710f716a1184bca90a71ae698870871749185493e2667b86996a28c5b9421ae3cc4f87116628cc313325e1cc3884991b30c7b9231232d4bb04144d25e2645094e2dca58b10e73dc47c47d052162c4b08f716e5983dca73bc2dd1b53c2ec998b11561765391321628c458a39a628e246539ee2dc28c991861865a9061ae2d45cd3310f20a699490d340ca9887a5e16a73828d031de918699e625e39d1b0d31ae8585796b1ce5b8999473dc6b0cf1ee2dc5087995e1ee5d8c310f34c2dd2f0f74846385d90f35c47d230d739c3f8879de11b33c3193b1ae654458c340c2967988316e15420c970fe19e6992318628e638ef0d335c34cbd93f43d0501750347c778f706143c28830a0a0c22281a50528e4ec818ce13234c5793b3544ec858da12340d5113b23e42d2f2b20ba34c7b8b115e2484cc5ac8b3425751f2a431ccc85d90b2762dc4f9512ea998b5aa60c2214990995bc2645d0da0c261a261865741c8d30f74cc18ca10f742c6a84915d2c41854f1522165386542d1b5214f42ecab1e68590306f43c4f8284539763cc8108a2164c91b0ef48c174508319322141d93d5ac5b821cd32c41c4589261421623895e18639c798992cc53ca38d32d62c2798699261de4f8599ce21e618992063e89796b1ce19c8d9050f63cc818b30870e23087d15654830c7110b4cc818b71ee2cc9789944c5ac2c4699ee1762a4438ab39c39c9f0972163cc4296e1766189920c4ec48cd31863cc859130c32ac8192f08535c5487b9660b62143e932518778438c343c85873a0634c4c96a1de1a64c8e712329a44c439952d42bc6991629a8d8f31333dc858578f72dc1bc5d85d15e27c228439521b47b88135c6b4ac2f))))))
(br 198
(br 130
(br 172
(k 5 13 0x81484144499c60de4e94f1ce548cc9860e22a84d042348204691e68c8204691743cca7)
(br 158
(k 8 23 0x2e65e4362b7a1e4ac4ad2f04a294ad8bcada1c6858a696727e55cad8a528e43ce49772dac593b17308b5e408a308555b4a394f54c0c430a320a921e19c616845e4ab8d325623e19c6115e4ec54a1214f13e2c45b96b5e42a8a5087af24c892040952684288623622a8c31324249fb2208a08fa1e44cbc90b24e4644cc49142a68c30c7204528251a4b6b322f629a4e85b56b1545ac45152c48ad927206204a5893a8e54cb5ac23dca70a733c598e30c24245b8c30bb294dc8990671de3dc264e333224ca30848c24b8a69a64ec2ec54aa6212b093f0a5081184349a12c22a835c5d942c4843ce719e2849d9d1372624d08b72c2578578991245d)
(k 9 28 0x18751c878b7a164fc19c9f9874ec5ac9d8e63366982954726e4ac9f9210814ec389791625bc550859471532069b879a7e928a3a321bc464929860e284840d251e6424a9aae13a07ba8e9296d2122a96f1474ac4944512b54c2685d48442c738ef1e6538ada1e0674ac85a4eb08618408a78c21a431ce72762ec6c48493e19e3884f98628e8cac22c499828c5d28e5e4991445ac47c958ce4845bc5bc38a4a30c848358c22762285289e0c2128269622dd610d30d22e8b096f10b66d790992ea1362ec398771060d4388d2288a38638d2bb847c90ada5f5531241169d89f1ee49ca385d13b61c8495217634c4cc671e6508391ee53c518e719e2c4550308aa3883083212b34c9903cd811329d8cf0a347c738af11433c43c99174cc87383083888a588922662648794729e31c738a793e33c578622fa21e5f4678c239cc30bb09b1321a61bc4502a308af14204b0de2ec613320d6248311342a8b793e4844cc391c9072484712741a64c827ca38d22842693a0e41a8618ba154588b59021c45105087994655cbd8c72de204613320c23bc5d0813dc738af2dc1421161c4313920e4cc8972424e85b9332041cc6f1621191cc990550644cc5d24c0771851f12e34c8c89918e35cab8939de2bc738f72166649089329c2262e847c359e642c8990f1366782ea560d2204350c225c638a30799165587190610239c3890e2ec1c44093e19e2bc638b32de13e5d92129c0a6478970fe20c1a47b11629c9096b0d61c44393a13327c5394254a9a14e4ac9d94f14f42c4d89bad61768493f16d52c938aba0644c5bd1911f29e718a7afa4952f)))
(br 166
(br 135
(k 9 29 0x44c9594b2c2d785d46c4e8af34627aab8d3b32266c38d31a729c71446d7360c42c9eaf218e1dc95ad60779022e8a32d44ac9b82ea7a584c188727c44cb192b23634c71577216b3849a9e0a71462744d96e4ec22cbb0b19612dc9da562f2388d321616e4385a89727635c6989b33cf716729e4ece097334a584c097b2965247ba8e16e30e499471524f495a5e146204268518c225c979192c4a88cc821cf30a22642bcb7276d69a71a61529585e4f75842dc4c92b1865442287128c29ecca7a42c39c56d3d4cc2b689ade12b1131a6ad96108159c518510511027b845a9ed6a360fa20434c6109261cb108daba34c34d6f17642c5749b27a31ed39672562d52f65433244c7391b71497893ace1329e93b1495ccc094b2f6574a8b221b12c2c185b9ee52cb392f0ef23235cb392f13265c174a726644c2dc27d1f4ac1dca10cf26d8f08ca3ec887b87ba762768992f1424083e8a32c4256978979e64cc9d895a9630cc896b1627383b96715b4ec6b90b23e44c4ed2b29e1c8a39a6da83cca30f739c978bb21617358cd59813322659112b52c47d131621522cc79838b2257830b2a05d5ccd305d5244eafa13a0d628c670611747b9731ce4ec19caf29234c21cbb0672c42ec699026dc2cee4b2631c16e1990b19e55c4f91316227a618a11ce2929dade1b10314accc8212641a93b0022bc184a105d06452d511491241322e84d1423483493a07b9022e8aa5a82d4b30e731c174a30a35445782a8a32ec248710d31e62cc9d14409e2645097b3222eca886253c438970310d21c44f897174588190bb14b2d46990264ca49c924d75)
(k 9 34 0xf725649c588a33cc428990e32ba214ab98b1467986913a1845a97626429d2b0a32dc0fa264a35acb79210c59c6a58970e351c67a3e0518622ccb588b27a21cf31c60ba5a8429761c64e8b126e57852d1f4ec38c2bab987f24261cb18612961e64e88fad62c69793714229c4b96e12e40829cab2ec52ccf2de8d847d734cc14622c4f9572b251cc09730d64cca58a13cc678b12422d4c309904f9ee0b746d1f4bcac88b0de5e4538b32fa5dc4ed2124e54cb58cf26e51cc715715e18e8d9a60812664acf30ba29c5a8992de24ca78bb3bc1165ec49d2b3ccb58512962646193b1766b84bcf318e0f32bc9d9ee1e66789318b47cbe85daea296778d31195ac5cc978ef17634ccc97d1425642d48b2ae5d56309f51c24cbe8a98cf15d3cc2d5675cd791191514edb50f72d6958b99ae119276aeb4a1e628e7b9362969e86b8a309f3cc5d8b51a625623ebe9de618ab93d2ba2ae38cb39631a62d5731274644ecae97626c7b92f042aaebc8beb6ac882bc27ce31ae34d5d28e9b87b8e312b5f449ccf19924c38c27a3e1c64acef1474dd3344c2bab99632a633c6198734a2ecb7a9209b65c6b9131ee34c49ce30c348426d3317d53c52d1b11f1ae53cbb1275845ad3d0a3a262428f92f2363cc588f7292b98be98727651cbf87d1c63dc97a56858338349760429e68c95326e4ec7195e51c2a56b2ea242ac871a7a2366385d8a913e2ac598e32a64ecbc9ee52c5a8a111b30c998639321812bcb10c71c4e7))
(br 82
(k 9 30 0xb78e223c45aa653c338558ee2c450844d731841548990223e348899524cc5b58115146c47c7d07d5242928688b12b1f454879aae31c4fa961e646c4fa6e1e644c939811521e68fa8e1e634c3cc3393735c638ab40c3cc4950d206738a38a926626c9e96136266cae96b14f1f50f12712f52c638f726e4cc3e93f07d5aca781dac24f431ca914951c29d0f42c1f43cc558a721228d2f0d71741f89293318642435c478d318625d8305554c638e71c4c082ac71484508b124c1e62ac4ac8d90b2a66985b1c62ec6b8c2664655511624845b42857d2bac08810bb39c1d89310b2a48701d8bb29e204459ad12f29631c671843e8358921c626d130ef2c438c205812121f43b92b0ba7b8908718c2518336d0aba9e89292627438a5cdc92421c69e9c13225bd750b58bb18e1c471b424247394f0ba4acba93324a5489593321221ead8ab2ba1de90855a36b08ae9872965b449889a1a4f4585731812741c5a126ea883587ba362129589ea3e1eed2853d0b2069082a8e7256424ba921544114908a924c54c4d9510f338ce0a260baaa2d988dac2cd8a5b0e15d226d68d724a9b87b9620c234c159090e61c4738bb1420741d893152438c192b1736e46187d15240c1c8293022c438c1f50f184a36545bc1ac1dc2508a2745891319c7b8a309218e274a88fa0fa2ec5d12610254b129d82e88783bc67206518d702a12f43c6b9a60ce868b7a161ae3cd531840c4929750e24e8189262167b82483a18e11f0c49d1f4409320a92266649b83798e34c2a83e93a524691ce4344382116248559)
(br 46
(k 9 28 0x1460a13cc19cb727616e1f8ee1c4ac8278871f43f89708a14e284184d30aa1f47b83f2042847b87d09b204e70772bc4ec4096a109284478bb1a6186408af0e2288236b094938a544214b72b226c3f9861ce47db50815b42ec5a8492b25387114b1f45789716d0ef54484871292868c608521c7990b2765ac9988f94621e618712cc4ecac8b52a421c2ae979e614e408a3a6610e5a8798a716aac82ec8754c30d3b0a32dc8487d24c0a728c778e70fe308492b21f4b1031851292544daa76464938870b55f41022a96d186799590f318624838a1a0922da5497d1a49f1a69794f0fe5844d85aa36464898f715e0e4388b127a5649090917d36a188308b51a41dc491ae24e28eb68f725e54c858d716d3cc8995227a5444f52f06144c90821236428978f72b22a484a1a678a48b1a163dc27d371130d742d470c32ec434e709da965ac9991f27e44ca99e62965cd771130f342d79157296978425736e42c27b93720638c578e70e24bc9f8cf23e42489afa92824a9dac24bcc89b12f24cc9e89d98606433d510a20c2a4851c87624849211512927147b82533206484921062268618e212f2a25ac812c24257d16e2c424e8685ba3644cb083093b43cc8889b321c6848618e228e9097d2841a41ee4cc531c6408b5312242618b71625f4698a342c19e0a25a93b1e61bc1c82914e54951292ac84f892ba8a38972a62da858518fe146be95729e2da23ea386194b49cb59532d428cb1109342644d895733224d3d0b5a1e6991917523640c6989da1e5b49eaa2147544850610e31ce51c859031de5a9091ae10a798ba9a61a69ea5e2924bc3bd6d092868b999716a25c848e349499)
(k 9 34 0x4ad53276102a89092de4bc9287d1544f4f70556041622aada1244c84256d21e4ecc0887ac2544184990fa4dc9d1525644843509a0e71350d1592d429e424ae8cf16b0d324cf315422695aa60798e69d8ab2920971f449062378638f31ce308408b109215e4584998eb1840b4a1266b8578d22d409d9ae39dc5574998caa064ac43d7913b584799892a4204579512921a451a1a32a24c9e9492de144d2887887a5e3cc9590d332604a48f72043e93227a1ee2d64c87d10f65424cd71e6b6a161324ac878f307d25c8594915312b1f485b2a18ed290d2dc1349e87390221c378d22cc538b718638a3e80d1a625c5182104a8c95116a5b48585521a2c49094956422643c8492106947c2a93b1ee53c185792a29e87d2b24dc8693a0af3cca5989152216caa4a2288794913247c9587d30211f2645484c9364ac868810f74f458ada4649092551c0e21a4bc8190929e90b1321845b9593022a43e86b95723692b5a16e13d1ac8783324c5a94f1ee1ae43d6f13d4bc4c8a90fa564c090a5d40811c6ac8a726658c4da161ac578e72e6574a89610baaa229e54a322969292b20643c848094852b22051305b84a508c18aea26b58215532b25182dd53184434990cf0cf27c498c31a640c798a31812043889914910d306518c221acc8a4a1223ea58819195446d4ac97344d470a3aa25748c90f2de564859623222a453d190e7184818248611ee5bd1f11f52c6550f28e0e2ba92b0f310f4646388c9c61027b8b109b34c2a8b50d3114898af54440c898e32563490b049c4955b66c959532a2309c52ba38a878a9ade24caca920e242d094bd7d)))))
(br 168
(k 0 0 0x0)
(br 88
(k 8 35 0x2acab869ab643429b024bc8c9a5184738af126a695914a4841285198114a1024ec928aa5646786f28e34cf70d62945b9572061ec518c325c5389b126144438908fa1027990f04a20c4c83e83d91f16e19c9591623e4b89b0698b64c8e71810a329e698971ce19c5b87994a144770f71230a25bc8d90d10e174528ee2dc73aae0a39ee43c3d92e47c8114710f29d031840ee24c5188b02a5b4258a713621c41a42604af0d3284210578ab232a68972fa094ac8f76643687f)
(br 16
(br 48
(br 115
(k 7 25 0x538c329caf8532ec8284516b1664b85a9321549f9470b533c26443c7b9052064b84b976338408bb2ac26cf309735c12e26c8110a4184d8b50bb214690cf13612e438f621e5b83dc869230ba094bb2943dc678c3156388a68a228a5347d0e313651c818970872ec3585da4a1f4c7)
(br 129
(k 6 16 0x21e4b9ae214bd8a3a3e29ea9913079af65d8294bb0a220ca98ba27e5185d8d34bc50c9290b0fa4ecc709713a678518519864bc6783b93a174348c7176238174cf2d422c3cc9948c33cab)
(k 9 23 0x38c19c3e9e63dc638511061c6678389aa1746b8970972ac3bcc30c31562ec4b89d34c4f46a86aa5e48c4f4d328e434928c096b2324854d09eb2ac48a698e0b321c5d21418e33d0f1861a6a38849c654c12d0b10f2bea589789299e30c5b88715611483041a1609d4ad0f41410a698c315617c418698c30d34947735c414a695d25e46cf317b0ce0d2a790d125214bb095a0a176978850a5096438799ee0e46784a0b725c528baa48ba8a6a4210a4396a1ae31c6187b1e61f4214b712b3bc2ecab1c610a8d88694a5183e86793a2d4204ab13205d2bab594714d18cc48d70ab28e464858a6a264348104a31231d3d14d5249290a2ba0d25ac6394719e25c65521534da8d73125244d0878c7584b695d48c1a62ec3304a44c2e84d93a264a50a50de0b42e8850692ac9287d0ab14a2f8ba8a54bc2146399e135a10f321e28e7b8baad64cc4cd3d16f42469d1916f53c5bd2305d94a43d5d04712e1743488316a18ea38c319e214b084a1163bc6988312e1c46789910a21e9e9aa02a288678c328e2ac7d09d1325d46a99543435c2ecf325e20d2511b14721c7988d9862ac8592f5345bcad94f2662de174f71812666e55d10b5b44cd475247706ba1e3dc294770f71e60ec990a23bc20c630c338c2947d0d70965584390b1e638c558631613bcd50f32cc1447b8b51e65bccf0d707d28c4287b07b20cc716d3b05aa1e3bc2cc4bd4738c9297d0275492dcf7097106558438e35743dcd70a50ab1c65b8ef28e43c4acd711930ca31b909593b216dc946274a69890f60ce458811a1214ba8694f45246aaba5d4a3859ad6274a314e48c5f48519e30c2e92529a53cc48a6851ada5746a8250ba43c8c913604409e60812146a82508e17429c770249ee38c1285d29429c8305d1e63186a96613b27a5348528c1eed88e21567785596a0ee21c9d0a25d82464c88b58c4e83f12e29c5296f0a3246878ef21614a6b94731d1f)))
(br 132
(k 8 25 0x5128c5750f1aec88a7256494b689928e6240549f94f10a51c9d0852da47cae8f715610a6998955c09743c719a108558d5d4ec22c4f8c710e2dca385d12e694ca8a31322748684eafac0852aea2ba2684e8850ca174b6849132704ba9a131222d451731a60a2228a33020e22e84f1232fa53c858e324a5d51f07115652827932498354e31de34c850932946baba6c42e85d89f49421432a7a07235d7903297316e2a88b5d447d6d08514aa285db0226c28957049264638620429de35c9296d19e26c4f8622641aa429251ae2ecd311606f0c4a38bb1167b88712e31c5f49d04eafa829750992954903592b2c213c2acf714e26c8513a28c828498ba49c2acbb0d521c3d8124312dc13a1c9de0924f83e8a213a2295e01ed7d06255c655b49d90d0aa5d42287d2d438c698d708d8b51a643c5d30c1f92932a4145589318e0b424c550a227c4585a932274a1)
(br 144
(k 9 31 0x4b82e8671266788714e31cb50e225c3dcef0a71146989e8c096aa39020e4518250b68724e8639472ba58c2e8871362ac6981904a30c538b513414a2dc8b0b51562dc931aa1ee2e8a71360a64e827c9d28c3115e05520416aa392e48c618a710e26c8d8af39c494534b506246c27cf714734c28e339162dc268458e228c578538378e24e8250973542ea4fab216314a4f93b0d6564438a315e0955d12c12e2e8b70d61341287109327425cf714e30c188d509328c4d8498a696a0c4528b714650c938f71ce5648314b1132d46191b20634c518b19472942689b19c25ca38e70e2438af6dc13e1564b8ef0f65a8b709a26c4e87b91b1162ac710ef29451c5d49f1164dc939051362945587140c3bca305a8a50621bc8334c2ea5a91b18626c4388339c57b3612e16a34c9390319c6a87b16e7543882515e28c08a1c93a13a9e81ee4092e26812ec0902dc861b429581c8458832946a8e72b21345789216a3dc638a315e39c1c85aada2fe52c7b8d312427d790e712758d5d14d14a4e88595312f50c9d94f2c28184b873b4aa3840c9f16a2ac618d31c658d2514d5647d08990b27c4e84b94a56c7390309d18c4d85a9264142d48707b902558af11628c6a97613a3dc698bb09229e11640838a664bca5125684124a707130c2ec4149722613c6f07151c25cd516e0a51c4a32b21432ba54c8194a2dc2051f2de53415440926355b915d156268528ba2bc7388735c44c718c716e4f4b08ef23648c2dc678ef12e28c22d1b354738619630e45754f1231de5388f86bab28587d16a17628c5d16149442c2ed4d51c072a689316e3548592f3429582e95940c85)
(br 75
(k 7 29 0x9f0bb2ac428631260a63283710e29c6182996a125810d628c06514c8c8ab1261ac438a315e30c24b025b89909a0c88b14a022c6514d0ab1261ee4f8b722c2290b0b61dc4f10e10a1b8a71860aa3dc7390b206584b696a408535ad0a434c8294a125810811ec3dc9293308344c2184d1544d8192da34c4290215c148a506e30c538870ee124331461ac0104a0e44e871)
(br 0
(k 9 37 0x1063484bc4f1ee2dc1a82d13e189050f6114176ae90313631cb0827d2510633c6722611c5983b1aa34c268b708a4589b604618a7027cf7154508e714e214b50534670e21992602ed25414aeb02a49452da0552d4698e325626c92a5e06218e2140a122c9f2ec550bb24c13e5db9229c6196d6b40ab18e278f30f62cc550b549c495050b60aa6989b1aa1c4618a7056ba85d8c70a629d3d2041342a8710f64142284a047156408525b129c508250ee0aa1c87b16e09a33850b924141685308a27c6b0509a6464138c716e584a292506a2d4870390690e2494f725e414e48870f61145395e28c21405b1a43122c5a87b1060e49d0b59476b4ba9250ce14c538b509a0b48284513e2480f7204228250671dd811261ac5b91630c5387113a21c5194a56413e3484914416a428b71763020d36444eca98aeb5ac09ee10ab09452da0ceba8b31812946049316e1169e82798e1142d4c30c31ac24d2f1912ea46c4ed8129c16e429ad21cac813c8b4148104f1c4214390920621283889316e2949d0c31440c4298b510e31c459463282ac3b97506e21c358a7204328b51461341c89d0e214419)
(br 69
(k 8 27 0x40c6390b24619e698ef2bea58a70852927b88182e63c214a5a260568f87b95e10a4ad271051032756d0a490a2e6a590314a27cbaaba13e2948289d1861eea18408d62bc6a8932ec2844091f24e264428b9a2607e578b711324c8189e1e61532dca19470a731c339ee57421e7b9191266986b8d31de494ba8c70af5151301993a13cb68af414214638a109450c51ca58cf34c638931195741a4538452bc0714f1132750304f8d51e62bc358aa1aa428c30ef24c4e976c08338cf0651362745087d04a2bd132062ba534852d444c47c4293a12647cbb2f213a81852aba0e269a7a0e226411c4c90a51862564439c9)
(k 9 37 0x44c670852d42046b133414638a716e1143e84d0a20e727c5585d0a11131422262849319c8196a3542847127a2dc204284b527a638431361ac15633c8c92334c7198f29247c5d98116604bcd343c9386706e2d5b126c4bcef09b44c16ad89ce3dc204558de14929642cab8b30ee44c7b9a635c29ca135427a5398e2dc8503625d8d70c62ac718d515441835d1324c5b90230c6984506f16a4d90308113c5386b16c0d6499131f4029a4a4f9768286218e0de35c6a89325e3cc4f88364416831c3dc4d2148182d19c032269231ac3e80924a4f4a296d2ea1942887120a4c81f4514a69492f21c4998b519e2acb38f72c26049290a188c08d25d4828218931444d8452bc174214958fa10a558570be14c4189393e10c2d86709e1c4228c71ae2ec81b621ee31c5110329c1561c5b130c3101a2d44d84298125e40c6b93d1363dc5785114e19c1a8830a60b4638ab2844c94601ee41afa2ba5a98124a4f48514635c24ccf16e2ec2e8a10932bc2d86227c169050fa1142a8428e2144250d68b504a31c598652645382d08a19c2a90515e27c2e829a429323e8b71762487b0174b50b64143e89b2045090e56406f13e26c671aa1a43885d0ee5d86b01a0942289306f28c618a71321ec4387d29405d0aa1246383227c204b520a494378b715e28c40c518d32962d48788714e094428671f4414a13422958127a5641c8690e2e48214328498851a43dd811862943dc6f14b1c42156f067a5e8187ba8e12b2151307d27c47d3d0b55d440d050618fa938619ae0de294579490d62642864cb0224c2a84520c24c419760819321bc5b8b60e22a93b15e0e22792710a30c4d8b528c310ce06189f16e0b5b113226c3584f0c45a8670920c9590f672429a1245792528a12c7d136092278670f61342d8248498fa43c8684d0b626c6b0671a49193d04f1bc1f43586f13635c248819e624e5b84f0c45d871144214a106521c9d)))))))
(br 172
(k 3 3 0x6b12611e2687d)
(br 166
(k 8 25 0x539ee2ac619c9147232699ad1e620c1c8638d321421cbb1460972dc7d27a3099119e698a716e30c5595d09995d2dcaf0c21565d8c890528c34d9519120ad28c094f2840493d2ea188308ae88b13225c7d27a0ee38c508690c2464958c0a1a51cb793d29e42ad60699322ac214af1762843127a21c518190552661341f48f27a53c0887b12e21c39664214539ad09f14eae84291653c1f50502230c4c8872ea724930310258921848513e51c518290aa1f4b50c89327245a88a10a90851c8587b96e13c34cc311f1f43bcbb0bb10a3492f23211b2ece715712e678c20973dc5d9751545d469a4224c4f9913322bc5d0b328e2dc638f31060b720ca308a09a5584f1ae27c4985515e0ee694299952564140bc478499061ec24c9f0d214d8110e156309191323e8309760041f4878770d34146b9190a6114738f729e21c5d84d0ba4f4618996641745acaf18e13c348bb12451)
(k 9 32 0x24e2657d05317434c4c98635422812a7a27a114beb6209a0084f4f72fa248d88aa1333dc9e8d314e6846a957392428368d50ba25e27650a3e1aa8691b08a4f50910f16f2145094b1761544f9572c6054b503134a144999090da548c082e8ee0742984908a38ce49b125e2d5251432063e84cb320849c642d7d16a4143eb221420851462e8151165f4698451aa372918b5184e49992121f454b1215315e5ac7989f2ea2ed7910a064c8909022624214610da56d9514b4bd4f04a44c6b8f3292be9a139228c48d3d3024ec0bd950478931462dc508d70c4a49953926840921433c4507b90a4c8be93d2766548192f38c0550c49e90a114548ee21c114878a214320643443b6253c14e04abe9094bc819535e448da5053a5ee485bb02116ba99527a2462293b15230829c48c99226024a98455f4ca8bb1522847189f2d410f184992a627c5d8392764bc548a106138c4d0e33025242294f16e25c4385590a54c9d93d1b423e24c94923354dc9a134a0a2cc95332a3eaba17529e34c979a521a49404a9d90d2ea0fa978d8a46ae93d0872f22281287d12e718150a1174610778c21142e8e302224c4189f4240e82aca905334c1f54707735c4f8ca98e38cba853c7d20c5d847926074508625285e45d9aa4dc4f9a5332644829252ea174c089d94a9081451f09e1bc499956c4678493022bc8789f3920d254aba644d09290aa6b46a84bd5d2948293b0fa2d4c485d28e4851909d8b594728d4925e6f4624a390b284a992325204ed8935a4ccd29bd156284610621545d9c9524e682915e829b906b85304b932829bd156724a592f372a48b5312848a4b626841a4a933214aca92121a1f52b)))))))))))
(br 107
(br 78
(br 82
(br 56
(k 8 19 0x4ed33049a6626430cbf0c4928a293b2a62ed4f049a06a38a788faf67984ed0f2da495290c329e28c4cc1b0d67784653325247c4c92d28e2fc34d4f11f49c4712921e44d2f04caf65cc5495f0ee10f30d912c24a44ad3b23e0d644d3340c5988f2a22565f87f05343c949732661e69389da5e2a48fa9e2765da1628a5441069d9862648c94f43430c798819062cc47c7f28e0fc3cd290c328c30c3711929e2a4ef27c2eca586b1462cc3086724a44c2ed2b0ae33e8584ca6e0971bc4ca6627cf7)
(k 9 30 0x17e8191f53c8989e88e1467b87b8773cc2dc3d8f31ee858519034cc44c9da26bd8b710f42c2cc87aae4a45394914949c3b82153d4bc44d1f0a32ec42c8f087ad63d885a5608e1ac378ef066618f308740c54c8784c9491a68585704f2ecaf92710b2dc40d1f0d33bc11e829862cc2144792710e978598819a624c4785b3cc51d3353c0844157128a49449499a264b44ed0f12f0ee2150b11339419c8c91e2764949688528a9b9ee0d342c9692721e29e8192b0975ac24cf709e19c5b8a31763946197e3088187708b23c948a790e548ca9051355d59106916e14e3d8b310630c438a327c46813c770f32922d86f1060a62a8278420d2228279322a440c610f3194194214611064849289f28c4b451aa214623c44c2d845ab24b44f8ee05c44c6f16443c4d5052269b8858d32d627a8990f4bc4dc5d92b0ca7b84f81bc7990f24e82a9e2ec0f60850540c9688988b16e4cc9690f14f4bc7711f1fc1de47cb7a0a0f63f89311e2ed210c328c06505a05a468ee2c84187217c2a8248f60f65d87f15211591083146194248a713e1bc3f8a9176234f70530618de11c69949176348a78c228c2dd130556444fb1a1983b8d310320c3289f0fe4ac5b84c94649c548bb1865f8878199860945f87705a2dc519332527286205910f0c7414999130b23dc5d8d23cc7286228c339190d612629e458188f6264518a786611c16845a063088304457c1868992f24a53d3b1a53dc5448332235a074991a54cc9484290e26612842a8a4650d))
(br 130
(br 97
(k 9 23 0x4c93b2926c4248912ea534879791de4994f2e257c37a7a2264f4a1302302284a4a1204d43cd08ef2925f4339090361c4a790a0622ed591574649092507110a9389297317e484ac9e61a14f49393f29e4d50310309643c7986f1065d4a188791924254c459263bc9494933c524c0921142214b713f1ec7996b08b534878b35d46645f96f57c5d85654f52c6653d0a311656c9f8b710a534a595f5244d49ea52119564c70a4a06a981275ad914aca59de14f2b287a760ad40c52cef27c5ac83039a561c43f88790322c4287b06125c2597927a2e6ad95310627a7989da9627c9902889f194348990312fca58ad032ad62ec9d94b15a25c5fabe8989e8bf0bf56c9090f13d52c5d8830b1a1e9d8a79a72b428ca58961328c81f8de27c778b711d1f0a789949c848baa964f4b894d1065dc94881a92484898be8b897e2d65354b27a4a48492147c47cbb19113e63893ace09353d3b2861661664c8830b613cbd8b590a584b38b59424ec1fc43a0624e2b48b0d231c1c45b91e878378ac8c71a42b48b16627c5f89957d0b)
(br 103
(k 7 27 0x42c8595f2a624d1f10e13c9b8bf22cd08830fe5bc9789716b43ca1812d5914b2169a8bf99914c1856f16b4f4a2825a320e68782cc3929c565a108faeaa3a060bea965bca392f15a9293f252a4822d1f2a620c9296f10352c49d0f26e4bd57097059a3e24ca4916378979de3dc4fca5a2617b09e5fc4394325e858f72ec1bc5ad1316e24d0905984a4645686f0d22447b8f309e1dcaf)
(k 9 38 0x7b85149f24e8582a634c9931a484a994d5bcb097d25ea795f2b22569388528e858af14529a684579612565f4ac9ee28c531030a48c742cb198d2fa57ca997314c4294d28e4949f8a323249c5793b5ac40d1f04689342da50a393249557081a9e28c7bae228434cef08fad6898a389f2e25645995f25e584a794528643c24cf7242bc8634c097d0c255c57885264b0971286514948ef1ee15f5f489a5622651a1212609352d2525651c338971421bc5192715e4648993f2f21261bc4ca3e29eab824d2523e2324c9ee06924d213cc2cc638b78b21948c8ad13e0de4690908d24433834ab24845094e0bf2322b4959322441a64993f18e55c94842c932ae1cc3797e5f4ac98f1dea7843d0b2a65e4c791923e7b89294615924c514993cc13212e858f353c5191310312657cb89590de9284f91a4584f94e29284921142438494770e453c9f8ba88514224c5789924a53ca29e629a24c579592c2494a31251ec4ad4b0a3296a394912934c34d6f0d325643c43c6116f21452c5645f9a60e56b161494c38a7a4e24e5381649342434d211428596e25e206a38b327629240c5f90f28a6645156b34a5c4508a2a122f66399124237e284cda4e28653a1620644ca30a48c09a65850b4a444cef12b09d95753cd31462cc40c4f32229cf310b3dd5b04ca16624518af1e64fca2943256584b895905791a5b85e52728a4fc5b94329c424a10bca3e31ca288f9163088591f53c43cd305ec9935a63c939291ee43c188af2ce665792b25845390913e4ad5714b4ec3cc332ab96f47cb393f24e43c959892b61168593b08d564b0a069e8bb)))
(br 114
(k 7 22 0x4b93b0289264989710a0e4c30691140c324c5110ac884fa4a0de2bc1b09f15e9a8518a90c22157b0e6898999832be1bc9da520c32be899532529392f006295a9a6193515e284ac92f2dc4d411d130e6564a389f16e2149092f1424dc87045a5244cd311346421c43d3b13551c9289aa3e54d030930e653c2146f2ec4ecf7)
(br 146
(k 8 26 0x4990325210e6784f07334c978a3099434c392717623e44ca297111a34c948af1765f89d90323e798a58ab9590de3ccb5b2a4d494ac22862965648189aa92664ce94531a5c50b266a782fd47216284a491f05f91a1942291f1e6ac9ee20615c5790d2764cc5654f31a484c089928a9b8498a5a6a2964ed0b26e484bc9712923dc4282531a5688f88d4244dc4d5030775649f8a289f2bc9792912142427c9f9031764d49b97f13742ca5a3e23e7b88190b2b2a48c09490e22d6b09432e2206a297e57d0b2a610eac881ace302949470bf4fc9b92f11f4244288592f284998f715ea7afa16e5652d)
(br 162
(k 8 34 0x8585b92f43cb982cafa1545794914217142d033420e22fd9505149c5cd0d03515e55c4ad03176285352321229e849c312660933cc99aea46424e799221226794910e19e21679a060ca38840c9104b1449914f2848d1324d47b98716b3ccbc9b119e4bcaf94d0de55ca48af25a26a33d27030afa1a82890e6557514213238896a1a0f31445d90322648887b9225e2644bd271764cc94a9e1088985cd331424687225e2849694e085881a2621c24ca30932fc9e85999e3bc799a15d4535192be54c948439574d42d839194c3046922848b88a58abae643c8192909792685b2a5b4939191142fa8483908d04a5330b25445f58126a25d731de3cc1890b10e498958bb19e3cca7828a162a41888d40c538391941550d0878a20b2898550391b42347724e4344525a46425089a7a12b04243c7b93230c6b0b713c2a54703f4244247114225696887a1a49c4bca30715f41848723253485)
(k 9 37 0x858176ca9032348b25e28c438469420641c4493322a414f544590b4539210710e4a485443918422c1165f99e27c8992114e488909132fa2fcc3061584103244698a32763bca79324bc5ad2b1764a40b220648ad64ec33d5b153564b78a7ac61268583726e57d1f02c87e148a7aae0932f24882943c124bc96e0899e61c43d84f1764ec0d8cf22c3109910f47c5d9590590a444d3b2ae13281894946585a30a78a3033926439320960d87f0e21ec49c6f0859324f8b70389324681f85211618b0e08b134388cf09620c3d929216124c3152132538188a70e421e6f49924e28c1897d33a694c0852d0b21e10b27a818d32964eca18ef1e64ac4f4818e64caea25e538a8872072b08c08be85e5a75d4992c2898c209f29d2119423ea78a712613e818c313243ccc8a90e234816409f40caf82f1523cc1a93b22c1b86f09259c638a20e22792f062584ac8ca0e627d1317628c5386905a0e416428b2a484ad0818f32964a45d8a6a9e2066784f22c9784fa4223e518908722a84f4be92742c898692c21131de51c9b92f544939a5332724948c3042bc8a90bdaf2308584c3216544a697d3422bc36a422de2a4af8a326e538cc951042d4f2b4378a21a42a88d14f1645846143c22c0499163987b2644b8cf29e322418c48ee1b4469c90dea88a718627a108a9332292534315ac3322a4b712e52c9d9a50ad30ca69bd2062349085956407364459434450591752a224c6527a5246392f1a60ca958a8a5209e879270321fc3d8af11a1b43484926453dc90310a41a4551762890d2420625387102930c508353322a4254d484933))))))
(br 148
(k 9 33 0x20a1de27e8289e95214a4147794620c930d5524508414f347c34c4bca92bc47d2711f39c55c4ccaf51434cc711f1fc2a49999e095a3e829451aa53cbb14921a9a84142bc82a92514569613cd250a528a194739b511a4d42c8ad54439c8f99515a2343693724a354998af24e84852895863d2b0fea28a992f2fa3cd2b29e5e4994142a8b315a234868d526e0e62b8a90cf29699926494414a10499a64ccaf94710e27c9b8f32322cc9294649c4643cd0547c17482a9225e63855892a0a578156958a11528486994a5d8a495d2e2194558ad2c24f4a395126634c9591f4ecf711f256294e50544bb294738368bb29c30d4509317699856a120528c70e6619491332b4930da174e508d2bc2bc5d95218e194ad8e72662bc990518b0a9e4f45085d3229d9330d6234368829761cc579a60c31843995f2ae23c3b8970aa1c44686d1052ec378af35452cad861a56b385694b2fc2ec2ec8b1464ccf7010e4c8a3424a88972be5343d94b2922a452a562ec728e7276574bca5e1a612615a518a49a63dd2b0ee2345795b1aa284548b31fc0a31cc930da52428d1f0932fc2792f2ba146a59271332a44cce715e5b85d8b328a67a1e13222c2645c461256698a707331c04c8ba4b84c94a7b84d11a087604d318e50863c9a96b264638320933dca913554429e2fd7330c126514f74cc4cc53d4b17650c9a9054946042fcd330621c938770b6ae65843b98f21e7b8ad25e5c499b3a018899174b392f514458d31452341a4bf26a29e34c508a794a8284b9251864ccb193511649c5d86b10e4bc5f8ee1eea885d9aa0c214a458f731c24a2895aa48358bf1ee54432850a5e3549e8a91b40d0a4ac689326a4dcafa9661c4d5512e214eb692f14f4f53b16d02dc931a63dd452ce1451cc5da0a31c5686d5cd0901ecbb22c5f96f1521aa8483098627a3681e93209752d2547d0b)
(br 158
(br 123
(k 8 29 0xb982ba49a2643da12f24ac938bca5e266a689588fa1e53885b4a13b25e55c8f8ad2f249aea34272889a8a216a7854da146434d2d09d93f21e21c428a12be184459562cc3b8a117e31c3f89339eab9af1a612699a261164f8a725649c978a992f42c4854f1534b44bc3cd3323e61ca7899af629c5da32528af869a9e42cbca0a08b44c3553b14e4b49790b24e53c3951909121653ccca0aac849895953415090a98bb0c26bcb8aba2ba4989daaa58ca893f173564678a729a43c968a2a4e21682885a5e15754c9f92723e5352110b53c2b24bcbaaba47d191532ae24ca692d24e4bc82a1222647c54d0b4ad8f12b12753c8c8848cf1aa2bc958a31766e4c7a264ed47)
(br 103
(k 8 24 0x21624c2a88312e2ac908ef15e15943c7393b23e54c4b50b2ae0ba8182ea8a22d3311f2ecb396f2149f95725a1548785ba5e51c45854d1f42c47d7524e84881a6a2c649ca596f27e55c9689328a50c8c93308b40c7792f53c266116858b713e23c3995213b4cc930d54649788190e2b43d8971060845594e23222cad9e60660ca5698610a51c499350ba164458512640620a390a57a1226443a26204a7849a061569a855a324848588c8af242264af93322c44c6a85d132088189062427982e92e30c1088a2d647c7994f10329c4087992e43c5acab2b652ca190b05130d05)
(br 93
(k 9 28 0x878e71052844890526ade94d05a1446a88794630e4086ab2a25a5698654c1ac8b10b2ac908dea3210b6f4909194ccae93b045ba623e6198f25e4ed1311311f08b43c969632964848c8899aa574c308b10f30ca6963232414469571de26a739554ec39c61b2a4bc61c8294b25e6543553542c42c77ad631c2ae6190b15e5bc978e720aa98ca9754cd9102e9861849090b2d659c938af13347c4b54704722cae8691052350308991a50c2e93308d42ca38a3a5a5341750f15e26673a1208e1244cc4cc53a7618ca988985522c818d8a0a1894a25a56430c43d610c729cb190b1469d91913b4cc43c8ca9a18c1864591921682885903276465670c348442ca68af12d43c5190349c3551f28a18657d5309594e55cc18af2865344093b51c49c30d035ac26605a6194a5d4aa8a9146534a28af0a277850a1223e558a29091aa97af61192b28794716b47c2aa739351ca57ca68d548443d2715f21e54c6ed1f42ca288fa5e21e7785297e4254f)
(k 9 39 0x9f854c828c724c4f95f27619ccc8d547c5b9090a927e11cab8a5a421bc8486137a2349f94712e17499926244398a915a2dc4f8d53328fa2604144ca06a98872ea31c5b8d52c6534af909276052a96618871aa1845087316f0bba661884c90a296848a13425d49314b6ac714c744c4199947ccd8b328c116132a996133214c3d95d212284bb89f16e1bc478c311f3bd1325a13281899a9e55ca69475ec52cb78d51325345499b2f21bc8487327e53cbd844da71666853313b18e3d861a6a55c4ccb7332146b082953311a63c8287b10e4d50311357d0f052d3324ce713b1864b55b0a34bc42499903332938a5a8629a276534af95721251c9795315f4ccb58549ce3bd1f226958a993f11f55c8285f17e23c9691925e50c958832f63bcab042a1e6988288fa3214c8994b2ae1bca79e65140c74852d0c31634bc9092640c4b481a4e0c3093264c72ea1841eca547c14a4d4b1a3e40caf9452ce4ad530a914b24d4f09f206b0869cc34ec4b49d8934cc21e4c91314249cc793b23e2b42a89f11f2ac9112d0862acd542c2dc1322448193347c4ed191034841eca321256ca38b70b339c69889a5623e4ec6a9e649847d090224843486f0a617c4183317e4b4979191a6144798e7116234ab09f284af030e508931ce55c4ba1e9591925a51c978af0578f6798799162562d8878d60c699828c3552b25e87859a6659c414ef1165742666aa3225a7396113e9d84ed1920a4fca38a131c4ec3196b24e4bca912b14225cae94f15e3cc9980ed6f25620c458974ecd3097a1e2cc8f9632ee53499a1221e0ca6992b11e584d38ad1e6ad89d8a92aa2dc528c71a656c9593515551d2104ccc320a9d93f26a18631d1f03db069392113b27c798d3ab62b251ce716f28eb588b09f2b64ed6128a818829561a64b48185d29e50c31d210b72a44b4d510f4cc4b52709790a8490542ca7))))
(br 168
(br 48
(k 9 25 0x8714f47c878ab05fa9e2de3290f18e4b50b11f44c4241e9452aa44ca30394ba97d69d192064ac879132169989d8a393b26a30c8717e14447976216214a28bb08528c5598d0251148c82ad353941e99506389697633e9090e32a4d48c8999ca3583cd4f4bc1267794614629c312941bc206859325541e97ebd847c9990b0de2dc55995102be8bb2ea3949a89a11f69c8487b09e42c5149a95529e3cc294e55ec22cc704a2fc7384996e1fc550aa94f23e4642a881242be9952ea2269ab7a17625e42c4c847204779bd10f69c7987110a6a9351763287f2160549b82d097a6a5bc168a334c5d455266654aa95328a394464390a33541943d0baafa4dca984f2aa514ca8350aa3944d24421c5599e12d2166a89d9131aa25e524af8bb42c2654715f5143d1573724b48f9ad1642126aaa623e2284d2aa2aa256968958994248791928a42842ca517d5d4d095509335447c9d9492ae53cf319e34c250ab13344ce53dc077354f70b234c5d92106a134ca83908a204c68c72aa394731352263dcae96d17e4649686a9225142457531a8681466a9ee1aa5d84506f2ea2ec8696b232559450f709453ce716e11f28c7f18e2162c8559ca12140c3dd0f12b42c42c9aace21225685a5e43451472a3227651ca290d2065ad2d29c6d)
(br 38
(k 8 27 0x14b10313e30c72a42534204ef16e1768791915643404f2ac4294712e5d85d9ca8985d8c742c21c43d6f2862289906197629c8491908f3944854726642c27c5398e0bb4d4729224344caea22643c8590913e9782ec651ca534ca8192921c4194310aa2aa9988d15e2648c84517d21493175087aea439130514cc969190722642288551411a3f97d0944ccad2beca9350ad14e488ab1e65d42147f17d34c6384297626a26a89ae61262ec77216434a2843cad12e2dc698ab15922c798caa662de858baa8a0940e4670391dc9683f8a23684293228a2a85d8a72163cc5b8ab1a61bc8489925a4cc4b83d10a3281caa9a660b42a86528e8c80727292b2149a871132a685d8ad0c890a2ec4fa5631c8d1ac27642d2b25a2ac42cc32125cca393324212f42ca58c32668f90d2323cc779aa1560aa4ed5528e28e42c9f2322ea328ba8a49e64bc85a8a0d55d4990234932bc6984a13214e42b6613eac84ed33394f7)
(br 28
(k 9 34 0x10b2444244f93b1912429994725eaa82514f564425ad17d4343556d095922a680942146f26639ca4b9221c5192d232113214532fa0c54531a0e7214438b72da0945926659aaa3cc8509e2123b91917e53c3d8871a6342a288f0e71645546a90b2b2464198d317e1ec438074532ac069220b4368c71461224f8351c41483ccf70af2ac678b794f0c4a58999461640c46d2162aa2bc9d9a6564088c711428e4ed550a3354214b70f727c4256b1451b4554d32b231c810bb40c4ec99aba10a5746506f0bb156429ca2762ac8590f21a3547994a10e9a83dd0f24242c8190d2325149a89f05d90b354215550a534c738a318e4d4a287b903394810a28da088858a29551e69790d2064644391a0a617634c558b320627c49a5628c8c8a78b25149129c2662153b10e5646b4590da2aca98a71e623e2a6644bb13e53c2955913b24caab2a1a68585f4255145746503690242c8f8c8aaa9a8510be90a488498bb2163bcd50932fc214cf30c42caa8f308744c8185288794e5182513e23e638f708d0a56553302a9768c812a1226647c655031332ec7b8ab394ad)
(k 9 25 0xaf10b3543546f08d1148485d98610342c9906a91a27c559ee1640223894a4641c41c5956341bc930a38498de7b8e70ee40c1bcaf0af2fc3dca318e4d4206088b71aa2ec28ca522c0444988d1ce848aa122122a78592c2464c699e228551e62ac4389f1ee2643b8cf1265642494d0a21c4489550551562cc204a305214a228490a230c3b8990111b4d502b93244c6794d2b25787a09a82228c550fe2ec4d4ab08b2442bc5916e0fe0e24694a21c848206088a22dc6d13530c294990a52042449a8c3132204cf2b44d46505f51321e64471342464868b711a4b44c95d31a47c908a29ee028c43afa2cc4692657c7125e0a45b867932aa9ad2b24289d82eca7a7622627c630444cd0f15621c294f70631fc2ec4090321e21c5b8da1ad44c87a12244a686510a72839c4c9211b4a681e94a08193721a28c110f4368b21322487b91a1026a81ad551aa428978e71861cc818619465141e94f19e4644f893132164910ca21ca7))))
(br 188
(br 38
(k 9 25 0x4b89312220a31c4295a1864f848a8a17440c5597b2b624caf0bb35449d430859aa5149a84528640c5595d14e54844ca9a3e226a39ca22686842d97206414f314734c15a8595b2a650c8694724247c514f3226354729ee2265147b9210858ee4297d1aa15aaca6615f2a4488ab19e34c728bb212898ca09e17842cad41431c598d34bc4245d03290a284978f329c42d2d09a95a15a828e732a4246aa420ca2b28595d1ca7b834c3551319e47c6526444c4989f20642c5793f17d48444d0f1214b424232a3e159394b58b71aa0e85ac6515639c8190924242c5b85e23ccaa664341aaa59211ee3949a92713e30c828ab2ae1523542287b19e174828c32122144b8e518e2125789f44c73830cbb40c2a47b9e61aa09e55c48882a8e7b9322262bc909a63b88589914e3dc8494512f43c40ccf1032bc484d3127434515331ca0b724cca97526657cac8e5186266b5905049ade858728994d481a2628a968578bb1ee4bc0649912e4b45394316625a1268990f0a25250b1863cc109aa29ae62424149f8d52960c3414858851aa2dd1f28a39c1868f90f394485091754cc5652d1de2167b90d0b734c2426a94520a31c5790d1de3dd2f1053cd4f)
(br 48
(k 9 29 0x52c5d3362dcb58a629c51da702eac22ac24cf309369c678ee22634c9903dc81b2e1cad38d32be3ba0a1421a622634d9728a3b86f1cc51c9121e12726e8190f2ea4b48f94918e2444c8be9ee28e44c9397d2ea47c9b94357d0b1131253cd2f15f1aa514baaf615610a4c8a91aa868ab90b2924b47787ba2639c51ca48bb2c64fca595d47c4cd7b14e40ca509394725e50c3f9871cecb8bb0ce4fc6997b1ca56c5391f4d43dca592f17147c49c8f9325749f854d372d657c47d3516e13723c5c51f42c4248fa5e2ae9fa262ae2e28f87baba524f30651273cca7024c6542d431714cc4cce710b27e1dc52a0628a1a62ec89a5e20a9aa1e054b5a3294932a1144290526a5845399eb984151f16666c5b95f2124bc9b93329629649c4d52111624e7b90513234d0b10339c242b09952ba5c4a297d50c7787ba1e1a6868f325aa78264c71223549688b2b67994b0e620c3f95f25e49c8690f2864b4a30a31ec3686f10e39c194cf0932ac2f65295f37a1cc368d519e39c878f72ec3cd4f16e39411f49479a2624a859031ce53ca90ab2168481b4a330c25a26aa490342c878a334cbf)
(k 9 32 0x55c73ac233c0634cd131472d644d0b19e4bc4943550b3dc3dd051130f65349a92725e52d5d14c062929734344843882243c33d1f014c930c47b8738bb2347297e121494495612e62fc67842113234510ab17e19c8187b17617eb589f10e4d47295d24420642d2525a27c878512ba5694f0af146096558499661c40f64993e39c5b8678b28996b18c829435ccc78c71de49c9294925a42c42c9f1ce16615e2585d1dc0c4a91332163289296e298b98929ce2164945311355c6a82158428a3550b53c2dcd30da19e16e5591f18e28c5486d0774942aca39ee044108a2a9e39c12cd517e0f715242a422282ed252b42268f9ca8487b86525a244ab8a12922260cc7709f2fc568b3085a4a8f84294524aae8969255ac5cc7b9492ae2845fab6242a78aea6a2264954318e25e698ef1ce23e44cf310b1662b469a1e156728728a107bac216648473ae6428d311a11a1dc91032a263cd4529e2b5330af0e239c5b8c711e394698690a2284585250af3cc5f8ad4146f0f719e53ca18f31ce174a292d1a640c9a9051ca0f40092110942c1086908a01bcab25c438b71461090a044528520a59ca8f9430bb42c53d2d07f4fc55cd310b1e628c5651f29624c2148751c42c5d8199569984990320a3384799e122288528850ce4d4a130c4bc82849c85122298a79aa2ba90820a8790328ea28ca1229a8828d21468f893ac210a41449d4f07a1149a8422063dce515f1ca3546d0852162a525105042a42298e523e1944b90d10e528908528a6354878429ca28c14d0524a0a6348ab23e508858f709140c7990f2b4a7)))
(br 48
(br 134
(k 6 18 0x429aa7557312b6349f84d0da55c9685532a53cba92517139c296ada6a12f53c9694712f49c678f31ee0ba36a9207742c8791925644d45)
(br 198
(k 8 22 0x5f899840d1f1fc848d31252562a493a1643c4aca71746388497628e47c2e2928c32c229d0b2124fc7789da2643d7b0bf167176928ae881a3e4b4a513b31c42d4b21ea78265251a62ec798e646418654d1321243c484a709314439cb71567282262e8a524e4248ca8e53c24ce51564ec5d56d16f2c2ca899aba1551755307727e13247cbf0d353cae8ab2769282e8a52165d89294eb58bd87989594a5ac738bf24aa38b79712c256c7397620639c6193b2a6a786388594e4c854c5d15312b40c9316e3cc55ca71062ac858619768f8518b714e27e4c8e68284ed7114b53cb69b11252dad08879324249f842d4f5242265daba97aa61149b92727e5aca392f21243c8997317e25c8c88b32a1342a905156264cf)
(k 9 22 0x5084c88597ed38a90bf125174d30e528e958619760d32561aa5d8e71750910310b2062e8819ca50c6399756c24d5d0bf1aa45812885a565dc1795f17657442489a3e43d331330ef2662169592728643c5d20a2fd610bb4ac7993747ca288fa6a2562a50b11657434d25085a569982ec85a565745cd0924a39d6107716e0bc378e516620c6a87b0d622c558aa0aa5f8e62d6214728e70ce2ac548d526a4ec206a38498a942c1751f1324cca18549aa2685f0251520d62f8a109a22c6d0d3294a702ea1610b24a2e96109a2ac174f31ce394215331053bdbd0b7154174bf042573174d514a298be94b12f2a61bc928bf26a5847310b29442c85286216a394507329c424e704ca1243c85a661161e614a8f88524c539731062ec311944ec728a3a3e0ba4ccd313b5d42da8faa622c5d92f4644cc32871133244928c314e1524589910a678619351534ec9b887a9250ca288fa063cc9988198726e4bc729352922fcba9330a71168f90924aa389a9572a6b084d4a9116176498bf2765248289910a678498a91aa292b79372a65144ed6106523ea58a59454bc424a48c30a622c870529322a4bf42d7b1132a62aca519e28c598f32a62144cd0b584a491f25e1e6828cba4e2769085853b43c4eca7084a265d49d86783b96f4ec42aba226878a711f4bc72849ca74157312f2ae59cb09531ca212a29551e62949d9334ac24a54c932162acbf133464f7)))
(k 9 27 0x54d1321e46aba4bc859210a10a42167b887099a1621d2125e1566551305d29eb58879135745749090368444c42c9db2a19e8788725a4ac9095a1a64ccc321453c56a1225e4c840c990a59327b843c9313e55c9387f16e44c5588fa8e116679091a65784c98e15e39cbb0af28e33c798f716f14c8590929c29a2b6698ae6186185cd555ac84b428280624c860469913534af15a25cd08798ab10b6dc8187712e34c266898b99565ac978a72bc485a10cc95e8289793b43c438c314f2164caaa428622bc9994b0ee1a64c88f10e23eac9272261029097d12e714b88c30221c45d2121444511f2762ec9695926e49c8790315313ea594f0bb4bc44c5d92726e5749690f15c44c7f12f29c51c870dba3e51c57a0a1567b9ca25e26485887b62424554555248681749107115a1ee2647990b21244c3ccd32442b4539ca17634c509860e2186488991a6234771991861ea0a132128664a391a21627d09102484388aa2265485d8c31266390d5d4114ca9370aa4344697d132534618a78f328e4eca58c70ab5bcd08cf22629e7b8619324dd0513357519)))))))
(br 105
(br 129
(br 103
(k 8 27 0xb5a5e38d1b30e798c72ee2c4598e32de9a967286684be8979792ea584b69452aa12c9aa0a0f32aa909064f45c48d85391b16b4d49ea5e54c9f8512de2de25cbb8ee31d0b0a7a3650c799052fa4f4b38ad9712ce928ce24229e8d9760935553b05a93520a59c4587d38cad83ba7e2c4a18909e6408415212aaac821c488bf13a9793f156242499a112f2bc4bcc714f5244c93b58c1229a9630bf4bc5149d95b29650cb0ace31d1311b12671453d9518e59ca193d2e29689f9450ba3cd19061b4e23c5a89314e2ec44caf14b4ec4597b25a242a186196b46482841a9e16a4852f292a38b9897897ad65f8af16650c50c7b1762de9d88589a94e9e89e8bf24c2fcc30b522cb08ae9594650f)
(k 9 32 0x771b921c9090e4dca591b2a62569f82725e0e44d4832fa564256c38ca9a9712fa256828350aa1fc6188d24caaa1626c2e95d0ce04dc99244b19552b248c6187f25a858731163943391909e98625e8595b1160f30912653d1164dc4bc79a1649858c81116ba815d0b0c351d670919e6468a78ad92b08551d3d1051dc3f88b0cc69c8c92f56414ca18919e64bc2652b11a438194911052644d8690912342284c93a19c7288b2fd0f242538978992844144149910b3cc8ca4644c879712ba19c3885d1ca0d43f8919161f4ac8729860ce93aa88150fa094ad937122395352ea0c282843c95a0a22c369370e211b21e5ac9d07a29c3688a1750b2fc1b4552c419c42c8709e23442c2462992f0c32169582b8621324984e8ca20a33830d511745f8b143c17e919e608121445a324848d94e0b121687a6e44c17e7288b2264848d8730f624c979365284ed2f246598798a50c321605e10e42d3d116414a70ee4bc5989b043a1622c4d97e28e89a1e23221ea7a6e4784149d08294f43c618632c6538832ae52c9691923648430d130992165f8618d628e3f95d31c14f48c4bc53a5654ca393b2b252c8d85f91b5e50b2264842162fd0f31cb50aa8914bc4dcf31862ccb0a4a02654f0ee31c9b97e17c478a50e622c59a164f48c91313a24a618a78b896d25a5ccb396110e8587711630d2b13d3949d94725c1ca5389592f21c43cf30acaa29185387726c4ecc722616231c418f61e68d92516a5789f84ac4397e8589b9211422fa554909591364393d09127a58c369792e2494508b116a11c2b93b0e6484428b326e858aea2620472a5e18ea387b38c16f4ac968bf2264bc17523087234598b543c3187b08e24c578670ee2c442d2512e5d85a8909c6494ab))
(br 157
(br 119
(k 9 29 0x1c651ca59335ac61a0a5c4aa8244b11a751d130e62265a828e90a0a52ca8a9e2564e88c90e226d882ad5715741453d212965c499b2a1226785a93318e33c43885296b18909133dc2144f5051865fcb197114e2d45289331a4b50926e2a644d2f04bada9489996f1565449a8d546c46c9a91357429444cb52d64cc4cd0521228ea594f1622267b92f2a625e948378851568d83887b92f4849309326a6789591b4b446ca792b25aaa97612f2ec589292328684783486944394a949260b644c2989b1164e87b1625ac5549484994a2845a85310523c3d0499ee998d092931a246ae852852975256534934f416d130932843d9552d64d45884886f13622c4793a09351d331846045895e10e598828f708f2948996b166284d515d2b24f4b188711e28e2982e95920a3dd232362668c94e0f6126aa93510a2d4578a72ec2ec4a4b7a7a0854a49e97713a828a11052c4c343c14d6050527e13ca8899a325644ccbb133484414a692e54c2c53712134a4d4af95527e4f491a5618643891a962ea9795d0a5a524cc294b146c2c49999e12325e94933434f3)
(br 123
(k 8 20 0x2445d92b28e29c1bd330be2668694f1472a258c4894f24250ccf10d3cc5c4aa9594bd6d2c2564d08bb2ba52caa96f19e24a5552f27a5449312f2ba4cd2914f4b457492a6e366242478a8a5e7145c54b25a25a2995515524ad09470913264f51312f0a765c4992b28c2ce79a6e8582428988b18e3cc6f11e918408a529e1534bcbb1c651c5353715144c4a44d12f29e5c52b25a2a258ca39a52c25d53d0cf5542ec544911754ac6385d91e91a122c226db31622948724c8b216bda9e2f6a18b895d714ad81952d2b2575cb34237610e26c8b48c14e4a57b0ec50ccf29228665c1da5e20a1266a89d043a465a96112f10e28c4094a14e4d86a976524a68544a553caa85d8992c52b1931735753f0a5136126a787710642c67852a6e414aa98e2b6998684990871365289d2aa2c46a93344d0f)
(k 9 26 0xb127a22c929372c64345d8c321224ca78a72520af16297a36204d993526642ca384fc9e88da9e1665da164cc265192122365ace3038d2f1aaaa93713a898718a7a162aa9fae21e60d55ed2f24c25e85ac607a56c5394326e53c7193551ccf14a0c744c8285d0ee2ec9e94f1e62ac5393328e72852ce348c44d2b0bb26e42c4bc9d1464cc176a788516a28c579371dc45822ca31351aa2ccb0891b161aa94a7a1461236dd5913d5ec8d83b3cc5650b14709ea522eae615b5bd0510d2ba3cd370a1a7a4a421d5b2d642d2f29c4145ec464a72c25753d1474a485845b6e28cc315b34a4bca3a7e1764cd130b320a4fc5288b0ee21c2a9351765881d8899664dca389314e4b49485da322b21029a93626e214564d52aa2ecb5a5e2ba9f8949161164d4b133c0c24152913733cb983d2862ba5987308709b20a9489aa6e2cc4f0949370b533cb5a5e284a713d20a618ae9512122844788b246294b58679868984c91b2d64b49187b11e284a789323229494b020c329c9493728c4149ea166382c4978a516d4a4d28398912c28288d10535414a588692166194e14e4e88590a14e20a5297610e8989a8af48cc697321664cbd9631862465d97129a55421cd525e55c5c4670d522d8710b424949614f41dd774ad0f)))
(br 171
(br 123
(k 9 27 0x27a3ccc0af24148c92514a5549e9a51233cc4f48315b68422c97b26428a19372a664ca3a5214d4649f92f21e48c84a561090c4c089234a6040c50525e7246788721e4945093a2c4908ca9552124f417545232a884c93d0930e4679221190da3cc424a493327e1dec0a56494850850ac589561090ae31c4994d16e60ca498b2be5546795d0b317c8512b53c9295928eb787784385396e87937316246488bd9262666789babe4a4a992f0b72ba29c588771424bc4089310e4189189364c29e62ca717e798918775bc2324888ca462945b95d2ac5fcc990f2521dea388297e3545c53f25e0d5544b50990d0a1251c915bca78a79e6958c209928638c8c8f319ead94d2b224c25845a2654c424ab29e24629e2152f1456045bd5334a3cd2b15b494730718b311e978bf09ea1223c5f96e60cac95f0948b113a95a46246bc94305f8b3264478d5244ae83b94f4cc21ca19e6122678bbaaa21a9293709128e8983f92325e23c9e91926e33c929132ad4b0851b32ee878a68f34bca59631564343cd1916223243d4f11948448d2506f29a355130b554c43d4712d33cbb)
(br 119
(k 8 24 0x979762d667a3648454c979261294bc55a0a2bebf897ac619e24cb19294d42422ed1b1324fc71aaa0bb4bc7b12112284959094a569e92f61cb58a111e54c4e97911656c9f8af19e52c3d96351c096558bb13a2fcac8af11689890a6622654494849a9a51c4ad0927e4d4ac98612644c9796215125250cbb25a4cc89a1a25e5ad37033694a0a284bc9752a24b45896311e59c8c9832b251c2d69597e6185da2656c8da1e0931ac5d85296229aaa895a6a5641268ca4228aa3894ac243c43d3d1452420ba998b0a1e4f4a4a0a2361645895d21a578b582443999e54d1b28625295825d1b21a4652f28e252a58bb2fcf3)
(k 9 25 0x89848cbf46c71a2646c5a8b5aba484a58418af2cc9297b2a69789792e1c64dc8d9352d654c9089596b25d3f061a7e9e844cb717e8289792b27ea782ba97a369493316b33c17e5894b0774a44bc4bd4f266214cf27a54ca394311614e82864d4f4ac15146ca797e9f9e612b5442dc5fb02694ae8b524a52cb78912668685f8cf2a62d4a194725648c8992d14a2043b8c31164cc4997617e4bc67a120ee2524f48712f14a5ac4ad2916b3ccac8aca8620a9198d2144f5990b392329e5752929a4d4a18112eac089e97e0cf21c9eaa2286a389e93a44c588488b507f27e2d49308a162368b314a20a5242c57522c2525b87b116174a125a043ace414a721450c4a51b25e67853845a46478a8895aea69447872a362dead8b516622c9d09596f2a24b57b2c66e4bc87b0fe23ca396117b50d3d14744c610229622945088f11b16f4bca708dace22c5995f1094bc2dcb14a4185a52861621dd2307716f12321d29214162a696f5d4545590246539322fd2915e2444192f2aa534c693f11e3cca1a0a0f35744ad6f4f426e4bca7a5214e5ac5a97729e1dc515234ac5f8c31661ec4794364c2dd1303b8b726e50c8986d5bc4d53d0b733c3d88516622c9d1cc564b592d142186919472922d421d2f14f2345989319e2fc2fc3088128e22c388932942fcb122614e57976878a39132362265b94f11b4fca984e81f4e32944788d106264398972f614a49439a969793d2fe1c6b18a719e30cc7)))
(br 185
(br 123
(k 8 34 0x29212b4b54d2a64a425e4289b4144acf30854149994d2965c4a996d31a544ae8cf28e42496a925d4ca9322aa42da112b14d4b47709792d264b504bccf1632dd492aa2ec51cf326e928a692b27a57ca98ba10f29e969aa2562d46aa1a0552dcb110b294909191252524dc7993f2424348c8b72ac4bca7897a4a0c6848bb25a4cc489472422d421e5b8a59e625eb185712216e9584c8ee29ea38979568594225a4cc13a4b54926e9291927a484ae95156451c51c53d4b242978b7a562565b8a397e18e718a58bf54c51ca5a6e12b4855514f12f52c9589b3cc20c478a3a565d814a354a79591e64154316ebd88297630e95853a66132679373068785b8958b54bca78798ee29e478a794b4f463849447a8e5dc4599f1534dc9596f16e14e4b8c72fd0b24c5f513)
(br 135
(k 9 31 0x4a4a188c9293cc4a54913346c24d4f03d2a258851c9b2be56c4bd1b306b79130934ac2d4478810f60bc36a1609489d2649f9432fc9595f1863cc2fcb725e26cae8b314228c2dd332262de9e899a1a0ce2d44e87d1164345991333c17424caeaf6434678a11464645296220a216bd96709a1dc4e8a11620c328e5f845962a793d2de16a9794e3086793d1e6578264a495b2ce678b70cf4a4bb8c314215f424b5a5612b2ce978b50a74dc6188b36e694a78cf0ee8595908b13250c538e5092244679622b296824cbf14e17e6794911ec085ad2b1674bd0510b1422164998e16e24c2dcb12bc65c4d8bf2de5dc9b8c744c7326685a7a5dd4d0b757c9f853133216b58828be1ec5bd4f23260c4d8f312b50c2848f10b59c14e94a8e2529b829d0b1634acbb89b09320c7988f0be5743da5e25e2565b95d2ce22cb088f29e14ca893d23237856c932166788c92b12b414ae92f2ce1ec9b8979662924d88f2a23381850527a3b8979452ba28c8c99127e434a798e25e28a6790b29e2849999146c20ca4ab227a2665ed474b44bc4bca39590f61f4f326e53c5b894a0a0b7122c995f302544b3a56284af0af07b136184619328990a0ee29c2bcf30998ee4981dccf4b429cc30f32848983b8bf2c4bb)
(k 8 27 0x12289a5e54ca194b29212212267867a9e4dca9a362363ccb70e312f46ce512f48419e8d9132ec44c2ecf31dc19e898b529e5254725eb394f2b24a4b184a54f25e59cf3072a363cc972ee50c545370c630c2dd530f34844593d28e5f8a291319e8288d85b8971e629ca79474bc458c316a50809133c5593d2bc978bd9768996328654c9489329e848798bf14a564a194b126244b78b714f5450d053ce32dc3990920a4645390d28658ca993d186236578cf31c4bc79867976244a9849a6e25ea38798bb17446cb10a797e908b194244c63a1602ecaf51d134cc14542c4b91927e52c8d8bf21a2d52f1e62ec998c34ac42d2d)))
(br 150
(k 8 23 0x99ae25b4aa94d21295a1253c8c96714e65d470f7564af9630aca1654ca7853a8e9f82562c4a8aa67b89127e58c29d5943451d4311938c5789588c88c9eea39de12b1320fca697e65c598852aa2ed6b0f749433cb5a3606aa36aa89d14a2bc5b96308594b51cf74dc2ce56c24cbf5e4aa95113a30c5889b2562dc5791b29e434b1a4628e6388d9ca0b5aa21eea6a5646c9f94334a4dcac82dd5153c2163b8ca0b148c9b1971432154714746404c9aac08b724639461099294295a50620b4294b10e20e4ac97e12b2ce5c4dab0214ac68b11751aa289594cc28e2d59327450c29cb890a3bc30d2b11656ca79334f417ea18c71666dc3b8a6a364fcaf89d2325649993d33c31c5b9590bf48c5654f1862b69e8a7a321325dca791b29250ca693726c1369184e8f612326d6330631c6794d2662668c83d51c1cc58ad627aaf82a285ad63dd2b5bc30c48ca713d0f6528bf19e46c534b11474cc2fd6b2ed0f)
(br 158
(k 0 0 0x0)
(br 164
(k 9 29 0x29e424f74cc4945145fc798bda5ea5a9e424539531751755452b12929ac8897a0a14f33d630949e658cb58972de2ed330948cf25e634a8afa56453d7517d514afa7e12210a2ecf70ee598b393f55417e5bcaf9ee564479672b653cb199714e2a297a8e8594308b0ee24c849361333dc4942fc614bc52d63122868428e535a4d4a3a6e05fa7e9589fa9619cc39552865745d9332123949b9c61066388695e1e64dcef20a5d44e9872da514d299307a2de2797125e2a24298d29a9595f13616f4acf728e5e45159b5bc5a98d29a85a9e5b499818b6e5dc5f8a12da5358115e31d6b16f54477899ace256af899b4a34a9b93f0ad96ec989b17d51c4aca8a5e948619472665d9591670a789b2145788b176244b1a0a28cba8949ee1f4ac83987d1865f9e61054a44cd6f176678b387ba5eae82649b1e64ace395b34a5647290526a294a398b2c64cc6195f50d0f15507733c4e8a514b102779ad0ef5d438d3f16d1de9494d0f325eb38af12f4d4394c704a52b4bd0f0a59de69c9293f16e3cc4bce35ac1ca71a6e4cc21ca993525e31d0b0c71063bc65cf312f43c2d52b28c3cc2ea7995324c1dcc309d2dc928c70e33942a8264f305ad68949aa1863684c8a723433c7990f27e4bc7286a8b2488af92918e3789b94a27e57c18e30a1e4dca992f42c274bb0718bb4bc678679e619ea98288616049b82946118e52d0b1a1554690bb09938caf2fd1b)
(k 8 22 0x4d1622748d93544c9494f16e24a4a4f31471e646c518b743c1329492114f4151911313546cbf0672362ac5f8e5176464948ef38c4cca3aa62a61cc5b8f34ac4a4998948539762d43e93343ca396f13a38c9b8b748c0e68794731c244918cf2aa31c03c4e90f1aa898ab2a61227994f10e146264558913926b4439de42857cf3106244958538b75ac3094d18e22c7711e10b2c4a6a56306498a3aea4dca18ba8a644d0f0f32744d8bb03b90f65c2c4498ab1e6162878b72fa54d6131a28e958a290f24aa78aa96142454d0d17105f4cc4cd2b15648c53c7f1aa26eae8aea1e00243d454a424c164b7274f710909e4ac4e8b10af44ce310f29e29ec889b13a3949597528652c5d92122638ca9a3614e0ee32e52c86a465883b9ee2368488da421622ed13085274184634a52522c42888d0b11b44e8559223549b1331ee424a991b1e69584289914a4a46a93726646ce33bca1))))))))
(br 103
(br 93
(br 97
(k 8 20 0x2796a2441acab11e10644c8504a23e19873ab653c6549489b11e2fa4293d35a2a24a447a6a0729295a1221cc55d7b0a28285ec86a26778798b50e20948288c91e4f83896224e3bc4f51f24a4245890d23623e8c8a395a2268781aa9e11e40c870b108b3cc9b08f98e418488ad11e14c47d13286858478ef2d49d19428a7a24c9112d27c8f85929e16a3b88f89b1842f84d90613627c8f1333bc1844db1a49426d0509b09427c1292527a388390352c45d)
(br 132
(k 8 23 0x5325e34217cb0a7639c44c73a3e544a48ab13a2bc908ee8d80ee97926204a99332425cc43d052cc358979272c2296cb9492a64a57d097a26a389790516643c4e8532c2b589d83ba3e2d42789d09ea2682882a5e514969493bc2769789729658ca9887a6621eb592715641843c5d0854ec9689e92f39c6a92520a10e9393623e266828b525a5843591e1052768792f2361c41cc8516a4944795a2364cd4f0ad2f659c9388713e2a4c196b0ae0ee738ef2522743188325a5f8778b99832964ed133dc214378a7a764b4389131132d61cc1e98f24e54c5594916620c63a3e2e65bc4d927276514428ab15a23e548c714521c598be9ee1366a92d2050b)
(br 90
(k 8 23 0x978ee8f88fa9e43419c439662e63593315a51cb0927087a5e21e0ba408ee31c6ec8fa8e126b08a910a58ca19270ce8995711310f21c22687a965249985996122654c5d24250ca792746c0463084889a1fc5592913a1025691e09d1443482b51325a53c311164844288310209358c8d8ab11b4b41ec9d09d1946140c2528d88f1434ec899212764097d28e59c4395b29e18c8586f156308478930c62cc4f8ab31a4882514706f6344d0932924b43288310a51cad1431a41a49d3dc24c87853306494ac89724259ca189f26640cb08f729e434e711314f0ca4289f2a249ca3842a3e2441520d6b091346ca19270ca13ca391f20444d3312d434ef0811221ee244a38c21946a95904a4a421c9d2068c8a90ba1ec27947292154418592a224c4b8ef1160ba089222b4328630ab9261fc4189710e3489f252094bf)
(br 69
(k 8 26 0x8d854a3e0c24d838966544418ca15c811aa21cc58930c2084a488f0ee20c4b8829562bc20a3293620a3d90a0ab9de1028f8af16642d050ee53d330810b42043895115647c5784907a21c5109b15e488338d52fc53c4fa062c409a24d1b1354a4ac92128e0d68f86aa320d68190d0f353c4388d97e206828408831361a41388511f1bd0b077a0a2bc4b92728e514a18b310626c6a87110a27c8694f2529985f90b49417e2a8672c41ec8587102a4ec2453528a0ee6a81390a1a44d50304a2491a2060aba6a0de92905154ac92d2da0aa4881f86a588250571941cc3b93b2061ec6907126a4683792528e278818f329643c63926126438a788d1264282c54524a5f416851232414879473dc9d)
(k 9 30 0x2f643c8687304f44ba0a2bc51d5513b5fd13071214b595b2ee4344d8939663bc8d882a42242ab8a60c2a7882a3e27a1de8291f29e7984d90d23620c899aa25a48489a1620a4847786123e59c4f430a4e24e9494708d0a21848d92d13a25c291552b42510321e1dc5587793e20c8d91f15a53ce70810811747385f2420941e88f90504a1c4268c22b4ac962082a525484f8aa126129c91062bc5587bb321eec082a82225c2492105a252a389b1292b407290857a0a524ab91b09f40c1a44b05fa06524a3afa4b41642d27451c389620f6108358b133220c9392122642c819021ee4a421849a364b41ecaf1572361281c8226045848104220c908b112e26c5d0871661620b62a49b0bf21c3b843aae15244c7b10a2264984d84888e598ba20a51c3d0b3136328409562163dc9d0931522c42a84393a2ac730738ba0ba42a1a30a4a24e2fc8c8af2ee214ad92746c6395711b54cb395f3dca195908547c5997d2aa20c53c8f8a7a4250ca884ea8a0eeb58549aa4b50b11f51c46c8f9ce1ce8290f0e72d650c47cb10ce23ebf83324a21e8d92109b3cc47859a16162a783b8b355c86a6621e46c7b8928f34ecbd8c716650ca9846d3347c6a885a4e89820a8f8b11364b533099aea8d882a42236a18a2af22145150d145574899de3788f83cc868c26e4c49993025f4a482d1361745484d922149184a5a9e106b095505d20427417553d03604bc95909d4345851313e51cb11031025685251b4a5251130de46d5d1de43d35)))))
(br 99
(k 9 37 0x52c44d5b03307b21c5cc4f12f62c52d3d2d68f94327616a35882a3216b58c479132861acb093b4948351c4c86f2ba4b43990909313c5a95b2864fc9b92923212f20c9da262063f9550710f64b8aa89d2dc2644295e13a2f64b8af49c12e51c469062d46b15220a539c623e40ce70993bc20cf70a5ae64b4909972be58429d4f12549ca9943276424869291ee464b308322c4ec9b16322622c4d9431de40c5a8418d649cc323642c20629c8325214942d792d624aa78e712542429c85929414554554990451325b8b8a1213244d8d12e4842043497111a2788294e0f6b595917b51c26c4b8d67189391b2264b46f0972d414e1fc96a1621c4d9030a251c9a81449d1943888310323e53ce70b526a4c9865682784193214c3d83da4229c8494f0a74f4948b8a3243423d0509d2765441b85b11e50c3d8ad27a4a48c94f21a484848e207b2d43e8a71324d50b0859632768f90d2ba4644c9160f640c4c91927e50c9b90d12542c848b507323c8990e2e620c829132fe2fe8588f0ce216a188fa9e216459862c6027906b9a069382050b26c47c4653b39c52c9d885a867b93e2965648f8431ee13b1ac5cd2f16e56c4d83db322e65389da3e1bc2d4872c260cac96623621d4312d59c5153d0a71cc8284d84396623e4bca72c24f45494325a1327b93b12f32e5a847d6b28646cc342c4649691f13641820c61d0529c20c4f10e04e4c89796a1666185989632e4993b13d4b42d51940c0eecc849b5e60c4389f052d7324d3d0b50ee9d8a919913b4f4b314d2fa574a893d16e8c81c95e18615e428a90e64f44c8a610a56830c2645b1944f53b14747c9399915d56c1ad430934bd0313b13b2649b44d0f)
(br 87
(br 88
(k 6 18 0xd6aba765d48791b28a5548283e8f61bc9b84f93629c5588b1351321e69293b13622c4d487ab25143cd552de1f45591a087aaa174818591545389d132a88459450f40c619c539c620c3b89b11626491)
(br 40
(k 8 20 0x11626427c81a4a5aca785ba660fa1c9291291ac2e8f71294248ca6a929362f68193f0f322c4f50f1ce1e67b93707b24a8990908b38c40d6f07d1ad0509d2523dcbaa360ba2268292f25a2642687d55412215a0ba3eaaa2a89d25246484889932a8844c4d90951c558b325e574a994f25a0e34bd1b07d464154b7aa224e5749e89921220a5483d4a44a48da6a31613a8d86b2b622c559032f22cc9ba4aa284f90f2361527995107a1bc2a48b0d23dc1349915621246c4d913244d50232ae21e264b30ad04d38c3b83d2a24884e89e4a453cf71162acb5)
(br 24
(k 9 31 0x2693511a5ad1b28e4844f8b70e72069a8a94bc0d446c7d116bc88da9e10a545332126948692723209146c8f90d212484458c0aa25a8ada1e30e206aa8b0a1e4653d1372365454501155d12128e27981544939aa494164a295531a4bcbc88c909166488ad10f2d4174991524957507b2760e34bd1916e4249a92521a23e87884a6e03a4647184f24e58c879252cc38c7993e2424bc9b1032ad6711b2322d49d1352aa2d4358ad1c622c43d3d0f33549b89b1562749290d232ac8849251561ac5a879a7a46c9a9334a408529c3b8f612c398798b61a45b83cca724c8492507b62c24ce313e11a24c43cd509340c5b9160de24c3ccb32741ed37093966738c09032ad0509a95d38c4291b2121bc498b705b51c3d89d8418f646c4ca1e21e3b84982390a1fc3b93d24e2ac4181c8de1268187b1ac2649e96621e20c9b0ad13e5ac9d8828fa1649a93a13a54446ce31563543496a1474ec9b92734a4d4a2905132354910b74944942184d0ba24c9f98704a0e40ac4d97b30262c4f2361365b96b276414f344c1368d9272be59c9e9591162365989d9251264ccf312753c46d2f25206344c4f97f25e2ccbe9052121c84eca995f29e2ccf30d643c9792726e22c8d8ad56c2c689a8e08b3ccb7083122558799590ba1ac348ad13e1dc378b728e5bc9d8ab55cf7)
(k 9 30 0x3913a4940e45540a922c93414250f75b4558898de1523d83cc738672ae9988b1564ec1bc852362788289d15608438c8d2069287b8279c61265988515646d090ad0f72143d89f1561cc8189623653c3d91f2320e44b88d9c61dc4189f0392b48290e0de0854248288da4a1543193d24c24c8297528a1a43d9031561c84991627c6b07d11a274458394d4710692aa538a696a07206b2142d88323213c3b88d9c60832148c8fa2664b87b1362ac1249d8550ee26ca788704a4f4a893e2125548d1c4538b53541250928291b0971f44d8ab06a5444f88293a29e9a827c9d15412e3e89304a4f44d9aa22c3dc8d1c4538b50441f41f42393e1ac84849a1e2cc4d8330de19c418aaaa20f60883907a0a42c8a7179214248b511a2e82e89315626c4587b26a4c82be799aa0e346d550850ee878ad06b40c29c9ea6a46440c798b34142a23552f2321dc7d0351aa458818d528a46cba93515622c8c9321aa27a8293e0b33ccf709d93d0ee26c568f731a4289f09e9aa9997506a4149aa2620a2349d07d13344c5681c89a5ac2e94f1134644cd030771c61752f06f4145e46a8d62064e8aa20641525159174ba9952ba5f48482f2663dc9389f10ec694f2a21ec8782ea061bc9a82c8ee1544188b1563544e8ad2d491))))
(br 84
(br 175
(k 8 21 0x9391f22c8491313e13b58ce327e0c21163b8ce2b44f9161843f9271de3dc8781dc9f9575c4289e620a5994509a4d49d01350b16a3b86a9c64949112509ea1e2b51f27619c4890a08d494204489332161aaaa8450912d4a2b4226a5689290a8d83cc489096849f8ad13e2d4e701c9225c4ab0409aa1c62e86f36a2dca38ab0fa4945a94d2362b430a5a0998b52cd0f1ee3bc244e72ae27c1dc1e86938c2cc5586f24219c8283111e2dc4590a51c19c1dc7312e11b1220c4ba8f63084d16624a7b89a916798214e32b41663cc5fa3e4b48d97526a4eaf22c612e7192710b4ec43d1b2663bc7b82e8ce2ad29)
(br 153
(k 8 30 0x2b24994316e59cab94f27e424b594d4f412614c8194543c47a2621e739271de0d54f4e31130a74f4a791912127a4646aa76488a292525a4d88793a04ea1e4990d2ea58c2d50329e55c968e724a49c0f65a8d52c6274a292521271a8e23e4588c9132ac23ebca360ba46c8caa615527a279032d654cad11b26e464f310321e49c9b8ad42c44c11a244b34f44f5032ea1269f88f916206a38339e634251c9397311e24c22d0323212289849a1e3089e88b0945344fcab92728a52ca6849a0679856ad619c309131031e65ad0f071a06a388f9664e88995626c49d0b4143cd2905990a494948d51de25c8295311e27c5690b11b4ec5b88daae16e7994710539c11e488672b65588d93b2162ac5989144cf7)
(k 9 27 0x1228d90b1563bc29ce32264a44250f1ee13d43c8b034af24a45596a2740e44e9452e222caa85d49438c5a8ef11642c7b93e11613a8d90316a2367b87ba52236858960b512612d1b0ca2ac348311aa23c5b93f1ee2741948b18446c29c4fa6e17e81881a96296878599253dc40ce73cc1849784991f354968c24893b04b94e408a78f31021a4670339224681101511b2c6538720f35e5b50a2b4284853cf3226a383291320a4249f06909a5688493b1161c57104a0ab8de1ee5ac2b4141954525a4ec1293a1aaaa8798a721211a45b1a1225e55d09d05693a328910e20f4a29472963dc2e88111f2065e4b09351846353b02e8c29682e8ad5ccaa80a24eae20f4aa94715a12a4a0b8a361c624c23d130f60a91917e3dc134ab0610449111640c128ad2d444c6aa7aba85d57112226c4093507310b1ce4d8b307a2d46110f2962445f93b19c6343884a0fa2344882210a21e55c938672a63dca1a0a5149690310e26c9a93a136174408252766349f08297109d42c4b90f1253dcf307a4b48487223e2d67994f2ba4249283096627d55081a1e27c5ac9b4f447c7b90f2068987b89fa162d4ab1a11ee52c51485ae250c7393b26a2cc55a5214e22629c1c97925a929052ae4245a8e72b41e64ec7392e554568850ee24e3f92d11f22c4fc25d8d13406114e22db75e4aa9753420949aa062064253d38c57)))
(br 90
(br 79
(k 8 26 0x7b4cce305d40c2d89906b2b4174650d222c5f8478930ee5343f89927404d24c5d1aa1949985b0ee4b85449115a9088990220609d1ec970e615c9b85f93743c40ca709d16c1346b1322788707192e1cc3f89913a22c8190616b2752712f0d626e49d1307f38cb309d96b2ae8787706b1662fc9d96f40c4b93310213a2d89da4208b40d2730c12ca895623e4649784b88b6345f88724e1943484393a2cc409de15138c819ce23244c9d9ee29e1dc2a9211511742788113f38c4e84e8ca09a5684e9ee13a5f8268d285838c2050b12ec889d25e51ca18690ba4cc7b8e74a41744c88309922c0a89315a54407f1742c9323dcac84c84e1ee458930652b42a8438d2288a89aa48425)
(br 135
(k 8 24 0x63c819512c655cad8ee17c9b9431ec09d1dd130c25fcab96128630c4b29249840d13040a261dc51c9f8764983da3e41830c184a8a2625ca4873a86499371ac12c3b90e34e7b81221ec77093205132b60ee4387f0994dca185f46c94861a1611f30c8b13b0f75348593508590223649a5e2164e8159162161ac3face1261ad59046c6124c8189121c3788193b28661c1344e88519447d3724e3dd1313b0d646c45975051274429271ce57d612cc46442c81a5e538898a191325e56c46d1f0d64c92d15a1168584ca061263495914e085a0630c9b91f2de49ca38872641a48b09946cac867274bf)
(k 9 32 0x24c4b97326621c538c30a712e55c44c9714e63cac92d24a48425c4f38c174bf08d9c6d09330bf22c911ee24229831ae60a23b96155430d79025e1749b967634be87309e268f7242494ac90b22629c3288126a464912cc09138d551de39c348852363dc328772c2464ab09711338c4981715349711e4dc9a85d10e8d846ce317e4bc47a16236bf8719ce10242ca70e30e31ac899352cc38d331713dc3bcab1a119425e71a32488c225a126a593334a6048c9252b24849d24e047d6b0a649c970f67195b2f622cbf9572860d24e91911e4344387f04c9c61fc899de4dc9793308f3dc53a8e05d2041753f2e20a18c2a39322143e91925a56445825e8d92d226718870ee694ac9351161948c82893a4882e97e23e4bcb09672ea4ec858bf2424648993531aca83088a81840c4e865d13264089061acaa84d2764cc7391b0a7015a063dcb309d424424832443dd510a5a9e7782650322c17340c77883244999430ce618274a742c20444c772ac2165388595630c598a6083184244a70812acac8498309221fc4f14b0d6a8829d0351c4dc3591624252c9692524e22c4bd1f2be54c259590a25981324dca49096349990b28e30c9384f14e2ac459212449a89a71844c8358442c29a4e84c8de29cac85d1de1ec91286132349130c89328183085b1161cc5390d30213a8186924c7b87d0c65fac6126132618f70859511633dc9913a1ee6a8158d221c3188b20c1064ba4208520ca70831663e84a28e24e858f727639c9991b166948ba82c9752264c8baaa21545d440c8727421c6901213aac84c84a0818fe1cc438771064e8972fc24cf7047c931dc738a724e464418ab0c638c4f077484093164990d2484451954a4428949752aa51c5389110a5649088726a49c8198d204ad)))
(br 78
(br 130
(k 9 23 0xc287a922dc3393729e604568929ee1264889aa5e51c494f32322663dd570f34844cca494729e3dc9713728e4bce3056d193ccef0b72ea89837a4e27a0de10f61c272b6939490731dc185710c344c5ac93b021662b261a96047916939132fc604a58c324c22c999de14f52c4288715a2dc3d82738c564a995b17528ebe8a5a9a2b49fa320ce28e4189f12623c539271863bc26a9093f332124f308b29e3097f13d0d28792e12697a3e1861f44184f8a598758c61cb597e1662fcc311e5dc4b9134d41e66195a05b1669aafe1e6cd83db1a062b888f81c98659cad9431062cd0f163332484a290f4bc56426a939573cc9f8672422b418c910312344589f29c47c53c20d7b0d2538a79c60fa4f913296a382cc4188f12e484469470e4568b113e22ca5a660ee15752c8b21e11c62c4f14f25c618bf045a4a44c878c321c931993165fca297b23252cad827d1f5dc8589e92e0f6b389e97950c11e7989f28a2c53309aa9e568aca2622624245a8e0c227c61a1e2922fab894527a51d2f12d03)
(br 66
(k 6 18 0x42d592d626c19c9316e6d4ca8ad029d0313ca386915a2655b0f65ec568c32d626c85a2604aa4afa1668783390e644d692d27a28a1094d)
(br 146
(k 9 28 0xb9a660f68195710e08440d4917f22647c42c33a5f95940ca4afa16e468910f324cab889a3651d751ee26a52d3b159091235c927c7993b2922dc4993328e22c1ccf72c2514b898d04f1092354b0a3a6a4388f92701cab224c9aa0651c40d491ee4257d0d440c2965f872084ab81c90e3dc848a5a363b80c4ad1161bc25821236724c09471e63482789d8615d4a5b2a23e2763495721a4244894932aaf8ac935236276af94528e25c28ebaa4e16e22ca288d2121ed4b15955c0c220d031ee244849b94bc1e69a9452b2635c915452d3711323e52c9d90d23642c8185c453afaac8b884991ab58339272dc0624ca6a26a168c089925e564210b8a3e52449c870773dc4d9092b4250732fa2b2a58378b72fa858a18ad2d652d0310355c7b9374845f425c7b90313b24ce497925e49ca28213cc48493a8e0429a8b88b70de0e44c9352921642895a22852d832b26bc5c4ac85528e4dca5a3e26a4884d50355c7b90d043a9e42c1191310327c8d9270de4dc5b94721a3dc4d86a2d64d47994725e56481a765892d)
(k 9 33 0x162236ca8e328e96853c94a36ab9272064f42785891a5f48483ea5e14d24c58a262061864cc931755eca79091734649395f2a64a48592d19453c42d2d21243949081a3611617e38d1b194a593d2521272368184ba5e13e9b94b42c17e8f92f524a38488439271944b96726e5bca58b32c246d0f1360e3264598832523bc2fcf311a1ec4d92612647d3b042d032fc3f9492be4dcb795712e4eca597f28ea78b7a1a0592968191b0424dcafa422060b32651b11b4ec47c3793b0c60d4870876541bd6b0991f48589b44c13e819472523bc8790d23644c4d88f9865881a889a3e46c9d8290c20c24c8588fa09e4f49488b29e4349092608d166329671165844d8b143c47d6b0710a23cc47c3906514c478b70de06a49810932524bf07d0c31c62348729c5b08787d16619c79af21ecab98727626c859590721bc4b8a71165ac1e63089128e0c48988991a5f848a423b858d0328e4348588f90b43c1c4831e644c278aa9a82066196113622c2894b0bf0ee2fcbc967184898b247c264712066044f9912b20c22893d33213d40c9104894e468ca32258a6a6c4999950d2634b890900ad2821e49a361264ccf30f30d45351317142c5b5092fa524f704b93227cb58a70c626c61827cc30e41cd1332a484588552b4053c59644cca6a0845139213d4d51312e18430c4d87b27624c4394f1169099b17d58c0314f5356944843080521a424999950aa2343e89e16321e13c479214d4468b73325b42a8f32665898d0b10c2b88ab9270f626c49858a0622c4d53d2665254711b3dc3488a07d04c93d29e24c188352fa19427aa2124ac9a5164545c914e665352665c424c8d17d4249681253511a1557517d1a49088488d2ea3880531a2b425))))
(k 7 25 0x49932bca264cc9792924e15a24a79a360cab383b89da2659d0f09b50c46cd509290f26c8509917949458887a5e4a49390624a46c8b242464828ac8a8a9263c245791324f45ba1620a554ab13b4242b4ac94716e24d2d0a692644c388b124e26cbf09b39c7788583928e24d4f)))))))
(br 97
(br 115
(br 93
(k 9 31 0xbf94724e0938fe4d8a14a421d3d06d484998938ba4247983cd4f40c2789091b11b21cac91921a4a4c78f329c0ba5392757c162a29092ea24c5095526651cac8429094f4a58a518e2d50f03284387621e4dace286238f30a649c6390314a1dc5a9460de5bc87a0a1362ba5644352b49c2f87714e08359c43d2b2424652315154c59c4ad0f4ec43c829271ca54d3310f3cc28e878b540c4ac671ac2b48dade49c1f85d3064d9572c25cca68150574aca393b29e13c1b58b07f4249e88d98340c4d49494d1422949d959524998518b14641fc53d230d62149990920c4250511b57c79ab60875e4b992528e4245bd8d2be232a8835a662949493d1624ac2f9591e6414e302e8a525c5084392629cb989a96b4f44f4f305123651841ab2051424718a11ac2841dca348c2942948508e8c8c88498b5aa65549d90a52cac92b0a2085424a1414126958971560c2328969464649107292e2445184094a48cb1084a460b42d48114a2c4828512b42c4439252c63954f47c126164a29552141dca708546438851085204558b1849a12508c89361241dc26d0921e464969222c424c4709ea1ea78428da1364acb509b434ef)
(k 9 30 0x969231623cca19952ea52c4f535242294829251230da244568ab49c2951b0ef0ef2e62a28c9251621e6b094e10f29ca1a7a27a3f8670312b5331032d652c7792614529d2918e20c244bf1661221dc5891917e2b448c638910a24149337a10928ca991b1fc644971068f8919c605391b25227ab3a1e0ca338770f30ce4d849ab62fc8f89194a0da56881a4a26a48826a538dac894607f58ca18a71063cc8184941424ce311c12223e3b88f90546429c610a70bc43c8d9260fc3788d91e21e299461223cd551611fc59c7b08f27e46c8185325258479a963bc50c671232fc558b310638c732561624fc92853a362524f55b0488b129c8295329a1943b8a52529983990f24c9380ba25cb143c8d93324e56c8ca561262569986f2521f4b3048a76918bf09492620a4845189309a2de46c972324a49e88f29c4cc4b96e48c29c4b96620a24ca503d0915c44ac929a711e3f8bf2b648cb104f09323618c9f9461a4368918b629cad47c5341054ac94a1e49428d1b242539271532362329d95b29613d29d2b1536f42049706b2cc56a3e11f1152321424ca1851a366388f881a462668c90925231c1449326a53452a8e72840c1368c92923e4cc2152b29cad88fa9623e4892712b12b47c9389b28e4cc9495b2c42c4b8a4631c929ca1624cca197928e4f43d89b2463bc369034845f8e353c18351cba92510a518772b252c4385197554443c9717e46c4888329e4ad0d0958a310e8785f0de53caf87f0a33bcac927021c9352c1ac7f12e4a48d81292928c3093b10f4aca7a3e12e2ac5188f16653c4d9432b2b38569290c62364889b28e5f8a889a9532be4ac9da3648c93a4207b48d0d09940cb5))
(br 119
(br 93
(k 8 20 0x28a29486879852a1e4648f96128c156baa42146ac896a924a4969460d24e9612ae4ec718c6a3214a8f852a42565a51210d256452833b2a0d24e90d1272568796a05d5141dc4984e8a347c4ed0f29422c2d242564a6a7a08547c1ad0f5544ac8f9590ce49c47c9d2429a88f93b28a276528b506721465c7f0a123ca18938220ce22c3f8ab14a1584e89f0bab2e529452aa23ca1aae0b51442b87730e498288b514b4ecc7018ea8a3ecb88f0a65848c92b13619c4989d28d1308514e2749a9590ca01424c6f0c71263984709318e14a4287b05a458c88fe3224789b09d27c0c6428428ee27c478339262e8638770e6174510650ba48a0a0de10f53d3523e2f6828250a51dcb1)
(k 9 30 0x11313312b52cb3847a8e19ca48fe12b126ab84da4e03789a9993e06b22ca8a8e50ce310911324d7911906724d0f0932fc24c870bf09f47c4ec3cc4585b2c627cb79491262ae9594b30e5ac23e458a112661cb7136998958fe27e9488f94d24284a0a5141944894525a214a392b48c4fcbaa1a14a3cc5091f44c52ca496f4d455cac89f0852949a84894221a4646706748c5f891a5a5252709ea6a3cc919592262269d81889b13e22ca594a266938a59190ca8f8a10a7a7a4285252b2664d49189124e63c24d3d13527a52c8993308e48ca695947c9da0a0fe47c9d96287848c52a964843e8490a61844cc8f12d2fc4396a4e8998af93527e5149387712728a4fcaf9291bd3f1265dcb194516a4d4c1ab6252a98ab0a148c2754b0b7aeaa88a6a4210f47cb14ac2985a93611f4ac91a5a23e4a4a28a5a1ea3821257c4252d27e2752b0816ac2d87b14b5444ad6b0a7244588969162ad1f2429e89e90525248d4313d24e194a38812a219cce89b0ee5245594513e798a48b14342d68792710d4b4bf10558454493893a964b4d599d129604a986727e51457d470a71dc264a39262469e85390f2561fc96877126514949474cc52cb146424c3b9612462ac2991917e1941c89f0fe5448793d09d0fea593f44ca3091a7613b2ba9e8a1136276b188fb0250c21d2d11f5ac518a3b1627aa5a1e23e939490fe55cc7))
(br 113
(k 9 30 0x24e4d96e2c4459432aa18ea3a1619c8287724224c4b885906244b98959423949d919093a12ab85f8a38ab96a9f89fa768984fd210c70ce899291221dc95863a5a5243f9572ba1cc9193e0bf18e8595d12e174588e529c20a44cc72ec42cf312720a2843393d2a2484729571764b49d92353c48d330244184992fc7715a26ca884d12727457d4f0bf29c57c8516216e5085fa322924995515f4b4684bb22631c2ae72a464849da3607125c2948d88d91910a076a789f14a4b89f87b0a51ac4ad27035a662585b0692b49a94712b3cc52d1b274b708490e2ae829162963cc9589e2421328c96a0ba25c6a92212e9d85289d157414bb0a596e49c438970ba554a38910b73cc2791b42c1592eca595524670cb89ab34e54c22aae5ac9d82ed574cc2ed6f05646c3d98724e89852832a9e2b426a8d820d2b0b63cca892e4e84e91b1b42945d0ee2164f9230348775ac8b12714a2743196b28e15c4f81fc7708e0ac3189f1ca1f41f89d1164b96a11b07e394b515a49cac9230de2944f86b10e1b47988b0e21e85a8389352742dd2911b29460d3f2b248c55d051ccbf03d94a2d6a584f23644c368bb10216622c5d85d93a4282783994f2b28292e17663c830e51765a84184187f4143691b22625cb70650a21cc3487110220cad0b32261455507128427652c4b9b709a5bcaa833414991572361ec53d631762848704d06625a0e21f8b70da27442c2b1ac0949908121c3949714d13c9d8bb27c0b2ac96b0fa4b45b94f27642c8ca8e638388a50418b715a2457107d4cc09c8724661c2793a51c408439160c25085f8ee17e9385faaa4d45d9620929763549f2ad1f)
(br 129
(br 135
(k 9 25 0x870a316258c53ca75d426d1329e5d88b2e60fc51ca78a2db893b424fc53d2308f52cb5843b1610e9a92b1472b2175544d38e516a2951308725653a7628a4d4bf0bb24ea481365191351c2c5352645990509d276728a302b4aca71162465f84e87e1ca4f830a8e14e4b84e98e1623f8368a224c5290505d14a414bb12b31e464a59352464fcb991324e1445d5472ce2fc151352767985885291e28c65cbf9764143f92b18b0874ac5186b29c6397315928e685670e514429c4b8a52ae564bf1593cc570ad14a5e4b883d0bf0d6188912ba2c426d452aa2143f9052653d053ace20a9394b0a74b4518b512e46459d130975dc1262649b2f62ec329830d617cb582948f2d617c9f14ea388c893a9e7992b4cc1c422c1c45889762c265992742e8b355d3511e28c5a8b58f620ab884f87f2ec29c3d8b569c3cd670a21574ac8989a95760c870ab99b21c3d85703f8aeb588f2662d6c5a4612e13e5648752c29eac94949c53ca592727a5445d98e10e5245d86d1132643e85db363cd4747c0bb0a62fc4b89927a93893ad65dd4f29610e5a8a32fe12e49c919611361b4aa94559c5ac4dac6059274ac8b112211e4f8971592ec409632aa24ca714b0d663827a4eab248c5a8872cc29c5197b2e658c5d97f14b5ac63829d4f3cc999835445bcba93d1e614c2d55929623e2893f51c14e59c0fd4f2c65bcb095516a2aa3688117627d6b0a2958a396b17e21c598b50b55542fd5916296853d7f4ed0b)
(k 9 32 0x14503093d2fc638f349c268b992e53ca59192424cc72848cac9451ca60c958971e6938b0a325c46384b292cc98112e1ec3e8a114621c308671225645f54928a39479a6a1595d5212964e89eaae27aa985156726a21ca495b15b5bc4f8f32a653cbb15324c3cd5127629e29e21c728b51165accd8bb0fe25c35a4e52c29e638a314a1743597f48ca493314f4ac9fa8e12b1ca0fcb88671e6574ac95329655c9697e28c8c88caa24cc908bb2c40a5274518bb17f414438ab0bf66c799331ca574ab93f49c9092d3426345257928a5c4a99552964ec91a4a2a227685a3625627c4cce52cc08e4e89f25624cb895516a59c9d9471768985d823c9d5641ad2305b1dc544a306b42c14a4ea8e0ba4149315113a21c939471fc28c28c2d87f24627c408bb10e5d45cd63194aa88293514a568930a524a968488ad4fc11c5cc5b25a728828438b648c3f8ee16229e82a3253824c9d09d1323cca708b3943d91310b2cc26443a8e23c970b8aae246528919caa589aa3654c58c13a488a30911dc394439262b6be8b10e51fc62c8b4d4479671575c456c4999b1621fcb195511621d591591469389592e06b09328d5b29e58c4b8f354c28c10e919ca42d4b0518932ae538958ee52cb39590773cc938938e522c0712752b0ba524a59550c23167292e12e3cd530a313a2c4798ad0a32643949f051099414928ca48ad62aa07e5191946cbf02950b29e21443a962925d8c389f51c58d530c22e20be4f87728e15c498bb14e18459a4627aaa84caa213e4b89aa366385d8ad2aa2948d84524a214a989704f9461cc42a16558484899831262ae4392b27c18ea58a32b253c8c84597e0a2439210fa1ec5093a0ee464958bf31a4b82e92b10e308ab2d51f))
(k 9 23 0x828bb242494a713623c58842d812e6524a127e93893a8e24e8988b15746c284a3276039a0a5390b1270a728d631054fc1cc4b97e24e89854c732b6ab84d4928a528ca787310e5548983b9028d84f8990f625c4d0414438e64949d26a5542496e1271062cca788f274488810c25548b07330211c4187715a5544085d0da2fc938a72c425c534a493f0735551b0b10b6ab85388e1ac5554f1164cc9389498b27ce520a22c9d21661c8d8d50ee44c2e8911511ca2748591b13d07a9394616e4783590e13a2d8ab15925c9f90a2aa4eca793d122564464b15744842942949f4643d8b11424149989d09d21c2748f1490a253c129ca2ae8995308f22c3551b28e13a354972ed1f21a13a55c8d90b1462dc4b98f27e22c4f88d96b13a49c2150b0b622c49cb70d525d1f296276a191304596e23e4b8a728a5884e94f2841ac3946111650cae85d29644c4199910226c50949302348a38a891b06b1cc46c5391e4340ec8da9eb388caf623e2884791610aa1847a260a5274a893e2764d84b8b60a646ca12ec2745b89712747c4f88113621c39491292284b308d8a347c1cc9d2fd0f)))))
(br 106
(br 119
(k 9 28 0x175126484978732f2574a58972a653c464b0a0a21e5753d10525c1ec871054848692713546cf31364dc28c46abe27a46cbe9472be9585193e0fa5b86b2a65784ac1c93d28c0879464849321a2844f49911a2b28295e4bca724e46c3cc9b2961292bc3795214e30a461465a8458a710e54c7f12717b25a21ca1879a76284aba1e1524b83d89313d1262e8630ae5445746b14654c4395e12648d7913d48414e4f50f1848694b0798a30a648c2c95526653a362d43f824caf1332d49f1365981943d0ae86124e1fc4389f13625d2911a2944894e51cbf0a3a7a1dc9589996e2fc4d8f30932cd131232563cc1c86117e2dc539560e613328d2b15f43c4ad4710e4bc9d85189344c47c6711b2265a89f0a349ca5843d332a44b82d45f961252554af16e4ec959561462bc9d89b156ae848a9e7b897859d8f3024ecab9272462aeaa9e627cb884d28e15e4cd3d29e0919e65792b4143cc6105791615e538bca424ecac8a325a2469e92f13d11b5e54f05392f55c578ab25a4f52b2a44b4a48af164414918af1235e49d93d24416e8d8a395548cae9ee01ea562455124651cd096a27a55c9394b152674c084ca661bc5a85f8c20912e227cabaf22d4a12768987b89993d2ba2a2aa8a116b244438b713e25e8985349a92f3cca994b1561745b8f71844cc4d4a6a364144faf22c6a38978fe2565a94613b44c4fd0516e46c1c9330995449395e16a3cca947ce3)
(br 113
(br 123
(k 9 26 0x2952927624cbd9462bc2bd230fe0bb48ca68a110eaa89496e0bf29c8b07f29a54a361062fc5d88b27e338999222a29589f28e1262dc978488f32bca9959153484be853a4652c968bb0b99e657c8995922c4f9475e42a2578bb1342649992b29648c5089316f4ec5d8b74f44a43093b27a554b192b176264a4a0a05f9e655449a3651c9f89f1565649688da7654c9716305d95e7992b2962fcaf8af96e4b4939532fa51cac95527aa7846c99a762dc918bf09f16e48ca892925e558a90d09512aeae84d1560a34bc559592465f57913e4f4828a93cc2dd4f29627a958bb47c46c919712be0c6978bb1292a257cac8de54ca38b18512424a4a3af215c55cab13e5a855c57aa62aea3827c9328c9385b4aeaa68f8a38b548c24d4314719c5c44a52b28e2044d9512dc0912bca58811369186310eaa83b9432ec5e54914d4b42ae4f9472562a25d95b0a650ca692d2e29d8264ba87a26c5b897042164b1894a8e1845497113509)
(k 9 27 0x27a2dc9594724e4a52f2fa52c969192421845488b26615e9b846d271064fc489792422ac4a4b725a5388986b2aa184998911522365e4a72764b445a461794bcb502aaae9792462aec78c797658c9da5e8d98125a52c4593328ea88918f317652c4593341425293a1217920a9793e1e64b97923258c5d92b29e5788c96a27aa592710925c94884b260aeaa22ba9e95e2125d9371510944244caf24fc1765aa96b5827e9e8ab2525794b41416a5d87e2ba2ec4094f1062940ccab126094359513cc4ec5d8ab10252c4890e1222d47b04395e2ecaa952095a3221cae8a8a125784ec8c89909a4f8a12d45585d8f65e4798a924e5983cc549354bc9d91324e8d8948bb10a0e446d5d152294294499372aa51ca9a1249c2648490e2a2998a112e2324082449f4f4a30c206f2ae2bc8313d4ac48d19094ae24ac4b88112b18509084952cd82a53d55446d5128e5ba3e2564b4bc95112612c4194b27607d10223493a1225d1f42c24649c8d11324e46c9e8538829224244597613c3995e24624e1e94f2361fc2c82527a15e2794b0e68f8ae9090ba29c858730f62d82bcf325c2ec398971a45b92d13d0c64a44c92607747c9f14a0de3084c89f83e88e0b2bd8972562ec1f4550771b4b181c9091cc2e82c94a0934244c87f0c51f24e25e53821248872a48c095d0fe4ac4b93724e2ec2e88f93e13253a5207f2653d07722c1649492b09e4f42e87f1061ccaf0ab4b4a307715e1cc8d92714e13c3e858d1b2521a4a492d15e1cc9192b2aa49c5912e21649c8b14a2ec4249f2d4bf))
(br 121
(k 9 31 0xc21322bc294958c20844394729625c9089f24c2881ec931c4236414a3926a484b8921b45748d15d15e4884ba162ba25d5715d2cc2bca790a13424c8b24e1165488d894999214c08970425748d8872f2484a896613d2cc8292725221c4187a1a47b95e26c2a48b13d2f23dc458971243684b8e642c5cc548c20ee2bc91102122a382e84095d0f49394915e2640ba0ad0f24e22c8d847214284a917e0d626e8d87b1324ac9328e0ee4acf70da5194e0392525ac2788d14e12452871122184bf0a31b450851a16214938a91165593302ac8b15e4344d8b31465248daba61c1c84d2a2184439192ce56ca392f17e47c1264f4a390f09a5e4a4824aa227a52811042144174851160e24387b9021ec6f11b057a3e1c8a910e4882e8912369385f8c20912fd0b0f713e26c278872762bc8f266a785f9571562a4a59432ba26c3088b10a4142b88114619c87ad626650c971a10d09792d68db2e53c5f85ad572528689b2c22ce2fcaca3225ea183b8b19ee50c3489b25215cb091916653d2313b2324a455c692c64853d0b5aaea38ba95f28651c53d3b17ec084f4f741443d0b2661eea484cc8d90528eab90b1ee938234378b328e53476d212b21891912e22c2793320a11a9e83d1525e44384690f26649c82922578bc93d21e122a788ca6611927a2cd0f08e2ac9786314a135511191b458d290a342ca485ac2e84714aa88f7266524398b9b424a443852a9e8d80ee46485aa25343186504a46848a7a1a49486114625c398a510e084bf01c84d2349e97912e21c1dc912bd1f29cbb)
(k 9 31 0x2e60631dd2f24e5f4869472563090b02b9494ad2913b5844a49b09a5a8978a547c969512865dd1b29226c4097d28e434ac95f04ba928585d50b29a54c54a76a783b8a51494acab08b2bc4a49f09692f16143c8faa24a48f054c1857346ca489b2d4958aea52d088d90b48c2ae48d871594b4e68691575741dd9716321a42da110b53c59c9688f0a643c4694913ebc89191b2bc48d1f13b17948d2109790b1840885313e1a48110b26c23453c812862684fac2538564c7b0e4a4b794524649c47d5d15e484a3885a9e54cb18a792655d3d13b18755c9388329248485a0a11e077194b521614c088250511349d89f14626c5792b0728989797f0a897110221cc1a5e21460d452ce2a2bf857a8e134aaa5623e5394d33a2fec08bfa2623e478bfac21512a6164549710ba24c52a3e554a296113651c2b946256a18959832865c4ae9612aa2a24d8a704212648c3394325eb98948ca9d894a9e2522ea4acb19532e25553b3425e4b3849a26276428a72be8584293b52448d2d4242365449e82108319c899462264ac1088f0a92a68f84984991687a6625642c970b09714acab96725a555090a126c4ac4d85703124caf0832524cd470a7256a7847ca327c0c22049e905116b9899a2652c8588fb021244a50911e53c592dc2340ab21291aa2524a694728624c348a88e214ca997614a8587f03925c10b2348497625ca38b704a458488c22164c85d92b53c2169e93615f1844c8af4a42344d891132898858939563e89683f92609f47c24c3191f13e2aca989b24e969320ee116ae8fa2464b4859271768d8a9a92127184a8a5613243c958bb29c54cae95e518a890b1221730fa4992d2b655c24c7f0de19ca995f18442c690932ecac851c612560c2a89592e254caf89f2942e64c9132ba23ca98970d228cac83f2be2949091f2922bc4589f20c2449b2d4bf))))
(br 95
(br 115
(br 88
(k 6 19 0x2a8990834d4a7891a5651c949272ea26a868bb0fe4b446d1b2a65d93727e4bc939210aa38c3b89f12340d2515a12546ce523e464244928bb414494a5)
(br 56
(k 7 22 0x29a4a4b7a3647cc687f20a51c24c478c714a26c4c891063a36414938870a52ec6110518c4fa4a1e672881a9e2525787192b4f423ca911b5441e87238c2a8610da1fc478990a528c488bc9ca1465785d9361769489495214a558439710ab46c9f9290a338c2b8719ee264418af24c2ac91a4e1c69693d4242ec4684520a4fc6387324e1ac3e8a31561fc8191b1c64a519)
(k 9 28 0xb29a87292248c48cf7135534638af11f21d1b21a1e6a3818d091e62aca693538c48c71a0626a24a1a8a21e656c2a4bb15621c9387991a8282a80ba8da6a40c2a8e324411b23e9a94e5685388a12251848c8d8728485d8ca11a5283798e15f424250452640ba094990ca2ecb505d1322d42d4250992345154424c4c851c9942438c9f26a2125591921a41424c9b1814aca88e526a20c932ba5f4a386729e1ec3782d0ba1063cc990a313224cb716a2964f89b0b54ac3107d1c652c548730fe0fa9285d12b2d4868d224a264ad16f07d46c13c9913e2aca70b52ec0a948c1891f256b89350a889f1362a4439451b4bb31a2b48c905235290189c64643cca724e1ca155232964ac146918a917623c4392740c0c48f94b2462ec9a8e50512b45492b2060888ca429e87982951f2524f446cf70de2a47187b1564249387f10651903042493106329252ec2ec9b09b2d41b42ac919470de21c3917653ca88a70a71262e89b16a4885288a0a70f65aca9156494690e30a524c3f88f0a28ca1748292221c990831ca2644d90327a3cc2943cd2928e3dc9e96b2a455a5607d13252c3d809926518692563944d8a511e5b821ca50832643e9031ca638c210e1225d8f709920c5584d95e2dc0fa1c85d8c215c4189b29a144318ab0948ba578c70c72645b9260725682946f14e9e8132309c615c4d92329624c5a83913e5549a8e50aa24627c5d0931225382e9e612652884a7a16a8184893d25229cbb15a5187186125639429494a3621c46c9b07d2ac568bb0612441225d9031062bc9e87d13228cf363421)))
(br 113
(br 129
(k 8 21 0x1ca2942bcad2c650c9b88311f5eca789bab620aaa92118e1ca1532643948b6449288703949c30854af64dc539562ae2649f2360aac894f4d43086513a24453c23a0a126a28418a317424cc71521521745694f29447ce511b1cc2ac2ad4b49421cbb12b16252caa95d26e0fa728c711f12152c958d629c494bb11f4f49f06386324c3987d2ce44c9b85114e49c908bb2d52f0a528a53c5a9350a72ee4d52b04eaee29c63a0a09d20a9790e07ea9863ab213246c6388b12e4b45312b174939370ad55423e4c92f18e22c9b89113e49ca30a32ad0b)
(br 87
(k 7 23 0x22c93855aba53c12258a4a2464385d9e646c4d4a712e28c5749904b152128e509112e46c798aa0bb2c437913174414ad0f311648c5da8e2265745d91b0e69789a90529e29c3902ca3644c4892515a31ca994726e26446c9709611b3cc4c90528e31c7287f24ab59090d613245872956498798a79764ac568a32a651c89897097264278a71524249d0b11ca2644ea3225625cb5)
(br 143
(br 59
(k 8 25 0x1231052642ec54956212ae8871471769282ca6a1322a5551231f45752f1132d449c4e97124a21caa94712e1644c92318e8583e9ca2261bc8287b16a4241bcbb0ce1cc4b88727c24e4e81547113a4bc4394a25c9484213e2742288b16a2a52105a9760b50f49920a1f4728a209916a9786746c09c9e90b2361fc912fa5a8a528e1a43e8c715225c3888b0ac4e86310631c3d90507e1c43e88b24c1ece510e1462e9231761267b852956246338518e63082651b15227c7b8bb1564a49584ba164f446c9794d15251ca987b95642c918bb2563084caae7989788b23652c9390b1565883f84f92b2120845588314a1eca311a2d6274419522c4df88724e1bcb709103126424c418f3105674728bb0f62dca38ab1845744b03096a1085110e22c9393d1621c519)
(k 9 26 0x9348c3f834a96244a992b09712324c0e21a49f04b20c5698e1323386b1534ad57055cc724d19054a8e19d3f0a893748ca69632a653c3186f3dc2ae1cc170f65886394b2ee4aca388707b58c588a542c4952709116a8d829e4991b21663a5e2325d83d87d12b2644148b0fe3dc3994624a1293dc3193f24c3388994613746d5d11b1ec24d190a342c5d9e60a90c29286f212264488a32ac3dc5187294a31c398a903357428d4b1762161ecb117b22c2a4ab15514a53c84aa230626a94a360d65a8c989d07a15a8d87d0c60ac5d87314f3cc3f8459350fe1cca7aae1e62ec3987f21c368b224e52c858bb0b546c575191165649a8308d21fc830a396249ca59192122d42e8ce06146c3796f12228c5747b0da1cc3192b1522ec28cab162978b613a1fc558970a51324182109d0c4498828a90a93dd2b14607f25c1f44192649c4694b0f6294274692ba2c84e93e0d21743d8830a92363e89f15a294188a30de4bc2a55d162464e52dc25d0927c4995322642c33a0ba28a1254c8587a1169e89488a1bc424b505687a1bc338a316a1081a49f0348348fa4fad62343786714649c4393a2ba5c4a59320fa0d24ea4214aa882ed6329e21c9384e0b21a44c8972ba1bc4392704e5b84b90b46c2ce8d92b2162ecf303e89d24c438691321ec1eca316a31c2dc6717622c61052a3622646c5498e4aca785297697829e574710f48d84593a24a978979321ac3dc7d25a42c939621bf3dc5d87b9164d42a48724e24c28ca5162558ae9511562ec2e86d25a5d44e83e8c2264be92b11a22c8285aa9a2c4a393d4643f))
(k 9 27 0x1890b18e13a4f9551e63dc5d8258b72462ae799130f6234638bb1ca11a549210a48e631c870e228a4884e8fa154424919131764f8ee046952ab92116e1c42d8ad1462444c95612742c4e885a8a53ca682464dd7913a92a123952d013e3b8c726e29c4b89142c848f7524ac84fa462b45487d2264849696a0e648c418a912e27c3884f87b8e228c8d8e52923cc1ecab9320625388d98e09d29cbb1dc46c798f725eae83987b12e89891a9e216544729371253cc5d8f722625a3cc7d07120c5b12f10627c7b92302208420c9d22625cb529410e2dc458bb15627c2e89294a25c5390b1dcb102747b8b755ca98992c622c9f93710e44c638a312e3b94f0a318e85a0a05d09d29496855116ab94d0de0d41dcb511a264be84520a6c429d9504c89794e1bc4885516a3b90514622c91ad68c97152cad8ab25621c398a5aba1ec574f31de2e6ac855947464a188494e2969489fad61469294f29211a2ae28c489e62d44588746c46d2d09e8732ba7b9472965ac5384c8630e651cb996a21ca7a4609925222c568711624848989f1e64ba160a33cc3987f2ae3dc274b729a2ac525531de2164582b93e15a5a9230f311328d4714955496a6e2ae26e29ca788716e2c51b0ad12b2d56f2a616a7785383b96a236ae94f10e4dc929212460eca98ef1621e851a0a16a8c89587f29253c929531de4e84e8c62164fa5e1231c42654b14b6043591923655446c7b1de524858859462169693731c93))))
(br 119
(k 7 26 0x2364e8974bc5390d25260c82943256524a58ab24e43c8497626c63853c538551327995e0a7274a496e3dc2eca48af27e4dc9394b51c4ac798bb54c1262ed1b11b13f4a48289b2564649093713a7993d29650ca30b126a2943e857a1213ac08498af3dc5da260a72ecbc95913d57d2d0af1e64ac5b89f14a53ca38b148c123264a487d2aa564a68912be51cf713e2ae898870a52ecb5)
(br 123
(br 87
(k 6 19 0x8b11ea290527a4dc9589293629c5189929253c07d2ac9592548c4b8a93cc2ad4d0ab5642c54714f12b2ac2362c89128e25c879e609922c8d92b122898c724c2b43e8f308b53ca88990ab43482aa60fe48cb5)
(br 143
(k 7 23 0x5289f2ec3985b1462649289312355c56d3716e2a2212aa9192ac4945755526e899271234ac3cd490f34fc2325da9e0a79e6829135344acaa8bb52c14ea687f12249c6388b17628cad8a6aae52cc184689d524899372a25551b0e512253c5743094f12225cf32462baa592b1762264590554c44c22651a46226a594f24e46cb5)
(k 9 29 0x51ca31dc4c99327e49ca893716243c8694f1365dcc195929a2dca1a5a1a42d41c892845a5a3489697613a4683eac612d22cb709b294294b105d8d2558ac92528c22ca6a1216a0c2b184b296234b989697622c478b114b2a2918ee116a7a1616e15648c5b8c26346549d2aa13a5283b8725442dc8d16216d1b0a4a165e4828b115657491aa605d95128e52c8488f10622c7716a4652321e4fc5b98b2ee16e959430bb524a994f132ab85d88b13242427cb544c144544a383087322c9f95515752cac89744c908918c62e617645b0605748c86a522ae9b88985d96f2421cd2321e5348694628e8c852936246968264b88a75cc3f88b32a2c2478910a256427d4d14d2e2ba8a88a894d5b4568bb13e144908b6a964fca79590995c4b50a69325195542c31e48c519132ba50c9b9831164c92b2ae8d8a395927e44c9185da4a39422c278c64ac48d5713e2165395d2c41756327e4dc468a74a4458a316318cbb87317625c46d4d14f4aca89572ba564aa8e5306a4844c972b22c43995511a574a791b15a52c729232ae26c25cb792b1361cca593a5b84ac488e5184398bb2ae26c9f897091256554ab9593064dd4941458cab94927e1167290b2ac2d40975e57325a6545b8bb0c6236a796342c90919099236898c72ba14a7284ca0a5545cc5d8910aa52c9b8e50ae4acb1046c99296898e516e1cc9b949252415570992ac12e4ac9929e2ecae916a992609d11a2444c8ee26c20a4654f26e18c29ca313e4fc2655d2aa2949310b49431e4944f89127e4986d0bb137574a993f5242c44e95f2b22943386d16e59c4c85daae54c9fa9e4ac1762ac498ee5745186929d7306b49331e57c368631764e97516e2acaa95d1063954b0928bb0e654452d5d0d6534932a646c958c794e26c970a31221ca1222c94f1361ca4e92b0e555c4f8bb24c5b0a72a4f3)))
(br 87
(k 7 28 0x11b21a43ca69572ea5648f962414519290f613a29c730b125c548e53cc242589032de55c9b9274942c49f89d24256cb183d14648ca784f51c0e455a261625d86f21222c3587f01ccae89b0f61bcbb88a13c1889106a29c828398972067292528e0b25d9e64dc8488b156498b5)
(br 69
(k 0 0 0x0)
(br 132
(k 0 0 0x0)
(br 141
(k 8 27 0xbb14a21c3f90f0fa234b78a9146244a71320f309681a169784c8ba14e5882ecf35ac5246f058a0655cb787f14e2d84e96e1832be534ae9572d679a6e029c9b89e40c5914f14614e978b1206554ae8ee4acf30de2ec9310349412242c398ab10e4bcaf9491291365195d0d22a4f30de1fc53a7e49c3cc132244929532562b4a324c5d94d15f53c176188a529a1cc9d0fe24a244b10a884c90b53ca495509d2c4f329aba810e20cb73cc4b92f0fe1e64687b09d2ec2649313553455891162538274a696e2c4a98912261623d8bb0fe12929a7994f13543c8c94b2a6499ca8f85da5a2aa2ecb5)
(k 9 39 0x21624a564399212ba58cab8c706214e2ae29c399532d658c358a324a4e88598e52d1f0a726c27d2706393227a4aca724a13e8592748c1ac53cf34dc5ac47d252c50325221613555d4f2b21b44f85d0ce25c398552c61ac3ea3e51429ca340ca595d18e29605b274358c70874ac58a06978a5a522963d9271dc23e85a8e25614e2c44c86f0aa1ec9394b47d1901cd0329620cf30f63485195606723423e9284692918b47c0f8871561cca29472321ec1084394a25ca70a750c1568f8c22fa42ca29292baa494b3cc47cb124e4acbb04e8ee2ed0d11f20642c40cbb24e89828c56c859532e65149e8692564bc9492116e44caf959296132ab94721a4e8b5a927989b1561bcae8a74fc18c7f013c538870aa184ac85d40c4b83f0d21ec368a90a727c832ba44c3992b0832ec2649116e1fc58816252c9d2166042c48fa065544b95d0f6798992561fc7d08185f2264c8b72561fc4f8bb28c3cc5493611f0a742c3494f10e234f30aa2dc4892b0fe2754943c047c872ae43c8ca9e2ae189232ee23e3983593e81881a7a0dc5b83992e12e9481a41894d0c62449092f52c9591f5cc2a29a90b286494b696128a26cad8732424a4a594d604514bb2741e9492ba2ae3784dca597525eae89d0bba3e4c85709943c274b714b4f42646f17626e4b92b28c4945b94b0a324a9b88f92e29ea88a7aae13a8793d1540fa13d0f10627c468c18aa54cae98e24a12e4c87d09909d43ca325621eaba8e08a2345284329c12540cb982fa1e62c298ad2865186f10e44c9589b2ae1fc5894f0ab84c892a9e56503242798a313644c5cc5892b21647d4b2de1bca493a2ac53a7e4987985887d1522dc4893f28616c3cc8329ca589b24249c918a315623e9285da262069587f0c592912e4ac4a4a794e14c37895a7a12ea389b27e52c5d9253cc55881962499ca26e58c879551769684c89d13e2ecb5)))))))))
(br 115
(k 9 26 0x418c27b846cf726cb593524a24a24d470933942644d0f71063589f0a50e287b30613c6111f2350925227c3786d0612147784d9bb43424c532ec2ec4289711e26443c5d9261ecab84f26e5a829626c418bb3dc57a460613dc4bc5193b0a61ecb097653493a1210ec68438f74a4278878d617690848cbb434b313b16a176918992b428e212a89292f249c2986f2ed4f12912929e9198d4642867b8359764dc278ef23e27ca38fe23e82894882a1215abc88489e4b44a5251630ce908612b614a2d4ab86f29e5d882a6e56427c8490e31a53ca392111b4a4a88b513b0c224cb898b176849ee0c246c4c9474bc2eca79de13b28e2ec8f9ee564a592f48c4a42d4bb49c0e62128293558caa9230f76344f8bb15520aa7827d2551c5555110949c8323271871b0e544969432b643c7b8b71261fd091055ac2994512f264ab9192424fc25238c9d932918718d625238c9f96b2424d92707f52d3d14711b24a2b4a38b524e464a893d38d03)
(br 113
(br 91
(k 8 23 0x9195f2de136a38499232127b93f0d60af26c8da2610551c7b1133bc56a9e72a363bc3d89b0e662ca99472d61ca919130f7494a4892ade9789093f12615c58c8324a51c55d2325a4dc8987f1de2b54b07d2de4b49195927a484a390924a938928232466542757513249ca991b1634d40c4a512f29a48c4087f16b414a7927394348b58a3a964bc5292344d1f0ae90653c54c9ea12226425230308fad0882a4aaa8252528fa8c89688fa128581ac7d10928458d5f1254bc42d3711f1ec15c3714a524378a6a5a0fa7b8af0d22164c88fa322969194f09926c9f)
(br 82
(k 8 24 0x8f90925a40cb883d1529e8870a94a44987d06c4849022a53d0fa58c00840a524dc9f0570944a44248111a1f4498220a34a549091a7a4a43e86f09258c498e513d51c438a921425e9d90b13e24c3e8358f628c949630a7212a488754442450c27ca94a437884a7a0312ec969660fa4381892f5442a44b5514642c6568b521285abe13e29c7290b226176458b52744148f8f65d91b2963dc1bc8708725ea4843a0644c13c4f48524c464428bb15c2d41305a926258ab8bb14c178b79462a41e90b1844641ec72a0a49c8d90905744c858531ee28c1265193e0314f4ad08110a0727286f03a27c5690e1083e92d20615c8990b28425ea795723e25c62c932062468c872a0a1761bc8707d51c55c1ed1f0399ca438ad0b607e1fc5186f24d0921614220a848a32166349e9510924642d614c5744c7b86f0d240c9f1c454499)
(k 9 28 0x23e1ed634142f86f0652ae7b9271460a587b5ec19caba4653c24d034145a9510671de26c378a30fa89824c6728a1ecc993d1468489728646493a8e25e28c296979ee18c91a360f644c3795a1292264644b92751c3bc2510a57ca992f09603792f1946724c20d5704ba0a5681ecad1cc1848293d0de5444188d24e5748c91b26a1cd231251060a256aaa4386c48742c3e96aa88a31321a45089da7a8987b13a28ea7889a420ce414514711322763d83e89d132514a7ad64f5031362ec2b2899160fa96847d3b0d62ec45a4a1028c8418978f65389d8de2a2276534495714bca391929e13540c7b1764f45387229e5e55f0bea0a495290930abb3a2c6828832be28d1f0a61023f9451132bc5352d29e2769f86f2868488f95d16a51c44d0915f4644c8849462be4589793626ea19ee24a5c41f422c9d24cc688faaa12e5688d14223e1ec9905520a4d44d0991a41ec2052114244c4c96a04e88e97937102276a393d2a2818a742c49424aab8e210e2ed0926a4dc1f485a5e152568330de5ac2327b96a27a4a4a8937242ae89694e2964c9550829523d8ab8a5a3e1ecb590b2864dc978aaaa24b47348c9f)))
(br 119
(k 7 22 0x1ee48c27a3089b3dc3695911a1c42887b574a380ca9da265ad091234a444c7d2322523dd4f0b32265a8a399913d0930424d9053dc4ec6f17160c415291232d64e88da9e10e3d9192650f0919051468794e1263f88d83d8a112644d2f24e3dcbe89da0a0f68794714652cbb)
(k 9 28 0x4243942d11f2d4928928ca2762ec391132bc1943887d24c3942a24096a4f54d0b51a416a3948129c11e29d0b41444c09343d2323e898a125257c97906be822a9621e8d887a7616a4086f0c696aa6844d0f64428ebaa162164f88789328aca85d5476b4214caa7a0ca44cad13b10b23e4fca59492ae634bf91924a2b55b1268293206b2ec8c8470be2143b84149293e4d91b1064682461950f26e47c9310f1364395311f18c58d131234942b96625a20a8581941949b0ac5756d02b29c29d2508989324658c51a1e8da7613b0872ed7555c21c4792f2c6598c089e89b0543283897628c968c624a4ec89a3e2264ec28d1f2da226ab8b3b060c6238a98be1263e884a0a176598858672d4378ae276948232a58ad2c614ea88a327a50d230a34ec13c6f11b1ac16653a162169b88dafe146a3abe14610a2864984994e13659849a262a28f88591b21d0f10f464569325285286f1060ca29d3b2fa51ca9a9e16643c9694915e17c9f9670a5a4a2951f11e54c55d4715b2265b49b11f24aaa82847d08b26c829672c24f44e9ca14648c9f1991bc26d0915a2e62b45990924a8584599914d2a63295f53cb703b97620a13a4f813e4ea0a5d94e144228b50fa12528e4f8af0b547caa88d08a1843e8d610b27c8295a09313c8f93223e5984f96b14a53c1792cc5386726e4bcc089f11e13cb092626c294bb0d68289daba25e5a824d0b2ba2ec5143c26c9d95324a8985d86b22626c4f88991f0bb10c4096a46c24d5111f1f4398af07d2cc8702923ea0a4f4a194b1364b49923644c1f44b04384ea0a4b49291b53c5789b23250c8996127614e2264141e97518419471152284408872b21553d24c4943904153d2643095124e23ead91b0723f84393d48429c929590721f44987f2344ec5a8d62ec8310b06729c5788c9265dcac92f09309329cb5a8e1024186b24a1324649f09e90b5e4aa95d21c568bb28d03))))))))))),
(br 119
(br 143
(k 7 21 0xbb24e4e8e32b62aca582387613a1744a97613a3f843c5588e4587d10f16f49c0d96716e29cae88f17651882a4a565910e365c9f8175272ba4849f879276184a584d46411652c378b738c3f8a32aa0e3274bb2b62325593b25624c8796f2d41469e887a562bcae8ae9c62d45f51948c4ac5a92316e29c5087711928c5acaf31623c9d879956256c08948bea4e4588c8ab574574e369c1221fcbf86121e33c93a264f42b2899462de5d89293a4ad39)
(k 9 25 0xc3a7a24671a262dcbd8a723258c232999e614e8284e8bb4ac48c1e9195dc48d4f24a0b6096419232d62ec9a8a320a26a558bea4a32aaca4e17d4cc4f5272565145388b43c5445394f26649ca689ca1a4d45ad631e621a87887887a4e948c6a5621e4ac53876076634bb05321a23d770870ee23cbb96714e5189385da1e48c5192b087204558919c62741bd5b2720bb18471a0a30e2548796a0ad8de938a6a665dc62a26508579290e34152517729e38cb38b51a629e9188995e29c6794326a9083ccaf1762fc41828c6d1321dc898c514a339210991244095d0518da1f44a94f52c1428996a146308918b62de4983688111e878369165b95e22c4d97511e36c2d55b17634c229510be13c2746112758c43d4b11324c9282746794d12a8994524a114d695f4e4a7830a525ed47604232a98cd97658cac8829192a63cd3314d554256a6a420772c254cb515e33c79a8e0d35bc5d1130af464b78d296a565270564bb13a89a722665ed2905aa325bcb08d3252232a3844d53414ac88124c9a8a296f53c28495a86bba569e8db0ba2445a9452325749c95f2b216cb19270bb2bca388f0a6a7a5145fa2617e79a1e16a10254c94b1a5d4a195913a43d4b10f4fc38ca38a3a9692aae09d1a62969ca26246574af1394145845795355451c9990d2ba38ca99064a45dd1915d1a67984cd4738e5dca18932de22682953113434559760b521c21c4887b2540748f1474650f10f25219c9f82bd775bd2b1190af8e32ec6989927222cad8ab0771bc4cd191668994b09d1027992908f2325acb895d2725bc4d54743c67aae0ae93948caf2aa43c9592119e1845591929d3b))
(br 135
(br 129
(k 9 29 0x48c9d90b26628c7322627a2fca796f1e648c938870af62c24d4b2760932543a89187a124b792d2ec568ac8bb12e3ccc597d27621c0ce488635bc9b0af2de0bcbe98b18a55c5f96a10e25cb32161765191e0d62fc8993b136958598bf33d272d64d43d82f12615c9f8b78b5a4e2843d8b34ac9c97929629e54523276256ab91904d92e4e51310b1275bc6f09b25628c3d95712e438568871462a252c1cd2b10e4e4671664ec379a32263584b8870da284519272564e44d97624e48cc19772d61ac598ad2564ed3306b12d59c9395e14f24eb7847a26226ab8a52322769686b25637248cbf1672264b93928a9e8ac8b392d13b5d4e08a2a7a27a5693523cab96b17d3cc16a899ca1ac51a8e1132169399e4e85ac69a5603d89a958d32044c8ad0d31475151912329a9689e95e5645cc8f05d2fc5994e18323c2044648f26a31423c9b15a518f320a1226797711611e5a95732c2fc23c5790b21c2fc970bb55c1ac5708210e9585690251c295191234f42fccf19629d1f)
(br 121
(k 7 20 0x14e28466cb711328c2949d8fa14e8689714d2fc29cd353cc18a327e2b4c58a52e649ca393927a42d2d0bf14f535450b723e5d84fd6b28e29e9687297e21ac788dace0e6938b717657824e5093a39451d2d216a188f94f1a64cc51c7b13652c5d8cda162a2af9435f412a9481791e2444ed0d095464cb16123e13465832d5143559)
(br 109
(k 8 31 0x13928a1e48f0e61f4af073254a586109e2ec408a309495e4582269c8d5a7a4a49595e1842bd2d1761cc4089c93a13c7f091a7213c4e8bb08f4b42306720c568a39361292bd3b04795e32cab89a0af0f228d472841fc338a897e52c6293314632c4d90b0fc22c338a110213c4e8611ca1cc9d8a315a2ec4192d16c4a4a38d5a665acb182b97e42c4fca390d44c53d1b1714ac51ccb13d17e1b8578ce06c53c99146498a5a3211e19c6f09d2cc25a5f9471024a4458a329e44c418b3136938252ab94d24c4788c896266232958e54b43947f07297e2d84992b4ec17e44caf3025649696f0f64a8394933145bca11510e22849990b25251c4c84f11923cb58be1ca16c5089323259896a4e09a5149b1464b895820d2b1365095907d2bc208ad09b46423c7f0410af4ac8c8ad10626d1311b216c784d88108115e4644d87b0da4a87314223c5693d32c4344d97e16c2e21fc9d2ccb7)
(k 9 30 0x46c9c89d11b1cc9593d2b214e6599302d8950f49c93d1022748c8872ee9d8abade0d32460fc4e8e62bcac90d1024cd2d28e0d31328d93921a1eca28810ce28c5a89d07e51c610a71464e42b90d102394338911160fcab8b513a2788c8af0e62744d29628e5d91f24e25c46c46ca724e55c2fc3f12920c465730d623e5993928e34c9e96f276236a188c9475144ed0d05b21a46c5f93623e46c5fa26226b084d4910ce16f2549c8750f21eca38912d4238ad32c1ac6587317629cb384ea3e23e8d88b2bccf0414af1765bc9190b2b251c949a652c4f5130d32fc568b323e26cb70538af0322cc9991f1cca58419761a65188b086a56584a191f0be0f4b52720e24e89c81d1e44d92715a25ca104aca71cc1a65392b46c7288dade2d4bb87f14313d23624457a565f86996f31e6dcd29932baa288b028c572ae20ca710e63cbb88b16a1fc4f16f2742bd3928e43421c812962ec4b49d0fe1f485a5663c1cc8b08b694c99472ba2048693f0d34cc8c869a362b45748316b2ec2553929626c8f9132dc5989724c0b72fca396a26c8f))))
(br 103
(k 9 31 0x27e47c6e4a799711b61ca29220bf2449702a11e2688329623ec084388307e4cc4589727425cac9832f64cc3f96f0b644ca186709e23e4397611f2ed7313f27a9688f88f90659ca296129e63cb982313623c4358d2262cd270ad1225389e94f34d0b1ca4e4ab815a4e264a99352b44589dae2174358cb0ee1965a89394e2cebf8971a629e7289982ea7e89885b4215346c5693516349ca6afa24a9c84f513564ab84e8bea722aeb19714842b43a8b524e8c8484828bea161dc8d92d1274ccab91e5d83945d8a78eea996b1962cc394bf14e082b189999506b394aca9a2c62ec72a4a264ba88d84c97e8584a95607754cad19b3141bd050911ca2ecbfa6a16a9c8ab93918a4d48c8fa8fa0608a24e10232d7727a4b48f97511351447dc529e164538990c50cb5d44d51f1ca5143951323d0304a50c9292921aa3846d1f24e53c6589c8e655ca388c8bb0be4e88321a29c9495e0770ad5551b25a5f4ac90521a4648588dac62164585350b226314a297d25255c9a9531ca9384884b87b20c394ab9351555648c91e2aa298a58e21f45582e95e17e4c848ac611e4384b93a2b446c4b4e549d1f11f2fa49d3908b15e19cb594325a4cd470af0af46ccb38c40c4944945793a55caf8e32961d4728c52aa18a8cab217b296aca262aea288f8a7a9a8d85785fa3e9494301cd1b1c625a5a2b28685ac5acaf46c5188f91e272718968e356446d0d0e328a2be8daae25a53c899ca2e8a78a790d1741751f13a4a53b0bb1ca0ba3c8830e559c1d43b19725c47c41aae2061a84b87511446ca70728b63389f8bb29e244568ee12e2ed5509d51420c9510311c16ca30fa14f254d318a50c810518fa43415e89a4a3144ccd32aa15e728a29191454349d1194a45f94351c20c8189132cf3)
(br 143
(br 121
(k 8 32 0xbf11b27e0e62d9272ea4f41cd4d2743587b1252ec4fc5d8ba23685846d6b21621c910bf51c9d84e88197eac849c8ca363e8969470fa5641cc9d22c5645f95306c24e4e95f10251caa9252b21ec2781b116244ae90309525c6285d5f42dca988e16e3953911b2be25cac83981d8544bf54d1b1741c49393a69d1b0da3143e92b2ba4f43d87912223c4b9752a257c3910e09554c9288f13a4f45d9592a25b8e511b16e0f23b88daae2b2938372942944788e11b17513039ad62dd050872d69d82e91951c58c9d92b08f2ec9f91324e14a8d89597e24ea79c617627493a725789c9192066580b754caf1765f4408a12b25cc5693b27a51c1fabe25c9c98728c15e5d49518a09f8992b220caf5ac59838916284308910fa0e64e8ad11e25c658962045195615629aaf8cb34e5f49e93924a23cd093b16b1f48298f14a2dca395929c2941cc970972dc9e9730b75742dd27146204929471ca2ed29)
(k 9 33 0x15f1c5510e612e958770922d6299232965f8b5122236aa84d51b33a4c8a59872762e9632723162e25f8532ce1ac9d89aa368984b9132ec2bc61c5f92e15eb89630c22ec2e939226bb85a8772ee59c359636cc4ac4ad1b12b58c57cbb2968c807a89aae1acd393924658ca592b17653d470af10509a2ed5707e15e8d90e16a16a1f9392c616c438f61192fc2bd1b26a5649c8bb49c2aa464af2a24942bd0518a4fc968b512e1ecab06b11b09d27a13a38a562a653491893394bf0e524e47848c9595e11e728ee15e2742bce50b61bc23c752b24389585349a97e8d95718f52c4b57f12b414ac92e2562447b1594e411e439761530b22641648f275470911765dc1f92b236096ab88d92e2ccab40c1514acaf29c46c2a65f91b16623c5284e93d2369a96b053d352fcae8a52664f496a4e51d032721c68984d1421dcac95a2a60d64e83b9561cc51d2b1762b429d1b29625ca30750478952bc2c94b0c2284122254af4ac4aca32fe4e49490e12c4983690651c58c5194e2b4cb11b1ca4087184acbf25c5697f12720647896a8e13a2d4870bf48c17e9393d28e3f85a9961cc408ab0cb4a45da160971765549391327e2bc0fa579062262485349d3944cc4acaf12e1ec790bb16c2bccb09710685816aa6a32674a792514a4fcaa84b1ca42c9aa362e29c85c48d93a569c656c3f89511628cb7))
(k 9 34 0x4e95b236574af2c650cb58544af28e4845baa62baac8ae95618427225cf31dc32c46c4595b2ba484a796b19629c5584f2bce30cb1c6868558e64a4828949471964352b0e311b36d6f0579b629c828770d622c3990d16e226ad89b2d65646588725634c9492612e46c9496315a36d190cb52c9682446107f13c6985a92e584a292915628e4e94f12629d0b19d2e6314828a725a42cb38f32ee5645c5192564950305f4af12ea386f18a2ec5693d1061cc4081bd2b27a25c4196f17e5b8b32964649f94f13616e9483387296f0ce28a27ead9332ee26ca596f51c37857a562b5130e61452bc5aa3616a125572365744892527a4e49f94f30e30ecb87924257895a1a464b18ad2fc2bc8d8ab31e52c44d190298ce2fc8c96e4b846ca792319c44c8dade464bb38ca19590af25614248c568991ca46451c36c1d4bb2ae2ac4c8bea568987904b46451d4f14515f4ad1b2c6578b98e54fce3057caf2e66cc55921232718b329e4a49728626828a8d9c61fcc794327e494ac9212e653830ea695f2ea2c68c90d2565cc9f92514a5b49e9390f22b4a995938ca3a5a28c828a788f0e32664144e8972e613aa38a385612c19c7b1565785d8e315625c4d8b314e53d810e546c59c8c857ae6948464af18aac8578bb2364cc4096b28e4a4bf87f29e1ac828b31362d8a993d09d51d2d28679859c5697e15a9f8bb0bf21c948b7a465f421d4f20a2d6d586db1e2acaf88f2fe28c4b4f309496e57c958915cc53a1616a1ca5353d2fa56418344c9588e4f411e2ec3b8664ad7315925c4d4bf15b1cc9689ea0a2669284148f48caf0c52cc4e451c9187b23c958e529c4d45bd4d25a4fcac97d2a65582c222c6f29a264ae97327a29ea29a72b248c968a72fc3b88711e3cc5d94712e85828d452de53c918ab204534a28e51e6464599572a644c958c527e8da069393b))))),
(br 105
(br 137
(br 129
(k 6 16 0x4c97652cc38a3ae62ac5999e25e5f897aae19e1c6a38ee0b551d1920a1471392d49d0cf5742bd6127a87843c7d10e60c4e86d947264558579c625e30a6e27651cc395b0ee1ec558e322c25e4c8af25c4bd25)
(k 9 34 0x1c44d92b04399e1bd3f0f63bc21c950a322c33cab1372ae5982f89b27c2cc5a8ab1763985d83e9b65649b93f0be3dc2ed3b0ba1c42d65f90f20a18c3f8e628e4381cd5712a46c9a90f26422c7b84c96a61c928ef48c0e65a87b1324949b09f42c28eb586710e2d4299371371cc5d91b24a678b589e93317e8784f899a76a385da4a22c8585f9eeb983dc671365584d9462ae27c3dcac8a30564ac9a9051f433d0f2cc771251662fc970ef2aa4fcab86f21e41492a5e0a6aa28794715f4fca58bb2b2494b710f2943bc21c5a8613dc9f94708755c1641e8a616a718598db15627c7709f1665283dd3b25c9e85189b5cc21eaf8991331dc9e8811c627c4b96e3360f6b790b1562dcbb10f12a4fc6290b1ca4ac7193d0f727cb58b51cc4cc87840a8e38c9f84fa161ee9d89718a3953705a9ee4cca384ecf726c4b93f1b62ad4304a93221643cb524a2aca193b1363bd2f2840bab095b2ce5449e94d18a554828a52b25143da72b989fabe64c4ed5d0972ac959230db55c07d16ab990514a3953932a5e4a28a3a4a9787193d28425d8123612316a0c89c97e2945b93b4dc33c0e333c8ca5eb38bf2ae4ac729810ee0e32a29c8e54dc9e8e610d16a2ac729792364952f0b533c272928952561f45a8e612ac085606a1dca395f32a2349e86d9232fcef071aba564918a51ca5849583e97e1bc7793d2ae2842649b88717333c7196a51c2644192e1e86d87b25e2ac4bc6f12f2fc508b72ec26e5454d1374d45f839a464bc4dd3b05ab02ab83993a0e69e99309d51c5da1e5784ccf70b52fc4ad3f0b75742465a922272578a397627228e9b8911361450f05296e2d47320a10e4ac879332325ac91a7615f4dc5749990543c859472fa52c1e4b727c38c2ecb721648c5789f49443d1b0912accb))
(br 87
(k 9 28 0x53867a3281879a5e40ca72e24d4378489c68d871b0225e46cb38f328a92858d035bc9c8a285f9c6828538bf36c46d37097a362366d8e320a4d4489320a710e818831ca2749c8ab09228c3d8672d436c5cd2f26e4e50d0818bf1b61f52f11b5bc9691912f2d482a561034653d15d24a64d1b18a53c8c9632a2b9905276604b786f13e4d47293716a94838c67a06495471470e313e2744887b12e55c3b8de5d8cb12b1764e4c092d28e32c828cf2dc434ad91b09b8a70ee56c3d96119646c558e5545030c54645b93d0f351c5d9292764b5230f32722ec9b94720a2ac95a660f325254c929332462be9da3651c8283cc3eb025bc5d88728e1e44f03eaae8c8959320ce5a89589da469c88da6e7782fc254c50f225640cb50e215d2347d14526414ead99e3986586585d29c388aea1a2441cc4908caba604959032525a85a93226a6787a2762b69793d4e440d470949190f49e95928e2dc3b89b25a4ad330552ec19c2fc244b55741cd4f0de32c5b8ae99e12a248778a72644653309b2ed1b05fa8e0db40c8c9575449486f0be3bc9d91b19e20c4d8a32662063d8bb2750f)
(br 77
(k 9 26 0x24c81881a0a2a68c88d90e51c4b9532b25f96713e4a440c62a5e51c9c89721a2ec4a49d9474942688b3cc46ccf13719e3b8554ef1e636c4f90528ec083bc7728e2ac3f93713e99854d372b259ca393f11940d2d12d27640d2b0798a32aa4e45d8e55444f93d20a2045590d0b61dc9d98728e4cc948e348c46c5d94221a6582b2ae899a1a6044cd051765bc378ab32c2d49f1b617929ea696d2e25649095524a4e45da5a2326785d9424d4434ae9712963bcb78ab26a2d4565632725545d9471874ac2ed214ec52c3e9591225d49f93928a4d46281c493494908cf1324652f2467b88c9470cf16a21c9592303d96a4e8a513724c418bb0a54352d12346c828b5a520bda5ac08bb18a798bb89f57451d350b514e2644e853a369783b886a5a9c848c4f92d1dc4345b27a51c778b313a33c9b89e98d4a41dd5d07726e8d81ec610e633d190b526e0e62d4a71ee1c44e88124c24c53a5e0ba29422c9526a2d4bb4ec1e67b853853926102378c22465f83089512413c7b13b2ec13c8c9ab1221dc9f12308b14e79a8a21a9c8538e646ccb07f09f434778b31760aaa285a93a1669785d9023028d85a8e616a4c9422a229c29d4d0f61bc544a69230de4f840a0a5bc5349692f2f2a39710674ec1cc9909f2cc51cb513721c5d89d40d0f)
(br 72
(br 101
(k 7 22 0x21a0a724a859332424dc87886a327b94f09346c9e812d0b12d4dc3e87b8de4848c94f04943c45814e4a9e63997e1372165f8f621e0f729d0d1764841cd1b2324f4810512767185c4bf0c64f471a460c29ba16294a69351261cc7b92d0c62cc4088693f4ac205211164f43cd1921c57cb795926a2cc9083d0e60e68595613557438d0b27c0de4093f1c6818a98e310f4dc9196b2964e4bc92527e2fd47)
(k 9 31 0x19e21e2c61dc2754f33c9e88713e2ac2fc3ba161762fd470bf494216679c621e52a5a10f1dd230b54ac42d3f14f06109a32e3b8e321a9693510b494528a786a29cbf9731567b83d82ec7b26a7b89714e2ac5308d89c8fa39453a5a4cc4584599e0b62e92b3cc97854d1b232778908e34140cf27c730d62161742588d0ae3086f0611fc58c630f60cf29c8310f20a2d887016a26a5a5388585616a4f88710216c8b07725c3dcab0e50b6414b319c17421e36cb512a57438c770673bc97886a722948294e26e19e3b93e0732cc1dc6128e1bc5a8f62722983d90e0cf16cab03394e414398ab3dc254970ef26610e5990b2561ee719761061dcf34ec4b4c089ca0a5741e87328a4945589714e2cc20d0b1054ec9902a97e0f72725a93a139264ef0fe2762b83b9760ee4085f93e1cc5585f80a9321742a88d29a554a289f0c62ace30f71370bf3dc9991b5349d93d0f74ac2d4e30c61fc2ec771562f82390e25c4eca510f3945340ba5f9321ec438970c62ac6b0858c2338174435392d44c8338e625c438879ca2aca708c90b38c8784d2662ac9d8671028289285514e414514e526622c9d8673cc9307d05f8f346c2fd194fc10e5fa5e464929450fe5441a88d0cf3949e95914a4d4b18ba4e48289929c33c33d2527c2fca7a420ba29cb32163cc4b88713e6dc2347309611aac8a51261bc485511b69793d0ee204968992323384990b48c13246c5aa5e9589a899246654c395d27653c95893102132204b316f2d50f0e32ac43c968a8a364944c8e32422a28ca6e14e43c8290b25e48c9092b12ea382e90f2ec22c8794f1322d45d8871264dc4f8f68183955d24a24c538ef20a294a3))
(k 9 31 0x5ac1784382f4ec8d85b8824a47986b07984108b0bc4694e46c1ec8707927c51c9708d2ec434654732d40fa958e211b18425c792dc4ac2d4f726e05b4ad0f0e22b89795d24a16a5b9234e41e4812844a40ae8788125a50a7a0de2dc1d0a114c21a4a44f92328425d1b26e7184acf748429c5b8a99ee8c8ac86f2162d49291b2fc4e453a0a0bb3bc2d41fc8d9192164bc5d2fc3bc62a7618a8784f8bf14e4ac918ae1de38d0510e04115c628ce27426e0e67b85712e21c2a8e5272414bf08729e87871a76284998e21de5192607912f1f46296b2b24d421c538c61bd5124a22c5a8b317617e0ec5989713e4ad0b12f4f42fd0527624a4e879aa620471829ea897e2044e8972164f40e6439c617e8293b1c44dca10a751c3da063cd5f4ac9c93f2865ad0f23256496840a8e48492814ea79e69b87baa614743d3b10f15c43c7b03c94e85852c42d2b2dc9c93b2d40ae8792615f2dc4ac8b12654c5f13727e14b53d2b06f51c57c830ae4f48715d21a5bc2b95328e24c8c94b27291895a3629e272464b738c56485a06216574919371e643c1848d093604a590323615f3cc730798f21cc4f14f254bf07ba9e28a43c92a164cc8d8e32065d88c8958bf24222c9293328e52c0f5372064642fd7f1e41e4551764f89f86f28ccb)))))
(br 101
(br 87
(br 123
(k 9 28 0x43ca7aa618c948b70ee2ba45854a1e26d1b06f2ec5bd3b11951c2565490629e1c6ae9e616e8287989a94e868aa94629e47d3910f21a54c9b93b256c3854cb714a8987989daba26c4196308f1f43cca710f5e42a4b710d2ec7b0ae8db54c294a79e629e41846a3629e0f820a418a11b63cc8d2dc36c7991e7042566d89523ed58459361e622c7714e32a36c4b146398aa97d1e64e49692b30e2de829590a7464bc8afa2629e5d8aaa6e51c8713921e53ca39131e628c4189133c2ae9a94d2521ec629452b24e48995621e4a48d87994a44c9c83794d414464958b215286895aea51436c1f4f31d44ec36d1b232278228791524a48684933c5643c8a90a9254ba85f4b44886d9191c64ac12c6792b1cc36cf30f438cba92d25246486945226a385b9531c651c899192522942a50d1815d44e545145245630a6a562c68997504b4849491f2323cc4894511b4b42a5052ac1749b90f2ba134948792b2152528210512449c8398aa164828a128abea662724cc4e4548a39e6147244af8ea89839906156158a715713c969350b0a6a1fcc698f2e22945b8db46c28e2995b1062369d9765144cc8da521b6a78b792926a13c5da0a1761ec5b8f327228d1f14726a5fa4a21e33c4a88715611e13c5090f2422543c85d29a5f55512226a9595916e51cb5)
(k 9 32 0x12308710307d2acaf94d26a254aa97e206a38819232d42d52b0e626a9ea3e4ec484db13714654ca38a938cd49351764f43f89511e8f8c3a061cc3d8b51370e3574929b6246b38392568988989ea069988f8b50f30f332a1bc92a3e1cc5d9b70fe0ae51cdb44c48d331135149d93555c2a6819672424cc958e32be27c9d9572c236ca293753c2fc799454a438c2466d8872e24fca986daae488832524ac999772762ed1b0439c623c3e92929e46c458db0f62d49589ba7213cb702fd2323251d371460ec9e87b2664a49588f1e61b69f8732765382dc54c5448d11e7198708b0e64384f8de29e81881933226495671034dd1f11f29ca2810e7189f1465f4378a729e5449ba3e2fc8188f2de4cd470bf4e5050ae97e3cd0d13723640c2364888ca064e4439c62369684ccb79392454f08b2722b8998e31525dc5b89b11629cab92d29e49453d1b1cc40c4cc8d8c50e24d4e30ae1cd2104d9c640c9f0818aea26718c50be1c4999570e64f4a789516e29c4651b47c51c89a0a10351c4d89528a1c69988b15655c5b93b0ee4188da5222626ea3a1a2ec53c9c8928a3a3e828bb11966cb993f12523e8989fa5240cf333c4f49484d96e11f2540e617916464158b52ba14e4d89133c33c33d3728e1e839b2623c9c8998a39b628e9d8b73060564588caa21362849f93b0ee22c7314723c51cbf2ae28a9e91f44c4e46d94708f1cca305b8e6418458950a936c9f1394ac23cab854a5251ca790d48c04114d22ca914e4f52903b27644cad97327e564ca8734341d42a9550b74a4528492b2ae8549224e407a538790fa1163b8b723cf308f0390f62b8c1afa072238671452465389b8de0724f8a292258c6792b40c12953d7322620c9191b0f325a4f4aca6640c959672ed0f))
(br 93
(br 77
(k 8 27 0x14b46ccf53cf726a1dc8b33c4f87996e8786710b21ca9899a8e2a629e85a421222dd230678f722d0d08b2fc1dd6b20a1ee4ec79a4a1ee1ee458460c224a7bb0607717e8591b16e0de99a5610d3dc5b82b0be54c9d8730ae21c4796a24a4cc2b88713e2dc45a2638c23ca3a0626646c958a61232d4679290a1a5648c94a1e25651d631c609129a60cb50da20d1b05096a51d2114714c51c2451b4941dc9588112a27c8c9293061224592504654c67a7628e29e8795a11679845a0a7382d48d9874ac8585a8e621eb58a51421c4ae8398da27c9985a92223c409050f72369291314f3cc931670de23622cf70e6204719452d627c479191e644c8290316e33d6d)
(k 9 30 0x13504917e33c4fa4a206204598831e6216a38458a992526a8d9432d64ec908f3256464e708b23c23e4592b21633c9f043a1640c8c8531cea788584ec7b1ce24c798cf10e2cc59cad23e56d2508323ca99193dc23c4348b43c9125205549417c911cc23e1cc8b0942a640c1232fce31541548108b1fc1ad0f07b9029a84390f1342049f0408aa67892a1a1ee479221c45087307321e12a8a0e622c29092892ac63dc598770e6654ae88f0be11e28e204494f711e3b8b31d41bc2a88732a5e4a894d2ba0daa78cf5f41d445a1e0e7174ca85f2ba535450b206a269221c4087154912341dca916e094508488468aa498c20a295507546ce724a44c8692240c8588d8378ee20c5489f33c1cca388e03b8ea47c8d9224785704a23e5b8674cc10f39c22c8f1334341dd1b2442b86710e27c5b82e9ee2665682925224c9513313e8297d42d1b07714c959772ae56c58d6f0220ac8c8a9a8e4cc46d03099a368782fd0b48c43c6b0f74341fc1dcbf077124e70771cc9107f2160e65f94f14f48c2b8258f726615c8f2322dc81848846c7b8e721e20c90922be85f8830ac9690d0a6464cf2541ee8786f24619c5b87f26639c2b88f23e4984ec9109154c3388b2661fc4ace70cf1ce0b42e9520911cc4397e2a6a78438d647c3dc8f2462dc5f04a9eeb08654e71ee718879462849496a1292364f4b08730e28585b9c65142348b0ee4342b8488459064ec51cae85154f42c1487506f18442c4f0834ec8704090e2449d90d2165a841a1e1167984697e1062349307708122cb30871263888792a7b842d0f4cc5084cc2dd1f46446ce325651c0de40a461751c66951926a9d84eca3959246266d2a3223e7985d0924d5210772d40de99a0a1222cc178b543c514bf1454941045f90f232869ce2be0de20d1f0ae53c3188f9e62fca287b1264a4869132162985147188724a7394706f43c47d1310f42c5f89321a15c9f07740ca5))
(br 81
(br 137
(k 7 26 0x57c27d5f15640d25232998a51662b4919370da4f4298928cf1ee8f88d8ee4d49112322c0fa6788f43c3f8870272119eeb69452061c63149999e10e9287707743d5d0cf1224ec0d52510e5ac4693513527c390f72843dcb514d21e21d2b)
(k 9 32 0x1fc4e56d152414949210835fc3391915a1192b12b4fc42c4fcaa8ad2fe7b94e1ee1ce5493920a10e678ad29629d470732565749a84b0c50eca393304615c418539160ea1cc8283b8fa14e1188b296276ae9350aa408b89b68783067b8e70e62a42306db069c88796a47843c8d92910e0acc194b0ce20c5692539c9c88f48c33c338710aa2d43b88713723c569251c620c4f1351364ac8c93919e21a879475d48d93727a4ac7190b12b4d44ac9ea3e06726c4785f1cc494399ee24aa58b1a723a820a9a6e429c7389c9ee2c69288f19e1ee8f93d10b38c256b193d24a0885749283a26dc507b86aca80d5635344d40503aa1e158595540351ceae9352963a873a4a3c89a92321ea289a92615f09b39d9d5f424a28e48c6d8e71d4b990d27219e87b3a4f429d191250e4495450b24684940ac7d07a9690d23222c5494526a2e85395a0928cf46c919392a623c4f82046d88f26caf9952d64dd0f0be51c750a390f1d50b07547c2667ba561ee498738cf1471d49591f1ee9a88d95ac0839d3314d38c8588793e21c1168d99e19e23cf711b1ee39d251734d449499867a363dd790615ac5bca5a324e45524457442ca710e48426d3315646c92892a3e19e5687316a8180f718417a1e26cc39052f21bc8f147122858999c61229287ba3e2162ba8793e09ca4a244f721c3dc9cada07a26e85ad609e5a88d8ac91b1634ec9ea662364399b31a2b2bf8ae8fa51c928929514349c88f84f4144ec22d1f2725648692327a4856d08d91f13e48c9ea6626d2d11920a4cd6b16a04f1224789e9162668d8caa1a4d44356b04f2d4a29051368781843f11e21c5694b27227c3e96b20a1c9ce13e42c43a561361ccbb88740ca511b16d2567b90f09e40ca1))
(br 90
(br 137
(k 7 19 0x15d2fc36ce32961c68d90311e4ec5588784792214ccf03f90f36c1fccf11e40c558e621e958a69221229d96d51ca98ab0ab57c508a693b17e33c558fa19e6295d05609b43cb70b72942dc99a567b84788b12b19c928cf2ba1ee48848abe1cc9c8bf21c12b4fcaf8cf3dc2c8750f723c11e3f89325626c6d97e2ba5b8e342c38c478b70c5554679472fe43d1f)
(br 77
(k 8 26 0x2565f89fa4a8694f2fe4a4f72aa5744ac2454d2528d823c631d45b816e858c24ec5595d20c39c9b90b38c216434379ee5741596f2964ec2448f0ea38d330869ee6d8b194f28e45827e14294a1615c6d9872ba4b4479ee2dca59370ab5547189e26e256738e607f2664ad0b1b64dd2112913729ea38a79061b64895d11613c9f9331565643996b2768c8489331c653c4194748c9c846cdca36b8a9a5fc5c495b2a2362e88daa2276968a512b36c6fd6b2b24d4a39a507f0c65445293548c42c48d1b2c22949a84562c46d37030afa1e4d289984a9b60f87307b34a1f52326a0f229a3090604d12cc088b0e6c58a54a43dc5393711e18c3988b1d436ca107b21a25613c508baae25549c96e23c5c4912362165388d90d1b651c9b8a13dc21aeb9232529d84ad0d28646c59d291cecaab60a39ee2dd0d26e1cc9991b14e4ec47a328784381187339d5312317e29d03)
(k 9 26 0x16343c3b90b07723c499210b611611643c3096e0de43c930ea1c6479ee0ee38c7308b1ee58ca18a724246ca985324638c8fa6e14b16e9590e1214ac4354708b284298a391e2dc4994f39c6953908f23e81818418c791b64987510e4e44ad032fc21c21ea784b0a658c4393f1061049994f1dc9f93510f2fc8185323e23e439370f28d881aa68590d2564640ac419c617c43c5f92629a43c3987f0bf4fc38c750c6204999b60a743c959192a622c438e34ec5584b5030a68db20647ca717d4dc58d3546c9c85f85fa3687843d4d2b262c9ba3214ea387b07754c2385f8fe20c40c5dd1b14f4dcab85f26a20c8c94723c40c8d96f2ae51c9b91921c5599e2461cc9695326e494908e328e4cc8f8bf0bf0734ccb197f15123e23e22cbf54c2a65f99e2a2918b38730be33c8f9572be4fce313f23e21c47a768d94f39c43c1f8999024641dc5f23e06a1f47f10b06e1343184990b1b63b90d0b61d4238869371fc8c94e17d1dca6a961431fc3a8a72fc11c490378408fe538bf0611d41fd4b05a1243d03ba663d84990633c20c5390e1261242fc6d91f52c46ccf1ce4849b895a7621c8b043a3e5649284f2164fcaf9730554646795610b20cb793728e0642792d1c628e9091f10e0f45593b21a4648f10d1b643caf90b09633c793dc91)))
(br 137
(k 8 18 0x24cf71334ec3190515614a5b8488fe11e79887ad62728f93d09514708b1227b91b4943886d2fc22c23c4518a268a38b688b0bf0e43d9e65ac4a90323623e9987b895244584ae93b20a40c8f8c543c7d0251224dc408712361e406723c454942287907a54c9b9613dc8d82518a3e881a0a122878b193d16e1149533c43c43c4a9221e4a990327e22c5156d1252da5f96b09a4d8314f74ac43c14c5f8e316e1dc7d07f1b44989b08b40c2e84589a19e4f4c50a50da1bc9108b4949f)
(br 77
(k 9 25 0x19e1b86712d42c1ec77126252739391370914cc528bf2161dcb392b3cc434458e709343d4713349408b2541e44aace2044ec9498a24c4a53d12d5644ad3520a878d09351ce49418c9146c6d94e1711e64a50f1292fc9b8db15654c92879a669187389594f1261ed0f2664948309b9672b24ec9a93d28e33285a1e5b492891048a666791b1ce47823c9b826a328786299e4844cd2520a2669192d27c0f62792b10f39c2992125a21e8d92552c46ce307900f9063e819c611741e42686f0bc0c27982f2042fc538a62161068d9192e2414968da0da22c3e85587f3cc771254e4f325a4848c89327e2169490526a21e6d8538de2aa558b8a3620a73853a763069c89617ea38294f317e4144147d2764b48696f0db4e41bc9aa1e3d88291b5b451c559552765b4b79391164349497114a46c9aa5618a4d460d2533c46c9a93b11e33c2f94d2561845390f2324885848d94d4cc3984b54d5e482882a6a2fc36c8b03e236a78a390621a2869b9350e62b8d29610fa5b4a69354a424cab254f709693e2fc9590b10f23c4ad3f24238c8d95315649503)
(br 57
(k 8 24 0x46a1e4fc9c85f0ce1ee0ce458fa074124950f61c41bc9300a4614cc2d86f0fa4787983e8ce5f84585e11a1243883e8724185f48f1265ac8d903133106458bf5e419e1745f83785329d0f4d51f27a26a7b93b19536c8690b1e616c418b30f62085390b2664f46d06107416c491564a85f1264889491f1ce2fc488528878711260746108242d7127a12229848a8a1bc1e4388510c24188fa72216ba93514e55436aba26646c244b88533dc5594527e40c128c50da1fcaa8a719e9284d)
(k 9 34 0x8d88d86719e4784f0ee1ec2d94d1e639c3185d5f40896353c2987d0f7434951c62ac4f8810e70409169aad612a368a791a24c1ac216ba91b15943c9ea7616c9b822c35076104b18478ee1e43884782f11446d2b08b08b19cb708113d1bc8309d91679a9e0e753c5305b8f758c51c9993f23e4b4a99212723dc9b8a2a3638c514f30ee6354f0f23e85b94f0f710b1bc4591e14c4dce727a38c37048c6710623e3ccb70d64587b2a642c22c43ce71b642c8d27a06e3b899966116488931c6b58968879ee5d49e85323e48c8c9212fa2528d8791225f811e7986f0f654c9092b23e38c8d95753cbba060496543783b8f2116bf91f08f4f44883eaf24f94a23611e36c0fa1e48b0ae47c8288f07a1bc178910e224ce72160924f83e96e1225f94a0e227c250790352445d14f1fcaa88d98a1b45f10b14f0fa33a0ee205292321e4378279264f50f0f742c55d1b04644506b2dc2491614c3793d0ee1c4830f307d23c9e87a16624c1848f24411e8797e21e9c88690f0ee4f94a55436aba10f53cae9450f72c61f4a513e2c68181f4a515627c4f14f4b41224789f0b6158930f70911845f07d1e41bc0f4388490720e2308412943dcab1260a4670478fa1c4408933142525f90326e39c9d84cc7b8de0d4911264d4628ab46c1f4798831331bc3c8931142547f09514a33c5b8a62584791b2ba26899853c9316e10b5c48f10b14c5589b8fe33cf720624247c4d452a364e446d3f10b5dc12830a0a48c6d8aba061063688b2fc4fc5b8cf27d250308ba1ac3788d8fa1dc0f46d29a4f46780d8e307e24a8184d4f719e4090d08139c4ed0f12a1a82d0e323ca7))))))))
(br 103
(br 87
(br 113
(k 8 35 0x495ac8b28cae8731561dc4f93712e39cab853a365a99510e12e40c5189f10e20c6716e14e4c8711522342e2ac91b49446d0d15d15d4bc9389292946c2a47123e79814e79947494451252d616a8f92f1b62dc79a7224e2b239d252d66549c8a32424b43c848a324f45b93726c51c51d034d44bc279252764d44388b25a164358488fa2a44bcf32fa2dd550459ce4cc4b44bcdb46c4895513e4dc8191951428a8d97524247c47d252062d6418afa8e4dc2651926a4e8c194f2ae5549089b9272fa21c9a87720625c5b87146c551ca0fa0fa1c41f46b47c8c8a711f4841c84b26e4bc5b89b4141dc3a8550ba1e4379590232d49288d10e0729d91b12e26c998978928ce36c8d8f31465148292289840c799164cc40d272264bc9d95b2362ac2a45588316a1443386b13e2581f44d0e43cc258752761ac5a86f14619c7908311b1f49b0972dcc5)
(k 9 26 0x11916b1168796f2364849f81f49c8ee494c1a6e1e65188da4e1e629894a7a0e620cab9272e65643cd1b242a7809f36c9ca6e314a39832ce4f441a1e358398f32ce739531291ce2fa4e4c095d2d62521cd0f1b625c29d2716e25e53c9d93312e8d9e629e4d42792210f46d370f34849b11b05b9e6a79272424f48c8e526a1bc5a89909b43c9d16d1e65d851c3e8b73cc51a0a21e36d0315604e90622c5589110e12a4c83e86f0ba15c398f619c0ba5da368188788331420d4716e17c53812eb594f2be274bd89924a4cd1b2724fc8281dd1b0b61ec9289d0731f5530734f422c8312551cf30f314e9d814e7991b156b58b728e2744c92516a1bc9aa5209d4649d93d0d60fa8d9391565193747c1228d85f51b3cc36ca307a2363cc970912ac24a4da7209146d270f34a44bc4f94709f4dcaba320e62669b9832ae12a4ca1e0a90e63151b1e69081227986f26a4d93b156484abace41420cbb16a54cf70928874944f87f26c558bb14625c47ce51ec2c84b9060f44e8450f209f28c4b83c9061b65596a11a1c88d92a20620c6d865c7b26c6288712a1fdaf09b0461ec2543a8fa40c929a910e4c84a85596a3145d9054645cc4d8971061fc5a91907b3144a887a0a2ce9d8994cc336998b70ce1ac798a90f31b69288703ca8e2dc36d3716a19c4e43d92f2ac1e85910e3e81c4ab20c08c2541f4f314c20d9718f21c4506d8f316ab993243c5d90360c1b6938b710e51d3d09d01f26c519190ba4144a9450929368d93d24513))
(br 77
(k 9 28 0x1220b69b96b11b53ca19471e643c1c63b88b29e21c2793756c1ca4cc5b30653c85b5e3144a84c8518fa25462a5e2ba948ad892897a162d9434842e646d834342a4a19591ca4841ee8d8fab683dd2513e2ac4c90d11b43c2e84b90f6bc7b0912da1524aa3212943c9787990f2866851b15636ca7236539832724f4a58ab12e2fc216c1a6e59c4dd590530e529d2711b2767b85493226e564b383f2c62dcb594328a49c4f93927e9284952727ea982d8f716e534879332ec4dc99a8e16b43cdb0a9a4a3949d9792ce51c9f93338c1ed4f013c9c959494bab061e42744d2a26642096d13224a4b8a70922a50d10d23654c928929ee51c7193710e53c9e8991dc46c9f94f4844cc2b4a313a1f51913b27e52c908f72a651c8d94f26e4aa5a2521253cc231375b4b78ab2a63bc9f8e324e4d42049129648422c3988f0ea544a994314328cc092d2962969b9270ef26e50c9495b4941de799321caae8a1a1e0c22a50d15a0ba5bcbb135183574f746c3dc93a9e08dada28c539e643c5749115a14629c7513b2eca7a3212512e798a721e58cb58ab1764d43794b414e7)
(br 137
(k 9 22 0xfa1ec599191760ad1c69387988746ca593f21e2ec9ea3e11b47c8784d2c24656b11f2360ce1462d8f64fc3c8f75cc1e68d8e507d15146c6727e43c4b93d15a2ed9905b13a264cc93f0f21fc4b8ee0ce1c69390f11b4ec7b87f2329985a9671764fc9993318d1b29a2369d93f38c8594b24e2e65d8b311b2fc4a82546f17e878ab0e32a616d3d47c27c565833dc1f4771cc2fc4fc9c92f276928db12a1b623c5f96a176998ab02687d13203d23cb547c3b88da5e21c25c9f2b62ac49cbf14b414e30270b2394a3133159494829b912a134ad0994f48c9452441f4b592702a1fc4a8a9176394bc89d05b9461c64b87f11f2eca39271de2fc2163b9220e6b09191ee36cb505aa76438ac822aba07d5cd9507198a3a8ac9472fc2fd6b2c20fa8c89d9ca4f43147290e1cabc8ad16c829455b42640e52d4912662d68294323252c9d89289a94524a2f2be9229f96125c2447d15116a4cc379611ec4bc2454b1320b52449d97713260c39a7e4386d8bb0b521cb99335bc24458d7d16a26454d392c205fac65a9455344955927a464535331393723e899a0a9383e8be93d15a4e85a90e5142749943c2de62c245b710e5a87f3062cc26495072b726290509951447cada4a24a1c87293b4cc1bc4c95a28ac0ace2e22f24cc7d26a634c38acafa0772445196a13a5d83e9022b41ec8727a29a1ca8e0bb27250cac93b33a122a3848b0e28cb38a392e2fa61d81091394ca8c0a9617e464872d4a29055b503)
(br 134
(k 2 1 0x9c90b)
(br 72
(br 86
(k 7 21 0xb619c0d4a7296554ae87f12e2ec254551e643c11c09540c8f1564e8b32365745da660b225a8182d166205250a71cc26829ce312d16f29c99a0623e1683f08e2cc7988fa0a11b29d0f3943cca78e321e73882a721ce4b4419ee17629c2fc8f26e3dc398b31e63b899)
(br 115
(k 7 24 0x2548d88b17d23cac9c64d455871a9e4dc46d2728e5a811e718bf2d49aa3e1568c8399034141f44a9e608b23681a4a23615b46d033942328d9ee1053948308c9592764bca90a940c7b92526a5985a9032642348c89291932e3e92d10317424e929631ee2642f03a232208154778872e271a364d47294623687815d0328e3dc799731de4ec4191f20a43c999191561dcbb)
(br 129
(br 59
(k 6 22 0x205670de47cb59350b314f16a478332c6ab8950822d645845a7e2ce7985d93e26633899aee11e4b8599062fa15c3797e266296ab9b617647d470464bf2745488d28a2cc991670992fd0f0909c646ca7)
(k 9 27 0x20a14e11ea784a8ce20c5d9355f4ab88d8e30a74152f09d1f423c1d0a791f24a5657d1b655c9a8dca5e2fa5d88d9ca14e1f4f314f20ace97e04796a979052a229c7286f17117623c8b14f36c998a795925e92ae62b2968719450e61ac928ba5f87193e0ce5988113a28a4190529611c438ab176b18478b508f38c1b88b08f1f42ec950d63d871a8e15638c3796f2665749a94525e9e8274bf43c4cc29a6754f2d638c358b306f11cac89f5f49695d07b2d45385a8ba1f51905d0b549ca394512e2a4990458972d438ce50ea28e35847a165bc4f8729561ca20851d1f0ce6547d0e346c12e11c3593b2ba55c9694710e2acb523e538a7966133106a7a8a43c29c41a321195ac1b88708225c928a70ea828179534d427450cb52ec22c7294523243c90a7a232514be8db2644d0590ba2b6928990fa03a7293528c29a5649da3247c53d050f21acae8990419572768c96a11e65c970a91715bc5594e236729251974d427a9387d13e2ac5991b2322a6ab9770d61062589714f36c564a714f4ec2f0a2a328783d8412a6b183e92521614e5a96f15643c46c994bc46c15ca78a28390ba418ce1066d95d1762d41cd5302723c2384192e0765382c9325f812e4196a4949a84d26611e274aba324f45983a0b523ca28a72665dc8786b08258c9da8e1f822c46ca72d4409352a6236a28a2a0a20a2b25a8871342fc9c95651c4f84192e1642d42d4e328a4149a93b10e27c559471663585f9e61064c8494b513f2665141bc2e88b5c57d13e204798bea8e16a968db09f4d41f50523c2fc2fd1f2ec47c5dd2528c4d423d1f14f204379331b64ecac9473944144e89915214e72a7a2fa26453a1e1b62e236ca38f25147986721e25c5d8a917e32aac82eafa2cc2cc754645b))
(k 9 23 0x2c612e718832d47b9350bb13b0db3cc5987188f1cc37a360db55c5d8e34cc3dd3511b29e858ee05a9c653c7739408342c798e312f2b238c998992d651c9a8ee3bc55a76928a78728e346c1b61b65989714e42d1b1de18c418a79253cc718991dcbe9476044cca3937414073106ab8a70de4cc4c9672fa2769b8ee174a1a1e26e4f48c88c93a5d44c9552a62ae5a85aa422de5d8ab0b30751322688c8ba28a3e84796a2542d4a70a9a9e21c7b97e8d83b8f713b4dc2d4a70ba50c9ea1629e5ac9d9712a65649f91928e718ac87b91b28a4e490a6e51ca7a4a96829c4c9c64945151928c1e63a86d96a20c3e871a165ac9e83ea8a2a646d252721e6a385fa1e255270b38870bf49c5393742c2749395d1325543793938c1c685937174a38ba8bb16a42d0f12709a2ccab90f26e21c538e31560ee37a3609393a5f88d8ab2ed350bb0bb46c598f327a4d4ef042c8f2ae51c7793525e4dc8796a46c378ab2661e45392e16a1dca98872d44185d0fa2649ba164e44f871a321cc38c9708d9c626a3b933116928998ea125274f314e2365990f16c116a78479c60b342cbf0ee51c5d51908b43c134598ef2ec174f311b2e258c9c9472ba24a798a721e1a85391a09a53c9e8ab06a9a9521710f363cd0a364bca987190220ca39353944f4929471ca3bc9a8a710643c8c9462962ae51c51d6b22c9a88c93d17e2ad2712e3bc266aaa4a2663ccbb13309738c9e94629c4f50f4151f))))
(k 7 24 0xb6584a7a4a3143798f05b46c4955710b4d454d450f351c4a885a0a4e45848c8bf43c46cef0a725a494e51373dca1843ca92165988c96a08b42c7997611e2742744785a97628c830a329c394e30419762646f0b535e3585184089916a478390de1ac264a716c20c7196128a2a4c594325c29c3791605b5f49697e0de3949aa3616615a5391f17e87a0620a4648791b1322d4e7))))))
(br 95
(br 150
(k 9 26 0x21a46c8590f10b10b36c918458b61161d4e715f1ee3e86d94e43c3950310e0751dc6d8e72aa42ca289d0fa718ad24411b04b83a1fc771163a8e70739c6478738ba0ba5c50310621c9108a18cb50871c61ce8688f94f46c5450f1ca2be46cf70e529c514b18a742c09d464e324643c8d83d97604425c7f05b23c36d031ce2364884dc7520616c3e88221cb529438c23647ce50f62066d83e8ea7191928e1c646d371271ce3990f13a5a87391e25639c40d1b24247d4f0db07446cf710307738ca78e728a2cc7293e2f261c49d6b29e51c8c90f1064848f8b303987e47d031ee4a87190e488b75345ac1d4a6895274918a90ee1147295610d21eca92b28e46c918552726d4a68870b1a8a4fca984dd0b0a9a068fab214ab887b97146d2510d1711848d94510e5d8a292a0773dca70831565649083aa4a7288d84f9762ac569630f22a4a689508a122539ce554f3043c7d23254c8d90b27447cbb1ce21e918e50bb1ca46c4e8ad24654c910a51bcaa94d12a22c1745296a24a559260db2cc3d88b0b6494a993712639c2e88590d2e24e4a891921e40c8f88f08b3dcb52aa2a41d45f1561f4a284512a4c8918f71e64942ed1b0f343c3dc990f329c39d030ab13a22d3d0a39e654ca68992d614a54a161034f44c8a724a51cdb11b0f703aa365d9ce36c8191910e43cb50451ee2d49e80e9ca27a8184ea161c42567b97649936095b2a8d9630e349cbc9710933dc528ada4a1c6ac93907baa65450d16b2b69187b8a8a06bf8818919c63b89b8ada4e3dcab1034fc728939392324fc95a7a0e349c434f71ca494aa95b2425ac9ba8e0e524c7b8ab2468f855d2323e2945a94721a46c5d88314e21c49a1e2f22b2a78a98a747c9288fa7e23e2a27ba4621e4fc9909914e494aaa8e2069e8a894748454ce53ccaf)
(br 192
(br 115
(k 8 28 0xbb1352444398d2ed4f14f1f47987f2ba29d0d08a56c4acc526e5542a8459ca26e1292a45acc51764d8e308b26e57cb78c530e23c8690e2ae6547b9555451b0e31ee4c89a8f74843cc7282e9764a51f28e2d63cc4c89b2063950504d8f72ec8f95f08b4a49390528e2643ea4a0e34346295f24247c494f712546c40d050fe51c5394a25238cb793932a494c395f1ee10d38d271565ac3cc8f2b62069b8992aa135132aa894aa228a799711760e695895b5649c23c4caa68d82be45a3623cae8991e640c9b8e52aaa68478ce90338d2128e2568295e12948c9395b28e2649091f1ee23cb5)
(br 129
(k 7 23 0x12b14d46d2720a23c54d6b38ca194b0859c6b388da4627249c43905246b689a94e24e26a8298729e48d5748ca79951525b4528a70e346cc38b524e4944389aa424146294d23e42c38d394dc59c85a1e1c62c68590f2465c48fab62162ba48c9b95729a274ba89747c7290f24a2ecf3)
(br 143
(k 8 22 0x9c8398ca95e4955d44c9498716b1634955724a4dca98ab89313748d5d14b51c55c87055916244a59255e42aea3b0e8989a8af20a2747d16e71871a9e1ee2652b092a0a5743592b2d62eca794d252798a795f2a65f41f44d4958bb2bcba8e50e52446282bd55494f71252dc438799c68d8919470f34a50f15b1e61e648454d5d296b89230f743c53d512da4e49594a0874a45494d31e11b2bd2b0735dc4f82eabe1bc5b93510548c4594e04c9ee55c9c9470fa116b594b2b643c438b744cb508d8b758c9c94714e4aca78a520a5ac878b349c2448d8b516e2b416eb1a4e3cc3cc4994a23649c1e83f33a4b85aa561fc53cbb21e29d0b)
(k 9 30 0x4a55707d2462642f28987292656ca69952424d432a49a564a42ac49a361527985aa1eab84994e2a614a49aba28e152aba9e14a24649a0a7b85a88984f9ee498ab2b62d6494f314b51c628899524a42468d94a0a538ce50934142a47ba1e9b829cb749c14f54c528630ea494af84a89148c82891a1e24a558f33dcb59272ec2269b853d3724c46ce31e648492887a46314a99270bca4e4ac5392129e4949ba8e23643d2936c0ee245132522943d90521e2a42a4970498f65d8498a73ccef0f714d2eca38f32d62d45b92b14e38c3d8a58da43c4c8ab42c15617b53c9d1767b86b0da54c3d8731b64d87192724a544a792b20a19c3f94712e43c5a8719764389b853c57595544b896304ca6e8d887ab626e948a724e24e5d9b609943d771671066844b8a794e0d4c3939226798a79294ac46cc512912936c71a8e24e38d531134840c64d8bb2a61bc459374142943e87307614c3793516a57c3595325622c418bb24e438b18db2aa544948bb2361ec958f32ac46c9c8db21a49c36d47494a896f29e4951b12225c5493529a3949c88b0de4dca38630770a52f28da1e48424c46cf344c46c7995d2ec48d7715d49c1cd2b15f65444d0d0bb08f53c718909e6a984595f1323945d9872722442aa9ba4a24a869770e527293892a0a4acab3dc48c6d87b24a3dc628a52564d4b19470879b64846320a0c6244ad9c621a5a8918a38e312e6da261511ec4c87f28e4146b0af9e65349a91316a51c7b96321e49c3e90623643446d2321c29a8d90d0994a48b11b1e65dc8791326a2baa68db28e27414c9724c14c799511ee534ad90f2565d87995713525238ca69392644d5131574ac5d891a4e55862893a361327b8e32724142ad3711b53c51d2921a2ed533bcaf))))
(br 206
(br 87
(br 121
(k 8 27 0x15d44c9190d2066549487b829d1b53c9f94706d4352514f206a889f90d4e446c6d814c41494388290a21f4750a711b495750819252da634cc90d1142088f0722ecd294a10f2063e91f17625c9c9250ea0e421c2b8e329c1f48f0dca88a52323dc918592062ec39a8a6b44b8cc8ea06a5380ec451b45145121a14aba9390a512c3d0869321ee8d9032ea294ca92a11e38c5d87315624c53d234141b65487b90f20a434450ea07b88abb8e62ec10314c3b8a50d5391056641447112e21aab8950b25b41c93a2b608a8996125655c9f92920a664a890f3942260a68d90321a2ac4787b1232b23ea4a0fa4a89290e1641b46d93248892913236544729952462aeae89548429440c990a52443989520a48440d2517614f4144bd450712945383907a244a90a739579)
(k 9 41 0x46d5724663d5d12a2442f85913a15c24654cab0914dd1b2fa5c4529590c60712ac932524348c9051552b24d846d375e4f712e232bb8ae9371365448fb0e176a38ab87b5ac44d3f10e1292ec7b9ce1eea785eca39132465bc4b9de1ce7b9394ac5a8a709c95d3dcb58e728e25c2c9292642262ed2343c48c778e50ee47c878ce16a9785d88b1564ac8c90527e46c3e8b524a8180fe3aa3654c3195b12f32a16a51c4595d55c60caa9472d69b89115256cc79392e2898a395f25e5d85d93f236928575372ac24687a525dc46ca707112948c48d4739c5c455a4224646c8791346423c879132425c45596b12e5dc538b52364942ec7140cdb0930752361ac389631325449c9212b24a45daba29c86889a3e46458c5da06206ba82c8752742ac818a74147289592312911e8d95b17651ca990d08d29d4f08d8db13c48d3912625ca389796b28e5480d08f23621c4b8931561184b88d1043783893206d1525591b0ee4149114725e4dc8f84539423c2091b24639c1282110e25c14c711225d82d94e9285d8751ca0e28290d04f40c8d8a90fa29c4883689916440c739231ca3dca891e4588d89c854a4a48c229471ca4ac899191c4a512f1ce20c498ad91e48c164ef2361321582c8f2394244352d4e3))
(br 115
(k 7 16 0x13721a2ac4c8ef1ee54caf85da524fc4d45287997621c4bc9b0db17616eafaa211694a361c629c8185d8e55445b87148412271a0a0a53dc5a9031f448c6d92526e1f4434f751c14e574911762d43dd4f1253949c92347c0faae94506f2ec818a7132544368ad14f1d519)
(k 9 28 0x979763942b4f711e1c44a8b714e25c4c87d0992d446c4bcbb1ca29c5a94a1ee00d477244f7494245370914fcae89914e2360ee8996a2ba24ce511b2a42266d92e0a286a7195116a2549a9370773dc55a1a23614f1dc868ab16616c9b89912e2547b3bc2445c475132126828a743c2c67181ec773bc8d83aaa24fca78499ee1144146f21e1c65394a0e512e3b89d176798b78e314724c24cf711b2cc264ab0489c6ae8c99e61c628e7b89f21e548faab8ad8a91de3cc7287987d24c1dc8692b2460f4249511ca1bca79c61ca53a520413cc5387111e1bc6d8e32262643e8b542c53c5388b16a4944b90e01dd233dc9492f2a617d554a9a6a51c9b87194726e56d054943dc8289f246a785645da2646cf30bb08b2743cd1b5ac2442ba458913dc5b845a6e4a4e512527e5449c95928e53c979292324149592e1224a49194e0bb2a446c5394a8589900fd5f1323dc5b86338cb50a712209129cf343c4944a41cc52a6e53c9789f2725492b28e48c4150f12524c4959512b4d453c8b0a52b24e4494ab3164aca38932da5442956b0a9264e311b0f744ca393921e5a81fd3f23629d0b1f42a43b879a364dc2ed050fe464554af92325627ca39372a24fd0b0972643e8aaa1e12226485916122538b521d1f12505d87d494728950de2dc3892b20a7b90f16a29c398990f3114288db26c3cc9d2c66bcbd96b2365c4bc94328a2ba9793f04f5d46d96f2ae9286f116394898122558899b69295d1252ec1f44bd2512e27c8711327e4584595a2c64ac56a167185c4e3216254ba95d2b64c83cc9123e5384b8bb26c4dc4d55712e29c36ce51e610e4caa2246264ae8e515229c8591f43c075264e32d503)))
(br 220
(br 115
(k 9 32 0xa68931328d852a4e2ccd28f311e2ac9488d936236918c515f21c122a8aaa12aa289185da529285da72026c9109b534aa96a8d8ab28ab785a85bc9114ea6a421168c895a7e4dc1762de0ba29c468ad5449f86d2442ec8734a4dd1b27253c6292728a46492a5e17616a2649140c2365a92725e57c528912d672845a7a2562ec949232c6554b593714e48492a8e2563dd050b593621c2d49506d24449c3d12629e2945451b2ec4643389e21ac385aaba2ac51c46cb523c5745588b12626c4ad452643143dd1b4847289e8e51064ac4d94e2421e4a3a4a14e8289193f25e4ac1e8a78e67983dc77a1a2ec4acf30e258cb59230e34853905d2565ac4855329e49c9c93d14a08b514d296f176265231ca1325a92540caf06f18a20caf84b16e2942d4bb27a2cc5394f1e64dc9c92525251c9190547c28e244ca98726e1549f9212c6464828579ee554559c62cc40cf30f31b64847b94a24a2ac8198a0e636c9b0710b51e5290c247c7d)
(br 129
(k 8 25 0x29c4bd6b18a53c908b524a46499126274b394f12e25e5a8e528a29c4bd250931762e655aae50c4bc49a6e2d64ac5384bafa9f89c94512f494628e52ce29ca193736c25e2d4911372565793f0ea60c6285a9264951b0b517612e1dd6b0e629d1938c2a28993612f2450f04eaa227aa7a4609d21e47c918972446295d14e4945a8871564ad0b06d9c621e859511ca0fc5d91f20a528529250772bc26d0b0774f4ae89189121c4bd2b09d25cb695718a5342a2a294e2364f4e517679853d6324a20c5290b15a5fc9c96b21e28a9e852a4647c6289b10e4ac4f9050db39527)
(br 143
(k 8 24 0xae8e52bc488488af51d6746cc18792d45b8871567189505da325287f09794d38c8d89526e21c528ab61c3dcb305d95534e59c9faa65dcb588713e51c2d52f246a7803a2bcb509621ce318a4c88d94749428e719b70e31bc5d8b714a2cc439130e3494d2a0a29c2a25347b95329e4fc5b89d1768d88d88d95e92892a262428c9e62322aaae84f14a1b448857a0a0e6928790c21c65a8b31f451c7b9292de2ec3e88b25648d0f0c5871ad6898a71764ac488b529e4bcafa7216e4949e93921e5ac5294749c28e28e9385aa267192520a1221e92f18a2545587f0972945d90f07e48d0b)
(br 87
(k 9 28 0x1b629c44d5515d1321ecc589b2367b889a722269e86da56272a387b92e1c69f848d7728e5ac4ba1e27224aae91321e4fcc392b13f5ac44d473cc2527984e4f31c69793f53c0ab3dc8b2ec4e48d8f32422fe8989721e2369584ba522ec4e547097494ef12344c1d9564a43998b0d64f42e8a528e43c1caae90f28e5ac929264ac4b8b514e4fca792725e13d30649caf8bb5aca795d34a256948caa1a226a38899ca24e46d2536c3dcaf92721e48c5294720c438a88868ae9564c92110d29c4bd1b11b246948bfa8e2ecf312b16b554919470e62ba8c8bb24e11662852a72156728919392aa3dc9493749446587091a4a294498a71328282591b15d48d210db246a78a292329e49462a1a22648c3949311e5a9c6ab826ea99b64e49193d2de0e344cca8e52f629ca79254bc9486d97143441846ce33dc4bca79761395c491a4212e4a8a38f726c51c7b113176394aa95d32a53c9e92910629e918a743c2aa6da5625638d8701c5452aa154528e513661c9725203d1f453aba4849284b9ee24a2782787b27a544a390d48c25d2b07b2ecf316b09d3cd05139236236264f720a4a44e5252562729f88da421328687b9765588d871a5e4dc729630e527a918ab84f1dc18cf725615d3dc97aa61ee558a7a0a29c73055a26294b587b25643c4dd1b49d73)
(k 8 30 0xbb02363a9b64895d0aa9c60dc43d6b0ba1bcae9875349f8ef0db294a785d9ee4a42ed192d4599050ca979294aa8e51ee9286d87f29c798488b512e4c85d90e10f28e6d8a39530e348c62a4e4648292b16e096438b31514dc9f8f712e4a48b0bb10e3cc4c9561762745ace50571c69789730e4654d27e20c4e88f24621e1f97107d3dcb514e16a12eb98252642ecab0f72546287ba0a4a446c574f742c2d4488993bc1ee539e60fa9285d84a5733dc1c50f21638c8288794e16a7284e8bb3cc2d49129454c5d90e4984790d0fa29c558990ae1cc9f95325e4dc2d49293a36c9b)))))
(br 87
(k 9 30 0x24613213f4bd793cc45891aa64d42ee4597625e5449592127a56ca795536c36d2705714e24664cdb43c2445c4e31de61c8c8f72d448c38cb51063dc3984c9e62ec9d0f71bc46c7190f4dc4ac7b8f30f7574c3877b2a246868ae9b6558494a79713dc4d8db1572369784ba8e4dc2ad551ca1229f86d86da4687895a721234bca992b2d64f4a38ef27e1528787310d25c54d391235543dd2524212e49425d5724264d1b3cc43c7b8a3a9e5db1e9488b2724bc4b89126e1d4af86f24a4845584bce326e4a51b106236a98a725641448c1c4ab3dc2ee7b93613943c7b10d2a228ebc98714743cb58879251253dc91a9e28e1269187b14c9f8970db2525392b3cc494379760711767190f4d41368da4eb98798f72ee1e61527192526e4fc399562525387992e0a894a798ab0ab4d47b0f351c1767985a9ee9185d84c9c60b25a94f27e4f42b87b1ca29d6f0f3236879272728f84fcdb0ca8e51225e4929b62ac4189b4bc3f8bb0db49c91836ce363c38d351de2e257c4187b0ae2ec77a8e1324981fd5741423cae93713a2d50f11b1568f81143a8391ca2449595624cf71251322ec29497054932ca9e6898b1977156544908be8ab47c4bd2b05d1e6c386da2612f5ccad9872d65f5270db4642ee79a461b6878878ab4dd030b8a421768295b2ae3bc7b92b26e13228ab8a3615516a719251ca4f55f28e2c6948a395f2726545da1a1161394947113255829d1b24a51c9585b2521c49095520a2ecf307d14e2ba4c8550bb22c9b84aa421b64784149914a29c91464e7)
(k 9 28 0x22622c2a649892a2657c5b92b3dc4952f0a549c22c5d9272461d446d5d152464a792936c1266da1e25c298830be4a43f8671ee2dc2288b26a2744988d8ba2542447355cb50ab1b65385a9320b515249c5d85b51c8691b105226434afa5e4d4a9853a522645b8b31567784e8db16a25d0b038ca926aab8a5aa242c1d4899250ba42c9a96a19512644c9296a2645485d15642c911f42a62ba3b8a912e2d51303f4bc09f0fce329438c5b16e24c1168d8ab1440fa2d4e326438d270b524a144a7a8e16a04e2882da2624c978ab07e85871a520f7176b898727a5f4a897926e176b585994a42c93a0a226878a747c2443e93d2a24a42a93f22625c152a790b0a525c89854a1e2a24c89ba7226e55a3e132a585f09124c1792a2ca96135a5b47d27429448976798494bb07d2d49b0ab11f24a46c879ca25c918294a73cc4950b2ba24a246459762164d85296a0ea26c9910f1254bcc3999242644d698d2725849f91f0915b4ae9511f41c62886d8ea3cc558970db26c89899274091132ca8a936c29cab2265745a8bb2564153540c15a8d87520a4a447c4a51b3944789fa9e23629e548c52064fd1914f1c438c539233dc1368d93226a26d5d05d9162f82ec9a922928b58ab1e6574538554842445494a0932a648c57c732521d49b92526a0ea52a36184b503dca926c9f8752364d41e86d24a1644a47997686846ce318a4e48692528a0ea528f72aa236798991564142d5350e351c47d3f1f4e7))))))
(br 77
(k 9 33 0x4ac949250fa2a4ac96d2422e6938b6a0a54c1c65b8879b69188692b2d64a4c192120a2a43e9252a6c08870af0db4ad1307195e2d871a320b73dd1b0979b6d582788f21a22c8d89f27e1160ee269253723725193307d6044088713e71849caf4ac308991b63949b90f3cc236718f71b63d85bd2f2964cc8c94f12e27c9f89583b94f43cdb4ec14228cf710e3cc2d4e313e22ca19590fa2a50b01f4e32dc6d8b524c2645a8af2ac5ccb306d89f13cc18a39c64948d87b2562ad030204a92166d8b52521cc8685b23628c7b93b15e5383a96b2763dca192f16e1f43382d4b5a4e48c4e4755b49489ca4a15e8295510626e1d454a361b68c90f0a92d625c9c94324e48c8186d92321aa78874ac4ac948e511e5b49290516e1027190d27c2524f52323249ca19371c6272828938a946c3089921e798958f323236c464992b2394ab08f2da1f47283f24217c9289091924a4bcb6a0641424d0f13e5985bc5aa364f45787b94311651ca79370be25e4c89f2727988d9ca1e656ca388b28625c728b52728782a51b12e949050991ee1749f8732b25bca18b512e8687b872a066d88d96e2aca739cc5122674968ef)
(br 98
(br 87
(k 9 32 0x23c08b53c8f2467992f2de5e4ae93b24e494208b52c622d1b12b43c48d2912911e829ce21e2f8770732a60e64ad2947c1cc6b0f61162d4ab09594f27e46ce724a1d4b79470821dc8786f16a4cc93a1a2565185288296e1bc9d94712b48c2f90f0f65bc518410ee564f70e74dc54c9185492316b16e48ca892946c51846d61246499590fa4e482854a3e13e938ba92724629d2b3cc46c47cad9512de27cae9395ac3a95916a2841c9561062d44786b08f22c95a1e25cef0418e6116479272425bc5586710547c5495908b2dc3bca30de9e854c4795d2ae05d3cc1c8630da6e4a708f16c40c3b0de17c359ce1ec8f8a316a2ac9ba320e640c079464b71567993d44c48c818ac93e294498b709f51c27d6b0933cc25c5b0f220633822d1316a226359ca23e2c6b5a9e2a28d85a9422365cc48c4faba53c53d0d09323627c518e50ce4dd251251ac27ca116a48424d050c591656d0325e20646d1f0509166e44b04b2ac48c8291f12546c558a160c3cc8295328e284558531161d58113c2ac6f08b2b22064bc918e75ac1e6aea3619c4184589e2d67283a8921ce3783e82591e24c4191b01a5a86d04f1e422ca1054916869055b41f53b027c5312e58c3a82908a99853c033125549089e93e46c174570ea0fa319162065181d9564ec22c6f0259462892f1330fa5b82896a1062d43e8770de339232de1e651c7286710628c5b86b07d1de5a92610646c874ac57422d1b2b244c2b90515921c0e254a4a2b246c5516b1b427c7509f144b78928ce24a5b85b96a13e1dc7d04916b22c46c5d30221c1f4b721a528a993910e3948f08b08b12cab11f12f4943cc5b86711e1cc9ba262d448d0d3022943e92603d14c3c8548ba2dc3688f16a8caae0fa0478f29989a2844986f06f12c51846c831dc1f49f1333941f46d0e4e3)
(k 8 30 0x1c62cc558970a929c3ccf72161c60ce0ce798a92324e428d0f29e5288d83b94a4b8e504f9c6898528979c64fca792742c0e6899260b33dc8582a2b644c4f91912642c4d09f04786713e7b9521dc3f86f12e4ac499561525bc4989715653a3e14f2cc51c558a527e52c9384d2ae054bc93312e13e5987716e434a79c6051a26438b67783ccb300a92677871956166268604a5132204a395725648c8d94f1ca7b8a70ee9d8718a527650c778ab14f11643942051a1e528f715f29c0a343cab94a53c9f8a114e3bc4f8b61342952715612e5b8e536c13e36ca514714a134508772b24cca79c629d030459c636c5084bce312650c5591f1cc2d846ce33dc36d3b14e40cb094f0ee5a85753b43dd513e04a8690506f21c9f8970e25487f2361543a87929443c8286b13e2684095610e92893b721025a85b4a91744c8a11262be5b8a727a394e7))
(k 9 29 0x6112d16616c8995526a59caba1e49c46c5a9ce12abe89f03b8e725a49c8592a29835ac608f1dc3f89f22c1dd2f0b53dc09a96906106498a795a488b708b2844ec509de2843587f2b651c9e9271ce9088da6627c4ac951190bc3bd1316f43c4ac89a160671dc9d0f70b52845b1431ce2544f9330b543d2d0778a61ce25d1b25a0dc4e8e51c41c429e40906ae87793b1392842d8612661c4e308b1065682996652844c7b85b1522744f92d1c610644c8d96a106298459ce1ee598ad2165288f49423c44c8b27649c49963146294508ad2c24bca98532362ac9289f12538d0302c89f106a787715f4d43387f09122c276479de2069396b08339c1287796a1c4508e524a2cc5b8de0f343c199210b62ac4b86716e5acb386b25639c9382544995d22c9c90d05553c9088795221eac83b2567783948b2842dd2307f1c637847a060ab88b49cac88f4cc378e526a59d1325e05488b26647a2646c46c6712e4b4919031ce49c4986f494af)))))))⟩

theorem closed0 : ClosedState 0 238 (0x50004100000000000000000000000000, 0xa1118040000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x100000050004000100000000000000000000000, 0x100a1119140000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x100000050004002010000000000000000000000, 0x100a1199140100000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x100000050004000010000000000000000000000, 0x100a1119142100000000000000000000000) := closedAll.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, true), (97, true), (115, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, true), (97, false)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1.result
