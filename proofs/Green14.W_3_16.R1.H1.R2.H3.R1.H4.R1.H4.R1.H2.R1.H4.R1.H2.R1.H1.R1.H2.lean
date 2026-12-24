import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 3 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2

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
    ClosedState 0 238 (0x200000000000000000000000000100085000000000000000000000000001, 0x10d5048008000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000100005000000000000000000000000001, 0x10d50c8000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000300004000000000000000000000000001, 0x410dd249000000000000000000000000000) :=
  ⟨(br 113
(br 97
(br 135
(k 8 25 0x22c4cab257a5629c3d94b28e2a2919152aa2a29a84c94a26c4788aa5a2aa9389587b2325449688726a9c92109916d2a250c2792b26aa587b0ce978a18458d14448693525a4848c84448b23d6b05ea72898534b34c41ecbb03192e23c4385b0b31ec348550953243f96b07122c2cd190972741165791a0952bcbb0392462cc9884f11e12c2e97a0950fe9a8991595549892d131454cf91929c22a4c8752d4c10bd25e14d48c97939484b1831a5a17a998534bd46507)
(k 9 34 0x4d445c9a9134843052b27650c9194713222e54c3ec2948f1894f4ab08f2745a8a10992cc2d4bb0c14ac2cc68a8611e2552116f4341352d4f315651c918b314a26423c4309e16c338870c155cbd49c485752d611ea684843456f1124b8468e612d331274b40b5575271a22cc0fe93a7a59c959351764341fd2120a52d390264d121a9396e1562723f9192724ccab9273043c88b9920ee5085e92223a528608e22d44d81c495444bb0774ac5645e8c92ae21c4991119c4e85587f344868b704f2cc45c998672465ac9d92b03f8911125396b08e1ac339b73461dc958fb3045a89313a2dc5990d1cc24e2ac672a626cb59130fe62c8691e1e6344ad8fb14e4ac5992352cba82229389396648cb88931362dc670b668cc79672260ee3f9532960771ad0d17121ab1833aae10d49c3fa2a0fe4a92b2652f090a4645c8c8992564b44b97f22c55c9988b246176bf9170c791e4b8be1272721d4649665ac4193511a13a5592109e24c5394b0fe2545b88b2fc2a24652f2b65fc50c1dd3322a8b8999a226c5b9531168384681a4c10fe18246a464344783042650d0e41a43b2824ad2708f51c3049308f12c5282552d22a59c9c8a54442266088997a2244e8670c22d49c90d2822947da6a113484b194120a2948688f23a1328891624e0ea0e4b69310d29a831ae25444148d13252411a1ca3a112275191051662588b12b1668889594a79846521121234a8a0e25a4743a9952420ca28825521222545551190fe8291508924649d3513524e529a224e4ec8393d24223c9184f2dcaf))
(br 104
(br 91
(k 8 27 0x1129989da4e14a4296328c3c8752562267b87107d0338d62941e8751fca793207b44c5f06b2764cc3d8c623a598830938f72953f0f72b43dca711d24c20c4fc798b329a41c5193b1ee1ec535211f4971131133dc9993b20e48c5990b0ee3984c89f94a2327b93e0fe25cab03f95b2949d8ab29e2cc8587e0a34bc9f84449927e5045a91d49c3989f92e27c9b0a52764789c9190c613293849a6a09e52890a7e226b582952750c1ad1109922a0ce888bd2429584489927e5d4b587310624c969411154451d1130ab4cd0513b5342f624c3c9364749a8aa9322a45288948c06a9193e27e0534fd3b41caf)
(k 9 30 0x5187d2d44182e90e17ca694f27e43c88885132244474898b52a2464a08a52bc304888751225045288549c49c5a91e075246609190c14d53b0ab16a4e849c871211f4a68851224685a89111d132444a095914a5792e1270752bc8716a244479810aa17ca6941132294ad12f26c22a26a579825387993527c4d4a920a1461462e92d28e12c5544a87510a2645691516a93893a762863ed351390a349c21d0310a528a992725a19cc78ab29e59c5dd4b27645d6f12f4cc21c3f8e62067b80fa898fe4586083f95a9f83f88994a1f62790b1e62ac4191d11d26651c2e9324b40e4670e614a5a82e9822724594d20e12c9f8ee18914aa39752aa4cca79412e25348290d22e4543997d2d641c4c88b23c1074b48aa3a4f84689b10a538a1a4643c48c2b5350915649c81c946144458b50751f42b541112072194990ad0414d54d03941c1d42b4510b22244c94a1221d47d96b0fa26c13ca523c24e6094314629e838965797a11e16a55a8a09e4547943ca08fb16a13ca492d15b1468e98b4bc2b8264428ee9f93549c2469393515227448c9b2bc14a5185d13240c4293f4ec2943f13b1cc4d4a70912ac4fc8b08725c1e652899a225acbe97126a29c3994d1272bc458be13b564ba89b2922bc7b9210f2264555152e25342956b2fa14a2e91e0ce28c7b12f41429449d2f292474294549323054511d15e2a48592623a3cc568971ee26c8890f27cb3))
(br 100
(k 8 29 0x22e146278bb13a20c4b8a729c87154938a2a2e4cca084392e10a4c821c2798221a4c9412cc458ad08528c185352228e8b689f1f6465150871462dca71761cc8693f0ee5047994d1165d4499450bd2dc4e8aa2147f09917a2cc50ca71522743f0538b321c5b89d1a44548f07d0fb28c750854c487849c4c91922a5e9111522b449c1f96629c4f94520e1464fcb709914522a538b328210aa69111451668688b4741d44c4a323c4bd0f26c26c5488912641c4f8b714e1d449cad17c1842929393222cbf0bf25e49c8187d061132152a09464443489d1260fa8689715a16e4d91711643d1312f08510f26cbb09e44c4988992e1664783fa7e176a79810e64cc49cbf11627c5392a14e4d4858fb11d45c9593111614e4744595a2629f8989e615aa28518f33dc28ca92260a34444da4e22229d0f10f22e47888853a3a4c87984792713654496a5e48c8789f09b4442651d0774fc464a72cca5)
(br 95
(k 7 25 0x11d2424e43393b2565045389d4d48a90d17a5789c92223a8c89c92f44c5485784e5352325e87f1525189f0c11162448d04597a2d48f086a4e514b58b50ea2261fc565274bc2a48d16d63c2f4b59132bc2bd4711d15e608869264c84ccac88b26a9c87316627c4689522a29c2a52b27e4844e88722e8283089915e29c45c8b2ce26a8e82ca5609107b1dd271ac2bd0d08727c988578a71cd1108e93243445a161460ecb7)
(br 96
(k 8 24 0xbd0fa1145088d12f28a7d844c4397a518b501f92349c519321563dc9341c8a8452a244c7d90b16a2b49189953c2cc970870a329e8e97610e24449cbb1fc13259a1e15615628624cb34742f93d4fc17a24c912761cc448ad13a2344180a52f2ac2447f16a53c9e9134ac25e5988d17a28c5d8b54d416a23c7d1261145583e9663ed2101ecb522e2b4879232f48889912e4fc2f89d29a5144445a93313225cb32542165191124645c9588525a4fca28990d208f28d0317625c2f90f1661cc8b08c81fcf72425fca592d14622c872662448a8b54744a85f11e43ca794e25a1f64a919272454998a716a18c938499662724549393223a2641505a91924e3a88712c4d46911d16422c5a8478ea0aa46893893b2a0e44c92a46449d1512313b454fb1330632d5352f417a478fb2ac12a3188b0fe15455a225787b91327a5348c92d24e13c9892108d28cae8ab0aa95e2648591e2cca99350be444b7)
(br 94
(br 137
(k 8 23 0x3cc695392948b25e4cc23c530a51144695d04494a5a84bd330e41ec7310e0ba2a4469472ba42c7d13545c14120a2d53928c978892662b44685191e42cae9170af51d5705192f1063cca526c15e9c8ac88620ca394b2663dc5688f08f3cc991032a6484ae92d2665ad070479e64cc83851a5e2ba4c898a6a3b8938f709396a3dc8f0ee2ae9988315a28c4288d0af26c4345ac1f9532b651c9e88324e4cca0a5610c990a35742564487d1362149988f175272278ad2a63cd4f10b25e8396e0994ac4da1e25620e2d8f721e22c4395d22e1dd23)
(k 9 30 0x28c3cc3cd7526e28c52d072bc4287f10710a5da424ac488978a34344dcf715a264434a19314e451c9190711e3dc9588515a265330909468585d12140c4c453cfb10a23c4c90312241cc497b4548b8478992a256440c7f1362dcaa92d20a41c8594a4642324ccaa91526e4ac989e62d44d4a321a2427d84a95a45c85847a0622e2b4870a6a328383ec919313cc2bcad21641c8b8e21174cc990a30552948527e578a310e524aa96711e4e4b594325e51c4c94116e41c4ac9fa32244ae94f21a42c8b9036241462dd210ba4e4a49330ce3cc4c8910f648c438852064fc569173dd3b0950ba484ac890a0e4148b90b0f621459827a5e878908991392425791922a43c3f94121645c3dcad12148c4e45d0af2542645190e2722645692216a45c7d8954d4a5845ca52aa1469a85a95e14a4c8454990ba2ac5d93516aac88c8af51c19c51933316428908aca1a4648a94126c1664ca460a529eac9412665ba5e0832bc4d51528225e4c85da462b4564911591744b5190b54e423d4f216216528aca2e79a4e04ca562aca18bb534438a324e1ee9989b9164148a9350af2d413c3f88740c40ca713f16e28c5292d2864cc9a88715e0b74d4a194d2d23093b01c9eea59151761ee5684c89b14a938c794b53c19c5383490e0fe4ca0627e52c5d89122a40d2b4bc4547b87b96e4f8a1855a06858538568b34bd17051ab252415e25a4259c4b57b23242c8a80fe3ea4228cb386b2822d4b714b0b74fca50b72ea91a0e27e1fca08670b71062b41c93e53c4c91714e242a489895615a48893a9627e484a694925e5785784693e29c8b89115a2acf704f13b27c5acaf25e2dcb30f70af2b53507114a26e3e859122264a33cd1d))
(k 8 24 0xc656a064351d12a484ac9051272761cc8b9592424148391d0f62148688709140c3b856936468a30af20a5483096e2b223a434b70965b40d6469364642358924e2443d8a310e1a49185492a4e4a08512223e84f96a12f4ccf345cc48ad11613ca892d27259c8388391113f20e8e89fa4e0fe8ca06103444838be10a21c5696611649d0f0b311657841d5912a4f8818a0a2e5485990316a3eca3017c3f0a24ec979272b455a5604527cb70998a95149a91d414a5)))))))
(br 134
(br 116
(k 8 29 0x8288d30caf23a48c264a311e1663b88930a2142cc6184b0fa4d86195653c1454e4c310a53c8b07327c5385795219e6b8878c329e154a192b166234b70ab1861745785526a35cbf0bf12735d0b09510a2aa96a2225e2844d8a30c32cc4f94f14e1f43c85510a4d454a0620a2b248cbf0d22146b8969034445397d127474194af09a1f41284b0aa5349a8950af2849109c8af23a29c9791f21e829110ca5d830c8888b29243c7b87925a4c8af2da6045d85526a1f4b50b71660fa4e4968969328985987212c5f85a9761469a8ab03e83eab28988b32a12c55883176578918d216615e9aa2e23a24289a1616622c5d0af29c4e489a0624e4e4968651515c4a690526a16a26c818af14e2a91d35c1542252707a2723e83e96a24e4a891aea12a2d52112322c2d5511272642645d25a6197a1224149d)
(br 136
(br 129
(k 8 22 0x9c98a49c319350950bf264c30c328c605230c553c30ccf0b322c5449f19213e2cc649ae1663e89792b29c2aa9f92b2ae2143d88f14651ca19353ac48d4d0bf16629c2ccc31d61f444c851229886195925e5d895858c7526a0ae3c8954c49383a95d4e41d47d093554ac8c31325a8a59230ba1e4468ab1462fcb684cab26882654f2861cc75855a2635c6787d10b0cf2c6ac85397e5a83158d244264a316518a2d5270ab186b485a9815541e54d0c517e9a8aa97625e554d11353251d)
(k 9 28 0x2dc132b789544c274c30510fa5a8399161a2db82ab4a226ae92b0d48ab2862549b26a2867da9616a9885f92204aa262d54b3140149265798a2265a8cf1862dc2fca594616a3e861a862268f86291a05b96a8985d2aa30c4696d345390489462265fa16296a689686284c97e1fd1313e2dc6789516a42cac861a3ea885185785fa5a8987713e2cc6191f24642cd70991464284889f12a0a29885d1925d825497a5a2729894d2a245c8f90b4fc4b91d10b24620ca38a31565f85fa5633c3f89726ca585a92b1923144788311a578968c217e4886b8fa0d75753117616e4dc555511566191712d136689350af4e430c30c9914b314688790ea1326485196e2628b94f1172ed430519366a4c597f2e62964c4b31ae2fc9f94f1764d49c95f22e2ad2f17315d4ac9aa0a2be5949a8952d2244c68a9aba5f4d49892b21432642c88d0aa53c4e8b55443443e84c9222d42c88d4e41464c84cb22164469950d21549a95f12a2444e8339923b85f8a308a564aa98b10614c308d722e31445caf0fa3249a99519e2ca688b615e077264c332a3447f09916a33c8b8690fa3449708d0c32d43b8c94c51349c09ca7e664ae83faa22bc4e9321592144504d8b732a3aa5a13f1148b0c24c4bf1f61f44749c92b15e29cb292325a50c264653442fc5518917e9a85987730c1dc4794326a274c09310aa0f25b95b12e29c4f87d0e20ea688619260ea5583889ca624d45593f1666b96a1392fcb291a0aaa5a5f88d0aa4d4988750fa5344e92a1552cc1c8590fe22c428551862543192204286949cbf0b3116534578fb30d050bf2eceb))
(br 91
(k 9 26 0x8e96a9091314f5f4bd14210a0fac4a0a1213ac9693f5d44e82ec7d3242f4a8932176ae89689f126628b992717a574b304d8a344c2d4eb1765789390f30c0fa908c30eb2744850b26229e574b48c95d422c5eaa24d43147912b27ea288791e2ce51c9a93f2466b83c82ed4f3acaf18321e4c882a6e3061ed1f15316623c449352f247cb59ee1362bc9b89928d4d16f07d21e4845196624c474c31164b48a88ea7e2a4ba88993b3dc5590b34416b5d513132604d294d23e132618b325a11a9582343a9271ae27cbd08217a348a91669a8958a9127265450a328428c3597614d07724e50c878b311a28d592642142bc4ca5649cbd0aa1271ae4ca8a2ec5081755911a6286188b4d5050bd2ea455314e428c264b328a4149d8414bb35c4b490a1605fa8e5e93b0af13235c5998f29e5189312d42c548459452622a4c9139415130b54d413e28c44caf24e9095f0b51fc548909a22cc28cbf1234fc4ed4518929c4ad051328e84ad1d1924149a9532767b8829230ea1642f24c8af14e8e9351352d42658911223a6b8a107b1325485f88b2562d4ad9431261ae518f714243c8593e2b248c939315744747d05998a47454a9a09f414bb0a72a629e899371135ac4dc1798f2fc0f6899ae17e358228b58e2ca94d13f42c5997a75aae03f9a28991d11e2bc5a8971323386895e28a3c89696a27428c598ee15ed594d0e625c9b0a324c0994e51316a8781468e936b784b0968af28c5b1ab4ec47487a562462d4bb11d17653a5a5149c94320a24c478a72761cc3f89715e3145094d25643cba89d09d0f65998610f4ad3f0939325591f0d13dd2f)
(br 76
(k 9 37 0x3ac8792b15247c9b93b21649c5d45d11a274574850530544e47d2ae254ca847449af2a296d127594578d119e50ca88b522a030c7f174498971dc488399392cc3c8b392747426c618eb21e5389caae24e4a88f9162725089d05d27c4e44bc4298a5a83c89110a2741a95312e18c3f89f11a3ec3288929e29d4302e9754e4b29a216a20a2eaa225e414ba93714e47c958c513e55ca187913a1f44589523a10a514cc9512ae43ca191d175471052bc1f45a86512a6783186189719c4f93f1d6256578950f249d151032eac590b56420a2e8baa5e2745a8951435948a95d28c1362343e88191324c8796d12a28c4e8d715e9781527651cb295d22a54571093a5e9186786192317e3ec4e8d715e5d48b8d281549d2f21e414858eb23e4e48aa922ea2da2a2214899271522e87d12b5d414d1f08290a978ac8ca52445d7d0c315e3ad150852d42fda54e450ca312f65485897a4625eb8840d5947415e9390322a544418eb21e4fcb888b2aeb297a13628a8e84da4e5d44e84a8b330c25489aae33a8a8d71162bc4bc751ee43cae992058d2723e3aca994b26e51ca48952461c9435644884bc394fc6484e4b8a2a218751155943488a8a1992b69951152724989d08d514a890b12f1462f4a89472928282fd031ae24e618c915e47c9b93b2163aca8a3a22d550a184532a978a90c925449d1516a3142f50b28a544349391229684e4c319e2bc4d917216186978a2a0625e256ac951474be88f94315e3dc95a8e25e64859a4628a4e87592357430d0f0eb35d4d)
(k 9 22 0xa795930ca792d2d62d4549472f4a58a384e9924b4fb05d2ac54cf70908ba8285f88ab124687d90a0af44c539752a652c7d8d125a1cc7ba72192258b18af5342bc8992618628668a1e1862ac469a10ae44ca4893136818448a78a78962bc3a8a7a6a2244d92313ac485399212a0ea4498615526a5e9a202a9922744155d2a2c48cf0a11746891a20a29e8e90a3022a45a8a10b5564be87d0ba2149085652741451d150894b49883f88226a2f4af4e435c25844d353ac898c495e30c31a8626c548acaae42cbd0cf32a8e8619922b2d38918eb1f630c8f91d1ae40d830d10bd262a78f725a30c9a8895c44dc8e91f414244829312ad750c313904b53c459352a21dc4297a33cae8a913a10a6888fa0a3247ba9a11525a2341508d0ac92a5e8d7262245350b397ace85e90a2b29c89a852d230554d00a89b2f45105f9863444b089a6a13a469564ec12d0502b9224ec3dd4912e2143c8750fe2ec449a123a2342e6254c3156508a91ae2e8578751862f4c94bc1fc484558e217446867a722143ed4d2a24147590b24ca3)))))
(br 155
(br 85
(br 136
(k 8 25 0xb18fb2be56c619672a61134d54b2d215e9f84fa62414a69811274749e9591355041cc4687f11e6048f9593442944c9272fa5d4b294d27a5655112d26a6949e94d2a6604a58fb0e65985793f2de474598d129649d1512f2962c6988fb29a57c4d88f13e262a789ab3e13cac83ed634f458cd12d22f68a93f24e81840d632264fc6b8af45c604194d10ea14a828b522a24498a7216a30c5791f2622742bc8f24e27c9f8d71660ea4884c90a2e28e8a08c51862fc308a70ee28c5b88191e3445906b91a30c4797b45d33)
(br 121
(k 9 28 0x1ccbd22e3ec6883498623c228770525e97d0b21842f8a10ea3442f4952822b45489909f3142427b8c31224b485882a324ac3ad1f51c3ec6886115223c4c966145414d489110a254871592d43908d07224e8287703930c4d45f25a4744597626a28cd70d108f09891e488eb1662325397a1865089d03b97a568828f726c28c75a8e21c2f42f51d2d429661a2e27e3ac3389b10e28cd70bd23a45c9590320a13a8c8e928e628961310fe7593f16623c19c9b25617c6896e1275e43ad8110a5a4be9511355649989ea8217a9c8255451864c8254468a14d52112746435c1852713347c4c9491a21662f44589530c3052b1272a651475a261d67ba0a17a53489856a2e484229414c45645049924e5a898848919504508489322d47514d0bd4d52d0c10d113c4fd411324ac8b89f2660ee938a30d11cc27cb50872ec22cc30fe12b3dc9092d29c1dc598d60694fcb70b735d1d1744d48b8184952a21d45348b92b22c184ac86a0ee5389d11723a2298a25a56845cc527240ce90691121d44d8772066343589d0a4255211462144144a93222e6b83591e1525b83b88711e5985d96a1d252c9992f13345c9c89920a474b784313a4b48991f16626c9389692a61828c772264bc30c5f3164fc1466191e2d45389b20a20a598951354842cc8707f2b4d107707f1d6256d194f2263ec6b88f16a458538690c4664be8ea0eebb89b0b21163985d8d622e2541a48b1523442c89116a1a2478ce0fe26c53859a3e4644754f11e44cf72f4a5)
(k 9 29 0x262262a688191314614d3ac9d8a6a8e44cbd24e33c5a8bf2b54d28226ca88af28e3ac938a32ba4ac968f714144c8a93b23a42c4a9320690692f45d24e6085291d22eb8824440d47534529272424684a8a4a3252c9e8fb22e28d35098a824fc9d93523a47c908bf2165b8608b32924fc5e89513e3449091704c852a8245ca2a723045d0c11a42dd1d0d142c2dd7126a828a28228b744c4e4c30c13dc9f882aa226c758a6a625245453b068932a08a99031a29385e8b74842665ba3a1829a8998eb42c504a69052e25ac4a9532924849a92728d5914d2324545b94b24249c6189ca0a1ee47c678af16a27c4e48f26649c5d9463ec2951712c4b4454eb2725444b44f0a956c4e4fb13a214398318fb27257838a7623e9087daf60c144d4511f2ec1d68fa9218aa592b0953dc139544969d62a43acc110a23c3ecf71762dc9584e5932b65645394f24230c958f758c30d4b2f41a2a593928a60cb988522a44ca98730fb4845388f9864ec958b72c6598958631f644c4c94b166275170bf15130c598a92722ec5a94b2f64542644d91358c2ec851130a519c57d1723c44c56a5613c54521048a6a6082b5352742954d0bd11acf85289c932628f740d2f0a91213ec4b5132b21525344a890a8a81830d5f47c48489aa218614aaf91a3428a88fa0a29e1dc45d332260e63ec898af4ac4786197e24244d0307706544c8aafa12b295473145c4235311310a4bc88192129451dbd0c35bc224b511d22e9e8989a10c144d5d1752442454907f2c6146a5ab220647c5d93b1ae29c61905242a88548254a51a482a8a15e14681a8214a9f8bca5a22ea6a6a04f44c3f92b2dc4ac9995d20a52c438d723e4745191342ce9)))
(br 57
(br 117
(k 9 28 0x23e42c3fa9223c4bd030c34846b8bb2461194bcae88d2421fc7d8c31191864a88f19740c8594f1ae5182cc9929c246978c92fc0feba92d0ce42c3c89d2dc4745382f96e53c274bf1769585e89117350c4488d0a327428d4d09129d3512b14e2862643288d3dc5f9522de42cb597f13630c5385397e16e4791f22c44c17a8f9352ae18c50c9911a23a3f94657ca78bf34428c5283f94e2a28294d1762a44acb741c479863149d8a90bd4144587511a2846494116f28ca689596e35c4c83fa262564d85f16a16e85881a464741dcdba3e2422f52f12112a5d9e62160ea9a9530c64ac5385e8fe40c2847709935c40c8d05753c2cc5f1161865d88f0538992264643926647497a0a0b547c474a70fa22c6288514218c8283f1f62644ac4c8fe1a22f85ea6614ea784591a2e89a97e226474b48bf27a5148c88293a4d4989210ea234234a31425b84c90b16e4744885b93a4c4690b30a130c958b713a40c518bd07f264998bf324c1)
(br 123
(k 7 19 0x8989f28a53cb584f16b59c3147726654c9590312b09930482859ce94744ad2f2be0965489595d1a24d891a8623a26d312cc48cb99832a653c98891a0623c4d847a2657c8c8c922c13e7d92329a47caf91d2564bc629034ec1fcbd4749191f2a648433c8b266574a0887262324518d10a723c2a51311d304f3)
(br 129
(k 8 23 0x25e4d94b06b3065f8a08b323c2cd7b2563ec1662b88b8d65348c94320e3cd3b08b53c13c2f0b31f69983253117a3442944c8a316a3253b1822fca70f311a28c1ad1321c2fc798fe11644445d4b1f61365384da4608f29d4f0a75ec2cd3335d2f1463cc4c91518260c4690711e242a89412460fe9586b88f12c305192be3064649a9072224585447f16a2845987111a22caf85f2321b84f48f0a6454919bb10e67c958c516628cbf8d10ae7d84446b0864ac670bf4ccc31191464450b)
(br 153
(k 7 25 0x1431525ac44d0b2321ac258c90d14745296622e5386896e58c42d4f11751442d490bd2166b88593154c45d2111d29e9183b91730c44c8b830454966b58e916e2262dcbf0a629ca78fb4ac15e6190b2d6838908d109f514a581ad1d29c5bc47ad623a4886b9f658c608828be28c54d3119f30c3ed1f3cc2942dcaf22e4143a51d25641c5984a91751420e579860a5254888be0be2cc4a94f052a8a4f90a15e5f8608b397a4746b8c3244bb)
(k 9 28 0x21644c5f90723e23a09533cab87f44c44d2f10b524ae94114e1ae19e89a3225a838fb12d47c4b49891f25e4449a9634542fc9791f14e59ca493513e53c6b91d1f613e9da465188ea8a19e17e9189b2721529789193b0a344ccf9661ae47851a3e2dc838b183fa96464a195f16e7987d91d4152111d4ac2967d91516e57c5f81da3e26a52c5b8671dc839451664acc313545c16b4e52b12f4d4a187d92b1462264d8c34b433d1915929c464a197b1a291889b060d150c8888f1d230c9895929a504978b71f64e56f09ca46a48bda0e2be50c6492333e4eca79af2624f48e96f2f653410d3545c3444b52b54450c9a9232563a44784aa0e3066195f1234bc4bd170c31572cc91a76186828a888a9925649a8a50a54e4258cf1d27da425785486191920a45cbd12a27c5989695e53c1ae8fa6a26a88879a3a22e48c4b4af4ac48c4bd174c415e8e9ab28247c4d4b592f10a12a88891a56b196914f4e419d1709f41c45d4512b4b430448aa64c5150b325a48c8b88514a50ca896f29a3cd3b24658c518cf2be26d1d2a641422c4f9e668ca1891b6e5748b91f1635ec5c52b1f62a23ecd702f14a2dc0f9860d08ba3a42b8530e22149523a41c5b8b511a182518a913e26c528fe22e3ec1295e10558c6b8af4e429eab95118247c8b8fb11f19e618ae9511fc9d8af5642f4ae88d10a4c45a8a50a62a414c8b0ee14a5995125a2fc4ed1f12327a7d80d242a464d852a7235c4b4af5bd2113142cbb)))))
(br 43
(br 89
(k 9 32 0x12217e0fa489322a41d4a30770965e83497617a6083a9114d413691992182618b504c9462e85494e07729c2e8cf0e250c508d709a1545a8a312a4d45783b98617e3a8f20c31dce913a07e3ac9c8751a242c549271762bc4a89794650c1e53d1365281dc519325b8608af2b23444d9050a61229c84c96a15e5e8828bd1f42f42e8c31dc6785489d0d244cc28951d24f45447729444cb704d97a2946489d152564a305fa263049092f2867b91e4e52d2ba554a293b1d22f4a08a72de3dc828c505b9369098505f45c8e99724618a3ac85a3e23e65d3509b5cc5d86293f13c4fd2b1392bc12a4d8691d24d44c99e0a52dc4a91720a2bc5a9351429e8858349e60ba294a3016324324a711f2dc275410252ec5507d1322dca922c1dc629391860ee938bd10b33cab8528bd40c1844593608222c8598213633c4784d9462389c8c51863383ac7725e33cbb0619322f43889a9e623c758a30c349c6095d4f44f44e4a518a5783c817479264a09110a2688918eb2722bc5d97e1114f4484a58eb21649c88a3a2223e83085d05d264bd0b3a221752d1c524e50c1f94a28647493a820faae87984c97e12c4753d14a345452d426a12d1f15e1ac4589b07d484485052ae5343044da3a1d64852f206136918918c53ec3ece93dc87)
(br 97
(k 8 26 0x111294538b512d2ec4793d254a189b22a2fc2ed0729a26449d2b0ce0ea18cbd89922a49ca194d2bc5ed171172869985184aa427583f9174e4294338afaae0dc9393526608f0fc4d81f96a2fca38fe26648d5d15f3244ec5648f284444bb06329d0315f0539d62ec5792a0564586920e23c8e8992066088392b2dc1743a8939152644d89d12d2725294507f40c2bd5f09b2fc838458af2dc11e4c8a520e5144e91f22e2dd4309114a2c8454a320aae88194e286999a211e0d6488cf20619c2d81c95e1fc9585197e2565d8578fa3145649b0518ba8384891617128c4b13522428c1fd031d649c5d81f95e2a2a192d2663ec2c94a0c212a518bb29cbd)
(k 9 43 0x11d25a08b4fc439430a617c8a92f0b717a4bc9b1ae2ba8f84d8c6758538eb3ec2f4cf04c8d73cc7493125e444a991f22a21ca18952ae52c7d8cf1fc23e7591e26a50c318fb11e1fc5b9a2136338919212bd21282514969150c65e4a18590b659c6096f14a574a989d1424d47d826caf3442bca912a19c4384f0ee35c60c6b0b73cc8f88f13552c264cf44c3ac89823a5b9d652cf342c2422f43446712b2bc9b1f63a46087749c33c226579367b82f51315229cb384f0ee4ec9a93f2165f8224b74cc48c7988b064a62888d124214e5e9450bd3a429d0708b4ec29cc10bd42c8992740c1ae46875216504ac8b510e6044d84399e11a23a4c8cf24212cbf09524422c22d352bc2a46794a1323b86089b1ae5b8244c13ec2bc42cbf16e26c678528cf2d422657853982438529f6688898899a219744cbf11347c2650324e4cc8388ea161365288591e21c25a898d1116678679b726647c9a90308b244f31833ec1dc1dc8529cbd28c5ac8392b21644c798af45c11a6485d23a12f3cca92761214748b0f31e426d511ae12d2a4910649523888e9d2136474b509525e5084888191a5184c49d92b28a474939213a4678458862e63f91711a26c40c8526628c9694a08b4747593326249c1fca33041166086090e3a4af12113620a9f8f32dc2345a89112126c528a71464bc4fd152a212a6088ea2e122998af2f4bb)))
(br 71
(k 9 25 0x2921d6909570ce11613e26cc515a3044388d1324bc8a8eb17e8185acf3222938538eb3dc3ac26d0344c27c539a21d65b822d132bc2bc758b712a4446891f22e30453a861ee22c8891727644c5f99e4cc22621cbd0eb29c798469ae17a8186493e1a252826cbd23e27c9893b1a249ccf07f17e8584f8a519e32457a225189785e90b3442954122a25e49d0533a28a49c9693922a4f44a8b526445c1dc8585d2267992f15e6285483b98a4f45790b53414a3ad4d0f34149395d0f350499a320c65e8fa21c174a514e2749e89509d214308710f2136464318ea51865cbd3a46084e5271824c44d8af12712c530bd25a08c9d652931534a28a91824544c87916a5685e84b1d61d42e845c5d2647490b2fc524464f71f60564591524e4ecaf89933c22c4bcae9d649c859572f64cc4bc56a8a282a187ba5a27660897a2a2864f88ca9a45cc9127206226b88c914e33c68a2222649cb72cc49c8a889aae2ae49d3b0862764848995e2923b89d893a263cc218af52c17a9e9f64442bcb313924e3384651359c20eb7a2e1271272bc6b36e54ccf95708e17c0982b0ce10c59a6616625e8c91f276234564c1192264a69652827588f92711a55c5d52120a19c8a875982146888b71272bc4850703f9e64581e4eb4cc50d173443ac2548b166284539331222343c89d1460a54855118a27a4c84e8ce22e9888ba822769384844a94a8c8a09474544654d1820fb254a88591a249d1140cc3)
(br 78
(k 8 23 0x3a8fa0f4c90d24a8e9096214a08ad16a11a6889fa2e14e4c8770152cc2149f10b10a28ca5096a9627c1e94f27e22d111231662648591326610a5187f14a27c888c326a4b4b709b14a1ae64822d2120a17c4f86725a5b8469a24cca90a592d44c8b92111a27c8c9231363245b95e0489a25988916a23428c7d1363ac6187f09535c27cc910e2b44d4af1352dc13e5b8a51922fc77085135304254c94843ec529d213654a4e26a17ec09590fa1a4548a71272aa4c84d9660ce30c548e91325285ecb327653c51a9a186534529ae1352cc9f052a6a3044c98a26a2fc4c87d136ae8ba94d1323a456a8a0a530c3185197e5142fcad0ee1ae5489f32503)
(br 97
(k 8 21 0x22a12f2542955f40c968cf07f49c4d45186720e29496ade4cc28c7593347c23e4c97e20611a4598a16a40c5391d2ec49c5a92a2d48c94325a17c758910ee29c5fa6a1825d853a5612c6309aa5a49ca885aa2a1f46288a9d657822d5d15e504888631469c85f96e12212a264a187f096132338af0fb14c1c50719e5185f07f2561dca70ea1465b85b8a70c2468518a520e33ca59161322dcbf34448c8891922a5bc6788d12228c3f8bb20a4b48e8b709549c9b0990f323e4648993d4e42d45d13d1c46b851a964ec7593114b47450c82a4e2a2684ba83888b5c443a5a0e221d3509925a2b29a8691231f4819193044d4ae89927a2268190725a4748b9333a4bd)
(k 9 23 0x5b8992b21743c89115e29429d330f340cbc8fb04c92a0672dc215430ee314988539e616e3e8cf12d3ec48c7f2f410a1f4990ce2441fcf303a12ca90950b72d4a50bd0bd5047d9032f22d4ad09897e8893645c6881fceb1ae0ac6284307595a40cb38d70c5264bf1f62a43ac5493617e41c6b8c61365280967591129c959171a214e90853a061d44c93f3cc1e69f99e4c51f0ea1c4a089919e26c1592b20a1d68c92123a19c898fb3dc40ce90bf0962948987f15235c68911091a7e8587495a26cb1879a3e5b85b89c92d3acab95e4585285b96a3042dca72ba1f42345295212aa09330c1524858fb0bf40c1ae319321523b83e90321c47c1f4b72b616e9d89515a22a6089111a2425290b24e59c1163f8ee40c7584e51f2fc21cfb34408d1f4b714e1d64583e95e2d40d63e91311a0fc5f8711164c83183f1dc4a83f83b8d64d8898eb28298857a6a045aba5b97111a6049a91d1d422c5d0d112a22cbb83f29452c564eb14a15a9a9270ba26c3b90b21c29c8f9f626a21d032f4a303ad3523a5495125a1e438889122484ac88b0a93142b4b50b53a4818538539e62722dc771361033a48705e4b445cad12315a3f8549461165792b0892544849699e52810e8292a40cc108714629421d3915a12a3483b91a1125485291630421c568c10a653822ccf26c18caf0af14622c568678a32144b07f14122c22ca511a11a518ad15e26cb72f4bb)))))))
(br 85
(br 183
(br 136
(k 7 21 0x4d46189a8c32b22268ba4e29c9e81766ba2e22e8f8a7a263044f89aa1622642cbf16e99849c9f4e435c45d1322c2664a8d71864bc3a85d8ee23c5f91f16e54427d0b11626d71095093a3a4fa2a09524e52cbe9314d457913099304459151362dc479d613e4c4968772a222cfb4748993d26a29c1a88ea3e26a5f8c30af2648a90511f254ac8ae91a15e3ed7d0b216a30ca511516a2b44b4a523c3ac8b13d2dcd1)
(br 91
(k 6 15 0x266528991822ec4184796a5d92713a20c0c4eb2160bc7988f35c49c2fceb26c1ae2cd1f29c42c398eb0f335c8b11f14e2ccd10f30f34fcaf0eb0f31524ec5f8af474f7)
(br 82
(k 8 25 0x1271fc41a722bc4bc9ea420fe6791d12745c44c97aea4fc3ecad08722c4a85a9661751464b4d113a8c85e9331d62744590a09f9d63fa9a1f64d8338af116274428ad2341f6978519a220c5795215a48453896a723ecbb13f2668588b98a13d45c25c57a261ee8285492a22ea68eb1164fca7859a3e24e518ad2164c85d97d15e30c4d8b52a22343f81fd1f29a25a8990b23a4d430c4f16629c9989f98a2720ea9a8ad45c8c97a25a4fc1ad1306b26c538fb166688a793f2fa4d48b9522c645c3dd5f2a62ec8587f15e3ec8988f2960fe9e889a8e458428b3284f313f1134d42f4fb1352ec8e8514c529c2a4b50af35ca88cf11a26a23e8b8fb28a6183b8549f626a8989e98633c468c5484314b311d26c22ca58ad136504a893f42ce9)
(br 46
(k 9 30 0x2663acba92d1762d45481697a9a8c528a226b2931145564485054e444cf70c310544d17075b125340bb2f4a28a74d4912b423ea68ad2323142284892a2a4691170fe49c598cf1173dd7d0c31054e49693f1227d8758488a34e4b28752141869c91e13f3ad0b0429154e541082a2628496875a9a5f49911f2b252454a3a0bd26a27c54a72484a088a9324648591d14ea3845cc31f647c3f89a89aab259c9d9531354b5131272264d545089a4e4655112714e244bb11752c2349aa6212e2545488713210e599d62663ed3f07f0eb4cc2cd2729612e8b8598d22ec5493f2428e82f4c11f610e598eb13225a548e61f61d68f9ee9784b4a3051a724c88b27e42cd70610a790e458469a24cc4c8a312e1fc5e845d130972cc3448714223c910751a25a84cc8312e398938d13ec5d8598ba9a20fe1893325a2344a859916314c310b0479531064389528a4151f29e0d65e8fb06b2ec6293e16653c53ceb25a5381063148b4d4b588f25a64c5097d06519c4b4c31664f48c9ae7984b8c30954cc5993b11e2446789f08b2a426a898ce2fc65c4889f11e29ca08b525e2fcf71593ec2a49a9ae17a35cbb02d44f44c478bf22a4bc6b90521c2ec2a5131fc21c8e8599e69f89f97d42ce9)
(k 8 28 0x1510492346284685a952748564bd28c2f4d113910e3144a89d2165f85e85e9862d43191d13a2844f905152312688d72723884c55953423e27c8317e6084a8469d2538608aca0a228b89390921c4628a113e534988ea3265f450828475304749661222844f8632621143895a1ae29c3cc9513a18445ca9186348224b50ca4bc228611a21fc6282093a0c2488e92a229c51077166085194bd0a23145785e8522644d851499344858ba8c529242ca297d29a344828b33cc052348511a248826485284214b508515e4a84197a20c828754e46b8c52162cc2ba3a9e64bc4e43d0af2a42286112a5341d261a6212a1e64694e0ea1661344a99914e48aea29a3052d06291aa282ccc112a122798e92b24f4a10b32d53506909116a2848728a5686886898633c5d8c51d2534548ad0d2a0849c4cd132f49f85e96a0a68294114e2728c8f71322ce688828bd9e67d8798d127e2fd0b0eb27c4cd4d51c39)))))
(br 169
(br 136
(k 8 19 0x592fc9893f22e27ca69150910c48287588ba060a6938759f62665381d55d4c42ccc3048a628a88b8b3264c114d1315c4c513f35c314a509b0625a822d031664bc8f9270eb4cc308b518a3ec5cc4e88d30c1fca51ae9a8458598e635cb707593e11a5f47716e4b42944291635c27c710712d4bb11510a25a458ad08b2fc22ca887113e5d86b9461462945f9222fa4d44b5310725a8538c327495163206272898979d62dc4d4c124e24e8284596d4b411675a7e454d1)
(br 121
(k 9 29 0x5b8688c10eb14e4ac305131449e8599211a4818951529a85b9ae04fa6a2548189b2345b917152504c51412da454b298128a4f4a6afa262508314510fe35cb50958b31ee3044189f27e27e8f94f1163ec53a6a2265b85ba8226c234d7624485712b214144c44cd70eb30c818a0a2e22ebe92f1422be9e8c12ca27e13e60a2a4c897890a3e5d8628448ee23d4b1ee22c4192d27263cb594711e49d132b612a0ea4792208ec983147f186be8909591ee23e3993d12c0e47b9661767d84ba7e226a78599d629e1229393e232234a70eb14e5b89e89093347c8991924e6b81fd3f1d63a4818b726cbd0eb25651449c9b22635c598fb17633e49c4a98628a35c899271ee3ad2f0d727c458990eb14e11689847c8b35c688bb1271825fcc31215f464c4ca5e1327b8ba828514f712f4cc9f8459ae27e858a31333ac45d0306b89e1fd2715b35e3aca78b344c3142790e2a244c968d116656c7b8fb23c4644f5212ec33e6193128a1764584b9ee4b44b52747ca5)
(k 9 26 0x5289f890a665b8c11864f481861a2e2642dcf720a1f64cca587f282264519d62564d8999ae1461413dceb24e2568289b18635c5d5512b24c49688193b4544653f014c8f2f4688619352fc294cf08b2342b6a7a7616e2d4c50a3415130bb1827d8898819424c85648c91e314a08991764fd174e4bc9511334649091f1ae1663883a8d29a92d10a23c5b89d8b71f64ac938ad2ca24e89856a06214a51891354657d0a5232b887b8c145c14a9aa6211a44d3d14d2642969a89ea26ac830d3512a3448193f4541829386092b276618fb13144c28e89aa218275875a7e0c324428a5a11e4d8d709a8ba3488ca9a26a2268a92729a4844a8c505d23c8c84496abe88aae23dc26c28c7f2324cc23ca91192146293f0e65289091929a4b48a9310d229cb72f429a23ca523e29a6b9592a21529a88193626a8a89aa4e0a5484eb09d25a3048aa26a2847ca922e3144ed511364ac9389c88aada3ad1304318227519075891305354152f06531a2d44289d27a31a2d44fcb713a16e9e94a1862668f89329eae890a8a2662dca092b176594ac88728a28c9f90342c4e4911332564c89994513a8284d51f4b44d515090a0642c9b09928a33c5f9ee13547c40d3b21625a40d4122e26a4692b14f4e44ac9919e4149791544ce9)))
(br 162
(br 121
(k 8 30 0x30c7591310a25c938bb25a4549e9191362445349d16e2a4908ad08d34437a9a8a59274845493f47c9790b24e4ccad8e927a5d97d14f0ceb885d8d6342b28458a2266479511212dc35c850e92b42dc45d713442149693225629d032942ec9f0eb24252c3886b2063dc9389713e214b30d11765a84848b94d1ee1ac998c32ca4f44c91a5f47d8a71666083b92b16e23c9e9211362144f4991820871949a9a21c48185d92a0ba8a89f216525590c30a53143151f2164649a88f96e1163f8710c12445686282652f0dc429212a424e628a5916a78628c327a2dc4ac8b24246861854a56818459761822dc194992422d4d10598ba2444d8d71a226a6293e8e84fd1d13f1a44d92b06256422817aba2744fcd725e254818c31a2a08528609222344fc8b13a2141749f1ee166759130b726c30c8f12a2ec2cca91a135d05)
(k 9 27 0xcf11f27e1869591911e45cc10eb2dc11f3053b21616e95a421ae5487ba061764a815a93a6a14a7b88511e30c4c94d1131eea587b88993d19c61a661ee1169a9d616e2ca4c9495d418a44c4c93311e2dd1f1f63dc2651727a4c44d51523229a4d52b0eb2cc4f56529260827d171664848c8a914a1864c94919e828528a49324542ed3540c2fc2fc670a621c4d5051eea0a7214a0fe2349da264f48f88b9ae2349688f13a2fca92b223a5e44e893524990bf2b4294bb0b2176828b70a51422d45b89113a4fcac8d718a30c829bd4d453c958479522752109091a21cc110319e29c8f9171765442288195a23c908399823dc850c11f62fc678c311e2d449c5b932132628958d710e10a3b93d17e2dc9085fa0a4d4a92cc24e2889d14e4ac5f861122674ba93922a40c5989b2822a4194a516e2b41522dc6511a4c84796a6888a8f70c544c5f905186344294398bb1ae3445f8c345c2653f0ad0c490893a5a274954bc22c5988ea662d44c8a91861664744d4a919e22d13133574415490fe0c14bd1511d2ec3dc2a51f4e426447d414b447c9f1410774d44e91540c40c5d94b0f62269a94911e47d0b0538d23ecae93d29e23c4f8bf1ae26c618950c21c4164a918a274508b5484e9))
(br 190
(br 151
(k 8 25 0x2658d1190eb4d49e8d2a06544a532a2a290941222314b684d8c10774145c4c512a2a4908b727445c4c9115649880950509d4d5490128ad294544c50af35c90a3a1894d40951d2ce5645e931159524a09510254156512126a6889984d51758c8295b2a229e8c88c9d626229e998dea8e898529031133acd10dea8e5444d5175044e41c5135942a41a5031ee2668ba7a29e44c99296242ac81d55122e4f4a795915226430ca519e3dc5b9052428e8275351224c4aca22ba86188f13635c9d8fb13d3aca0856a4e1664d55112a12e40cac8d113289844d352a25e84d459a2626ca893b2924c44ca722661828189b24e4e46889d2a28884d5311129096a1312548e8871422f4488c322e3384a9172bd352964ec479591320ce818819a209944d6713d1352f4c11670d753ca7061a064d85493507745ca58a59a259c44d871d6598988af48515)
(k 9 30 0x2264d49098228c5353d14f182565031054544d5492b614a98890927091152254628a52ea8b852a0a5645a9152e25e89a9170d25646b93d2b653c8a9312762a462a820b34d4678c317614a7589b24e414538c51ae56d191331193ad0b02f5590911822b5354e45290b13a46882862a2649c4cca526414f44c598af1a24f498a722729095f0fe2ec8a90b2b65b91d0971174cc619670fe28c578b711329e6288b23a296474999271862264786190e81859862a2ead859a2a19e4f8bb0b322675893862a06858505132b253c4686520a254758ac91e688b58a5a2e5389b133122454618eb1666b82ed3318a45cac9692a22a2828a32f6574319670fe26c859f68896717a294b29271862266b8c51215e42959d2da26c7b8a71353ec4d48a89b13e2a4629791f6a094d1134144148aa7a9c86895a524ad88aa620cf282344ae8a94e46b95b14e3146089d46444c9921647547098aba10353ca396b242544a59891712424c4ba88b94a2d48aa2626253a6a1314ed4d1215248289911747419e8989b2cc2f467a161154ec61a7a22a45d5b103444454bb3a452c45c9eabe24c8589d0434645387598f0bd49d130d191ea38478b60be3989e9131324148891d2323ec8b04191e518bb07d9ae5253313356c4f4999353dc18a458eb121296314a69052f4bb97b23214744d2717656c8a8f715b4cc254a908b22656c8f1213ec17a6b90523aa4890afe1124f8bd936578afa0618f2322788ca6622c9891114e17656cd194b14e35d1711724e26cf70834542624a8be11644c3f09b40c4cc9391e34413c2dcd74744548b86b922414818871d63046891d1364fa9e2d6296938c52a246422d472225344c85ea822b68a9391d62ec22caf15d68c45d0b11322eb987b91720c44cd114e5eca48a91173ec4f9031fcf3))
(br 116
(k 8 21 0x12b14147c2be9a95925e51ca0a2629c4849597612d47cfb1324144ac89a2229644d1721629e42d3f13f1312a48e91316a2ec6b8c114b30c4fcb3454c526a51c978629865ec858bd92114ea793f1ae1525a91d09a9ae5b8858c63045f85f8c327a2846092f27e8b8a8861a3e2a2528b715e2fca38fb2162ea504a8a260d71cc5d8a35acbd0fb2564fcb34cc4acb589aa6657c5a94f25a574a892111a256578989f62a2564a591716623c9691d44c44c870bf18a4c85394b26cf71112ce2268b95f07f14e2cc4584491e6184e97e27c2953f09121c2d50b0c318a4d84693f4544554911114aa788992f26503)
(br 121
(k 9 25 0x2cc829212064f445d2f0b34ac988a71f6608951352bc4bd13090a9640c758f722ca38538fb2944789b12b2569991f254858bb1d645c819832962964386b16612a9388b91d26a4552f0eb1152bc5988b11e82852ca092a45d1302cd734d4958730ca3aca4839a06226858b26288a9ae1f622e899332a21fc4b51f2562cc4ad031366184a84911652c20c7f15e534314712062244d88f13527c264b516623a429891424844695215213c5988f2dc51c7b890a964b48c827a662568a87ba262a2505270eb2c64cd6b14d2b24f8a0a162b24bcb314b22a35c9986b95e8b8388a911a0ba4a87f09120c4bd931ee24e3dd1302e9ae20c8b19335e3ed2b11f0891acc112129c27c5a96608b244ad4d4484c992d08954447ca91362c6939330bb2668c90b10b2428b87596652847c8b14123e9584f21623c5996e24e45c53d2f16623c45a065e82749125a2be398871362dc5395b0b71f6998999861f647d631272cc4448e85f40c47c8f0b517a24e60a9e0951868f8ad91e2cc47c59a2640ceb075a263ec3ad1f22cd1)
(br 136
(k 8 24 0x17e35cad9672b21054fd1f0bb45c439a321628c7d92f12660cb18c32264f48a852c5f88b4c43051d16a33c4d8609861d64e8990a329427d270ad1272fc4789914a2d467a2611662a0612727d2d13f0a50c50e22ca062328b8a082c8c29384f8312b445c6186113e29442c9d1f629c6288b19e2dd3510508327c569322260ea438eb0755744c96a5989f8b31ae45c9391926a4c45d84acaf0c222c3d88531417c528428c25686194610b2fc328a70ea2bc3189b1ae30c910af1d615e619271464e82ec412625a8938a513630c398af1166792a26a2263ac8face61cbf9172be58c30c99a06206a784f4eb4fc4d899a5e2da938859274b48a8294b50752cc518bf18630449c8d474d1)
(k 9 28 0x4752b0995645451311e2d48b87b1225647d8a73044c88f2cc3048508f31452ca8aca0bf0b34748c9692ca3ecc111e4f45912b0c12cd211351222b44288f13629c7d91a53c234ac92a23a44d2d09523a274958a493253c34a0a11e56430ca325640c8e8b51325289991509d4d4a5899a7a26a969671352bc2955112d4fc95a8217e2b45a8c50d223c428992965649f9051d64ad470eb2565b88a93f22e474968a4a0a20651881a6a28435c53d1d2dc7d851976146909520ea0630fe464751f6164538892e26088f14614649c568448fe40c5492d11e1524c8ba0eaa38a5875132484a38b31363d84c88a0754d4448a226aac8b707512723c618a30fe0fe8192110e26c5694a12720a9a93d151174ac8911ab2649685916e388d28b701a4fc4749a9213048d34425409e59871039254628d714e1f60e24895a15a34a6a2a44d8b691223c4fc852822263ac9385a96653c5f8a910a12240ca30a35643ec8f1bb2c6a38a70690fe4645a89692a314c3029946398d717426c3ed2720a2568c91f2b22bc4783aa2e484a50d71362ec468a723e3449588f2dcbd09b052aea1d4549174ac6186098a2549a84cd2b47c27d5b10353c2b48712f3ec40c8f0fb4b4474619460c14750508ea568c89591f26a4149fa162661527b95b1465749a96e1351733ed1f12651c4cca520a17ca589927a1668e859d1d40c47d0b12d23c464b71367583ac829824e89995e25e2d6999470eb30c9f96314a266a5860a064649e861a561d65989790a42c2cd1d1369088b8fb35d4d))))))))
(br 162
(br 57
(br 100
(k 7 15 0x276bfa564f48b8c31f6504504599ee1662fc5489744c2fc898a51ee42c53a5a25a08a5b896a164c860a2a2324748a91314345d3320612a1ae608a924244c7d88192b3ac254850a71f64787d9132ae3ac5da7a20623c9b1332fc4ac7b96e9789d8bb25e4549e854a2e3143ecc304e986958a18d72563dc858eb30435d130a92dcf3)
(br 130
(k 8 29 0x13317c2645ba3e25e5484c93e274255212a45389f30e5444c9750a73447489d29429d570f352ca788b91e2761a2a58a120e454ab85b8950c655d2b12627c5494f25c30c8f92f1a22dcb312114a7d8528fb42c12a618a913a2947f06713330ca5a722ae2944a8a11a252ca788f2724383449588f4cd1309597652c9b0bb097454d70bb2426786b91716e47c2ed0713244c8b0d71865f8294b31712424bc4395d29254c9a87713a2444a9e67b83052b1864cc4ac4da3242c6b89597e0b74ac6190b22c30497a0e16e89850a922564c83ca2a2a4eb)
(k 9 31 0xbb16e468bf2ae5ac498b73acbe8cf09941c234f31663a450d3d0eb4c43acfb1211522dc5985da2e978f713124430c870c3504b290325a12b0fe47c4787b1d65b92f12a40c6785d2424d4628bf44c44c264eb42c2dc344b31031a2618bb0aa4c4758794542cc5a87596e2ec9b11f0a242c5f89d27a44c798992822a63ccb72426b91901e453d133dc5392d0ee4ccb72822541e49091f2cca58930e940c144959712822cc8501fd13344749321667d85b8e92a43ccb510341c4848f99e1f62d48395325640c2d5134bc3cc484b71522144f8b53ac29c33ca945c3ac314e916a858459391592764e47da421fc9a92b1662425b8758f347c4bca1a9622e4d46712d2644f49992b3a4c3058d3347c19d3913612a8388b2a64f4cc81ed2f45c8c85b8d5879ac6af84a90615c4bd0733290826cb720e19d2d1212ccbb2945341764fa421644894926a71445cc10fe11a688d7206342548b50a111f294c314e0790d57513b29a678458d11525f818a528ee2ea549494bc2ed4116614a29a629490c509f484678f24bc6151712f4d42d46baea0f23083f8e214a4689a92218c0fa50489b4216e6b8eb18a5485a8a92fc314b308bb4231459897a424d4a1121022d2b216464a7b0a20c9e8930eb164850624d4565491861c445c8d09f0a44b89088b2844882c8b31f4c117416e528bb1864cce913322e504468b71062fc4582349f0b72a4eb04894ea58529ee18a8589712126c295130b7085304b307498a3085d8bf33c315031a42063149591f2163ad490a70e44d85395233c528d10c105d5244bca91a25984ad1f1162564f96e08d114f72651d)))
(br 71
(k 8 26 0x4f440c938c350430c7ba6634449d0b15947c969320c426c61a9a4642c9210961325b916464a793322e4bc3e93920e35c508590c51842cd412550722c938a113a2441759933a1649e82eaca0595353930c22c67b0a25a4c89096a1d233c8c93d12e41cb28d716a548748cf27c30c9692129c30cb715a15247c599270b346421d0708b27a5b84691f16eb88564b316e2b26185912a25c5497d484d12943ac60a920c345c548254eb2161f43aca907d26c5284d9160c15f5190c10c44cd4d2cc1164b942266464a713d2323aca694113a55ca393b1423ec979ee5944f84d8a953c3cc4299e2825f845c870be1665284aa9229cad045a4227c5496e6484e9071361272944d9a21a44a94911a0fe22c7589b14e1664b8932ca6189094222e6b84c9521d65f9470689862ce528d71273ac859132dc3ac1fc4591730c7b8e914e35c508b717505)
(k 9 31 0x35c748ba47c899d21e69589da421d25487996a2be4984b921126684ba9ae1d24d85d4c345c25c3c94e1842a490a0e0f6684870548fa30c3d86b25e20c2f87f07e26cb70a0a726882d4670d26794a12a1f4618771ae26c688672440d2548921c41a44d959122428294909161d26183f0bb25c4d8530c335c24861aea2b20794d430aea20c4b89b1865c42494e0a64887116e2145a98a1525f82ec6716e1166184898a16e688bf0c614c4d8490f6214388a21a14e42be9c96e41c3e89132a5f41ee52ab218c4d4a91ae25c4d8cf17e1241a51d0e25c44a91a16a17e2e8619262b2678911520932a4c50a919e4586284a9865284d8c30be1f49992f22a49c6b96e17e116618911061f455c839431d63ec9997523e4b4a712a4e54912704196e4b93f2962547b87b2063ec7589110e33c5385b97e689320b709930c5390b2422445dab26089c8d717e0b72949b10e5d4388990993442ec910a933c2945b87f1d23ac5d93926a22cc30529762fd1702a92a3ac9589111a344859272262fc389828288f86b84bcb72cc7982d29a1a4438528294992ccc51f6a097d1824f41e53529216e4689ea3214a2fc6ba4229a22c7d8931828b8a7097127294c308b07f29c3288d2de2443ac898932fc3ac1f5271f644cd70fb45c675350d725ca48999271d62fcc30748972cc3d0af98635c8f92f29e41c4689b1d22654b1352a40853acd7132528608909667ba0a0429824992a0c313f2cca5132818a08b713e2cc5087d12a1649e92126a1c46096a14a564549410549664c90718253c5f8b53440925346baf60fa5088711a1e4528819320f67b94f10a2fc1167587d12e49c538c32dc2dc9f3249d00a540d2f04194a4a92711d0c6574a48874f4294e92ec474a9226328990458d64d48f89aa7223a749312265f85d96e07f2dcd108b3043acc90bb11a264648b71a24d89f29a2ccad)))
(br 142
(k 0 0 0x0)
(br 169
(br 57
(br 117
(k 9 28 0x2de282414afa260a94cd4f1392668388c9a22f42a47f0b33ec14e27a062424cc98a9609923c59a761f65d83f91313a1a22f44c94e55c59a5627644c5ba2a0d753ca19392d626caba4628690a9e504ac9051461ac4786ba1652c3b899aae4449d85387716e9585752b2cc4ac8889da42bf8998773ec2a453cbd40c50c2ccbfa567b89091922a256598a1a4628c9d890a16688a7864a428382dd2b14316e5388b16a3244acd130623c3450b0a741c6b8539071aea58999f62864389aa063dd5f27c2be538a316e22c889150ee4ec598fb20e4cc969572fe618918958b316a48c64846986888b390e65489851b06222a08919ee18282899a0e1925e891a9222a2f5391574ec4e5212fc2dc599350ea2f4a69393423dc629671112644f4d714321c2cd8321614e5649ea7652427a5ba3225a4794b12d4543150510544c2dd0707d25a4d49c88f27630c6891520a90a1e1662265e92b29e1827d93304f24c3cc970a31fc2cc8f08f10a878a192b2465fc498d713644ca7a3214d30d0707d29e5b8a48d5a564c85196d14a3149a94322653c4d8918a317e3b8b540c3eca90fb3dd2f)
(br 107
(k 7 24 0xcf2664b46191911e3ccb72a53313a284a58b313e3cd1f1361e67d8358c928c4cc99054a3e468608fe2429c87da0a2428386a48c9e641c8f8931364b88f8bb1334b511098a666142a53d2ca4147d94330e1fd170f31462cc85a2616662c3a50b18652c4d98720e216a78858c350cb191343c4b443d1323e23e5d8bf0fb53c619162d614153d0b18633c4d50f1334e4838a312126c4cd4b09aa62468889f62645aca589b48c33c518fb44d03)
(k 9 26 0x14f23e1468c8f30b74cc9c874a2e41c4c92b08b29a4b8598bb1053a4a689926623c83a1e0993ccf70a914e19e5aa0627a3ec4e8bb0bb4148b94b2823dc8393919240c4bccf16a5944bd5521413e918a6a5e47c99842d55266a788f92230429a95a2226648cb194b1821fc9792b16a9e888a7213d4851712d594554b28c118a47cf70b54d45048889aada2dc64a2a2423cc888c121628d034c42be45d3126a3dca090519248c5b88720e5f84bd3309911e8788b10f4e4818bf0d141c1e44e88d1928b86091f45443c9ea5a2fa4d4fb1212862a29c93d28225e88887a2a2768388b07dae6a584e97e2ce4542799f17a4d4a592317643d33115266444688bb21e41ca1a3e242275175642a241c388d143c1dcbb2662fc4588a92103f52c979192825351f0b761caf92d4ac304538819e622c598cf12123c8b8bf2222de4445988f256a189996e98853874a0e1fc9c8748ee1766088796e21e4784bd1f21e4ac6892316e45d332f60bb4ac2dd0f5ac45c5ad1f2cc678598bb16c26655c749070ee1fd2b22e182689230b623c4b0973cc47c919392567d883a0623e43c7d96b25a4e479967206a58a592b2fc43c418bb0ee16e9688f91e33c9c9031032fc79916b183b83b8d60ac47c8f27218c3f92d23258c1ad5706b29c5b8999e65ec455070bf12c919430950c615c679765198614323d4b504e920653c8b89919257c262a59e61667d87b9066789b0a8a0697847aae0cf4bd0f09931448c9797e1592fd070b311f52c7d9821323048f8f320e26c2b8a522c2351109b1f64985acf70c9126878f318b2f68f87f13628c4d5632dc2fe7b8bf4ac23c9892b2be324a792d14320e2cccf42d13)))
(br 93
(k 0 0 0x0)
(br 71
(br 97
(k 8 22 0x1d222c5988ca1e62c3296b2b645c3b822d0f23e4549395b1ac43c5192f2b6234a191526649c890961462cd4b0a32fc52c4851316e2fc7f14316624ead8772824c4998bf0ca224eb08b12f3ac9d8b72b6838888774f4a09392625549389d1165295d22a24e5a949127284254a704592a4c85a97e818468892864b43ad513ec22c29a52a064b4444a31033ec8794326c46425aa2519470a352c2fd2713b4b41365a8fe0b51c48b21e0e24684d92e2243483f88b0914bc4d8e905928c224b510f4b4a512d1164c88f90f0860d24b9660d66083589ea965384d8913ecbd2865189123224e8f893a664e48b89907929c41cada0643c2949715b1d63f85e93614ea584e8952fc1d4b30a3a0e47c4d9162d640c4d8a745425cb70b33ecd1)
(k 9 27 0x9d8b52944d84d92e27cb31a243c4c47d13d4142b49911a14643898a063cd3b2fa5ac508c13164bc7494b0d655c3f89713640ca1a4e1323dc828c9276a794712116647cba9852322d482915058d1f3cca190349c49cbf0a7a4e264ad8bf20e4d99e10e2fc4d94309717e998f31f625a45a220799061f4a78b51f61fca525a4545190529c4ec9e94308b3cc9887f22a5b89e8c15f49989e94e57462a422fca096b2ca17a938b713223449c999922061163f92745c484fb1214bc42d2d096a7629d0f09b414294a3060a064b4978b7146889ae14a264828c919e2168b92116e4b48784f1a23dc598969f6454930568a50ba99e5192d0a535cbd12615a4685f98a3046485f8bd3dc8782e9160bd3dc4d90f1265b85f88b14a324968b712e8884d8bf41414a9687d2be4649792724225cae89316e43c294b51052225045a96b3144e51709b272304fb0dd8fa6784c97e25a21c7987d3dcb344c40c4848b1f6594888a3282216a48a71492648a89084f94e8284c9112d49688a9411522b42fcb50bf264d111313d50c978858f3266a69590f36141e68c98a43c3cc979134e4574b509098a5b83250b3047d8a097e12d2b26889508b3242e8608b22641d4b709d295110c90792651511913217e9988b14e3ed052cceb))
(k 8 25 0x17e24e1113449f18a0930ee214b31164c8979f67582fcb31a222c4a92118a2845a89096e898a325e254909230fe41c458fb3ac2cd1314220c7d09393e9d86295216e4d8348c52764cc938990a93444891a0bf132758f30fe27c5192710645c5548fa266484988b21c2644389f10531497049cb31d63b88512653c9d88712e1fc5a8c90a310a25c548b51924f94a12b3ac8c92125a07a9a89a9523244b94e2322824449e8e914f20c9a97e3ec3e89b13544c29cc5135127444b512f24c5294d40c1325b88190a1661dc5093d246154b88850fa608950bf4142dcc50b345c2cc898a329625c8191720a3a49a94a0d25389a91a1522dc538a317e2062a4993241fcfb135096294b535c304254bf06494e9a85111a1c4254a10bf22c05e9aa2214e9591707f25c28cd10d226422ca50992061d4908a52d44645384c8e2598318d114a264598a123e938598472dcc3))))
(br 183
(br 93
(k 0 0 0x0)
(br 78
(k 8 25 0x82845853966504ab8b53ac6186927a48c4d8af2dc2fc4a85396617e459230bf13e4685f95a9a88295218223482a2e15a2342cc4698214d234c320e464d11171a243c89891a3e4149907516e968b3216464c49a23dc8789911627c44ca7a2e22e464c50f34fc30cd712e27e8386196e0399862bc4ba9a11e6286b96e29682a4225a9384f8b720e1ec8995914e414850d12d4166629d252852cd10691a26190b0a726c3b88d13229426a5f82fd273443d92d0fa2946290b12e4f89f9f61d62964f8c31220f43289514a2643a8850ee5189f94b22c30c4593f14e8b845ca743c28cb744430c60a920a92bc9e8fb11644c1ec549ae14e9a8990a74fc21c4fa8214a214a30c515a5643e92a1165f89a90f30644c9394d0730c61147b1325b4c30a0a6a22d110fb2763cc858eb20e4cc9394925eab8538459861dc4f90b45cc9)
(k 9 28 0x798ae89793b2da64a325c4b393111a43c174c31070c92825f4f32ce4bd1508aa928285e8a7a4e42cae9675644b482858d151164b4ba8f729a50c9797b2f4fb0c90c92a45f49920e22ceb1472b21315750b296414578f71862163b94f116186838eb25e17a87ad61861391527585f95930c4e53111aa486494e8f8828f72dc529110eb2765b49e9470eb43c82875a222fc30d070eb276ae859d1f21e7b89d9f62f63ad1513653c444af0af14743c8fa9222227a87ab212d4ed0b0b305b2dc1fd0b1223ec444eb15e2b2c78550ba1f6c28a549cd10a39ee305130890b725a186ba85513e2a4578fb2621866b830ca5254a784599e08d4bca798a3054d24e0c3294bd93b10a4c45a94f13e3dc93a8e44c3145a8bf16633c60a161843e8772164bc4297913e2a4a50c33ec9987925a53c5786512a29c5f8c11a42dd5d22a09b294ac85a8ba28c51c8b16625e9886ba163dc2952d10b2dc2954f17d49c28e4e57d44c27ab891925e1a2a694f2925641a2a692a4e53b0a90d72dd5d10b3142b25785d45451c5b9825e82cd270d494a1c43c9862340f26892a6142951929e284549070fb2bc294eb045a0e628bf18224e50c3ad3b2ae30c1996e23e3cc4e54331e41c3b94f216b589da8e8283dd4d266654a394f21622c42d5d08b1e6969270a8a5e2e88588b22653c4292762411679a7a2663128c88913e2fca78b74ec534529072662bcbe92d6144bd1509f1661574553b1161f685985304c94841525980ccc321e284b38cf29629c6b84a91a1dc54a7a0ee448599a225e8c84c9162422cd0b12153c4cc939132b4133314c341c315111393dc0b63dd3d0cf4e4908ad1a230417460a2a1eeae8ab99211aa6893a1611a889f60fb2bc1669ea4e3dc49d4f11647c1925796321647c548b32b6315133cd17)))
(k 9 21 0xc5099a2e1ae909232a429cc112128c2a50b2262d4194c309918a30c569192765990f0d72dc26a5c4228550fa0649e95952c5281591a464d113325e8883a91716a6895512a27ca7a66132a493b119294468579922262cc3f90b18a30c46a6a17b30c4c8e90ee27c690951661c4628fb21653c4f8f711a608b713321e6b845d7f13629c3b8fb27a234328d116a29474a424b8a91829e88d13e1dca78d10c51222dc3b89f1668889194622c4d8f71333ec4cc5b9d616685822cd70c13451307990b22635cb6a6a5347b8a927629438a32564348b71864f4c122626c468a50c12cc878af16a2a413e828e23a468a42398518b3246244349590c95045b86485ba6a4f84f91a2a44d4ad1d227a4c88b91944452a4e192464af8598af9869a8518fe53c1a48f0d727c24e8898a186528518b35041946293212a4d452a7a0ea294d106194e3446091a1660a3234c30fa5085995214e5688894f27649cae9211364f4ac8c514e1f4a08a52d503))))))))),
(br 121
(br 113
(br 123
(br 102
(k 6 21 0x9c92350cb69410ea5ecb28b50ee18525e5993329e8e8cb0c92a425454a26234474a48a92bc294ac9a21414749b057a3a50c5493e16682865a0e12622c24d2b0ee45d1b)
(k 9 35 0x4396648d1730e21c9a96f0bd23c2cc791355e49988d2942f53f07322c4188c91d24c29ca113a25e49ca30872a42948ea7617a8984fd7f11e21cb711325c0fa538598bd4bc474932860fcbc88d2ba27e5b88992a4ec999820fe23a5391b2562b443979142524474c111e50c2dd1727ea7890893a2e11e8985288b1fc44c6b0a70fe5e859a3a1c44689f87f226514b707f2845acc12ac2f4478a128651413f2a23fa3a4b4a28a920a12c4388b13223cb327629c9105251b14a9388328225c9995d11a23c9f94f11628c9d8b7242116898be26a2343b8b714e664bc9492ba4cc909232365048ea621750b75543288f2862aa9397a2ac2f4950955c44cca5155242548aa9165e42865ea9e44c23a2988d12621c4e84528228c5b8ad12e20c5597914226459a6a4c4af05ea662924cd1d2e217c4b88f2822a4ae88b29e23a9f88722617a558a512329a4144c899a3a2bcb885f14e504b70b35149893615e0ea2144594311e0fe528990ba112195130b7166156478d606a0b2428990ba0c8918f606b26c478e20d626c4116d29e3384988e90a5389ba765e85595217a22c4794122e174538b715415495052a7e4aca98752862465b88b2c24b41c91712a2a48c95d28214a2e8fa5142f96a15229a5292d2924d444d210c12444d89895e24e8c845845a26a284889694a26c438af53c2653b0c941c49c578ea2964fd1d11d414cb025d1727a4b4a0a8a2f4839231464848c85b88394a26c9585288745c9091b26a9382941fc990c24f4b707f54c2b88912a2444e87b1462342dca91353045683e97a5bd13127127564b30b7414d10468b52f45696129223ca189109b2bc599372320428a327e4ed1d1220ecae9391525e88b2869587914220c4b91708d136a28ab10e4c49f))
(br 131
(k 9 29 0x2ec2348e89915525e5349c92d2e64dc4b4a52f45044c92a132a18a0a669f89faa62aa23ca315d30c5384f8554ac95e22a4788e93e42cb59471262aa30d3b29e5e9791921cc2bc870b53354911d15e11349c5789f11928c49d1d13f4bcbd05ea4e2eca88c90f25d4a69052763346185f10e51497a6e478b72f6304ba88312652c27ca313a17a579451861e45388719a2952d24616a27c9f92a27e5d46694b2a6998730b725c7d0aea4e19c8e8aea5a1769f85499a23a39849a2615d2ed23089a7e4744f92e1115749790529a24ea297d2d61cc49ca519a24c4f9191fcd11112924745295322c1432ed370b61862ec9727e2b2ab9230971521fca793f45425d1d45c2549d92f23a52c918a925a5448591324e50827ca726652c58c9716321c2d48f08b2bc4cc9f88f15eb584789f51430d470c32b2414a38af33416e5ed1d2969181fcb72d648ca398f0be22cb789711e2bc61a260bb2bcbf853a5e4fc5689d142254478a912e21ca2a4e0cd254618b70bb45c5e91327e6481f4518af474648a724d21)
(br 139
(k 9 26 0x13714930ca195349c8e89f0d63f97515926e50d330b618649c9e8ce07f3ecc385b0c32ec8f09f11e2f83f87d9730fa51c8ea4e2a49bb1e0fb18248cbb30e2742785f19616cba88f0ce43861861a7a24221c5086494113a4f4b316a5d47f1434cc5480cc2359f1221a4b198621c9507f2949b89992127c294608bfa4e8e92e13e30d3104ea4e24e5d85b0ae13c2f8a491e13a99899aea2ae8584f84311e438550e64e4cd04dc9f28e24c259230be9091615249d1b0a50a72ec478cb2164aca195b2ae46c1594f4a195329c5489d2825b49a97529a7d8731432729b9870b633429d334bc5bcab847976898324cd25e4e48d8bb096292938b993228649d1d12744c9b88991d42c9a8bd2469f849cbb15622c8d89391e32cba91319a4fd4f11313f4844b89931619c2ec5592314214e5983f97a19c4193135e0872cc5f07f1dc47a4e13d28a9391353c0fa3ba2a0fe2ecc311527239830c17d151e49f09093e4dc918ab1824fd3301a447a4e9e8c346cb7)
(br 69
(k 0 0 0x0)
(br 91
(k 9 31 0x93a5650c9c93d2465c48a84752748449d5d05287924258d3715914a3445592d1760ae2791d1374842a89310689893a7a2853f1130fa688bd22a5d49187920a4f4c591b1fc2392b28624c50a9e09e9d89b8a50f24849ea620bd1f4a08430ce16c5689d15624c4b85289e474b793314e24e9e9211a41a25296617f1fc3b8e61212563e9392ba54c4b93f2164ec9f14114a4cc8a94d2e24141a29ba8a4f49d98b0d250c989211662f80f2484d12663242f89929a42ca0a7e54c1e49f0bd4142f51313a25a53c988e609e5189e839a264144f92157423a6890b22a18c9726c4848991e26626c9896327a4b49c9130d12ec85854c9949c8d84f11e2ccc302ad5316656c8a8cb24618c5d8fe46c5bd711061dc4790e1634fcac9570bd484554a31861e44395e05d94a1ac50a4e1dc4e859a7e60c5492b0d246453d2d22a5d455d212621322d44e931286464ba8bb22a4848998617a579330e627c82a6a27e5749a9232ae18c3b8af2561469691920a4842bc8f1214cc20c95a3630d47)
(k 9 23 0x55cbd1324ec6184c94a29e5394746cac84e4bd44c9689f0a74742f51508f2268c88c92a155544498b515246461a4217a2ec4f9332c64fc7da860fb282668c321c2cc4548728e1523b8c312c29c61819ae612c564cb36e4fc2d8989f62ac53d472269a82588d059a2a46c2b2599865444d8cb2645584695222652919090ab22b44cc5652112a91847a7619c20ca325a4ac554484fb16644d351472464d423c7712c12c9aa820991dc5194a5e825cc314a4ac1f4a31434cca793f19a2ad1d04aa6a30c5646723a6151107f1863244cc951320ec348a98d12444d83f94a16a13c3391d14626cbf8572f421c5294917c1863f8d117a2d4528b7a3a46c3389b18c2544388f0f23048894909a8c65ec9914a32caf03f92a54c909470ae1963ec794ac27a484bf8b319628caf07e34414657a3a21ca98ee13617a5795209b256a989114a2868e85726652c2f93b28e1dc23d1112b2ba4d4a3afe46d9f0a4a3a14a9a82f44f44491868a5651c5491b53c344a58658999769083b9462961869d8c92cc454c79561a34749d8d119c2d4b2a321560fe4d8b52324cc2acbb1222941fc558ad1768e84d8bb0bc26c5589e1469daa62468d89a8c92462ec9e8ab1324e49696514a2ccfb4bca749c10e3449a91129e54c7f26615d37))))))
(br 141
(br 107
(br 129
(k 8 25 0x519472a642c3d97f27a9b94d14b2f4a795322e4796b08f20c2392327e0c64386183597a6989fa8229e8e85293f1526482949b09b1d4918e927e54426c9d0c33244683314221c458d30bd0f62845a863115324618d329c314538c32fe3a49e94116a5189e93126e34c5fcc32824fd4b1fc2d4cd03c94e608618c91521ec4e8a50475b4859192cc27e5988f16a34ca69411822f85148a99230c238b894e29a29d53141264858d347c4f45988c97a5442854d12311c2a5870bd23c8a88d0472ae618a69922e62cd4515742ccf)
(br 139
(k 8 27 0x5c41c88d18230c5f4908d31f64dc5e8a20ba44862ae61a4c492327214a0cd1dcc28952acb88c118652c908619120ba699231666254d0ab11e4fd4114114f5354716f121474b194128a5a4b296e12f474748b72641235d54f3242dc34c9ba425bc918a2a9e49c595391d2b088e84296e5ac474a52724844a8bd28e48c2dd611941864aa220af24e1746992a51446864a5e3a466855ada2225982ea3a2dd150e90d61e43197110e5042e89d16e5e8d30c617c509492e221c4e9411224c85b9825145a83c91629c10a4192713a1ec5594a29e54c4a98944465c9399226e4785b88b3343ec9398629a474438990fe34c4581997a4856d1272cc2bc5e8c94bd3d)
(br 144
(k 7 25 0x1821166184fcb719e4f461854a5e3dc9ba3a0a530d4d1571ee2144e8ee3ec545935c4b687534234c29c5a96e1ec458428b754c4790b03d94a9d8b8b1e26e4bd7d0baa5a2e891a9a13634cfb0b530e14a9694d23ec489d92f414174c32f45f48292a186266266aa97a2265a8a70bd4f4c28cd28a414bca8e2324cc4cca908b30c3d8952164bc9f826d513ecc9)
(k 9 29 0x49cc914a5c43988b152254328892d6116a693b2628f85a87e2625cd7f0b352ca38b7b0e1135042f4b51735acad97f28e47ccf022a3242c5496d24e0fc5a9630ab47c7b84d8fea784b4ab23c0ba59a5e12a2acd315725e7d8226a09320ba2344c8a526e58444d993025a450539262534a29520ca19a128b318a3a48294527a444609161951142643aaf253464aa21412a4989391892345a90528a5449e8b2272544cc92326e3156b0cf3ec2a49891527a22a17d6b20a3056d07494b2d2bc9612a22d2174598b711a2243b923504989391554448293d0cd53d271a62aa0c5554a28a0a4e224c927a5c48a87520a4444685488d334608d316a4a82d45b89ca822b94b18a2493729620cb58b52da4c820c852344884d952294114428ca28233c7494b09534dcb0b3055302228988e2324a682b2bc1142d02791608a5a8912ac20a475971bb1c49b96b16ade88e851d9722d690a091320acb91d31e2d46996d0ca4dd750b52828a86988b16a478a69234bc4c41987522248ca38cf11634cfb2f53f0c509ba7e65c628e934a42c8c93912f1cc5b8d322a5e8a69413343c8a08af2a64a8f71469982ccab17f29e238b70c629e418cf08d3ec6994e1132f45592708947c398a31a63ec9798612a324174a908516a2bc3a88b2161dc5f49527228a8296509634c6293220a2488a91e10e4754d0991f62d4918771661528e95618a33c828c94fc2ac648f623a0a91f4c919a2245a89112334c324cf0f61445b47520aa0822c5d0fe6183ea8e2160c657877234147254551325048587d14728296937189216c0854a9a28e28e55922232598b5a621522cd150b6a8eaa81fa3a28e63d3f09fa5e51cc787d0fe2cc4c84d87611a678b194e0ee32e978e612a69a4609518a96905199554c0898a2a0ba4fc4a8aa4f4c92f549))))
(br 123
(k 9 25 0x294a08bd47c47c8f2665bc2793d0ab53c594a71134ac53d1d2621a22f5270d129e668a781fd7330e57ca50d656d1711721c5cc22d172be4849d93316a5545e90523a264af1130834ac9b12b17c918ab25ebe84997a18a474a513d0ee0fd170a5344474b71275bc3153109b4ac6682f0a724e45ca08be2824ac4c96f2e28985a91718a1d49392b13212411c572bc5048284199a478a491d336534608529a21a495a6e0a694a2d460931292a291317a8f85fcaf85f49c4e457d4144c8b94d0bd16e8e8af8a927263c3492623e24c4c89b29a57cc105f23e668b98a525657ad615e54c5e8a099a4ac5448c94a14a9085291624e8285252714a4c8bc91f44cc908ea9261ca593d33617cbb9412de23a9793119a45c68a465981664654126e166938d1524295131712b65948294d23a4bc9d93d2924c4b9aa623a4152109b931524a993b22c524938af16e24cb98e926244c4da9e14b2cc9b8ad14a2da989a309b53c5a8a12d69582cd4913b4849b93128217aa7859aa617a54c7357ccf0579413248e83b97a292324b311a04a2bc991213044d88e94e2264984d921182a381924195e9581fd210f6594469271523244793b1465285e96a127524648953344ac4596e11e44c908b514e57c9992b0ab11ea7aa608f2944c8a73444bd233ac2822946488b11d29c294d113d45c23a6785499a91852867a3a9884ad1d2f4498528a0a3a24c9b2cc23d4f2ca4ed03)
(br 103
(br 129
(k 6 16 0x55caf91d27230c9d93115752c0cc618ee126a794714723c4bc8ea4e2ae52c49cb51869e83254b29c49c958a734c47498853a7a34cad95f27e27a2f94729a1dd23)
(br 104
(k 7 18 0x1215e42952729a4ec49d1d14e2265345355347ca5890b161369183168288f16a29d7111316422d3b23e49d370a524426c93a92176484978bd20a52c9ea7e14647c4d9274ac21493889aea2944894508b2d4498ad91e0a50ec2ba76598a38a6a8a7d84d85291e47c5d8a711d2444749919114e598b5a8225647d110a53ecc3)
(k 9 26 0x1922cc2f4c316a5fc7d8a72ae56c8f8770b314e49c5188729453cbc95b32229c5a9650f2534a288719a4f4b703f966a596b1a61a6a38598c322c29689897966ba89e92f475452cd0523a2bc3c8428ee144448650af23453c31a2a29e5d8a78cd1222bc950c92b4334750939924c821c4695242d6b12d51c2ccb51861522a6a79472ca1d456a9a0c93349d9470c949c3a96d16a4c48e8c35044c42bd752960966182894d1925c45d1471dc27859ada29a978a5a7629e4dc7da7a0c926c6b0853a429eb193741456c8289d9d22cd1d2f5490992462d45449d91628a7d89311523a414a687f1161647d90e1262956d08b23e85823482a8228451cfb19a142498a291620a2354d0bb1665b48aa722ee4c8a08774c448c4da3a11e5a836a8293b19a9c9310b5474a52a4234668a51926145a8891422b45789b27a1132cc992dc504989151315dca38b710549c49c9929a4ec53c5ba3a08b1d2a794a23a5a88994d47cbd4fc50462c9893655c4885d04a966888af03f93616a5188b5ac4dc64b4613726d4f06926e5389b9861862cd4b16d0c94c4fb05084f14e4c49b15e3a42624598618c3589686b1d222c8a94d2da474989460668f851a961572bcfb15f1f651c930ec1fc2f4a32623a45289329647c338b31f62382dd4129e26c2f8a71f630cb59a61d2296889050b35042cd3d28a0faa68a291615e7d93113110549c8999214522c5ea3a0c328c5b99a2488894714e16a2f4a99f631e828af9862a2445a30fb29426c5396e1a6b594107d28a49c5189107d30c898771a614674a6e32a5605295f28e2853730c4dd311454ac918958b70c34dc9199a2565789baf214ebf88fa762e25a89b89baae8e8b18b1a9a166a28cd2e255c439791262dc8e8a295248c64ab627a4746493f44c5349f92f0a5192235450b35b4c48b51052a46185297a34c919133ed21)))
(br 91
(k 9 27 0x12d1311762aa9f97a28a68a261e4438958a79412f491a0a2629e83f90b2cc4145bc519664f49193b28e1dc5d8b5192594858be17627e5a99110e1e4829310c234cd198b19a3448f1652a657d8315f20a6189596f29c53c4795f0be19a3c91113210a5393b166282899690ab96604726c22c3f8fa2ac9c9a25944785488f0eb13c44c2a4eb1dcd5854ab64cccd0cd15744c5f11d29e1e49c86b2ca314509ad2622d4529132ec4288a0ce1f87f2d26a4558b316a1a41a57511d294478ad29a4c4bd1a69f84cca08a0a8a4c53f0f25bc618d30e629d830990d1a3a5ad7126619ac588e933444c784c9862ee648692ca504358a14f44fc1fc5e8aba7e6297113f2a42944e89914e598429a22b449c3fb1620a2f89fa7a2852b08599a3148990e0be2aa4ad4f06b2f450931166518959a330e284989130b51315ac279134fc1fcb313f324be8aab4251c618c788b23c9d85f1a290a6e1955541f49ba0a5349693103354ca289f94a0bd44c6b08997a2e822d3f0a520c6491131e23c2a55332a2eccd1895e425666a6619a5a82952b2761526694617c2942ad052765d49682b9462d45e8669522b44451321619aa08990cd23cd114e1133447912d1324e46692b30c414669912a6454989551060c44fd9730a2b44152b09d5cc558348ce5984548284599a1953f16a29c6190e131554b98a727e51c689372166143450527614aa289daf22f2c4896a262d52147c4dc3164791d0a92169893f13717c91973141314cd13d30c3359f062a6e438528c32cc174bd1370b34752113d25621c830959534f4a713f60d17)
(k 9 30 0xb2864861a3aaf84a98a2f43448f27a1928f84f4909f640c688b30dbabe9b88b9426245b56b0c54742f9232e65d864aa226288846a761865151908ea5ea78a90c31265e49088734c5994a17446897a9e0fcb58648a4a3a4c52327623c2f44f32a1662f88b8d20632956511d26453c9109c94a2f4fb1a22fa5246490330c3254714f4444bca798334628c4188f186a985455f27a9588e9a647d27098a9e3a49b92b26c1524854530a5c4b28d12c24e49593d0c95244d97d13b4444992323a51ca78d34142faa492b2e224c9192122275849d1127621cc2861a42474a484b13f3240929587530a5c4b99632265f49d93f1f613b47d2103ea7e6497a0954ac6311129a50444420d1f2f43d82b9865f44e521292324b30b30a32f4b58b5132604c585726629cad9310bb4848e93b2e29188e8750c623cb189917a29c9d91324c186af8c910e4582cd3f0c94ac9089315626c898a7246758324a691120a8f93b2d626c89895a4e2a42a54115f4fca597926648d471771925343a905132294b885daae24e8f9111261d2438b5116116a392b19aa783150522212ab58b5a7e5f44f5232e6072ad882ae221c538fb126484d30c50a530c6989597a17cb185ea9e166b68c910e1269786191e16d30c648d33ec4f45696130a2d48ea4214a15f4c493192234a78ab5cc3ec598c933430c2625998a4f48b0a51925486693d09318a2f45355f3ec9983ba4e2725989ea462a4625211a6474bb45caf)))))
(br 85
(br 123
(br 105
(k 7 19 0x9b09f2d417a9f9371dd1d08e93e4d98a2542466ba0a1263581a53f4842f47f13f2424d48286b29e2d4c10c118a5389392340c2de8e9030c52f44a88b24e9585a92123c23a5499609a8ee6fd3f2b22843983b9162d4658a735a65c47a3e23e8b8b7)
(br 117
(k 8 28 0x132a48c927e24c9894909d5048b2b64bca592714923a4c96618a998af11f2544dd2312326c2a4b50933041a4a711d29a46418a99a924142a4af92d232458b515e2545388f35c4684c88b2464f8b714916609654c4dcb794a2bc4f98b1262dd1d03729c2b28f92d2daae97d2c25e8988bd53c13618a9fa822944c85e8a547c22d4f0872d42f49515d23c2cc8e9522bd1317d07713727eb595f1065ec4dcb314f27ea994722c979270a997a5a83f8c525e2349904ca46828a9a6612a2f4a71a71454bcaf97510e8e8a78a72dc29cc10a727d3509b13f35c59864a3e17a2688f07f0c226e4592d2942951330a5142f50516b2bc2855b15b2dc20a539825e521)
(br 107
(k 8 21 0x6494d14a548264b34742a5232a24141a459a320b33252105d2ba53c329531c422ca899a29c4d44c9532ca53c548892d42a4184cb2925786592126c32c9f91a1920a94fc448b30c28f88d136484538b52542828f89f96f28e2fa9a8a513658423e9fa9e23eaf89aa325484aa5e0a64bc4d87b11a5789fa0a29cc5045a4247814c91a7e2bc48d352c22244d51920a29c479211664f88f82449b8a6464b092712a998a9b26414909a91195f45f4a511e23a2945983a91e1c48f92312a5a8c096b12623c6489f0e64843489729c2e68f93f0a623c4f92127a1744994b28e2cc8b03f15e1cc4998f07122c4691913f2cc6288f44cbd)
(k 9 39 0x4fc9e8d65e92b10632444ccd16a49c5b9372c214a418fe13c8c93520a0fe5e95d0962741c43491e5981c4b31524d85a84699aa08a307f28a20c730cd53c2d45311314a47c9892f28a4dc2a48299a40c97045c7f23223cbd0d22a48289b14a4885a92a17a45c5a8b72b223c5094f1064c4a29130e63385a9192a24b4a68b72822a4ae93520a2344754f21c1528b92717a5448c93513614c828ee17a2943885293a2848188d12a14c5194f16a1ccc508ba2623caf0a50899066690524212b334c493d26a5048c96616e5e88b8b312c23c958891662b4a4a3e1ec338298b325c2a4528ee22e2bc3388314a1dccd9650f66483151d4dc1fc9104fccd1190ee8f8a50c944c4887b2cc3358b11d19aa594729e2bc8709090639916037334ae8b513a254828a11364d49f09707522e126b595d29a26c871422745b8911924144693129e1cc3b8af30423a529451664bc27a5292b20a4289713a2840dcc119216e9885e8e62544f8911365384ac9f91715e5ea660978c522e1c44189d26a9f91f2cc5483b91624e6489712227c4a94f0fe1cc5793209e15b11213c4c897192584239130bc8c88f0c511a2649391d2bc38a2e0fc3f9050a615e2943487f1364e46696f14f23aa688b9274c43348f18b2726651f066a66828bda5a19aae8398cd4ac4d56113522e4751316f25a47d3f2a45842bc2a4a51428b85328a4145aa4211d264474be92f504a693530e1d421d1711f5ac4743f11923c21d5d0a53248296611d2cc4d93126645c8f83d94a0ee0fc248a112247c3f88b89e9788f29ccb))))
(br 107
(br 94
(k 9 27 0x4f44f11e2342987b216464474672fa4b833b0e216a593916129a2c2c491127248c898e90894855109fa6652c9a913222ba8188670ee8f8b712727e2d819c972a427e9093130665c8296323e4448e8fb12e24c539192164582d4338ea266c99312fa12e218b72968a842c24a4e2929794d2ea2a48a85b26654c178e929624e8fa9e27e2a4918392664f818a5748b25e9f9132964cd2d033a6647c2796b20a22c909131cc12a5a9332a61ec54c730ee4844284296e16e5489994e2a24f88986485d47ca497d20a4848889322ceb09520a25c6189f2421cc5482e627a2e4584a96a11e52c9091720a30c6b0b70b54851f34c1354cd171112d49888ba821c41ed4d2a2266298889f626ab28bd9d62424581a4418714d4a6a7204a1a53f0c0a6a49c47d513324c43d08b0934fc909314b40669fa2a47450445a0a0a55345a9411f611a8885bae216e4bd350fb5443a44787b1f62349e91609e23cc794b22622c8b8b51c41ed1508b414325495bc2343488f22a4145a89312a2444d9490ec4bc4fd211d24448288b27c1a41849507b294184b70a60924695108d22c77052a425047d9511214bcde9112263ac8c90512104a464a498d08ad292711122e8a85296a20a4456d5f4af)
(k 9 28 0x23e24232e264d32d65fc99890a3e23d1725a2de5191512e3ac9392f07e0b08b74d46291d23e296458e92de2444bc4853329e5dccc98b2de1ec4c91d24e52866a2a8b89096a578429654e49b941332414cd94513754c8e92d1f63248b25e48c9383b8ce4542bd331223ac4b89b4fc30c49d1712d22c5a91111a28269813cc914a4c48b89f91f2963ac8998a4bc919212164cc1e91524e27e4e8628e61164b86196a18a69a6a27e4d8348a50e622c479490ca4f44489b2262649095e11e4886291528a2749695d2a64fc7d89b2162d4a08c93349511708d0e6919270d616abe8370d330cc792f14604d30c5083489d0e22649f98a0d63a4cb0cb27e0ba628eb4bc4aa6a27e32c98a220a645c20c8b3344dc4fd271d630d0513520a90849cd32424793e093a82a2828e4ca824bc5151f4fcc089109694b504978d248c53c52a624643a4529130af0a520cb714b32c4489391715e34c4a94b146468c091342c1f84c93e4bc22e2789f5f44bd194d41a45b93145415e4ca921965083ac579154fca48710862749699a1174e4ba94b26e584208eb28226c29846a4628ca4852a5e2668591925aa68a68cd16a9088f8a30874fc62896a2618aa485187e18a9785b874afa5782bd173342dca794913f334438c51351a4978a61063ac4399324e334399172924bc4b97d54c25a9f89313e45c8b13f2a6524c2a420ba29e116b99325aa3a09fa2623d61242214584af1364548f8979752961cc9191553c10499a2e25e45c898aea42332528978e62421f890afa12a8a86295e3b8b891709d4d4a68712928c9925481163b8eb47caf96127a46422d631360993252709932c17d4b1492a6178a9a1648c2652f0cb11f4443396a1d61f882a4208e538658b723e8b84e845abe6184b8cb27cb3))
(br 139
(br 91
(k 7 22 0x608a294a11347d3f1272bc1dca118a58c9f95b26e5d4871322745e92b0b65349e9661631fd1d11d18a534ac94f2ba504599d213f44c5792b1d24748b0bb14e2bc4857b29e14ab190b0be0cc2951d13d3a4a0a6215e3a4908971cc2bc748b32a649c4c4a94544c48e8a72a63443593728a49cd316311d2bc9385f28a345331271d24dc398470be1ac22d391961165484f53f2cc958548b345432cb51272824e857a660ea27e328bb344cd)
(k 9 28 0x6688e8af99a11e938a49929f8bd13215f32c4a8bd2321eca5052a4e3388aaea24e24e5293a222344c108722c52cb988f96654c3b93740c2262545f1a21645d8cd1522f45288d23e474910528cd21640c4a88d4fc5e97518222c4f0b513f1747484f17a1944686b11e264548c9043222344ba88d1524accd13740c4482f86211a3b89d14a3f8a58e60e932c5493113f0dc3995921613a9592711258c608bd12a4dd3311f34c49c59832a2a4d4ba9330d1132444478c932c908164b18ea5a83394a11e21c454772244849d09d33447c5993325644c3b92a2262cc8b0bb1a2699860d124424e2e849c5d4fc9ba3a12e4694d093996a28609324cc26449cc116a3149ba06182474690a91d2a789d0c526e698aca222f42cd3111624e4c449cfb2ec4c47324e464670e20ba448211761443494108a1353048d1272964c88f8e924e6982ea8a1a62ecc51352d42844c9271d24a88193a12a888468a108220c9989d1762553111e23e4ac8b30c484a7a461112cca78cb1524ac6186193a6693e04b10e2145a87b1d22f44b91d22c6094b18a17c47460a4e1162ec670a994aba86293a2ea25ccb0212628a83f8e625e47c95a6618a084d307f24e25c3ecbb10e1a24888f92a11a2f8c5135274508609920e958ca596f13a2f44a82ea424e45d92709e52833891142254a592723cc329c314b694126619a5652b2c647c19a5da9e11a8985e8a512a93832d3d29e3151912119a5482553d4fc32c3b9a608d5cc9089d29e2269384f85a9d26593123e0eeb184856f4fc3a4629634cc30cfb09507a5da6a1121323046908a18a4a94116a5642c8751422442853108d4841764a8773342645d9522de648be97a8a84c474963292484458935f49591f474af))
(br 143
(k 9 38 0x22c4cd03292234888bd312414bb1315ac4785d9a21cc21c81a3a1242723b8872849582948e9052660fe939a23145448d0bd124234771050ee6992d1112745081eca1254c30345032a6529192cc2ea12474a6a26a4584aa2248c5157737e10e8e8a111e7588a9311d6564c31d6464b694f2622846987718a1143acad1762a462c9d0d12245389516d0a246828826872d0846ae20a2a2828cd112a4ca6a083564989bf50417a53a4610e13a618a7132254a08d209a9a20a8689463a4df8a126624461899474186132688bb05505116246668474b314e344998730d2484458999030c149cc312741430c8d0bb48c1d44752722a7583ad7523a69846a721410724fc4a9212e21a5354b41d4475371754d41dceb12a4154d0c523a26eac8aca0a1762a45a9192562b4a795349cbb82111ea289a8eb23a49c9f93220a2b21cc3b98629cbd02348930c758a29663348e8ad1324b8ba14e1a2938bd2a634c54cc31313ec5697113f45430c69a561d629c438d14d474a224f8b19052066fc3a8a112714ec5825c4893e9993109d3349686713123a9f84b94a51c398d31526591312d1270761129fade4bcd184e8448e219c8c8952ee48c5a8c519a2844189aa224f82f8cb1125349084b246324528831412a4978bd4ac3ac7d90e25610675a8e10e4844b9161dcaf08717528a68852a72454195331535ec4cc534d148411a528be14ec0882a5627e4148e91624210e549d211649c9c91556427e528d222614a6896607322d3104ad3f344998830ee28ca892d10a2745049589713f4e48b0d12eccd09898b25a47458ca32de23a8294a574a09152f46984185e9464fc2f88f10e484898772bcb7)
(k 9 23 0x1328a91d04f9964f499a6a27e5e8bb1f60c332d211134640a932d772662f4909361232263ba9e27232d2b0d30eb10e1a2528ee21423c7523a4b53f216152758d30ce3148b13f1a44cc3483b226504298d12f4344730cd09e958548cd1ac23d6f07597a274859232563145089926c42c4fc899d65989988f22616a909232561783b848cb31054841788911e5bc5184b22c4fd0b13234c5a8988d63f85d92b1a63ac9994117cb712123a4ac3ad3329c8184bc4284697a3386592226c278a50c78ce8189baa62a2958828cb27414a4ea4221c53c478eb2544bc4782112e2944a87b15a2a25e94f09f32c2ccc90872ec4320a3f94911d4f4a588ea424bc1f62e97617c4b84f95f29e264989d623a8185998a2064d8599921665e84f3042ec75a5a10e2144a88f34c26421c4caa2184bd9372a60cc248b312a16664c77106166958893444149085923a06193e658954d409a5644c8b52569a8953ec1344b095444484c90fb2944f48f139246a4815d130a53ec3f93324662c4d830a9e5e8264cb07f3ec98a7e13f44cbe9612324cc4548f095524bb2bc0358be1fd7944c294b318a2845046891e4c4114690b33ac0492cceb26421c688eb13517ca726616a16623c4c91925a688670972946999616a16668859abe9584792b16650499847a7e5e8338a323a27223ccd2623ac958a118aa7842cb307e51c9885997a4cc2cc6891e29ca785b1422749b04c95231498895a66484af2dd27)))))
(br 71
(br 169
(br 136
(k 7 21 0x16e234538a514640caa85b9ae1667d91510a19a5a8c28b716a414bb0cd2b44b46b98a26e618a358c5697d1f62d4598bb0f22749691f0b518a35d3f0ea4a83c8b527a4c83358525a14e8a8eb3242dc6b9a61ae4f48391722a4b45b89693122e7486baea16e698bfa960c341ca304ca4e2cc9c8d744c29cfb08c98644c45a3e2724b4a59272a242c4f8a31662dca51272b4bd1632764dc8b91f14d1e45688ba7a26c9689c9d63ecd1)
(br 100
(k 8 24 0xbd14a0fa9f89916322c8f84da5e1e44dcfb09b4542a4871215246793f2a47b8791421d44e88514a4f4448bb20e6685b8a920e2644a8bd14a8b826cb74cc51814643a4e53822cb71466295242c529792d63eca789914e4f4a09132923143a9050f614e2945b89b27e3ec26c8b0a94b4bd13345c519ae0fb33c8f8871ee21452839a2e22c5189514e5683dd2116e7588391733e3ac968a31ae524269511172dc7d89b30c4648a8871d62c22544592f2623348b93d17a0f6569ee22e23875932116528459f60d21f45d94e14a6182652726cb3)
(br 82
(k 8 27 0x1ee5f44b4514b1937484b293923244c464908c199a2b45e9ee5b899a16166938cd8f61173dc6892121627d4b11f41449ca5a5e40c334538c53ac16e9092726c999034642799f2de276468a71195444644713326c3f97f13750c988b313747c2ccb725a2861fc75a4e20e4191313752cc3022d3730c8f897106518fb09b93145c9093329e4bc758f724e414428b525a4fc45ca69051322769393325e4fc968f71065e85a8459864f84d8972a45f44f8b542c30d130971364ccfb113334186909462c64ccb735c484688b51ee44c618b315b13752c898b1a760a89b1214fc4fd1f2164c430ca793916a6849895914293851a5a2065641a4bd20c47c9393217a1cc4b88d28630c4c92d3eccf)
(k 9 27 0xb714d5f4a1921276684aa899a8e44cac9890950b70a95f4a48afa26a087915a485270b6a8255489899932b88484a39452353d14727a28c568a91ae2ec655214bc26429d171892dc819392e230e978b30b24851514114d53d3125a2823144c90325e4b4898a716a22c599592422888b92112a5642e92d22a05a5a8ad1d4314ac8b72265c4a69171664c45d92142c33c618b325a63c5d8a096e5346685ba424c51f11724e4549e9315948c82544c85390712cc325a4fc564a5a26226a78678d323e5047d8990a62ec9989f22e4b4a693d2445644d91325a29c330a722c7b88b897a8e0969091329a27cd705109631628e25afa2ec1a55949c2cc4b5130ca14e6b8a910a2262a547089a5a0fab296a29a465851654c46285f51322e53c16d472628a83e92d2a2326a0a4e1476849e94d63c49c8a93214d35c938c51f62ec619151a4124a891f24e2a289ab22e85f5210d34548c92727e4b4564f74ec4c422c4b8454bb4fc3f96b22e26456a261166b8968e61ae998d31ee5b97a24e2c683a2a56ca185ea4224e4f85b27e22c7dab23ac22ca129e19e4d89d0b33342ccf71520ba62849cbd46441c7b8a90f72f44b15912125e2e97620e858938b5927276644af8a94848c9450e929a22c9f9452be5d84f99a3dd1f0cf1275651312135c226678d751d05))))
(br 155
(k 9 39 0x17a13f49d410cd061a0a4696e1164c9a1054a7e4d88fb1e07d2a22d6a2a7e858689d624e58c6995115a3a4a58f74ec2f4a2a9a16e9e84fd1f2b2988a6a5a282b884c82c65ba8228ca58f727a30cbd2760b718693a0a89849d135f43454725e14d20a9f93d226528898ae844cbd2ed270e63dc758a325e30c539920bba5a2ca5b8d312e2b4598d10c2a4eaa867a3e19a9984ba9a4f53f27629c61a2214149c8994529a324b893b1d68c84148c88b2f48592f35c3243dd1f20e23eaa9451a22822e97108d5345349f0bd1071d55912714e35c2e9712fa594a290727a4c88390b13e82853cf74bc4e54714f10b5c52d5242be618535332ec1765ba7e1524386194a1868986194e3ec5149e9ae2628586ba322cc4cc50cc3216a5a2e2b2af91911a2749f9872f23445a9552a250c548ad10e3a45e933136564a529e4442ed2712728c1166b94e22246453a7614d444cd0bd222698a5a8e24e45d3105aa2e2b45393b26449c8b919176858a294d4bc464eb0539865986b9ee14e0d64f8bb1ee8fa0608517a979332d64b422c64a8e2e29d826d77186192348ae1172cc518f719e4ec389271a6ac88390e28e5b87b8a317634c9996b22e35c9392d27c51c30cc9276ae85e8ac8fb4bc679272322dc9d8ad1a64b47514512a2949c8f71a627cd69a50bb5548d14b1195145193312f3ac514f714b15f6ad2710724eb58ac9071d64fc4584593e46454b3a16e30c4f95135e6682f55f2d65849c91a1166b85ba8e2c257d3b41521)
(br 183
(br 144
(k 9 23 0x51430c692fe1460d5a114d5c4678b0a4e1169e8b893d45c49c534af3ec3ed3b14d20e2d45ed45216a588ba322663449d8fb2a29688397f22e50c9d8a10c244ca28fb19e49c7493d5f425aca8fb24e5e4b58a716ac48678af2b46919e2767d8c317f5ac5c54714644c41c8b9134f4ae83596a16e8a86b8921f644c5b93b2a416a3e8950ea44c8a85527abe87b844afab684d8c356430cd11712da5647b833cd72dc899551c45b5272f411f30c5d92a45cc288b8bd2dc5ad451453442958914e14a7d85baba28e8a91a1074fc41c41d39286938af9ae16e10a52a3e2c230c68a5e32a32aaca660ea2843448d0a441c3453f52c22c5e8b751c49c6b91f0cf194998bb0a67d8328bd1a24ec938530f22344389517620e234cd15b2e2254a49421162f4a90d12cc3445e88b4645d4144f45ec6792a1ae4595908b5345ac8517b15a8b84a96111a32aa294d61457c5d5a725e234ac97a25a5ec5e97511aae8b094d2b2aa8578c31163ec8b8bd9272aaae8ea34e2f69fa2a08522cda98511a5143a91522413c4487b18613f2248b08b2cd0508b1124fc8b867966234cb12f0c612a8b8bd2264f49d8e628e4ec538cb11722c15d6b3dcc9)
(k 9 30 0xac93b2321ae6493916627c8f927504538eb272604a789128a464232b289da165e8439ee5ac22a49cbd41c4b5711195f45ed4d0a923282883ab20bd5ed1f0fb2a2514c79712b652c9c94d20a0fa97853a3e5f4b590b2cc5f45f4bd0bd5644693ea488f85d25e23496861ae24f4be94709b464d110517625a6885ea3e1a2bd8c922a5b8a3a2626652830c6b8a18d71d232ca79d107d27d2704897a44c9385ec7d655070912a28f86183aa4e4cc6489d15a4556d0d111349d591273ac3483a99aae94b44433c838b71663ac35c828992929c8aea7a1ae7d91314a4585e88aa0e2269d82647d99232c75a5e22aac82bc45439286939772cc2ca939592765294d08d2268886993e1525ac0fa5d97a2945994f414142415272b227c9d8fb2964bca38eb12734d0b0e91272f453d052863ac9d9752b63342953d1665b85e905276334978eb17642d3304fa22458444829472924f4528831f627d272164ec758b32664bc658cf34444cb593b19e52c6588b13e2ccf702d96e19a4184f9761d6698950912f489834cbd20a5785d8eb196254c915920a16ea09660ae27cfb47d3f0649861526b87127a266888a512f15f4cc59a722f64f4b71155644e47f083a66628b691642c5149e89710e2ec4aa3228e47cf712f3ec336335392964f54f12f23e8985645e96b1767553d192454564b2ac2674564afb561968c86ba9e444a087dac628ea489e8d74cc5750b49d17))
(br 176
(br 144
(k 8 30 0x5349988b27a514a38fb2265c49d93f10e29c6594b1ee35c32c6195e2a4a51332b45d91516a27a3dc9696b14733c3a91517d4bc838aaab228e24827cc31ae5c41a4a5152a697a1ee334b194520e124ba9131455648a96e28a4bc8a93d49c2ec1840849f8d25289d8ba24e4fc4e8c3564a496b13f2dc4bc938951763441ca8a14e56547024a4e51c1a52f1514fc41c8b2eaa185f52f31e574b58f75c5050a2a7e29a6b8a291a4f48aa2e0a91663e84a98612a8b8598ea2b40725286e12a298548b322e7b82485214a14a30cb318412d30c5292a1847d93b29c42c3e89d2a226c5b9270ba564790c31f64fc4e85d1ee8285295929a4ec828952f40665499620a4487b861a2e459921ee2bc9390513e2344a8b30e245c8a95d27a0e45d849030d15564d6893a0a35c9d95d1a24f4bd0c22a539)
(k 9 30 0x5e8c79868a89e9ae8b8998af4fcd718a52c519850ea8896d0d717aae89caca25eaa88ba9a544a288b16629a2b297963126444a793f40c444eb10333c7b85048a9ae33c5b9651663aca29172728c845d2f1864f4b288b1666247d95520e64858d2f4142724f51729a4147594a22e23297a160b32069f99a1054bd3b13912e3245194b16e5449e8eb2e24449d8f728a8988889522622a6a4454b592257cb68a52ca5e88899210716e9fa162764cc7589f18a42d2f048a0ea48889660a097aae9ee17aa68a49712228ca5a22e33c7b905276186a29a217a5148584a8bd2fa40ca090706242d591471a42f48191a0c5504a9081ab29d8a39a217a829510a914e27635cbd19e4642f49fa2a1862646691a132598b594742c33c57883aba8289622a4f89e89517a3528a8310990cc4688a9521eebe8ac8be1d466951232176828d10bd4b45d0670698612ed3f16629c5f51715a22e8c8839462aa2d46296d2ca56503141345110d729260c7b89d0f244c888889415749e8aea2e27e828a319a6485e85992e45cb2896a2222aac825cc9a823a46484ca0a44427d591a221d3f0bd2ba15268919186698ac8aa22257c9e85b2b23248a99a5b856454a2e5f49d90b2a241c8c8bd29527))
(k 9 34 0x45c459925c40aa9094a6242253b29e0c94853d117464288468e9544295030512cc3254108d34450ca78c516a4644a91749c2dcac8e244c568990b50c334c668c51212ec5b9130b7196334188d329a314534bb0a94b42c93d2429f88f9161522b4c089116a5c44589509f35c989211864f51714e01f41d590ad2cc15a4692114411a5b84c98624c968b316a484d123201f40c758baa3266c4b88f90653c9d8591f62b48588ba6252c345272264b434441c6112e20c7d87b0610e41f55924e194274458fb1663480f9d21a2538b511219f30c599872ee4c4968fb19629ca38d706125c7b92762c2d48727a25eb886895a9088b91312a2447490b20e53496a7e2a422ea697131445c979a32262b4a890b2763ac5b99911749c2d53f1315c44fd2d59440cb8861a2e4653315911642c9691f1524c94a14ea482745292e22e538bb0a921449c5308526c4484c87311945c4488535c33a9398a1764fc8b0b30e6568909d611725e599410ee116569ee27e0ee8b88b18a594b73245296e1dcb194b1f656ca7933122254658cd11f30cb88cf1ee22c648b311526c9e861a5e3aca493923235c8584a8cd04394e549a31272cc30c9b0c2272459751074fc2ecfb11f25e49cd148449d13415451172ea192a688d2aa22e8389920a888bd)))))
(br 78
(br 87
(k 9 24 0x4d46689a8ee51c7b94f22ea693b0ca5a4a89331362b5310774142da909555642cd3d099a2e4c86192f44c45c66a8212e758a0a3222e888aa8aa8e934a295a11132649e89ea2e2425555923222ea08acb1a5a5270751a64a8a695714e4bcc91351921d28b8c51662648c8950e25489a84fa0a08d32c668978ada6a6189328e14e4a8b71ee9094113312a614538b541c41c990b30934d513069119294a913529a2326289919a648548a3a4e3dc9594f12750448557266694c696903e95253d8112a52c52d1945c26a4c8939172964fc7589312a598cd20e484468c94f40b744d3523214aa68cd07b324488954b4114968b720e2947d8991924ccb8a22b098647cb691f19690a6a4649395a8f8cd1f64fa6616e7584f9ae296254f70828c34847d9195342d53f28e1354154104f94a2c88294d26a5489f1f64494f282114508c510651c6b8631ee26c5391a14a2d51308f9274d4b88e9135166ac92f0c651ca5865a263dc52932054af28f8b328e2dcb082a4a54844a9711364ac4d5192d23ec5ad4119a9684147d1320fa5293f15a26cc908296e3245295123229c5a8c32b2838938adb2a26aa08ca8731a435c990c53243dd4b12a3ecb491945c244528264b330c3985919a41c4d91928e34c4388d16e3253d08c92b27c255274456f)
(br 79
(k 9 32 0x1214145986982446b8349272060b4338eb30c8c9665c475966414488731ae14ca897111a464a798221c4482a08d054a700aa0a234450eb14e28a6a14630d2d08d5141960f62243a9170832cc150938d24381590552c28d0b0eb0e2398970f29a88520e4c81661ec4389112a224468d318a0aa6a5347488550435ca904d499054ad07506083a986254151a20ea43a6a1342c8790751142891928a1f4b50d70ea498598c33342824ecab83c9334d4a78774144d4a310a534348a90aba0a66866a7e2827482b2958a716655d273ac505230334599861d65388b4143a828a6a0ee23571099aa249c9f93712e3e8cc8eb5644d46916a90851429d3b26e5449994f1524d4a0a0a8c847d270d329cf7049cc34d4398cd45c3a466a5a5b88b8a7a6a186598908c34ac548ad2b229d310b30819861a86590a52c30ca310e16e668b7b122424d4f715741c3dd2d0914640d4d72fa3144d46593f0b74849592329e21c83897121334428228ee12e418758a3306c285b9663ec4848b9a21ec2e26888b26635cf703b8420d4c553429e5b8c53a424e224c31221ec8c87d1d2214a78b341432c5b842a4e1cc688c50f620c7494e12e234a91592d4a50cd33216e758a7166051a56ae8b549c4fc131054643d9310bfa4e28c3d9375545750314d15d262999991a21d45a91945c3346188320e4cc538c11a22b45a92a0cb23e22cab95b2863ed0512e4ac999811a22b48c8a329e4dcb691726240d350c30cb1d625c61905232294a796126e3344a8d127e41c51a4e5bd4b061a0e26e5b8e94b511)
(br 63
(k 9 30 0x458732dc4b8910c30d72cd051171869a8b51262b405a9661ec45a6a244750e6214c10c35045385998a22e4145a8a712253c4d8cd4442dca90b71864688b89389fa2e6b92f3240542243981d5210ee42c5491735cc927e24c950598349860ec3b89b0f64443a8831f64fc5aa4e234484c91166585b9a61132a49a93227e29c20a54a4e22e314d716a44469a0e119222538b334441c30cd715245c698b721c4648f9071232cc4687527e57c48d171a624ca78629210f230cb885116614a12a61a9a1923a8992824fc9e86291a1325a8e935c35c5999a8192111629c4c95248c3a88314626c888a526a31418a3343a90b49cb30f624c8188723e16632c4688998a3242dd2135c264648d70b72cc9705ba4e4c49e9532161ec4189b1263346b91123e16e83879146a78c112a34c32cd109585994e9393721622c4a9864bceb03447b15224c82897294a784b1822b44d8c90c932c5a8214a529c29c5290e282295370cb16a18c829172564c86291a15a6985148b1412cc5391316a1524c84c94a5b84649a8eb344a993729e504918b514e1a44b88720a234518994bcf7)
(br 47
(k 8 25 0x21c3ec8185b14212ccb24e20c30c818b519a1dc9715a11130ceb0d126c52c1dd031d659824e539964bd2310728c29cd309714a9f8598b525422c5990313628c699265985b26e284568830cb29c4387305519c2cceb0e222c22c4c92e16631438aee0cb265410a526c2848d146254699ee07729430c9720e1424a856a3e20e758a33241ee8988194a1ee4d852a4e14a668950773ac51a9e04ca264449a8a50a55dc859371465989b10e2346188916a53c998d30e65b830ca10ee1d43885113231425a4592114e5293f061a2642c9090312f3dc5391719a48c5c4a52cc265411351165185296a0e64fc669372de29c4386b27628c4d4eb2dcd7)
(k 9 21 0x1ee52848c9ba561168b89308519c1e96e2424b85b9a603745d330f740c4a88b8f712e26cb30b749c16e8b89335c24c5296a14a6882a4970c929c254c30c334435ca315a12a5a852d3512e414b306593329e4dc9d8cd16a29ca512e24e19cc316f44c30d0709915244c438eb0ce6485a9072264b42d86720626c5192620e918899331821d45192314e2d4619191352cc469070b345cd70bd2f0a918632c838831462cc234698c31464cc938cb1665b8a9a062542ccd10b89661cc918d31f63ac770529662dc2a41169096e1dc688c312a2cc971f613235cd351425c504cb1664bc518ce12e2dd1105492e08b21cb710634c618fb12128c2dc2dca52cc504628831862248d1192428389522214a30cd10b748d6f10514a1869a8951ee2a42cc670ee21ca31a625c5994124e3dcc59051965b85ba4616635c4eca90ee5445b91710322c4ed232642cc2a65996e34c658839862555509926e1d46694d12a48d2d0971532a4668eb2561ec568b71866484b92e4cc938d32dc2dcc3182206538539a22b44145296614ea785296a1922dcf712a0732dc7751430c4b8b316e8886588b0eb25c608ad2b214e618a30c32cc45c0a8661864a88ba2215269853a4624228c698f724e2cc3c8670e62b4439172665bade0f829c8b16a54c9b84b1ae1864a8529a228c2946b9662a628c7710348c19a14cf726e29e898770cd2cc5a93314e35c618a324e5b8538b70d149c45a2214e35cd30fd1f)))))
(br 87
(k 0 0 0x0)
(br 155
(br 57
(br 103
(k 7 20 0x1ac9d8474899630bd524648b74b44655d2ec5383ec9f14e1dd4b0bb1fc2c6a895f2ae23e8c90728642d531110ad4d45b9a625c28c5e8a914e2a62544289f2d4544cd0d23240ba4b9161465b9f65bc989130e230c9a95133258c8e8e915a34427d390d110c3f97623a11a619a69084d9130ee334f7)
(k 9 36 0x34cabab228429d6309648c58c839464ac648ad0c30d147cc295310745c30d452569c8a911f22c4d52d29e0b493e5d89909aa5a519232228e890a7632e0d34e456a2e98841c484a72ec29d3911653c3f89690754c958991a2528ac8335171075640e2aca3e0d6859230a64f8a8ac613e2b53129e3ec64a660ee29e839d609e8985d8cd26c30c7d899a2e42c9d8c911f3ac9891319a26c548ad16a4b8ab84855314226c2188e93e157485510f25d8a90ce1769691d14a4f9853960fc668592c668c6195d28a2643348f8a505b30c239a242c10564c9f20e73cb5afe25a548894cc5fd870aba664ec96a9e0f2334a28c120e26641c3ba4244c85987276242968a926a2783395b18c18247c909768b84d899a42334ae84da9e1a28f8c327628c83ade0c1186334a2866a9e4ec9f17a2248b8d130e44c3fa560cd1acb191f22626c9711f22e42c3b90722653c9696307e4ac8b05e91f1323b93b25a4f48394f34c17a48c7f2325144590b25a4cc319d65b81861ac9f25e13c8391329e8ba9607d474a29211165746885e9d64eca79ee13e1a2484ab8c116a315451921fcdb95d2765249a89512d19a3ec3193514e518aba6258ca58991a64bc3351710b11128a3a49787f242958fb17625ea58889a6242458db89f4b447d3b1bb4c4c31222564849b22612e2dceb1ee2f88b919246444b188b1924f4bf8a32964bc66861a0e4ac9d8eb1ee53c4da062421325855318617c5085322e14e4585496e10e8c88e8f70a95dc9093e16e4d83fa7a1ee3028b9332464bd4f09b22248c27d211ee16f27c8e8c613e8b84f91609f4ccb712e0fe7584fa3e4bc4e5132f42be27d2306625c4385d2fe1ac605192424d4444630a70ec3ac4b0b630c4848b09917c1928ca9616a8584449f11653c53a2e30a2f51f40cd7))
(br 50
(br 103
(k 8 21 0x1ac63cbb28c488fb13235c6690e29c3349b07925c25aab8a31215d4474e92824444c8d122c2ecc30bd5a4226485352862a685a9623e44c5a89119a234ac905246ae8ba852932444489310ee5655109712120a474bb5143ec55ce94ac50c5b9792625448f9351215d4b290b12d4740fa5d9d21ae4c94122225a56a7e0fa2544d8912626996126c299210e22d44489a952264214ad0be1e444c9509b29c26cd30a335c4883585da0e29c8711133417a444633464ec5d89b25619a2f4e930d2702a48e9365e88714a3445687719a4c4f7)
(k 9 38 0x17a4b88f88f94a538539321ee9f91307ba7e4d853a9e12340d2f19a0a723e5d8cd2268b85d8a717c1f83384b85389712ca39132d65e95f23e26a5189512f3043044fc9b15c25c528fe1322f817a529361f84d87934c8b8cd35c2b242c3383f1325288ba3a414a08690ea4442548d1363dc628c11463446990e045a068f8b186b14e50c7d96f45c6989b0d728c35d0b20a2068891325647434c5da5a25640c8892d41c4bd4b0ada3e4ac6ba660b9a064e49693b2964f48296f2be54c9594e206979d62060fe18cbd09535c4d84a90e5bc3152b10534483a4e6184d85e85284ac8b11a4d8a9114568549a61d24f4958cd16a9982b4bd21444882afa1169a856a421165188294e2423c89e1162ec958d325c43856c898cd5e44b8bb15a294b593b2a618c4592b18662c539a229e22c4c8d714e62cb582f25630c85a2e1072be9f92144cb88fa54c9e95913f474ba92b2224d4388348a335c3a8c511d29c3c88e8820a70694e48b29422cc108b1464845299a1ae5a85e9a611a5685190a27244c2f56314e56c85a2e22e618a1854a4e6884e4b08d72626845e91a4f4ba9530d74841c8c116a4d4ac8510f21c48887515a14e2a8a611614e529131ae438348a90ea1e4429111821766884114a1c4568c325c7f04451322ca282f1a2116548a509b3349e845a424d44489f8d11e43448714e28d2d04688c946ab8bb8fe17a504ae8ad13221d2715d4e41ac970bb63cb785493908b4b490a7e1352ed170518ee998d715934c21c358b50fe25c1dd390d122cc347c34c518bb17cb7))
(br 103
(k 8 20 0x42c3353b14b27e4ad1311348c44d310a18ea8e828c66a5a35c978bb0fe48cb513f47c2d452d1d34c26a8e84ca7e1fc64a8a25c14634d750bb44c3893b11a136429311922c26688e9d217a14e649051a422c9e8cd4e43ecd74844e426cd31d226434d6b25a444a293d664bc85daca524cb8594bb27acd84d9320d6c28b508634d3f09517635c68a6a23a264828b510a27e8889a8aa2a251888a5a34d0b1cf27a6fcae97927e53d4b09f30e25c1e4a31a69d85996b0a6614548b70d629c5189b12117a69859a5a95a4e2461668e9131354ac4ad2712e2ba4d84d91a50c2ba59a961322f53b11d34cf7)
(br 91
(k 8 27 0x26c48c8b1a21e42ec22c990bd3024c48e9212f45a8c519a2282ec7d08e22cd10c54ac999360ee25c6b95208b08e4d8a965c22c794fc4ac688990f21784594e30c1f4909831765accb8d134c508459460229163e8550ea214388d31860ee518264773142ecb505ea264b8a11fc1fc8587914249c7584714e28c174972cc1fc5186991648c25d8b08b4e49993b47c2cc758bb27e1d63b8d317c4ec4b41a28592b30d2705b35c9c8850d722c1ad331711865d830e5d90b08616ccb9331168ea7e53c2ec474989162146292d26c25c5f077075224599460bb3446b8750b64ac6189b116214ba92d1521365a8b33349f)
(br 93
(k 8 25 0xaa905152534a091d14214c2f93d14622c9f84d97a4448e88d30a24e828b59a23346852d2665745652111d45c54460a464f96f16f4bd070238bd23a30c9f146284469311d617c7f09608d1225388b0fe14d3505490e4bc8b8cd1422f4459920aa4742f8711522845188b27a4bc3f8eb2623344d8c92cc45d1303e8a110e44c758a320a30d0727a3444845f0963244bc9b1512d47d8909661925388ba6a4b91d1463a49092d1225449185f28242c6684450523a4b46190305d4845ad2341c45cbd07d0a890a1245494e4d88ea624f86188d17a22c2f93f4d42784b1d644c6492f1dc3348e8c125a4e43484b49f23a888839d22a429c8b97a1a25193d1174bc9d8fb2263ad4f)
(k 9 29 0x608fb45c3ecd327c27d0b30c9196b1334ad6b23e12e858909a62d69f87f0b65f49e94b09613e7d92349c0d31862f4a712e13e2f86b29616c8193d49d3b069a3e4586184f94b1dd310c508e8971ac4596666ca593127617cf706b1f640c4594b2164ac2761ac4596b23a214548b316a3151f11f48ccf92b27c3ed3128c3045e91a33e4cc27c9709e0b525c5f0ee2344eca58c521c7b83394e5acd784b28e48c5496f27e8386185ad4127a474b787f3dd13034cc14748990712e09f166ac97a28c9891111129c27c8d28e4d87b91718a4cc44903116112518850e226c838a911a6694e0bc1f8bb89e4cc2f8630ea44ca992b20642c9085997a51c8288d0d325c4d821d6b26a254bc88d4fc8397d24675889822e90911262264b325c8f82f0a91dc52d2720e166b79232ca2243dca31361865399208b34c818b327e4c47b93b0c341c3dcb58fb26642c88936186669130b33ac2823f99224244c7b91f1a629c30c9b222234970a71a617c818b5a3e13e3b8b59ee10a4d826cd348c47c4b09f4442f48d2261ee6684f92b2163ed3f0c33ac2cc7f0eb3252757ca783f8c319a1a47d8c50d62f44c83f88b17a4442a4c919a30c9b09b1862f442a7a127186208be07f26c8905f1865085e8a90bc142648c314c4447b85a97aa782f49b34c2a44d47f1865185491a13617a458b31865385e8b308932422cc32168f844811d14c8b5cc2d90b1667488b945584998790892542a48f94622266828c6b1f61c89a91153c5d49b11f23a8282e9610c65549fa4223a4d4909ee1663146985a9461367da464f9ae0f75e44f5410a353c7d8d125629c81881a2e41d2f))))))
(br 89
(k 0 0 0x0)
(br 162
(br 50
(br 130
(k 7 33 0x2651f1a63ec3e8890921c4b695b2c2464488bb0be619a216e9587f22624c0ce6894a1a26793922a4844e48b0a53ac14a838cf334a488f82eca541c748d319e2444a8fb4fc4fca79491322549b0999272720fad089914e22c7587589934cb70cf4bc3495213f2323049c9212dc234cd3dc254d7)
(br 172
(k 8 22 0x29d030fe6188b19e11d34447d390ba3a4b70539a22725b8cf1ee18614e4c87740c7494a23a4ec45951244116618cf12640c5a99a24e26a8195d3143443444596e6085a88b0ee9e840c994542242dc8b14e272498851223045cc9915d33c2dc710c33ec85a562162724593608540c294d13ac19e0d442d030f6529610ee1c4428c148449c8b8539323049093f1263349501e5c32649f92716e3ac13cd112214e4d92134c0451061dc619a218caf87f1d25b86919a3144d85b91633c42d2b0e940c4a8915048e89545c2f89aa3e314488512e233ca995d27e524818491d21c4a0885182344bb)
(k 9 36 0xa9081a2eb8845a5a41c2a51908c9529388391919e4acd11d216e1fd390398ad49c8590e0e4319a12d64542e98b1f65f4999324bc488bb12d24c7585ba5623e81845a9612740c9596a1d67485b98a15a98847ca933440c9b1030e919a25a45a7e5ac489ae16e2064c986a094911327e2ec49c818bb1525f43f89310e14a6b84996ab28d119a3dc7586795a34c6092a48434418423e5b863256315131d2454990a72442c89d9522d4132689d609149d030a916a29c819ae176304950ad097062a5a4ac8ba264c88992229c5d92119e4648b05ba2633d3106896b27654460863264d087f28222c5acd70b525c858e90d22dc5d9192266186b88b93218a7b9790fe13222e6294e1866783910b40c9892109919e5488195a0e6a88d10a215a2c2678512ec74829cb50a93143f8b097625a584c31174ac4bc5499e2428982d4f75940c25691ab8853829d0330c5d8ad24e3a4548d22c21ee2351716a18c9985917134447ca908b9ee4c8908695d4264e912b30cb72953507f0899168f84ac698a747cb735e50cbc8a09ae0ee5d82b48b08b1fd2125e25e628bc91f33c484a08ad1767485682d48b1d230c8394a1142485904f1c4488850420e4a088d0d22649383f25e3186791314e1794fc6794f2dc2dd1f11325e52841d412424cce903a55f0e916c5396e6b82d53f2ea4cc9686714e2e26b932196294830b991912641c3984d10a2345d96e53cb591715a2d4539a60a533c53a960d62b422c69122114418d713616e5288d33435cc52a430c8f921286334b58538fa2966b8890b226c49829e4fd7125634c9a9731362248f9a92f2ba8a194b0c64c9192d40c64ca82242132569520d61e4bb09914a4685d8491a413212cb51c424c678bb21462a0620e0ad152658890fa144e287f2ea1e52f19a44c388d316a2dc5d9213451d)))
(br 103
(k 7 20 0x27290a0e20ea59351f61762be529411a22428289947c3f8116aba42344971920992d48a9ae1072942eca922a242a58c91324e52f3446b8baa964f4909610b546432d4d27610632ca59591ae5aca6a0e29e2fa5a9191a65342895a4c4174cd2821163484c96b19a8a84589f19a24c5491a23264a0612158c68a2623a484f7)
(k 9 32 0x15709f1a21332ec958d12944c8909a61a64cd6309f22c294b518a538254eb0e22448a8cd1822244c8ad25c2584599626a548a98459864384145387f36e50468a561dc969391d21a25d861a4214e34c8b09f12b1ac5388323a1dc96aae0ee438aba265b84f86194a81a3e16e0a72ec5b92110e334a69871632664b89ea32286b294a0a729e52a962648a833a0630425c18ca72323442646896e5340f29982fa062546688f9164e43f9872c652847cb72ecc312b34c30cb1a8225e40c29c9f30a22c8c95b08725e8f869a9e33a4d4978ee2d24644554b4ad1d05287f2564bc972b62ec5b8a929e334c908f92e27c698c919a7d85284596e1f4608a912a27ca78911864aca08d34c423e5ba268b8a69050aa1c43188713e144b28959d640c4845a8912068e88d1593443449928224c3f85398252c4bc8f95a26c6288f95213e4cd6b07f13e2a44695d096504498870b6344bb0870a71fc23e53986698af98723a17f27c970c334c4384f22614a3f854c9dafe75825c8ea3e45899a9e5ba0e0344a50a6574b747c45d1329e24c839491594843352b0c613e4d84c94e24444ceb23219a13e69a3a1a23b8106295171141d89114e26c8d0f62244c82f13629ca597d2d6504b289327a2be2f9591224586905f1dc474c10b218c3f99613e34cae84fa3e3041a64f9d633448a0a0ad22cc905ba566284b8658ee18c4989f40c0fe26c318ee9788c92a7b82644d4c329c40cb510326ca78669260992a51d0a223a4591f14f2dc21c44cb71362446085f1863b88584c8b518631453854a3226d1d1f624caa93e09f17497a9a13e29d050a9234d7)))
(k 9 29 0x2565051d1323249a931222454455171312943dccd0eb14e61827d2b4ecb188b8c352c3352d061a0e3dc988cd19281883a1609722e53ccd95f27c23a6608193316e4f9863dc4cc5ba56ab87b8504b710e55c8893926a4b49890b2965bca793e51814aaf93e52c5187f12b2064b8a74bc1ac41c8b9ee20d1315f26c55c30cd33ec26c10357d2102ea06668e920a4f97f0fe13d48445d3934c1fc4714f5bc484fb16d25c5181e54f3acb1951099a0ea592d08291d2824d49f2622fea596325a3ed571075542d63591d10e2843d88b20e5bc519ee3863ec8b864aaa97825c9944cd704bcfb29e5389b2ec2a2538d31164b4908a31332b22666884fa322628b9151124b4c310e2ee8185d99a159304518a915a3143f88714e838f722607712d265351863345e92f2261e4d709a95948422c6989097a58caa9ee28c55d150ee1521ad3309597a9d86188701f44cbb07f1522d83dca5232256618d72163344652120e14a5693e11d0d64b9af25a14a539130ee1fc699a25b82dc26aab96d2325ed33206418872b642c4594f22658c7b8bb5ad1f16312d2f68f8a70bb4bc4b88f9a635ca59071393443ec4189b19a4c422cd720e52c9e94327644c69a422ae28ca590729e8584d55f2825f44c44d49719aa194b0a523e9784d51f5646485651d12f2f43d94b19253a060993244589f1132f441cb73dccf))))))))))
(br 117
(br 130
(br 94
(br 113
(k 9 33 0x21a468892bc4542dcaf504ab8911a62ec908b30b726c4bc7307d03e4ec258912a634d4f02dc992bc7113742c265471561412dc87097a822789190b574136a18468d61cc1a8770b2574598a915634c5d87e15d29e9b85507e4285794f44411a2cc4ac6b2644290d29e5f817e26c9918c1dc1f49b2a22ec698b32dc559114cc14f2dca09112162ad2f27c5444851b1ec65c889160e62fcab94f2a651c498ab13e22c3d8af222538889f614e46c4f8af27e5248695726a111574a49153462144395316b46ca784c95d4d459a721869b861a4242c11c5987d4bd0f09ba561325f89f216434a58baa422367d95d0b729c4594627e4aca792f12b2464bcb712f61c15e909f62b2a485b93926e614469712ca50c2cd490b35b45252b46c46c2bc4a8b726623434a4215e919492962a85b93b2b22b27d9652a2c683192325665cc084da7eae85b8a74f448c48d1b25e8788d8a8a664dc9f94b47446c97a827b89e89fa6e4cc97869a2a27c8883ea1e14929c9c93325e1ac29d5911616e8588718690830d2108754c4bd4123a23827d212264fc4593757507)
(br 134
(k 8 22 0x7b8aa43c4e4bf1ae27c26c8912e2dc4e4a707322c1ec610fb2a4624a99232e2654b68fa11b24e6b93314e564184bf4441a4a4846d61484b8845a6a2c25b9852ae266b49652224746241eaa2d28be96d222554388b691a2da9a893a3a5640689507a34a549d22926941c49112a1143085d0ca1a4990b316d2aa5395939a2465648b12653c22caaac214eb48c4a722aa1fc9086909f4cc7d04fb5a5849c94911448c3056d6944e4919322963dc48d4924e43c9d92b5941268d9f64448506929e8d92b24e3524ca7250c9b9872e2594aa96d0a31eeac84c86b922a88a1a3a2724ace915908eab24c8a92dc30290b2a09930d111212867db1a152332116a79332fc488459ae27235c7d11d28c4b89995e0572dca714f1ec498fb13f27c2a59507da6e958aa84c9472569c9591553ecb288da922aa8e95727e4dcf713930d75)
(br 141
(k 9 26 0xaf09ba7254caf8ba8c34bd551165a4b087d1a64298d09c97e939075ac6049db0e08a24c9793b5042bc3b8c5a6e57c52897a3a998fb071216a78a893934661ca7933192d286b897a82b88428599ae41c5b58d045b125f9431a630c5793724e9e84e4bf1f62daa79332be888578bf04c992a98d71562ccbea2a15229457861a7a87843cc390e2bc5592714650ce89bb1664cc7d83ea9e4dc43cc30b3294a716e3364bc0fa22a8215e4990f2ae25ea489799216ea3831aa69584695325e27261897b0e2867d89793953c54d8907b25e50c42a92286ca86196b47424cb0a562c29d82896f256b680845d4c9554255490c94bc2dc3d1829985dc978c329e9b8f72a635c6998934a63464d432fa4ac878ab2dab885547316f30ca396b266a8a4228211d504b71cb13b5045b94914947450587242de842a461a6a784d9234cc21cfb08713b15ca712137a1c4648fb1664984bc9916e4cc525230b329ca78439f620e49aea16e22c34c932861332149b0bf2cc2fd0f42c4f48e94112a30274939222324214691a62445484995e1ae3885b8af4cc29cc12ad3f)
(k 8 25 0x29c29cd71923045f9131460c2978fb0c953ca087ba3a4cc4bc7da42454858234b72dc878a516654c7329215e518e912141c5ac114734745751307d49c23a458c227e2fc5794707328e9a8b31234ec9912127a49c9a8a52fa28d4f04e56b11d524992425c52f0994545249784522aa085d8730655050b0608732dc5d8af0651f47b8b32a651c53a6612f2bc938c11ae7d89a87323a49c8a9210af5442650f06515e6088b1666185b895a1e14e618bf0bf5d421d510bf13c4acaf08d4fc7b88a91d2429788aa9e15e5d47b9512a651d331f623a51cae8a0a7a4e4be91526a256978fb2a68989393f2924d49790f42c574dc3ec7b85b8909f6918d30b744c4845f95e08535c5312322c304c30691f6504899372429984bd212265990b0914546294902952f22a234c528c16e978c09394fc8598d2964446b95d3a45049e9691463dc8a8c324e484a8949474ab))))
(br 97
(br 131
(k 8 23 0x28a9393e17c9793923a45411eaf85155f27c4bc5b3362e6998c093325c6989997e2c29ca422a64849997d27a5bdad0a71762fd491c609593a242398e350c9c93b29219c9ea1e2be4fa5e43c95860a4e4ec5d53910b5249e9112323a48e8670a734ca089e1494ac2849d12a2568e8872d642c8c88f22c274a28ca0c92564a86908b1744889913a4bc3386492e2942583f16e23a484338912fd3712126e12a5f88746c072479390f64ac23c4f2ea3044385b16e0fcb98d311617c538ee116564719652224749e9412ae4ec4e89093e194af)
(k 9 28 0x17e29646c8a939276958474b713a244a19594345242453757c434959160bf2dd0b09b9154ac8890d25c1163f96b11e4555d0bf21c565531332969189592318a4cc88891a2a434a5a6a0972ccfb039a4657c9ba5e2fc4590b1a65b8870cb1661dc970cb2bca989794615c558fb0b33044bc5ba3626e4789ca1a1ed2111b1371dca89332421cc4794913abb8bb28a21d2f12f2cc3d9431153a46084ea2215e46c5709d27c4cc9712142c8692a26e1c622c4e9391f644499a564742fd452ba54c2551b11e42d5708da1a4d47483f18257c529431f61d21665b83f10e2ac348a511e50c7d8fe5385f8598ab1fcab9430f20fe2fca193a17e4b92f2b6166388434bf28c2fce904f97e2cccb09f3ec28c5fa6e0a72cc3185731e4bd1b09d2ae1f84f84e97e4385f89c9112825991e0bf434658b307e504a19370ca10d4dc6589d2824bca185917e3f91b11e5b93d11b4643045b844a1a14c3b8bf25e28c9b85392a4e455a420632dc5d8a712126a52ca093d274275531394dc2fc950c11dc1f84f1a62ee8d818c9d95f434654ad2704e4a70734bc38c4395124e4a9324f46491b09d434668c50a721a6084c8a74dc304a10b394e9082341e94e1f42c86b0c6284718f6132528908a72222944f91e13e13e4e8af12719c278630e3284ae84f97e2563287312123c9791b2d66584f89091e5d83f8a193b0e65383d25e4f43296b0a62fc4848f2365fc9b96e16e10d1fca49212c24e8869324e4a984e8991162bc3c8873041cc24ec3a568883f85396e8d83993d25e22d8313525e4ac930389225f85f94331632c5291127a59c8f11b2864dc9089714e154e313524e858c39493564e46584a91e2bd152cd0f))
(br 91
(br 134
(k 9 29 0x2ba2893e13e35c1435149f27e2fd272260b35e51b2645142649f6541ae4fa9e08a1e43285d2a26083b9591c62fca7ad6059b326097f0fa0eea79232428582d1331542664f95928435c8792b06b8fa3b979127304515370b222485aca1ee5c58109f1391f49082d30253ca90b3314144c4839272544b291133443c668a128a5945f91305d2a4889391ae3dc264a8959182132598a2a662842a8cd31262c6293949c2a48596b484530249ae3b89f25648c5f9324844fd893a20b41883e84a6045789994205d0771cc559326097122228a2a84c93a5646288523451453c531ae3d81dc4f88530e744d098918a484b4a4e0bf24e4c89393e165791ee2845653f19a24254a3a28657c49d332e24dc8d89384f8ee2fc44a3a3140e48e952175154429810fa1665094507231454a4228e1f4548774e4174cd0a113213e8e8bf1434fc55c9ba46132878ab9ee33438c65564304168554d427c3b93517e2351106b8fa4dc169350ee1322e9210ca1546687b112234628a253827d5d1461ec2fc9911a314888a7a6a3268e8a294e4e42648e84293f46c9a93922244c5790f2466083988913a1e43e95911d2642648f26a1fd6b13721e4b823c4f93a6684c9452a48b)
(k 9 27 0x3148d1822de29c5193a21e3d84e54f35c24cab0c15f446d0714f4ad2109d21e48c8993927eae846c9ca46061484aa9572a2574a69465f4318c928644c8ca6e26488848d39232b289ba7a2d61945e49ea36544aba3a0fa24c44d375044ec8595914e2423351d16b4644acc90f65944859922625644d5d282265451210d72749ba6a09742c8f023612c7d116c493526e555210424744cd450b58fa0dcaa83330a4dc8e8bd88a26e5148b1435c41dcb8a6611d29c3d08b18c9ab4213aa084bd4526414d11e5547d28a42c9aa420fa4593733255c8a93d23a1c44c9921320963e9450b24641f422ae214e8e829a2eae26681645f0992fc8ea8219a38d2f01e99a27450883a8a4982293306b19722c7d324174458668455046488514e2841149d09d264578429f84dc630cd14e9f89f99227e4ec3f89325ea288d942236a185f8d33a41cc15c15d3f5dc4589311a4bc9d045a3a4fcc09850dc59ca28e926e57c91a260821f4574a08a74dce34ac13329e5152132ca093529411a11a5048e8fa294648a14fc9991513f4d49090f14e214bb2a429d2b28e53c6b90b25ea28bf21e49c2193f19218c50c8b1a628a54845a82286b993513530a4c8a32460b2464465111275444d5331d2534a09451411f44789fa1614ebe89a9ae2828383ea5e19f48c9a92b27e4ec67c8b30a24ea88af266146838b09a6266cc8a7a5e5152127423a3e92b17e26648c8c8a717e5048e92f3dc8584ba0e7193e10b2329394d27244c9e84f95f0cd4fc27cd718a29449a8225649c8d8872a21fc4b88f27a464bf22a15f4fc4ca5e02755949c49d2f14a35c5593224c3fa6a0770f24f48893b256111114bf4fc8b0a291b5042b8c1142264f709943c27e8c93d0e65ac559371ee43c8a91b29c4dc1640ae2ac7194d1d2d388a64449a7e2567b89f25e5e51d13f04f47429c7f0a724e4f8539ae23a29899a162fc29d0f11b4bc4ac8b484b3))
(br 100
(k 8 25 0xbb1ae294629190e22a53527e524a685485988a8e88e8fe0bf5e5230a54444787b92e26a878608a953c1f435d2327c48c4a8a329218285aba1664d51513f41c43c5f8f74ac9907709d27caf04f9963dc578bb1669088588a93228a8d97918428c1ae90a362cc9a913137264ae89da221522bc46cab1c644ca69112869185495327a50c4c8932ba4fc4f8b33dc3dd2b12124623ca28879ee46ccb22c7b9192be31491a422646093527e44ca291b2a618c2323152f136224a88c126a444899564dc938950a4a5e27c9f93728649c899152224ecb309f2ec5bd0b07510a2646685513a1a4b393f0c62244f8612fc2fc57a569984bc6287b27e7b93524e50c4d8a31763044f8af2da11615e4f8b31752a45d8e30459ae5584fd230c54bc5782095238c658978e32ccf70c10a946c598e354d210a955c4d48da561ae8991512f444fb)
(k 9 34 0x1dc3a48a848c9946caca7e54cac91529e49d3911b28a49c60a162463997e2bc518d319a1825d84a8a926c30451a4238c12c4748d94e5989391b0ee574439671d28981662e8e35ac5d90b2b2a0842c549212823352723c17e5dc8c9214e48d88d93f17638d2312353c25a6624c5044d45f8bb2b6505272262bc1fa220868ee10a7489126a26c9d83f09519c3a4a71821ec49d21042a1a5197e13543445a220bf44c3d842946444748a11263f85399a116438d351c28e23c5190b0e656ca2953282474599192425248a8452fc718a110e34c6689f89b19a2fc4794e2ec7493e02150d0ee8d97e1eca088714e28c2148b04b2820e4349353a45085f99a484498bb1a6444611233eca684ccc508d92322654c93952136598a302e8ee47866a22484bf0e321c7d8c10af24e2cc9f4bc4b846c4e9114345988f2164842cccd1265344349c9512964548c9272264fc9a91d2e262859a5e132748918a315e4f83188f5042cc4f8af21a69827cb329c508a09766b8348a38be869282629970c610e59a3627c11a1ed6b12221c1f83b8fe13c4d8fb0a3266be93b04b27c2cc8f3044848c91d11e65d3f0b309096660ab216130462a460a92425f89b0c6254b894107227cb08319ae2ccac94d27ea484a8d296b435350b324c2cc4d82ccfb304a093d29e24c718d712a97818a868b32e626c3a89113a24c91a36234cd10d13e0fc3f9410c222cd33dc43c5d86112e1ec9a86b8518fe3428d93f26625c3e8bb1d226a5390f3142ec4587d2142cd110934ac38d070558933144847b24628c888629664acaf0e315e4f8978a912615e29c9f09f4ac2a52312b38c2ccbb32c11b3dc4395226c858972261968781e92a444a28a720e126958d7264a5)))))
(br 133
(br 91
(br 134
(k 8 25 0x1330bd1125f8752b2444628a102a46b0a65f8c514224e4d95b1263b8888b51644749aaae0a2a9e278791262842f0770d31525f8be0b52fce3013cbf264428972cc48c5e8fe08eade9f8a926224653d1b11d334398972ba55c9692122c2fc9991e0995143a87f2e22f4ad9211c622c9f0a7a4e17ab291d2e22647d0ee27c4d8591268888918a2f4b589d1521f427ccd1513a44595726e1fc475450990fe23c3b88b46c53d2135c25c1dc59a4e1d4c309f936a1890874a3a2649a8e311e30c8891b1465654d)
(k 9 28 0x8d09d5c41cc34c8f20e2fc8b24e4cc30860d0730c5a847a820b51f4e310e1c64c871aca24e35c5a897286294569131c69a8878ca18a41c6ba360ca38caba3a4dc4b4ab0e925e0218d64c88913e22c474ab1420be47a7e0650652fd355d44fc3488f14643c8c9311566989da4227e4d55507188aa686486513f4ec7d13521c21c21c9921e4c4b28ab2ae534850ab12f1ae4c9312d406997ea094307e4649892119a9f93b21e2423354d1568d8458909ae5295216f4fc4b88b2465f46187d1c68881752713e1f41814dc93b4e6448897b13e6054d286584de95113a5d46299130e50496932266284592ba22218a7e0792fcd713f2324ec9696f2222a493aae0fa5052f0a099a5285145298113a584a195519a5ac2388f2269f9912222768c92d0e65748b15d18a878c30a09432623048c8ad1c62e87507f2942a893b4a11c49d5d08b0f24e845a5a09d2fcc326628a4b47309727c1324ea1e9a830d2f12e34c9f90f23a9096622622c29a4cc4754114f4c45682987d48d374fc49d110651112ac8397e1522ac5288b12e24c4c8fe2fa5181714fc9996b44d3715a24d2d09fa8256c359430fe28c4989b16625cb594f10a55c2d5270fa264aaa5e04f4cc7312f43c574be87f21e554b587d0d31564bc8398f2766254f48425e1fcb796b27e0ae878c520e9086b30a5f4c491d2225944c8b512121c2d44d9211565f834d0726e50ca787d14a5a4a697550441ca31414b51b12d27c5744bd3f044a5e9a85d07d28c8e94329a26a54c9b98715a9689f97e1265989f12d5ac4bc8715d4842651b38cbd))
(br 97
(k 9 26 0x61c888979464748190d16f5ac2b83ba4e3a42644e91e0ee518713169784708f2224b86509d28a5a8b09d22f45840774b4a312d23c74a5e5588f88f88f44449d3b434444438ae5f82fc9f2b60a63b97d05358445874a8a20d4710d2e23348f85aa2248c6492146c16a2ce86888ad6564a28c915b4d52715b2baa398116125cc58ce21a2d49088728e234264bd0bd21a5584f13e22ce30d121aa18484969a2434a29972863a54d18b1a2ab827535545274443292309e34c9d88b25a5fc5093217e8191914a2c24789a92f53438d3108f5245e8a4a3624e9089a94d47d0f0d10889355bc23cab0e60aaa290d2ca2d4b091927c339821031222b24d4b094125a4c85591221a2f49896a1d446d1d0e933447c971a2254bf13a324508a511f26a48c5251b0c62948c866a5a97847aae11ea684ca863053708323613a908e913214c2f8672ba27651ca09452fc5084a90e30427cbb08f1dc3444f94d176514b2a9213e7185f97a11a2f5370e32d45444e93723a27c7188b25d07)
(br 100
(k 8 26 0x9909943cb08e30929789b2422a45e8ad02cd2738d11077152514598c12425dd6f09d54c17c4595613226c8f08b4dc12c4c8a946c59c8d88e24e4bc9b92e5f887aae23ea1828c9b13e8384fd452461e48c8468a94d48e92d12d52c66859aba0b32fc445031524dc8d88519a2948e9461cca182cc9943c908c21525d8598930c61d44591b18238c4c859a1e3e84b90712a2eca290326a2cc2fd270ee2741dc4c97d2da59c8d86117a12c4984f1669787d0e617e4f9572869983f84aa36214a2937292284548468a49561249a95d2fc8994b1490ab2652f09b26a26e5f87b29e24cc11111564f86093a23c5050715d0c14cc27c8f11b22c9a91d4840f26089d40cd7)
(br 85
(k 9 36 0x25e2224d4d1135048c994fc2748507e3444b53508f15c166338e30c244c418772a652ca7b0e8886890e0d12464c5115d44d44511122c11e888a62663d86689f28c4349a95305653c9992128a23ce90e911e1d45e94105348d371a315f10a889b334265cbf98f29e2be9b94546c4d49b88f14663cbf97515a53c8c92123a2f43a5230ee33443aee0954442b46089911a11a2c8919d224e3451111321c719314d52f019d0d444b384da3621c46c470594bc165410c122c5044fd2f31459c6690d23a4848d9531165189a91d1829b83095a25e4cd3113314f2649a9212ba27ce951c4bc4a9031463046284ca8a12f264e90d15444d4978ea132228cd11122c8da3e5f8889271322ccb517e8888926e234be9652324749a92729644c439450bd2549692114217c5489d08734c2225f9662963a51f05fa26a08548bd222978a9821511434cd11b282628a897614146c8b11e6b8978bd18a23c9305ea6a2ec4cd212942d42f53324e1c4444cd1a623c6289915a2745192e1824bc478930994442986b97a2ec4bcc52ee26c4b8e326e17a2ec9694b2be25434d9726e51c4fa661a2a084c94a1854d)
(k 8 26 0x10a519211823a49793126a48ca886727e43c9990313649c38cb304b11f042b2e8894911d26c988748561169ba1a1363482b92221e4b52f15a12212c4188513e2a44c88b38c51d072fc25e838b326e48c25e7197e4fc4452713726c2fcb523e4381521ad1d21a0a64d8951972aa519210574cc292519a208711a5042288520e5485d1364448b0831221ac909111a2254998560ee9789995a0831dd2d10d2ccbf14a8d82428393e4cc8989b24c4cc9b90725e22c498a524227c8792e12d1a6878e60ca5748192126643ca99762424b4e917e1d24f89393247c8994b25a5343f84f8990d61f4899824850d10e24c26c4b50d2ec49c6090f23e5988f92125a458a7a821122fc4da6e2425488e94a15318239a861662d621a2e97e16a0ae86a221661b84d30216a2586314a26690a3611b504328bb12e24c4f85da5a53d2f06341cd7)))))
(br 136
(br 97
(k 9 32 0x9d14b4ac5f95309548c21d0304397e5582cd5146c40d7b07d9c61f4d113550c26a5e89f1561922ac388cb8aa334228790991464e83896a454bf11512aa185549a97e194958c12ca1fc5a90314a6584acbf25a3042a86089e2ec5287113a4bce30ab0951c45a9669388340c8722a4749c93127a2ac0b92b0ee60c4346731610e2acaa88b2724543c877206ad8958e624e274e32fc13a5d4968af2fd3307711624e4f8ab10e4542f837206a38571f646ca18c607b294575532064f4a6935464146438bd0bf434d301884190310e4e85e8fe454434670b338c49d192fc578ab11634c7d92e04f92a3449984c96a0f296a4e5d43451514a2bc7d91e1a21515bc21d4114149c3ba6a26a5a84faaa32a959151432568d88b16615e1555447f1a62349a846cbf4cc27c4d52b0ca1325aa4e12a4d4a71273450d0d114a50c8a8b52a24789aa328f85a85989f4d48a8650b360c3988f10d46c4394d1165c4b710315118b23c4caa622c344670d134c47c8d0b33042952b1032ec1cc294b30823043296e11e4ac8196a2c24181aca513b49c8195d14b11627cac9320fa6897d10e0823443e92b29a26a5b8aa1a2328ae92d26a5a8cd0b32549d09a92b25c8a95e0a74b4295532de5951b0fb13e0e25989c95e304bd03897a10e688ca89113a4f8970a71ec5286889f32c0e2275352cc8a86888d0c64789a831a5655425d4d1874544591b11534407a9a95d22a9c93271a1e27650412a9ea5e2d440d151c624e345390aea068c91d05794a2fc698994b460c818732ba3b91f0b0a5a4584b90353429c4e8a99a22fc7491f0b29584e9531154749e94d5bc1c4579272f507)
(br 100
(k 8 24 0x10f1ae49c658bb4d45b8af11e1352642652b1f647c93871a660d25583ed6d27e54d2f12b21e49d310ab13538d1d08b23c23c5d94a1ae6693e1c6274998a618423a4f95515e21c478d71f42dc4d4ab1164fc1f445a1e16e898a50ab35c7d8cb15e47cb307314335c9589315e32cb292329e51c8f86324e12a87a365d94b0d750446c8e97e6544fc60943176998a522a11b54d270bf0c41fc5d1275ec4b839a6a2368785b8a08e62952b10f2da4aca094727e49d5d0ab3ec46d1f20e16e2acaf0bf1552dc579470fb35c8f90724e4fc9f03ea9e26a46c611512648389f14a43c458fb38cbd09793221c3e89d0e322a878438c23ec4584fa7e1969184e9260b222cab0a335d03)
(br 94
(br 113
(k 7 19 0x2dd2f1a22d83f8a9a5e9194b1f622c518831a616e538438fb2ac21cb312f1f6ab86893527c2dc214ad0aa2ac4a856a8e0f65389f12f28c28c7315e22cbf08a94e15c9691b2561a2978438bb27c29c5d0bb49c9884f89e34c10a5392f0e213e4c97e0bf4bcb343c1fc9789f21e34c50caf41c4ac27d2316e4ed4d)
(br 131
(k 0 0 0x0)
(br 134
(k 8 20 0x9f1a64d44a88d1221a64b89928e0450454fd8f24e2cc1587f18f2acbf04f96663c6309930e4ccb70c29a51154f12705f94e3a4a1833a564f84596e48c898b60aa1325aafa11f27c3a44511f1fc4688b1a20ac71020c711668f82b12e29cbe8b72bc7b12e44cab4cc2d4990fe1324f83d85a93e4ec7d0b561c27c5b11613253817ecb8f6a788f9662663584c9132dc25498889a4ebe82a25a97d1f4468853a4d707b08511f1a6ba93e1a2558b75344fc4f92615627c9f93b2be0bc2984a95e55cfb)
(k 9 28 0x1ae1232264fcd71f6c78970ab29c498498971361ccb71271fc54c2f2ae43c2aa5f9410ab35c4fd1328621ebe86b0fa3ec9390e1ae2282ac9f98114a4543e90335c2292b1324cd61089a7e53c2d89394e0feb59770d74ec49d7d05e11435c5ba1e1564b85593e055a663882f10e2b42286b21e5f8879320199ae1ec4f8b72b25593d0fe2643587d286b0ba20a727c3f8345272fc7d8a588a21eab8abaee24cb3027cfb35c2ac9f85649c4fd5912d43c2a87d159114aa855a2a21e4c848c5591524e6bafa2486b9432ae63ca591d0ca2dca39132664fc53d271272cc1847d9150fe40c3e8d112e2645fac24ac570744ab1c42468791d24e4398f13358435cfb12729e8992b5bc35c53c9f0b32fc8eb4a27e3ec6895e08748c2d4a796a26c4288d0fe25c8e9311662fd132965589688a25a634a897510a14c4689b5042da4d4d710a2b45994b3ec8a84b53549c2cc7d14f2641f45fa1e10e2fcbaaaa1412ad030af34495a5e10f2eaa989397e0bf49ca3a3a10e48d2d12d53c6cdbb10f63c29c930fb2ac166a9a2a0b30d748c52aa62464385b95616edd90f2823ec49d8f4bc4bda50ab0c624cd1049a5643caf15327a2865045b95121c2fd391262761c421cb74bc2149ca1e2725985a82dc870e2aaa4e262c7a7e8d899851a3627c53cab13f55c2ad5d04f8bb1d26bafa27eb09311a221e9a8970d740c8e8474ab51c27e8d95e12a95a9a15d09e5ec2b89a91627c2ad971f64bc6889aa3a2bab8915286c587714113e2ec4294b24e5dcaa9432769f82f13b2365acab8bb2e22d69f86b8a61561c9a33262369991315f1fcbb89aa5e48ca1ade17e2a88d8d134c4bc451664ad1f))))
(k 8 29 0xc2a1e08d0bf1d42289923a534b298508556474a7e10f54c7327c21ea98690f2474b2985194be91b1c62ac2644f86089f2261a41dc8e9326b8a703b9463e85191a53416d2b1395640f49d0b509932a5f9130514c4264690452344c45e51d5642d8aa85a93e4ea4e24e2c89c844c9187d15e154450e24b44992b29a2749ca7e4583e8652ca7481d46944509f614ba8f22ac9c83b9751c45d51d0756542c9653350d0cd0cd4ac718ab2942a6b8a5e1c68a84e89f0992d4c18932ea21c9e8caa261844584fa1e2b424d2f09938c52a6a11b4e4558e334a27c850731c68e88f13f654a68aeaea272969320c42c93111d29c2684d9751463e84ba6a1750e64c8e34ac2b229c99a4e2149d038d952fcad099454274cd0ab11e528ac89a93a2944793115f46c4d49f0fa87838d350c2266a985322a27e8792b4bcb3))))
(br 71
(k 0 0 0x0)
(br 142
(br 97
(k 9 25 0x17a1d49095349ca18d1126244af8ab10e32ca692f1fcab89711b0711225e92128a38c28d0d1125e94527621c388730f2244979d217a0ee51868932558558c60913a4b310d2d41dccb19208a2ccb72fc17ea485fa1a4d4a09192e638c6592112e17aa197515f4aca6859aae11b2fcd12662782fc7301dc5f88aa285525a1e48a8a516a46497a4e5342565b8bb38c0e65f946256ab93e13229617a7184ca2a2cd2f29a13230891a866045d8558f625c4bc8a893326284be9d21a26587193e2dc8695e12e14a25cb725a256918a11a22cc719431824582ac5397e0ab5443c8fe15caf89f0f65f4a394d18222c86a060e625e26a344774dc04d6b04d52f27c5e9561d217a5589e0773454d0e9182c7829cc143443451a8625a2fc8b0609562fc5390d232598528c114e2b2868a34ac55c86a0621a19a4f9272322d4438a50a71949689715e65a3e10e1152f493a36484668bb12e2dc46c8b16f16e27868a8a1a23989593b27c54cc123231681817e4f8771322ec7315e5bc9b8af9a22f52f07111a0e22349f16e464939c617e14c818818bf0ee5bd4515c6645d4d147d07)
(br 94
(br 113
(k 8 22 0x1ee9995e2423dd3f0f661c9a9270f713316a9193611cb707124cc584da622965189b9660852dcab0b72b44cc1ec992fd2f05fa6616a534f71562b48193e26e4385683ea5e3f8578bf27ea08579230b524e97a8617e458959270b74dcc78ad14a40ca495929654ca393515624c4f84fa7e538ac863156264499892fe5d43f96b2365349f89f2821ecd10a50af52c5a83b90a16e4f9931534545d90305796eb79271872823f87b0a19a249c5a9694bd07)
(br 134
(k 7 26 0xbf0694fcb298932a5b87b1513dc9d9532be3029f96e63cb496d2ca3dca8a3652c65c5fa6a2d293846d3330ea39590b711b13728e42903152484a5834a6216e9d84b26a2443197e3056b12313ea485a93728c3dc8d9032461fc930b9a6640cb494b0f648cc39672b21fc5193753426e2bcb750c688598d315e35cba8bf14d3dd1f14d0852fc578d113e47cac93516a5584f92315652427d6509f28647c9b8ab29c5b830a6a10a548930fa534e9)
(k 9 28 0xb52dc908d712e978f710e1ee458e90f729c3094d1a61fc0d744c52cf724252457a5e1fc4f8830f72fca38a311322cc381369e93b3124b4bf89316e294f729c22c9fa3e15b4bc8f9875348195609f25e7b9320e92665587baae5a49590322a665410c149c27c579470ca5043587d2aa2645398b24e55cd112150c8382b84283294e0fe39a425348f92f2d225e44d2d25615e2cc699ee2422647b9593461cc26498a5a534b48c620e50c3fa820d32dc91a4e17e47c50d2f52c2b42b82b24665c7485ba82534a4a7e15e48c8f92d1a629c9f92712f2fcd10938e92dc2dc730af50ca391f4cc16b296348a92664b4448613a45189698244c8a8b513d4bc2bcd10a33244d54124e55a6e558b52aa1f44c85b95148cb989fa262ceaf8932864ac35c958732921ae55a6e0d69383b8b73dc1ee978ab2cc4889b9461d221c21d3729c2d42d45596b26e3dc3f276c388b12315624e28c599130d65b8a99ee4ac4992f1fc11c4fd5f41c27a9f95f2426982b43dcb71fc74915146166498b52464ed410d28c22a46f4c52a22642a5411415243152b31a594968544f729c292c496a2924bd152bc4bc699a224624635c459072de54c3b8548962469f89fa4eb5843855a466dd4108728254421c4b63c1cc51cb515c1eea0b4616a15a25b0e16a8a891a5e2cc2645188915a45414c7b32431429c7b4cc9585489f96a4cc5396919725e3992b25a0e6a89411534544fd2716b2aac485a9a625e5185395a132598c38a313d54c9392b09a4fc59ace5b8d12fd1b)))
(k 8 23 0x2920d4610851243888d95a1562887b8f22344bc8384587b9668d8454992acb687b5ac2dc2364d91f1121dc579321ec498fa1322ad350f716e718850d21e46688d0aa554658a528ab58b72ae50c2a49a9573dc8387d27c0bf38d6b23e81812f265492f62948a95209f2cc6b93b17e9a8178c222a3f90320e3992b0a901153f2dc9187d1128d8770f71cc4dc399430fa52cb38491ee9d8614b74ac1cd351c61ec46c719261c64f91f11b26e45427d2b41c38d030610a935c7b8770772dcbd96714647c4493520655a8222632c9ba420ab2a44987b1821dc3387926a2ec3dc26cb31cc2a49709738c4d4a19570b74849f0734ac2ac6295e49c8184fa3e0b32ac3b9234dd33)))
(br 100
(k 9 28 0x146099304878e624209322c8a8871464dc3044595722643c7b8a32f4731372a4b70992845287b8a12665682423996e27cbb04589514a4cc548f72822b4518990be3ec818e620c8fa9a0bf1ccc31212bc65821cbf0cd15217e7b92725e0fa4f8992dc10a459821322a4c50cd28c528658b7262154568a30ea464a492d27a4d4af0af3ec32c4643a8c51823e9ae29a55c518f71ae2949391f15e4cd370c11163145287b23e32c4c50f26e8183e92a21e28ca694312a3049b91f1552dc579864e81f69796b14222c62a421ee2551f22a116578b709f26c2bd1309535c2dca920609f4bc4a85324218c548bd0c22dc4597e5585dcd726e2746085f1063dc49a423e8ab15e6242a4c4a7a1372bc9f9160c66584fc8b2f2314a497e2646185f82ac99a4255c438bf2aa2f4d712630c4c92a3122fcc696f19a545411490ab4fd270a513d594629952d6878548b72ca30c3dc8b46433449cbd1ae96834a2a8d89d2ba4dc4692715a184a493d214509150484f72365b89319a454a909921c2dc551062264f4a095d13a4d8751762945589505ba662244f8992fc2650f0cb16e4dc938ab236294c304f17e2b4508cb1862acc10c13ec32c4f91b18617e7b89b22ce3)
(k 8 20 0x4dc9090317e49c8a85b8608ea13e5584e94613a658c521a22a9b85ba4e8192f21a5844395f15e2543d897956224bf09f11643cb505a97e254488ba13e74a6a09d2fc5789a9564542891b282688718d129c48a8e454b283f94e21c3387714317e9b89a87112d6a44d4d14bc1d43908f9434d45f9a612262827c9150425a8690349ca1a1a21c7195311f4543381a88691a8784ad1f1dc1dcd318a0f243c4ea4e09f43c419162064cd371568184f11654c40ce92ca4e487874a1a5748a8e31a65fab22563447d10d25a55ca39392e2534a091b2562368796e4c819c9f077464539270f621e6889912a26e8f89b9d225e55853a3626e8194a29a26e9c9210a750c9e855a5e4acb09530992a20a73050f38c29c6705aa1e8d81fc5194e2647b103236454fb03b93e748d3053a1a2ac8d8e91f650497a4e1461463987495624449cd12aa2e24dc48a362b246c990e92b28689b8e9604264e32fcbd)))))))
(br 116
(br 103
(br 133
(k 8 26 0x61a8a4d45d0fa2142ed4d11e909370fa2f4b293525652853d212264ac98a4626e8284dca520aa08a688f28a4ac3e9372ca50454d055ac5f4b72b24442f4a99321524445092b2462348988da9e3348e89ba0a45ca694516e5649aa1a26e58cbb9612da4849d8a0a864c49593520a2368f9462424144c89098669866941132157504a490d29a5144b917474515052765645b9352269f8beaba18627e4d44c8d323a9b83296e4441954910546c30c9f137132474829660bf26446c7d20aa789b8a8a6a26e8e97a27e5642998d2fa6146189929251459931222479210b345c4d4255450d22148884db0a3350d49c2629ba1e0ab19a4bcd29852ea2152127e5149586511e11e5749f97a63c919652b2264829412224dcfb)
(br 123
(k 9 30 0xbd3ec5ea6a2443e8529f6634992924e4579773024c44696d052a369e8cd0c756446c89a7613f26a2944f98d2657916522c5954f0c75341352952f17a44c6b9272d69089889ba7626e9ea1e1964d50d0b30448af1394ac244b32944a956156b08559321964789aa1a49c63852a3615e5e8d30570ba114a19812764ac9c8bd0fa49c9892112a2342a84c98e6346686911e54d1345c31aa089f2724ac458fb0fa4c48b8912b227a938c712a5d46691324242854c9f93726a17a638971a649c52c52c659322a68d93b09249c1695210a4683d19aa088db3243446d65054937236525794b4132ba8710f22448d88d2ca6942492721a6645e52d15a2846686a292c08b29494b4c09272a646c3c832b2a5f4b8932284568a525652c9893d04a334a688a056af21e499141214508390ba33446869262604a687d1849089589b19a2b44d53708931c5e87d20e1a64290d14a5349793b24e55c908cb14114a5f444c6525649d1b53c46c9b8c721a214308aa2966242a57527663ca6855af6276b796321a0b32951b0a54fc434a996e17e6992711b4851747406544c2e92f09b4acc08bf24e4c9430c741c284a894346cb58550fa2546682cd1b22627ca511d2b427d3b24214a7da8a2564d55d)
(br 125
(k 8 24 0x1351a5294ca8cd30a4fc2956d10a246b29470b8a5e5b51f1755044dd5913143c4851312f09b4c461a5a26a2a68993213725a23c9f8ab4bd3b057a4231c31d3509aa429f96513556454d0f16546c6689aa822b22f48513534c5049945c2f466aba15a0c35649911e33434831d3544c8da2a1364a95d2fa5bcb096d2b45587109b2f44c88d94a27a9b9511152366184c54f4d43355912d4ec2b49d9a62365749193b1861eca389312e45c428a51568986991b23d110be95259c9f95d1132849a9890d2272152a78c35044e54917a26aa88a0a2229e4e4aca7a29ebb8a4ada2828f82a8ac8fa245154140a52aeb88b8a5e27cb2949414a38979362b4988a5a422364857d1223344fd4d0a54e429559054a0aa089925a4ed45)
(k 9 31 0xa58548d326a24463945312454288b314222e5697114a8981dcd725631c8b9860d745c958c721a5148a9651a44bc8b93209949d5929a1450d34d4569690b24c4b395325689a3a29c22e8e939132544a2979186226a982948b95210e5995135a2b5411175ac504951235249588b93d3122544c9452be544a492b174174c70d74342a44b1268d89182e84c89b34c95a3a0e68684c98624caea5a15d24e1cc6b8312e223c2c87d2364344a8cd14a53d1320a27c8aa2210a12a214b325a2345485d92e23c4989b2f446c18ca194a12c5b9111264d49b9161a627a1a632d3529211ea698914d48c474cd2ba2148aa2e2b445c8d48415214e919ae49c6395d11a24e414d30d30a946d3115932c46ccd0a99211cca50a69a641537088916334979272ec4e51343c852565acbc88ea822beba88dac25b4be89597a5b45ba822844ad3d14161434a0a23627a19454845a0a5e8b722623669aa656449d452a21052568d9492b247cbc93b4e4a690f169292624b094d4b4525150c28692b2829510bb514a68ad1324b49d92a17a4ad2f0a51234ac82af620ab38454a2a3a9089baba12a2145494120a44cac95d1323988295d25a4544c897a2647834d152b24e4a688d92a414528bd15223c89a2e20a23c4b51d25e5ec418af29643c4989b053a423991727c4b4879232fa614399672ba888454990b2224a089512d0fa5f4b69590aa4749389e90a484bd2ba09930d4d15d1154b487917444264618952445949688514e5348a95a12a1768a95211b4748b8d32b25349084a98645450aea11324c6998111e27c4888b14e2ecb28c32ba484b589529a5654507d18659c2f85d0d227c254a70e62bc174a111d2dc254d305d1428a861a8a1e4878914142443291315e224428951522dc4d8a329a144cd31d07))))
(br 97
(br 125
(k 8 26 0x9384ad1f4e4afa6a95a3e9389b27a1942f98e8289ea06132b2833a8e5342654112613627c31ca744428c8d04f91b47ca51272f414e819114bc4449391e22a44416a8a93114a2cc414c72724bd3511e24caf057a2213e8fa5a22222a9389314a534a091328e4bc959532064b863a422b22cc4a8a509f2869889e95f40c564c513d53446d410af2b22953908d2224555d1032f448c498234af18a46ca54840ca3387915e25c1591f15d0fca18d324232c9794b2ae9a84f45a97a5744a8c52422922e9152464d5270bd27a12a3f89a95e4544d4ab1662842852b0c10ba2545f04ca06888cd31d1712712745d0b)
(br 129
(k 9 31 0x26a4c98a25e528b093d11221c4f8bf11655845b563b8ee338bf19a4c43d8d72264f444c8b0ae56c248651fc08b4d49911e38822ca55b429c4dc4586722632c4f8a72ac8d13511658c5f8b313529422ccd0c52d422c71126c389a9151162a85385295615c3299916a51cba89322a4f55314d26a3c80ca5591a6085589f0ae41cd30b1a5e4ecad96d0f632cab90717e15669cab9532f4478e614e2f45998e06558527027d1f2a69a93d04f9321242b8732a62d4b597e17e3c8afb023344dd3b26249c4d4d71761124ac4d8650e652839aaa06716a4c88b4344bcac92b27626d4d13711a2fd0715722e2acb31351562cc58c5d31c47c4f8bf15645c28c650a74bc4d886a4e2be14e3f8670aa63826cc741cbd48c594629212925f4a389518e34cbf88f21a57c8f96d22a2951b28a18a1c306311634d9712231449845ad65f9811371e49912b1cc2fc9397a25e19c659810f256cab89345c544564a097e4782b88f55417e5ea6226a908988bd16145d4d1972945649b14146c244264b308b2d44d4a52662828b8a11362828d85fa6214a46d2135d0b0a893132a5d4918a52e65b4b293363c23d4d0ca4f441d151374d439863a5626e8b8999312165444c5272e248c3f92b26ad78c7a1a27a5591b09aac22c29383da1a0ee8d86513531c4c48f15726e9e89ea762a64d90713b28e95855a661a6a5afe13222649d352aa41ca093315554486a5e0992441895d0992f4104b51371e42f51b0c541c314590b53342650d2fd11)
(k 9 32 0x22e09f31c14263899474328692223141f5055746293b246474979112dd0709f4844e49da6a23447d0b08996e31c88a1a11141c4c92126a314254a31222348690b13c41c2924c98e42c5f07d2f40aa5e8990ca28c574b728e234859362225a88390e0bd0ba264c713e45c5b9212762428591e09544cab0bd2e2234869210ba2d4a393b25e42c888ab23a45d1b04f98245c7f031c82a5618ea494741cb894b0ae23c909351564ec29234cc72ae49ca593b0951dd1710522245d1b11722c2850d2bc2dc558938b70f2244668c527ccb07710545cb30bd25e24c9986912a13925a46c9991519a639360be34c50a0a1a6ae88f28e17a888b718a2349d91729c2648d89f07716a33445889434598bd2fc25ca50c723e12f4dc48c8295613263a6a08931d1d1160f254cb30638ca2f47f1452be4bc31cb32362f89a92d13246c9993922a5142f51d4342ac9b93926631d5d017a1a2948f11d48418e3d9131151822d95311e0e63589aa6e13352d390b734c4dd3b1962762726995616a23a9aa420ab11e4ecbd20a45849d4b2942de23d2717e34c9794346d171360a14144b49997a11e5a8652360e65f8829462425b847917294a2a0e1452d4528b718217c508911472ac485350f21565989f22e22c8f8bf0fe2666985450d17621a8891d1414149a84ca8a2945084a9669382c23f93e21c558970ca2845291717622d370999565146988b2624dc8f9171cc2f43387311645d0709528e4443285d1565944888d28a2928294122e1568e8a111d2951b42cd7)))
(br 91
(br 123
(k 7 26 0x7344c184458b308a29c56956314529271131430a5504ac91d12b5948995d30a49ccb0b28b544c9394329a2fcbd0a51541564598a27a9182649d15623c8995d17e5990d13927e53c5394327655cb79332462fc434a088b32c93a6a8b85e90d27d1329e58c8793f24223c4f8ab1822845695d13a3149c8b310e48c22e48d132de4e4ae94311e4bcbd11d154594cd2aa4c4c713121a4749989d24e69945)
(k 9 35 0x137474ae90d29a4f49a95125a2cc1f4731a64549c88382a4d35049a89390d42c90899869a168e893a222c2528399392cc28cbd0d34b434d1544c27c4ad1d0e627e899212e254c46893a1a2ac598a526c4844351343c1051f42a50b2226990f1664bc4f852a4e54c5e9074ec4744793f2645fc9d17611c8f93b11222c9b8972be4342887b182154978931562844da2627c5993514a1271a6548511261a4598ab0c21cc4d87f13e54c8f92120e22d0b5140faa784747d26a4ac4f96f34c6395317a5144da6208ba2628a9c8b513a23c28a5493d2424d48e8c749c1953b25a20a879a64446288b8c7142234628a716a4ec9788b23e6589b14a2f4870990a098e4fcb088926e1443d8ab0cb11434c9f142829350b220a868c118a2d4908838a914221e468971072742750d0d320c264b510d4ecad86992627c478c118a8b8bd14626c458bb14a4bcaf0b327a4e49691f26a4844587323a41c518ab13e4349593317a4c4bf02a51742c8891317e54c5988f26e28c55865a462ec8699a15d2f44689d23e29455933093a22868a9a6a1a4669311160a3a7249d1324656c598938fe24ca795321e127274508b534c2cc2da8624e2ad3b0b31a645a2e0fa2265ea5a1565949a90d4742cc86a2a22e34d0704cca508aa3a5349388f21a50ca989d14a4694116544c4c85296a14a5987f11629a9c8a6a1e15e5ea2e22e8395217a113474a792f2462ec518d32ac8f89d22a5548390f21a908578d30e650c4e9532ae26c5193e166a285985a97a2949a9370a517a274ab10d0b54849a91723e2cc3f8e624217a5aa1e26617a5a87f5d445d6514d26a4854511d04ea429d937156458938bd1162cd0504ea4e4dc478b519a26c529571161fc9f42cd7))
(br 131
(k 7 28 0x524a393f2a64cd1b18e29c4f8484bb4bc09e9190e2468882466b9768792b12f44c43c43d1324c31caf0c73dc48c858ad13e4bc8895915e5f83d91128e2fcb389b10e42ca311b45c22e6b92f1163dd0305297640c969112a62b44f8a71469d8578bb4dcbd0e627469945)
(br 135
(k 7 26 0xa7846a9a604a7aa640caea222464988b08d1528b88bade24686843a6e6b92b04f9767d82fd172bc35c5c51b2a6126b293f25625e4389f0d749c9b860a064150b06ba220fa8589922e1ae549231262b435cb30d72bc8689f0e69d97a2446691313a3dc698cb)
(br 94
(k 9 28 0x12724629e49caf26227c45898a5a4847b9f62fc22cab17e4acbb89f31c398a724e1f4998998bf28c2824acaaad654c279892de49d1b15e18e46c8f93726a2bd5f0494bc4cc91a8e0fa2bc34ace8e84c9052cc5249a9392424c57d1130ab14e46cf711a50c4193108349c2ad331271f449d2316659d1710529426c8b88b8fb49c6087d27e22c598f714a8188da76099a222cc50c9316a8994f14f40c1ecbf11e1263f88db5223a2aca791b48c28291a4e3528f893a0a22253d7d03da263dc26a96a222fc4787f22c1168193e167236898ab27252c82889b263265d91f35253c9d89f15229d2f05994a1ec4f48e94f46ca98a91262064788198e1665f824d03234236468a50e25349a95d12614a235390a948446d2318e2ccab0868bf09654cb349c584a98c71563049f45c48ca38888924cc5592f20a0cc9b35c49c12e0f653a222bc9692f1662d49988b0b324c5592135c35c8693e22635c8192747c4455917e3dc98aa212f0b3ac29984daea242ae897a8e61c23d570afa4247491aa612e2ad4b1333042d4bf16628645899a2e16a2ec5288322e2cd2723e21a3f8999614dc5243f8319761cc9d96728654c458a522e20c4cc5296623c8f83397e2822e94710d16a294254bb4451b157166294a183fa4e5d49f1350bf4cc5a88b28611ea09170bf4c426ca510d47c1142954f4dc29e988caa821f4b69212ca45c8fa36819ae4fd0b)
(k 8 30 0x1ae4e49f94f26a2fc9b89714a4ad0b16a0d742c47a2e1fc35c5fa4209145c5a8872561fc8d92310b2fd3f05291b27e334d723a544a58c51821fc33a5e0d742c8b12147c0bf42c9a9ae8886b92a09a9ae8591114a23e9093f2565d88d8871ae63831d1314a22ca892b152578608a111a4ec978a511e5444d9330452bc9b8bf4e4539561564f854899454968a28d749c0ab13a8b91b11651423693976574a48c113654c9589c9352666243d9772564549198e42c49c9f05595e9d893414988cd1a67d85289b19a818f7)))))))
(br 113
(br 130
(br 97
(k 9 31 0x16e688a5ada504bd897aa26049c89da9221a5f82bd6355c15e8d8bf21a50c4691d334ae95312f09d2dc5f8a72a6524ab95d2665ec5593b286959350c756425e63899a6a4344d9531a2274ae94b44c21a5b85b98e574559762ae14b5b49ca3650c8ca8a0af2648b2725b96f46d2f28616e295190b723cac825ada5ec4bd5b17f26c58d570b64d4358ab12b26a26c4689c96e2746695d2968988d9162ec46c7b2a63f83f81dcaf13a8699618e2ec9f027c7711a4346887f17e5b89d0b712c284cb11b16e3088b08f13a4ac4f96f2b24d4c72a6908970c712b4bc5587b11a2fcb184ca36444908a197a2ec5649f12e23c65a2a14b514b18ab17a504ac9232264749d94311627cae92b26a32d0b16d24242cfb02ae9986b2dc5051127616e9088ab0e3342a93e26e444c70c74e4b182ad6f1f64782ac9091ec78638cb11e5147d91514e2acc3a5e14a14ab183da5e14ac397609d04e96e32c7309e9991d2fc4e48b09ba5e23cbf8fb0662fc9196d46c4ec909451162f4559592565744f93509931d0b45c31c8a84fa422742925b49f17a99887139266b783b9332464e4898c72bc27c578d117c176c388aa66ae838aa609c976cf96d2ea32c9790b45c2bc90832d3327c3382bcbb2f42f5392a645c2bcc70af55d730465232bc8b1331174ec3b8950f65b4c191d11626ca89132164f4b784fa4254c970cb2764bc8589b14a2dc639172ba54c45ac618e272c392f21647855d2330e8da0e1872ba26a256579961423c86593654c4f5071391ec9b857a6629a11665a420530e66593a2724d4a6aa219622c32caf2d226cc39532665456d11eac92f23624654450caf1434cc4f50717652c3588f2c25348a89e94d5b44cc9b2365549b92f26a8889593710e22ca983898e18e4d8638f611e528a8a0e5ec59c95a862224dc7f0c745c45c9593525c46cbf08b32d63107266256978bf13646c3d89711e2728684d9968981853542d0f)
(br 100
(k 8 30 0x1173dc559592a21ec8c92321627c638a320e2dc5f94921a4848a81547b9512961648d8fa23614e4d97a22c1fcb30a74545582168b9992325a4bc8fa22ca88a7132454519431764f84587e2fc2dc4487b88945c224a703d03a4c88b97e464870a793e1dc5394b1172ec1f51b07d1a43885b9664544585b89f22a4c8ab17e9f8534b717a26c4b8a70f25acb68992861a41f453a362ac5186387e4645fa660a32367b8c720e1369994a8e90f11b22a28451825c992dc1f897a662ac5d8bf0c722c4bd1744c22e4343ea26555112ba2767d89f91e26c4b89f1ee0f61a88b0c72845355d29224c229521342a80d2a291e564a52a20fa1249d0a71e41ecbb2c21d446c8911b2321424789d1ee428478879663883f92f28c2a4479332fc3dc51847a3226cab14d444cd)
(br 91
(k 9 29 0x971ee1413dc27d3b05dac656cab89930a99a2e26cb589daa222e888b196746c53c4f87d14e2ac3305d8d125e8d93930a59c8893517a9b84fd4523653c4687b92e2ac2b9114ac26e53c9fa66ac84f89d29e9194a2fc17a9985e9a24f4528992824fc888c29210ee28463a2a4645d8332d634c11a69a362b25584fc95a3631d370d129e4fc8396521a4bc3b9391ee9195e24614a9f8aa8c70bd4fc4fc992824ac5bd1734a2aa5d868a8a8d8528af1365a4a79552564f891aa226e50cad9a12b26244fd3b1662764f83e98e342ce93314326c4fd2325626eb88aa8994bc1f43145428a6393d2a22645c5892844cc9f95911b5150d0852949d97b0e22ac4488d14626cb489e2649f88d8930fe959510a12ec4ccb312322e868971a61a28386989727d4d11b2fc2566392325e4ec998aa97a54464ca69414fc558d317e25cf705e89598e1dc518fa6542f56b2aa544bc83f17e2bc5645d4bd07b5353309f05d224a71232564ec46989684624d14851d0515172944dc6995113e45c508970bd31c5f941474514a92564d4ac95d42c48cae897ab6272ab899a8e0a523a97a7e08a4e452aaa1a2a890b15d18e42c4b88d1364fc8ea6e27e1564e52f5142669c92b27e31d4f0cb18e4e84d84687b4cca10a3a725a44e96b2e2574b290b2762ac6891126a6044b9232b25448ea1a1372b6ce849b16264bc95514f59c4bd0d1474cc25e4f450ae225e4e5672aa53c65c9fa1ab989ba7628ea889fa0e18e69a361761326993f14224c4b89d11a42c8e83f45c2ac5ac639a625c8f01f53922e53cc720e544b88a7aba42c4691d1a263c8707d15d17a4d4c715620e4bc265373444b84bc6711224c55897042548bd9362ba478c491a18e5c4a116b25e99a2a28a2644e89727e34c8a91b2fd13)
(k 9 31 0x10d59cbf28e51432d4d10a4549093706599a8b8a32a4a883ba6a15e9185792a0c24388b92e11e5d84aa2217e3dc9f0f727e4848b1a622e264d10a93ec858918f74743dc5d94e1ee2a49a90b1a64ec4b96621a15e5489513a19c438d312e42c9f93714e2cc7d93615e2868b93d2b248c8e91327632c2768b94b2a222c429565ec15e65a5625c2cc9f26a55c4a85389723a4ccbb21619a87845cab53c23c7b93914e2542e87b10a43c8ba8e0cd3dc5d90f54c1a24648d91e9f93704599645c8e9321262aca30a90f632ca391124644ca889b30a564a78cd23a42c6889911e54c51a0e11709346c3d85b4bc838899454e421d371172ec4dd3307f5ec11e8b93e0a944d8909f444464a991129c13e9ca6a0979374e51327e41c7d89f2665788993543c2a48d91728a27c9987b1424442a89a94ea7824c4d93d332344459111764651348c2bc89ab220e46d1d10f1bd5150b31ca5041d1514a51c2cc524870d25c49993f2564dc2597728e8d89aa422368c89e90722a4d4b89192429195e2464cd590fb2ac8591733a0730994bc932ea4dc2928da8e27c46d2b15617e858baa42146ac883a2e27e4bca184cb3a9184d8488fe27cce94a0d3264448ab286998b59768e82929da3629e9090d0a74644bd350f756499857a4654c5595d22e9c85d0518a703f3dc8b8b314a5451d2662fc3dc5987727e1a66390b0b32fc5251746c5589f92f14a2fc4595d1a65447b85d27cab88dac24e485046d2312627c7b93314a236a889797e8e935107564ab96111b4e47b0930d226455871122454998fb1215644d9630f62cc3b88b08731ca989f17e45c8591e2424550f0af1a22768390d2ba4d46390f0f654c8ba2217e18e20e1e88b08d51c478590712fc9311d1149b85191513531c6988b1394648e91b21c0b29ca4614631c479760c72a45fa2e0f626d3308f27e5590b44cbd))))
(br 133
(br 91
(k 8 23 0x13730c89a5e474a888b87f4fc5593b1321861452649da5e23d1b46c8b8c32de264b185b106474179132762ac4b88f2949798e23c429592ba344558bd10654c8393b16f45c8989721c4dd7f13f090a7e46c5689912e8e9a625a4ec8d8899352948e94612f46c4850726a514ae88da2e34c4ba9e4e9510a34b4958c3089aaaae8a08ca6a44fcaaab22aa4291712d2d45046909b95230c528ab30a21c63a8a111295310c317a4ec4ca1a0fa30d211510d122e1824ca5e246ab86916f514565370a153c21cb390611121d5d0574840ad2d12f4fd350a32224d4958c118632c508b521a45c598d3a9e4851d0c712f28d1b0a310e17a978ab05f2644c43f12e2cc47897a364da4e07f10a46c8e8a095216c2cc6716a4c45550d49c30d2d08717c9584f12e4845193f2fc474284c3282264a788327645c30d571a62a49b8a314a2fc9f)
(k 9 30 0x9793e2d6838a915a2acbd1f618e4a888a9e0bd4742f89d10a2a4399a223a4693b12145c59849cb343c1465e84fa0e1d4879325646580a6a084511a2248e97a2745488527616b4749912a28e8b89893e10eac85f2fc5a84891d51425e5f89698e30a4c9230914fcac91d0874844751728a32c5a87344c152638b31272ac8e89f29a50c6585f27e43c98a6a0c72f450d072ae4b422e9889f0fa9788991a23a4c85fa7e56444c4f89526a55d3b0b523c45c7311143c2f86928a498a09173340a30e640c27890a625748998e23aa7883a4e2ac4a97a10e4690f0ab3ec598b51a2564a28cd1964d810e11e818a691d4b45052731c418ab27610e688fb2f449d4f0be13f31c9f12d2d45985acc743ca28cd1965289388725c2fcaa9452820ea4c91d2cc5e85eaca938939420cea38a507f2d42fc2fc994dc2cc52aea25eb5897a2e1cc45859c9397e51c4449d22e1664388693613c468c11422946687346c46d4d12d0a54444691d16a2654309788f46c468be0a111e63a4216a6589389741c32c8393e025d35284c10a11824c82653518e8884f97a1944b49a8bf12e22cb508f1324451b1171324d4a509f12e65a1e6186184dc9392a598ad15250c608730bf2ba2144187711619c4790d10f3048da2e16650843cb31f45649b0c332c15a5fa3a1365e827c96a1e52830d2f12e3044d8a5206444ab05f99626cb587325e2f5130c341c22ca319501fb06264ad06141c6084ca3a44c284c309914b43c66a2213244ca914626214b1d44fd0710a9391925a16c49cfb08543c8f18b12a5642b84d50f2ea2b49f9822a44c913146b884c84cae24f8a597114b14149c3d89f29259c8cb0613291852b364dc30d870c34c4485592263352f0632fc5744bca31ab0b250ca509927c4747317e262878fb2f446ca18c123219a90897a6a30c8795d11e4345f860a2641d1731cc9))
(br 100
(br 139
(br 97
(k 8 25 0x31c5f94e2ac598a117b2644a88f5148391129a62428a4aa3208f2548e96f21a574d2989132285750c71322ac8d9271d4b688b14524214549cc70be0fe8d88b50c29c4a88b0aa2848389d0ea23c8d11b24e528658b711616e2a8a527c49c5290d2ba1d43396d13232d0f07f0b72ec8791112f4cc4c4bf1162ac254869662562ac3f88b21e2ec9f07713a22ccb127295350990d21ac4988312e3043c9071961125b8c491a57441c478fb1dc27d3509f43427cbf0771d45581dcb72da24c4790f0d2134668550fe4d4609662864bc638bf1765044f91b20e2ac950692ea4f46685544515)
(k 9 37 0x23c8512f14346c31d4f19646429ca1847966584b689d49c2ec771352a44f88a9491354849388d1352648c8a913a4dd0312f24e7b8a191613528449d3d44c2ed0f21c4843504ca4e2ec5585508713d49d9513e0344592a10e1668a83711627ca783495923c5f1153ec5644aaba26a9884cca1ab25a4b69712fa4ec468a922249c8c9612823e83e935114868b6a9a2b225e9085b8871822a84581a0ac10849484484ad0e22641a859121214525690620a15f44511b6143050d4744bcfb1375ec475410874645496d2e218250c4ca6a2d62325fa262821142a93526e484869191f646ca189f5849888988da8261c7d93113eab8c29215354513524e26aa793b1662148a94912a1fca191930a26a9894d1d410e3dcad0c615a8d83f90a29e9389788515c4c48e9852da2f45d14323410e599521274bc439561dc49c971760bb4fc2a4970a94bccb063a5e1fc4589d12e2cc5d8851525649f098a865b4a29272d64789894d32a87850d3d26a5d4b4a222768387b91318e2543f93510a54c4389f23a11e8392f21e8c94a16b14e4c44b93309a4791d0950872826548a91d085524a38228baa184b2b42b442ada25e5f8bb08714347497a4e12746c570a910e8382a49d8a70fa4fcada8622c3b8bf17641c9f0a0aea4544789d25e15c869071d44545495601fd712b5431525284fc6311d41c498572ae534558bb5ec4f458d4d2ba5d486a2220e5d4a092f46427ca0b0a0a7107284bb234cd))
(br 136
(k 8 31 0x4b48d87334aa796b2822649997a0fe3a8a52ca2e28a89192a0fc2f9851274ac52d5d26a0b61e49d8630fe4dc4189d2ba28c66a060aa9374bcba96f27a21c3994b0fe53afe22c4ac29c871032cc254c311622616697a6a1ac4d45b4c3434bf11b23c21c528ae99a4f88992e0ea2944bc9510a614bd89693330a5355314f4dc4cd3511b17626c5b98512e1f8868be18695821ccd2fc236938fe1364f893aba0e2254b693126a30c66a2a2364cc264a09332e29791309f2fc8c893a6e818a591322cc70bd22a6645d54119a4f4b399529a4ccbd85e94f4ec4ed851333324f44aa8e15331cb718609530d5d2461864ed2d41c53c4c49f3ec58c9a94f0c74c4ae8ad0c34544285c565334465851072663a8939320a54c44d91610e2643888d10326c6089d15a10e938630b198e40c5d08753c9189f0ea4a8939232f50f)
(br 145
(k 9 26 0x21c19c4747f29c17e4397a17e618ab49c5d88b11b25e2ec459771275650f0c30fa2fc7708b23698898aea2363885292732ca684d50f10f4c49f052a1e49c851272324d44f53f2861dcac93329a27d3709509517a4d42a83f8b317e284558770ce4389d49c458732622143a98213623a264872824c421d1b27e14a3189313e10e4744987313e5d4b58a5654474568bd11d22a4c89313f46c2f852a6215a4fa8610f5bcaa97523a294ab84ca5e2ec9b85f13e618a19315c450c5291d11d21c27c992e242898842a3a46c9fa9a18230c2e8bf0c34757b14313f46c3f89f17e5ec878c1a5e15aca9593341f40f64a8a70e61fc2e84527e24c4f99a2949893513219ca9232638618294bb49d3b0c324e1ec5e8ab1522ec458cb44c04994e97a3a2344a96118e50cab8a90be46449d1b07d27c4bd3111b23a66898a1e4ec524bf2267b82924a85549c6688508d92d49c29ccd13e24cc70bd4ec31d13196232618618ea0a72f4ae99525a4f48c8bb19549c99850a9a2a4c487522632c569854850707d0a72ec6389d1fc4c89b21c9590d07f1e449d3108d17431d13063a4e2f83f9212265742f8ee4ec53c5e92f1cc2f46387e12726c1f9410ba9f83ea660fa1271f4ae90a4ec53c9311a2b45594126a0fa538938ea278939521362ba428990ba4ec8a93e0e65f84989b27a29c9d8790ba2644f89991a44c5f83a93a61897899a3a4eccf93f1561d4ae8bf3dcb7)
(k 8 26 0x46cf711b31c4dd530ee1ee8188da661ee31ca708749c66c418f610a55824cf70a72cc6382d8f624e558818ab4cc61c638931668d91911944c9095353c9f92b22a4d43f93711b29c4dcb30bd2643b9790991364ac9b9795345596e0930a52ac5ac873dc8d853a9e44c3f4bc2067b9961035348d91610a40c9708d90e2f44593319a2acbf1130c72dc9398614d2dc4389b1862945191526e2fc9a8cb27c0bc8b68193331c5b93b32a60cb594112e0c74bd4711630cb793727ea18564a72a25e4c29490ee31c0fa234a714a08711a538610f2249495542ea5e90a1554854d07d13f2ec184c750426c5ac8a833a9e504bd0e65449912130d07))))
(br 97
(br 136
(k 9 30 0x17a2350d20e6b45b89708d236688ab13e1c43c99925621a4c9710c716eae8554914b4574a892d5d417a245530f26b4cc89715e694ca94d18e4c4b892b1325750f19a15e31c9d1664cc0c774c6685eb3eca9532e22ecae84c93614eb28a18d225c2e85e91a0552f4aea322baa883194d27649caea5625eba85397e24e5583993a2a2534638cd2324b49f0870c64644ad2f12349c8d94d12d1749d9372ea598aa9650c61fcb58ab2f656449d1317e2344f857aa23ec4b94d434950d115d2ca5d4274bab3e4a8b72365b48685519f53426a2e0822746083916d21e274650f2134228550b30938aaca92a1555b48d2a24dc2648b91323227a544a59390f644c956041a42dc9d4b44f85fa760af4b49c89f1324bcfb041981234ba8bd4c44dd1d4d443c2f47f09d23615c8386890625c558fb22649c8f07f08f18c838ab29c9b828647a7a44cda9750f22545389f2725b4b284bb3e8b83189ea2e65859aa218e2549d91326e3ec43c9f4d418e3489526c2469989f29644c29d1b2a21dc9391d20e468b5863843c63464ba89f2aa2cd670fe11e9393523a5449b8792bc25c8b9274ac20c1271fda52545d45d13544c3590706126c49d1707725c3441289d22e4793224e2cc688c70d12bca693925a23c4b49f2dca50a73048e9311f65ecba9630f221e4789754c43d832762ac4f854d273445f8af2362761765ea0e2a652d8f15321e4685593d2769586892f5b42cc9591b15e2fd7110f093a1e4c93b4d42ae12a2650f20e33e4b8c393ea185d91a2acc189aa4e46c5f97545c18e4c83e9a21549a96e12a234958d133515)
(br 139
(k 9 26 0xfe13231c991fc4392115614e5e84aa8a2569993b226608cb28217a4f88791e09f43c8d10f11a5f821e3fa862844b9764743ec9192116a2464698f17e8d843c43c8f50c9a8970f219a4f9132944d458d0f1764cc558454c71f62ec55b1215643847a4226a4c48e97528a5b44693305d2646394e2b64982650f2946687da7221e6585ea360fe5fa5e11b29c2ecfb2462d446cbf0b617e21c9188f27448c6730e25e878ce863ab24d4918f225c2ac03f9f6ac833a1e538319664c85d97a17a278bda8e1f62263391e13425cb52d225e8e887a46234c106706723ccb49c23a4f8bd28258c8d98f2de5fc5384691e31d070bd2ba5c4594c116353431d3528a20e8e8bf46450c2944ca5e2cc508931060c74549f306274455752ba24e4bd5712f4cc4cc3f07913c4cd1313b17c4788991d29a17c8a89f25c56ca684f46c4bc4195d2622d4658a113a0fe11a2785f1dc5982391e9e83b8c71662ec538a113a4385089717527c3485d98e46c4e85f16623d2108d13216c318b32fcb7)
(k 9 31 0x5298e4dc8c9511565c46589909b95e50d1b19a514484344a195e58d150c7286a585e8d10a52bc8d9761734bc8d9434cc5643892128e14a2dc558c729697a4e05b8a5a4e97a368684850713b49d7b0c754c17a5449394346d2b066896458279660b749c9705454b24e2ccb98ab4bc4b9432a63f893851c992f4599372fc61ca689927c2b2528872ea1e4968bf22a29249c86886a5e8a8bf13e22c6595128e41c9b94d1a229a9c88aa82ac91b264182939512ac305210991a24acb395d25a2ac468bf2424351311b127294cd23216749c4684fa4254c25a5c4d12365b8484c71fc3046394b2cc5589b97e4ac0755548a9a24845c4a112d24e528a185296e2969396631aa48bf16a13232c9f0529a25584f4b74ad2f09098e33a938c109f2d50d4742648d8a505298e5544557117e2cc189492a234446965175434a0ab227c55919242bb827cb705aa4250455a5e43c43ccb24e4e53113917e254a690719527d3b08b0a88fe21e2345aa4e2acc107f2261431fcc721e22c8d83b91a2cc95819af61822084f09512224c5512f14c50c672bc31c29cc11ec254598a516a2ec4888b12f19c29c992264d81d4af4640ca538af03498222c969410ba534338aa1d4132b394a2d42bd192ea8384c8af0672d4bf04f42789550c5952721a2d45588d232578bf1c4242a191526623aa892d2324c49d93e5ea4622a4dc63811a508b54bc55c2843d89d14e55c93ade4cc2344397660855d2f4ac2f54b0bd2ac4bc4ccaf2f6294c095d02bd954bd270d12acab9322664dc5f04a8932bc538b728660450a720fe4ac9c84f2621ccbf0d12ae1a29399622c4dc2bc999324e49f06089d25a97a9a14a2ae54c3059527a575590bd49c565810754c429cbb11a22665a1e19624e5fa76919471f69a88f)))
(br 102
(k 0 0 0x0)
(br 94
(br 136
(k 9 26 0x11b14125e53c4ed3718e29e9595e2445f88d091a56988234af434a995d0a522a818fb1310ba8788784990f18e2fcb59470c62ac5b9392bd350a1a624345186b26c2069987f15e0872bc51cb746c5f8a7aa21514bd2d14345446ca98a34dc4dc5449e9234bd2b12b18e358bd8aa9670af4554f10634c9b84688327c91a0e2a29aa3a2864bc9a8d30fa16e438bf11a2648ca2e1434bc344872325749a88d09a95e8a87dab24cc4bc9f12f2ac81896a1e1eca991725459d7b27225ea994711e4aca321a40c87842a4622a9988ab0621aca85b87f614ae83d88d2824ecb38af0ae23c9509198e488538ba11e2445195618e8b816c7b22e5f8528954d448c838c70ba23c8694f0ae4d497a9609e5743f8ada1e29e5b94713545c5789d9172fc1acab11746c5749d8a7a3614a8b90f59c54d4b04a9a215e43d1513b5744b54b15d2fc164c70592948ba4643a4e09e1274bc91a0e0fa418730a513646c918fe2444a83595a16ebf93314b23c23c631161464985188f16e4ccc70c126a8b84d9a629e4bc99863a2eb781f486a5e23c4585693625e518d3264264398ad2fc104488a52ac26a9789996e52c638932462663452712315611a5b85313224eaa8b39a21f4bd88f504505072bd13)
(br 142
(br 131
(k 8 22 0x4f58b16e5a45a9371755049d83ea5a2d22c8294908fa9394915953c9d98110e34418d8912166cb70b72d4604a512648c819491155042d4a587b25a20ca48d1276654a39415b424c918af27e69821c4194113246cc493634c57ad607d6244c89f09926c4289115e534b48d12355518b27a4b51911713e48cb78538b5a4624d2f08734422a909172b4564990a74f421c911870ea5784394a1160e22796a2b226cbd8acb322d452893a062429e89fb125949d92d53c54cb7a8227a1172dd2125e16c6389ea823584ed4f1474842dd6f2f627c5d8a50c72bca305688748c565032ea5349f93d282a5a860b71062d29d85bb0e5789f2de54c9f85d88b22646c7f0529762d52f0b745c16e35ad652c49ca58a0a5a4847b8a593e9189694d122214214a546567)
(k 9 32 0x2dc968ad0c729a624ba94b22a5ac48c939492d622cc126a27c870af13714f49cb715a16e308939a222c7b8ab2769097f0d616b26e43834c9ba862ad2114a2b67b9192d28b83dc4f92d34a4ec558990d6244529430f72b45d96f53416e4fa2e1eea581ccf753c938a74cc08514a7b98129650c5da9a45c93a5607b95aa686094e15a63a0616e1fc2dc9f1a250c9394644c5f82d8278578539764382648731c59849c8a921166439a24fd230c71ec13d330c715c294a32761ac9584b48744c31c3044f1a2464598871464989396a08529c3888d1732651706090e26cc599d2622cca68690f640c5291710a2b4ab09b0931f41cc938751225985990e28c214338710ec30533087256ad8498b213686849a76126358ad8b31ec15e609561665689393545cf717f26c2a87b0ea1a4448912aa7b89314a4dc9088709e4b45688d08e2ac2b44c95e50c6951922a296819171764f85388724e1a43d82aa2e4b4a384ca46464bf02b5714ccc387f31a123665271324dcb1893a2a4ec35893ad21374d496a2628c8c93104ca462cc21d270fe4fd51063ad244c2d52d62408726cbb15e31c4989a95549c9d86b1469088ba560bb48c638239364ac9d8991464dc9f09b2b653c9d8c727a4645653f26a4ac53d1715927e26d0d13209b29c5347d08e919ee2c65f96e97821c5443328261c239473dc51cc71061ee4fcbf0bf1ec31cd326e1a68b8a791750c5dc8b87d1325448a8b51a214aa0a4e15e15e939770ee30e438938b30fa7b8939a64dc59cc714f50d2303291727a51ca70875448992707d6248a89087a50413c9b9461465a8331660fe312428b52945cc9b83fa460f8539132340fa3f8a510e4c83f9a616628652a7e27e26ea78d30fc49c8b90609319c3595110e3dcbb8a31322d4a082f13f53c624c70c750c3dd272d620c9b11312727644ca328e13c908a391224c55493a5e1a29189390e2467b95e0e629cbf2dd1b))
(k 8 23 0xad13116e2364e431d6d27e21d3d1393dc3dc87a6a2c68c94a16e4c85d92a2868a8bf24216e0992dc8793126a4e4264a558c19d6d24216e9e89c8be9992b411e5287f16e2a52f17e26a908b53dc2453f1a658434989352254ca8d3166154155411612d45251527e9e88a97e17e98a36938528f71412628a89914e2d4ba8fa13515a2dcaba4e26a9196b29a1cc49aba0bb0919765394708731c5b85b8a72ac98a4e4641653529a5d45a88b1261ccc10bb13e29d0713f29e15c2b49311627e5d85d9822ea2a52f0c12ac5fc9f94f34c23c4bcbb156b683592f27e5bc63849a9e9a8ab9394c44bc1ccb72fd130b2a4e29c4f87d16a4549a94d0c713e2d49a8a717e988c10732dd0d)))
(k 9 29 0x13326a4e44391b2aa5049691508721a428550450b2528164614c4c70fa2345383a897a2625e4dd3531a5748a8ae94d22a4288d91a54c4dc4b92b10e20d3b0550672643c90d2ba4cc8d84f11a918328439469684bc4395308cc093526e0d61a897a265683e8970f631c5d97b06b28c538711261e48a8c69324cc4285f0fe234aea0e10e479a20899a24287522a11a43891aba0eea984c87f12e63889a5623c0ca689750aa1648695e08f264348af11a83896a6a60821cc72745f85c52f17669ca693527231c5f8a32764f8a882ad2349c9593127628c439352fe2fc4f96614e2844c83c9a23dc5a94124c9934c264d10c725c5d8f712f07b2363fa4e23a32c8d1062ac5384709a98246c2a9410d2234590d117c25c498990ea5989d21c5cca6a1a08ea5e43a7613249c6387e12e264a08b54fc27e24e56c8c9374bc599352828e83f27a2d45589d0be3b84c9521324780d64dc9e8fe688a117f31c1cd0d09924e97868a2211a478698ee11a9081dd214740e697a660d64ec8ea7e89826ea1ab253c3a907312534c39692ca121565151ee464a093e1750972d4868469825a4349412721443288f2ba444a29270ea274638a91f5310a789724620cc783f12f11e9e85b17621ca90bb18c23c5a89e1e42e67b95914e1e48da7e176b59371671fcc291d07ba8a55c9991b24e4fc4e49b9350b349c7f11229e9189ba260f6238bf93f25c30aa2959133534b591e6385d9271065c49a9752662644e8730be2cc478ee26611a20c4b89910a7b8a7a7e23a9e89c91146c3dcb49452325041fd2b23a2c2b195708346c88a4e0fe4bc5593744c11e50cf727e9d9a208327e4ecf725e2749b9110f74c4a793927ca50b30d60acba93306a11c4790d2621668e89f2fd17)))))))
(br 123
(br 130
(br 85
(k 9 29 0x12323222c3b94113e4fcca96d14e23c438b31a6276ac9450d331460a465148c92106745ca08a31232bc5e8c909b2dcb688b90e185271395d48f91d05790ea686085b91d2bca98a710e638a292729e4dc8e91f0ee23c648af2942cc5f8772a652c6989b11e6788b84fa8a28ca895b28229ea59270538c7474a094912e4e44f8a329e49d3311e4ec678874bc274164a51164ec8693917e234488a10ee27c08a3886511a23c4d9372a652ca7952524cd0af3ec08516731cc38d325e284628fb19e9c84c8d34f4ae8cd48cb694f0a5484a289fa9a23c5e91d23e464a088b35c22e938cd11a33ca788914a5bc698b689da7249cc196314634ca088cade22e958b5a3e14f2bc5356f4842828b9210e21fc3b86310a4eca4a3a282cc81a4cd29a8682289926ca916358434d4510e12e18242823d172c621c5093d23a4d4a513a26449d1f2cc2cc8f9ae05292625e428b71425bc4c89e51cb589d2c65645183da3e2fc578268fe0c2438d71f663996146052a4e5499624c919332a6126266504cb4ec53828d4f13a214a991f1f629c8b0cb0e629cb708f0d654c8b92b0ee3ec4292714e5e8478b72cc2a4938b324414a5b8b321c28cc70cb14f5042c88f122214ce86b2f259c5984514e54d1912712618c9b11924e484a89530e21cc4488b11a2e2214cf17e3042289921a254a4891276a28234579962f46287f1972dc439412de22c5389996f116598a7a8a21a93886aa24dc59c5b86b21a2ccbf0a917a5045393729a21c528c114248849d1715e26ca78c7116434bc93733d1d09311632424ca90711525b8a10a133c488998f622e91845cbf12632553091933126ba8cb14e1c442842a72232a28a11226383992b2ee10a7d9630bf45c4d88ba4e25e5396631a1844888b23ccd08d0392f41cc5198a31c4d91914a1922952117748c2444588ea465385391d1365982750d15329d2735d1b)
(br 103
(k 8 22 0xcd23a49c9b95311e1eca196635ca794b0c714610d28d271922fc434d70e64849185eaa619a498a08c49468e8908cd5148b8cd0ee23ca50d126c2283d9262fc2988e9161a2a28528f2085294c912a16e508a49461a2578459ae59a3628a2e64ac5147d4744b8a32c65642a5430b35ac28d2712723c0e68ea1a1164395d12728a688688af26c434d717e6582bd2f2722362bca3857a9e5b44699a4f49f9371ae24223cbd2b24d4959233ec49c2dcbd1f6514d3)
(br 100
(k 8 24 0x6b94946c428c73025984bcb316e8e8638d71841dd4713727c4bc9f94320e4996d0c756435d4509316e9986baba18e35d4f0b722c49d1708d8c52da574a49232c250c9392f1f4518a795e95891a7624e604b688f29e12f49ca886b0e624c9a8c54843e88b25647c31d1b22e25e4395909391b18e4d4d7514548b33ec09d1eca89191125643b83ba4e5796511712e8e8c101d45745cb58852cc3f8a31261266b859927276438938a795e21c4993b23c46423d270c61ec6b90d1125944e947276a28598612b2514a893b11249c8c88f2c24d44e85f27a50c4396e658224af18241c6597e18e1f6978b717e41ccd)
(br 94
(k 7 36 0x10d024a5e41c5ba3a23a6b94f28e2dc8c8872ca584a894911a22c5194b0e6a795b1472fc8f899a4610e9b94327a30e6b8b596623aa085ba5629e2a28e94a292b389c9992ce1ed2701f4af2dcd104990f2cd5311d45d1b11d20e52ca794356413e9384d9822a4b184f88b10e578930d753c8b91f1462ccac9f61262365fa7628646c3ecaf21e4644591f1464cc8b95917e2cc8f13914641c4344d8990fb21c3292320e9391d11d2dcd3)
(br 105
(k 2 2 0x28623c87)
(br 91
(k 9 28 0x12f514d10621648688b12e2844c891a3a5ecae96723e4fc9a9172b208e3343352f23a2868684bd4523a29c868504cd25c2be8f8f643c5fa662825148f14546c4752315128c4753d2cc1ec5189d11748c9093326a1942364ac5f9368688d2ca4752703344b2cc93038847a4e4343988e932284458bf2cca907b12623c334bf21e2a49393d2ce45d4f09ea362a43289d11e484ae90729e4d46888d1464382749b1a249c26d1d2bc5049c9350e634468a5697a865045095b5141fd1b27a1841cc8d88f142274872ca23450d4f0528c64d84f446a8a2649a9470c645866a1a03194a3145089d11aa195e09d16619c86a864d4959773526042345fae65485149c89d2c25648789b21a46d4311b3358305b16649c53093a8253c8f9392421a23d868a5e24e5488d12b2826683992110c2993558c434b188b1452cca3a3a12b334a78573061ec58d1d31c0b2528868fa53c4d8af10d0e64e83d819873214c70af8e68d86891e1365f866a1e99827412ca921a514a899a26c8793926a4f49332c27409d4ad4533413659a3a1324789311a22c578c727c28cb388b8af2825bc628cd2cea198f30a5ec46d632ba11a9a93f0734ac2fc4ba4e14c46d330a94344349594522e8e8514cb15e498c113e48d3b)
(k 8 29 0x8784388f8f68d93529e1ccac88b0a2a3647495854932464a7a2e25e5188d9ae638a3a8641c4853b4845493d1a258cad9333125044696f1175c46390721e4743145788711731c3350f0668d899a3e18ebd893839866966345170b363c2bd7b1261362a4c70d11f643868aa2284878688ea35c3449394311a2c88b84398e62a5e11b45c2ccc524226c468d7152c281ccb315234463a6a0af1325843993d11a41c8d9a2314c295921e4749389c93d24e4d42c90f11a10e628b08b366d171aea5849cb31162344b8732c64d45794f28a1668f88fa3a11d45d212b635c63ace2ce2868b9331264d4a281f4af2753b023aa5a36564b089798e8b93524247c8794f2765152b32c2cc4bc2cccd23a8d92b0e6564a788b28e5444688e98a18e5194327649c4b90754c1464744bca6966638cd1165649393b09f98e4ec599273ec8b8d148c35c9f)))))))
(br 103
(br 139
(k 9 32 0x528598a996e5049f8572b2a68bf0f623c245032d62f49d8d31352ca16ea2a2616e46856aba2263e81ecc72bc34d2721a0ad1d4294ab44ca298d2ad1331ca493f286b289f2a64c89590a1522dd3d0aa1a45655d14523264cb59730f652c8188524634c54a9a1232dd3b26216e2ac8d08c94a3e8bf0638b34d45f95329a4f4958850b25242654f2764c44a91924431c5997a1321328988d4342bc3e8d329e2f42ccb72862fc56a4e24240c9889912247a72042a5644ca52b2574a487b28222c7d90d3343eca1883256584a088b12b2ac2b88f15327a89852a6a1f427c9924e434c9020ca512123c5aa8a244a095910a48c9d8a2a621ec5f8490fa166578572561945b84ca1a15e45aae0b755ca094b2062fc69a3a16e26a2dc41097152478144ad244515490ab0ac1053b0ae2345e8a2935264868296559734ac8693b4744747b10d2862dc6395e49d2f0ab16e1ec2f87d31617d3128e811ca52dc3b97f1752c24849c96b0ea3348694504590aa6ada16e5f88e97a5985f92723c2da6691a16e2065492753c49caf0a9939131504b325615ca494f27649c578913124345a87b1322f44696550c504a2856992286a687b17a434fb46c2cc49c468a6a3a5f4a28591061dcab28611a3185f13b46c458a29a2154504b70ea4340ee598fa2365085d48daca1341e94d16620c3e941112244508ad0aa23a3a8549352acaf08515246c5f8831162ac9889a95e4ec939921162cc548ab2d44349891923c49c5f53528a1f450835b162b42a9192862dc4bcd111922c262559350b21f47d9435045cc549215bc1564191a08d44caf05bb161f4509310ee55d1d0630ab234938670f21f45088330625c68943116154570770ab214498831162bc5b8572cc4640c5272764c455897a421648f059a3a32411c55a9a286a285996e49d1b294cb)
(br 142
(k 9 29 0xba82ea5989e9964c41668da564fc9ba821742a56524252841d411412cc418a131c868a4a5e25ad286b8a61c4cb94d16e2cc6654127e4f4c896d2e20cac095934ac2854aca2f4869892421532564c4b392309b41c9f95726ea090d242ba8c4881aea9790a016e3086a26ca55d44888509214c468992923a823623641ca9214be99924e4b4a8a8218eb28a1085282a483124243595031c44d1b2564dd75504ac8534c7206b28b288a2ca869a52923e85589b89baf24c82298e236e285ba0e1f4c389f1374bcba897a1a29a1892151441c44c9894d2061343c85194a8d881a7648426c818529564dc5b88322c9f8898c59564dc86a560f240c2dca518eab835ca50f240d2f1a610346c9792725a4ec959212ce4fccb0b70c7264458bf5154f0639422cc44855a7e4acca8650d661cde89f0ea292969751522f4ad04c99628ce28ad08a14c3098724e6549d93716634c919132829a8a293d24e56c568cd15e59c4193b29e654b795324635c5f8b717a0fa4352b28234c2650708b25650455a6e44c1fc2cd270a4a4e8183f91624e95831a1a1465b85995a3322ea4287d1665e42ad410921c424e6b9323165e90d2922b4a946cb5)
(k 9 28 0x9898e14126ab2850aba0b30c2638531a4264ad0ad0ec1ccbd0ac98e3e94b09914a5049b92150c1f48d04c8b6a989f8ad17a3293b44c2654d07322c4ed5713707d31d1913b40c4c490943282584c99590ac93531d130ae35c338988ca2f49d9f61465a9531462fc6b852a8258c938ad0991525bc598ad16e9686910a234ae93d0b7146ac89f19a53498a7246440c8b1924845a95624e26229553149282b1849d3d40c4c5211a24ed1b098a422bc32d0d24635c6686892b5144688c8fa29ea686919225648d411450fa9d86b8a50734ec990a526249c5a8a8852ada5949e88715149c4acaf5044c47514d5245148199a14a968a289926253c4799214f49cbd2760b32565292719aa984785eaa61e4318b5196294a29ae16a908b98ab2be4dc6496b262514668b54351b0cb09b46c68a1e12116aaf93d1222a45e8549ae5449692b0a94344d84ec9313e5649087b2bc17c13690a624b45e96617a14a648af13232c8192b296a18262a899226c8688d25a668868b2a9a54c6693b26e5650f12d075294c994b17a4ac4acaf21e9a8988a526a50c4d96126e3345e92d48cfb4bc24626eae946484458b51a253c26e91a761ec4189309da468189b9a62961ac3d850d231424d9492be54c8c9592da2469e92129a40c8d88b31c6588f09b51507)))
(br 100
(br 139
(k 8 19 0x11b08f24e10d4ac4bc871853343a96619aa18a92762bcb705b95e9a8950930d62a49a8c123a20c3b8a28ab11e1d49a9663144aa2640c528fb0ad10611b29446ccd08b2dc4c85695e584b313529c478bf1192626094f1450c12cc318a912a294b68ab26a898578cd11f44c4ccad25653c2b8c125e27d430569663043189910624c5f91340c29a569350ae44c14a4fa86264609f663817e8ea8a166938a7a3623e44cab0a1a269884747d2a43a81dc598e62fc5590d1524c4938398ea9a828a39a2623c3a8c510e2ac93a7629a4d43a92f30a18a2b4b312f0f42245511626a6148d08d312908a7b1a10e2ad1d09d4f4af09d26219c8e8e62b8338c66145385d10a2b422d4510e40c2748198a2c21dc939660731dc4988315a5dc448a114e18c5991f2ac534598771164848f294cb)
(k 9 26 0xb70e25988d24e4349b88b1564c8ad11b21c17a5b86a0bd2cc550b355416e4ac4983f2962ac3f96640c4f9822062a4cd0b32bc18e439461569d847cc70a52be4ec5595e89844c579030fe49c638b31528d8aba6627c4c97e11f25e638af0bd46c5f96f26e8384aca52665044588d0aa2fc9d9134d41cca78a325e27c2dcaf10e10e838a520662881846d0321c998819260ae47c9f95f2668986308741c3147326e085624a995117a09e4597b2da5049f8a70ee57c4488da4e18c8c9352ac57c4cc508a52cc9b9a30fa20c8398728251c3d93b1162acbc93e6b85f52f16e44ca4842ad646cc394129e1f427e4bcb311325c3fa8a17e3188d9162369d845a8e12e5f48d8bf0fe2bcaa93511a22c5b8a70fa548214a929a40c5993b4ac2641f43fae6314579350732fc54a1a6585185597e6688b2b2314a195d24e1f4538a12624d4b30b315c21ca90af4dc304839212861f5131131072a49d0ee1664f8599132542ad031f62944cc9d831a3613e9087d04aa36b887d2325389f30a2949093326a12c9b85b0992ac6055d2cc2ad3f08d07330446c7f2762bc9b8a92f42ac930ab27446ca98a315624e2ad2f3ec475130c11f647c5f899282818a08819322bc5e86141cd70b716616e8d89995229c4c85491b2944bca694146426559119132608438a695e9a85347f3ec46d4309341c2325048da3a2dc9689914e3ecae87115250ca315527a4649a8fb0a31f654c1f91f21ea190744c132146a0a36474264c111b50c5045b2622867d89aa061568988c8bd1528386091b1fcd731d23))
(br 139
(br 79
(k 6 27 0x12b51493935294508971a6574b72cc4189329622c9d90d11a264488c71820732cc9793b10624c528891821dc4388b474558af12740c5f8fb)
(k 9 30 0x484d317e584479390c10f62d45795713221a2fcb31264751314a3ec2bc69a8617e9d85f82a4bf29a3151d46c2fc2ad1b2425747d8a715e294a188749c1ad2f08311e2bd1314246ca29311322a45051d0c62364595611eab84e97e1f44744ad1b33431c5e8731065283f8bf34411a558d13041d420ca519a4ecae93524221c9f93353427295a3e1452360bc9092727e4cc478d69784184191ea18528d12ae31c3e92710e10a668bd28646d2309917c48c21d1b11b33441863132434a70a68acabe27a27acb88b50429a505710ea4e4564d10fe2a45c42c93a54c4599a28a8c887a6a528a290e5748698917a08355c57c8c9352b25049e90d0970bd332422568d93f13d21c5fa3a29a0e69885f26a2fcc495d13291850d5314a232a28a1a8230450d353362ac23cbf89a97e47c47d4521a9c8a09194ad1305088f2ac868cd14546c8e8bf49cb3135099126142b989747410e5589d0fa1ec3a94144c4f5310ab12f31c47afe11e2ac8d08f8bf2628989ca825ec9d96125656c8d8832324cca692f5144ac5793f2ba5149a8b98ca2768797d2c28684f45f11e46cb30439664752708d13a29c559331522cc5697521a18c5a99a13208d1cd451065d49784c95e29c4794d2361ec264ad0753342a8b534411e9e98509747cb59211524649a9ad2b621c2cd2711628a419650c666ca782423da9a2e2b28a90978e6594549392b220d351395042753b24e27a534b2935585430a0a8a4ccb283998e2aca7927106958a09731664bc879972be3824f5452428d807d5f14125c9083193a2cc9c96b0b32ac156b298e2cab9a260c71cca793f14e2648983996621c458558b625c4192747434a549590b64cc2c82c91e22c4e91a529960ab23e898b0a5648c4d49d04f53c5853b2de272868bf08723a5ec9e9212c64ec3492b2c2464b7a8a23a9995307d256a690f0a190e93844c8d17c4753134cb7))
(k 9 26 0x8694d2aa4ecb70fa2648994b05ba264ad5715e166cc8a6ade156c3897a9e5040ab5bc97a5629cc090d2cc5f96e17e3285fb0e1126093b29649ca7913122a99070910f616e2b513127296959070fa2dc4f4cc608ad4845494b24e524558771734ac9b0a498aa084c85316e5985994a0b72bc2fcb31fc136a790e2562cd2f0ab0fe2fc9794b2922bc5994e8d8488a740c54ca68264b71575052310757ca783095609b534ad083a461812dd1322c1ecbf10329c5aca09230a6a9e48cb388b20e29ca4abe126968429468d8a793316e5649e93f2561468f90709b40c3585594e9798e23617e49c3e84291b0aa25d1323e2942a295a5e2369188990e24e8396e2cc8196a2be282146504c725e5585709b146318aba2625e9a93b1669b88684cd2f07b2922b6a9a462463f9671232fca7a3613646d03063a064991304da068384992f4ec46c40c4b22c2653535c26c2dc9f09f31c434a910728c558ad0c7194628b526a4ecd3)))))
(br 103
(br 136
(k 9 31 0x2a2a79512be51cb08cd0ee5f425e8b8e619a8a86197626a6b8a709f9322944585925c25e9a8c314a57d9913926a2ecaf07f5bc4d49f9a2558b7aae2dea588f8aa12e4d94325a1568589d9a643c1fc53c29e9ca56136968ae2f430c651a21cc8584b53f50c25a9d8d720a53c898a54d44c4a887f12e34c8f91e26a34c8995b29e564a693d45c34496a5e07330c4f8a52164bc2cd3114e35c4289b1312b4c18cd13d19a35c5713d34c6155943d370af2261662643e97a5b44789ca860c696857abe1392da29c459592645587b0aa534478b326230c4b8bb1a24d85a90a3244b49c99a1768584d9a64150d04a8d2136388bb0951fc4b88b14e15a3c85d14319c15d352da26a2bca52b22445e84b5132644548f91e26a2bc2b52d113264afa8215a2445790525a4d45293e27221cb192d1ec2ee27c52a6a57d030791410ad1a43ca266981c49913634c268b18ba57444d2d0aa26a5e93109b2948284ca2a61828689a6e26258d0f42c136879032262265e89904da269c90b13d2946990510e42848c713121745284a8a54e41fc6909b5dc9688b91e14ab68c312d42c5747b10b43448c47a066698e29e19a15a2f45d88f14e504a59154c44c53f26c5a89915124426c399471fc4384d94a35c262af8632c64549693927a2cca098948c4fc5450525a898868bd14f44ca893d19ab683fa0612a14f4fc3191331c8184aa1a2264c89b97a1ec44d411aea18a89031514349891514a16a3f94330c14aa184995e226af857aee6888f886a7e698a79631ae19a9893936e62cba92f45d1b)
(br 101
(k 8 28 0x21a1926b846a2621a40c539432ae9a8b78ae2424f8a398627a4391f0974d4a18631a28994d2ae52cb794908d16690840ca546c4f89f9521769189a9132de3a92d0772365789091335c87843c96a6a48c27257943176ac8851424c50d02aa8a1ae8d90f0fe64a5e25e46cab89f91b514bb89728651ca58918c315e4388191e25e2a51f22aa089189f2962ac3988b28a43d3b02d4d715ea185291b08da7a9889aa422bc731410af46c4909915e4d4c327614a14a81ab22e648c388b35bc4d45152137663c3888d9ae1d45794119426a13261a5e21450a1a12125c57a261232269f8732de484534a0a3622a6495623640c458469762b25a8b31861e48f45c1352949788725a9092327627c988ab0bb35c6187513243d0b09092f2949e8712b21fc8f9412c6524a894721648c242459ae574116a2a6a43445d130a94542bc899a20a546cc30a525d05)
(br 133
(k 6 23 0xa5136a183f0a6234248830a51cc4b52315623c2ad2f31e25ebe95a13eac9050a52644bcc906393b2b49095343c31c4790f0c748c4697d1925648290d0e21fc4b88519c2b431d351ec458d3)
(br 105
(k 6 21 0x1f88a1d42e98e63ca288993f5642b89a8ca12c4995321a15e2f51b13151c2647d06387713e2f49930c44c8520a23c4389b)
(br 141
(k 9 28 0x11aa790a6493d55cbb09b2cc3384d94e31c324870fe2d448caf1220c093652c5785d27a684b88b54c4969152f45d49bac62a24c8a69231264545a98f21e47cc30bd35c35d1305356524d6d06187f4bcafa8e1455446492b2a65246856d049ada57c8fb2a4b4c29155041362bd2f22651c324cd25a2d46b9152a435c5e8a799217a8996316d5045d49e99a1923f88691a11351c5dd4d65465466b0a2d48ab1229e0429371365854557c2c82c2afa9a40d2115f4e42cd891a22f45b52d4bc44c32545264132438b3192534919374f44f48994551ca50baa9e1329f8ad50c30c30c4a8770f21043588b1260ee5d94a32430c649322d45989e95e0c95d44c8668771925795a2822647b0c91432bc7112112a2862e92f14a154bd14317a2a435cc90c31fc48caf6251702246934245c488d108a434a4895142a289f8b313647c9e88912228424cbb14e19a5491e1523889788d1ec1c449aa22a6a38bd0a912f256224cd324544d7066a8a2a42ed6d2ee5cc9e92b50c35c668c753c5d428e97ada544a18d726e6842155f08f4343da261d1545231172bd05)
(k 9 31 0xc718e8b9470674fc959032da514a995f2a255819d132cc45ca198626a3594b07321c8793711326c50c40d4510e2bc4d81664c95f2fe51c6708713226c484a528a51c87a8663891a6e08ba729a9510e22443492d2423344d833b265595a0ad45481921262154328a528a0a545cbb83712e26c4393729a2bcbb10a3348d09908a9591262cc9593d4fc2ad1f1864c53929a3349088b2062145314313e2a45988727a5bca59371364ac9f91f027d352825ccb19032caa195d2fe47c9894b28a6390f3241562b42b5530565bc57a2e1564b94b21e14c9ba7613544d0d1431433248f91e043456ac624ca58c74d53922a43ca693d0754c4669210aa1e42588509923c2e88b0d23d83984198e21c5289b14d14c3d88f063a2e2cc3da6a5e8528b309ea7e14140c671364c94d26e4ac40d2308d47c2350d0b5154534a297614a908a890d10d484bd13f10344c399371ae9a8478a2976b789f91f52c3449fa1e13928e29c4b917294a593723e4844793b1212f411e8993b19aa88899872342d45e93226a19d0f2b421e4c87f1764fc468568ca15a4784ca1a3c82642ad3513543c4d8a710e2f69ba722345e99910f544b48bb13b52c4d52323e484af03f9352b49e8a92de4fc8693711e26c6b89b95e19a5d99209944c478d72925d4a692128247c918524a91362ac6b95e15a6694f28a52ca3a5a9788b8b095140c4d57519a2065487f26e28a3349aa4212a335632562069188b1212bc26a568919865b44798e28a262514489472a221cad19a30c9ba8605291e979360ad2bc45cc30f2335151ae2a6264a28a2a5e9d8a19391614bca38c78ca47c2953525648c5789ca2a2422b8a7a6e35c4e53b4fc1365688f2624ec459450f64e52d0d726e58c4dd5926250d0f09f923264878c92064548b9512622b2908cd28686aae2fa4fca394f14a44d05))))))
(br 130
(br 107
(k 9 30 0xfe5288692e2146687322209b4e45389195627ca58550f2274c713534c32cb889529226c1ac731263346995e1965d848d3928e5242ed2f29650ca30508a34e449cc73041354e4c319aa881fd3514631cc909392f45c4d90d19625ca7864ae651cb18932a615f1768b8932ae4343fa2634cb89491434fd450ab11e4584f52f26a1829197a07b07330c1ecc730427c3b8c728c8589790e0c6498d313b22c27c4a8e225e668648af3146a429c8f2f45149f9232ec155350649822ec478cd13a5345090a24e558508cd18a9c8579370a330c9f953176246638ab28a2f4a504e95e13e528c10a52aca2855a1624686822d3531c51455aa214661996908584325370bd55c5b53b2ca51c4dd3d1615c4bc98224626e5ea222aca09490a326e9a8514c318a9c84f8c732d154bc899372aa4549394528e1fc434a717650452893a2e5dc48c8d13f21cb89491394842263b9275b44fc8b12f54c294918c9242c4853c39a2ea189398221a31c4d9112ee534ab9372465c4a99492420774bcaa97f2ae4dc5398a50cc310d2222646092f12330ca0aa225e2ecb68a513f49c6291515e45ca48c9a821762bd4305753c23d4711322cbd12134d1b)
(br 99
(k 9 36 0x608219174e49b9412da13a888cd15226ca284e89f22a305471234cc19d770cd5344cd1f2a61828581fcba8cd28a51c49d5f10a53c47a7228c6889b1174aca690b12721656ca5865b1226c3f92b29a9088ba3e2265349591f29e99823d275dc44d5313927c2729189f1a24d5111332a65dc9092721627d3729415e9388b8b08aea72434a2a4e6084f9465b4a08d32162724552b026cc14e52112122e174a091e15526432a6a3344dc4d8a30b227ca51375345151f13a26a8898628e53cc98304ab2fe2145d9770c60fd1708723c4f95f2a6514ab8d32165349992108f3353f09b9821828b91f0c14fc4f53328e21cb696314f4d43e8a5282182455132920ba9088b2f430d2724259c9b9530ea5b4b188b176ab8bd10a53c919470c64fc5589f2162264f449cc30ea1cd612ea2ae998a12924d4a688895e2945487d10e334c912728e22eaf8af2225344d94f2ca0a953c0f69ca4e918938a624e5191f090a2eb69330b313948c5191f15e558524cd26615651d9b31458c5589905353c5788a19a2ac28d4726653d4114f09b18a6695f246a988b857a465e862843aca54cc4a262fe256272939a7076af8bd0a52bc27a3fa4610d49ccd12728c49d1322261849cc334d1b)
(br 139
(k 9 29 0x5284795608b1665284590d22626a598a9272246558529a247c4d5152bc29c22caf2264348d8630af0cc49a9614a19a579766585292328615623d2121a4e49f89122254c9b87327c24e89859276176458631662144a89d13e29ca2891304698286478c149cbd04e4990f20cc2685549c0fe4f92122a24e978afa8628a4c93d3044bc9d0bd55c23c5ec770c64acb3a4e55c9d923126609492da314469351372ae3c94b29cba81352158c25d4d0994445349092723e0fc4e9a61a625c8713913d284438e227a11e938d31ec4d433e4ba425049e95f22a48c8f83baae5d49c9960b0b3e50c47847a6e4ad4527a5bc66a3625e46c4bc8d89a0ee608a684d2ac46cc50c10643159f13e24e4e849a1a2368889d9592269c83891b2541922345591f23648cc111f4444e86890d32c628662be292b193b18a9b8ac9574d446cd314d1395649e84aa8252c4e59f1416641d8afa920d14dd4304a0eeba84689e21a4f8b31492f44e5351a6274992bcc3)
(k 9 34 0x11a13c328570be4ac558bd0c32ec548584ab21a2729789083b986648ac976524af086ac657c9d96d1a2594ae95b2364bca19452824f4c349c4d91322222c8f055a1a23c978c61462bc659111326145497122a44c4b95d11634487043539061a1a56d2f2ba55c5152149c9591529a4dca19111769a833432d271324e4b889cace4ac59d1b135444469331432a42ac871162ecaf2942426191324c0c31563f96f0be2c232c5289909d4d4998868c34bc5553913650caf0c6196438578ab1965da4e4444dd1510d46d2321654c52c43432d3509d1924dcaf2562444d8972722a418cab0c12f45287b10a1964e4358ab28c999410ab45415e618870fa2f4428a526a504af8a3057454bb0bb23c85a4e242a691127c534978cd2a6256a285452f29c4dc66a365042bd110cb2a421d0b0cb4d4918a28cd4cc4d51315949d1f09c95e1cc6594d13a42ca991123624cd30c90ba1c4439113023344b88508f24c2ed5913a58ca293513254c9d8a523e42d3f0b091b19f4bc398d311f4ec275110c95243448f182434af1222544590b19a4ac5e93f13624ca993753c47d47))))
(br 133
(k 9 31 0x87a225242592135c2e9353025b4a3835cbb24ca589193225e4449f18e4ac12235c9517621e979131529884ccd72264aca505d98e11e89a7e12a698899752464acb39572420a544c438831265353f1132ec9795a1531764a8d32ce21c48d0d11650489860a422b49593f53c4d497a2e2224dc978572561cc9f8a522e2421cc9f4ec23c8992128c43c444c747c4bc8f96618e1313050d26a2cc698bb49c22222204899a88865a262f94d4fcc7176544a286592e2b24f94f0cb135444b7a5e09f444871131961ec3a87325657ca28cd14a56917052a7e4bc6b83f09e2f45da4213e2ecaf94f22e4587f065a5e4b44c8d115a1fc5991e2225345d92f3044c44c8c129e23c4f8a699a5449d91325e8f84f9332c651831c9a86758432c9f15a264484978c714a18c971463045d91f17a9395605d4848696526e0ba9394510f4b452c96a6a25e9181428693745c9884c91eac88ba8211e5289592725a8f8878b305993e16c5950f1ae58c508650ee2d460a4e6584a9a60d6254c705852d31c9394615631c868d119a564a0895a621ae3b8689612ae4d4978b52ce1dd4b24647d1130c22e608ad0b289f0f6939310e65d4a198e504a8863a7e32c4d50f22222699887828a9094730a594c7095434c1132504aa87710f4449793627e444cd0c11965d43c89f222334a19210bd18e2a4669632ae514a59171423987f13543c5148b35cc9)
(br 136
(br 97
(k 9 22 0x5dc52d312060fe47c9593d4dc4c57d13723eac88fa26063a2a8f95e2c647d67139334a1827c9b48ca88b18af14344cb692b4b4286638d32a25bc31caf46c25c9ba761a2869a92824f44795716629c3ba5a4e46648d2a226ca98972064d52f1030a9a3697828c8f1311fc4ba8e2069e82f50325eab8868be17ab3847aba25a9a89f13d14323c8992331c4f440c8f45448c55d2f5ccd709a91531c5d857ac61321ec5a9612a663d4b13547cb788688a98e6988a94b4dc4346998a2966589d1132724c4ab9672965049d9af11367c608cb2464f43ba0613543460a5e0ce50c8193723c58c0fe4aa72504478c726215ea18d146d1709e8912f4a595932e25c11a5ea5e2da988265374d44bc4c50326c11e529a20a74d44a96f2d2544a692d13d23c6893a2f627a8b95e26a56426d3127c40c8a92d26a26ab18d719ab089789d13d45c29d2d262344b30a9ae68f824caf0972644dc5d2de2b24f89e8992de9789d94e16a594c1262958aa8959632544ac9b2c226e68a3612a2446088f15925a4c88704da866b8b88953344545e9a62c62949d31d0f)
(k 9 32 0x4fd1b0c753c469512a61ec6595d21a5b49a8a520652c4790f0c708d32c52c7f22a2ac2ad0316615e9a8c545c5ec9f90f2365b49591f22e5549a8c12a22343e8c551c31d130af2864d44688f19643c89a661764986588b95e9789a85ec95296264438ad31ca89670ab32c9f10f22a9d814e4a93d30457829c55234c68c513520652829cc15744352f0a7334254254c1454428868c714a45c51935116574a8862a2a559ae26e2820ae1d4532fa4fa6224c469632544b4872ce2628f85d12d4bc15a9791f5b44c8458fa0af45c4f91e17618e2344799510a5d44c9171c42ac9b44c44d5116a09f0f64bca994111aa78650ba26c4c88531418e8992e18e26c6294a0c509f4c4c728c28c898c612f2ec4bcaf88727cb19472a68784d9310c643c479664ec2bc21d0f18e698638304c71564d94e12a25c5d88b8215234f454cab13d51cc4855a82156b393b4fc2ad5f0a8a3650c6308d3044f48bade29e4982b8ab2bc11b13d4f27634c9a95f2064547b00fc558935fd7512d50c4347b27c1aca18d313627c8f13122e2345789b43c554a794332a5449d9a526e50448c49aee18a8688da622348b85d9314d52f03895630446c7b0ab4cc8188f1a62351335cbd))
(br 139
(br 97
(k 9 26 0x6886718a234a196f24e43c4f8b515934c3449b95e15e898ab11e22619d0d14311e34d4b08f08f2bd3d14b2ce4f4628b511e49c4d56552425c12633a1e47c2d84317652c5942d4478a50d15949ba72314af19f1ec49c9d1bd2b252c9893940cac94920656c9b95328624ea5831a1e24e5996f1a224c99262cc8acad220627c9c89750409914e534b3953514629131a2818cd2da35c9890d2de50d754bc5d416a108338c62ac9e923166ac8c54541c4468c52964d419d0d2f421a3b8b32066485290316a49d21095a920d21f46687121a93939126192988a6ada262328a6a8a2465a84c98a09918c2643292b35a664b68fe19c6892717a314a513d16d5943291513d4ac484713122cc68ae215e698b1863a4e4c433893a5e15612a529ae18ea2a828d8558468fe2648f8a693e2bc47827a909923c82ad212f4534649210993445159515e1049e8bd4bc8989d11509d0e631c479921d449cbd15d192468a2a1a32abf8538bd0c62be9b88f1a28d93914512255c9b92b5345c424e3193267c68aca40c9507513d22a4344e9323283a89921a514a68652264bcb290307f4e45eaea0a29155648693248c498a113a0b42a8750fa4c43c8712d413212651ca590d2f49f0fe2d4538b08f246c4e91334cc103a8b34d4908c92ca2944d54d2ae13ca288f0b22344d48a9412ba5349195728e52c8189aaea51423c791823b88a95f13a13a9a84f8aa4483384f13e3189a8972621648f93b0c6398868652422943993111a23c27c8943c2bc81a362062d4a08a529a57490849d612fa17452c8d4d44d4c94f4434ae8c1272454a288f09e19d4312715614a878155352bc25d03344cb)
(k 9 25 0x1821272b48f8559829188f25e12a21c478a924c6289910d18e8986096624e44c4391b34c46c46cad2ce24c53a8e13e54d3b11b09093146c8694911b50c1cd2f29a57489afa15618a3da4618234c2bd0f24c574a6b4211b174255232ba27c49a826b822c8521e4844f8b30c71ec5694a1224bcab8b514e50c34c919150d612caf13d21ca08c514a4355913117627c8a8a70ae5649d9271662ac6990d1ae9a820c3122bd2712727a52a364d42bd4d0a954c49c9f07924e4ac23d3d2ae9898e59c9795927626a57a4e0868191509e1cc4988f0c62cc42857a1e2ec504a1a3614e6244f91615614a4590f4ec26446a1a09f2bca932c10a5d8639666683c8c729a6084189a95e2345d8c144c18c46c4f90d226b098929a2365788912a31c29cbd09fa362bcab09ba8647847aa61569783f9412a62245590315e49890865a2620c9196320654c7719527a534c289392a1263f88d15e6081754315e3343c9a930a5fcb982f0d61dc5588d9968a9ae64939))
(k 9 27 0x10e28c9589927e5348f94127a40c8a94310a2b4a395326e26e6091b13611b21c3d97515a2549b89b146304a70e633449caf8c391b50c53c9f18948450c5787d0c61d4c108d93d49cb19354fc46c6709fa9e49d570c113e2bc5691b0e61f457c9399a294a69352063d8294a309ea4eac93229a8f98e2b647c558c11264bc2bcbb44c49c4fa7615228c5e90d04f31c5385f1314bc3d89793e05527c899270734bc40d3f0a71a49e85e90a454c114d25e50c988a12266046688718a29454abe12731c9a96322a5eca893327e22a4f83e9326049b8a92bc2a28d97b2c63144353f0be57c579352ba262998a7a2a27c89956156434519310af44c4351527a18c2a51b32cd71512de1974344ecad951262146555492bc4d5130af4f42f4870af4dca0a4e0feba89a8732822ec6094d2569c84ac4eade8f81dd2113747d570899564e495a2a13d26e979391772b64f93b40c15e938a68a6a42b795722a4e4afa8615f25e274a751c45496aa613d12f2925e939099295271a2504a99710be5351b04f527324a084a94356449cb1a724d455c5294126ac792d19a156989131371922949693513728c3d95e13540d4d02955f4dd1b09b0a3236939130f64d4bd0a6a6a8f98e28621a9785da3623446ca509a9462f89793225eaf83b90332c27c4dd211fc4d46387f1768989389d26a31d3d35cc3))))))))))),
(br 121
(br 102
(br 107
(k 9 30 0x2294aa684fa825d449a2e282a288bb425e445d890a628a5049ba3e1d2294512c241c15e5294146c5942954d1822a4628d228224c52a16282938a48a51d43a55d0e91f45a84785a94d46c4ea5a22e908a68a6a3641c8b9231650db2d6a08a2af228ac68c514a4ecc08b89654b445d6903caea9390724616a9084998254824c9695246c3692122446c909752d23048395d246be93d0baa6e4b48d97d1520d42299d2e22a646d4d1173143e8baa8a4854909f13a13ea992114a24c690a90922d23ab12588a293316a504429610a9624aa951262484749690c222d0d0a294124e50caa8c52a42ea4b4be8c12c249cab95217ebc9211462bd3312a0e6458398c2154b9814a5497d514b5169164a49890a512333c0ba51a9e4fc22c9b0b52fd1b02e93e46c918a51a423e499a9166144348a32461ec27d491b6254c483a838952458cf0852942946108a86a3a13722c5f8af15d2c42442445316286860a3625a4cc469511462cc508c10b3254d48c51f40ea4349b87b19e46c438bf1661c45088514c490495045742363c858a4e474c6a925c4a085114a254b50a109216424d491842fc5a89314a29a5255327a8b85890d28227a8bb12166b089694d16616a868610b324ce944423653c4987d2c22745790d25a22e9089094121a4482aa16aa82eaca1465045990a0ea228459410b61dc4494f0e627445c7f1464a851aa623626d4507108d114a914f21a5288697726e2148595328a14a5484f4cc514598228fa24c678a1112154528a32c42348b8b314a2742296528a14a548952fcc9)
(br 131
(k 9 24 0x55851d4d5a49d95d2aa1d4be8e90a556448ce119225a48d2715d5445a48d0c92b2b08b092728a36c2e9591921f4bc8a128647c4289f17e5554905da4645c6881dd1736c958bf2f22a44f8c94dd6d2b268ac6aca8a48cc29492f25a49e92d2ba1d4429a72c229aaa852b1215636c679632c230cc915d49c3253716a9084f4a2a9a4cca79472b25949f8bf26e19e6493b24ea9832c689211a633c5d99551454d4f15a2d4548688a29520e6ac8e11451a5790c319e2a5a9073073564a6a9208b1761dc9e85e4cb17e439431862b6958d30bf186259555148fad60d22b25f4735840e62ed4514626c8b9b662425a6188b16a1a45f8d112a2a422ca508736c9e852942316b08b488b314ab0d148c5e4ac95e8e85849b8b09c25454938250c628a7b164743142c4a7b0a5941e5ad1a20b28e96129250d59151292a9845cab28e50c9fb1219d57447a4e1336157914f1564cc2c87d16a12ab08a33123452d05d46914aac98925a5446893a0ab4b4998a513b30c2bd2b22e54c4dd2713a2fce907d2a645c5799233d11)
(br 103
(k 8 21 0x45a3e0a622c6b10d166418548e61a68f8d34348d97d29610d0ccb30b316c24d4708f92b4345791654c434a090612630c730832ae54c30c3eaeec38598c95847708d0b330cbf0b10ea23a8f91114a5a9430a90b153c5686116a50c9191e0b32b62168f92b46c3f85f8611cc42d6108954469847d4550c46c8f8fa23e619471872222464691e4382c54f0b6484889692865ccac8830a52b2a9851d1f14a484b0a8a05b514519212c244457a562365988892d3241628f88e11b2d46193d29e50c889231420ae48cb347527)
(br 95
(k 9 25 0x14a11d2955315621c74949262ac8572c2bb9230d2574a085188724c4749f06b3242945044390d324908c21922945988f1823444f8ab0ab1251103c94a5a8648a546c0534cc6888f2363b8b511c32427c474468549923ba662948d8868932826886890e11a14a688ad1525b46292113ea283a9532365aaae11f29425ea2a3a42cb089d32e3242b98711e25e8d90d222618445591d21a42b8612b4d11dc22896abe1d43689d12a15cc31360ee14c9f11123490852a462a2a484f90e57422234a821460ae46c9090d30c2cc9b08753c29496a226486190d29e2acb88c111a574c508d2a41646189f292504629631525a84f8b534d371230609662b45155f1851d426d5515e08a54949324c796b2ca4f45c45b53d2940f29e8af312304b297518a34ca49411851821c4a2abaac8ae91b0d33a44c5531594dc62a222aa4cc549491824dc578d327a6252111b10b51446cb311b55442d3118a236608909a6282216b48731865255347517)
(k 9 28 0x444af95714f50c9f8ae94b2cc7092f17d49c2ba9ba82156b68890a51c2aa855b4e2922c54514d28a9082accb4742b29b94f2962acb587313a2947485f54c24e5584fd1d0b1515590c330e57c4194a18a3989d03eaae868448ea1762948d0315452942953129a2b423d8f2861d4469b3156504295274dc918a285694a434a09662d22943c9d535a2d48e89d25a22c56852b0a70a3e28a4fc3c87725a274aa95721a294a90771361fc5d87509b4dc448489c201ca8aac87515931454da110e28a9398b16a2b4be9620ee2985a8be0bec7856ad61968888893a5843850d25616a4788334c45c1dcbb1664985051f15930c95a5e2d499a8e5ac46893133294585232764c4a6895afa1474bd210bb53c1c22d5472d627c4988d14a53ca69314fc2cc8f90e4f421d1d22223e51c5d8d346c5dd8b0c12362d4a793f17624c598832864c48e92331645848d411512acb69652665e48f88d9625645055511b29446cc911b444325690c32744cca924218656428c8b23e4cc5aa3a9383f89e9962ec32c9d0cb484625432aa30c648b989f19648cb314f47c2ad1d45caf047c3b1c25450d14a5349893d2fa485472d62e68b82accb62c47c47d4746caf17322e4582bd1f11c2bd4328a1212368b94321c0b621c8692347c5488b28623c530d636e9b83b86b55c43453d171925fc44890ac262ca195328a14c4595710e4dc9b07d29e57c6088915a50c830a1a6e574a784390623c4d93d0c251c9191123645cb0a7e344db)))))
(br 96
(br 107
(br 106
(k 8 27 0x15147c5749a88909ba4647cb196127a434a994324e9c84f8af29a1751724421a3144991f4e4aab1a5c43124d49129a49c9e8d226aba8c90e74642bc3aa425246491f12a5749f89f49c858be93623e4989d132594c8864ac22eeb897911f4341d48d127224524c505a9332f22a96b2c2594cca32049574c483908254cc194d2d66444493f2ca2fc9eaa215e27c8b91f33e644a686913a5e4588892ee6249165413317ebb9632364dc9388d18a244449516548c93f11b4f56903ea3e1396244e5332f29190b0bf46cb888d9860b16249a9711b64cd5d11b20e45828aa22ea64861927162b488593313e47ca396505a5a42d5390c90a20e438a6a8cada13229e519332d2135284518af22c154b30b48ba618b489f45c284be96a2364ecb11331b64d4499174851d)
(br 134
(k 8 26 0x13523a10b2453726227c859bf26e3245893155c5a9a70ae5dc3c8994cc4b45f0fa23a48c9891113726ca712125a4c45395b2e631898a362bc4cc648b29622349c94d0af4d48884f08346c9b9312baa385553730c30aab95b2e646cbfad624617370ce90499b6ba86da6256c8583ea363864886da3a26270c8d8bf19336cadb3e246222aa8a8a62c188e864a624b49c93552c2762fc2486305e34c4487b14cc488894e1362d46d87b2bc4c87d13b22ca391b65c2fc9dad6a785a9112720b55b59f2ea13eab864ad229a53d330a8aae5a51d09f12d4445f11d162255314fc4e43a5511862ccae8a716a4b4ba8b895129a5948e8912aa5e89911d2fc9b89aa7e266534748f22aa6486488b2542347489917c5443d85491a30caa9910e95d5631714841245a91d2c51f)
(k 9 24 0x28616d23aba93e56c58d3f09f5ac4f45f1463a422cad89b0d22c5211171ec53cc90961365f89f8afa1645d4b1332322fcdb0470db1acaf90b2aa30c6989747c36c2445a8694cc3d8c311652c8b84bab61463e8a792329c324bb93542c5dd1f04d93e52c6d92119228c618538ce25c2f91f17e9896922e30d1124e464548e724625a589210c30f2988550e91324e48caba22258c7397a121574888bd27abe88c917186a68518b11f41b69fa3e3285a88892d2164894d12730c4b53306da5abb88893529a8b89a93b48426c9f85f1f4216bb93529a8f84445faee14e9393327e53d550bf162142998b31464ec5394b0bd48422d1f09f30d3115d3704893223e29c468a925a6497d12117e7489aa7a12a534b119912114664853a626a4be84d27a3a42d4b14dc31454d6d4649d15e09e22e26c6496d2e212a5a97e2a42f4648d318a2c43a94e27a2c5690f617e5985f95125c1669f8fa29e4585749736c192a78db1325185a8bf17c124518459b62d2588a698a1228b84e4b12d449c969920bf53c56c8bb2e254c1b1a5785f9374846182644714d4dc858bf16b54c908d313917e62c1d8b32e655c98b2e3229393f47d1b)))
(br 87
(k 9 29 0xa692d27a474a39611231331974e51716a484cb10e22e27a4d491a9e11c61ad628e47c8314f4ac4ccba8a91362145a89329631447d4f41c3b43249691d134428a133262c9a91f10e938ac8999067389791f22e2149997622e1da2654f2565448f8e720e5f93f0990a9176a795b2d617e2a517055a9e9385996a25e518a6a3e17e6d8aaa424ac29a8f98615b47d4746c53d1f4e45989b20e70c8c94327e6c49591b2464cc39cb53826ac5352114f23250c488ed6341868f9172aaba8b1afe29eb489192b2da9e897b2a1592464d4b31761494d5070b326ca19471ce28e9591949c15c8f88317e36cad88fa321c42649b26a2321c48d89b2d249846c93092c68369762c4254c508729a20c5f8710d21646292231e2ec5f8991869984d9490bd50c9584da661669a8bf0a12b2a8a428e9aa0ae56c839791073b4a583ba9e1cc4187392f11b264749312fc41d3314e4b53b0a69490b352d1d2a228c4bc53a9e23a9591108fa9ea3853d2f26a96812a6da3e4ac888bf4e44cc9794f2729f82f4a718651ca695b1164b49c9514c417e25d3f4ec47c4eced1b61dc9195b17e4c4a39514850d)
(br 97
(k 8 31 0x2564ecb18cb1210912b62ecaa89b19b3b5371374cd591194ec9692b41c8594d10b17622c838cb0ca2ad170a15b42565093b2aa8e87693a14e2745596622e9885d43ba4e26e2d4651564d44588d4444dc4ea9626a20e7696d29a7493e20e1ac559ce13e39c9d89e22e26e4ac9d93e42c659311cc2b283917276a38558538ab4842ad172961768e88eaa639c9d8559171cc49d3110713545d3711713b49c8e9392966a8358a713a59865a164ad2f09094e41c5d53316a5246a92b25e0f224e538459569a8ae890a0e17824e53aba4ac978b51aabb8658a75544d54d0ab0e662d2d09aa0e15653a3a14e279390971072ac9786aa8e4e4a689aa2e3b49b89ba164389c94917a29c1dcd5166b685688b1569889b8bb11d30e5582e9353543549085f34c5357705d1a698822d3715a4c4958ab3b43b49a91a2b655c8ea1608b09a558d525632d271271555649d27d1f0b18b293d23a4ad2722e5395f46c4d50d)
(br 142
(k 8 33 0x2b61625f95113228c544bb1b64ac96843aa241c3194329ea98691a22a45889516a45caa87b17a24c46c6d8ea22c4c88393114345c9591f25a584d30838872fd3b10723e5084fafa28c658e614f11a24c518db1cc7d0a749c73824e8f94e41c8b8b51ce01aa3e2663aa5a1145955931a2141489904fa32598a88b212234842ad22d2468d3152c58c2a361221a48d9424c4628538bf1992149b0b526a41c544875f447cb48891364c4548995d425e4397516a4c5210a305e29c9097d1ce46c7d2ac2fc6282aaa24845d54325616a27c9a84848750c6d89909f2842c8ab18a29e4bc7d41c5a45092126628c9584f49c5448593528648c9d92b2fe57c27d271161f4b309aa321f51f068a3e2643485918a1f48b92216627c0ea2a89e2fc9983e9760ea1f873122314e704497e2a243a366a82648f97d2e2d895530e57c4498d2f66a4ab8a31b66242fd691515d45a8a92421f50d)
(k 9 31 0x9102ba9a94d47c4d92225ca7873a169b83b09223e55853a5e4f439d2b04f13747ca392f1da1f49e92d48c27c9d16546c909752aa13e1365345385f4dc978ab13f32c26cb327a1f46d86d93d31a27c9797d25c156ae9ce13e13f574768e926c8f87d09b25c738db25e55c9eb2a48427d7509b8e6aa8598a746c5d4589111da4e89ba6a8ba625846a8871371563a44688308703c8853b4548890ee234871629b9170a72acbb1375fc5193e0628ca18a5593b2c25549685512127445d352fe4f9a60919764f8c914632d310a31f44b8438908ab2eca9a5e12f13e839aa17645c6589d05e3a4a39330faaf83449d9535a48b87d1964c53f029c652aa32c9b1aa278c58d50a341d1f0a79767385589ba7e32c958a70fa1569797f23e4c4af89d2cc41c4b8508830fa48cab28626427895a160be599190b345c4d8a316132c1768392b18a50c4d8cb22ea7851a3e15634c344b31762c4a70a18838429da5d8772562cc8f9172daac8e725a6444d49d0ed28cb080d6629da7485da5e0372ac4299623e6a93e488324a71622cc4b52f2be4fd1b49c868162b28b126eb28ad1065ac318a923e1d4a70a70f22a49e92a21673841aea14e4995508a5c417cc92a215d594aa8c92340be0be9b93e24c649551062c4ed0a71da45c9d01b8ed26cab0ac94e9aa623445a8991aa21cbf)))))
(br 90
(br 150
(br 147
(k 8 25 0x2c2ba8a09614f441cb114a14e2ed5310713b282889951624d4e923a27a2ed3f12320e97888a8e2a685859943222678156a4aa6294e49393525e451a3e29e2226b9ce2925e4524bcb265b45d565147344524bb32217c5288fa6a4ecaa8c99074bc2864c8b2a323a4af94913a554951494f45d474ac227ad4a8a27241c598575072eca489a8e947c5d5191ce29e5284e5112c42bebaa162a65153b13b4f5370b0b064748f8cf28e5785785e96b2aa21c67ae642c4d89d106519452a6ba8d12760a335c8b0834f4c18e91232cc9792b05999eaf84392b30c29c48c8f2ec4f4ab0af0be21c9590b17647c5388f99e2cac182babe4ecd30d74dd1b)
(br 87
(k 8 29 0x8f97328257cad92b1322943889b111434444b134c919332863144f91f26a58446ccf132294d70453841c229c7689346c1f9a731661c529432be5846291e28e9086b8b127459870a5e1364cc9593b1264bcbf0d321c1ae888cf15a3844d9232564bc8f94727a9f8589651da484438bf25e2949e9962ee61834d472ac1d29a94127a594888cf1473142fc9d07e276618e12422b4e714f27635ca18c51624ac2ad1932a47c908a541c2364c8aaa924651d)
(br 159
(k 7 20 0x359ae4f8bf28a24c85835cbf29435ccb2961ae9d8e709d4ac39cab0d72a653c5d8ab26c35d4725e37e22c5149f11e51ca78ab11126c1f46d1262ec5092f11117e33d3b4354126a34cb29731ce27c4d92f1262cc458bb25647c5593d1c29188fa0e10e6a420e438d72766a54535a2eec185f9ce4bc60d4931252d1d)
(br 195
(k 9 27 0x23a19135cb113e2b4978bd0a9162398931664ac254254a330c27c1cca92942b44188e9468588e95632c2e24453b156524d113b3a41249b0d70734dc689831d22ac8f9c211d4644c9810fa6a45988e95224c658a18c53a4688539c21c27384394a2e2908861c219e8694227610e528e11365d89d94f23614e238872462ac48d610d741c47d3722c35a3e57c9794f20e0d64785304b18c538528629464184dcd715435c1d92228435d1d11d24c28cb316132c558b689a94f1d49d89ba0e216508cb12f20e47d1d15639848ca326c4ec5297611e26c8f8d11562cce11352464446192115f42c5d8e123a2ac839ce12123c619732361aea18b31964ac29d1f23a48c438afac211c55855a0e2769b91603859851a7651c30ccf10d39c4d8e10b119e3a45f852c5f949464708e946c27d5b11f32c4d86789f28c4dcb317528e4459314b196918a1b222da90827d23584d714b2368e86b93741c39cab0dc4dca19351da344528b31264ac438cb1762765f90b2be30c51ccf24626eb092f05e9ae48c398b317657c979c20bf4dca08c347c384739560992ad1d13741c4f)
(k 9 27 0xc304324614e8d8bf1861acd719624c2fc9b0bf19e30ca52ee15f1cd1d15613e4dd2f0c351c10d450419ae30c9b94725e9d86b89da8a2ad070bf18633c6b8be1c24ecd113b1ce5982ad0723e4745f9761ae53c9185f94e24c4dd072ee1263189b90e10e67867a8e3449d9a623a47c838c313613e7393d1d223e708358b999e27c2f90723e6b86790e45830ce10e62323a49a89915f384599ae17e57c738e14ec1cc738ab14e5551d07694530c8e8731962c42c8f2087264588e10e935c5094f0e11ec9f0e111e1c2399a21060be398e20a73442766892f15639c9c8c31cc434a113252835d1928a4d82947304935c8d91f1424dc15d471262b432d2f0b33844d9520e747439d07136136619391d228e7088596b23647c9b8a535c8b11d12335c558c511d0e65f89b98617a2a861a1617c35ca108894a688e917726c1a29b9c25184dca39ae474a78cb10747c5589314e23a688a793e28e6793b34c46da947d1d14248c7332e39c20c8e8ca1ce5195f28e14a658a28cb30c59830caf97e9b861a1a2ac28ea291b2160a94ec4598b15647ca7a6e29c9191e23a286398c31969786185299e2644987517c30c9b06994e7080cc549450f250c3a93708c8ba4448b1463a49091e4d48e8248bd0d322d1f1ce32626cbf08f152918708be26e598a291f41cd719713734c628a31261ae6792b16630c978ab10648cbb8bf27c3767c1cca388f25e4449195f04939c42c438d12be2ec28cbf11139c979210d726d3713b1862223a4588892e2504659ae1ae4da1a11e53cc58572565dc8891d1771ae56ca097328e21c21c748ca2fc9ca3e27c9188e9ce1ce978a2a761ceaf888ac222227ca795f1a21c27392f17e0ea5288b0e74ec76a6e18625e9a88594a50c698e906b9624da1acf85e4a588ea322c49e94713b3b474941292485450a54dc919110ea838738bb18a34c6189b2ac4f)))))
(br 144
(br 88
(k 8 23 0x574474769472ba6a971042123524a197135c8c84f8ba0f2d4849c8e8932d630c9d8ed0da254d8a929e8a5474bc93725e67421d3b1ae2746194709b3b424ca39a91da3683c94a5c4328955140be936a28a31e45781514a6045e8ed27a388aeada0d51e44acad87333c5f92f31622e8e96d07547c8688eb3a19e2fc739862bd5915923a3b48916d2325d58913b145474514d723262493952186136354790ba6b4c098912646c528514794349e8ac97a0f25796d01ca4e4bcb691f3b433c5f8af27a3889d86794530c9387695e448a283c94a5b4d715246539)
(k 9 27 0x1812249a93b23a2726a89382f4a99474e49998532a44861a6a17a4d44e8ab13e21c228790a12947109c9429d95d07b5142be448b099e474225172fa0e29b949139164939da11e2943510d19e49c2fd530a55145590a0ae2e823a578f25746188599e20c4795b26e13e8f93b0a30744b9aa19e9c8851aa27445a8a42c2e8752da34c5e844a3a52433c7908f1f4ae8419274ecd10d510a58519564748a91550be89b294868ad13a25442849d6d3b4294552ba26a4ec9c8fa14a3c89db020931e5950939aa2f4393a40e549232021a72aa8ed26a275590bd155294a9086ab215aa49794740a2564a515a26c295370856541444f9071647385faaa1128c8390ba1165551d2fa3554568415526cae9352922fc9d93d32a0e42f4a91121528eb421d48c8a135c112b689c98651c6b91d2964d44e8ab16d46c1ae8e9352f2b0823aac94a49c439a20b23b55d12723a9e85f8caa3aa48688d71861128e91b2fa5e4a48192ba2881c9392c24d438838947564d50ed0ed4f458d3508b942604d53a4564b195d0c235d1962411d2a6d494a50c289550a5564ce8d315a22e2e89b1551126184495e152434a19790bab086189b2ea214326aca3a5f4508350ba47cbd08d9522f4d70531ae23a959aa1aa474355353625d4aa85297e2c80e25e8a50895d4e297d06a1741e4d556599061ab2ae93d0a508951c979356241aa6b8a707123c1c4bf2fe2365790d2aa0d72f56d1555dc9791f126584294bc96b32a0e449a8a18617e9a8af1ae136a38a723e0e4918f21ae26c9a8a717426ab1a2e1161ae5e9521864eced0d728ce90a915310a354a546571))
(br 186
(br 112
(k 9 35 0x8e93516258c9c95725e49c9e9472f611e8384bd071ecc315b21c4985f1062b242cd508f8d651d6b0bd0ec9f830c6a95329e8b92f52c27c9f92317a0c49b056c7b1361fcc331425c41c9f13a2646292327e50ca78d522c464ad935286474418bd2662e69391f0ca1cca794720e2c4af0b3049cb34f48f95e8d84b9372b6518116839864fc5795617a5385385909d1e4d11521260fe5383a5072bc48cab1074e41fd370ab49c358a791915e49c359432fe15c8f12757c21c579552464dc4da7e11e2bc939591324751112729e26e4d93e0a1126458a291e2463d8af47c24c4d93d27e474438af2faad8538439274dd0b15b46cd30ad94f20e5749b8c510e918a706b18604330c3287329e27ccf9412921240f84f4dc5993f1592744c86195e1361ec999aa26a45a2e16693860d2742c5586a89947447455952738588c309c97a9e9490995845250b1173144dc2ea8211e5288ba6a0ea22e9a8ca24e4e50709ea2e9986196b46430d1f04c9861e4428e90c312c548a50924654511b27a585230bd2368e8618b327427a4dc9b2324e4319271062148f93508f29c2749a88f2bc2c88b08f2f45488893e698a38ae93d2822cc5ea4622c8588728a1744f4188f247c8e848c592928c8b894a14b1853515d26a0c49d354d7)
(br 107
(k 9 26 0x508d50b12da0554f41532a17ab887914927c5489eaaa1aa8c8870b14741423da6a9185f04484f10e1b43d93548c598790c2162248bd2c23a84748916d16d0548e89b95291a8208717d23a58a461d4510bb8b3474659a921a23ca993713a42c08c6b0f651c9914b1d2475451163328e9333024c9390be51cb08ccafa48c9b8752920232644f8e70f630d3517a23c2f47d11d284124551aa0f65245f47912758c8c88e8ea2849196214123a54ada2e89a9331351d25e5270a29416553d05f8d55153914517ec0893a0e20ebb8a2a1a1328c89e8a11522245f8a32661e48d8b12f28e822cd52aa3a48c90d14232e8eada332524398b6a7250c8c8a9143116a288d91e41c17e43a2e17e4d50b0cba165e8519664cc0ea9a8b32742fca3a1ab58574b10631d4a093510623a4c88e8d321c1623189923c3a49b97a1aa598368d52752312c2be9c997322604c497b28642cbc8b8a320b4b698507b35422d45022c89354a28a717e1d43590b4d40f6318f21d2aa89a93d236188aa8bf26a184a90e91324e85496252853d272aa23a9e9a93024cc1553718a2928688ea6a07d2c48f1816246042c55d46426450a7226a17a8d94a27a474aa97928223ca487d58511)
(br 147
(k 8 22 0x1561a64383d8ab27c508e711117c2c4cf09d13e39c5993228a2a4ed17a31419642c9591d2323b43194f09747c871a627cd5053a162cc4e8559ce3b4275110d354c9b1352224643f89714647c39cab0872cd37033ced12e2c45590e554418599aa344628bd26e26d1b08b14e1fc6293714634c42ce70a333c8f91e16234c67854a5e1f42c84d97a3442c49f22210e4a8a30b13a50704c8ac99e9a9551da1aa5191d0e72c4274e91594641a29ca7a19e32cd891d2f42f5112949c9195648892b3165941e5350d36544d47d0d529432c651354744a8c513d2ac3549a9ce13a448a391f14a8d8284d52b25e4b29112821948c9611322f28e88933c2cc6982f2f4af08f89933c355071115842324795e112308a2b52222be84b899274474a108f2ac28a479622e626c47c6b54c11e5151f46c0d6b9a2e2567389589f4dcc3)
(k 9 29 0x9e89e99e26a17a6aa2e0aa95867a3e07f4e43a4264634d54513d22248c9b0bf2a44ad0b1330d15157713727a34ca4a3626a14f4d45151f25646c9193326e28c588bf1a21d49e94a575190a35044d447c9191b17e2922ad3d1d25fc4f51928a2a48595353c68ada19625d352ba5f42e8a52aa8b844a3213a2f49908934c2c48b039a6a2c47911726a9c845cbf26a4381188c9351e49f0a5a6a5788b96351c28a8fa560b1216ac96317e5845988f2964e4cf0b114a1d45e9891da5750706590b4d423d59136554b097d09b27c5894719e28a838449da4ad2f11727214a4d5194f44ac9b917139554a1044a3e26eb18a299e4cd0d03fa6e5149e94120e7389c9332564349e90744417e979372222228b92b46cc307390d112438892965b4cc9410ca1cccf21658428c538cb344584bf22e10d64d455648893d0c221a186354a08ad10e448b32f2c48a188913619e5090754c19eac9a614208556489222584598bd27ad4825cbf46c30c739561aa46c658ab28a50425cbf23e34c8b9072c415e4b830d6345c7392b08309e4d857a861864f8bc9174bc1166199e17e136618af06d32c8708b97e47cd308590e294579664c82f2838e607d22c43a3e28c9783315645c50ce716646c1ccbf1235542fd89142434a90438a50ea2cd350cf12e4c8af1aa2c468883b2623e64c598af156654b594130e57cbba562ae91865a661aa64ca28a90756a4bf4651d))))
(br 156
(br 112
(k 8 23 0x54c8c95f1665049a93b13d48c45d4727e1aa259332562ac4f4578698d55645988f9d24dc91a4e22e49d2f11f09f2ccc312728c1a69b8539564d461a221a647c7306191e4bc95869a4e48c498a715613e8f94b27e13e888a316323e2945493f14624c558851061fc3093514e5e8748ab14608cc50ab2bc68a0e29e27c499232f62c6a989192f26cb593b30e56c998d595e28c4593512349c48d2b0b31868889395673845c97a7a8d88d9332d62cc918af13313d45c578b109eb1e8dafa4fc5ac999175b452c4dc6a9495f55512728c292d096d1628c85183d97a464e297d5741462bd475944f86153d2949d858a8213e24651a6a5e8af1465dca993b38a504b285ea8e12aaa8ae9a62be6189f0a92949a86508f41c999453a42f42f55318627d1113547cd7)
(k 9 25 0x294b29372fa28a8d851cd553c605a11d22c42949b90726a25841c5fa6a5751927a26c34ca28bd0bf594ae9350cb7044fa2e10e45ca291950415e8f8a2a2eac89a8b328e55c5d9591564dc2bd0d28c4ec9a9372b245d5311729e3145e9892824ec29ccf14654c999072ba51ce714720e918a791b22e4d49e8ab2ba5949b95344445c529352664bcab9472b628a8f97d09541c33ca111722c22ce711f5b434d2b11f2bc51d0d1474ec5651116d26e464b59591da4d4ad8cb09947c678a3a1a4ec9e91158c61c67a3661822c9f2c610ed5853ca734c658b30a526e8f92f19e1da6a4b6a0e919531a65aca388394a162a18b30b2a0e8c9590ed4447391711132c2ed1f23c4dc2ed1724647c65a7e18657848876a0e1a653853a7a27a57843a6a27a978a312b39cab0739231da5551714a344448c31892cc9593716533c8f874a6a2da48c9b8791f4554a30e756433d4513d464d50bb14a51462ccf0cf47c889652564dd1b49c5f49d8a388da962fc748a35045f53d2661225e981063cb1594524a19572be45d7d27e574b08e713e4cd6d05d47c4f427a2bc6589f2c24887d594c08e7282918c094155429e9e8bf302555110bd14f24e48c58845a8a4793315e47c5f4a79772765e4a2a362aa8889dada528a989396d232574af92311b5953d302c484c8732da61c998af27e2849d92324e28d3503f91b1669e8e91462fca08612a633cad97b28652c54d370bd28a8c93b0cb14221d352662c62fc748b109f57429479193464575771194ed2315b17e32d1f3544d451854afa28e4d93718a444af953434d7))
(br 87
(k 0 0 0x0)
(br 162
(br 69
(k 8 28 0x7919e2eab24888e9aa26c6b8a989aab247ce107112420e8c89aa3a46cc193722e47c99053ab244847ccf3b40ba47c651aa2745588f2821244b95d1a212c768b99ce938a188c9660c357d170fe29c4754f11d2868382e89923c0e745c995542148c96b276584938e105d524d74f4464a58d50932962b44d8e72644ec9394f23a7088c94b3448daf21aa09b1e47381f9222e8491122b2768991960ba5284492629cb104d8992c43894109251c0dc8510e162258930bb3b4475610d7384569522b2464604499321521888ca8e434a084c9611762b5350e71c4248d1093232124b10f2224955cc4d9832164acb589d2b225cb194b2864ecab84b27e4dc5acd71aa20e9e8b30a546c47c5d94e13e628af99614a8689313739ce9)
(k 9 29 0x45cd51521e46788f09d49c5588ea365dc5395511739c2fc8d8c34344f42fd1d35c29c9a91f34c4bc2651f14e32c73a560e74d4a78a925e2b2b591b28e11e7085f9da28e8f8549d217e3a46113335d411472562fc49d1b0d75ac9a9592c629c51d1f0a72ad1904d5490315c45952b12a51c52d4111734d9901d156bc9370ed0ad4750b09927414e8ea36256588978c1a3a34d2702e91b1a66b92b28e2b4738a720e49c4e9633629e84785e51d24ebf93314e384a393713a1aa859415644aca089ea364d4b19073a57d0d313a30c839630aa4bc8d9bf0e622e41c49d2f17e565410873542faa09ae19e4bcb0871152564b193f1d29a89aa3e1ae8684fc2317e42c9934ca0869ac246cb196241cb193f26a5045f9615e41ece70b135446c610b22d68c83f0bf2a438815062214448d14743068e843a4e4bc49ce926a4349e961117564599da1a23e8a0907127474ab91b38409921cac8721a63845d8e917e39c4b0390966a89a835ab28e8258e2039224275351c212ecc91b30c2ec258b117e13e23c5f84f162618259aa3c821cbf04292e739360895048c88723e1ecbe89f3222fc8e9ae0871563689f1663e84a99117746c5588f07e1646b84c95a2a430ce90e91ec3e8d507b2c4384a71741ac7084f98618620cbf27a18c30d5d0e929c599dac989226a2fc4d8ab25e29246cc314e39c5250713e2d63a4a7907504498cf0bb292604658ab1268f85f9da4ac5acb094723623e9a92f49c20e1c28da8252c688795e42829388b9865244d93d6a4296c091f1d252826a65a2e4bc9589b14a4f4a18d311f3b4678d11c25f46aab217e26a6b96323e41c5d8a719e2ac4984c8910b3164a513e13a68999136254564e10499c269852a4e8c85e4a51613b45f91b4345f04dd5934c34cbf10b2f29f85fa0e1195653d13535c575490d317ea58bca5e29623a4d4aca324bca38d758c4bca49794341a6939d20cf27e2fcd746d3b))
(k 9 30 0x2324f8cf1aa584ad8cb2da3b4958b09d223c998a32aa22e9e91127646cc31ce4fc5394f0c341c13a508d113e4c8ad316444be94927a33c688ac9353547915646cb08ac8fa142188a48aca7a589550995042c5b10d51842846a8ac9621aa3c8ed13274812c2c4ed3221f4e92c25e4689192b2b684c9071ce29c7688c93e3441e45917a0d635453831183524b10ed254265610b15e42c51113d09f4d4e92452711752c08f932125372665dc398e91625b44d561276354c31da4ac4991124646c9f94f2fc5644ad3b4342462f448d112761aa93a7a0b4d49790488e90542583914254c88a6a1224d56d0bf47c1d47d1110488ea9a87d2da8c82468da7a2926a9910961c43e96d2f23a44e9712fa5889f86a9d28685b44ca924644287126a1842c813a4c96618c93893a7a5b4be93b13b164a388b12a4883e8b5935132259112fa1622a9d2a09ae24e246584bea9254c51959216123146a4a226649985589f9ce9586b89f15939c9d13f2b241c769872aa28c4e94b4dc1328ba6a26a49d7909ba6a22c49d070b15042cd5b1361ce35c4195b28627c4da1617d45d4927624c88888a562225d8889564cce913f1ce27c6b93b25627e565272f22144d51111754c49c9ba1624e478f20ac8994dcd304ea6649cc31172ec264b30a789f09283956116b083c9628c82469e9370bd3228c93b35ca088c9661e4af92b46ce1)))))))
(br 105
(br 144
(k 9 37 0x12713a3a51724620e9b8a121651c21ccf23e5c4a684ea6a2fc3545d86310e2ac9b89f1362fc1426aa4e144838b12da13aa28388b12240fa588d51741a92544f9da1c45096d16256858a2e618136588f233cac8769425d41e5354c42842849d5541da2241e4b130c4384497e104b687d1362ac30cd51d42c44d8752d22b4a48951353a4aa8a10793548d0c30e61948688f0a29864e8cb17e554d10ed13549c5789399e9d8b89ae2f4579569a96b0d656c2c8632564ec5387f0d51e4b684b1161745697d2e23b4c313a1da2343297632c30cbf1891c4354510ad08b1545091213b2bc5da9a0d22349aa6224e4d86189b2f449c3e9a217a6b8c21691e4184a125619e9389f2b632c15a5897e1266b83c8d51645ea3a02910d284be95d135555590691e42285e8aa069564659b1042434ceb52092c287d11a5844d43a93a1125688ea9217a32853a321c4a28d51190a2ab2464d697117aba86908ca2e2fc6791f35426c5d0c32b44f4868d56242eca10d518612ac2ad211a0aa7691223a354752c44dc6251f22e49c8e8bd2aa6889a8ae935354569552da24ca29310952345f8d73a46d0a70cb2bcad88f20e22e5f93b28e24e9b850a3e20e51ca292711623ccf0452f42fcd7155344a9)
(br 162
(k 9 30 0x30c6a88527646c44a7247ca590d27a36c988e911e1b44994126a25c26c538b11b64a8428c317e4eca882c4689812a2b299509256447a324fc9590b23e4d41e9410da4c84ecc547414e588732a24ec2f8932fe57c4f8d517667c9f88912e1b4e109b2ac0ba5893b24e4dca38e929a176214ed0b110a4c9351c29684d4478bb4b48b8539c256836cad1d2504348932b252c438429322544d841cac8c310ea88e921a1a44a88f2fc17ea89aa116345170bb5f42fc11a7095a2f841cbf33c235311434ec45c6792720e1c4479351d25346a83b9322543d98a26249c354991c24742fd17296464314730bf434658ab27c21a538539160968389708b33c0ae67afa19449c9ba7623a47c839a913624c9897e5892213e29a0e4910b14b44354109626c2f95109222c369710912767091d0914d4429ae23e2fc2fc3e88712c10730d3517e1e45687092e4f458a2e26c0da259ae0c347ced0bf3a435c931b603e2366ba7618616276a6214320eac98318a2b4a791f1592c427ce928e4642c4d70a723c4aa4e4e84f8cb1a22ec1628e99e4d435d4b0cf22e6d84f9d2139124bf14d23c45c9383e8a72c53104f99623c5d9c224e35d3b06d94711e33d9318a2fc3993512a35d1f06283f26e5395f13226e4f89327651c4d9171a232c478114b1384264d71561624b8ad22ca9)
(br 72
(k 9 24 0x8391f2f227c6a8bf1b64ec868aca621631c29aa3235ca49121aa9e88d1da1aa9a93123a4441a9790ca10a4751918a0ba3c8479350bf3544d4db10e4f46c4a71a21d427c6d98a26a2bc9d0db2ac990850d74342c949222474989950ca3148cad229e474a988ea3e35c47d0d15617e4c4679b6bdaa20618af4d44e891a7a2fc9d89ea36a88a4b025a42750d0854c46b9173a45889d84593b194a38bd18a3b4a0952093a6a4647485fa62ae861a0e5942ed1d12e35c5784f98a11e6790d27a2f49508e8bf2546885d99e26e838c309529c1b82c46512a4fc2c90d0653442ac851372f44449189335c2766b8330a733c35d1f2a5651111c230c1a94d14e1547685892a748274bf14b30c434af20e47447cab19e9a836cbd11b1866789d1a241c65a8e322236464ca89d19e9e96126e2a630ce923a4449aa4e2964d4a688b2d227ec88c329260c53caf14f33c4a94713547c48c2c51f3a44dd0711149c47c47ca719e7689b84c97e6d839a3a62a5a18a2ba54d653025f4a6870a7a53c54d3505e9ae428d519e2c22148d8712fa53445c429aa578b292b4ec176768bd4c40cf574ed1174f42e91126a938a78d72228688f9111114dc4794f17a4fc559350af41c4d48c9275844d50d1a296851d1f0e6127262b2a364ec46d5320e0af2542e86523c3854d09545c575110a118a1c29690a2965356d09ba3614e8f9173b42ba29d651a2162214689914b4ab1652be17a7094d2fa3453d0c558433c32d2735435c6aa1ab48a791715e51c53cab25648c53cd51311c28f88fa1abd87082b25eaba629790ba3b42c49891b15e3849d9d519e28454a9a2a64c493858a363846054d15e2a4b093b59426e6282e92ada849c42aca4384445498ab686d8478a70ca5d8a92ac15e8f88726e2fcd512714345d3d065a0e2f45f9a22763550d63539)
(k 9 32 0x11b29c8f8b0a0e49ca09370ed18aa4a5a3022a854a1a05798a369d25349e995095292aa917634bc999018a4745e8994b44b56527a554a091908ac68da45c9fb625643a9351aa5749c846c8386ba6e2a64dd4b13933c9d91d2c649c49c5e8cb17e23a6788726e3442ad0721a968628bd45d8d12d24e6649c896a6e152868c512d3a4ca825a1c89926e1a4a689697a25a2db1a665756c433cb69aa2620fe628871aa2b46893b24eae90a1e45547694d23e4346d93109933e0fe6b8791352567084c84a9c235d0730e1ae9f83c8b14c55d0974ec579270b224e0da7086295e1626b93b3a4354890994b4384a92741b891845c5faba988c31354642483f9171aa57c6198f17e9c88ca164ec9582bd391ae54c3c95d0ab1c29aa3e0d709e44461888a0e36a5a1c235c918a097e52cb58ed2ba3444d8c32624ed0d11f06d2ad1d08ea0e0bf124d70b129c4b853a8e45c5d57d0664ec4354b2a453c8391d33d7b08b0bb2846187092a2ac4484291a27a214a72821aa3090d0690c25e8434bd26230c4ecb114e7685f8b29624743b5310b21c42f4610b135c474589421da438b6a7a44447c9f93720e21cdb0458da35ce106590a74a5a17a2fd950508e92155107094220ecd91d23625c438af332434b088b9aa35c2848d0892fc6588eaa2aa8838588c329c4b95115a6886d86184d916588589d25448e98a162254a08ed04a3444dcbb1d255432c3b4bb17a0944990a0873b49b9311ae5f82bc8e853a3e50c9b89b20e17a8c85fa762482536c30276843a3a4dc8689b2fa34410a769c210a4345f8b12321a88b8ca14eb68308a74c43b48baaa19e508d71b416d3848e93b23249c8505a4c4474650cf13f4745e85b1c216293a5a23a4dc5f8bd1daaa8b2afa3324745798b05a5f48d84a2284b4491162bc6886e0b123a4348f91612c6787b15624c368348bf3b4c52a569))))
(br 93
(br 144
(k 9 27 0xf25886519219e4590e2a455868a3e0f221c5711f4dc1e48f053a4e23c73a761aa3a45e88954439c3114243498822c839aa4dc0fa939ce1164781e4d50ae27c951371929890d06a8f25f8469424d812a22c6592f13e1e48749c448a117c25ca749c6d8930ee3548c85f0b648c5595f08741c5995b12f2fc9b8e727647c4f93a0a726e4da3605e8ca458459aa2ac198a10e717c0752f21a2fc22e979da23a8d8938e733c3b53b0a291217a8d8c92764348e86529c0fa6a8ed2624e4a693714247447d0d15a2a53329441c5ad451da4c48f88f13a22d2d09d1274cc4288b0cb35450d172e624e7694d25a2fcad91d0e74344347691725a33c738854c445cab11746c8f95e08ca6e4d445a2e39c8688b93e1ceb982c246d3757c8e90d0da6ac47b3e0da5149a847a2e2751f0c911617cd50a50895645e88b2ba4f4ad91923e4ccb593506e0a747d5715927c2be978a12924f4589372ae58d2705f23e6491d25a83817c8dabe4ccad90d1ce1da4793b2bc43449c8f33cc3)
(br 150
(k 9 26 0x4a8ed2f624e08929ca51d22c49e88d8a53b54505b1362a4d10588f246c514a947432c6d8d109e4fcc38b12ba1cea08ed0fa70841d2f11e0dcad89ba4e0f28f84e93e33cc307714e39c5150709d30c4eca90672fc1f42d89e23c4749b4cc16c8689d13630c679420c53a52753ca092f274918cf41c5988393629eb689794e47c26c1e4e94c43245290a1361b856d3b2a429ca10ab47423c5cd2f18a5fc8d8ab2b627ce10a52fc279462462fc988e715a2acaf0e929a4d443895126344568a51b64743a4b107933c08a5891d2a48b029c6594527e47d271072c4870a2a3a6785491e146254e912739c5e8c50a117a39c9b0e94c426c5589e14e4ed3d0c926e23e8691d23642c4d883a222c46798618627c3289b18a32c9e8a111e7088c8e111e4dcdb09b06617cbf0a791f46c2b5072f620e6183252329c3149d16123a61c8faaa1da5f883a6a246998538e14343249a93339caf1b441c4391927608cb6e22c651d24f468885956a28bd1da2768892314f0574c5370ab5844dc27a3614a4d50d0a51a23b4509352864fc7393133c478629361b61d28688f2c2274a298327e2c48d8a327a70828a978bd47c4d91922246c478b1b064ec5893d13533c7398620e30c4357326221ac5891a3e4643151b11b4746795e074a6e839312925049e888ac23068c9531454bc7390b23a48c4f4538508bd23cab0a31a24e852a3e1865785292326e30c8f8b12762ad1b49c91)
(br 156
(k 9 29 0x33d1b294a08a28b1a5e10e58a4e2625146d14220e9d84583294e7086286d4fc2aa76883961634af0af28a14e70a6a14a2bd0d12712a29c9b9311371aaac81d9422348885098a0892f5650a11d23e88d852a9a5486a88395e768448a154cae8539572a64dc4d8e722286845ca529a31422ca95142fc86a761432bc9d937246464939512225648707d14e6889189b126294a99192a24fc5591110e28a8f8a29ce354578e92367090a30c30cdb18a1f46193d27632ca994330e5cca70c339c27c93a3e2fc6788b8a921c2c449d4523e83822cb14641869ba222224a8af1171175a448ca717e2c51b0a2952b09350628588ca2fc2d93b51419455196214519332944d4628ed1366b4be9532624ec88a1a16653c8f8ed22e23c4d86d29243447d1b0e75743a4c518615e45c8d8cf25450d3b1172fc17e5291a344d51e420e45c588aca4647c8c88f9c21dac1883a5e344384db17e9b82fd5d46c39ca68bf53c2fd6d1534ec54c538cf1ce2fd851172bc48c8bac212a30c7095319e29c508854f4594468ae90727a938e12ac2fcd282a92a1847694316633c548cb14d3142542d0ab2f4a509ba0e13722d172664c46792f08d47c2cc5712746c5f88f88f0b624e9b8bf27655c7386617e254688ed17c22c5051b2ad4516329e18a39c539171175f4b09231945f8cf27e2bc2a9534d42a20fa2f93e3447693d13624e478bf28a5f44585783b986678e709b22e2fd232766a85f88f8c54dcab8e743491)
(br 162
(k 9 27 0xd22d24d54d05d1da224588e1136345590d1112b094933a14d1e4448bf1434748f95ab98cf13e39c858bf2662c42fc330be4ec2fd3722e5f42fd6911e24e384ac91d1a29e84f9791642c5413544f4384ad1a22c45f9514645645388f25e1fcb18db12e1168b89f1ce27e5f95608f33c5f8a71da2be528d50a516429d1918a3444dce146c29ea88a8a5e17c9988f27613e49c4793b2669b90b2d25f4738b2a622c45f9d2116574a78a728234429cbf1ce5850d13b0c9294708e720e14a2fd1911935429453a7a2b23a45f90d2627685689114a8b8528c52323851d02c94a2243f8e90ab384648cf13e314689b60d539c9e8bf19e2b4688db1265345591d1224a90a25e27e25ea6b2619eb19910e136c27d9d14e20e4bc739192c6122678a75cc1248504958436c7695a23a2449991f1361e4bf08ea5e9d89d9d212226c9391f14a3851b15f1d220e9b8a715639c8b2a45844d4224a51923843851709122c1a445093a0e688ed5642444f8c53063b464af22a42a47088739c4646589f192588ac8ed23c50c839b626a47c4f8649864a88ba6219245c8c94e11e4fc9892f22e2953d14119242c738931b632c9889894e7486491746c29c8d9171da4ecbf0c326615c9d89b2620db47ca74349d)
(k 9 29 0x6a82aa1a21a448aa6aa3a4dc7094d07a246c695d0d11641e4c50d1214a793b5644d4344d515a5852703ca3ab48355594f449c8f01aa6a18a6aa921c25a51b0a19aa47c2ad652fa3b4ae9530529569ab1221a1e4d693d23a10aa49354444d427c4d55917e6a8ab2fa584a9870aba2b2634368851742b8939da26a858a11274444f48f11146c23e52a1a7488689ba6a4745e88d15a98827cbd15e354738bf107474148392222cc354ad2f24d54108d94a3146886546419d354a19551a23849893d1d22c52712713e4fc839ce1b68b90d0a746c31519050a0e4dc2f98629e23461a3e2762346497e04fa1a39c43a9a41c6a95502951f56409f1e435a3e7093709f15e6d86ab122cc5390b21a39c24cbf0ed1653511a24e234a18bf216344b68852ba434624e12aa114498ed2f2a086aa360f24d51111f18d2665852730a29455c8f8a3097aae9185797e15e41c9db6220ebd90b4d45351b12324e889921aa50c2855926246c88a7a22223ea6a322e227acc86d13d236ae873a162fc868aea3e14a9888895d314e95449d08710d4c4538d11da4ec33d271ce41c8b8a08bf1ce57c559172b61b68f90724e3469da3a464a9)))))
(br 87
(br 144
(k 9 31 0x9a8ed1362241b4c92c255864a6a6586511e3b474883ab62b69894325617d0c2658a31125291f12a26c9d0529610ca22c412a44ac9a931286738a1a761865e89e8658ed1124f44793a6144d9552be6d8b0a3a1ce5dc3d9790ca22c4a91d13e2f4d70bd192588528a92cc2be8f89b25656c9e8b31523a4988d72aa29c9d97e0a507b1862b45489b1ce64861ac24e8571122843484c4c91b62247527a2c69686196213e6b8551271944a89a97e22c7691d1e4678549511512fc9692b18657c76845a3e4f4678afa8e4649da360ed2f4648cf2b24ec3b51d24e4cc4e8cb21450c9892b2c25cc618a597e1da9d88b2b614e554a90a95e45555105728e2e67394357c54446a3e6145849d94d30a26c959512b651d331231474ccd743445c6493b13541c9591f16661cbc88b2d632c678b196b2565092f04d4e91928f852a5e41c9992b32a6185086193a5545e8b128626c42ab225e4ec6ba1a25e26a8f8b113645c869da1164cc83a7a04f0659923d89a9d2aa8ab2564ec274caa7a196768bd16214267a4e19e30c30c791362f4368bf474d5)
(br 150
(k 9 28 0x29c88a9e18ab489db3e5cd6137e60c2ac584e111e978629ce56c61861a3e33ca389d94f14f19e67d231ae47d0710724e50ca391f4643151d12714d47c47d472462ac30d2f12723c418a793b17348c6194e0cf49c6312b1c42eea39c226c14d2c4c523e3844c8e92822ccd714b36c20c508891321f4568a53245a41b4c52aa3245589914a5484a8db09533c6192f33e4ac4d8489660da5397a19230c9d05e8c553c5588725e654bc8ed30624caf86b99e4ac24e3696630c17a36a3e0dc3146184a97a5e4448e913223aa492233252b1a0a54bc4391922257c5b5412fd1b0294cf18a53d23106122a38a50a529ccd8450bd47420d1f0a95043a452ad26b86dabe0a533d2f0774ac57c8f92f2cc55a361b64bc5988723c838e70cba362449d8a723a56c178632fc2549d13132c8505712360c538bba3256c8e8cf28e47c73af60c32742a86ba7e0a4958e114e23c569310bf4bca391f1ce47533053a9e0a736c5e88b2362a42ac9b26652d472b64ac628a394b2e62943b941382604cb2220cb266709c11523148895b2569188f8ce20c47cb314f19222428cb117a2a44c8a533c14e97a7605489b4bca71654ecb89112825f8598cb4fc1b41e4a34c451c192538648a55a448cbd53cca8b30e126aa08888c917ebf95b0bd1f451c9906d256264b499e2b6619ce0c928c4589914a27cbb9952f257c659691222969984292a2cc5a4bd19e29e9f84fc9b2fc26a5f8b32d2654678cb50448c51a3e17a2742749b26a2445a4bf19633cdb09f2822745e888845214b28953a45859135d0d)
(br 156
(k 9 25 0x1fc652f45f98d0bd434a093b26649cb08329c2236768b314207692a5057514a6788699617a4c9172d229449861232384149aa1545387093d2224ec93865ad2768bd264448a9352614959072325b48893d1423684f59951c988554bd27a3b49888915622e5f8a51428d80996a4988ab4f4bd0e20fa4485e94a28c2aca918a285a70c5169354768890e62a4cf0d52aa32c9890717e46488a6611f36c4a8a919e28c9992b14a1ae5f8149ce2cc33d3b19631435d112628690a0131fc999471c29a8c30614d55541aab28e1254295112b22c4284998629d229e708cb162a68302b49b126230cbda9a4454904a8cf354a48c53b4554a90ac8ed0aaaa9311122c4708a122233c2fd3d1b43144f4d55845a4988b3045a9a629111694ac998989968683b8c321a1aa9d9270d52cc434bf1123843546f4e90e6194c511f2a41f86ab629a8f229e41c3b4cb30a39c45cbf1651523684a8a52625342f4851422a449ced46c1d44a8bf1942fc5502a86d714c292b2ca3a45f8653143b56106d2c22fc5e91f4d41b547c6d97d07d46c45a9a49c48d3d1da26a3692b08b19636d1708f996438919ce0a34d4bf11f2562fcc335446cbe8c2a9a5985f8bd11b35c5355915929c4bced28211f35cd515b196444be9852761966b8e716d4c499a8e2a258cc89612865649d8a70a74ad3543491)
(k 9 23 0x678d723e32c282a38499168691717e0d746cdb10d22e6489894a0bf4755509311d36c6494e21a23a8d9da23a5552709717e9d8768d71ce2cc6592723c4751929e5f95f1b651c9793127e0a72fd1f23614e1b4d722227c29cc50c52cc47cc324e0da4386492f0bf47c5051b2562b6618631ce41c4351112f3b44ad270fa14e30cc513e2cca31611353548692327e49ccb073a4e48c5f9411d24343551f07927c47cdb10d4c5330991928c8ed2b64aca193123e15435d4d2f41e4cf0ab1942f4ad11b4742f5351962b25089aac21d26283853513226a8889a94a5b4448e90a54648f91b27411a8d93313223d49111079564274990612f4a485e912266748ed0bf34a31488986868868db1d2196186d89271269a8b2b120daac8999da116a6874a7a26a4ec9e8c323a5357b0bf46c2fca310d0794d4c50a68f26c4bc98910e6789a90d23a5e85e85e97e24c148cb19e21c508ad18a3b45283113a5358d11d5a4d524551))))
(br 81
(br 150
(k 9 28 0x435470c54dc26a6ba9e54c9788da3a2ac0da64a621ae23ce1061aa223a5f91f0e71d4748858be27c6792f0d1224910bba3e21aa3829d1d53ccb8548509624f45f9772324741eca3aa62745056118639c599ae10e4ed0b0459ae24461a6e01f35c8f8610e71f44890b26e9881ce479312762642f93313e9b813cd753c959c218629e5f8324d71222785f2ee4bc509360a910d2c4d726e4ec2a4a51ce6241166b9374d4295190a394a85886a5e21cb082fd3b30c4dc23d4f38453d1d0e73365cc2fd3754c2fc548872ee3842f48f25e4d85f9561bb3e276186e791d2a233c4d8d741cbf2224ac4bd0d2465b48d8b312615c419310fa51c27ca3a3e33c13e52a9e276838db0c321c2fcab2c220e20eb08a72a642c8ca3a2624d8648c313216d2625dd4733ca598b15b2e64ed3716613aa089f2a62765f8679ce474444cb8389325349a88714a4747389f1d21325f85f93a13aa993753c3249b88f5844990735c07523c8d98648c4c93510a32424d4f14a2b4548ab25e2f45992b1a270b0e14a17e0c65886299e22c264a90be24c2c4a503b962479ae11f4dcdb0b121c4c49f0bf0bf4dc4f88f19e7382b91f2cc246cb8b323629c8f9192c25e898a8e34414e9d97335e26c95987316584a496d11935cc30c31ae838618e72ac4352f0d717e2968391f1668e8a386ba9e708ce16221623cc313e2cc958b98d733c30e13ab99ae4d44f98b26e3a4c197b256a78282b9a3666c4d98b2f65dcc194748c53ce71234bc4dd070e72ad27)
(br 144
(k 8 27 0x5ccb317e2a64349b94e4cc4f8938a53b44c5470ed56c26276a3e1f4558db0bf41c2ee49c588a919e6488e8b129cd709d0ed0729a91b0e706d1ce25d372fc368570ba46ca710e284a3897a0e35c9391f32426a4e91a5344d51d0972f43b48f0319125288f89d22c3b4cf09593a0e45e8ad14a4743e8e91426a88389d08935c3548b11923c4ed2f2365349889a9494744ec478953a46106d2c41591ccae91f236648ed24e0ea6a86899e2b2478768d52843241c5590c94c44693a19222cb10631ae22c939071ce1ce6794a3c84e84e94a0e45e8d527cc3)
(br 156
(k 8 25 0x2c4c52622354d26a3b44d8b3312504428e72a46a85285499e5e87395613210a8d8750e64cc3885f1125747495928229cbf0a90a935c6d0a51122a85295312746cb090d26e2ac8f86d14e68846ccf21c36c8c8c52b64ac438d524e35c5889f166708c302ac6a8a71b64d46baa28f8b12765845997d0d10b3544558b126a2fc62a4617e4bd3d16129a5f51911954c17e3155129e2cc5888397a33d1104f11e4c4918c193e24c5991f19e3548b0c32a24450d04c9623b452cc326e434548ab1a22f4594bf0c51654dca70c321c2fcb30bf24e29d850c319e9d8e146c9115d21a0629623e9ae5443084ad3b14d47c979661592c4a70629ae548bea661ae5f893a6a24e8885f9da0a72c4888ed26c2ca6b88da6227cb090d10e144888d50c5564db04d966688464c514a13e599c21ae46c4dd271c23b49592f028a9a8f851d1f4c426e8fab21620fe52a220bf3553530c79)
(k 9 30 0x1651d21a2cca39371361d48c85f95641c2cd270b33849884c9ae23222d690d51a223c989111c21546b88b1e45946a93520e26c478552d23446104ca3a2cd4914217e5688e91f1ae448e908f36c33c598d51f4768a709f08d2164dcbf0bf46c7092713651c4389e9ae0ea5383595639c23e5593741c2f467a2226e22427a1a1072948f8d523c594ae9951ae4f51930c41c4d48e9072fcb59471b633c41d4f0bf3544d4d716b13730c6ba922b22ba4c94d14d35c791d24c4474539c2076354978cf1ae9388887923cc50a59861ae258ed222354419231561752326b9923449e88f0c911e738539660fea78e909b0c32447493121a46c4d51f1a223e76831a3244448ce72fc32447c4ed071ae46c888e709f46451d4b30c3254f09913e4bc7706aa3268830c9f2ac47c7396620e2663453b048a6a6b91b1594640ee6b8992b2a086b936186988aca223b4bf544264574c92824f4888d115d41cdb0c92c49d05994e236b88e10989ae64845a9a23a76870a8214a5e8ab11d41c474e713b2fc49cd113b26e2acb092714e4cc5f8bd464a9))))
(br 150
(k 9 27 0x1ae2fc3d8ab11e1c4448bd0da1a4b489b94e17a9084794512c36c9b10d2362ad2306da3a998d10951ae3a443a4e13614e6ba8e23a76864a622ca2664f8b33844fc4fcdb28e3b45983f0db07c4c8a2b2229c8503399616c39cab06a5549a8850fa2cc29c27c8f2363144d8ab36c4bc870b325421c598a725e678738cf20e4742c4d719610e538659c23b52708f15626c629d212a1568e8c91da594429371a229c6297e14538464a622663b5210cb26249ca3851c8335c2fca71b61ae7085990d29e4cc3188339c33c5f94f26a4dc5997146417ea28e116236c9795614a4f86b91b48c262528ed48439c9791b1ae8e866c982f4a706733c4dc9f1262244d88f13a434568ab19641ca10678344a527e5f90b10729c7331251c568bd192236498679071f4294b30e726e46c598c919e98827cc519e4dc4fcb335c1da398c39ae9084c48e9452fc908e90f64bc498db28635c5dd6108f4dca389fa0e0d74cc9b8a527c5b12f1663a52712f11e11e6b91b38423a8c92b1c23249390d31226e978e91b614f35d1b13f4c435d7b26619ea38ce9d833c41ca52c432851ccf13e39c5a5310ed49c4a98a145294d704798a27cab0db2b416c248871c214e8f8ab1366486b8cb21a2ac9b8a524e27c739071365e81c23b44911f36cbd3a435c32cdb14e28a67893a362ac1a46505898a748871a248857ccf20e3448f8ed4848b)
(br 144
(k 7 22 0x588fe3440ab4bcc91a24745e88b2364d826ccb27c9d89790e1364791f08ea36274bf11b33c196458a299e4349b91b0cf3b45f89d0ed13a32c330cf24e4ec3d92f20e2fcc91752769988387123a45c9391f11e2fc768852aa624d12945f5172f4b090d312474198a130a4d49d88712a25c23e5e88529c6788b96614a5888fa8a28a4d4bf0a75e4d7)
(br 180
(k 9 26 0x136474b1a8a27c678a711d24e27d6516623c468ed1312da398350ca2f44dcd718a1aea68428e71ae2cc649c228a39c6790b0e1184538a29ae14e08a648bf17a214214d12da2491914d2940928ba3a2ca628b294d14a3848eaaa0d71244793714a998324e124e474ed64c35c5ad1b18a4bc4d8d108d892384c91262365291d1da52d0d08714a3b46d8c91e40a73242c4648ad0e2244cf0caa287921a534514e112f29433ced0a5344074bd10d23a3b47398a22e1da9391917a4786788e9ae504464d11273b435d170d711e474659c2198328bd10e35c2284927d7d0c519e23a6b94d0c92142551711d3b4a10628bf1c2a294f0d71da504a2a3626e958a51a219e46d1913e1b699a7608735c434a599e24c52d2b085a567385291e3448f90713e29e27c68a321272947389b20e29c649372c460cba95545c35c7397522e5042c473474568554d722e53c8391f24e26c9b8e72f44345884fa2e658224a50962544389120e514498b11ce2cc534c53a4276598a73b4314ab11b1da474535450ed4dc122679623244b88715a41c7088c93614a4748da2e20e688a28afa3e658ab36c8b)
(k 9 28 0x14d08b8d649c9992f54ca098912651cb68b319e0ba936554d710e24c5986d2c68d8d108d8db1265e8b33842f4ed1554ec4ed610e72ac385350d732c35c8d96d2fc5f446ccf1da4cc688ab19639c538bf4344348d88b97d35c534ab0db4cc2f48d11b3845f86d8e129c33cb311732d310a55049b94721632c4a8a714a22ea696535c73873a6a27c74848a5e23246c53a563441ae8d99e3b42cc434978ab2fc568cb0cf2c45ecdb4742326891714e2cc678d721c292ba93714e4d4768e949c35c6595710e25c6489a99e4bc2752715a4c49588e8ae1ae3244ba3614a5588e88d9ae8b852873a5e33c568ed10e24e6486da3212221c6b93e3a41d07326e1567385711e29c4e865344275075f42fa2b45888f2721cc35cdb19332c8e92b21a294428539ce1989313627c8391f1567086b8a71ce24e35cc90d733c35c8f0db27c4748d1d22b433c6296619235c871a21ae0e6588990bf296468a7322262978438cb59452c6592f19e9a825a3a3a44fc2651b0b145c5587b11a1924392f2ca1628e9b6d482cc978db26c468872c6348399da09f11e329c21ae1622fc4d8ad2c6a088ea320675053914e4ac9788ba621363486b8db21c23e6b92b25e264cf1754d4688ed0db12e29c7385599246c6b9c223a1926b96519e23a65832c6538476a4e1c274b26248538d597e1375e4b590735c4f93f26656c56c9bb3e0bf35c9d28e2b40e69b99213a7385fa5619270897a4e21a41ce94ec10732c4991b07b29c70a961ae4b93f1361ae19ea589b1ce60c4b88f2cc4749f23e34427c479271664ec9b89912a25c4d8839ce20e8b89391d29ca08528cb1141661eca5344294e10b312c499621ae2ea5993707e39c838d10d7274c889f21c41cad0cf3b423cab08f8d722e6294119229c4d51d10e23a4d8649c223a9d84fa621ae8d85892e20e6888f95a2acdb0cb23649ce922d45)))))))))))
(br 118
(br 96
(br 97
(br 106
(k 7 19 0x244565132c21f40e843ae627c11a9e90b2cc2cc410c91c47d84fa562562442090d2c64e43286d16642c4792747c154478d30e24f90d2c616450a3e22c5a93d2d24484e8891f644ca69491262ac3889734414d1d1362924d44f48b11243c8f88e8509124f89191e23a4f4ba8a12266545595d0b2888d1043a6a26c4691d36d07047a4e26c2ad6308f4848885a93a1129a91d0b541c2d4b308f2bcc7)
(br 90
(k 7 16 0xb32266545b443c8b41c116839221a68f89714921a4b49c8e927c194478a9a3eac883a3a4c44bc4448f2fa47454d0f39c43d0b25c478c491215a7d9790893a44892d0ad4e43ec7909d2ac2f89393e1d28381ec7912615c4b8871221224492d13a4749b31c41c47c9da6e23ecc88fb165842f9131f62cc658a10e609118d0d06346caf)
(k 9 31 0xce0af95e9188b2d626e4f90725632cac91f49cb0891a9a54449d130b398e97859d4711f49cad933296544a68cb1664dcaca1620e55c9796147447c34d4d2ae4f4318a5a5e544739071423985855924e344918e722625e649072a24e89c89793b49c8984d863897aa644d27564b88aeb2a32a224b89614b426d4d2921a6888ca871292868af89b2a22363aa3a2362363a89f0b0a724788ea1a654c691a24e0a28689b2a639c3990713931c112b4a3a17aae95109f0f2888878af20e39c438b334a6348d91ab686882a9221a28692d1074741d4a713931c23c7d09411a9c93d10d474ba8a72c234c9686a0b30ea11e4f89b2343492d1144f4ac91d2da5cc69871192508525112ea5c48d9332c226c448c929a57c8f8a4a5a4e86388d91a98aaa1943e9913124ec9e834912d4995082584bc8e915a2344887907d1b48884f8b2122cc8d10795c44f458cd3534625490912163a4b4b1a2928685e874922a884d89d91125e938939a642c4bd692ba5248fab215e2b47392f055892939511369880f42c4bd31a9c9612764c4a98792925c48694d27ab6aca15a29cb088e8aeab244d0725a4e45ac27cb0a2629c5983709e5588390f23e4bd270a993a738c58b0a0e578ae98b2f641caa96529a4ec5784ad0754444d2f12b5fc484aeaf252455ca992b15e62cbdaea159485770af21e47d630e94f427ca892217f6f441d954b42b25e4a8a0e5d4858e724213e43cab94e4ac65d1f49c5ec2b55725e98a6e15e23a58d1f2c243c9d9514340d60a31d51f1a652c8592b0761ec4b8a72240ca4348918c2b55f16b2964349592d17c39cab017c552249d2620be14623e908ea3e88f90724c126ac96326228c5683e8ad2aa4b4a72f449d0f0a30c60ea93a720a347c8707d2cc4e429d5315621c2723a87d21a4c42383315a154a3093a3e56c8589d26e474869312f22cd9927a3a49131d35)))
(br 137
(br 115
(k 9 33 0x1324397915a1943c94659c358930b24c421c7d11e1263886338ca995f26e2142f8970850fa2b2938751595a418c3911d2345349917e5585584c9aa2743389706223c235912cc122558d524e154499552ea2b65f93e08f2446a9751321e4aa85508d27cdb05990e25c4889b93e348344b314f245430970971352acaa90e4b4a90911565a8a78972620fcd49852e64ac8792f0aa1a45f89f3143323a46484725e4c5330aa20cd58631162663584f95621c23c5597e0e92ac3d93125e2646d8a124c4d44f92e26a5183888d2aa6a4235572f24bc888e91925f49693a26e5b4a915717e45c97aa62424c48b86aa3a1d29692f152c185185189e23c5a9c650c730a39aa24cb38e920e14f4d5431374ecad89aa2e544b482353513562d3325e2b25a53d16923cbe89eb5224426a9ba6227aaa8ac86a98b2ad6d042a42c685c4c50c6968a59372a4314aa848a6a8e8a882a9126a496979152264b487512d2145a8d508b49ce30ab1aa0694b468a4e2642648d444af)
(k 9 29 0x12112d3143a9b63545a93b046a7a47423c4f46d1964d847a5a2d4274588ad50c548c50914d42ed0f08b9b62ac9591b2664d45a91d12249a0e9a90f2f665cc39672ae2c4b59530ea2ac1f8b513632c628d528c43cafa4e1767d87b12d16a698b3062d352ac5a822ccb1562a4e313a1ec86883a6e2c41ed530cb3ec4843a8b11324ec5a8cb15638cb69510b24345489123c2ea8ba5e19615271a4e1b63145a87b10e8786594622e21cb309115611a2f9a64b84cd830e31368b96b2a64ec2ac9314626e2784786d92e4c486a5e1c6698fb1663985990f47c36c9689f96128652c7d96921e4886da6e53432d470db23e5d45a8a324e1544b94754c26a83a3a5f436c8392f31a3ec5d96929a6a9571660d34d51706592d41d1111f15326d310d329a21e9a8caa3e6a44d56d2564b49891d4842a248a1a15545c8e9510d6444b592d0d329a354599612d69a95320e55c9588fa5e24cad9331463993e2ad352424b438d271361ec38c8f21a1568f97d0cb46c2ad9526e43c4348da5e21aa1825d2f2be49c8baaa1566a89797624c4d53b09e9595a48e8e31565b456551236434988909372a221caa97927e245350a125e534868e92aa59c99a1e1352351f1172a28884da5a6d8cc8b69b60d2ba95523a5485489b0aa136aa8ab23e1948d8aa97649cfb0991c65e41e52d1d24ec4f8fb0aa5a8ac9370cb0da2a44d9566289b90d2ccaf0a90aa9c61a69d90e1964d96d222132a888b8cb27c4ed2d09ba2e9881cce347438caf21a1c645cab11726a4995304fa6a4344792f1352748893b08945cbc8bb0979a9332224bc90d27c7909f34c588ab12d24257823d595442bc9910f25e3549b1352a44dc8695d26a25c8b98a6d8a8847a7a4b41366da3a56c998af41cbf))
(br 142
(br 87
(k 8 22 0x9a8aa2cc2c845266564d29950fa718ad31a1326a8a490a0871b4c691b15a26c64aca21a1326a9223145542c426ce33542482ad4931446c8918511b18a35459b321b4a897d1922c86a89b5c4215651552625445f8db14957cb88c511286ad22d431c36ab269ca893549c9e89aa8612eb88ad112161564a89891c62a8ac8a8a4e688b8a1a08baaaac961664325a90e310a3548686aa7a555690b51aa24e868e32e25449b0e32cd750c51612864349d98d236429521522640d6b195636c718b11a732aa48b30a90c62148716126c5c454ba22c6da86399218e48a5a2361f6628bea4e1426a9351660d551ce316b5b431c8697e11a1c69a8db1963ec8d90d0f64ec62a5e29226c7d8cb1c65a87d8c7196324a70931aa2144b89f2fa57ca88a10e349c7d8bf1662a46288d089664538ab39d21)
(k 9 23 0x12e10a1a649c224a325c4f04f48425ca90e725e2a4c704f54418c1268589e314a88d315249c3d94e0e75d4638d1166234629072642ea279622ac15449c9785552710a3688d2cab485098a2d28682a9a218a155352445a846c4c850992278db1522c4224ab0c72d24f8a98b157c54c48a7e1616243f16a968838db0a724c5a49f0912cc5088b1272ac2c4a592f18a1542ac730d2234458db13e65848b1a2ae5d4fb07d34c564d547c5f81a85a85aaaa9f8588fa16aa18a10851ac2565094327c31c50c9f236be8b30d32aa5d8b491720e2cd611271272226397e12b17620d8b26a14c3e8b31461ecab84f2aa50c5389393b5f4e709a9961f4589470f628c599511422343884720e2ec53a5e2ea2a45a81ba161e49f8471591c44698d47c18c2a8bb1a627e4f95723629e2fd170a136ca392f13547c18d0706d27a4844891f1c4939aa2ca17e498ab26a554638a314234c48825ea4946284588ab13c39cc385da4e4ec55827a1634c3d88b1665382854f31a28c559512964ac9d8e725c584978c72ca4d4b994b51c52452d2f2d249c55a0e08542c9a8a318e2c42cc454b4e321c50ca387b14655c4b90710d32c45cdb09931c8d8e315514b2d4868bb1665cc9195f13e16a4857d18a3544b85a5173ec38c5db263446d8bf1529785591b1aa508349690b545c6489e2c4468d11b603c29c1f2e22ac6a9c626413ca104f24e1f810e36b5a29c468c91322ac4b9990a1615071520b55f4968cb27c284c5036a0ea88bf53c9b))
(br 147
(br 87
(k 9 36 0x31650cda91b27ebc9890ab00721e59c4395b1a22ad932f6b298e154468852669c99515227ac28156b28b1194979950c746c2a8755a42724f4c7262cc86595912f26c359470cb4b423599146aa82a5392d258cc50cb106262a38ab2468684d9aa1171961782f46358c444871aa32575155196196af92d32a5648b90f14e4c46aa6a06b46c4f4ab14e34499aa224618e8b9f6246196b69850c74d4a895922e16abe93d0c73ec6aa422a2564908aaad24588888784f97d0be4188f9564b48891b175555470c748c3384da5e18e538879aa0ab32c8f0e925e32c48cbd21e5dc9a8792aa2650d12e3ec2f422c870bd484468ab2ce4bc588d545c2ad511ec3ec3ed1710e5d848c631464bc648d52621aa438bb1165f8484fb17e9b85f49692f2b6a38564ab4849b90f0bb41c51d1b38c4dc4b90d2423548d92f18a45c3da7611e2da3145497e20c3d8aca865ac38d311d24f4a392f17a4ec4dcc71f61068b8444bf1c62842fcc510611c7d8891524ec9e9562729a8246b698e28e4e4e326a2d67493730a27a6a8c54841a25246330a2f49d93518a2a4a3a5a0f61c6ad94f43ce7)
(br 77
(k 8 27 0x9d2461a68897f2ae3a44b92f0c63ec38c658d313a4845aa2e42c0da439465d413c6538c4b92308a1547d8d10859c6428bb0d110f16a3a44597d1063ec9195313d172aa17c6489f0e34dc45cd313a538978a79f621a6993314610e47b06132628be91b21a54d5f09f1174e4648a92ac32c97a0e22e2ac4f90d272484d513127241cab92f30654c4390f22e5f83d8919111d21542fd6518a4c42645fb2e24253cab92326657cad91117e5244890f45c9f09f2be85842d0f4bc1e4568852ca4bc9e8bf146478d104c96aaa84c85721c21e538b538c16a908ac88f4bc2d4870d610a7488689a074aa8972625f45185a8aa5e84e9210aa64842c5f22e2fcd508d8be2fc4387d2acc7)
(br 72
(k 8 22 0x1622d4beab24c46a8970ab31c36ab297a2d53d0b13142b29eaaa1aa46c98b325e4565510c516a144a89d21a637e564c721e2ec97a6a1562628b92f21e22eb49ce10e2ba544790d2555110a334431c74a1a1964f4a884790f1aa7195535210abc8fb11134c7390d2641a62c44e9352aa18e4faf25a427ce910f146a887d9761f6738588b531271831a621425e89a9560ca44a5a24626e34c2accb29e154a70a72d426e4c8b116a2ed0f11a1ec54c5593e16227c559f626e6a84fa1a1aa9a865a3e09f2d44f4ab07506515c478330721ec6a95517a518ad0a313e538349d26384f8c714e32cc508798e2ec568bd1562147d95512f2d4689372463a46293539d39)
(k 9 30 0x2ae12f28e2148b93f2be23c4b97d5d4589c62ec6894915625c29ccb18e1c44d4a9594468ba9a62a2888fa10a9e831c194a49372a250ce327634c738bf05a4441aaca345690428d2228b4aba0cac29d109693d1a46495126a28c25a348a115628c4695d5a4878ea13d5d4550429372764bc32b5228c4d49d1562c5212aa0d31c69a83aaaa26e909913126141d55d15646cbe8aaad23229e911063a5a2aca892121420c7187d11a2c4a88bb26e5f44791114e34c688518d314e544688ea2f42b4852d246c5511109f18e2acab9991ce4f4855959509e96513e2259511f4e4889073a26a85e8e71465a823ce70bb4ac2aa3a4bf26a698a313520ca1888a764bc31d170bb21690855a3e41c23ca717d17d50c428d51164ac8fa8e2722d4d389ca2247c8392105d4d4cb0a313555c5d52112f22e484aa9352d28785390f25ea386a8559a253d0b0bd31c4bd0738d590bb17a5cc9d88b13b34c31cab0a34ac2ac979471ac31c888d550c2ac6aa6a09f51c2e84f8bf57c31cab176658be94e24242c9c8859752aa978548a35944e4831212ac5f45589ca1ea385fa767181e44798e4fca18519831562844e8b111629cb4a8e8f831c54a728d8718659562d45f90f41d6d))))
(br 67
(k 7 25 0xe726a0ad38d2f21e48c8b9394d47193f15611cb18a312f5a4a896d08d1aa18e3553515951c9b8ab48450c9111741c31c5a48d47c4ecaf91f25e5345b52146c4d463a4606d234638b52ea8888fb52a7831c9aa9e26a718bf2466a52d07d30a1a44ed690695d4248c72aa5495e1c4858d3)
(br 172
(k 8 26 0xbd45cc18751565345f97b1312863446a96d53c4fcd32769c898a3e15e3448d1393144c4aa93732a5b40ca8b97a57c629712ea3546894d30ab49492862d4b091713a51c6aa9e5f4ca95316d4ecc291f08d13618e2c8a68f2664b0953314388d326e9084853b54408545c978e729a284469710ea2cad28b54c49d95132a6146a9374f412e35474a9e524b08cb2a24bc2ad312aa1614845fd4b33e5d53727e29e8f95712132a6393d2a62753509b2428582e69a8a72764fc7390b0c508f29e4d82faa7922b28c8a7a276b48cb9335cc3145a94e0c6234e714f2ae8f862a7e11a718628ea09b3a4850b30969aa2e1431c66d44e88d12e142bda2e39cb68754442fe8b8c92fd3157439c9d91f14331d070b5a624bc738bf4ac09b1c64dd4f2fa2c2b6a424cc2352f13547c3890b1a64ad0f)
(br 87
(k 9 28 0x4dc8d873a861ce8b8a1a1a43c63523086aa27d91f08d4845b5851431f62424dce757c2388b8ab242544508e326c38c7389da5e26c8390f22e47cbf08d286154cb0e71963544f8ab1f66342488917e262748992be5a87184853739c6a99927e41c38d3921a43c8f8909969a850d212ca46c8b94d2462366d8bca6a2ac4d4c909b5548f98e26e484738bf25e43c91871a6a47cd4a5a2426a443d650dea6a9c89c92f2b44b91b2d2554a908d1762726a90d2364bc4c4ab0b22cc5187b0c75cc31c930c727c658639363ec54961314ba891947097a1a36c4d8a94bc91a5a2c431465146d48bab122ca3155112d50c2143147d4443a58527a10a3a8889aa5545a8bfa6a10a5449a8a32aa6348d1a91754d49c8b52aa4f45509915527a5943152d0b23447911a5445588892d39c39cb10c74d41a2278ab0631e4cb13d0854b445d390fb50c9a91f36c48c96817a7247c18c9928c1946293509b26a319695346f4b49392a2534e92442a45354326a2369d88d266236868ab38c26c468c52fc0d213e549610aa31458b5250ca881548910625d3511a0d286842a7a2c26a8b54842e2a1951069314a4863a1a08a2c4b296a47c2d5211511929aa6218a4cc8f88da1a1332361452f17e5d49b16323446d5113f2666252315221a4ccb193d31e4ecb08e34d44d4c907da3e3547193b2a24f488a1e276c68718639b620c5d8fb1425444d9230b543c2d5850552c26288d0bd25c25d0d12f2c25f84b90d4ec5349aa3e14e31d1b0c72ad215b54f)
(k 8 28 0x5e969169624398bf2e204f8f24bc658bf1c6274509362f4b50bf2342d4e7171126b2835038cbb26d65222da93b1ce5341a59506974490933022664b88b28f25244e90a2e21b62f46988d0792727182f97e5456517627416a4f89d29c738ca2a23a839c638a71a45192f2567445f99924222eb890d2762acc512b0ca2145a96547c39c25c314e75944f91f0e22744784d96a2fc2496218e554c909b0538c512e24d171b62ac9f92b25a2348685f1463247391f2e2b28fa1d21568b9234d531))))))))
(br 90
(br 156
(br 112
(br 103
(k 8 25 0x8b9271868d8e318e20c4bc8f14e55c7b25625e11e4aa3e13c0e5230a90392b40c93521cac85692323e22c6392b156b3869a1e05e2aca589f14b114bc88708f6d497a0e11b2a44a97916651851b0206d1461eca926a2b4208c514e164ac85215d18511023c87096104a58ab0ab3564295230c9a85115a248428a935a528308a31d417911e22a0e48c1ed112fa25ea993d2b213d41d8f0c628c0fc51a3608a5785d08f30c5283d9260f65ccac92f1762ba3a84d1862bc5293558c146498a70bca5e63c9f26a18c2e8a506423c8d90e3c81b44783208f4bc4a89f2cc58cab17922c1ac2cc951ec064a30af11e2948703f09787eb18871e445c599260be58c8505720c99)
(k 9 38 0x1e49526a4ccbf92f0951ed0706d1d4568978c61fcc310743c4294f28625e48cb093527654cab9473ec9585790f0da8f823d0725e1cc8f893256194458e92f4a288f88da0e18c958fb0da5585689528c0f24792f26c41856a2e29423e3c8a315a08a2f49a89515a6993e0870b2a0e4785d2547d8a513e58834c3092f2bcb310f22e2ace31992ba45ca49351c62f45982c8c22ac5689226e45ca093b24621c4a92f2361fc838b3156548698bd1523a45693d14a28c598ab24646cbb045ce934c4388b9262cc3d92b14641c5d8ab24647c8894e059254254790ba1d4599110c22ac8b88514e6282bc7186d2ae4ccd298f11646c41a2e49c9584fa3e4ec918930d323cb393d2c62cc5192f20e4c8438b989e9752ce3ca224aca09351494bc27c978a71262985907b222d389892b0b22cd230592225e91f04a87b1e49784307b2bc2e9630a630c6045397a8384d8930072d6d394114a1520ea4397a2462825e90f16441d5b11b10f4bc1d9761260ec4383197a288978c314a2364a8bd084294d392f1848f09509e9170ca1d51b23c254ab13e4bc7192b14a10a23ca713d34c62a4e22207b4dc5387191e56c528931e49a91f56430c1063c91123e30c6993e314558438c224845c1da6e5645590f2f24d49683d90f48c2e92b0ae12a978871060f610e979661568f84388326e38c97a4e4c826c8715641c9692b18647c5cd2f15d5049a82aca948c254bd1272141865747927a2fa5489222eac8ac87917c4bca3a1e10727c59c9322e2ac1ccbd2861229b85e90a565533a4c7))
(br 97
(k 9 33 0xb18d3035883a5e2ac910c72a64dc6988b5652708f2cc4353508924c4f8b0893a1a46c2890725a5194654c9691b2c641c2c87912a1946393712627c228b31a61744104891e27c5f8b335449c24431b122da25451242114a49a113e56821a489212463a9a112f564be8aca1e4d8434558950e62cc198a0a764884492628c4d8750da1243c8c22c21444a93b2dae881d17a4d4a58b68bd58c9108a17a328224391d422c31a92087122318bd08a1d4610516849686d0289223c8190912ca5249697d27632c291631241085a11b20e4788da4e4d47d98b2a64349b83ec8392b1664a8bd19627a4d93521a48851b42d48519212be41c6582c97e1129d89f166528c50af23658c458410ca0749d82921a624598c51a68885dd472fa4f4b095325a4344d8bf25628e43d591ce41c2453b18a4458109d8f246c65a6220e49c4584a946112658ad0b692122452a3611e46d3b0c09462489f0911e41368d9a6444988c51c42bc41cb695d2924848691f1361ce41c8923c4dc870c508f1251110726e5f8cb1071368d83194a4c423c518732363c9622b24cc568630c234c638638cb15a26c45a4e1c422cac92252473863a564b4c0855a6209131c5ea461224f8c08f24ec49c5285e95f26c558c541c23c8391f0924d4518ad16627c2c85d0c24c448c9b8e21e4bf15d302909d20a48f29789f2b2314698a53022b222ca4a6a11655893a821162fd3b15f58c31d1b0890725045299e43545)
(br 87
(k 8 24 0x6285fa6a21e45c8f9a617ae091127a1ceaf8699f61d2638a19960bd2449a99e09534c890bd1a62c47f0fb16d46c5393330218e46d430914b487867a3e1325e8539621265f8979ce2b29893709f1624dc5598a23671846c7b17e4f49b93117a27c8794111b4b427ca0a3e434d31464491b1aa23c8696d10a31c3a8ad0c734c2c49506d17a3089f0c63142c8e926290a9e21a11238c7f17e4ec7494a27a5644c52f08d9222250d24243c4c52d2da594564e90cb21e58896a821964582f52f38c2c52326c1623c84586797a2427192d10e2ac698cb224224ad0588f2be84d86d35439c588c183218e438d315a4c8868e916234c178e30da2551b07921a4ec718c719e2f45587b15a1d44285912a228589211d2bc8738fb1a638c8d8ad15957d3708921a5243693526e4444a85518445d3110d0720aa4a8e30bd39c3c8530bd2649a84f9d213e628ad0990b24d4cf09b35422ccb24527)
(k 9 34 0x28a868aa8418bf1c6b29792fa6b4e894f13e2ec83810d2f27e48c96a8228aa18438f618e39ca39750f648c45ada5485eca928c748b1222332ac83a54527a2c48da421522fc7397a35450c63996624a50c711722207c9790721a62c5f0ea314b690f1466acc38514793ec5d8b10e70d52fc8b0d538c45c4c99611727c60c8ba8e504539a61aa9184ca360aa0e751c659165e8b6956638d311e2ec428050821d4569872c629c518a291611634cc39631aa2e84c8c25b4908bd12a0d526c51ca328229c4c89517a44834d472c41ceaca6e28a2f51b0b111655847c9935641cc39630cf46c5188db122c4558bd2a41d451ccf1ce27c5e832d472c45521c2acac8d519e1544c9371ce9f8738c526a41c9e85399625e1e4cf0cf1564a8a909f19633cbd09910e33cc707b1c61e4bb93f2be4eca992f2225047d91f11629c48c5599e066658ae9aa0c6588e946c10e6841749923eb29112ee32ca09530f227c2653515a3548686292a3a429cb134c9109516233c48d3d19627c73883a5e25e5e85e8875547453526e3a52d08708f28c6392f1f60c26589e8b229c2789f03297a9f88d8a7434738868cb19e3c846ca914e5d827cbd15428c65a423a45883c92322e5148f8e90b229c3288f10e18e9089f27e2f4bf04d17a6c4d698d33a0242a87126e5e4228b10b24f52d12110a444b29aa52a4e07945cbe9590b148433d3b1654ac9f92d2222b4c48c51a64d491b0222e13631c34c27cc71e48f817c9b46c9b9453a45743a45693345c9104992368418e8b92f242435590fe2fc5906394945d110c71d49d8684739d25584a8978b26782451719e2ac3a98a17a27d890c212531))))
(br 144
(k 9 35 0x18e2acab8c32a64348995d1364b49e9a9302048619965842285696d17a109950bd2140843913d29498b125e41a85d1aa23a2bc939a9226664618d514a5d41c9d125e3c8939850c3684510af0e2214584cf05a18e528288aa07131c9d03899e458950cb2f41ecd30af18609f4ac298e31366a8c51764c4448ba81c8ea6744e89b21e1cc9b8950da1c4988a722e6994207f3546786aa262742a8d30d55ac8b82bcd522e1c4958a50e63ec85852a5e4dd7511324c1aa5786a9963142085508930c791562c81c8579aa1c485865a5e54c47423c8912a2188712b1125282d082116518a7a621544e85790f13621ca996134d8909f12f13e578c330a07551cd52161aa9d84dac21749891d5255913d14a44c6290b2be27a9695d1864ac5852f28a4ec9893723e1451b0979866549d93128a46c8e89b2260842287514a0422f48993b28ab087910e1c41a85d1aa0e4610438cf28e2f49b851d452948fa3619e568a2a5e15a9a84758944c50d272925481262bc21caf986354c09130954ec0b428a9e3c8bd1561aa5689893a625a1012214309610604a985f1966d45f93b0b428aba05a9a8ae94326e4d49db2a4f4b091213d5b4a9015e618aa57c5e8ab2243928a08915b51c8f90b30c4f85d0ca4c40f618c4f98645c2bd4f04f986438f205d4c48521e1352bc858ab17a214988894ec4e8a95c45c4a29420e726e5d5b505a194c297d1422748d8791aa44c25ed098626249ccb2f2152a2850b12434a53a412642c8f94313a1164f49b14220c50cbb354628a90e31763d8738ba4c42ec719462243151b1596245288d8e730c564294711aa1aaa48a71562f4c485d32cb1)
(br 150
(br 116
(k 8 22 0x14f2262ba938a95e4912664fca98412ea14713a57873a262a58112748c604bca762ba655370d31869e8639954d449cc0a9218641c43cc717eb082a4b294f5e42653520e664524c315657ca991b38a584c0a8a2f634ca193d17a5749394928a98832c63a8a2a47385515ea0820c570f248c498ab0d611e4289b949284548a393615e978a31762f462821c9f11e30c498479324bc2ed4f0792b663c9b0c34dcc704909f2c24dc45827d6143ca49521446189b94209b1e4af1562c426c611111946288a15e24c1850f25e2ec1894113e15e588911162849d0451421e4438bd13a53848cc72cce1)
(br 72
(k 8 25 0x20e1c4c712a44c208e71121846283d99e2f4d48a50c717623c50507214a908f57418ece9c5189594aa95d27a2c86385932c288b110726e51c4f88f31246c5489798e26c4bd670cb6a446d5d12f3146253d13b2f4588c49ce4c88389e952574449432f25842cc6393d11e288951c2c088989aa5e52c5893d35226ab093b1790e4478e110a2f44a9411860c5b10c7179574e29531c646c9e88f1122542c8f24c4264678bd2262ba2ac5089541c5e4e715e2ba9893d14e23c4294135262511)
(k 9 34 0x26a41d4148d2f2260b44d8bf21e39c53947085104389070991a946d1d1854ec93897b3a1c25186a5475c431d95067a362ea838992aa1e4a52a4584af14f28a6595d186154514474a927619941d1315e5c4618e1604a18898b08c72462cc858c30e251c9f8e70cf38c5855547430d0f1410722a8a1a5e089504a5113156588a1b2a28451d7112f08f18e51cb888b13e20caa89b1425490f3024fc538c338428662d75041385276242365492f2261131c22544c952284578cb12f224aa965624ae9950aa2c819613e9ba6a26c991463324e87510a0f232c4d8e2132ca84392a1365085088a57418815c478b31362ac871ce11e5f8e318a167474c727628ca90698b121c0509917304c99e504af8d367d1317b23c4749b13718e7d8a2b2a152c48a319f23e8d95d1cc073a26a2923216398c711d26cce94711e57451b022ea474c30a91641455042188b1061ecaa97117650c1693b132674a91860f2658650452c4a509a96117e26c4788713a4dc990492c42c94118a578a28aabc93102593249c5088b21e27c738a710a5fc5589b1c628ca993712713631c4dcc341c4bc5f0cf20e5ac9a95d13a38ca09472a65d426d2f50c41d6109b1614bd4f10723e49c718c5142214979372bc0c72652f3844bc54d232ba6a4b19812c243c124a320e4782ea43962504b08752e21644d8e10c2174550cb4c549039d1324e4ec4785f30a5c4578cb09633c6987527a574991372c42a8c294a3843083117a62511)))
(br 186
(br 142
(k 9 28 0x508cf35464c3a89a913354354a184214e3d8e30734342857115e18e4d8124cb58425c658ab1463883d14a173354852244d43c8b22262943d8872c22c4af86a86314622d9310a112718979361aabb8d32facc86a8bf18e88835421d4325e2fcb28a184931c58cab0c34348d88507f186af83a8e21462fd0b0d6a822152713633252912c482841c50d1e45f93e05a564699110b246c5092a049564889076a4598e106a8b11365549388517e38c518950c73848d91115a3c9c10bf434ab961282bc89f8b1a6ac08a124e55d792fa434c895312f5848d85fa223024d9710b58d52bc259612224cc978a38b31ec3895725612a4390b0d51a649c9b5644cc3c90a1c631ca19612ae59cbe95323626d65079189605a90605592969a89aa2626c4291b5142c86792725e308b88c728e39c5f8d51a74d44295f0b233c979272ae9e850d8138443421c5f8c715e6a92f10d18c7084392a2142c89ea3639c8884fa1622e1849b6645293228608729e2ccb5a7a1fca092f1065551b24e0831328d8ad31c14e70a0e26c4bc9f03999e8985987328c5886394a2c25e48f89f05d31cab12f39c868839a92fca9)
(br 154
(k 8 21 0x28a33c6a8ab31207333c4c84c93e41c39ce91a61325fa260d519641c7484597e39c71a265c5170a2a2ea485f9072c46248389622e21ca313a2b4748611a62f4bc8b344c34cb10b227ca48aa15619674a162da918a486256d3a44c93709ba7e50425ab228c504aca661464dcb120e0c71d2248790994bc5b5071c63545b46149c2c44c9372b6584ca8a148c45c8995952caf14731239c5192f24e0e43aa3e44c1e52721631cb09371ce2f42eab2246bc850a0e1ce24e839620ba1426a8b25585f0c657c5f8930fe159224938666c4a28124730be44c438ad1aa4589f1420192c45f89f1c4092d88da2e23c82254112a309d216205a3266a8748da2545e89391628e658558ea226839122098619e38cd49272ae31c6985b4c73a4a907507b254548a713233c3a4931161d2598678a12b441ca09c61c68989392328c31c9d16129e33ca2889a3e48c4e8e334c2544e8992ace1)
(br 158
(k 8 25 0x43a4670891ada354599453548397d2a6704d099117a694c79612c6978710a4a0e9b8a4a661a949c91a16067ae25490714e644979612da2bd1b0a9127162354659370f28d94a292604afa5614114a39c2a4e117e5f48b9536251314515e624c0b3224e504b89632c2384c30a283ca4e448b30b23843689528624e838448c21c45291b2262f45507094f5251107096d33e50cc714e2fc7389b2662bc9f848ce160431c57a9e42c41d450a3b6a524289a12be2648b9a92fa5147099549ce9)
(k 9 36 0xac8e921619e1c64bd1b1a64ad41021a7495330d455c4046d412a52f5157908fa563855d31225e2fc638a121647d5511b25629c7390b23e9f8ac93f4cc5746a92b216614e08e33222b48397927e46cde863aca6c420e0bf2a4e95044e851342565451421a6308aca5e2b2c484bca926d2710b26433c7248fab26c4308cca1a26ca2a920950c29791b2f21d44c8d51d2ca84bc9589314e33c8fab25c479028c6a92f564568e927e4ccd88612d641d491275948d96122657802d4729228da9085aaa2a5230c30c308da4e3889d0a21644296115e1cca78e3136246708755045082d1861647491b0baa08bd10a13a388390e638c4d8d89c21442a5910ea6542bca114f5846128a127186b19551361c4b094f28a174c885132a2c4d08620e920e02d524548750ba938b39621643985e92f152708939c6a0995074a4ed0829244a8246c748a11c2578388a4912aa9330896445256128ae49a9038a82bc844ab22b2cc8588f20e2354a28310ba1643a8512b238405a449530be38c3a945184d49611426643ca26b681233545b52f20e33cb88bd0890c5c913646c1c99950430d9501c912a29a9070a826a49186d1160c624895292564e90491c626c27d6d15e588a0af2051224898f22a91709585f55d1e4a39612a6504cc9230a14fc9b8af25e6a421449c1d0622b24a83c9623a4a092325630d6509b29e33cb09732ae52cae93f0c248c9987318686a926c489a2205e8c223e21c91847a4e1ec1c4e70cf21452c5f98e22ca950424654aaa10a5785e98628ab882c93a152588749c26a4505590ea2844c87929452581))))
(br 87
(k 0 0 0x0)
(br 162
(k 9 34 0xb289aac246ca914a30c658a12bacc8090ad0a26643688f1960e42a444c43a5e3ca6a26c4e95714a054993922ca70854ace122a08175072140994bc699371c641ca946c4d49f95528230c7090f58450585143575791991131c62746387d99630d3528659c70b0219650c619355c42643c91212725634c4590b2ae5548f8c712f5e42ea82284c09431965745f8990bc92f2644e8d30cb6a4708c32ae9a971056952b3b2204f8bf13a1b4992764bc93a6a2941894135419e898821a62fc264cb11e29c2fce708f2246196213526454859a5e30c538a11c22242a4bf2e21045904ca0e5e4a09610aa256459631663ec7393727608946c8e8794bc33ccb13a34cab94309935461a962c20d32a4839c12fa554c28151424c8a530249c708c328632c6a95d4f40a9a269a94313549c4788328e332858508594745289b07923ab888e850a6a228225351b427e8e93560459c97a3e6a84f5576142249786ab322c4858e150424e22e4ca6a26c429710f2114ae8a123e2941e45916229ccb56411646c8519158450824ab230ca19814340c6132368b31ce2ec698568cb0c6328ab0d331c4d5990c213242a3a0fe225610a124e5ac838b130c41ca90c7107584699c220e55c959361862b44e8b10c223a4c96110a314474a90ad3844da5e25e86a92085524899a927a2fca091b1222c53111321e2825f86994347cb093311f4bc5385392f32c1164f48986130c628ab27e2a4878a70f2604b089941c4d4c706198e39c5f8a720e5844d8a521ecc8708ab1865e4cc8a1122264a996127e2c4898a52164ec186a099514e83a361c24e8388bf18e2447397d24e44c2fc630c746d310d314e186264e706332c5585589131c5c51b434e9)
(br 152
(k 8 26 0x3a4a78e713e29c479430ca38c4d91f0ea6049e8bf22656451818e4f8bf0a6748850c30ea4787092638c9b90d24647c3a5130e928c444a119e3c85099607921a5251113a25430c491c258831d110e923c29ccb0d32142ac830b1314ab93b0ea33c5e94124444430c8f9130c71624f8bd2ce1245f861b264ece91221963a5570c750c3a8a319e2847108b93e2ac619572924fc7193707939c518bf19647c31c7119e1d4108a16c431c4fc9112e2fc4f81504255ca184519e1d450871196568444cf1ce30c2493f196244898c515a4dc8f935292bc84dc4998e49c6193f0ab29c6791f09244d1b)
(k 9 34 0xda9550b21c4488d3724755910c3744de9a911b614b29115043549b09b584ca94f14226441db51ce42c9191f17e6241d270b0a4454118a282645550b6a824d8910638cf5b4d529e2929d848ac209b3a4710e926450c958bf27e4cc9d961654508c238252431030ac49122926a91b0d51c48f8392ae4449193b1624dc70a822da39c9b8a717e42c9590f0d7a4e8f9173a4b0995132d886a8f25c428626c5f93f34a3551118662c999b50b2224a78e32a611232d1326e1228f9171d2ac84444c8bf2ce2c47393f22e4cca78c50ea32c6a9a9142a48590f25544491b23e4dcb689f9411d25b46295326e47d59664c089d8ac93b28250c625072ae938c4a9e15a70893a7e089505132c254c3a49d97130226e70a2e1d228e9593b2268d8ac90f0c34ec739132a653c8ba220a491e449111662842c8991533848da461d244c4c959664665334f44ac938604d52664ac22cab14e2826385fae224e858ac97126471ad6312554748a118a83887ac22c21224c89d26e49cac8899613a4b8a2e09949d571130d345c679c21375653b15920e39c9d8d513a224878a319633c8f8c5b1238c8592b50c49d234d42b295848a265c4c49952aa46cc08a129e27691861a4e1e44c91143451c9d9931aa4dc4891323e13f384899470926048f96341c2c90d31250c4d9572c246d79))))))))
(br 84
(br 162
(br 82
(k 8 29 0xb310e4c88b8282a790ea088f2be11eb3a6e33d1b01e9c626d2f0a0a6e3ec3ec8f02c1c63e83e1320e871afa11e36c3309b1cc25e6d84790e2d8a78e313649810e8da5e474388339325998e2344188b9412562cc8e90b2d64b43395f1b621445c9393d242234cf2ac03f67d390db51c899ce13218a9c9711a287846c4d93d0be57c9991d256264c721e39c8988309b36c970c727c33e25c992fc36c5f8479c6588a082fa3e6544696b2a650c9f9332564bca393b22e25e9390f11606b1561e4879274e4cc8bf2ae654c50c74745d49c92f4f44b48e9ce0972fd130a098e4ec7388b1b6688504db21c4e4b10a098e26e8b92728e4ec4391315671a0e0be1ec14f5047d27a4e458a0e0fc36cc516620c2143e9071064388e9ce2725f82f8c5106535692ec4ac87913085282264db166224868e124e3ece9)
(br 98
(k 7 23 0x6da7e2fcb9a5e51c958d33328983f21629a8d917067af22ac95a3a1f62cc8f90f22e2c44f92b11d39c5f9922be534699171b6488a693508d91d44d793324cc3690d60446d211755242c427d2f4e441c67a7612f31c31d071564dc69d1729a4d48690b24217c4f93f21e4e4478bf5840db4b4a387f12e2ecca8a6b024851311349ce91352564ed71)
(k 9 35 0x2cc44c3c95a0ad4bc8992d282434469c639c3887d15649c52d072422ec5882cd0d23e484899d220e2b4639b620e4bc7490d2fc8582ec342b0a0e8e97111e27441c68833c6d867a368390f5848f91728e25c7388397e898664cf49c45cd304799e9c82f8d3093a364392d12619cb887313a638939922360bf21c958e627c648a71c61664d927010d1d2e227c870e619cc709b34c9c86783890e8391a33ca18a718e43c2595322e1ec6988b0c60fc9e9392161c41f646a4e39c5a44d9264d4109710cf474508612ecad0cf12e023cbb33d131b6438e727231c69a9a0bb41c5f96214144c27c39c6397e9394715a2cce90479d22ce1ec1750f17317c23ce331c14ccf08f25c584d105d0d2538c908f10e33cad0e90d25084b90f14e4686495611e039a365684391e31c4599e2ac539661d25885589b13e33cc688b27e474508ad11a839c22289102b4bb3847388b10626c698e90969766d849c9787e4f85d9262ac216a085217e4c81425d9c217ea088d24223e4cae61d2b888f8ad53415a7099e0ab0be63a0e08f33c6d8a11362ac738632a645c698e91328988b9730522b41990b12f272878492422ac5088b1cc09f5cd1313247c8b92121623c7d05d91e504b894d1f615a6d88b2721ec418a71a63a43e8469c2226558931329d8978cf32434c338ad24433c558991d24e4859732cc2b4838b315631d1d0c705d9f638d2f21627a699370e652c45883070a5e4d85d8832ac9082f9d241c1c623cc70e6344db0c729c29c67a7619e5991f17320e19ea0a268d843c9b1c629c8f8439a633c3d88d1392649f8e722e1d28684d9a218e5588b15a4f490863a3a41c9d91351c85)))
(br 144
(k 8 25 0x27614aba99507d93b32a1c69391e3252f12710423c450a524eda87493614ac285b40151a4852bc169a121654c9b8252fa5c41a94d5d42295a0af29434b020d23246384fb024dcaf11a694ad07a42c448bd0ba1c43692d37a6553505292f2bc5d852a4e344e884b8d22c4598c91f415e62c4d53732a54ce924e434648b131421c22c9d94a5849a81f0e64b451dab28c1432b41e87d18a2949e8d31674b4c721a2ad1d0950648fb214b88711463442284a81d8a31664399e36c69a3a0d44753b1a13142861b69e90a4bd6d09d85790a3a53d29414a638baa5e614628cf5344b53712f1a614e67a3e05e9a153c628ad2bc9b88714e33cd683d0a38ba8d2234af0a54f43e90a5f53946c6a4214478732da8d91f26e1f47492714330a8787d94a2364dcc50cf4b461c4597525a5181a4939172b4e3137137314969ce2fd13)
(br 150
(br 141
(k 9 24 0xcf0bb23a5942f4491563ec2bcd10bd11e14e64823c4944c214b09766781a4648922c4c513612733ce10bb17a36c2ecc296118a578429612722c4e31a242c910709b674862aaa1065287d966b48666790e51c9792b29667c5588398a3443883999220c538b10872cc8589b0a538c294e11f651836d6933e49c244a50b490a7094b26e20c51c539f62cc83a3e0a51f44dc11ebaa5e14a8f92b07b20c4ad771667085283e9c23488fa160479c2a793723e1ac7d87110642c539635940f43d8bb27250ca590b2c60c4219792442ac9512f31438c7d91f26e314ad9532863a42acd488551c1f4492ce29e5cd2f49c15b49d691b65349e893a6e41c97b2a19549c649711637455512715e23c49ca526c3841e8950d2314a989b09242d81095a8e50c6d94b2e25051d31c1373854f29a4ec2bc67aca26c59c58a4e0a389b0be534c70852bca0a9e5dc688a71662c57509592226cc511f19e8984a8cf2a642c2f8e123e44d810db17531c89a3a16949c7091d3126045892b2264f4b8b2a18e47426527554d3)
(k 9 31 0x53c59d270e728e43ce11662fc228952c62460b62fca32ce2ce7da4e1ac43cbb31c31c852962cea193f10f4ac5cc35ac225655941099051a4e57c4798b30252c5f8db1472bc4298e5049196347c21e7093f0d65045f8e71163982fd534ed3911f4dc51c9393512a6549998b38c30263a1611e898a3a3a2743ec524aa94326a314e599f28e2bc3d826c8f13f28e859731924d4e310f33c23cfb49c14623d49122644aa9791f6a78bb96516623ca7ac204391e7193518a67c5997b0e626c7d89908f54c6d8670bd39c4e89f44c67c85a7622651c63a6e18e2bcb18bf47c2cc31cb39468ea5e18e2ac5ac4d4290cf1acaa89394a31ce3058d2713650d2f43c25e29e67a26a6893aee13531c4dabe1c69d838c2489911621c5888336a2aca093b49c3f0b9a4e5ac8795f62c2929397e4ac14ab994b2561cc9d89d33e62c4581f95621c4da464dc11e10e8799f08327c314cf44c4d92314e2e65f8a318e0fcdb0af19e8f824852cc72c236ca493f17e2449d887136558c5916554528c51428e8879ce51d07024487976604628a736c21c9d9a62cca38e711f31c91843cd094131c5888f13a5552709385a2cd8910f14114748c4d98932a5dc1992f12343c312a78be24647d27302638879f60a4a46429762a6aa85da262c4599c22fce9))
(br 78
(k 0 0 0x0)
(br 98
(k 7 23 0x12a2c44892f29e478912ce22c51aaa1467d85f9a641c6785295619e86a724d4748a792f26a33c5f9070d0a72aa8beb4a0bd4bc698b12923a44893553412a3494d2144e5990a79d2c695e0d346d131920e922e51ca49331ce6b4b2a9e58ca990b26a32451899604959712c229a0aea78db1f62ac49d0d1ce21a9588697e5244b9372269d91d)
(br 142
(k 8 25 0x59c7da3644d3d1a620c3e89b166236b08c917e23649c63a0e54c8f9331614ec509950c733c5d8b32764f4cf2761754127e1fd1b0cf17e39831ccf5848f9331874bc31c41ce12962844593327e4ec69aaa25e4fc8daa60c2214cc84a18b11b3ec5893b4f56511b1921ec498b30f258426c578875d41288d23e5698d32a4a833c699610c654c648b10f2ba89eb0a2accaafa15654c31cad1a64fd4909792a8686391b0578691c226c39a3631c59a7a4ec47d5326623697883a92276b098d05a5f4aa88a10d46ca5)
(br 156
(br 112
(k 9 31 0xb0aea12223c3f8492665789f2a64dcaa8599c61a529a6b448db52fa54c4f941294870762364a94314d2945b52307b264255810ada36a98429d229abf8c087910a51859d231661ac749434f40855b51b5dc29aa784aac69b88f852ae650c4f94f26eaa8838b9a4699aea1c623651a4e2463684191f0ab26c5193d0e349c688a7043a3624c4f8a50b6478adaa65556511b13d1466056524e48d2b0850cf1e452c7b29e0335cd2f23e27c2489395e1742cc6709541c7488f45c10a26c5588f8f65343097f2a645d652aa12a9e84287a2298e08531c5195530e22c9fa1e033c9511b505752a627c2651709a17445d5525648cb683da7a43c2283d31c9f98d34c46c174b32b459424cc704738c2b4a3106634be89b26629ca992b13e25e8788da7612f38d2712f15a2bce298923e0d2a797d0ba41d170c748c0db6a4c09a11d227c9991f26ebaa9a24e6983eaaa4f4bd0a50da6348789f17a5b4b29620b3ac210a9b856a1e25ea48528f61e4214e931a56c2152b0a090a938b10c725e51aca236a6812afa48c9e9552ec20e29c57947296554ad94325e0545996109545c28c4925643c2bc3d09f0941042492b23eb189388a63841ccf21e718b11750a338cbd063aea18e4a9531564ac918bd34c0d4ad0352ed35)
(k 9 30 0x16534a11705348b8fe6344194a21a1b8e32fad28ad2821251f31c871a638c678e716229a2c49517e63429aafa6e22e978a0ac20a545c8daaa23ebd88d94d43575276a78da937236488da93743c1a4869551b42944294115a1b4451431c6b295e23e4ed330ab15a5348da4625e0be8d93621a95845ce31d217e1a62946923c2156d0692b41b4aa96d6d4a387195e117264ab069aca33d1b11b2824bc214af16525e33c5596758c214d31d251cc7051897a36b285586916cc787116518ea994771446c2942fccc90a918e33422ca15e87a5e6d48385286390a6d47491b45c2fd370cf5f53d05799e28c2acbf14e1ec4f8e70bd54c7d8528bf26c9b8ad09183089946c8f84495641c4294a0c4214a31061363c8528fb1d229c5689f25e20c4d9372bcc71b508346c38c4d88b09b46c5282d5b46916505d5b4d1057a3639c5f90713e47c9b91717a28c6895315626da9051c9920e638a095328e3451b1362367191714f4bc748749ce3e8b6846c8731ad48e927a69846d172465ac7395b1413ec458e909b2fc8f85ea0e25e4f8d111b28c538d355446c71962ba81f467a5e4ec5d49543417a29c8f8fb1a622c690ae20c4d82d1ce2344f8ab0a3a365287913d684a08438da554295071d22c445052a8e246b391723e14aaa834ad26842f57d03498d2be4ac8f9555956d2824345552f1623a49149c0c749c458bb1623e8b317e282748264a686a868639461272bc691222b46f5a510d1cc36d8108317549c458e308728cab057a1a9d897ac254d35))
(br 170
(k 5 12 0x638e907aa68352948389ba4e244369952da6348f949)
(br 202
(k 3 4 0x12f29a44c998bf)
(br 131
(k 7 28 0x21445a9e249ab2144f8e10ba7142c9991d256cbc893a3e0b54133a5845053316d51cc086389ea362fc6789ba5e17e0c75056d49ccc842ac2ba8a993b26639c9b8e3634504639372e651cb0a9243c1a5171136944bd8912f24e4ed7d)
(k 9 36 0x1a633d1f064ada938c98da28c3848997566427e4294b2ae54c7196322616515e429b51062cc4595b08547c6a4b6a4e34471a362daa18a9b1a2ca6d44a96d1d2a689201fc7d2151b1c612826ea69c23445d8e72262fcd485a0569c22ec519831a239cbd8ab1363a5655f453426c33c31c9546cbe98d14634c31ce938425446ce11ce17451a822fc1c2baa2616633ca98bf286b6864b7a8684a90b1413853308505eb324341697d116a08a337a6245885d1d2489810a0a3e1e4638af2164fcbe9b50e31469385dd1f25e0d68696d0e169436d1316728c38c51a4e8d86d9d223e99842a1e52864d1b1062364dd1f13612f1251307a0741c26344d8610822345f8a56a4a494317c46cab1a929a50c8f8bf6d424e6389317627c738ab31a2fdbf0a522c46cda8bf1b4254e32fa0b4452c224e0c74dc5d42bd1349c7189746cc69332165f426e42a1a5858522e35224e528d11460841a9131622ec6d8d30ba5b4599a503190a4787b1461843c94a59c598a1352104b69170120845886934a2da2497d4bc15e529d218e3441a442867a36504d69a108228da912217495018e4a8d10c71751b22633c5eaea694249c20c73856130214a10a2364a8931562c45eaea34c739812163a54d08ba36a184dd272269985292743c0d20b333c6d8890f23448726624d751652f42e83511a094488599c2604ad05785e8a099e4388311a24c558bb0ab5acb88b31b644d1b6141415b51b05a6c4c490f0ba5348591726650c49c638b121636c598479a54bc348950c21e43d94a14a7486d302384b088a9e84bca092713d29e8daca5b4c68504bc8b32ce8d93733a39c5f90f6149989e8a55f443d492a65853b)))))))))))
(br 105
(br 144
(k 9 28 0x228930a130c9d8b88952ec30831cad12a2a853a2e2ac43cb317e234e90a69a13a4a191d5245d56914f22626c9e93117e45c5d52723ac4842ce932c25435056a2649c578392d26b4c491d194624d114319644cc49851862bcb494d2c4ac82b424c69254589310c71942295908732d3904e89516621c4f8cf3425c434aea29a50cb89421f4388bf2b23a84a97a2d617e18ea6ab213ab08658c719ea1846a7230c30c638cb1662ac4387d3a40d2234678ab1762c4ad2542ac3d85798e4dc4e8870fa308ac97a47535043c9394723e45c448c71a41c85111a0d25983c986748350ba5a43a8d12b22c45eb2a0952c421a43cb12bc2c42ed272fc254590b11c43a8ab0b10af0fa4d49d2cc45c8d0792b415e938b32840da57a8e11332d1f11f32646c5f90f0ad274c30ac9792d258a3a0af69ccf036d452b49a87d156254c709c8d22b42b4c327a5448e96911a094ae8510da1042a89d1762fc559993a21c4b88c26a85085791b1d2254638f223a2c8388fa0a72c5390c22f4c5)
(br 150
(k 9 27 0x74ad221c448b497a2544c8b484a5844e85f8579d242cb09430e14444a8b32625a45e844a723146191d31c34474a7e1961962d89d169444b28b10e931447c992aac683707093a2925351f13647447543186a287099e08931c21c558992a24e98d0d15a4398b318a30c678254852845d8b106e8d81f48e8cf1c226c8518404fa4eca93a2f46889c8e926413a654448cf214e10e11622245526a6045354509d44c61a1e18e444588a109d27e0ea658bca3e3126793210a1884ca8a1966885a4851a2142aa94522444d350578a11a441865156274e8844a82664bc8511621c4314c72542764ca1e23e49ca79532d25849f8b318a1666795d13e43c2acdb19644418aae96224e9a8b28854f4264d14e423c2c49f12629c438ab1962cc13a3498e162c48ae9c218a4c83d90a12b1a4a10af16431d113a49116910e42c49a365e42e8b3162274690b326415e618b33a43a55316938cbd88da8a17cb08578e31622749a95528a584628bd0f642ccb0e90ab47c9f0af13a4d4504e91c62c2858b326e47488859c993443a4c531c32c5844c98ea488f9111d29f8438629d25f87098917a264cf0589d218e6294543c6d)
(br 156
(k 9 22 0x3a4c5332194718aa81ecbd46c658656346d4cf21e23e12a579ad19e0f45593d3543549e8e119ede86a8bd14e3146591121e17a3149e8b2b28c70bd1c24c8354749ad332094878c70cab28a72b40f415ede9aa2ac1295324649c56a6a23e6f44391718e1944c9a21a224e27c658ca3a4384591353143a50d1364c54511724e48c8889927a21e0f6629352c4264e118614e478539a213529c688952b427c589aa10f30cdb15f127354418d111f4c462899166384c71170e949d3b0568d518a4a9352b227c618a710e67aba0434af17a8d8a09a215e4390f14e29a62a9e594ac94546c6a8ad18d224634991671aa87843a8a2cea98e90e931418a8b97e12a8f88da824352711729a9b86a96544433c5389f4ac1229394b0994f4208b31a2534da844aea1543e92b23e3a43f97b48c1a45949121a21a5ea6223e11b5d4c721e33ca4863aba29c29cbb28a29665959059344da8e91327090a0e9234478499321ec18e4c8912bc2645d8c343c264870c52fc2ea18e4c95e214d50e133c254ac93e22453c68845c708e332c9f17e0aa43caf26231461857a36588c098e46c4688512a3549b965276344af1220ce1a4bb13d32c47cbf13b26ad08b101d12a0243549113e28e29c5f91b27618c6787521e13e2455d1a447d350a72c4c30cf1625144ecc34c4595112b479)
(k 9 26 0x24e24e6a9a92b2524132938e1444127355113a44ad1313545c3a51f15d46c0c73a5951762c4578bf2224d5310bf1c24ec5391715e43c4cb0a13f5543684930a43c429354347497a428ad0e935426e3ca9aa888795d4342563c8721c249d3d0bd18ab486912731c1a541093aa25a49aa2624e9883ca3a1d2222b48e115633c8e8d11662f45894d0d22626394133e8d8ac8e947c2b5170bd11b33c568d522e67c8f8b118e4c8559124886886386394e44c2c51f0fe0fe5f8898b14c45793a2aab496518a474cb04aab228674845ce91173548f8aaa9a12a8688d949614384491412244c93a2b2b28cf18a2b28e90f63411f2269aaba26a8b92311e46c4d9432aa49c49d4927e18e5441848950454493a1a1245786ab1aba89a93107491f2f232c45cd52225449d19e24687aba1d29e8490b317b18e4e9651366346289526426a63aea22444c708c32ea46c8886918e1245f88922e47c98b1213a868aea92474b4b0218e4f8b32d62b4859222d618a7494e0f24c93d0ad1a26d88f8859c2398748fa21c3a53b2c235450ca6863a1a878638a70d543ca498604349cbf10d26c18a36c508c31a28f92b2c22ccb593b0992fcb38ad44c47c50d2747423a47cad18a23c4c8b333c44c2cc588c717e644a597d32c6889b23e1c45651d2764dc9e9691991aa2624749a9225694d45c1412444988f2b4688b315645c4c859a7a2c423a4c9691792b4ba94e10e31ce946c32c538912c23a48d89310e23e4e88b9661c263874a1e1426788917e16629c4e94d1d21f47089b0f22fc990a7344244688bb166114345491d22fcad21545))))
(br 99
(br 144
(k 9 24 0x5d0d51666188514353c274a6a5e13a8692d12d2ba1ec4294346c57d850851431aa56a3a09b2d62acb894d3025685389b0b224c868ab0e62cc309864b54511d0c32747d028657aea4b4ac90a5e861842849ca78875d4952b42749b0fa4b41f59509d15a8d84291e1928e823aa495a2ac29a26c552754506d90a6586d8ca17551496865a72272618a2a3628ea188d93624e3a8ca94628e4349c8db29a1cc498ab25a0fe6191b2bc2149690d36a5151d14543ca505589b24e10c31871216ba856986324b095d2b24b4bd2243124487928a28e21489294a684e98614e8586a9565842e949564a694a604cc9690821f4568791aa514610ad0892bd3908598649c950ad15e0c86a8388f2148a796d0fa61420892312294390d52b26251d09d083354214a695a29aa286a89547446c7d0a3224c934450c56a6209d30c3294507d8c4a864bcad2ae2545148e95926218c9b9861066a88f8fa64897a1619228d2716613a6585697a1c49c9794d45f457c9991f26e4bc4a8bd034abe29e9ab52262a184da1e5f4af1475142bc27c9d0692b497856a8a4d42c8569aa15e288a712f1aa0e4b589f33229c2895326a2b45e97628c624439122ea12aca96d0874d44d5453242744a8bd15d3549ab429384e8e212a1f42b44d99512e27c318872da514b888914e28c791564c42284d847a4e6a84497a1c4c33a42bcc5)
(br 150
(br 54
(k 8 25 0x924a8e3474598474c930cc481e49560434849cc322430ce908a1942546495e1d43029a9c2192a283243287938487887b5241c4d9450e2107514c318120ec28d498946c6c4c092a444254e9091b02444e89b12e2aa93a1c2474850e915528a9385107233c888e123a5049105552719650cb289b1c2448ab0920d4228750ca07d10e938c33022cc479552862bc7489b25488ad221e0a99321224aaca9391129e12ac095508a9c8514c94c44e4124384449275a4b8870a724293509b6041a85512715e328488e24440ca8793208f224c30852ce43ce91810aa11474aaa1929897a13e1a4e928a52cb38b321423c9314e164bc8cf09f1269787b0691d4358bf14619e4a83849317a28842a9212614e3a9492161f4228510420d4ba84928a3c8712e22acc5)
(br 66
(k 9 22 0x490bd14e34452c5192717ce114f1cc17c5e8ab12a42c498bb166b18712860951a49b0e14c417c518cb15e2ac274e11662f4a190e2d21129c8792e226c9894d2c650c3489d2944e4348e92ba3144a8311664c49115e49c8918a4449c8c91665e43c8708c91646a5310e15c4a484513a264750310991651d0708c546cb094317e52483a8a08949c4e8931662f44c8c915e15e6293107d16b29c5189d0ab0c43c8bb2722725a4a505910e4c82c8993142f4b28ca7088d91f23a33c598c918aa281ace11564dc7d90717e0ab224478832d29391d2625145d87d18c3443e8e20bd0cc3492b20e194504d10e92bc384999120b28e92214a14a578711065244c8579923a4438e704136c42cbf1661326287088a15e4a8beb3857885a4e28c3c9712f254c4f92b2220488e14e4591125c4349632942954517e2cc24531111274a489385e9c2648229711c28e9c60bd15e5e4a49323244bca39d21c25189392f6543a5630792248889107093268831469112344a68c9122c28ca93a25ea28b594522253c498db29a838b31452950f)
(k 9 28 0x9b0574e124e538519070ba514c92364c8c31764c443c939d218a0ea6495e0ca438344a310e2fc5784123a23c6584928a4e4328e90fa44828cc938c50c12a24a4e4c4888d483195e7486187484a95e26c558a349c8703c98632c1543195e9a82a8c308e3a828e9a8592bc990c31c442c0495d5494bcd88e3352584a6834b12324a18a2a1e46c47c919d2444e12745e84e43498a3a44e55d20e0bd3851b2f22242f4952161ad16726eb2a725e43290b49ca08711271743a44aa220891d470b1217a3a43c9410b242cb48ab0ca9886587b11e36c4d89f1462f4990e10e124e2cc85a6a0c4b391b10e164448e929a4c44a9410654449d0c50628f67493517a2a8628195352654502f469112938e104a154889312f2194a28e90f26184a89d166594e31614741962ac652d26145190b1361c49e8392aa50424e9c92a689221649130a2cc5f89b1465c44a8d10ca1f48388f1411c25c4891412e2068a0af217a384688c54444e57506a1112447107b18a6048580d352534c28a32f23443d0870b20b21e8951125c45e93218a2447088f0e20f45e8ea1221946904aad219c8382106a5d468889154286bc93a02505a6b434a722541c89c93250c2a85b17e26cb8845624a5)))
(br 156
(br 60
(k 9 27 0x30c2b452936434688a30c35648894f22e22245cd49bd33a51c9e92329a2b45548f90d14346c889235d4b696514a578618af10e0a7264d10ea1223448687d26c1a8451175544348891f24645c8d9a109115e2b5d137a5d41ec488a309b21c990a3136b68bf354354851ad1aa748438d515a4484f84f8b221c254519221324d8452942b45f8bb35215a4884d06a194b688728a5742e87d08a1b4868438993447149c5187b1b623c498691d24a84aa362da428870b29a20a70fd550636943488313e4c8baaba20e20c3a8af114268650fa2ec45c41a8a1b451cc303a9a21b43e8521740ea6894d09a1744c89b1061f4ae8bb12a489c20bf2c62452712629cc382b54f0da30c0c8912bc3e9591c29a829461955254478830fa114a494d10a1224d8930ea2bc164e121a1b531093132332434a513106d2542294d14a5787490a09508f92a6d94521e33cb292b0ae1743287d1225388506216447c8b92646c2ca534952945dcaf0951b4254450bb4bce10992fcc5)
(k 9 26 0x4bc3444c8bf0db26c5184517a5287310e61c628558a513214e688bd069176719c20c5384e904c9c2224750559c23144d9871d23545eab214a8782caac87d0c621c59852b924c84c8c25b45681a4bd0fa21a529120667485b4bd0b2156529c20e126444a9a1561c23494d314af05e9c21d418a708931842c8a54c417c5e8c503a12b315311c63542946284da621947394f0331d2558d51861565e86195a22e448388ad1a21a42942c91e314a190759c8687a5743e8e90ba20e066568a50b3314950b31b459c6526a1366a86281e94a3a84c8332ce4ad4510c2ac4c832d2729457d4520e2628f9350f62f8528db10624c4d8a715a24e839c6b18314529c2878238ab07a21c0f4b297a17aaa8a68bd26447c555271c26880e4c54d42ca5ea62059314328cb11217a9a81c94f3447484293224e6a8b2a221aa8681fa462cc2f5311274f46d0369a22f4c3093a6a2f4ad03d031b325e97d36a3547d95501227c1881d16638498869042a4e1940f4e12fa354448b2314868952942f4529790826d42149529a12a6890d083354be856ada2cc2f55526a3a40f47498a0695e0cf53c9799b2a6624438ab2be504618ad0c513750caf889594688991bd14a2b44495d18a6a83a86aa5e1aa9e8978d559c2ca9798a25e575550d53a4594a549c24c314bd13207a529071360da0e8d10ea70829498aca49c418d129e15e369c60993441c8c50d218a264d0a1a69c44852a7a1a23695d15a1366a85d0a521c74a8a8d9223521c21c257aca1c2a6857a7a10eae851ada0c4448579a215e56870a621c449))
(k 9 24 0x648db14e2245189310e2644f893a6a534ac89a9311923a4498db2ec5351f0d112252c6d8991d25590d0a31561d53549aa4e1e4318aca921352b4478fe26c4d50b236444868a4a6261893883ab2214a19491d224e88a1e136354a59851b61b69a88753c30cb31550988a3124958aa9751e44a89ab021367489129caf8839112ac27d411111d25d8a7a3612a4284a91b6143a4b33843547489f15645c9993121a604bf0d15c4ac83322541352114bc90d0893844c9b108d8be3c8d89c611246c3ca3a529491d223a64897a621922246895a0992e61848391b3844d931156628388e143c079434a518621c9a8713322f221a4749398a4c8e913e35455830d350db4c4ad0870499323c9a910a1043596927a6889a8511c244856a820f22ac19c850ba3a443c418db19e2646a90722ea6ab24889588392711e1f468a5e52c4289b26214e8f86d95618647c8714125e8d8b30d51324c4bf05d9c27486a94a0f226c3a4ab0fa1a4498ac94a25e6d83c86121e8f870a6211e618349221325989397e8689986da6ac08ac84b17e21c4c52714a8b93aa28af))))
(br 93
(br 144
(k 9 32 0xd522c4c4af1d22b45e8648d5314208649a210e3143a4af14242c688b2137284a50af0951a23a4918514875b4868af49c3554d08d30c24e4387d1061ac24c6511e30c598291a24d8a287d127254a109b08732c61a160319d2a29711062ac4691710e0d428951146434a694a0b13543554325e1945393117e584898a315a9a93a15109708e27c4793a1f45e8c526a748b10e70f432d1723a30c2488719e344710852861369791d19630c528cf4b422e648e726e43c2464387f15e74865a9a14f32465a8633c478899b604d8d24e8c94bc3256909d0ba9a8650d519e4a89a97a13a5186a94517e5682b545083354d10af186284354e71462fc47895314388a51841a42bc3d93b1c625445cd508733c898c33251b0d090a28a6aa7210e12715e648a2a266a8c483f92a588648ba1ce49c978b10d532ca28f604e9aa49c899923e8354af4e41aa4a90a12a5189391e1c428a255273a43a446caf2844d5311272f42263e98a07d3a4314a11a22c48d9860e212a4e89c9623445e8c526c6d0ceab22bc1a40cab226c8e84e8fa6a93d262174d48718db22e39d4525a30cb104515e508a71453624dc9eb322ba544274538bf19e9a94609b2c4ad0349aa4745798525aa486a91a07b29a4dc9e98514e688e33422345690d26a4b44f8690e24a86894313e5347d8931b639c9a8a70be1a21b4af0b11f4518cf12a3281f4b127a4342e94d25a284c2ad20a26146a82123a5c43490a13a43c969791ce4345193710a2b4678a72944bc4690b1aa21c8b86a9628d86598a13a0c526c3e8ab99644cb495d3543154d1f61c68d84394633c618418f629cc90588e35149890d29a3ec6d93b1861b4ae9631ce4d4678af0af2545191b10a29c62a7210e2fc6589b9a149c2fd5319217e918a3061a5e858979f61b687887a9a26ab889584da8a3141a4938ca4b49a93d26e10eae89da1a0ca9885794230ce73a479)
(br 150
(k 9 28 0x25e41c4387d12a11b214690e714654c578a715633c15620e7390a4a93528a2fc6188d9961966299215e254d10a1444254b104a94311e57c308bd2a20d49aaca3842298110a20e34855085314149554e410a21c738db27a838592223445895317e28ca291b0ca23c7114a0654b12548f08f1c4518cb10f2724285e88566438d790be2ca689851420db4e4c502d90723c508b127c21ca719912f12a5793f21e2729b9530e228c4f8a729429c528ca4d4186939561074e455858a227383499e51491097945324619272162947091b1b613e29c5f92f24e518708522c44887111e4449d08f0ce4acaf8713144d85b14627cc310e20e4d4b107126a508479f613e4293f28a1b65349d88716248ca189b14e2f50f0db54c28a28a9a9392869b8e131262c5194122248c18a488b128a8d8852a643d2711121e738978e73244d4ab0af32c4d4bf0db0e224c588c91362fc5591b12339c5789892a41c7d93a74861861a0e20e658879f61d2738a297e20e3a4998912e21995152f1c4ce8b4a222166493915e111344588a126a2e67482a8af21e4f8a508f31442823d0f09f14e8393136c294bf13139c13a88a1618664a6e1a2678214a6a8a4e4444e912f0c341c6590b19e3449146c1926792f14a21c7d90f26a2fc7389f28c1b6538a127e1b6478af1920e27386493e2364d9350e132c2c4bf38c79)
(br 156
(k 9 33 0x8389b91b2f4314fb1ce348bf19e13e4687496519e5645f93d0c42f48d95914627ce31a218a29c688e311a5145f8b3164558568e2159664a5145434314d50d125439c11c5715633c19e88aca0ab1c65e8a718a8388da8a0ae299350ca1c61943f93519e314cb0cb3441544a91e26a288688ab1f64ec7189a8a220c738db095294d50d11aa2e84a84304aaa22945516511e1fcad12721e23c4ecc33541545288711e534850d54d423cb11634346285951115a3547385694a19e6589b90e24e83a7e08f2f41fcd52aa3149a85991a20c1aa428fa0aa5882a8be13611c2f55511a3149a8da5788ba8a20e4dc5994313615e478fb1c636c294c494e1a2a28e118a33d1b0e49e92f1262347093f22e2cc8788713e694888cb1ce29d5516211e11e12aca6b4428b2b6a057aaa5e89b1c26d46d0a51940c64a9aa0cb5f4528952ca6d4328d5534254538470ca629450a713b116838b31ce554ac89f0db314588629aa1aa87aba0fb355351a441c478a70c32bc544db12743c354fb12309546c8798a2ba46ce10af32ce924414e2b49593530c1ecd5106095244a50af53412a57a2e15a538af2be4c42f93f1ce53c658e30ba4890d0fa4ac4191711c3884a8ce28c2949b0a521441c7392614a4682bc9114626c538950952947f1a10d25244786d2b2444870c515e708528950ad23ca286d08a4d4a488521a6785297e24e19e1f44d8833545788506a5543284508d0c333c950ce8aa594428ba2fc2bc931511ec174e13441aa618db10e33c3e8a710a1c6434cb11e4d4468bf0915147493e1ce11e6190d29a11e9d8cb1b64c424e8b90f27c38c6a97e1aa9a8879c21f61f42447190d32c4d88f11a578a52c479)
(br 142
(k 6 19 0x3ca366489f1ce41cc08a333a095244ad15e12a889892b215e8686504514a348af13ea88a31ce2cc558a518a45c58989092524648ad354384488c9184524ac99d22228c328d518a344588a512a624579812d2c68bf)
(br 162
(k 8 20 0x6591319e17e9d88d2c2354688ad18a53421e6a89f961434314a71352b4658cf1629a8ad0b13a4508851a25a452a0e20eb192215a0f2aca2e2b23a44912f52429c9a94d16239c8b8bf2922b5310568a510e428511d22c483a3626a12244c6792b4fcb19172365a42294927a284244a51a40a53a4852d2124708b126a1b468a82282648868c3286294658e70bf49c24e4bce950439cc90c33542fcbc9811422b47489b44c98832d351422442c87129a23c4286a9928b853a3629a2863c9491351648b8a51363a48d8d141c9d)
(k 9 39 0x61ab2284988e14d46d8cb14e5845691b11e2b28b8850aca62888e71d21ce0a321caf90f2ae59d271c2a484d4872fc30ca793f26e44c5f8cb23638432885434c2821e28c9186b2a620c538e119644c79156060495154c91372b653c65ab26241aaaca4e0faa48911c24e893a162b5352d2123226488591c22fcb88c92927484e8af17a36cb298b2a638c5593f25633c4bd131ce3145fa621aa32c244e919e2fd0d0910913a4628d52e238464949079434850989d232470a3604118c2f22947912e2ac4785f30a354e92ca2bc1e4c31561fcac8a5144b48534e74342747d0551341e84a82a174354ac89f2aa1c8e887489f2be33cb496521a074859aa4f4558da0649109f0a4468254912842843504d9d2294ac9131861542888d1142ba3c84d922428978853845e84a98a16614c5097117a32c478bf1c6104be94d0e943422c7f0854f42f45d0ce1f41a8450c29224a848aba2d25946d2aa1d23c871879154275791642441642855d3a4b2969072435890a11c2248574d5525110912ca09f30c42845156294659133a430ce710e2f442d3119e0aa85a274568e73523a44b8591261549106a1944386d94a5946288d10a1147903549d1373a443ab238c5e8ad4d4284554a517a2b53d0421aa3a46d9133122f46591b26233d0d17e124b88511923881e53d3455104292246c5684916226c5f8d1192524348e10950d2094688450fa1b49895917a17e52aaa1d224421ca889b226648a535449d69050d07275350bd59467a820850e2244688e1274da8651921271924e9aa5946284e8d51893a53513512a3c84d4e119286870a622928b93d19e29461))))))
(br 162
(k 0 0 0x0)
(br 81
(br 144
(k 9 29 0x938ca912618e31b66943289d97e2344398515612a8d85088932c2547116612a7482ac9d17e1746786195a0d4598392f29a83e8688c29c8214e92f42b4750bf23a44c4d8410855649a93935415e5098a0ea32c49cd50d543c5e89395a2ccc289a99e21e7d8508468c2628438a199e19e3990f1f654c850a78ea1269a8a79131265243f90b24e6a9ce17e32c618b319e2f4628a21862fc4586193a0da9794323633c950cf09530c8691b30a21c214752242cc2351324e2ac988d517e7181c642895262738a721e6148d8c51964d9922ea2bc4292d28632c7484485e8b319e30ce75c45c4392fa15e8d85590e2ea4e8a989d21aac8c51aa25ca513912717a31461889aa69a91d32a614a489b06d3545296232a9d91d25e56ca79431426a91330621ea69850fa29a1866a95e2b644c57a6a19444c850c329429c6a9622866d8648a717e3451f08f04a9aa23cbf3147d89791f32c2c46d89399631439c989391261d4bf4340cb2bc42cad11f36c7389b3545292d0ea2145390e24e24e9a8939962144a8bf0c91d4b89c60af0c95452f46c15a648d111a54c868d525a1b4ac85792a26a6183a8c32841b4c50d12fc234a533c79)
(br 150
(k 8 26 0x13d41c91b164c49593b14e26c26d2f28642c878b319625e39ccf1c22bc23a2bc4ec9d222838559c22cc15e53c9d29c8586188f43ca986189d1d232cb397eb0829261849a5e4e8991b62845e8b116633c5291d1ce438748e751c32c578839864c51f306739470f24ec8e8c50c343c8591f1c24bc2f86714e50c8389919e324438af1f632d2704bca72b653ca09530be1ad270939964ad470c347c4989c92729e54c8e861a5e47c4c88531411e629b624e32d0b11d24ea1832c64a4e7084e44298a254688bd1326243188908eab65745588f2ca11261a4e50c384a50508c90bc4489113253850cbd21ccf09398648ca094b29e53421c5ea5e1c44d9433ec2bcb346c4488532c7393132a24c678e106a5242a97514214242c6da6a1ec224752aa2725285293e14a4a8688488d13849a8b10e25e8a4989274214708ab324324b30732fce3)
(br 156
(k 9 24 0xc329a7089931430c30d1b2da678cb1c627c738870e30c64ec7088f11639cba89f1b6588bf1812b449c91a6a0c3196938bf0ad2ea5791f0b156449c9913553421d2b14f60420d1b18a1ce4d861a466a86d8cf13e32c534e743430c094cf1d238c708b119621ca502e9c221cd113e2344921a564148534b295e3849914a1323c84c8af3141c2628bd14a27cab0264cf2bcab85511e5b4d50bd14e2345589b15a738264a52fc1e4e91662ca388ba8a195e4490a0f212a5787113e39c7183ca222cc558bf23e4345ea6220e14f1624787366422d0d08b32cb08589c611633c5294d47c186cc9ce186558b317a11e10714e618f21326592b10f434439610b138c49ce71562cc5e8554e31a250c598cb19e21a5293518a19630cd51074ac670458cb49c8693147d870391aa5544590f0cf1e4a98fb1b612a4f899153222628a993529c5986a9c639c08538c7093543cbd0b31d2869315441c6678cb17a234434c50d1384435311561aa8f8065731b633c568551060bc448bd31e39c53a6a10d47d4d1114cc1a22f4738ab12a50c4d93338d070d52fa47c44a462cc4bc708c526ab095e1962c4558ad0a699e5e84a94a434688659aa3ec41c93aaa11e7185e85e8da2c45690e18633c658e20c33146788311a21471858aca2b4a716629e262679471aa4bcdb46c91)
(k 9 29 0x979132c23843e9861e5350c946c41cab09589b15a52479444328850888ea2142c224a6a6585591b11e8f89a8650aa214888c21927389390f10a5546d81e48590f4d4a1236444e315d12f32d0d1312ea434bf14a18623e49c89a6a6a8710a504f95e29c3990b14721cc091f1b622c529964c830841c4917e26d5d22636c478e70fa5e42ac7093b2865846a9112aaac8a50a2a084c966136588b685994121e3848d9132a23255d23e1f4868a8a9a604529a220e09383e9aa579322ca6184eb521322c268a0e55c3844e92a15eb48444af0ba508254af18652886886a3a4c48898a1a2275890888a25686297a26a59aa215530c5797d3125a49e96111133c344e31662f486a1e1328f82645699e2f4619ce0af4744e8b318a5545891f17a5358d24430c9a9271f63547394921a504588851662f46484e9964ac504bf0bf47c9e90f3a415a6489385f90f3549d8e72166186523619648830d35276a690d10a17e5249b04fa827086594329c89))))
(br 144
(k 9 28 0x449271561ecac8448bf0a530c2b52716611246ccf5d432823c8daea6243492a2b2a884491b26c214568c328410a569433240fe8db0a27246893861a3625e718b330a33c214c9142ca84e9370f217e64a6a2c22c23d98a0c546cb109392f12d4d4e3044a6a4e8c32362362ac979273242747b11e0aa564a50c93142b57d016a5e294649392c22fc8fa1a11a2946508d18a27438d352c418c4347190a689961271a43155909b07518c9a87f2b23147906914ac4834b1a1b64e83496622e4d497927276474ca8e31ce06d194bf31227432d3d0e760c1ed592c44d4ac94930d4727246ca892f2d26f4ca96129230c468ad246294be9170a14f42891d31a27430b3212a1621164d89319e30c33c750f6214791392b44e9510c2294295893444743c92714a0748d9891a22fc9e9350fe1043e8550da184468650d24e45909aa9e564a890f21a52453c86a4e46c26d2f08350c9b868a3e1365993b1351426184b842996b085994d2b413cbf324d502fc659aa43479112614c68651f626c5e83092a4b43546d08d314434c91371969a8659562624e89e91324e4dcd492d21a4bc628b317a6549d90a14a32ca18bd13630c9686aa6a1b44e83e86a8d243c9d9420f2989b614d3249a89a97a19449c8994a30c534950c93143153139ce9)
(br 150
(k 9 31 0x2542545fa1e3a4658c90384490ca62c9bad23a47388f12621e23643c692f45987397e3244c90a0bd19224c659a5214550850c343c750bf192aa83850f5845287d89b98632c7398a26e20e7193621e2147094109b4bc8391f24647465a6621e9a8718c310f1323a46d923196b0868a224c48f9272364e81f6478671ce44c4f91f2465e91108d87a6d8a10ca0e118a2cc41927214cf08d88d97a314329114e4c3059074584224c3162284628cf1ec1864aaf2059384d10709a2658528950ae14c4d8b126e23c618c51a23c8598cb11b5849906198a50c418e113624c3d89910a6146d8cb3a41649d11f13a9a92211d26c938889c613633d1b29209147c93852a7a36c4394906e708489d2292628c9050ad2314324bd1623444c935124ab16924e2c4c489ba7226a7488513250c444478e9244584c90a8a4e55893858aca4444287314e4bc2a9550a723ca399617a5845592726c30c8f90f6042ac254af9492262f45591e15c4291f2463ec4998a26e23cb312323e49c36d372fc4453111133c8e834a0e57c8f9730ca2c49394f26224cc50c318c418fb13a26423e679c2344214688c532c5a5710cf50c186508bd2e22742f5391323a8b485e98a2a8618cf10e4f4b31271a2614c48992be474a197155447c2852f36c4bc9b46c13283862a223a49d93124643c8e93939c272244214890ca5e8488c65c43c868962196228838d16145989387930a6785593b2a22cc67af20ea50842a9217aaa87391d2821945989f19e3843c9491622a87093a06333c9508e9969a8bf38c6d)
(br 156
(k 9 27 0x588991366a8732fa23ccc9310b6a9e49c9b94d52461858a361645549894d254314e111b224354a50e7196868a38d538c1eccf1352b426c9399933a5f49e8a735238c3d8e10d512629c479621aa8d8890d5434148b2b7a5b45694d3444345887d058ab25349191719e46c5f8e917b264d526630c4d4ad14f60411e24c3a9aab68c09552da224ac8522362c4e114f24e384c50950953547194aba815a3497a34444a4e21cdb19e7089f1564dc7f0d16d44f4e907f3ec3c8bd93225e9988d0d132c1fc718cb29425e49cbd07f33c9b88d4342f4719ce2ea25e938889c6584bf0cf1ce224ac8cb1d22342090d0d2368718bda4e4cc8b96124653c86a1e23624e3690f4ec1329388d0a532c32ce93545986798a1c633d312140b414a38cbd16646c6d8cb664688411d25846a868a9a2c48680681c9a21866a89b0951aa5888698a0b23d8628952f4254b30b2b324384483d2b43447d11ac682da52899694628ea089294569d50ca9e85e82f4ac9c647c208db262b2868996584a68650833541567192a14a868e90cb3145990a0628e11324f4288cb1a238d990221a438c7505a196b087a1a26a87d21a23411c950f2aa84bc6da6e3ec2b8314c34445986349d8e130d1b0868d14dc2991b19427c5299612f2f56110d12a7485e95a15521c73897a1e4c48890d12a6d4498b31627185290d196428444ad0ae36c3c83f0f6584cf0cf12f3448f8db26e27c5894d18a6a8aa24647c538fb22e33c559070ea254598c54d421c6a89d82a97a544c09315543287398a0e13447911a0f232c688e31b65048f8ab4342f46a9323a43443c8511563ec8b88910627c3389b10a38c7492a1863544a8e90f639c7d99d11a154629621863ec6d9611d2264658ab1ad194468e11272153d0c517a598688c511a2cc4c99e0552c463cb198a2f5351b491)
(k 8 32 0x9f9472824d49993b2462aca192f26e1aa9e85393653426a6a9111594dca08ab41c11e6aa1e24e4188e8afa224c43a8c339c3a4fb13d36c29439095584294e30a118a4c4a083914a0f4c49611566784343699639c9b9332644d43a4552b426ecc91d29a2543150d2822b46253163408f1645094a1f44d8830ca4dcb086d1aa254628ad1d2428434a523638cb08d525e1e4568628cf15a2aada16115a618cb19e59824e88995564918c30ea13230ca518a5547393126a2b4bd12f159354838e128e2542a9331661aa9190f11e2149b91b29a6a4b488ea1a0f25694134417e889471664ec8985fa6230c32cd8922262a69410a0a4664898898a4636248a6a1135846183d9aa294489591595347389a9c65f432cacada3a49b89a848ab2385410e9434555314cc6b48689546c3242f662c4dd1330c2597d41c478831362cc6d98512a5b4528851d22647189a97e4350f0792364cc4c9493449d))))))))))))
(br 116
(br 133
(br 115
(k 9 26 0x1451172ac6286913a5648894113213a588a71c2354ae85f85994a50c294a312726c3989096d2f44ec294bd4c44c5230a5262888528fa28a5386a89d21e1fca79593325949895328a29ce10e10f24844c98a5a857cc399926e4c44ba4e4ac8b94d2462a49105494a384be897122564498d51213142a527222b4893891262a88be2ac9b9650fa2443f89f3025a4a293521a28a989411452fc548bd14e2629088882d426a95a22ae8b5a8a5a4d514a0ee3e8c526226ea08598bf4842fd0d1372f5271210d5385232ec484a292336c28a43c9b933146384628ad1b629c9193a14a9087326a45c9899216518a2749093d192468bd08f2d249c879626081f4c111626222c47aa611e28eaea4e25c2949d1272ec86827a5a89f2665743d8bb29a4c4a19350fe5ea421174f4a195d2922ec9393313a8785284d8a394a285211324ccb290d17548c4854d1225a4d51711c22944689954455cba8d51355c54509f13a254c913d2ba22c9a931444d7)
(br 107
(k 9 35 0x70a369894727627ca997a29c658610fa51569132524514b11374344994d1374cc5351f12a4d49186a91f13221c8b8248870f653c418939360fe6a8bf46c4f82488922c35488a6a16b46c8b91f1124cd990e129432ca915d604918a785f94f504b289194f24e5f53d16d17e61898afe57ca189f2664dc8f85fa92186a28a488314a26c4f48b2fa47cd514743422c868491aa9a86a83fa364344c899b265fc64d1f32d752d426245c53d8923e09eafa5a94d54c8693311b5743097a4d4b0945189342164d50d290848d7126257490865a821aa3d88b0d2384538be9b62344994d2741623547096a2942d5350ce5348b8db2d2274998932464882f49b9170bd2fc274992ae1aa8796a5a4b085f13e5982ba6a9114f42e91f12a484a98bf14a5842425a92723ea285aa1a1aa4289e93b1c229c3490d2742d5310b527c38491126234b489729a36c7919254416d4d50d1222145a95d10d2c42696510d4cca193117d2ca8d832a7a1869b86493a2420fa5a85ea62594a491e08f4c423d0d27a4d54d0852ca3c98209b9271fc4dd1f0a54343183f11e43cae88738424e5a8db12a1f48f9aa5342953513529a908a0a6614e434a094d26a9185a85a9c24c5110a523e61825d21246246af90f23e3549993529a1529b854b0e4344d5512f429e528c323e524b59652464d4999412222449b8e11a435443c7d28a244b59311c2504505230a130c8892629e28a5f9372be47cc090f30e5a42a44d8fa24e4e94d26a19c999232c44c48692126a6097628e10e8888d9862445750d0b121e4e8950ba534112938c317e43ca688685f89146cb151446854ad21626089314d47c2c47093112627cb098511a5948895510a2448794d48c28a5d52723e52c8b9554d410a4eaa2484d308698246ca296517e294cd)
(k 9 30 0x10d1510e15f4909351565384b9210b494a2344895d4c4ac8b11925847089f45c14f29d1f5144448f9212664c44d97d2ca534a09351aa294559460b15148889e9aa45c469690a55442d4a70a2a625a44d93e0fa535611453242d44da422f50f0aca4e3242d4913042624448f94e45c5a91b242156a699a16ad68a50ba4cc5389921e2b26a9352d24844689097a939510a52a4518a2a6215c4f9610a32ac2c4c10a717c348a291733417a4d8bb324bf09f32e49c22e9b8cba3e5ad3528226c4791124214e8d89aa7a2946288b89b19621cad95f11e22d5513d13e1fc4491115a4d49796a4ac2946688fa42524a08b52762cc534a092b2aa2d5372c226d0d13d3540ad334cb92b12e8fa8a2e22ba9385aa7a52cb589babe5b4b08ab12b5945245aa1a2624dd1f0b54845644c4b54d424e335510792d490a7611f1265a8612d252c3c9212624b8a4921162324989712ca5a4a88ab2964d4a096114eb184856327a97823c4d55d2d4908ab192354b0a2e1410f29797124e35464866a6e4d4959215142ac672fc2928f8cb9612765ac8692b27c4d97661847cc304f98910e5046196215c2c51b126234bf0249622749714123c27c7d09129c4c4619514444c4a6898a228782fc618690ae17d270fe46c3d89310632c5993f11e9393508f4dc4193b11146c4b9692a21744a8b314224c8710a47ca690d24251c48461a2e1f4d50c30c34d48d9411aa4449d88f2ac13545c9121e5046a88711e2647314d0c3444cd13115d43c4498527a5945749386745c658651563542a49714943432d5b13153427541065a1a4c487a3e24e2622e94111f12c49a8a21e9591b384d31452624d49195527a5f4b08d51454341768f8a729e9b851aea4448d89711f4842825297e11f4c55d048848a6a8f92f30c514709360cb3846189145c2fc8d8c90fa2f4878c3304db)))
(br 115
(br 134
(k 9 28 0x518ba8fa24c8888d5043088b26a2fcc49521122a4a70a92cc4a89912d2c42a4910a51466185e92d1542545f8da2a230d2312e0d253454a4212a4d49c8bd32a6143b89b29e2c4228851325087907097a264d50c35741b422cd512a4d4c90ca9212fc5293a282a2849c5394a28ab886d13507d244b112d4441142446327424e9c92135424e648c207b2743e8892ca4d4428910d7294588d5384384ab1271274bca2895a5a6181f444921214bd0a51622f4a92ec384b28384a91b61ec4f90f2be5b4a1a8a3245d859a4e2fc384af0428fab4870a4615e9a843d2d2f41f53909130c2152109a8fa504d5061444c70aca8e4dc1c91328a4ac9c89ca5e186265410619622584c94a2562657d0c32ec1553b152111654d70618366243185f8a224ca189da264bc63a6a1754d57112d15960d2314525a55826c2a8bb1624fc4d52b25e5053906227254858b4a25ec686133265420899045a6a26d2d246624b89812f45c52105e98328e9c85512e654c49792e2484a498d276276ae89915f4444bd4112727691981354b5)
(br 99
(br 112
(k 8 22 0x2d46289511244414624c44c6b10648d391669a88505f27413a2a45e95b12648ca1aea4bc9a92b4f49b26d13146564aa88310a2cc26d170ce0b345c9d11712aa4864a8216a19c8f08f22e5049386913e3245e8674c55d05d913574418919664bc428a315426c9c826aba89d1528ba7a578618a9246a68176ae95525e9c86713a16ab189943c2665043ca72256ae8c327a15488ad23521322d50f2fe57ca181ac5d8c526d110a35ac9396709920c6a53314f4bc48cb310f0be898ba849aca2d54111130c44444a6a2224d5374b44bd45)
(k 9 29 0x26ca38214a0ada043a429a9411695f4bd28e938db0e624c2aa305273240bd49d2128e4cca096925643da910f07d97a5a8c52924dc9589d192ac88bb0226ab2859c6490a2d49a8931825043ca62192968b689d3024acb2959244594245312665c4a483908a5049e8d50d25b442969302324568a12b2275111271424bcc89812f25a4a49712b25042f96711e244959651aa43c7d0ad92b26c3d90f064aeaa785e8e627cb287d26a242438c130217a9689314f2b28897148c2f4184a9142174498911313242bcc10fb21c4e8c09aa182aca9a09324e9695926408745c4e8c119226c4854725a938db29a2ac4994113214708750caf88f17e3ecb2b2a5b4a693d1274cc2d53530264c5096712756439a2213662aba26a166978652fe1824795905797a2eaad8670be4bc598c145c4885a8792ce888af92f25a4c98612f30c548912662d455941132a2844992214ac8ad0f20d61a4c12bc2f8932ba17a4f83c9362423f9650852a44889393a26a5a8ac8db23c1825e87f1744d45aa8208913a24a5a12d26a5e9694bc30d4501fca913aa09320fa1244d97d1822745a89116617c4998a12d49c4b4c529a50c3f95d0694d4316ae92224c2e8c915d59c5757d1424bcb4a222424e50f0790792d44c8bd156272564628992ca2d44d5552bc15e9a8b50be2a89c8af5042ac5689919c24c9d12f59c8791135513))
(br 106
(k 9 32 0x61059a429a89b2bc4846d256214918ca88527e4bca39892d254c9194d2ba4ed552ca5b4ac89793541c45d0f0654bd28e579bd14a9e88b8d712651ca68fb1161923e9530af4ec9590f2da574489592464e94114f1172fc9393d10a564918d72ba5045ea7214f2bc6b8b34444d4879111ae2ac9194127a574429c25144dc1b48789394926e5645296d27a888af1274ec9d0f21169a84286e14c43c9394326e4d44f8bf29e26d3908b60421eae8fa272b494515d41c274528bf18a2f4574d726614c5789b484484a293d15a14c9d92722243d2f14926a48ca693310a504c096924e1c29c9f65d84e426d1737a49c485350555a44292f08d24e28ca52da564488b1166594568992825791128a898a55c49a83914224c979392461f470861112246488b8b2a123385492da0a34d4b113227ac4844a822aa2bd8d0919c253d590d741c35d651394ac2cc5589313922c5698930251c4e47931a275132222461162fec5851a7a93851af62461669aa9627aa190705753c35c479572865549188627a2f49b18b2f62464d94f484484938af1c2c18938a3246a38930499669989a9f65641fc4589311234290a26242558578d72923ec51947126654c095928626d6512722695aea1c25b4be98115a554c4a7613b48413d352ca564a092b09b44c838909562424bcbf12151c9fa8a10e18c4d4ac9432564f52713223c9b858a6628c3853928243ca293b0d741c4d5131132ac4ac5593611327a43ce124c49d471a113651d21574b5)
(br 155
(k 9 35 0xa397130ca558c15d5f2a60faa785d0d227a468b1af22c6aaa6a1862955129e1ac3e95e50caf98317651c4e9330fe35cc90a7aaac089d95f49c5c4a787da965f4a993b31a604999672a250d3129290890a564e44c8b11c2564a096529a2b227e5d44596a5f4c089f29e2726b88d32a4ec989510f22446649d085304648a893d16ab88649274842f54d0c12824a86193959417a9093927e274c509097656c538938d715ca6890a76146488329c22b461a6a91817a90aaab4830c324d71762ac628b511e9088513b51c4e9391322c4b28911c2564a6941574139554b513d38422c558b32c6524629521e453d4d13d3049d870a62282a185a8e12444f49d242052cbd6843493d484ad8c1171234589492824ec7095927e296cf8914d43045f8478c130c5fcd71161c29c92113a36c4caba17e30c599928b81925d8b511e2144ea42a28665213422ac959832a64ec9788512223c4e8992ca5352d0384154bd5d44c96a0e6aa8850b5314c096927654429491116122a68988b32a4152579b60ab1b69a9532762845988f2fa28c6b89a98657434a4216a4d45d0990c52c5450a31332bd2d0a392d2bc979453244b49093a0a79074853524e544ac98d2f655cbc9691355d49989091e4bca685aa720c34d4c91391744e8a6a5a25ac18ac935554c144c1c21f4558871165942aa5a1c24b45f97114a504c096a14630c568c911e55446a625642d58d0c90af2754d0af2626d82fcb535c16a6285aa6a5dc9f9271c25cca79312b2274a48db1ae2b249cbf244604b189f17e5dc6b927171274a094f262124bb0438af0bb1624892a525690568c92543684516a234529712825d4ac90a25a4d4568a110a234ac9514f511)
(br 162
(k 7 37 0x4e8e126249cb289926a1cc478ab20e244a38b52822cc8993523d2116614c3092b26629ca912a43c4d85d2a24fc9c92d0921543c86d10a2442943f0a741c43cb5147274288529c21a4385272b21524c8909926289d86514a24c4d8a70fe53c4f89911e4c48994726a6b84b4589632d49588f0f25c43492129a3846487330c49cbf)
(k 9 27 0x8884e8518bb12d314274bf27a4c4a0b162cc5e95622236862a4e24e8787924645c12a5593529e4c4938d717e1e4aa84d99210a6299948421448ad24e444d8b1354c4a389d27e4bc4c92d08948462c598a74f42425e93618a9d862d1318a7085e93328e4852b2ac2acbb21e48c9395517e35cb513513329a9893927e2c4a19072564ec48913132384aa92d28e43c919271ae5485e89789c9351352d4a18955f4aaa2626a544a49652aa4f496a0e2fa2bc58969272174a1a2e15415d44d3527211c4a8b50aa314a195525a48815d4d48d2724b4229752ac628d2324878d724e48cc11670c117a4cd132ae51c5453b14e17a44d4f0c12fc29ca68c3484ad8d71312424449695b31425a4858b2ae51cae9990c34446094927256c2953d2c629a9d8e11ae2fd0724e43c9195523c2625e8538bf1b650c8392121e26a6295226a9d85e8c19568984d8bf0a322c3589328e2845289728644cae8552a26b85f8f211e1569098614d18a9190f15645c910b14444b497830e4d91e52c1b89691655c9fa4608f45d5d17d57c45cab0a3ae229d210a750c1cc618e12224b49d9472b69a82f4e11324cca38a50ca44451a1e12f30c9896324243ca793513e12655a265a8898b51c24e8ba95d2724b4c486926a21c9d95f15617a2ac498bf06923d2118a26a1cc9693109345c5554708f30cada2650c2350f13a6080e645cc10c657ca193b35c9789798626c708a518a6485f55b30643c35c61a224842b661a262b2998c912f30430cad8ae5cc2d93b2864d52712d29e5c4be865302594a693d04e9462a4e12b2222ae8bd14a30c9d897a6a55c6096927217e32521061a42988532ed53))))))
(br 109
(br 139
(k 9 27 0x6382b4c73253509e93b1864d4a11061b45f8ad3543286494a0d52bd1b1132ac17a2b446a6a29450cd50fe4b85793609a94a2b4691624c45953d0a55344dd5917a0feae9414e4ac93d1966f4509651ae294b89492822544c852992226ca9112bc3253b0fa244ae90a18615e639353842149098a11a0d51ecad14e226559590d526a2aca69623144294122223631ce10da264d30bd0fa3f9131ae66458931294ca9432365242f63297e58442817e9c94aaa898b122764c4b18d729250cd2995226b885ea4234c5f4c712a1a14e4c501eda12f46289b94a5c448855a822c53513326e51cba91b2fa5945d5810bd2943698d2da524988b11a62b4ca89c92a4d4e11325480d7554af3121aa9e95d116908d327629c70870a622644a8c52b2226a084c95a14f31d110a52a45893a1594dca68aca6a26a6383eaea08d1a69b8c76a42ac639921354dc324c7276634b4b2a1755349a95d332988638bd26e1952113512ab089b89eabe4786988f1522ad7d09112a8d86485e98e585550c92b26f4489492724284dcb1236628554c9274c1)
(br 136
(k 8 23 0x18a518a6986578d517e30c5689b1925645e8c52ca41d2f0a135cae90d0af2d2634ab8a31c21966b8c546c4bc9aa26186384d35449882f5530e14dc1b535236434658b117329ea18ab15a1ae4d89b89b41c41cc30af0bb4d4538bd14f50c2bc9f13641d2f065aaa4e88384f86726629cbb3142bc5e89b2fc1868386197e69a5a1ae26e578bf0fe314a895722625c69aea26226a34c31429ca13844389b28241c4dcc30d359c5f89b95e0c34349a86d4bc2142497a1322bc24abe13629c7093a18518a99a1e26a314fb4b4c7)
(br 145
(k 8 28 0x9114941d591461fc9a83553547c9790d0f2504998a711f4c43152d30c2454f0a527442820ca787d33e5044292d2ce34c9997630451a760fe4c5750838bb30d210a725a41ca906aa0e4d89a95912229c69899266504a788513a3145498e4fc29e98a1e14d25e2a69c90f30a604ca94126a6385b49c85da9e534448953026390f2b2234aba3e4fc7d93710f54426a9c89a94e53c4ea0e26a9e84bd2d2925049a937434e10a317a2949090f1512822747f07b57c295350bd23c2f5330bb14e4198b0a60893845086512a28c4e98e25a544328a526c61c998a50a9504cb0a33544689f09d0d532cb114f3244d4589652aa6545d93113e608214a92fc654a884a9922f4a08e107f4d4908d50a316220e479762422eca517e6184888517a23cc086517e0ca308d51622944487f264d7)
(br 151
(k 9 25 0x13741cc319251465862976196299610a115c47cd51455ac5587f0e123e4e86113510727c7d955276a7847c968a91c2554bb50425c62932272998528c12fc3842e61c25597117a8f8a50c615c4b9552c62fcbb27630ca71314f429c908c328e25c4c93b13643d0d06594a8d82668993b17a9c861aa222636861a621564dcfb0fb43c47c9915226aa089c90d1524c43ea362aa3ec850d52664e53d13929c1c24891b17a122619330e14ec2c56d2c212a898435351b44cc7da1e968ac91312a4f48d89e9aa2949d0a785526ed29630d56344d43e8da156b691b15543429e9a94e14e4e8a6a7621496a425788d91f18a6544e8912b25149886198625453d33282194658508928f8970a723c2dab48fa12d28aa7a3614f5148911b5849e9c214538432a9695917e8693225a608624c348425490936262be88f9aa13525a1cd1f41c2f4a08a993235429ac9939244284248c52621846a8fa1862a56914318a4c49d14526a648a0afa32a60a263122bc1f45d9c23549093143cc7)
(k 9 31 0x11326e6ac1954510e5495127208b5146390a2344d8b115a1525349507d34c51ca311b25c08d1858b13a1168d97d2bc0ba8f8a311a2c49f91313e3689c8969aeae93d030a5a2344f8b10fa5950d057cd722c9e90d26e5282748f98e838659f655429e2a4a2a5a2ba9084b4e112d24221cbd1aa234648c50d72d60fc439312bc314a322c35d770899ae9f8869211125154710d59c29e6aa860c944d071562d64b4bf14520ea08908e129c2449689d33e2942a5572425142a4b108d1f422d5f28e152515070d728c214c115d121234c90bd2bea1835c8f15e708478a73151b12d17a7d8589211aa4b47094328269a760d72fc8f8a88e12bc28ccb1a625a2bcc70c52444eca28bf43499038451a5a65ca08a721a4c4bf8fb1a69d846cbb27a4355f17e25c57869a421fc6391f30c0c3514a98cb14626c9e88f2c223e8686baaa6154114d226878c517e25c539211aa9988389ca3eac8638969ae25cbf87f28e35437aa782f98e1ae53caf0ca192448ab27618ea286387b28a3f8184c72b46286b8af3543c86a98615a4f85d94a13b2f4a90ae95646a4229e4cc53c9b9ae5449c97f14a55d0d137137485310c11861fc638912822642bd332fc35c99a7e0af31c528578a51622425d8bd2b26a85e8d53ec484a70791aa518990791c2544698b6945242384a88da968a2a8214a44c988b9aa22fc519572ca565371210d35148b0ad1462ec5f88b12134c9995727e54452aa60a12bc534bb0be32c5886a946133355531f628a2b8a713738418a9c86931c5149b8589329685f91628a2946a8ca4882ec9119631c29d2d14214a838492ac32c4b43845f0f261cab9391464c47d98e14e5888998a10e5e89c95e0929085e91a26e2f4484af18a528bf2a4264a293925a1aa638564a8922294e106d3245ea1a14228c224af08d22c488ad1a62a45f843a9e1ae998af8c921a4989b9762265589b869986988c51372c4c147d35)))))
(br 112
(br 107
(br 139
(k 8 24 0x21c4d96a0da4984c96634a4f8638aa1534e4650992bc4685089e9525e8b115d2725fc47a6e8393d2ba2f4699331262cc9b86526a1cc538a113927652c9f23e6184794a12324e5949a84daea5a84d9162f42d93709b1162f4a18b12cc26c4f986224d5052a6e31c6aad2152152639962d648ca789ea922bcb284f49b96a26e4396333232d470aa0ba4898131a2baa089d9374444f531139152328b894a0cab488892a8d8548d309914264cc71412bc5751123e4c45d5371395942d51b2142ba1f4b50da16a229310ca254428af11a29c528cb1524e8c9)
(k 9 30 0x1371861fc648a52d615c27ca09672ae2ec2e89910e6389d1aa13527ca8a0e23c57845a9e24c538106358c929632c578bb126a085d98629c1245354131a604b48a56a4264539531765085a8c922c0c354d351163981ed734dc2bc274bb5451f10727e4b44e88f29a21c499371362bc5394f262aa84f830d3527e4dc5da4e5143987910a2744789313512ca697713526ea39315749e854c4f9512969a9812d21e44e864a7e18ea294d26e13e538489865750d03c95130ca38cb15e26c9fa6614f19630c418b114a6bc6492708747c3f93f15ea3a3618e18613e9894326e29423c4f8f61169a96a25a51869a7e53c2d55f12d2bcb4861aa225a42827cd32924d4c69572d25444a8cb1923544b8a312d31c5290e1372d4bb26628649a220619764348f17a2cc5fc26e9696a888a914a1529a8a889ba5a28c9c95e17665c4493d1865155f11b55c5153f09f18660ca394b0b628d0714726a8984fa621761768da9e22649883992126435334ec1262d4529131374c464a7631c549391aa1aa9994510e47d0f0a912a9c9572c64ec1897132a624338911754fca491113d4c48f08f53430d5126a3324fca888912a2c45194d1264d4d50a50c32aa5e4b59354e430c4a86d10a184c49950fa4d4d529a4cc4c93f22224c2ed5157c3981fc448cb18656c59aea3545d8d0a728d84f4b5332254988bd1521529a8c918e53449a9e1353569c94110a8f90d08f27e3242541b47b2d48f94d1524e82d5391a64fc4e97132a6248894d43c4cc2f4a7023ca921c3096a106398a31322cc2cc28ea998b332265952742d4c329a14228cb08a92be4fd350bd434274c90478c097aa99621352a4538c91862cc589260bb16230cda96a6551b4b523))
(br 105
(k 9 29 0x9189a850d3527c338cb141186a38a98f610d30c5595e8f88716623e514959892c25fca1857827c4992347c7b14e51c959612862cd3510e554ae93d2d448d6b0cb246a689a8b513a50c9f87b30651c9195f444362579692465049e93928a9d85cca387230c6689d44c4dc9e93b12a5b4b290d15624d1b0bf8bb3125345899f0cb5d51f31a6044393d2d246c888b32ba4b891824d234b45087933247c554451225645049e8afaaa9c8ac8ca25429c5d51f4d449c48d3713947c448953544d49f11f5345ac2a48f88f51c59a2628286849859d2d0be47c8694d48c5393a0c21e4938a710a2445549d1476651108f26a17c53849a8253c868b326eae829e9e94d48c47d2d2bac082a4855a446c2d51f2ce30d4531c332ae84f93b4ec9f94328e1cc5889f2d45799502aa2253c51d4931d2d2b22341812d52d5942ed511275f48f863a622aa4b5370bb5344449885aa464dc6389d31a564a897d19448c5aa7212b2d49515d13949cd517917629d450a71aa31d0d43c2be9c8a926a67cb297f23e5344e551181574b4853a8a25c9f89595e2da152a282f98e5244b9651422bc5b49c98128a9ea3608d1869e96528a47c8d99a18616a918972d25890f09ca56898478b595e20c4689911225c2bd5128a29c4289d1525a4ae8cd49d071a70b6a725549396912a58c428cd51c4e4aaad627c5ad991995644f44fa6231e4986588da0e9189ea2247c31c3d91f0b327ccf88927622c4dd7b12630c31d7f0c729c3386399627e83a6a18e4dc88a1e09c98e4389b24627c8f8a705532c3985aaa623eb185b1662145a4aca6e1b46691124455449d1b13ec68308aa99a4e85498531a2745389b99a1869185a83ea72565750b54448786aada27c4a91f6044f49714f18e4c43593d0ee27e1dcb313621410aa194e2b4338539861626584f8953341326392614e8382d4c746c24c9757517)
(br 101
(k 8 32 0x12d43c8694517a969512e210f4b56519a13e62a5e294515592ba21ea683d92e0b0a1e47a721f69893d0a74d4a088684792d4bc4b8a493129a4f4ba93a51c5e95d444898614a293e1f65d96b0af51c8792314e3351f0a287d2265d90e28e1524e5235f429c438bd1523989c95d14a8b845c5295e8d8245170af47ca691311743ca09112ea2148694517a574919aa236354868a10fa22c448971922644d88696255c2bd1f0c511e29c9f17a514c30c314a5dcb28732824d4bf8d515e46c4f94611f13223647cfb1864ccaf0fa29c899231465584c8a3a72604bc9692fa5646695528a2749886127a46c4b4b189913a1842ac2ac9946c2a4cd50413a4c854ad24d50d0ab5744b44d93127a4e4ae8b4a9e5384ea2212d23e978152ee4f495897a22554938bd4cc5343548893e8783d9392ea51c9e9870ae4d4348612f221c51d3330225aa08d519a9189c8bd0653345489945cc7)
(br 99
(br 139
(k 8 21 0x4e4578839391ec20e9caaa53c1e49b079214564671351544d51109927426c26d394c42d483a9646c24c87166548a126a16c2d4450793543383c8aa1a49b89d061264aca7a2244e45e8a15a4142aa86512a354629650be27c879351324444e9220a935a614a4aea27a5086919227c3e89113a20e4a8c510a1142e99a27a53c15e9ea6644ca18c52ca27c30c8888728646cb289d15243caf89f29e41d3723ec0857d3d21e4dc2d4c311e44c23d3915b2e6262a18a1abe4d84d93e2368381ecb52966ac489872b20922a9634d426c6485b0aa2849386726e46d4f11208f2d44f90f2f55d)
(br 145
(k 8 24 0x5398651cad94d2824c49a92626c4e4a11325c4a698122227a668a729e4c4448a31e430c988be28230c6709ca4e56cb89772964bc8895716158c5e4ca96b2ae4cca7b020b526a3244c8a31e58703caeaa69890794c4a0b1e1460f628e4996a2a8b18b531251c4c94f26652ca993128219c1ec9caea8f8a086d12a282a68a923e4bccc93a25e41ca7a363328785f5494340a9ab65a91127a585850b5504d285e95f132444bb98935aba8a7aaa4aca6850a6a2e66189a90f3529785da4e25e5981948fb125aca99b50b54f4889410b34ccad8ca8fa30c47d7528e52c2cd1b2565356706d1564d4428bd3152d)
(k 9 28 0x534ae88f9654b4a2ad60cd1528d8bd27a49c46d2d13a2bc1850d13e23e478939324cc334c3047a3e2bc9689b11f1fc4e89f2d4aa89ca26a38a98558ba3d85156b1525749ca0e0cd2a4515692c628a44c5989b2c25549eaea0c28d898b26226ab84faba5f447d3911f41c9303f08316a61ca78a31662ec2653305b24ca59311e4262ba861a725f4ae9272962cd6307924e5152b13919c16aaf937296578534d4a3e28ca594f2922ec51c931664dd2d0671a92725151f2ac0da1a84512a3545ea1a9a8154488932ce8f8672264c49e98128e5a48689d2ba3355905a4ab13615493a822aa5789f1861f4598a717a2843349515d53483879324878ba86189693518644c98a8e29eba94b1565a8b314329c30ca692d4cc0f22645092b14e618bb1562144e8910916653709692b2d4869551aa5f45e95912a25aa6b0213e1ac3d96725624ca69370c24cca59592622bea4a1e10a2456909d15f49c618a741c1862287f0122ac99aba184b52e2564a48c90b21743486d0b52449889d1272546046514730a5650d0af2565954d04dd2d2d4a4abe314cd4440bca6a53cb69694e486a3e46c1dccd27a1575cc8686313e1768da8a10a649550bb28e478869361925989e89aa1a9389393941c26a5b4b286310e54cb3a7219a8693d2aac38aa86498627c8d90d44c47c8d8c928e29c9d14511f2d4ca94d16644c3256518a4d4585a916b296a38a39361669ea5a0a761cbc96b2668789690d26a5e4b894912a664ac9314452f)))
(k 9 37 0x1762a229647cad2d229c545551624887f0bb23e3543988d2622ac4c98a6041e57501525429d4512d0952bc49d3b10d544ba87918a18a888a28da5c4cd0479450914d51f56c49c8b0cd29a4d48f94128a83883aba11e2e65d97d0e62c4a98ab26e5053913627a4e4a995f2b65b4989412ea2548f8a4a5a334ae9571365151b09120e4d51308f1769183989c82b4af2ae1cc45a6a8f88891e23e52866a8228a4e827d4126a1ccc92fa176a989327e0c630d2318935424d1b0af4ec4dd1328e7d8839551072bc3553d45c11b13d2369b93528e5cc6a9331565795d2ae22c9189b25644c3548d8a391723c3989b95e236558554a494123d2305f52327a9c95d2662bd8108b95e8884dd395fc27ccd41c1e44dcaf236978a08932664ac9a92f09e2ac43a8a2721f61dc8d91345c9189b28a22c7f09f0932bc4d4ab11609f4d5530d545c58c5d26248c8d88f47c2c25788fa9226c9195d4b4c308f29c4e96a09e9421849791f30c5785b266534339692a229c26e5d9110852bd2d0fe434bd08b83095e57ca085d14a4d43283f8e622e628c09aa1864994f13e2ac9f883a3e186a296a214978792d24342bc4c85d0e620c4d93d12657c8d9472a64344589515644c9894115a2f452aa229c4e8c925c4bc4bd2d1594e498a1e10d2bc9e9432664c49a85aa2eba9332b24c4cc9432ae244a093b25e5a4a685aaba25ea890d4dc958c90c321a9685a97a0478414dd110f24c4468730a626cc514a22e434aea3622e6a8ac96b0ba2953911b24c4453f22621a9189793a2aca29660fb0af04595923ca09730b64cc6692b2228396508f29a4c49592d17a6289726ac781129394d2824c4a992d63c9f0af2ac51d130488cd27a83afe1cc25466a1a354c31272464f49a87326627a8d8d521a4b4a0b7e1272225b46285f2ca54c6a9862aca695d2624d426e2bc449864f89725a4359f0a71f63f94f10a2745990f28c4bca9)))))
(br 106
(br 136
(k 8 23 0x9d97e18449c8986193e2fc9794f26a4896531a46c918791626b857d954f457c52a1a1a657d3b135554ac96a10e2acbd95726629430cab9334ec4e8d70d728ca784e996a8832d5d2ca4bc8ba1e25e2a25292722653c30c7d10f32c46cd70a545c5458d0b56543496d0b50daa489d091564af10d27a5758113b03b4bc93ad211334c34cb521444cfb02564cc915749a8790e253cde816a265a88515e1a4b68bab024bc8796931c0923e96d0aa18432d512b25a541)
(br 139
(k 9 29 0x618d709d32465857ad69085d24614d4e4a1862a661b4a492f31c275271912142745597d17e1a69d834a4e1ae918ad13222458a7a12131c3993b2261aeb58ca986ae96513d29a5c4be85d1921b44b8ae97d2261b4d35b415e18e1ca4234c2adbd0da2144c97129212cb69650ba2c47d139192a08569890fa1b42e8b12ea5944293d2aa5b4a0ad20c55345f99531a4ec2a83d13a4f4878459ae5b4b2899162504a50af0908c23e8990cb2946b8891629a87541569a8d215e6289b12a27c508638af2666858f0b64dd390ba2145745893710ab289aa9200a98a4cc50a72aa98d27a34aa68638af60430c6594a5a4ca8993124885c42c63f8af17e9a94a52427a909612923c8525276545c58d14f2944d92f2ae4fcca9335c469923072264c6989171504b094955449cb1121112898b88fa1126c461913072644b597d1421e4cc9651249d82249732a6642885d072594508991841f42fc891562f49085913623c368ad10a4f4a48792c25f430a720a197b4f49194931257cb695723ea793b2c644c9cb0232a13535d712925f49089097127e4ec0a8b1332524b58fa1ae26a93a8227a4d82843944c15aa0a72186c0aba1494d4de8592c2554be89ab426344d8710c2274ca98930232a6249d8a526a9e831244b5)
(br 145
(k 8 24 0x29262a4eac9bd1629c84895626430ca509127c4e48527e0bd4e51f20e1862ad410a4a4e86863a9a136a790f27613513957c5e9892d4a78baa661843683391b28c9d8b6a9a6544c9ae1355b49d8d727a28c4f9953326846490d1e423e49ca32fc28cd74d4598ac9a65d42655508a2f4479952923129e96d10a21e868fb1925055115127a4e8978508ab0c34344e85e9362c6a690713eca8a502ad0730c8b21e0e21443c8612d427a6ba9e9085e89b04da421369c9ae2649f98927a272a886b91a2a24e53b09b13d41c5893f21e27cb594f34c2726193d56581)
(k 9 28 0xf26189c95e9385aabe54c05a9865098e20c6583095e16aa981986393e3d84e45145a8664f9a62265d8619ae8f8bf0a296a83817527d1f27e32647caf2ae4dc332a61a64b8bf1ae24e838da1072d458849cb128241d471921a49595912449c578af89929a1224e4a693e8f8bf09f1868384fae2186458be22628a8394f1662fc284a5116116578d724c32c41c21d4710757c5ea4ebe84991f11f57c5f85ea4e0f2a993f4cc31c2bd1f11625c528bf2ac22c5f8af2964fcab93728e4cc958d734a6f452824c63244b8848a9a2642d4ab43414515e34cb19a70a2624a78afa4e8f84ca1a488de9aea885c51f19252abe20cea88702a54c1c8951711442d47d07f6844699d05db064cca59552c24f45fb7a16a5098905d8f214a578cb17e35c6903f90e16a3e93308d145470a520e2cd4d1453142d4bd08b2ac23e6183e8bd31c598d314657c5f8b531230a42226236234628b311e26c245270f261826a49cc32aa5794929a53d2102bd6729250499957296618b3b7e53d1f1391964f84d5bd25c46c658b30922c4ac97d15644c9fa8a27a8382953932a5acac9431364f49390717d51421d4f16a10e5f9412ec59c5590a0c230c9e89128a508a689110a594b694f2262c48393d2825156902ad352566949997b2be50c509270f2a2856448a2610ab694524e0a11a51b28224eb38c54e426d3d13541c29a9c90d0a14d4a1a3e0b55644919515f24ea2a42638aa84992114aa293a27249c655210c22144e83ea9e50430c9908398650c56a8aa8893a1e09d21e5d9273ed2f061a1a17d4bd21132604b494f2ba5144bd13027d2129ede96d27e2fc868a520e6b94109ca6a5145c521226604b51f615e8d90f10a2753b))))
(br 162
(k 0 0 0x0)
(br 136
(br 97
(k 9 31 0x2c212728c998a994d26e51cb094b2c60f22f98e14e8684f9569a96509526c4c48d98a18e6b820e5ecbf8cb244af0aa13c8d87308995e4b4aa85b0921cc4395924e9790d0a529c4bd332ae54c4dcd754426c41d5160449ca68711369685d244558791425944b8991ae6048b8c717a2c4244ca84926631cbe9312dacc88694a2348f0a49351352bc869171364897e0a323c1424f98e234998972ae45c5faba14a3f80552445fa6a3152d0fe45cd30314bd4b4a493d14a14a8694d2ba45d8d0a108f1b45e88398a34c5faea1610bf575272e2434a093d0e26d4b299905124e4c4b89370724342286d36a554d30952bcd889e94921a4dcb88210da0e58d352284664bd0a483a4c9a5048aba2baca8ae8fa9a84c957266ac820e69a5a2f581038aba4f4cc98128e45c5593720e588a50c794715e989073120fe3e8504a395721a388c720e5dca982d0729a9b114226e58c5594a1622ba3c8bd0b16c4aa95314a938988c226a4c9591592cac0aea17e4ecc697b27a59ca996529626cb0a5e20e4c49d98a5a82846d0b12548682c52d21a31491155294b88ab0fe25aa68aaaba1225f9175a431c4353713714a13629a4699714e6249692a2d5070c74c49d91715d192174be9490b645c48d0d14a2fc46a4e16a11eae86d21a49c2285514e284d314d5b42440d283873122a68a72da2fc36949314cd)
(k 9 41 0x7d07d4d40419ae0af1ecd319621cb1352184ac8fa4c438296b02162162c0846c9b9624ec47a621967d8659562cc604d324e282308a1165564711353145f88f2c64ec712262ec9b9610fe46c938af10e434d4995153564539b10f624c3088a5a8590c084b4bb2c44b8af13e2cc5189335c6292a1312c45087d1565b45d098b322889898129a4f4208c526a654b698e16234d6915a5440c72264ec9b88f2d43f8ab29a314a8b024c88d13104daea3ed2d2e2694c287d931554b0838a1a18e9e8b6aa22fcca9592142d434d5d21a2cc194bf2da234a693a09935cc08cb294314690f23345d44bc4f8990aa1f49515a18493845aaa25a538b117515a3f9651f625a558970978a63ec9d8b10fa2bc5597609b214bf03495a093aba2648998eaa8b131a2acba8af2743348d06689335c5f92f1560b55113132c31c3c8bb1962fc5588b32a9a82649d314554a53244b4c081ec54cd7196ae88b2fa4dc8685d2d436969166234628ae92a29491))
(br 76
(k 6 21 0xacaba2452d37a294c095921a1fc4b9752ba45caa85d5649991b24e4ec18c9125a604b512d2ba1a48d96318e294792262bcc307d3244289d061504282529521274b52f)
(br 157
(k 8 28 0x153294bf2362d2bf94713341c4e4a31392f449cc119220e5055115122e9b89e94d48417e589a613eaf893a5a24656c8397f15e26eae92d27254d35055a0e4e49697d4ac60c5588f44c5849b8c12429798614e3249691b047a4e5e8831665d89ba1a274a793f21e1332342d4608a991b2425493729a2c24989d45c49d0d09e9525895f0654d45d84f95f0afa4624c711374d4649532fe2365f98626ea18589a66b827c9093530cb49332ae22e938a32be53c9f90f13a2acfb)
(br 139
(br 97
(k 9 28 0x11f31d3512a0e64698246c3c96d24e2fc55826c9f2da47c9e847cc74d48d8ab11e2fca70791ac2b47f13522c3245e8908cb20e9a8ab2bc136154468c911e0e646c4795a908c22366346397507a5b43089b5944dca98ab2c41cc9a8b134c4d44e45889523623c63aba488608951351243f8930c21e4be8ad0be31c650af26a6289e9b111b1e4a52820722ea9a86d18e9a9650d61fc4f49b2f441c479560febe85882bab21849385ea7ad68588420871629aa260fa2589f13527a4980924d8652f44e5270b44d4630f20cb2829a89b2360f23589316249c4f95329452c9e91f13e59cb08c711e54cab94115f58caeae2162162a393d26217a919612e20b4be87903fa72528a2162294608d33125c4b09490c21e42c5351141144f4bd6040e21acca91b2da624978612ca112a093126e1cc9a97a5c469aaa2aa29457d3d31a49cb0858a3634c308ba0c113626ac497a26eb8a420715d4c52d42944dc23507534a09490a7574ba826ca5192524918a72b24c4950bd8fe638a091b49c194b5137121294c513134ccd)
(k 9 29 0x988b514222c71574468852c225c1aea089f2245758927a534568a0844d3113e54cb0aea314b48c4a420caa6831cb56043e9522424e4428550a21f4a706ba6224c328b294d11249c9c98e608be941116348349312fc15433850982226c98494d424c0e4604989130a2499392361f4c70d221e0cc4b10f2fc12c4909359c23c8b2bc214304b198127e5a8af10f24c2145aa6222c4c4578c526a5d44598111a1f4ae8a127e21ca70b52fd591354dc15abe88d0fa21c248304c72a650449a26574428a117e59c459560bf2d435cc12cc26c568b329622ca791315e2fc49d552464bc4697b0a708535c9788d15e2fc25e9395755459a6232c12aaea360af166668bd50429c5989095e2b45e94d11a22cbe8cb2c2b6831c9b2c2564be8c1236c28ad830893485350c12be9b88988daba5589a98a6488d8891964dc3986919225c538791223344982293a3144dcbf0bf2ccac88d9561212f53529444c18eac8c949c324a78cb11629c3ca6a10aa4826ca393d2b22d43187f1525543d8af0bd4d4c724617531046d5527a4d5212ba2ac8d0af50426ccd0cb1365989111b2949c8933ec1672543f9490934f4509ae22c4b8b318a2bc9b8ab1f62444e8a526a588d3))
(k 9 23 0x12a2e23344e49529436899a924840e61fa6a1a6304aa90e4b41450d059a6ab08b8a3614a538c713d1552ea9383e9072d4c08349714844cd0d29a18e988338b535c35c8d14d2728f82b28f982a885d88f1355952d09b0da13e638fe167294bf1213144b4612f407115921c518bf13e1fc4996a5e95111a53469a8209529cc349c524d74d4535313125c4a083c90a56410a4daca6388b1271865044593f46c2545e9352be868438318872422fc98a6a22c2549693614e30c7311a27ea88caa362ec26c7d90a6084d4c318e28c9889a9ae32aaf8a8ab26344d5652822ea8694d10a605370d71310c63129398e564154cb11a6148693a3144847d96521a5282ccc712d29c618710fe5c45f96d0ba1462ec618b30968aa434a113e2be4a88b554485a509995526d8514d06d5048d0af92a228af863131545650c32be528a09f6669920b530c3249a89131c3eccd15219a4693d062a6a31c9694141c31d4f1a64fc27ccb2ac2fc2fd270bf34c4d8a51963ec53855946434a784f4b28a511a619350c3434a793f08734c319ae5344f84d861a4e4fca78d711a3ec698bf18a6089d21e2a4b1)))))))))))
(br 125
(br 115
(br 136
(br 96
(k 7 17 0x44c9c8b6a92246628aa94d2ba8b846b32272c48898c54bc35d4306b8ab18e8992327e4bcba8c64ac1c6468c5474534d4a5a0c71662ac6ba2618a969651392bcaeaf215d234c903ea3a29a475131565746b8b88ab4b435d510f23248bad22a6234639374c44bcc3)
(k 9 31 0x1952444a8a530c294569653165f4a48970ca1cc478ab33c1c25d91d3544e4990d512416430d390f46142445da6a4f48e95512e264b289518428cb68bb27430c678d563430c4eaea21a2744c8770ca1cc559530ba2546d9751aa628a68d52ea384c29652aa2548e8495a44bc8994126221c9e8db14a3542844889733c354a30912542bc490c51a433cad1395d433c99166474850d5146ae86b89899e5944a8b32265d4b488f0a330c6296215e2742bc8523a25cd1266534a99572d28988512a3446296521a5549e8992ce4dcbb89b292266ac92b03f8cf31e54d392ca6acbc8992b25a4c18bb18a51c9eac648c284a1a6257c2a91d31c13e244c717635c678c309114a9a8488b26a424551086ad251c618a733254c558b1176628678c538431c4c8b116d344619510b113230cc527e51c33cd72621c65d89b8c31a2708638e154d3902b4692440d24894ac484c8bc9863849d4b454c1361fd812644355d0572445d8979aa3144f559159344c687093d2b2d495509eaea352a792b1754c4ac93f12b50c574618f21ae3f8979371764cc639432564fc6b8d50e46286293228648a922ea5e4a4abebe92f1ae614c199131a59cad92d2aa3143149927a5d4ae96514f22631581135124314314c356430c60d0d2842acd10d722ea186b93d2ba4bd5f00fa478862b45787f1844c8a71ae1a22a93f13e22c524c510a072488a11371e42b4bb0ab4d4678ac9332464d4a49651494bc24d55079604d53842bc6786a9c21c26b8551a230ca50e10e133c124c34c5390990a15d49e89107f5651d09126a4f4ba9951c22926a8a51421c24e8713022544e50d1494c43852d23ac496a2aa2565789f33e2a2ba93f2ae17c3f96314a31cc9))
(br 106
(k 9 31 0xb50598a32b25a89797625ea78c53844f85194f25e31828cb32646d823d3d31c0a34e4e1176528bd09f11e31cab99e0a335c4f92f29ea6851a761ae53c5cc9f3044bc166a293527acc95529a5043486730e22c5188909793d33c4294715626c5186711649c5e8c556429e44b121225d8c912f5a410a2b4bb54449c24e489434bc628d71332864f8a687d2c6a48a4a764f4c11990d15d4978ac9461643489915a624458672a22b24bcbb18a112b48c91fd1d05d28a5345689b31e214529690b39765f4294b313e2ac4bccf0911a449d890a9976588c290a14a688c514531c2b53b4e42249714d27a5d44b92f5044bd1d04396a4c86453957428a9a94112a4ecae9372744bcc911d27a60835c8f13d31c60a4623a304db45ca28632be63427c8717a2449f88d18a30455ab253464862ad23849385292a09f5a49397659450cba87952458850d451c249c60a7a10aa095d0892ae574bf94327a3244d8c15441e497a721c24ea5612718e1328e9712f2664648f22c4c48972ca174aa8951b635cc68588b52465185a93b14648d5d0b9a5e5d94d282246c0897ad20bb18a48aa23850d04d4792a6154a393331c8e8bd1162c4498cc87f0a335c2cd590932aca185d53533c4cc9c94311e4dc4daf25a8b19172be574c393b11633c5889323ab4826a9c8992f25a4339669789a9b614729a2cc4c8632864f4aa9534e439899a764bc3e8c4a3a6085a93a32513)
(br 151
(k 9 31 0x14724649caf8aca262464b493896a1a6194b16a9c8cf0da254489492e250454d3145c9982d5755142a48d17512d44c15296aca564594695394340fe5aaaa1395549106b22630d452642cc166528e133c23c67922234850b10d12bd210c313227248a9a21a4842a87928e24c9f91328a4b854854a1a6293513d09151451d2d47451c344588852bd690479862a4db0cf1c6a8816a448c49525f4a39230a92641ac671864c48f0c20af5a46d12d2444844c92e1549f86daa216aac9352f45d82cccf11d13226c7096a2c42bc8e9862949589ba4616a4b8719761866d8a997a246a882bce35a428e71a4e2d254489956568908709865444a8ad04c9c25a94518a2149a8bb2745148e8e321a5a4908bb29a4d4c909697a23a4f44c9392d46186728e2fa898550f2272384a69831c629c969474dc55c2a4bd4d430c8e9762264985e8791362a49b913324242648bb0991c218ca492727a6193a17a13a648a936c5649a9392665cc6497b2da4749692748c2ea5a94d2d21a21652112255c3384b4bd2a44b5490a915949c46a7214a598688b52742d47907524c5d8908af13a294c9434a30ca8aa9c65782148d47428d6522e5ec2bd5f15211d594ab0af192938aa88d22e48893848a3a5a89c91d3142bd23097176a988993a123234b29311655b49397505d4742acb530cc1)
(br 156
(k 8 30 0x56c2d46893124e58d372da5649f8478e617c2bc7f0e1314314bb13e31e58c60caf31c8689395625a31c9896d29650ccf1275fcaf893a9e10d49d3b28a21a4b4a285549931c49857a662866d89f1ae54c31d4d18a2669d863a622ae2eaa39822ce67a261b622636ca395a50c9d8cf1ae55c15693a1a4fcaf8c54d52727e52caf9570aa604aa96d0ea234a29492ba384a9830c2bce111a38c35ab248cbd8b1286154aea6e162548aea621c256863a8215e6ac60a9a1c22589892617315a638db2ae48c9f88f1c229c6b8c318a2c438d4d13e4c4a50e34d4294428ab0b14c46299e14a3842b4b12b25da2e0d648c709354ac344638a917654c31d2326e57c8b8c519e51521)
(k 9 29 0x11e53c2bc6909ba9e11ea991d14f2bc51d5f25a26eaa84695626e62855c4f324c114d15923c9a98e11e242af8be1fc0d64b4c12624d45d94726e45c9f0579132426494927431ccf13113a4ac89a8a1271c6ac9791265a88995208d3049694526486836c9a84da8e57cab97d47418e9a99b26255c9d95f5144795d2a254c9b9170c75a428a548a72824acae9513242bc9d0af1354b45485792d2f4b495d28e192a884d8872d44b49d14f5f4434639471522f51314e14f4b48f10d4dc44d571311fca31ae31433c18cc721a5d85a89e9132b248486833266a785ea8e3146ba4e131244474498c922e314af2261c64789d14e35c45d530af4dc1f496a8e60a861c636c5e927192504a892b13a27a38c559824b486a7e07190d4b5a753ccd9492a20d128cb18ad4ecb495d2e6a18baafa62c53d4514315a2ec4d8ab4c427d5309695a3045a99f296574a289d51c15a988fe04d5211b62eca2b2e4c5432926a44d9851a253d3705895a15a898db29256490a2e14f5345f12114644ca594521a51c44d2d23c5244744b54550c6d87f2b245c990c128aaf8534608a698e57c5a8719322a4514650ae11a39846a428e8ab13a4dc5890d4ac45d3f0ba98e23c51d0d34e5a49895d25a21ab299116221a4853b10d3846b863a2e514898bb49c45c9893721a54c50c7f12157c9a9450c74742a4cf1454ac9f89955d7f)))))
(br 103
(br 136
(k 9 28 0xba2f4568d51c6624a095e31c618709aa55c2bc354d32449786a9761a6588508e11b42bca50d312a2950d0869aaa189e95d595390a88ad0e63f8e32c2434878c711e25c244d326415d34c594e12621a6a189894a9c8a1a2e4bd69035d5f294b28bd1623543495d1c451d1d04bd0d4e4c504bc698992e64ec878e345c5795b25629cab8731430af53cc794721e57cab98e435391ae47498a6a0488c61ecc71c213544cbb17a18e628a396229c4e4d30c726403f2bc3196517a2c471a9e32d670871c615a245690b623c4c9474bc18a369ae21a9f8958e343d2d0b295f2fa2c48698514a31c478d515630c8993b4e4d11751431a6179355352763c85dafa1224b5611560795250d1493444347135231426a708c51ae1fc3893b292294990a49815d4aea7a21a57c9e9132765f4b08ab0d3124c08c525eac83c9752e259cd29312be4f4a597d14b564c08ac956354ab9a92765251d10f132c68574e16241f456c9595927a53cbe9c24ec3889598a4c45954314734c435350a1135384d509521a2658107f2942645298e1854f49684aaba3541486982f256a481d0e21dc910d518e4343888b14a15a579a20d538429e6aa2e4ac9890d10d5643852f11b48c3549e8c757c4349aa762622ce709ae3ca725a8c9143053aba156a896d1611b4b887b25e2868693b3244785a4a556412a3f8ad0e445c4ab0a2862483f8b4a825749693d1a4236ca847b0a4883f891524292a196a14a292a18551c6588868a4a3638c3a96534c10a5283d92a2bc254c311b2d416a47a8e1492d4b48693122487194714a6486489693d2ba4c4e30ea2d45291b2b43250f0952368b9c221a10a5588e8f62448d92d314cd)
(br 106
(k 9 34 0x449760bb534529172ec6185d8c6294af9832a651ca587b10e0551e52f1321625085d8c231455cb31564ad3511722c4bd3d4e42942b45292f1960c4a4922344558a11321a65994718aa285295716622cae85d8a54f51b0914ec45cb492f14a2c49d92e2268686592f1512b45298118a2c51d13928a5748b8d1276264508c51664282cc5d85587b2ba30caf95721e11c9109147d350e21548d82aa565a44296708e9475153d139314c70ad16646c15a5d8bd1668e89c8952942454121a16721d13087574a393b24c2ce4e4cf93f18e45c5897614a2b4ae8890ae7098b0e653cba93b28e91828a28aac850aae2c51f22e61d352c217947d4711f16447d490b122ca1816644cc38c72be55cbca6a224499475d4a197f2c25654b0c31a69593b02f455186256a3897a8a26a8f89112b58c9eab226a45d810791a622d4914938451cb19610794bd790d34ed1d0b1a6a1c29ea4626a604448550626146895727625eac91f43c5b4ac8d117a2b647c8994766455c610fa26a488ac8b2043aea584ab8a52b252c9ea6ac0855d3553c959492464ed3f1991455251b1592f24ecb298123e48c70b1a13523eac97128a5848794928646ca39175741134d4ac92b2ca54cae93f5d48b9230ba2c47093b6245d46191343445c52447d4712f28e8b8898f622c53d4b06332cac88998e186aba6a17544ca39851a25742b95f29231cb39572b22c44390f116be98903ca6a2c4ae95b2be564b38874ec58d431354ac43d3d11714a8d84bc574e11dc3851718e91829535435392d452c9184396214a8993b1235e48794d1354344751b12a50427a4786447f0b13849a9131165d88712627c8690f4e42d4ba92e27221c4a91a272b48bd18a544d7)
(br 101
(k 9 32 0x20c4f96145c2397725a192294488ee12d1dd0d12f43c4fc7094e1923f8870c921a50caf8731b64d48789135c2945148e8b397729e60c90a5e5582cc670fec59432ae0ca538d71172bc0ca2ee9a8af0b3294ab91d4bc908a143411751cab1212bcab8a746c0ab584448ce1fc8794b29e4849892f16311c6b8af0f650cab8a736c22e5793f2ca4d43389ea72435232a41626d82f94a48c988589ae2848f0d2a425a4236528d714ea2847aea0af235350af2843a8c507f27c4188704c961162504a90a54e491855a6a43c3a94d2442a9512babe8485451450ba4d51d25a564a68514a90da564b093527a36d4105d28a4886d91e14a2b867d4722e91890a1a21c8b11d1252f0e264cd091b514988a121e434be8a51ae22c578bd18a28a4f5211211c228a559bb30e4f48f92f1429a9520e1514a69691e43a85505148e9520e90f17a4d45087529a6249111f23c429592a2574970a524228a329490598ba2829193513e548d10ae0ae5084391e14a5e88d88f44c23d591212c422cc90570fe20c5788b13e2844ba1a5d862862a1a5149888995212e35c9088b21a52829d4550c48d610ab12e4348988311621c6ba6a1352429795d1865e89a87b2fa30c25e529522bc6287506295e5595d1621625751b09ea365ea2e13d2861524b5212264bc439472be3151b12d4d4c08a3a1a21aac84ca92226564908a134246c6882a91252545474b5)
(br 141
(br 142
(k 9 28 0x34d4f2a424d470a39520f2bc8391a25f42e94113d44c979232645055f1452f24c491aae28657d2112d544384a78d31624843a8a72da5456909162412a5489922448ca3a921324845145a94d2426253d45c24ca38a71a630c558b10ea2448b8892a26684995a4a85307e124128bd162174388b31565941a85708a19c3f8c71162ec578c53242bcd718f0cd4bc174baafa16a448990af5a414e49aa21792ae49a8627a1a649a8a10eaf848a8229e63853a5a15b4b421cc714e58cab85aada14e978710d3504448550bd1d4d28bc98150c3f8a6a8a234af866aa2a38d70a929e51c4594326235c579921794bc4b4a93322e6a498f242324a198a3d80422e9522f431c6907522434d130b5384a8866d972bc5e4cd0c51471e54914525a2cc9e941246544990cd2ae5d8b48af25e484628e12c68b83192335c2a46695718e0d65d823a2e2cc2cce31ae6484984b95e10e718a91213242b93108731c24c668499928b83f96657d8f21429aaf9430772824f54525a15a318a1ada25ebf8a29c60ae598a1a2e23457ccd14329c214d70a9314a5)
(k 9 24 0x46aca614489751515145e87f06691a528b522625c51423ca094a29c8989188528aa38af9922be5689797a5486698a14e1525e87b16a2c46487f2bca18c3896aee32419451c8f2a43c8b512f2144582d44587323c23cbb15a634d8a460872b44f09796a3f8478ae2ee1925d8ce0c95143689118a1762b9232be19a15c42a1a246ae89896a50d571692bc24c9712f25a4e4578f670828e9796a2f464977147504278a389119c19270aae2466189191a2bc2d49714e25a6294318d544a6932176588bd15e5d46285313218d2319222c5389719a1ac3997f2ee1ec67cb495728a1c4428cd12e29d4735c4e4548751129ea7a6185495a0ba5d8af1121e44295255c3d85d14a1e4c09453341152f384385430e21c2152529470ba224a4923312b289185d1661c4468972d25045282e99a2a4578ad2c42625492f312b88bd0bd4844c44bc85324384918c929e58ca093227250d4d05994d4e4214af315171212961d4a6835a8621c668991921ec6191323e57cc714d0a694145c628b524c638a72be47c5888b94d162a39131312f4d3))
(br 134
(k 6 22 0x11a9691d2ce1fc539392a46184c8af2264745e96a4c42ca6488517a29c3d92d0a52d461a8e22630c370a7145384cd09c88d2bc8e8e128a2cc5393119a2b84fd4555c2f56924217a2a82954525c44cbb4bc638d7)
(br 86
(k 9 31 0x16934c36ce311d2bc5d8a298e4b418e64a6a23e23e8e8e35e42bc7192b08947ce10e123c54c1ec3129a8c953c4896906b294c72ba0891d4b50af0a529ccd0c72d2a086494559c45c1ecc71b6ab86693551ca896714a544b88b1282334cd863b32584a98af1a62ec498a74752d27e0c94c457a1e3129d86d8c723c4c49e93b25a624439792a644c4c50f384958c48c4917474485352a2152a093b0a94b436c6695127a57454a8e22eab8a2a7e22e514708870da2bca694725a4ad6913524221ca9a1e71a861624b428aa695f2ea4c4abad2664a093f26a0a916aa1a2e23c2a52116944c1e58b13d0794844752d0e363c9a8a79b655ca390f54c2f436c6931c13b25a8e94131aa788eaae4ac9f90f0e145c5e88d11eb085287947c6509a98e918708890c73243d9560a922e398e315623c50c8b9c228645c6111d55c50c790d218e578a2a1e30c528475793526245295731a45c910d35441e51f2464c88982966195d11a55c59a6a4fca9a2e1543688511e3844d4a993d2424fca90e12ec9692b06397691870a621529d8989c622e2ac2548f23e43c959311c631c9096a22e26a528c324643c9f8a72624ec468e12bc38c489629c8448c9062584d68492421e448c64935135124a9039a8ac594718610f4d44796a11212664aa20e64f80c4772ac17a398a51225449a8e11b625a5593f21e30c4694e0e62f423c3c99a4842a8b51568b8a8afa11e1662486317a3385492e1564e49192125a4743c97619a1e4488b10a93845588d09117a4c8548ce5f41e55119457827e2c4cd29e1e45aa2e10c5a51d2a24b445d3b0cd2a24388ea5619a908439351324fc6d8792bc22e474b68b3334a504f29ea384b4af1922446738d2f)
(k 9 30 0x2c21ae48cbd8891b629c6994718e96863a3e5f44d420cc731a2143b81d0b52251715334459cad95329a5049d94318e584a78531a235d4511322e31d0f11712315670a7a2922cce311f4ac5cca98870fe27c27a30e8990e16d51cb08db276969312822a6ab8a39215148f03f877264ab0ab1260b12a48f09930c8e98d2d2534908a299a2ed1704288923c908a923a5380c50a0956649322ed452a46703c9321c2438370ab13e44c479522825d8aca9a5a49091d1213345393162c30c7711e1c44483b88a5a8a297955c30c5a94e0a90643892208f1cc8729a28a1b8668b616a3347f08f634162668bd5a42f4550cd2ec2f4384b52142f4670bd43c908ca26a504589691b62f44291f29a4ac8e90f24230c484bb0ce4b823ca286b1452ece10c61c44b86691a2f45854318a1563983c9b619c9a8c915c11323c8e8ba98615c7931a2ac23c3996714e44d2d0ab19c4b4912d222e6692121e25c7b08e8cd5d57d0b51662f4c494319243ca49412d24c46693b0730c916aa293b4fc9094710f21c23c9111719c2952b29a474969c60952ec538d117a4749a8c918a38d510a51c64b49f91312e21c5390f2bd2f)))))))
(br 107
(br 136
(k 9 41 0xae8950434db3345189f2da3295f24632d650aa2d2304751e43e9a931231c1d4609420f2488bb1713143043c9861221e55507921412a96b3213b574aa9432d44685896929416aae8cb085314e116919a30459091504305510cd5849a93d17a26a0829f90d14a46cab8589472ce4ec6190f12629c3688d9462bc638db16716a62a5a332c68554915442a2488a518e2f2ba90a1b6534a88c30fa609321822ec9e91d22e5049a9893540921622a824d513544389f8ea4d8245511aa4683c8fe2ca698a69553141e43926a0f2428a195f1a63149a91d31a5a8608a716427c4793d30c3556114313627cb093d0452bc428872aa2345d8c326a254538d20fa246a89552364c84c8c313e284538af10a32c5d95d1b65a42c9c2a48578c10c10cd31c2950d26c4c5550e221a469412762aa136a6a6e384628d509b29e5546297d2865046193b23aa8891a365849a9921821fc2bc26d7f21a4d44396224c164a52e62a6594b38874fc878a99172624f85793f21e3b81dc579629d89babe1361dc9a89313e26a898b19134f49993b14627e8d9aa2362da644d52aa544578c5282264a68a53064342c5351262ea98860a5a4ec54d67266a78988c5266504a98a10fe4d4314c70c729c31c6099630644c499aa1464ec639866d8354595372d44f4a50bb29c44cc51174d42d4618e618a328a9a5a0b54f4989a62666583d8d31325346197f28e1868998318a8d869ace26e578db38539)
(br 106
(k 9 35 0x524cc8a48f2555751462ea9b9532965fcab9332e25e4a188b10e16531cc494d10a9e96748c4189f2821865d84f94619cbf848c9f4fc2ec9316336c4588729e2fa4d5334e41274d57510e36c9994127416a919414ec36d4513b43c0910f251c9d85f0f623ca511626d392e25845097513e1351355d4a59654e450d4913626a48ca4a7a1c43853713d0c4aa8899161355249d08914ab8843ac20b14e42889e912554b88f25a85a86583c94a27c5d9274e4b889d27ea28b188b0e2184ba89f0922754105284107249c9f8368f248cb50ea2c43388506596a4e94d2823149945c1e46189f1421b4a495d1b625c5193b1624cd690be9952e21d44596a4ec6d8e129a504b48bb43427413a2645088563c629332fe43ca32d25155114709e87714a2549b2e218ca6848d3928a5d8fe17c1fccb0b12748694112e28c45cc50955fc48c4f2a230d1b09a9792925a9513128e85a8b10c096a4497a14a2848e8b13244e44f5270ae96d4e4a4851ac265cde85d4a6a922545ea7a27a1f44f9512ca5f4dea9e9183151744c0f236c265751424f8b516229ea6817a7a2ecaba3a04d8ae278c311628c4ba360c345c5f0c943cc1)
(br 112
(k 8 38 0x9e95314a27c3294327e214b694f28a34c93a725a48799531222e555612e2574549332ae5349693117644c4e85da822f48688b8bd2ee234698c32ca504a68a792a10ea28670d326417647a7e1762f45088d13242817cbb29434c5e8f622e5788b98a2babfa36272514548bd1764c49195724e27486a6a14630c9ba761522469694d0e610ea295f13e30d1d0c315e64844c9f0a310d2bd2323a45c9c82ba3622e6985890e5144d45295f2ca314a296117a2465885d2265d86d92d1ec13a8789f30ccb)
(k 9 31 0x1132ce49c9e8a924209543463827ca319a2429b857a62534548c510d32c5349548ca094532424649cc92c42f95711b12a514a98a91fc2365e8a90be5149b90e23c9c83052716223c5e89b992514a591309393ebf85ea3617c4e54130c5349c8992ae1fc5897f29e2bc5486310e2f4a509d29e1968694b22651c9b9534d424254ca494b2262c49f50c48c5794f17a12a4792d0ca274898a528a5049a94324c4cd3f02f94d2ae6088f17a4fc5294526a50d3b21e0b12d4b896115e6244888d2825146689d10a2a48e86393e162a4893058aca0695a4bd089474214a92466085a8b2a725346589d10a2a4578931393049904c9962a458a6a057a428d850d2723617aa689327e6089093a236a09812da4d408265a8a1964c44390f27e1fc468c32e22c43891b2be19c6294126a514a6aba0c146ccd0cb15e3b893935264c945c18a28c4c95e29cae87929a3149690f14254c6189f26628e8998e5b49893b11a186869214e4648a79372748e8cd17a14d544bc97f2d25d4284588bd26c64898aae43c192a6a4211a8992d04497a548a693f31451c9984792631d43153286146b09170ce0fcb395747421a58863a469c9820c32ea23c5088b45d4515114f584cb863a6a5a45342ba42242a18a394e28eab86b0af1862c47f08b98ea58a78a0aae99890a8a22e898b09354b4398b085098a30c608bd1623251d19f2ae4b451d1d43458496857a46624b49571624e498a7e29a4e48995725a4cd0f32cdb))))
(br 99
(br 109
(k 9 29 0x10f09130d3529c368ab1529c88f1465251f1454dc48d3d1135044d8552c64c41452b4c918a2645393d152624a48a326226c4793a214314c104d5a73865c4bf97333259caa96517a4dd1f1922144e94b2bc48c57939434b485349c94b2a648d3528e5148994118223c4d93726296856815a4ea9a1f44b95914e1a45518a18c9b8d30fe26c548a697a5844288f1829089c8ad50c66817f26cac8a314e47c43a8e4f85352d23ea79810c5514585350fe286668a69a659c4d55711f2a4908af4744c413e98af62f443899306624b68c1a26137262a7a6a2ac538c313126a69898aae1a6b38c524657c3f91d44411326cb98899562bc2b8528e31063145396d0ea3d88f0d69c8bd2d2574bb9232421c68e93113a11d2244e5351222726089d11d2a455828545264ad0a115211e5285690e2ac538a78a90a750c3595e0c547d5f32c534a083fa86648658a9192314cd0af165334608608cd1ec628ab17a265110a523a55c6489ca6a2f4888af0fe304c30550e23143f89b0b1a721e44294a2726093d17a48ca491d35517)
(br 106
(k 9 29 0x2ea2eab0a4e5653d13e52c99850a3e2b2bc8c9135294bf96909a93d1e460831946312b68872ce52d5d08e1829e95726a314c18a323e1829983c8c654c43ab22b23388ba9e16626cd34e427ab193313e28c4f54914953c9d13950c4e491a560afa6a51cb4a4e8789e9232fe6045e9952e25dcc18a329654c6055f46c23e5fcb695b2564d56321e28cb393727a21c48cc11925a54d0aca461928b8c990a5a4b3a820594bea4e9e8a5a6a8b94d11b54c5d5410bb27c27253ca08c945c5da6e14b45c4f93d30c26a53ca994712e23c4d8ab10a2d4beaeabf85294b18a2ec5595316a5044289147c9985a51728e3142a86726e534699632a65e46493323e8788f844986ac92b2cea28938574b548d0d08dafe8889c89e8ba10617f45d8326e52c2d54728669c27c878c61125e8a34d418a8b89b2942ec3f8d1444b8888ad2186bc8888bd29a18c85048a72a084f91f2ac26ca18ab54c9989ca360a515658c2c96711e43c6191f24e225992ae5043495d2a64e82ac9113d4443e90d3042fe53d355642aca09572366049990d2d2444c944c1869a93315a25c9e9890c61646888d932079665171175244d4ac8a52f24885a85d2ac1e5230b52ea19c558bd30e2ec4484927c648a4ad215645c2ac8990d2849190a0ab2fa4889f2545183a8b4a7a18648d2b0754cca18c52266082f2ba91b57c6294359d1d)
(br 100
(k 8 23 0x57c66a3607f335231372bcb6899242093aaa46cab95d12a9198203f956a3afe57895226564b08c12ae5744e83f11b1fca588d9274844c56d1328b8534c128a4f8578938fe48c5195206657c45d5328e2a63f91b17628e3d8a350c2be3d88718654c6094b29a5044c8c195e514bd96d13e182a192b17c2a48b91b47c1574851728654c3887b28e4dc93a6a04fa625749b1865041424fa3a1c4438a52be2be5d421caf8ab22e286988c305547451936668609232bc9aa2229a4443d95d3125644c8a921a584c2866aca4d50f)
(k 9 36 0x12a6084289110e4f84f8ab2d4224a187e22e578a50b54d4224ad28211296827d3528e548908a54dc45c54a361313044a95d2ae4b45691b48c2a4a3063444262a38c12be2b2908909124343054d13154c2954126612a9186325a47826aa6a2e8f823a5e89e92309f475273048f87f28a11252848a725040a523d272f21e42785f23a2bc594b494b08947426cbd256af94918247d1b16115951ca088f2924e4579a60a517a9389f23e51844ca687517a56a6a0b55f44e4a111d4b4ab8c10479422f8cd095124b389c95e12a68859444c306191118a584c11112d45498125a2629c8ae92d23e484448aca7249c4f9331523158314357c45d5314632c668619112948994543c2c657d3948cbf94b2ae534519495642d58110a274628a925a32ca193325628e0e4304c347445d1b11d4342bc478961474751317550430c5795926648c6295f15f47511053ab22f82365aa2e5042ea69a222447f03f87b0ba44cab92b0ce28c4794122234486a722445e92d2944dc448b31391845390d13a4f4a092b13e4b54509f2be558514ac927072624a09131469c8c51524b46591b47c45c49c918e3564a395326e4cca592b03c986ab8ab0915349e90d2264b444d1123a32c4e8a94d428a49c478a92a6274b1a2e3047195b2ce32ca18a32664ac8f91325a8786091b222434a69350fa50496830a261a4548ac94a244c08c553c99))))
(br 135
(br 136
(k 8 34 0x26ea693b3324fca195b16751c498a527a11e5889f1a72764fcdb0b29697d3121a6a482bc9d93d30d2f17a256648a3a722564bd8b0539861fcaf96625a2eec197613a4b447a6602aa4b4e127ea8aee6056132c4bc9aada16a25a2ec699c258c9a89696227c528439b6274544972ee4cc5e8c954c2764f4545354bcd507096d4e4a89612666046694d2baac861cb0a5a32c648672ce55c6a8972be51d4f0a695e2d49d8b314d34c384c32ae58cb686aa7a1869a89a996274b095d45c1c2534b8959092164cc94917a325371964f4b69354c40635ec9b0f650c9c93325e21c4889d1422542c4d11462ec45d6d2a217670869aaa4d45989913e2946a84c97a25e648971514ace3)
(br 139
(k 8 23 0x2f69b8579b6324628d30588cb5a4629892a432d4912f2d44c5990cb57432d27056992a18568cb2141375a4db1926082fa4dad249c648a91965e8a6aa6264514d50db132b0898b0214530c5e959192196354548c32eca68db1a62bd350c92c610a5d8c11372c42869b97a24e192989c617a698b18c117a4ec9b8c526a34c438cb0fe6d89793729a578a193d1b66545a89b25e5542b54513d534ac8651c623d6148410e5d931126264354a59212622d4cb0e12c4a68478991aa4846889116232c3d8a71a661a9650cb998926253c9d88530a27cb68ad1a62ec628b126a534af0d52cc56429d372626085d8b138c26c4dcaf36d39)
(k 9 32 0xc4a6aa889ba72274b198606330ca111e2b4a28a516111a29a8996713b4e4a38bd13b18255ccb89b2f64cd372a6514304ab95215e25c9b85797a2a4a98a389914254c358ad0892f41d46513a2a4c1135113435330c31fc434a996d15a274528a934444cc528a97860838aa244cd50af47cdb05e88f0a932c61854d650aa1d49098513a6084b98a354db24e21cb116313f4bc4588f1825a8a28af16d32c618a31521fc628873342d425c9f8c531a61d2f0535592455113a304c484bc9f26e30c6288b4e44bd0d2ec13a4bd350fe264658d52ca5a42eecea8a54c2bd0d2ce262a397f12f2a44bcc119a55cc909f13232430cc113a28c3d93b2cc64c4397f2420b149c4289d1135343f97f21a24c958c12d254c9e9aa2f4b39a617a53c6989912e4ac4bd27192334e314513e51cc095d1a64ec9c95150c53ab228ca69530f621ca492b1b64cc8f8a91c626c658bb09f1c632c28cdb1dc49c7f2fe27636ca591f2d25784ecd52a636ca392d11e27656a6e334b3854c9b9865389cb1228a4b896a862664b44ed8310e1ccaf95317636c47a2615e30c428db2565345d8cd2a6868869434c41aa8f8658e32be23d2755c1926592d12218c588d10cb294ac93912e2ec4d4bd1aa314cb12e1fc2b86710a2f4c78871aa54c9b88f0e626c4d4a30bd38cc68a512d17732d690a2922ac9390c50a913a18ccb1622b43d93117a324594af25a4ed270659761527194e4f81aa4f9761ec5689915e2f4b50bb1922e844ccb27e5dc2b89713654c258b551c28a658a490e6682729a95914e4f94904f25c0549d1352bcc685aa8a14651d2d1395a4515310a3a5a8684e92d3342bcb28d118a6498615e086aee578e34b4619310fe4e4479532ae0ce5485189f19aa38a892e514db4bce1)))
(br 139
(br 87
(k 8 22 0x135152214304548bb15a244a094930a4d462ac29c89c8b09825c4a49111c2504a694315a2c2658c923e475690db1924fccd0a4a224e8aa88507f2c2a68bb162254628c926a1566582fa64a6a5244294d1561d45893a1922f4ad0c1475210478369c2b09311312ac4f8a518a474908c11a2334588bd13650cb512115a6999a1fc608b313e55462860976384528bd15529a23cc314d2b41e4488d32644e89e95229627abd8c527650c5e89d19a978a48889594e4428ad29e2f49d93119a2ac6093f14a5a8564c12862b521098aaa6485d8c92229aa6e57d1d2c64fc98890a86444a093d0c35b4ba864864a3a658990c34e430c6092249c4e8908c9334324918932a4294888932d42f44c51123a49cd313913934c5d8c510a3242d4cd3851b)
(br 83
(k 8 21 0xe313934d110a191e658bf9b616623c991561965e8558bb3242f4c10aaa6e2f45282b4a9a6252d3d15615ab093b0c548c9385aa6a2641c2b099619a51c4f4db5153f064a7e2f51b0e106532d1d09509523c5fc7518a2949a8cb35e17c5fccd23a0994e46588f176a2860a42618384cb17a474a997313930c60a3e1d4c913b36c938b318a264324cb093982be8325271c2ac85694a1968d8609221825543051d30c1362f4a18c527e608b108f36ca292e1c232c9d0b14e426eac97d2d429266a2219236c618549c69a88e8bd1c20ba9e939139444515352ed2f)
(k 9 32 0x478565454bc13c9b04f284c329a3f87529a444ae83989d0fe7089b11220c49aea5a41d52110a0fe628a52863245e85b08f0b61cc548c5286608709161ec16c3f9661961fcab0c30d526e8992f13a514438950fe338a28a510e56497a7e2c41c22a4b52b2484a6943222324e3088a72246ae9832920b1444488cb24e2d5590bda722ac888b30ee19c549594d48e833e30c98a2664a8a1824449513748405b35593182484659434bc4e4ac8c30fe5a45291d1394bc0ce4e8c35143052116a11e548489c2be823a6aa5e4fcad93717a1ac98959242574889c60e22d4b685a91e474a28cb1c6509760994e4574588bda268888893a26ea589b8ce47c8e92709ca6e4d4a3927296274c3099514274cb0628b551c4e4568bd9622264dcb50da2740e4a5a922fe61a6a34e2584e5352d24fd111113042d51d3544dc618ad484d308f4eca192712a2acb291d0b21e4629822b48d8484baa9a474aeb120ab3054902cab232c8514d23aa38a39aa12119621c6197a17ca48699aa4bc2f4930fe9e84993a5044853511d38c524e11610a49766a468afa24cac9475143545e94a01f962608c509b4742f8e114a2ac618cb26a2749787f28a6d89d826d4313a554658bd14a214b68e112234d313024d497a221660b66093228e28aa484e9631162b4ab93f2862c4989a94d4355811a22f44d55d1260925d8a52422c2ac86189b3043041c2619322ed110d538cb50cb25e47c688791a6274318870fe24c908659561966289516217a6091b1c62cc5a9524b8cd)))
(br 143
(k 9 31 0x2ec9f29a3244e9772ea59c3d8a914d51c498538d536cab891a6e565353624c49392d15a3848e92b2d229aaf9452964843844896a29c077354a303e10c99051cd528ccb0f632e4795730c6686191d0d52349395715244c669821aa5448e92d15653c649211422a44288f2be2f47094513735253c909452e655cb39763344dc47466986354af95a186474958ad29e5145288f1c2324991a219a2ec6a94732c5d430c7916252c3d8a3266484968ab18a55cb38cd1a22a4658bd2d426ea88c513744c9092d0fa334548cb3052f03c9aa1aa6085595204b1822c49b8bd18659c528b54bcbb2ae4849706088f30c29cdb0db1c436c7b07f324484850db2644b82eca71b68e8a39aa1aac2897a9e50468aa61aa0ad3843d9571569a8b11462a4a08cd17a3243551d24612715a28ca693e614bf87b17a55d37196344b304e830cd54e45154d242475350fe29aa983d8c351c1ec930e119c384a392e28e4786a97a2424e4db06aa8e6586a982334d309a8cb93530d370a88d14dca593f2da58ca78c513a272658972ee324668ad17a30448d330db4c54d08717518a9b8c117a324539272dad389a84bd3530c498c91825a5991394841967089b9b6968569232c659819297a6e5d8709a6474af05295e5051b)
(br 106
(k 0 0 0x0)
(br 105
(k 2 1 0xa391b)
(br 147
(k 9 32 0x314478274ba89f2da2343c95523a4b41b4cd2423141e56509956456ca348c4dc5582b92a25ca530c2ea8d9692422ec9c9a205a90d48c9688694a619621864e53515526a2ec5699203f9865544c9c215b30d1d2b23142593511b324c193314627cb30b093d14a2c4549390e146d232d25942ad2d13e2d48992110d121325350e119a554869692b22d45292147448ca491d2366fcd792d26248465d3515f4342ad392fe1ac5cd2f30ccb04b49ca46618c50d62be5d98223a48c305591524d46497a1821ac4b51d4ec4d42b48d84b132304bd38c23a9789f50c12332ca3ac22626495926e55c30c96a1a46c589593341b4ab15a2644286593a1865284e99225c30caf04e986598919522f45a8ac886a4646c2acc92ec48c648bd4cc385314bc16a91a7e12f4749f12f23a908474c316658cab89ea36186e5933192236c189d18f4dc3245e9764fcc10e121a2bc9f9630cb51c588bd26e2ad35047996a182656725a07cb197710e15c9b94711e274ac93513e48d3b02f43344a81fa422ec279353244c89116a18c0fca50e11fd2f15e8e83d8be55c9f88f38c186708cb4e4a7)
(k 9 32 0x658444444bb26a254ab12288865a461965dd8d06d1fcac8a912a43855a661921ec9f16a70865862935444b1043a3623829e5b4bb444918471364cd8b0c919c23c565112f42729ba6210e46d2b0bd2be1cc5196d2f6314a19612ce26c4f87b44c26665a4219a324a7139055877444899962a4b492129abe8584c908d46c324968bb3843244708728c48c7f11b0d65e89b08712a2249189b19c5dc5d93e10e3985d94e50ca5a3a1761762f4a5a361cc9893513e274b3059d612e6564899231a24c4cb0cb27ca6870a6e11e3385597a14e909394349d82221d90e1fcbf9592264c44f9871363045890d15617c47926043aa252c4d90d1325549992d1268882252d2f4385391524d45a8389113042649f242718869111112b22944d49d3845a92e11121a2a219d1b13a29cac8b559c9b85da7218a35859d5144c4757f1595dc1c49e94129229453a5a4c459cb495f4ec5645557723a4348d9c224627223a8d86ad1d4849bace26e899311fc4b45a9212be26e91a6a1210c54744b8a759cbbae62aa46c96865256534498248b54742f4468e1182868ac96d2be47886a42a59862222a24683351d384445552be29438d4315526c54855a2662c444b48c125c264a49592be324b484cc9726c224cd2728683b8ad1c62a2558a914a32d2116109093a3b9391c63253502947565c8891e1211dca88a917a4e4608cd11e9183b8e32a23f8544a493d11e709592725f43352110d1c25553107e1525e8bc92138c32c619321524853b0e315a21a90a3a53855470931544a68a1a1a0bd3852d13b1c44b4a8a6a4e45495f0a7222bd89a8af9752ca334a693d545ab135272919134dcdb)))))))))))
(br 115
(br 96
(br 107
(k 9 26 0x9a83b9922da8c864b521c4628b511a21e5894f05ad334d424d2313544c8b8bf95f42c2654312111645c6188d1324e85242a52117c7d12107d0b56553543d531891925a48c9490fa232a1a5a26248c3ea7216713522c8594b26230c8b94724e48c9d828c9912e1424587d2862f4619b6132878bb54c9108d16a12a36c3584b03e5ac36c731460ec5a8878db30c4cc20caba169186d90b123234ad9261322d43e8860ea2541a4990db2f48b12745c45c85a960d64cd3b54c8f0a7a9a4b48998a2c4a48a712a2d48b92249c2445a9572f4aa92127a216988988ba2fade84ec8ba9a4f45e96324e4c490b2a2aeb88a69922ba192ab99916a45d3515529e18aa69512164cc555952e610b272968ca0b54c48ba6a25a58cba94f22e524d49354646553d44423c91957222618648ada6a44c4c93d29a4b49d08f1662ec519bb50d3723a091a4e5e5950aea9253cbe98a2ae9d96515d24449dd111207e18a18a18c91574c48b54e45744e4690923244491a1c45250b08b9332442969caca614c499f3624846484516a5e4ba9714d44cccaaa21264c89c9492164d54d09929e4cd19127286234cc96313222c49d3321e44c88829a325453d1271694644e4cc99519226aba96912344485849935464b8a660fa53d8d13516643cb515d2ea41ca69132223129c9160ee4444389713a654a992711448c93891aba555515b41b44994934a634cc95124215c27c7507e2546287d09510624caf176362284bd03ea662ec8b9660fa5184a8c9114192a88932645d4b5474d5)
(br 97
(k 9 25 0x11d25a47956b294d2e611c255132b64ac5991d1651c5190b691e4685591112a2f8570a9a3239823d1929a23455018c6b06d17c11c8b12e0ea4bc770bb266a98b314e559572b69a844cb19925644bc8d11226423d1927411341d3514e58cb4967135464599a52724c49596543c44422283afa4e49693114e15327496a6a2cc8e8af5542249c89cafa1e4b50baa6a4e4a981caba3248e8952aa13aad96549c15f565070ba4acaa8c926a2d49c94d24612156433a5e25e8b8a8a2213923423cbaa3228e9a8b544c4bc4bcbb2b64cc5389162c55c2ea978ce23c5395b58c4bc2aebf92f60c2b83716a4ccad87e176bb841d2d2464cc898b4a424e4af89c91a26aaa89caa22b25a95e2a29888897f2be55cac93b26a93a6e0b332429a4e49691d26257490a6a226598d62724650f1354dc2549911d0e42ac3d93716693893aae175154978b344428cb2ace0999134bc9c93724e44535132464771270db24e9b91e29a11e8c857a264755b12f2223248e94b1b624ead92122e17c8795f0ada6a8c96718cc7)
(br 87
(br 113
(k 9 22 0x4ac3597f474a794726a14d4d48b11914eca89095607147453aa228c9312b49c5e81d87d4ec24c5e86b1542ac4995206d4d44598d2341623586b49ca794d1aa3189a9562b218d3d2621468e86908921c06b47489955276ac9321714d48c926276538298935a44cc4c952132468721952424b5352ec5ac9c9952625e49694d15229a2ac468d527e5648e9954d453c4390f41c4d48e9274cc49ca7a7623a0ea2c46a92b2d44692710ea188789316241c2aa5e2764751914d0d547487849a322a4d112c4bc23c5193d2764d5212721a2624d095912621c4497926e2c49aa322428783ea6229a14c9788f44c3444986a90e224559355444cc0d47d2a418c1e49a8fa544b293d352624a491a2261354848ea9e2268c88d2964c49b8a322c4bc9936c26455499a9e6349b93913544c9797514f5e422d2d09909947445a3223a4e45589907d44cba9a207d2acad8a7916345270bb29c31693b0629a17656c631560e69ab2a1164d4469334c511)
(k 9 28 0x11308c95162ca7a6a49c1f53910a20e478a893926249d1108b0a41944514d272b28a3a564b44646b12725e5f8968c5a9a4c84ed6534449c899392225a8c52325445a90727a4849ca66554bb963113159464ad9215e45d96511625a938a713d48c5e4a59592b648c958db2a2534559071769a82d5134bc2645a8c929a9d89895f27a29c8c8baa6a4ed170aaa4e4bca68af91a2a48c85f85591e6288983ea8e9a92b064a224bc9d94e25e444339762a24ec968b11322f4548c9232838939351422d53d53c222ac927143154489a29b88386b1328e827aa187d4cc4ad6913228e8c84ca4611e978449520c94bc8ea4e13249c9a955156888a78bf0fa0fc5598a1562645a47b1663146484b45c4d4488b6899444d49592629c84c8938ea688224750f64449c88f09321c4f9270e22225596a10623c1c82908a2d42592b08b8ea6d8991565e98e23209094323c23d192a25942fd3553c4c8b51a2ac83ea5e232888919222228b89a89aab24448b899232de848c8b9211769aa0e2b24641d4d122e2653d10f242ca86887d25e51c5588b1322d483a560aa0965a53d26a256ac96616622c628bb28e50c4f53b2324dc3153508f2c423cab0754ad2705a9621623e8750565212c62657f24c5b51111a49cc68b68459269e8909bd36261cbc8c92764448b8d15a44845b53d654324b695926a0a55509316a2c44e5590d23444c98d2451302912e114da8b513234418c7d12a12a1c8a133e312268b498a17e2b81ec5544c67c4b91936a2647512f20e12a628b316a2643f079083464b48db2263242463a9662d44cae61261d4a69432ea4f4bd92316a264689510ab41d47474d5))
(br 83
(k 6 25 0x13713c4ec9a85aa16319264d45e969474ab9391922797f0f67188383e2621f89910b2ac4d45f1311564f82a90b2fc42d0f0b123c2c48892b23a2ec1d8590921942283f2e21742887b1322acc51074645489d)
(br 137
(k 9 24 0x638a91422c49395f12e4bc2c4549321064f87b1462cc1ecb52da4ac1148c88d15222e1b9561321328e92b21e4d43d8a618e3585e849932234428ad1522545a9a217e0ea598a30a343c5489723a1624f85095a1ac8b1351354642c8890aa2229985590a262264bd0bd272ac89cb322aac6849d391592f4b51312a28e8aaad225a5a42fc8b2545345e91d12a49c2ad352328b85a9a23325e44cc8baaa634ac8aa9326c42acb51a2474d50429561ac4589991a354c184cd354ec4649babe1264c8af8c52865549aa8e2724789d94d0bd31c530bf0d54d4508970a131c5e8ad13a262558558c66d845a5a1560c6458e311731c354bf2620d2aa8329320c65aa221aa68aba488afb3e354aa8445335d454835a3a4c85988a1c4bf88b036d372a650c9593e23c1d87b10c1782249715c50c448950f655c4788ba664981b8992a23152f0b32721566296a38c4cc35854a5e4ac264db0a938c45d1931c0c510c3387710623c178e311211c5e9b615c588b514c1ec978a90992cc4788cb3e14ca30598be25c2a89517a474a18a316a68836c4593e13ec191d2762a4418570b138c16cb31354bc24d2b146116558314b12d42ccd12fc730a911e24257c9a9390db222314b4a5e25e98835a5a0e618aa786d88e11e318a3574054b518712e234629265586a8628a1a321dc5f25a23c549662222346a8ba16653ca18970c63148c869132126af8db11e2787187530657cb88bd12e5a49793b0d2264628db0b33550f0e311a1a43185717a21c449070be23c4995f1b6aa8558e32328e8968a194b04f36d4f25e126358a78be25e1acab0db23cc706b10624c5988b13257c5889d3247d)
(k 9 26 0x1354bc31cbf1622729b92b139524559432d24b44dd0b1390ab1165a46295f15545c8588d2daac92d1554bc4e4a4a6a8884d52f2465e85744ca224ec3d8ab2721743a8bd464065594858d50aa2344a8b54449184591131423d7d046a22598a7aae17497b060aca225ad5d2a64ec525211212baa1888a6e22250c5d12148c53d2f0aca1e1769785da9e5249595b23248c9b88b9562aa2ec519372d631c0e4ab25e88a721c615756428447ad6054d5151264c79391591171752f055ab2b28b113948d3d11715d4ec8893f25e264b299217517e4bd112922a45e85993213264a5a0518a138d4f2462a24e496a1e176b586393e1669f8b58b529e2ac338c72fc2ed2f02ed552e656c9d9c68ba6a4382ed4d1554442a8368ca664428390c54cc554bd11731c4a85e9171645e4a9a6a1165583a85d25a544388550d22341d48b38c2c49a87511a2f47d1352225aa6224e53c8885f9692fc9e8832b627ca7b166a43b99929a5d4908a11110b34bccca566383ea0e1222fd3f14d1690fa63846a5e1323b85f91241c31c6b07d2ec870c717e27c4909393518a9788310727d7d0990d117e45aa224e2cc1e4448b50ea1a4398e224c4b83928e15445c48907284285671350bb13c388a31f42cc3e859a568585987d22e4cd19091314d503552f18a5449892d2ccbf8ad1462246d8278db53c5d84f8d641d431431463445585192a4443b8bb0d126a49c28cbb0ee26a558438939568b851aa29785187d22c28c5da6610e28c6892e46445cbf0a30fc2341f88709e1225f9660912fc990a7ad22446895a0ba244b538d1d))))))
(br 81
(br 150
(br 136
(k 8 28 0x14a254638c32a214a4e84ca165b45684c8bc986489310c3384384290aa0f22443909f2d426c4347195311e2745594d21626c529a25884c9ae18e9a8bc8633522ac8699e071264244e12624d42a8631642947197662454c8f28626cb516d2b4868850aa534718b31b62649a8d70b12ec4f8bf0588ca4888699e1c2345550e31d4244c70991c61324d94a0e12941d4990ca2ec3e83914e18c594e43845d95514e2ac619b515a2c4248395a44dc4dd2708f53ca187d0a52c49a8b38ea1164f861a1e2cc5d8214d138453c7099e1c61c6264559a28e85f9ae8c8868b317e43c4f8cf1260ae278d10850aa28e5298e1a214a459c60e4265530715b4214438429a2568bb07512a5384d8a71c2264294d113e22c568850d115a31c2c89f1162fc6b12a4e89b89d18e21c2e845a1a4c4c302cc791d4b10d109f27429cad23a19e4a8991b4c9)
(br 131
(k 7 18 0x1551229a8b3aa22ec5a8bf19e232478478ab2a519325472964f414a7196944c4e9770e356c465672ba55431a7623a324678b111e27459ca7a3256cbb98b13244d4315b08f51cbb8cf332504b396d23a6189b12f43c918d7)
(br 151
(k 8 24 0xa895344c9989923a53c9388e9364d45a8638a62a63b8bb44c8e95119262c2d8af0a50ab44c9a8878e217a3d8d607e54853d8b26c192a1a4e1365ad471332ec53cdb0c952ce311d09b5546797b2ce49ca988f2fc10f54d6b2ce1ec5d8db28e52ca498611d3844d837122264588bf1862bc4e94e2ce1491e4aa8491624e4549c62fc9e88f13a44cb31430b138c689792922a44789d2a6908b58af1665544c852a3a49c878db4ec4ec294c329e4d46d9474dc26a6256d2d226ace8a508921453c7117a1364c8a78e129262c5f8c35ac4d470a1e2ca504618bf1b6b3889ae2286384a0a762da245390b51a229c3e8912962ac4d9132a50d08f14b434939511865c4bd96b1762cd23)
(k 9 28 0x1370db4ec4ece309b43c9a89b966226c5899a1618691871a3a29a2feba98b1065249991d1320bd294294c70b10d12f44b0bd2d4af09929c1c6a78ba07b38cbb9a7316264568a716a4349317506b44c5e88524252cc58ad29a4748c8b398e6483254f4d48585fd4726a3255309da1a4cc8591911938cbb95326e6d89985897a2646495127c6b86d9272ce5d8f62cc708a726235c58864a4e4f45296b276276a9853a422d431d1315323c13264975166868a38c712138d3516752c434b58c942c5d99e2324349a843a4e21aa78c48b352c4ed3d13b21a475210bd36c59d0b13544c44c5689514a29ea388724e214c906498924e524598b513e8693a29ec58939765dc9b8d76fc27468886a9e51c484c70af59c7189b0832764cc5387190e26d0b13b28e9e89a8c9242c5a1ea18249562fc54c50d4114e2a24798114153cbf9770f614e4d54718329a8788b17636c26a26ca998ea58899ae4c44d53b07d17a214548ad0c215e33cd10b124c4d93128629c60d471351c25950f16613643cb51192ec44cbf11936ce309d91928eb38c313b54c9897724e674ab0678558bd2d53513660c9d8791522ec4d4bab4230a4c931434136a98bf16665c9d94114e918d094d4dd39))))
(br 144
(k 9 24 0x14e9b94f1c69a95529a194388850c931c4a9271761624d8a50c71f42145097a17633ca90af14a2cc4dcbd21614a9d8791522c4d10e310e524aa95d23a4f44487513a26c5d93709d35c5e8852d4564428618f25b49d9b50d1554c488930a4f4468176868bd2665d55929426d4d13b46450c418124b12aa2945a97a29c598db18631c5d8bf1ae9a82d48b08b4d4a94e431c538cf13b3444f91329e2a285886a3a18e9993915322c35d4d1862fd570a517519e214c929a13a9d818a6210d1551d0852f45a45d4aa8bd3447109b98650850a720ea274448fa1a25889b89ca4e5e49d9312924741896a2a41928e8d11711f44748727626a6193904da9ea68f219e14a688bf26e14a638bd97a2f66485ed594d41ec26cc911a2c45288f2464d4b396b1c633c4c54b51c38c5f93b2b259c988a118e30c9b8cf2acaf4bc4d433d4f0bd2acae8d11b62fc5d8b69352ae51cc309a9562fcc58db1768c81acaf50c1e4a912f29a4d89a96d2fa9e89ba461c626a678bd1a22a451d132ae48c9ea3a0fa192619ae8382fc8b07f564678bb17a0bd1f4b113b0a122c9d0bf5e421c21a5895e44c2b2898722fc44d3d2aa5a82c4af0af3249d89717e9982e22ec7915e33cb11926b84582bc1c8bd16a1f4552849c8c215e2cc410af16a42c1f87b0fe33c4a89f1562ec5e8bf47422c3287d2942769389b29221c2bd4d21615eaa852a7a15ec084a83d8f21851d13b24e898ac93d29e2c519344d5)
(br 156
(br 60
(k 8 23 0xb15b48c8e115218e5d5531311d4384c2afa15aa88618aa05d9c2998d72ca33c6189b2a624663839384c31aa888bf18e2eecd85f976222be8a1ab25ac23d2318f15b48cb310f4ed271271c659c8394f17644c6b893a7624c6d8c721c48d4d055d6554cbaa621621623aa32ae8898e107530c599311ae2ec5a8bf24e9b86389196d3544bd6515943c68d7d12354c53d4d14b25e5f4a6a662a698854d2f246838e590f38c44c9196d0bb53c618d716d4c4a1a22075384444554653d09917e1f44587096a35461959276444a506aa2654c384c72962225d893a762264ed432462328388c8e322c38ca71b62f26186397e9a844458a4e36c4989914a1623a85aa6a24e6795d17d28e6b867a2634a5d53117b5350d)
(k 9 35 0x1360fa5e95e2942bd1914307c6b93215e708310990fa20c9985297e2ea44cc712617e448d70bf17a6788d0bd214a90e11525381ac528c72da428612623849a8528ce5980665494a07a4c44297a3884295a1662b55d0af1545444c85395e4d45e8e12840fa9a8a52c4184aa90d18e2acd29651623549a8a72ec10e14a5792323236c2e8cba22312d89751360fa248939232263549912609197a579c221a1325f912166468c70712b45490a17a0cf1c6cb9491c2938ab1624585785797a57444455302308528e119cd10578a38fa4646b87111a2b49e90d142176708412622a48526a0651f4670aa368c30d5664ae94117e1c44689b1422b49a8939aa35c14889544354bb14e26a6189993554c14e35d5148c36caa9322cc2f68998e2ee33693a6e0ce0c4618c70ea594588651352944ca22137544979491c65545951329ea6856c6dc418bf1a289aa226ca1b562aa2aaa8a620aaa5e284718ad5445d8b117a83852898aa22a268899162504539ab4342945449a8b119d1915224630c888b314d4dc988939521135346d85529e35c598bf4642fd351271a22fc538934348b091ab23549d8d728653c989070d538c4dd27097a9a38d130a198e888638854642862fcd5232195351190a117a9a8bf2ac554890bd13229c508b11128695e488889473364d4838b6b3208b48c1250d1374bc718448e113638c7b02aa2268847a662468387084491e53c4f8bf21a33c38a260aa4bc3449b2b60faea0d51169194f2264354b0939c22c89186a9c24c8bb16b2ac2fc91a760a79c235c898651543d9371c643c5d8ab21a26c9db562ce4dcc08b6a7a5646194f12f44c22ca78aaa6e938d58e34ec2f297871a4ea385e8ca27629653ce120e26c5552f2264cc8f1131125649b9672ac12c49d352925e46a94b26e264a089b22259c49a1a5785988890721e2b4b29472bc9aa8628e28e899520c32c47085517e2945e8594c4b5))
(br 168
(k 8 32 0xc325e4c93725e26caf30e5b4ae84ed594f430d6b12f54c1ac7f12327aab86891625e6d89a94e2fa1329ea1e49c7184f450a26558878af35c344b312f24e5d8505130c959c478bb16656826d2726a6045096d1164bc708919766a84d8e142c49c41cab9271aa91864916264ae955216194b686a9a2a489390f50c38422c26cc30e129cc913e2ac4c8a50552fc30d591b626a6a85f9668884c8a51aa27a688529235351914d25e5742229a92f2b22b2a68f22464bd4913350c23cad0ea5b4b4871a3a12ab288ea82079474a69a22825e86890a2862845d88f354aa89191d20e36c294ab2a626c2fcd510a0d6294bd0d55248590f0bf4449913324e5acab88f0ad4444dc68a9a48c50d5313a222c2a322462fc8e8750a627c478cf15622c688919861534bd1313523a578b49234dc5350b0d543c47519224910c30552fc688bd23a1766a85fa7617e24888a6a17e44a1a1421e531)
(k 9 29 0x16623c5f8c30d544c9b8888bf4d449d0f1492b4bf84d9351c28393a1352754308793a444a189b2da4f54d04ea4e868254e12462fcb689b22214ea78a69ae6349d92732a5946aa3213638430ca0a4e50c869191195fc5493509e13a4f8cf5d41c26a96515a5348391104693a4f42e8cf17a3249da2628248d191234348513d2829788c90d294624569551135d5310ac8870fa51c7089911e29e8c94d2fe50c2fc9f27427c91b0e2328584ea7643c869316045d483879474324274e10bf30ca5981276186a68d711144c48c87a0e1e45293123a458af292938d72aa6a4c49332f21c2cc8ad1862929d97f14113abe870a0e27a878ab1c624e869371594d45e488a26292a1833c7917e2f53112725e2846b9810af12f13d354490cf42cd88b11235b45f98152438d3109a8d51243fa1a1c28988888b10e8e8858e22b449c524d550c444979430c42843a8aa08749c33d1108b44c4353109b30c858ad28628e6b81fc71ab26a4b28d74745249917e2da48cc09313524753d1e4246a488999e8385783d2f40728e85d24e6a49b95d16215544549345750d508b384838b216b13293835c618a549c1c4ca8774744383a99544c4dcab0d527424c9911624e2fd0b5d4624478e31562748791d14a1c5072241e49191d17e5496a0d507918e9a98514e344a088f2aa2244f8889324e86a9111622f46791615d49d0d14d47498852a5e2bc91)))))
(br 99
(br 106
(br 144
(k 7 23 0x11725cbc91316a2261420b8ab17a1dc5f8522e657836d434cc53c329370ee2d4578508524ad2f0710521f42390b0fe2fc41ad623c2163252726a2f436d435741f45a8629262ad474749989d0fa49c8994f0fe18c4f85a9361425785b09b36c4184d91e3145f8bd1542747b08b8c21f82e25aa5613c26d8309b36c1e49517e2ec628650f62f45309b0f62ac9789192714426d1d0498b227a8c94a14a2ccc909b0fea588e8bf42cd1)
(k 9 27 0x508f21422f270870932464889232741e51d1e48e8ad1762f44490f0793849190d2226245292228a1f4464791541f45055d27a1e48c98911d264d8a4e0a18ad2e65759904ca3a4dd63514aa83e8891929a8ac89243488b4a0f210aa2aea17e13a648621222c6598a612214126c2cce12748691d09b156529890ad3248c889344264264418d11662ec3987d5145e8ad142444514569753244649a9271923684e92213d58c3c8b3474449891841ab464709111894f42cd232748eb022d658c8c8b8aea3445f97315619c2ad470392b4ae86d0c95056915e0da44c059932285555cca38489235342cc34a7a4d4244264db0fcaf04298944c44d4719c50cb38a133249cde95a086ae84343e95eba89383a93624e558493444bc429175145cc57a321561764d91212219e24513092136978578da2ec5993d384464628870373843f8511a22e64885991e224294264832b42bc3f1831971fc038910be344448510ea2149b07d27c2cc9307b13627a7094524ea38574e12ec794e45742b670a562fc4d90d14712f4d44992b27a0f27098919289889b2a0d1244a50b36043890b0a54642a889889aba2f424caf0aa4345290b5d4272899115644f4ae8c521a154318712864648590a1392562bc7948c8eb0e175056a3a294a99371e42b23c979444c09450ada4e9c90b04f82e8b8a187e48c222939412f25543e93712648c7b1450fe2e93613524c1f8ee09f0a224c3d8f21cc9991e2c626a5e40a270a725242b5451e41d49b21e4744d45ed272bc1449d2265983d95625628e1fc4985713921cb29551552742754526c2cc9c8432ad2f0978979663c8ae9125d826cdf9412b29396b26652c5287322624c8e935086936474b593326a5759328a09355d2b0763265d9672fcb5))
(br 136
(k 9 32 0x11e2aa4c8ad0954cc9a8ac84f8aa9412ba142a495913eba89d2645646b1794c4528bc8620f2132599221265f8c28a993621c8994117e26248870aaa2629e8a523c30c2fc992b44744f4996041ec3c91d344b513d13d26aa4b520554ae8c2a49c24749a85d072604528911422b5890b21c26484c4acaba2ba4c8c91224284c98a132388618454642442440a23f95e2942bc69564245490b507cc38428764642bc488d78ea2942c99910a7082143843b2bd4d0915749a87084216a21d730aa92b264a693d0ac8b230caf26a464249750da3880ba9aac65343487503e2949e8852b41b535a0fc5990a4c853c8545c98933038585214b2b322b4a4935113574ba8490991b44d4c30a10846718708b9224289a9865d43109b17e1ac4988306210cc096d11e0b228e4c861294558c315a688384b5384a79771421743a87123230c938ad0b260453c93b0a25e8696d262cc88694a15aa68428ac96a2b449ca500e21a988939861d56304996a264488751b4214ac8752bade82ba7096a2641685d29a1d48c86514a36d750d395a1222d4a50f69a8a195f1c227c3853115a4658705a9224f4708508a52644184d4912b45753115d0bb384851375342cc2d4bb14a51c7193758c2642d4a5434264d15cc0daba9273821c2c386517e464388af0834d486949084794e42ba428a5085344618c55a41131e461aba5b49e91d29a504d498926a3245f85a9a215a3385d3021645d885232314388a52d22a84a8990d119e2f861a6a554344b314f10a5283c96a26a979431261a223c1d8bf1562cce085511911e619550b3186264b50ab16a8583da5eb3817cd1132186649360e1132704aa8850f6b385aa165a49a85324430cbb04ca7a30c979271b6878b48a39321325a98a1c223c2964c8e127a21d0b0991c436d39147314c4856ad27042d4550423a84e89513e49c8587313610a529311662fc5d89138d2d)
(br 86
(k 8 24 0x938d128645cb589f1122848732436d330c92bc2546111719449c968890db2449908e9323a88984f8ba21cb511329223a939330b54f498aae2169186492d12d2445084d932224a508b8a50c2a18750892d53503a8c94b4244a526a6243087f30c19236c7b11d22e438a29560d15c49694a13649cc30a6a8a8786192d4d43a8939120488ba2a51d22643ca096a0a9514b891311e244a086914536c5285aa2e2849905a9662945f8db17614a47a469786144aad242c9191314a21c4d96314249cab89922e2626197a17a324ab86498649c5aaba1752f4c08b1a8a085344a525a48c14a689861522957d0694a52664889f28a14c22a6a142514428da26a3a8285352d4186294690a2264428f214a98a72089a9a618ab13e2fc9e84c90e4d448cdb302132578910752d49d)
(k 9 30 0x26e8c9875341845a97719e50ca7a82091464c31c22b6968b1870a6e918a09232b6385271192464f441893266314af8a0aba5f83d857a4e58d5915b0b98f691ad60e14641e52725a21d0f12d0e148d4b062a32226968431424f4ab1672ae27caf97f1562fc6194f24e2ce89a561275ac4f4bd8ac92310e2cd5d26c6d8abb3e2ba2d833b120f2a588994f24e33caf1752ba2cc9193353413d5655d5140f29b8b30db244c313d2ac44d8745c0a5564b393751caa94529a1749594b17e8684d849ca917414cdb1214c453d2302a936618bd8c315e49c4a91317e2f62be4d8d60f6d58af86b62c0ea57c9b15ecd85b17511726ce30a08c2244448548fa30cdb0e321e224c493118648d4b133314a51230e329426d0f21a1c648c7b0e32cc67845c9b30c93826ccd96a62c1d85b29e2cd133842bc672f65649e83f0f22849394318a0bf2952d13a898b30db62c49c7b14329e284448870ee564af8c517e2cc939735aca58c492d2ac2b24d9c22265152b0e122657ca18bd17e53c18a899b62ac286a297d1455d52728212626c6d8b34b451c9c85b1c61cca78b315e6252b43462451d1317e38d1d16528a312aa8db1332f4498c91132e6a689ca925c4515410f215e2cd9f13a475170910a51fc9689d24e6186186da5a49d230898af4f4489450a50e31264d8f2136b2857aaa316a083ca961368e83b89b30c4f42fc9b4b42cc969560f64e824c9b4acb5042a8a2cca587b1b64b93297935))))
(br 93
(br 106
(k 9 34 0x22e48a4e21a6b87f55c3387b0939172fc71ad62828394329a1ae49d3d13d13a878938438b32d52b05f912a8848a6607745c87839256a284509114c2723c8fa21a224a093d11717e6bace10d1e44395e17e21c8b8c514a35d1116713a4f4565452542768b90d27a274ae84595135c229450a66d848855a4e2bc2449b12e25456857aa22cc4ea5e13913922c558af145274bc8470534cc911394f42287d1a427252a321412d236cd098115e444149221645284522e1f4349451455e47124222e20e24c4189f2321112744990e3e89b09b22c27693a1a0fa434af04387f5744d8ae9161161f89709d4cd2101e51721a2287d2941244581c8a6a080e46bac61f49986e09735c5f88709ca224d86b93a1c4bc85fab224c1f44e4d71125296a5886d8c488b0c61b45e89312e272314af1432b45a9221aeae834a8a2549e8c0923274122a892f1c44e4792324846112715509b574b894d48413a23252b32614d083e93622ca68aaae214a9d8d08da136ae87909b525450bda42136aeab219913641d2160424e90ad25e449d8709d0552942945f93e0aa22ad624e29422cb329a4448392f286a8822c93a8a2245898725e0c4218550dc13aa2a660fa29841c9aa4214c4596b2225b4b290d282579921922bc45c9b1561221e44294a5ac3254109f11615e908a51f40f23085304c3149086d0a44643cb6a14ac48488aa286568bd1592d45a4868611b621c9e92f2861a48b8d70fa44a3a2ce5642986122e5a4c494909d4bc5690b2aa4448691d09d30614cc486122259cbc85921a5245e8ad574a085e4b12220ee3c85911614c4bc690f60c2438a292735c1363caa2274910690f22b452a7a0fe27c3b8490f624c4593d13a21c5989e885917574cc89ca6a246bc91d1e426d4912e6245696a2a221c891390792c4115672d26b4b894918a2f4348892b28c822d5916a4bc628610d235c86889214e1)
(k 9 39 0x1c65f8db4e4a49190a54b43d87909218a2985d086a7238c5f8ab32a5c49a93d4c44b4b109d2d42fc1f50d33c43496895a6e26cab89d14e61886a3a1b633c5f8ce186ae847422d894b4c086b1b630c988a696267cae9920a136c434b125a6448c9ae2a618a5544dab21a48c8a507b3243258b0874f43249d0b55f4274e33841a41ac6d8888a28ab1a52f08e4883b27a21e256559621225a8290b11e433c709520b14e48e91116a5f84bd8b224384548922b64dc9b0b38890f64ec6b28a24c11cb11b64e85389d17a33d430959565088b8a486da5a5151d13a17a5485e8a94e436c4725626293836ca921e9e8b10872725f89aa2228a508b538c2f445966569211392325645f4b10b12844e51721e35c4d4a687b4848e845c9f0f61148c8bf12a4bc3587d18a54445859294650721444fc3d8ae13a469490cf0cf30c6906b9625443b136162248530d718633c5f8c50b11a46709d2842c42749c94a9084bc9d6740e258a5a4ac1941a4a916226d0f0a501494a5490a0f215234a3a06508e348393420ec2489b16714a588a12b545061aa28882b97a2722ba8c9212244646192111912d224908bd16a1251d18a3162f4af11d29e8889c8a50babe8579621624b46712b276314908a12662d45887d25a23ac49172a4ab12d23243c8b842aba2fa908530ba2a43896923a648a893513a4cc1c52d2421125784489c97a8c8438bd18c2d2a291a09f36ca91332425888e93605d29ca093322e6483252d4444850f38d07))
(br 87
(br 106
(k 9 31 0x992b21232655105b4222588aa286ac87d049384265550e13449596a36d755243450f0c521a5549113d44c21aa890a5a42c8690d107f136b98b30a12b22a8a188522267ccf0cf234286554478498aa2acb521e7083452328643c41a8e07923c418a10ca588428623143844f8053020b43a88d1621a42a87d2f4384919512ca49c2d4d71b6222aa93b18a2343ea920b55cc6d07f18a1f4308b508f22c418931c64888b9110bf27a9191328ec48a498108a44cad0ad1330aa3c9411562d4aa9790e34bc20cbd24616a24c368bd0d24bc4696635c6d8558ad2fd3502f52f2d458d3517e0aa688db1624ec2864d8588a113e344ab04522c245352964ec6d93751c2b29393b17e294959326c42444ed2b5045cc51d270f62ac6d85e0aa5984c8a396a2c43f86d26a1a4c0b1218abca1a9c84c84882aa6a38c4789b35a524978b31495d4b49412663443149789b0fe18a8990a36c246c687092f2141e84b25621c36d170e15d49a97a2564d46290f4353913aa684c9921395242c8db10a5c40b14e4678709669e9a23245e8950da8c9324d4328d71365c4309992aa21c838ad2822f44d4559554bc6895118a6242858d0939325f84ca92116b485927a2546d8692323251d11914d2840964ecb113621c2c47517e2342d4a509b24c4ad4d1b63c8628925541e51d0b51643086902991648c3f9a712760c9b90728645c998c1aaa1b69793508313cc90bf0da1f4628ca08c8c622c2987f20e3144999226c3897927a23c8b8b51ec2664acc917e4644d89d2f20393251712638c38966159214a493d0921b41624587b12e1941c88d1262548b8b31e40f645a1a1168c99e2f42b24ec2cd4d23a1d49e88e8a2254792d232a47449139624aa8a4858ab26483d85aa862c8938712944f46489d2ea2c43ea320795655134521)
(br 131
(k 8 36 0x4d41863887d18a4e8612224fc909864d4a594314e22c5889b19e2f43694918a2b29eafa14c56899113242aa8186908c55f4458bf17a4785588f53c428a7952062a9a90ad209d26abe9c227a4d53b0a926a9c825ea8919534910ab2d426ac591928e4fd6505346b44c59cc32969682146293b12a5249aa9a2a4aa8a791114e264b1995276968a19112d426cbf0a729a544a19553444e52313a2aa534ad896a763844e55906d4f44e48d16a1c29a98625a13a369922864d5214dc6b8b48a94742ac48cd120c25a8c88ca3a4d49e83596a1c28788d2a212d1421f4538632444b53911d2d44b4852c62968785595229e4599e56425a2595111a2545491314f1f453ad219e464879350fe1228e8b51c2498244cf1434b51116913d4e4a890f222998a795923a4d42849a99e29c3448c9372a22848b48419c56c4b26ce3)
(br 136
(k 8 24 0x21a2cc25443cb32743684c99e1324689b0ad3855118d1325349893d2925542903aaa21c84e89217e428b11a224e1321e50d2be4d47084d95617ea88e32d2ba8618ad36c4dc589690f65f4509ae07b164c50d218a2b44e8db1ae8c82d4679131564c53d0790c407e624d126216a6188d2cc4f84c53d1646d8688b52fc18668a9a17e2ad49155244244aa98a28e2da5f4c2a4e4acaa868b122265f94d15b4c42a88d0a15a422cc50c52446d85a9868681e48c8e22c433ce31c21ed350bf18a6ba721ad2b4aa992ad87b0bf36c5586b31258ca39772da26e26aa898647498822c35a6e30c3d94749ca185889896a244599361392d4528690b24d44f8931352443a88b10626c429c21192444bce126a2d4535393142c42d4d117e4c42a862ad23850d10d15b2fcd70951192a25f9c610a0da5689933c2664e84e90a5a4528ad324344388e143d2d)
(k 9 27 0x4dd3d0bd484a08912a227a4c810a9092323c878c322e33c688c553414a909511863146792b1492d45f95607523ca688519e29a5e861a62132549651223849f9414341a2a8886a4e16a31848936284504a90a51a4468bf86952743490868a9a1b68788d0e34f49b9172465e8bc8e3384214ba8a092f2fa8989795b43c5045aaaa45c6b88997a8b97f1664bcbc85aa9e4ac44d5928238493a6e1ae918555372fc1c258d3724e45c8c8db21e6182d40e4a56fc50867a9a29ad2893a8e30a1e8acaea282368db4343443889b11e2cc708b106b2fc618d72464993221a21aa798a9c8c915527a4842a2529321215d50d12a21423c8d095384628c91524e85048798b2660d64c8869862caa78a79265ac49c998a932e5ac6789b04d932498e344c17a3146187319e1ec59a1a7085e9471a236d4d0e32e290a5e27a8c84da463252d0b521a1a248c6497b0e6a8a3a4d415236a48a9a4c45352d1314bc22629a4793314eb399d11a49c9884930c5357912d2fc4c5351420bd23d431332cc4744793306b50c878db27a3444c8790992d44749388f2eaa485aaf221e9a8679354c459cbf098a265483594212d4742589b16a599c61694dc4dc879194b48b8b562c16a4c8619c24e87097d324ad))))
(br 168
(k 0 0 0x0)
(br 84
(k 9 26 0x70ae62fc5cc67a4e29656c459ae1135ccdb13d23c2fd3b15317a5046d93b29a4ad891132ac08b0fc6288b9b64ed9f22658d4506b97a28a678a297e3148793b24623c671261b62c458c5595729654c5393f17a4dcc507d344ba9891c25049989ea462d54714726e33c49941246246398ab4b44ac4ac2925a868938b50ab2c44f49b26621c2ad2106744c5349393d24244cb312d29c19c5a89b09b4b4bf21e48c3c8529263122f4db0b32420cec48a717e688a39892741c62e66788694e2ac3288f05d2c54513a15696842b12192474bf13748c514930bf36c5cc9c8c4842ae64cc4b4bf0f2274b312619ea394a1b624e7197a10e0e6598bf2d4990d12422d48e93f26a4ac498b319233c9701b95607f5cc44cab5e44ac930775544ad492e24ec4349709929e2622f44c8b145c868a3a264785596a26226cbf09b29cc54bc33c33c4385992a244899c6113324850c923424d53087192538458b54d425e64a6e2723286493e10e4e85397a14e262649b60db44c988b32fc8e95a0bd1325cc6292d26e5596316209099e12a484ab1222d4c511a19e588468a523223c5897e4cc475410ab17e8b8a68b543d450b9a8a4849d025d4529436d732462fd530cf38c17e474b49432aa5cd4129a6881a28e8bf2d22c44795638ca9b1223a5689d99211e2c5471326293d2aa504b189b3122345684797e08f22c5f93d14f156a38ad19e5e82d5352421e5871411362b49d0ab0fa6884f99216a16a56a5a242314970c51b618a5f8bd1922b51d44c2644d94e31251c5289917a23c24cb111d27c22c5b26e23a559690994fc2c46709325c194ad1363244e9c20a29324ecc50b618c4386912662499941069274468971c218a8e88313f2a65f8a999208b51cbd35d07)
(br 156
(br 69
(k 8 32 0x18a9b93d28e4ac5f9412ba24c9912766d5d27a1ec4f8cf3565acc48550fa504528e10e66045394b2565b49a93b48c2cc225350a548c4d93712616614d2b09b2c4d52621324dd2d1312ac2ea939351265049892d0f6868709270bf1666a937091434385810d5294434a98bf15a2ad310e10f26885f9ae1c248c98a7a1aa9aa220c54b44d90f16651c5581fcbf15b30c4d8b31562247184149c4b54b2ae2829b93b126222435310534ad130a116290833d2b13548491890a6e26a6b8e31114b507)
(k 9 32 0x899261c29686a9220552cc388b11dc44cab05529c1c2678a71564353f17e2269886a8708f652ca193511233c5389a9264ac07c88956528598551122ac870d535c44c8688391115a4d495865154c30d526a1c4988ad24e23c10e6a87b11e1c4718910912fc629661263183d8bf3440da1ec9391e2cc5f8ad26a294959861a219e45ca393b3546288f50c1ac9d9ae0d6538f209111224c9f89f163136718a70b22a883956264988568a521a1dc2b49b1aa0f67185907b27c688a71e40c35f46a8618d63c93f14e4d4d71fc4ac34407d53186222868e31131c29790f2ba4c52d01f4ec9089ba2e2a69180fa6a132ac97d07f1566a9450e10991a22243852f24638ca196d26a96917242434be8d52b251498aea19e384242a59aa1c23d8d112150c388c50e141c23d2d0d50f69a84f89b4442953b0934ac24d3f15433c33cd521a154af8a712616624d350b326c3185897e4c4354d7088966618ac8e1314791cc1e43846a9363c8991862c4d69873121ac1e55917a8b955137574355410931171e50707951c1e50d05152f0e4354790be9aa554b68bd45c62a4256c9d8448b30d624c6186a8c31ed350594c41e4a18c526257c9d8e115d2652b06a96630c5f95a2ac17a838e11072d60a12952151423c3d90744c41c5f8761aa6b9351214ec30c7095656c44d2b1731864acae93d28633c6b93b28e4c8ad0ad0b298ac61264345584c94a4d4838e34b418a708d72624b456a7e1351c22e697ac62924349a8aa0f6cf8b1ab2186c095f0b327c434cf08f26e57c8694313e3c8a516315b4ac8b981162294d511353c53827d0d2fc26c498ab29e29444c4921a2c4388a717e6883d89b35c4ac9b8b125a2944c93518a1ac5390d17e1c455897aa69f8628791626245289328624456a628889784f8bdaba25e709365aca592b25a5b49a85f9aa4fc6793b48c43))
(br 164
(k 8 32 0x58cd75d44890f0f60f2868995744e98d49cc28d113155421ce12ca1749e89b95d122504afa2e24e9f8be95a1a29992b286888125114d4a28a5a3a26a968588719c24ec30c9917b49c4acab04326c2aca71232221e4588911266882197e18623a4c8ab1fc1e433c969329f87089123a1329693512d132588a28ba62a5e2965d58108f05f89b23c628991a22ba708888ba33d7527e21ab1888aa64d4574ad1c61c2a291d0ad1c6a198155c30c50d7522418a30c9919e2c8be870a2e5d433c448ad4d4385410679c2ae84ca561c2878ba9622eaa18589a22c653c8ea228382ea4211709f284d72664bc9a92b19e089162ca96d14535c8b2b20bf49c5990e12726c390d71164c89aa3a38c498689560a233c9187f12e24c4789f1ae0a42e9810492c4508393841ae8894b15607947545112384910791225745916b15d3853b05093621c5f87b16647468897126684c48ab484d5)
(br 212
(k 6 24 0x25a5e48e97f17a345651c64d4264ad2da5f45e55d1115044b485b224344d42651d5144488eae20559672b6444b197962c718e12464acbea0ec48246a9a0e1c49a8afa8a38c8690b24eb5845ab21322255726216222521)
(br 172
(k 8 31 0xba93e878aa5992f2164346d51313a2e64d9890b321a5f89a9220fc9d94731a2564b88f2aa2864754102128a0f4284cf1224c833cd54f49880aa6a92622c3e89b09a9425cc8e89d0d64c4b318a6245ea421aa6643987f19e24c9a890a8625c2649f0d5634628e117a2c81e45988b1261122950b1361fcd51c22448505909223a45c9b93d08f44c5e8c5262cc844a425584c89899e2aca095513a2c51114109309910b226498732cc4e89712727c384e31352fc4488692216638c9b09d17e889aa226444ab18a4c55d1452ba53812448911264189872ae1e49893d11626249d5d0bd4849a9860b32d68e9372661a29d82ca262fc50cb1122224484ab2221aa2488e9361aa9184d5233845d4bd1862664c91718a4ad81)
(k 9 29 0x2949695d30c6b93f27a514b58a999e62428a1ae48b323f927216222a189687b2f462932132ab89390f1271c2919371414cc97835d415146650d2226a809b3544c85d2ae164be9115058928a248310d726e5f4b892b0b245c919551864f45e84cb124ed810b290d28a50d2d27a33c6a8f22822821c2c499e2ba8888b1452fc624d50f2344ad05e9aa19e2946b8c51562fc6a92317a4c83112225e508559a225ebe8b88d755c5ac978b225e3c91121a8e8558bf1ae9a89a82f08a11e3889aa564ec9793326e58cbd85928a23a4bc899233845149e90f2764bc3557557c17a4ca5a26e888c489b09b4b5430e123a3c82298a8393108e8d50cf1aa55d0d264c096518a2c443424e9790f14a4346298526483a8a2223e833c599421426a8ad25a9a89a90d11d3556d067a22988d684446aa6a29c8586b1362541a89910a3c8d70995c41e565135314445550624c4e1096a824d4568851aa254910838979c257cb690d474a084ca4e17e9a90b2464c4591471074b4889a2086a5a18698a2219e6a94513155caa8868b2aeaf20d533c5f92f10730c9893b0894741a9272161c62c444a861862e8c50793445e45917a72521))))))))))))
(br 112
(br 102
(br 101
(k 9 31 0x10a08a5d93e174475892222baba93d2aa1f42ed7d0793151710b222298628c23444448b14513a14a1f4548ad1a62350f17c2b4444bb5842b4548fe13a5988b85193e6186889f2468684e92f21c15945c2a54d0ad2943e93e4bc91a3e1cc30cab0b895d2622ad6910d28a21ab5a924f4514aa9493162349993d5644482e8e6262478a293a28e434e310d23a22c4789d06511e27498a3eab84489390b1e4a514714a56455a3213e1ec5648694a0ba6189d23287886a461494749e931286be85597528a2b44689198a5944f55913e36d6108696513aa48792325749ea220a2a4e6991f26623c9797321e1c6989890a527423d5d2464451708f8352e643d4515a5494e46c15a524ba98f2f2634ac93116653c6894125654421a53a469797d17d5342929792d44414e91a7a28e6351b23225a25ea391b47c28c36896a22464b490e25e21c718718d21b64497d2364651d116155584968b0a1a51c2ad1113327c8e83683aa1a344c316109d48c559655042acc295538c28c28d1128e8da4e2668b95e25e0db2ac524ad1465d43695518a28a458c34742596114a156888a4b5a1165789793a27a99849d1911929c53511344ae85591948c2929e9272f246491a3615e27ca941c29c27436c9694212c9f01249f194a90a913e214214a118c2a45fc9d0ee4f4a38a10faa683c92d2ec4f5230c54440af1ec9693d0fa164ac9b63a84296309f2743a9221522e83e94610a23c3a94513628cb285913e1f45090e2cc2324e82e9222ca3e8a089d2144652d0c52bc59559045344ab06d9522842bc8522421a5e4a79331175c4598f21b63089d08526c47896a2248c4393d12d2f20749194329e6b49ea32624a0896912266a684e8911795144f98908a48c0d581262434968792a40e62250b17545c918a6a5e5e42ac2e8ee564465110ea214d1294c7)
(br 86
(br 103
(k 8 20 0x312a19b611452a5e2d45d23c690771b44484992a548474a720e2946114925a55853aae15223aa28ab0ea4ecc699146c0ca54a6223650d190a28e6648538892a620c3f8d490e1dc38d4f1562468da1627a46429d2d262285110514a1a3a5443a8a529c4796d2324c5790732462ac7189196a21e85979123324a8824a6228644aba5342ac5145751b1dc899431c608546c4488325e23a3ba8e236c58a7aa6152b083087714c1855710b2f24749e95d14750c9885b2c25341fcb305b55c3709195243a820890ab23d232d212c9892d2ca12a525450ba22643c9312f5c42548da221195249789f0a25c4368a110e5a98616608e7191f2a613c918bb0fe43c23d450b616614ea19a641c47c938654645751113d2bd17)
(k 9 32 0x4b4479865e450885282544be91d2ba5d49891f28a22e43caf84b24e51c9b8a915ea18464c333a544a29790c35a42088b1a2144549435845185790f12428653849952544248a315e0d29793e11e449570af3244dc47d2f2ac50c8f88910e2925152f19255c3b9852742d4a18b110a2acbb0c3088a1e21e4983919228c5494f27e22c9792a344558bb10aa689e82391729e29c99a92284a294323e1fc418850be86934a5a41a5750da9e99d10a2c44dd4d276186a291f2868c8428921868e8c593e54426e619452240ea8c95125ebc84455d23a648a941c6342842d4b288923c6495141c979432621ac8591f10a514bc8931522ec8ba362944dc50c50d1d2821ec41a8a48c8987714543c30d4d14522447c248e62942c623c9d94e8c887afa23e614b295d27648c9891923a5f48b99214e5584f51d14223c23c8ca4659c4dd4313d44c878538c311e45d1f0a711e9789193a83843d3710f4bc4bd2d22e578918a7a1eb08978838d650c8b835262285110a2a8e3245491723e4bd1b36c444a194d2364fc8f8b1142614558c90c3514488a51522ecb306985494e8b92b2262ba4b43452f12d52441a1e23a45c8715108f1a51111d21e3f88788b22e574891312ca545572820d14bc5495e0af4bc295272229e887a9a46c2d229ca1a3a23c8d88924e2928895d14a324a897941ce3))
(br 81
(k 9 24 0xdb0af26e4ac18697a0e312a795748c30d1908ea324f90b22612d5248592336252cab98d3025748ca1e03192aa4857a321d496861a1e3444294f11d4bc528b544430c539410c35545288b324274c2896aaa2d4a88a51565d85785a50f0af4cc30d2d22649c5da5e544459574344643250d50c21c25657a5e0ea5893b28220e2c49394e13e5a84fa1624c2bc9787d0b1564ab0bb324e30af2ea4b42bd3730e574ab88388f2d65e48685f2ba9394f0d642c498c917612a30cc39812ae4b4ae979142314a18831161f4688592326da3616a41ca91272165988d8752bc1c82d09a154478bb055174891a208d992c08a221a4282bc6113e23c869310ea324a50391f42943248512a4443a93a0ea164528620fa214a1075035324558310b25a42a886942344b289207b0ba2543a8c215c8585313e24c5295523a4643e98a11b4644485d2442143a8448921f4214a1085244889851a2464244c51192952d133282474aa90f12d4bca931c524302c4a3a31e8695d21614e64829cc91542a264aae192188a591621a254ae93d2c255cc28c507d52452864916b48649615e45cc9194b282ac84588f53429464a2618e4b4718732968c8434a72ba52cab91343c46421c4894e18e1ccc91561663147d11911661850a5a10a248b54443142acc312763c2945b149112a888caf22d464a0e21a25e96952232164232938b35744bca388d0fa54843848a322a41f4e32561ed4f07d12a448238a614f52c8b11d41c53c598c51522942a4b514f46439a462325249598608b2ccc946ccf)
(br 71
(br 136
(k 8 25 0x8d0c35449e8650ba2c84ed495343a83098a22eb48d113d276a492a62cbc96d21a4fc5798131a055a4654d49186ba8bb12324e629430c322e9b8d20c518e56c5da4e26c8991b27ab2827dc92d40923094f2a6234b29a93125e41c969062254d893d4c426c6390f246194719851a2584c09071312bc31cb08e32be9e86193d4dc49d510755a431d0d1e418653c9e8550baa48751751e44287d1a22345a9514bc07b29ca11861f4688914b431ca503cafa574d693f0ba1b63a86187b49c4f8a71143a8d326e46cba96902a1846d8ab1862bc2ca5a2b23e89e94a5b42bc528598f2a684987514a5348512d06188aae8d131a524490953024ec9f89f2c25a4a68a695e1f4c696d25a2ec3a8d229a2ec6187527429ea68c331519)
(k 9 24 0x5d8b5232504b084910a2accf0f216a55ca90cf38c9b89b98915353c254b295d0472cc528b5092a081d88945c3c8504b50ca45c624952a445c61b4a07d0ec4287514a1e5310b322e66c5486b0925348f94318a54cb2b02638076a094731d4502aa6e4c5791230cf45c938ab18659c9ba7604933cb085d2ce4f4a68b094d30cbc91f6344c4ae85daae5149ba7eb095331658c9891b26e2824349e8cf564d0886ad618923633c8947c2cd4322614e31c29c6394b22e2bc899435ad4f13724647c5597929ec78b594124643c969a20ab33ca90cb966528a89231665e4c491b1562a42a4a529e50c2b8af26c18626e919362ac8f8a70b6a382d8c713652c868a721e2b245cbb0a4a1e3d8a38da2ac579c60c71412bc610cf1f4619590555a49f89f13d22e2147194e2ea3c95115515654d1f1172361e5450a728e46c31d234b410a5782da7a6884b5371c6878d28c48695d4899632aa25a2bd690f22d2988a4ab2262a28a287d5044b4d121e869b6978156a392613153d2313b1746d96726e698918a484391715636c1ecc71865a41252f5d42554d2b29e8c515d594ce81253d2864fc468d12d22245485aaaa314ac9472cab089e8b526e27c4a99d2c227a6195d18a9d95104ea764f4698c725ea28a694a17929e5354517427c6990a47d07))
(br 66
(k 9 30 0x27c38c8d95e1f41168d9372665586d88b92a308d115d29c2565598a12a314a693306914e47c97a922bc8689250c8b9135d4534311896948e9550c95141c92d0b26c46898e236488474af29a2ecb28719160d655855a7e19e4dc8987d21e6d864a62176ae95125a45c488d15a42bc8894a1511645a55d56433c8896a0b294d23688947216344c71b6176a891f0a54b4565170b288711a36c688952a288a5e55431c49d334742d25792d27645c8e9552eaa18614c7324d48c50249230ba294979554c49696a1312d48b8d151479079087222a489d2b22361655d21a4dc4351f2aa5141e50f08b534d30b52364ec698751b6274578a4a3a324a088e91b2ec2d51711b5b4274a512d2ba6294514147c5743a91d55c4448f87f15e4ec7193f1a622c87a9a8c84e88b15e14a6887d2a24489988e94e13a2bcab0ba24431c8e96a2d2aa82caa2266468a50b508b474a69512d233caca8a19e14e8898a18e2b22a8d32a246c4689d222294438d11166d8ae84ea924488b87d32507)
(k 9 30 0xc727642c5596624c9192f0af126b38979761a2a1857897a822ec9d9170af48d3709126e6984bc9b53c2bc8313736c8986d852a6e33ce304e9861f4af9271561d4274d30d327c4885aa1e18649c5592a16a5d88c8ae91b1652ceba859a7a474a68f26241a5490ee2b2274490348b32545909331429c8e95d15e5256903ca32574d498925e4342c8754b4c70b31b61f5312549d94332a6148c8872925444988d1425349691b15622c5d8af32414e638bb18a2ac4a8b31a64189893d1734bc46d4329e43c2ccab0c720ca688da5a12a30c53a1a678938b522e8985984648e94d236344c70ab33c4192a12729d6511a43c5d9c627a1668c8af2a210d31d2d29a25a878d1295110a198e2c4558554db2b21b6b39431750e4254a94f4284638c312c4f4918a92d42d45d18a0ba24e2eab9a5e5349d9372665744f51b21e565450af29406a30c953245249d86492a276a69ad0a748c68868a6614eae89194d1f4535794642d42d4cf15e2345d49d159284698db0ab38c535370c7294464c544507))))))
(br 90
(br 156
(br 113
(k 8 25 0x107063a6a4bc9998729651428a9d92f18e8daf22f25389795e1335e4a595727c14ebcaaa56427c6784bc3909656c4bd6b0ba26cae987262296a2af234c45a1e25e958a092620e5183e9aa5d4d689b14e23cc393f31259cab8bb24e3445954118ebca321569e92d12d14b46c9e97f27e5cc4d893aa64c41ed2f15634cac92b17629c8c889a6ab189e852a5e5988391927e43d370b313731c5ad1b14e5cc2643315a3545cccf13743c46c830b34d434a44cac88a4589b9352363545888514e41cd30c70cf27c6993f14ea386792f0cf29c6a84191eb18698ad24d17)
(br 105
(k 9 29 0x59ca38a7255190d126a8f8265452ba588b398e0991665ad751e42ad7d1353546791f464c793f10754cb588f1425846a9892fa57c61a962e65055911f4dc41ca194715a878ac90f2ba959310514bc92aba867a962cc57a360ab4d4b580a90718e214a399e26a398d711e46c9ba262d623e9aaaa26a51c8c8b108f54c879374b435c2324c82ea36bc84b0d752cac92b1592cc49cad11924c539634ec9e82cca1896106a38c31a21f45d8a904b27c354b112a1dc5149b23e1aa8981d8d51431cc1511b28a9b85989b93e22c26cb592226a588d104b1dc4d4950fc27a1c84d896568a709919e22c9a8a70f631d070c311611b5f49b1625ac598639aa2b45d8a717452c1d4d089f51c850b30ee0f64dab207b31c29e43a0e2bc5389f24d170cf0b135caf9551362aaac90f2564d48f8af14e1552baad9472c612cbd84795626c95a0e5b433c6394722e26c579aa2ea568aaa9631e1d4624c728e2ec41c7f15e4ac538ae99e2cc61cd71a220e8b8938ad5ac9886786ab1e8d8578cf14e58850ab21893553f4f44f45992b23e1668da5a918919312562ca55430d373065d42ec5d56b54c8390e524214ab10726ea58ad12b3542bc958bd16330c9f82645788a2ccbe8d514e4aca189315630c56891604af8639a233c6c55d08752498a7a28641c958b34d427aae94b46c33c4f8209aa23c5e8830f612d46cd720e28e9b8d144d11)
(br 107
(k 9 27 0x12c51822d353544d5650ba1aa528a5a8a326618458bd11e5755f142232b39372aa624236678a12ce2cc619374b4988839450a34d444d472364dd2708b296186a29371768f8b989f14a30c4d54b1196249b8f629631c6a93325a11628d27684116618af43c26e9395f15e43c4d94b2621e44394511346d7d023d4b12a0ba619351aa25a4d49fa26228839132321868d88506420caf14e2365d8899662ba51c9a9469d93d061a8ea9a8e619772825949d82299e4fcae9552862bc9903f27c3d867ad618e23c538af20c5048d96611b31ca517609b23cbd08713e2f49b87b176294850c74d414a4387911633c1c8308ba2f44294712223c284c304b27c5789b0792ec46c5d86d0e627c4d9626a852867a8a30c2395518e5f49a82f41d1714b1620c323c538c713f26c598851761ec10e47946162b69371746244c9aa2ce0f22c4d557452c3d97516260d410aaa5a0f69e94a15246c574b114e5e865d3d3562aa5195314b1363f95714b51c8d851ad62c446c4daba136998a715d33c03247a7627646caa9761074f4a3ada1862c4b68d543d7d0bb14654d3548c21c9d83d84c98e8b88519e30c4f88d8918f620c2548520e14d75067a7a0cc618ba18e328a489e9426a86783c9aa5186a8c517629c354cf14a30ccc83694627a5e93b0b1a7ac189f07b13e5944192a47843857946878999551752365ed1718627d3708714e17a4f52319e4ec4f8c74b428d350c71464dc5d8cf2362a64ec839571ec4dcc344d11)
(br 103
(k 9 23 0x15708b51c8383551b2ac538b316b4aca78938c68ab46d3b14927650c959072a6af8b197533255ca09473266846298b2a64fd5914f23661c55a621316650f08f2a64ecab9413064fc988b11272cc958d52b2918439130e6464588a3a8246c5595311148c4511b46c8b51cd892f14f5acc288d94aa084bd4149c504d516625e52da117358c4bc5d1071544ad7d18f43caca8a14b2228c8bb05d1668f96326228a568a58b135429d0f0bb48c22c6ab0e4fc48d5315d20e8d92f45c5789192f2d65649893f05751159cad97d296598a5a9e0f65395728a18e3548391b49c4fc58a3225e41d131132cea981aab38bb28a5997f14b41c9f91325e54c1154f45c45ca796718644c6a93114f2ac97a8e1314448da869e824d6b24629487891a4e21e618a734218e53d1114b51c21c4c93e24e9e8345412c45d45d14f28243c7b11b246a98939634ec236a593d29229cba8a0ac248cad14916646cb196d2c297a5a28656c8989695625a1e4c70958ad10c1d87944444c568a24ec2acaf0958831e456a0e2461571cca392d24656ca792b52c4398322245855855a0e4b4578bb04250c5387d2c450c4c8774fc2b4550a2b0245cae94f5641162f23c89541ca312b28427c48cb31631ec4988ba765d45585590f2465188b12b2264184f8b312b44cbf92f52c55c958ab2461428f9272f251cb135535)
(br 99
(k 9 29 0x9e87f11e2b28891912f69c23c3b08744cad8b395b63c2226aa9e25ea089794f26ea989a8590872642e69788a2cc445370a193247c3b059344264a94b40ec5395b0d647c4457341c4f45d49eabe1ac9599926253ca5847a2627aa389ba8a29e9a888a1e1268f8aa8a187f264a789ea4e44c8f9450c34bc30d5b0c34d430d4b17f13e55c97a563329884d9851235754708891e344cc8d6ac854ca391e53c8c9652562ea9388bafe20e45c9f13d5b4465451754bc4bd1f0b3aba45c529272da63d0f07b12b57435a6ad380963ab4e1acad92b14e28e4991f0f623e4452326e24659889a6a96986594bb96328e54c978a50a21f44a8119aa4ac8981f93627c5381fb0e136264771873322684bc3f932314538bb284264538c54b429c3d92b23e48c5753728e4bca29630ee21c8507b13e359075cc7912309ea0e25a9786128649c9a92b23eb19192fe4dc23c2486512a41c3087f0f64651110a5e83f84da5e1863c9351062b24b48f8d552c4b54725625e5584ac791560f2a38761364ac951114c429421d5521426e26d112864ac8f89f2824d46b061aaa20c4289f2824bc4984ca6a8384c89b0c651c9589f0c226a27cc312a2ac4188520e3145386b5cc23c184590925e95e1362ce618a49472969b92b29e50c51d7713d2b6a9848d3d41c2d63d95e2142ba8b9232f26a84dd1159454c6196544c60c9ba5e16b4f45952f5144bc5992b20e1dcb395d15b48c429135b42951f0afaea1d42f8af2964bd4108f1a25042f52f07b5cc4c4ab0b348c48c5f4b51b)
(k 7 23 0xada0e0da2f2878d64dc8b91f27c2644f8610c647c770ba20e4984790e04a91e838a31ec7915a27627a4d92f25649cbf95b23eb18d518705743cbb10f1fc15348d0728a504888228ee4d4b19310fe20e63d1723e0e64392b10f3548b08f23e96823cb12ac246ae93d22e1dcbf8c3abe8d88886b2cc1668d8439aa2965544f52f20e9b883a1e24c4f55b1374b44dd2b14147c314839561661564c8a14d4af))))))
(br 186
(br 140
(k 9 33 0x4386b8d6135444c321648c8b94b444538888ea03a4d4c312630835d111f45284f861a36b588d8c7314ac83d8618c7264cc87d14a2ad1306116417c8d89f06622ccc87b25430ca311b24e31c308a512a6648e93522e54c2c99e0c427aa989515e56c529352ba2a630c4597713e58d172d618e34cbc9ad3323144a93326aa7927057a229f885946474ac8f225a4fc8b8a32824dc8e90a085a221d53727e49c518cf23a504d113719948cb109f2662c46893f19e23cc48852b2504ae92311149c8eaae51429e29e1eccf0c34dd112660f2939570c7474124ab11b24c4d52309945c445492b2514a0ac22825ad1f12710b1268d91d22ea18e305983ea2e3d84e9162c4328438d727a24cad8752ce41867a2619e7189f91726e3b83a91e18e4d8679562b2938a0a362924d4a58a5a2e0c24ccd71362c52313d01fa7a9b93f22e564678a311638d0b04ca7a51445c2648b4d430c932461264d8499a219e71868a4e8e8a28a51934d51f3542ba524b2833d134d433ca31a25141ae3a8d54f46103ba6a4f4a50611412145187b2544589f00cb325889e9230cf29631c6989314b57c6183d8d64fd350933444d8618cf27e26c478850e327d5d2363ca0e2a605e678b326e22c474ab0cf3542bc6a986302b08458cf55c25a678c313e8589e92d46c41c51a460c4ad)
(br 84
(k 8 23 0x4327e38c9b9270ab24608f38c3d8952cc10d1f1424dc4388592d31c64c7193629d2f0e31e42acbd11611e699a91671c62842fa5aa788f14a0c450a7a58429447a622624988f8421261d838d413421e4508935e43123fa460f68e98e4fc56817449d2d156b584c830b12528a2a3e11e47d4712d24c4f51310b2f24bc588ab0e65cd230b32fa8e99e14122e48c8f23a05e978ab27e3328f97a8d845ce327c05746c23671a9229ca988b28e1e4a19133322468e8731565e49a99e4dc5e9460679660f25191322e1942b84391e10e4d88984391e638264c719e3189685a08522c5194a22e0d64297a17a58a3627c9a9ae14149c26d2f2664dcc09a91374f44bd490cf4d422c8d8ab21c1ec6989e8bac688ea7e18e34c9e88f2f410ea49812f247452b1219e2824d4932b4474514a510e6888e9352665549b8bd28c26c518d312e31c9a89f35d07)
(br 76
(k 9 35 0x30a3648d3d14f5acb09ad1714b4bb89f0634cc4f5890612b442d3f2ca27eaa830a8a47ca1a926c458891b126b4b89430b2a795f1462ccab831c598d346c588a549c42ce32ce4fc4f5372662922929ea2e1ae6188da3e236b09652aa5154112723e2929e9aa35a48c9ea3a2865258112728247458af23025246285d0d62b445d4b0d74449ea6a0d718e9a830a225747192715a55c8d9612aa2829693d18125ac284922e898578c32ae21423cc72c65148e9130c70af4d44b49a99e4f4214e30c729e50c89b1226a6a8c228438ce489b1862951704dae24d5b10390964fa5e13d031cd71869e92d184428b5aba47d4923a23abc98115323a4b49e96144c184ad162d48a09112160b4b291f28a5549f92f2c22224749a9452ae27c6b9bf11d46c59d3f18a23a699b114126a24ce35e45084453d15a0b4c89b110a584ae9356a427a30c6125e5958914322c9506a8dfa3e1c697a6a444b29555642f238c919431aa44c4bd1f4d48589b28a45c478d72364f4969a91e42668e8a596b0cf23ea18979c62265588b4d4c2869aba1369189a98e35c62848c4748b8969a93f1560ea4d88995a564b394525e47c478a13542555512f13552cc08d710a28c4795527e1aaaea921c64dc504c718a35c6a91311634c590c714620c9b8ad15530c8988b136574698d718a968a28d71aa31c8ea1608e92a4bc2cd2d504505492e225aae87946c4b49f89d15e45c9793711711725e9b8b306b33d3511e29ea495944599)
(k 9 31 0x6ab3260435433c444c728e12422c8f8b330c1ec8e89191655c41cc724e45c2851f355350498d32b233d7913552ca393f286124aa91723e358a78a323a1dc2e9434c45648392f38c1ec519360a34c50b10715d444850ae98e4bc8f15335c48d1b09786aa6a564a591b5e48593111e5c48ba8a3c889a824b49e8ad04bc1f4cf0cf5745748f0cf4b4216679113449e8619071a25889f0cf15e2ac6389f38c4b49e9420ba30c5916b0ad18c479590b2344d3125c91530cf2b45797d14644423d372c2222638569c60d125a2496515e2faa2a3614653c8f93f11e2545898a1351245091141c162838a112a23c429a6cc833c96851a6acc95528a13e888c506130c9e8b10e4358ab10e20c25ca3116574a18b314e31423c5099e08f274c713e5642c892186188e308f142588be9a20598b16642e9111f4188d11c62843912a0481868d8ab0aa38ca31a22b44e82d01248f1a22142e8559c6e48da27c498951112841c83214613a1643e8c24f44a83696227c1d4508620c21a84390a10e30c4e89513e0c9792ca5c4b09ae25e21c4296528a142e48d127a554d501ba4635ca98c70fe24c2e95719e514bf89f28e246479712b228c9f95d1233546890b23e55496b020491625f4125350c328dc92f204923e9a93d6041a9610c34446a8889a21a65689307214a9214901b9114d47b0752c49f91323e64428d312ba2a68d88393e2228583087d594184ad10a584968d117a2491d2f2d480ea3442e9552b259428d3d0852ac988c313e24815e3a93f156248520c256891b0223654c4e90718e166619170524c48881527a564b2a5e25405acc942354664b1524e49b123a5e589))))
(br 150
(k 9 25 0x67932638679ae2f41f84c9222842ac4c84d4c733c688a144c44c18e8999e4d47911311346444d3728e284b8b924c4aa814550c8733cad11916133ca31471472b68c89f2aa49cc30368a7a2642cb18b3b2ab28c0935276b88bd1a228498b5214714f4dc8f15e57c9f8ab24e644a2a7a024e888ab13230a3244c678c354cb089114231c4f46795a2f589023d6733c898d713e47c6393526e548574c728e48c53853ccf1663445e8c51a630c9da32614aa94523e4fc514ad1aea58859621414d42226389f07330c9d966152558850fa1524790f04c98e4d8638621b4688c517a0a0b12479762a6518a74bc1412a52f16446425e464a789d0ee518d322627c578c7352879c613731c31cb30e3584688bb11f18e43c45ad62c44d44bd6b14531a5695d28e296b198533c16691a7a146498d31aea48c689592f12f47c59c492625842f93d14725ea783ca4e1268984c93a08a8898e314264a392f23e618478b3a3e49c8993b1628c861ca923215291893222284bb093a167184995a28c15e438a198e444588c523a4c48c9272c64ec918939660ae49d2f11f42c2cc8faee29e11ea397725e4ac3b9311272cc4bca7a92c499e1521868c9492c25749da6e18e464358791762cc53c852925fc26d0b14617a618a390b2c21eca485f52c52c52d2319f51ccf1192c25245893b4dc294a388547c4dd1335d1b)
(br 162
(k 9 25 0x52c3448f89d262978b29625fc214790850bad0847d794742ac8e8a093233d7d30223623a33c9f92f1742fa4bd0b22e47a9215a5ac1752f50c52c31c6748f4bc688b1294256a596711b45c6b92721eb088f84394b50c2c8c313131c3c933162498ad2ad1f14e49c9594122e1249896d34e9793f1162eca48d32c235d351471790995f420c4ca825845691746c4748f92b262b18a094a2749aaae16b14f292a5a36584498d10d345c52d1d1535049a8b146425e24c5590b19e22cb18d327e23c52d3b2664acaf91926e49c53a9250d3d13d069a2e9a91b12b236b39270c318e38c3d852c8727a58c9f8d1524c7a3a22e47c6191b2c64ad910cf11f52d7913d24e478644475792ce4c9411a22949e96228219e9593326e4fcd090a19e30c429351492752f06292f073d8166424a9629c9fa6a3446b8950d759c4793d1e44749d88d92733ca086953b2664dd4b0d34d44d49f14b1ae6284790f31c18ea58d367434cd10791325884c84599e5289f93b2151941c674b088f21e29c6789b1765c4a48d110a4f433d3f56459421d4928e292c0829099164264b109a9332165892f29643c8f9375e406d265350b20a85994a4f41269e89715a294a393525e2e88e8591794bc5688f10a142188490c21c89a8d124e5249eac22d62668f90b2c251c4792f5644bc588b392f47c8e85d1a20c493a8213a6745898108f06d20c11e35d8512c23c931172cc1a8d123630c7908f2b24d8498a5174568308992146054907915720e35c3b8bb27c59464d5)
(k 9 34 0xc7087b3a4f5352ce2cca998115948ca38acafe5c4aa889ac226cd506a29c10eaca8642c5e4564cf44449c8991e3c885143504c48ad04d51366413f1261ec21439664a988b24e89a0e5644d55731220e28c569891364fc5989a99e91887a86302276899334f449c91a16226286959672b20d44d88f16619e91a224c89e8d50f249cab93710a50c48d4103944c8591135c31c19e41d4b2d622c8589b2ce48cac88f162cc8852ae4ec4f58908387718a4c9572c22b46b8a7176215330d549d1703a8770da254519172c24f46056b19948c1e5912ce6249909a88f44c3a92327649d4110ad4848cb39612864ac9b95f0b2a82678791425e49912742c585172fe444a7a3622210e44499a9651c5196115a08898e222e490728e2499d111584568e318a34c618a205121d3d09b35433c3109e8c2148214888551a65e461062354392b20d5214ca87d05a2b43a9421aa4f8930ab2544884786b20e46c71843a4e29659d430951a69d8aca6e2ce6b933095296618a795924643ca316b0754446796126e2b53d05f06a0a4ac8ad0b2488c509e892664d52641aea0962312355815241d40931ad3d09ea364393258448c8514118941d4b13d12346c5054b51c20ea09332562ec59883a46568a986795aa189b9332568985e4ad1ae226618bb1c6092b08c70b29a84f84f986132678bb1c62f4a3024a826889e89f0725e47199932a5c4a38839466741a861ac223c791371ae43c9f8932d64cc569572561e50b07518b4d44789e92a664b093304ca6a618ad11333c4284e94626a27ea9a9618e8786558159c4cd491494ac35cca97722625ca1a3614693a220bb54cc593d0a34ccb593719e55ca092327e4d41f4ab1c6ac8b146418446c45c23cc31ae24c35ca319e19e4284d89314e104518d71d5113523c82ad1b16419e3c9530821845e8ab0a431d3515a2c531)))))
(br 84
(br 150
(br 82
(k 8 22 0x8d8af33ca285b0992149b87b29e27c6d8a085f00e724a30ca689390f61461f84514147c578b382f99e4c824cb36244f89c86d8b646c8f13525e48d0f31c1564c8850f61a28d92b07738c4d897a1e1366d8831162bc4f99211b28c9b94f0cf36c5787b1ae5888d8a32f448c86891a3614636c71a8222cbb0a38990d611438c2f9a24c4c74cc2bc2722b8771326788b0ab4cc6d867aee48cc5867a362ce1a28793523e2bc42c5f14152c4bd230f24f44c91307d0ae6d98e23e236679552fe4fc9994f16543c22d3510f266578ce0d62466784ca16184868b12666b8578a0a3643463b1218e4cc418cf0ee35c4792728a42ca090d27ccb)
(br 50
(k 8 29 0x2ec09113a2c49f4d417cab097b1659c858ab38c1f4770e35a44d58527a14e678588a08f6a286132c10a5391e1764985d93d22c26a29ccb12622c5689ba662c49e8612f419e23c8793d0be26c5893b15a978c724e53ca398130a5d59919e23c559bf23a11eb394d1616a42c4b390b5042ad131472144589aa4619e51cdb0af6249e9960b998e9aa724c8a28caa1e4744994d06b31cd493915e688514ab1261a25d8b10c723c2c4d717a184578a29168d8ba92f16914731e97858a7629a3088b12c23a38c4599631c27265a1e9a8a395a28e8582f8c71c622d4b09924c0968da7a0d151c9a87921ed4858856926c485889b8c72646891b44c33ca384d9ae5a44bcbd1a6196878979761c651c4295327642c9c97713b43cd10bb27c23c6598e17646d3716928623e6594e1964e4a693b22646c2ec8b21e6558936d65)
(k 9 32 0x8f88f94f1a659c208d146c9b89fa86236638a0b221a23c92721e1325893d16921e9d82822e9322742644395a10e31cb48db23c46c734bc23d4d06d81986d06d1dccb1ae17c9d93221c508a312625e4886906d1841b44d112132264c709f36c558b31922c49f8a7a3e224cb26e13e3b82c4cb1b6538899a61464384384521e32c508e31126785849f35c36c918cf14618e1ac995d47d06586588a2cc5893224c438891461f8b09416d418e10e1aa5e0a6488931122e85582f88718e2bc4e8db0d428d0f14222471b3e17f32c7192b0c714632c9d94b1c644c9586aa1829c27c2cc5199e4aca586b1f4c70c2196282638a128e28cab0a338d3908307d1b43097a09d15e6d94b22625e938a316b33c9c8e32b41730cc5791f2721a94518e4cc29c4393b2561dc5e8af17610e51891126272418b143c4bd410a31241466392715633c598af1267182e8cb23a2c4268bd1461f89b8e326632c518931224ec9c95a2241506d8fa2b48b4d412f43c9c97522647c8590d1561a94119626c4e88f11228a45856a360f26898901428e53838cbd23c0871f43c8d107d1ec91946274c707d1a42f428cc72264f838cc724c33cab15e0a32f4ad09194633cc907195a458679a614129a51d3904e95a45b0a21e38c8987717657c338ab27e47c5789d26e9985da8a2826b850ca721e49c9591f28a434a68af0a72743b83e95622c9c8831ae24c699320898db10626d7505e1344486b1c624cc7122114478638e32ce58c9c976614a286388323e48c6d88f12668823cc735c5685d4c72bc15636d4f2f42bc15e249ae45a360bb0978fa2585e94618c918919566387191e1dc19ccf09f32427caf10f22c22c4bd4114651457a4e13e0f23190b35c36c3d83d8ba538678db3441ac2ad0d28a216638a3a4624e8d82284b2749932c85)))
(br 180
(br 82
(k 8 25 0x43446c3c89e846d2f534cf28c5355f10619e4b83e93e2ea99886a1e47c8b863a8a2bc1f45186135c2bcc745d7917a50d2f29e4c4938a0a3e2365d88319223e3e87190a44c31d0d0f24cc4589f21e3d838c42a826949e9171ae12aa289b2666d88790d226aa88b82ad1b10a4bccf0fa5548989f12f43c0d68d88d8ca43c3398e1a215667a1a1362f4d723c33c2726397d344a292b29e1ec418851471f4aa8b5927256868a0a621e41e53310d27c33c5047d35c19e9c91629a578a28a2a7223c4585d2aa112ce89f89738c38c851413251716724e51c638970f244c12e53c1b92b13e50d4d28a978a0b6a12f17d6b0448d6999171714c4aaa3e1a245c9ca1e658c69a50c624c558a09764dc6492717a27c8b88990a5545788da164ac8787b2664c53b)
(br 74
(k 8 24 0x12f23644c9590f2661411a245d3906aa28a6a3a28ac29620a75148591732a6148ead60d122e0d46991eb288da620cf36c46c688ba4c49b8689562841a9614f42666896522642c9891d21e49887846c931ecb983d9564c45048f10769446c9b93311e2acdb07b5942ac49a161b629a3c8af4bc1ec8708351cc70cf12f21c718631564cc33cd11164284995a19e29d0d12f10e4c48eaaa08b14e1f47b0c723cb3030a0e6b8979a22e897a0e4dca387712e36c479330fe14c31ca712f1e49d8e321e35c318ad116234a307d07d19e23663a821143c93134a594c28a32aa10a4589326651433cad05d0826888e90729c46c8387f286114958a321645c369c618e1a41ec5d434c9)
(k 9 29 0x32c31c46c12d2723e474490f2ba823d754c414e9eafa3446942508e9b60beba8cb2825689b93d15a3443513d2eade806926020cdb1ec6789f45c499490a65e432c47a822c43c8d11b45043c8a692686829cdb1164ac938ab12635ca187d2f23448f89f21e5053905399611a7184bd4111650c9899206b5045896b0c91ed1b0cb2ec41c870bb28e2b48f10f19268834425d1732c4186791647c1ec8f10e2ec4f821c8f29c4c50f1a66d80d2478f626c268a115651c6485599627cc705d94e29a6789708d8923457507f2b44589b05d2ac4f829c47c8b2344d83c93e50c4782e9762e69c90d0d12ac8799616245c2588d0c25842ed3927622c8d9ae14345c8f89111e22e7194d21e1b6999470ba8f234c9f11b33c6898e3287189f0be29c4590f19e2b49d86ba2e42c5d926a285590d63431c4790755451835ca2a365d87d25e2bcda8c7504d0865a6623647c979a55ac2ce97b2a2669b8b5a561ae2f53b24e28a8783e96b42c53832d33312534da88b23eaa8b09b522625e10e2354535a5c4c496536c4f89c9268b8638490c725e0d656a8a5554712f0ba4eca088b12f51c5589323644d3114110e24c4c49f0cb35c578c70873448399218e226aa8a0aea6645052f25651832c5d8d718e4dc539950f243c9da8a49d8506ba362b48388913628c4f83e8ca2365e86d94e2bc36c1ad070922ee4c41f8af2568d98e0e631c8d92626222ca493b24e65447d4106e584c294515e114998932ad1d051d2f32c8d8af1562826783eace13e33d1305da365188991634433c9343485)))
(br 162
(br 156
(k 8 26 0x1668d99e1945088310a2b441c8f127174498282679626d8d38b31262847183b58c5053513609649c6d94f1362ccd095514229e1ac478db2b62cc959552cea08598f24c429e2accf2fe49cb19a11268f84ca6a6388fa660f247caa9372a65f46d94e0d114114a2c4c199e8d93326a4f4bb02cd1f2861749588517655ca38a133c988ad14e45832c5993246cb588f94e3449e9a617347c5ccb115a4f8638b117336ca596727a4c4998a71266b85d867966534988a72d6684be9530a52c58d08d9622ec979472b65549a93325629d3b04d46d8cf11621c2e88f28e4dca788d1e5990db34426a979765f4a698d1ae4c49d8ad0cb34d0f0c70211aea389f14733c69c679a510e5f471b3e0d71fc7195f19e8d88b06b23647cb30db2ec988598db296568b1a5e1ae0d75d56504266ca08ad1661ae2585891634c9a92f32d17)
(br 188
(k 8 28 0x838bf99638c5090b14159c47ca190b4cc3c8b1a1e21e9888faaa21e8697d26e2542ca59c4595712a2ec529431a258a4e20e1b68f90e24e9d8a0a9621e215b14d50f136644a5943142294cb10f23c438ab2ea2cc5690729e1355cd1f17510a98898a1610d43c68a6e32aaa8718c70ba634648bb32a42c1993b10e10a6790d27ea0816b43ca389b264a097543483ac626a2ea5394129e42c4d93b2c66d8658b316221c9d89b1762b463a3a97850467871b26978a08b9ad654c859470a56bc32595106282cd9a149cc886d84a88f15a2cc991629b867a9618e9884cace28449c504cf22c31c679a608b4c57d12f1ae8e8a18e34ec34c6594b41d1b)
(br 204
(k 9 24 0x38c9890f19d0992ceb097528223c9892723a13a8f8b184c99e274479669786d8e334438c8b0b2ac223c428db12e4c4528f20c20992cc4299e27c4389d1b62849895619e11e5687194e27c6387914a22cbb1ae26225eb58d11b61ae47ca593127e1244accf1662ec8b864ccf4bc23c679c611e2ec8b50426459d2725e8e84a88f0ce35c458991664b8b594117656a361c5344195412625252f26e20c4589310e4d45289b0e32ac4e89f5d45990f33a35c5d96211e4fc4f8b319e2ec458a721e69858cc70c71b63628f9172c60ce6b93f0d431cd323651c31d1d1412ac114d11160f24bc524db27e6346b94718f33cc091710e4c85589f1b64286b8922b507058a0e50c4ad0d2164c44d51f15a1675ac9a97d1221344699d15a0cc45a3a23ac1842cb126222c8ba3633a08d94aa0aea5949a9a12da26aa48ce91b4c45c50f1422623c8a4a3a978648c713e64c458ad2162ac850a703c98e4c8ab19e282688c930635c83826a35a5e5fc469470ba8b91b06b4744bd7532622d6108f99e19e9782251d10abf85052f2344748fb1e18eb188b91d42c4bd1b0454c41928b92f26a528a494f1ae59caa8d120e47d0f36ccb)
(k 8 21 0x12f093a6a718831264348d88da82236c0867a9a1b64d88d9560f619e4a93526629cb305693e428175612fa604a694326a4749898e302264a50c72ec5c42149a89b10622c8687758459d310cf08d45c4188b1562144f91f36c26a6db020f24d4a714149ccb09b13b52c9993514e21c2649524e1dcd719e5ac5393f2aa57c2ccd345c2b51f03753c4288f97619e47c5395526e49c7188e9b66889793f1a22c469a1e14e4f8229ae1324dc6b96323e43ca789b9a62364b97314e50c869352626386852f1a231d33063a6a1428e91f29e35c9992f27e22c5584c9a219c7144510a4ec56a0e2fa43caa93f2ce52c4d4d0a5e1849e8a7a5622e93898a3627a8590d16b16b1943241153545cbe95547413e9790a27e4f4c68853425542e842aea9989e91f2564cc9395511643c6397d344cb5244dc8d8d30c741cad89311626e9d91f21e2146550d24e3448f))))
(br 154
(k 8 28 0x838c997d2762849197312a36c898d310e28c4586597a558d721e45c538b31761a4498ab2541ec6102a21c4f851c5f1f42656109a0be2e83d84a6d40f6ba89193221c95afa2f441c8989f28c5043d8d61469780fc9514a34c3b92b226134508bd0d619834c9912422e2ea1e2ea27c1ad071b420c4c8a714606a4886932c132bf8d30c254c93836a0e2298e18e15e54c5585392a05f1b653932b984c91724e44c2e8a5156cf84fb6a1062aca185d1b654d4710724c9d88b0c72f432cb1176328b982d95b16220c65aea554a69ab17a52c8786589522c9f86795622613267ac60a69329795e2cc1b4bb0bdaea6984ca567184588b99e28c8983697a2cc6992323e2ecad)
(k 9 29 0x1a11811672a658cd196130e4ccafb361a65886507b32c66cbd0b171468aea4bc5d51311a0c722e194698a15d40872557533c568cb17609914aba966234b68bd624d6827e8993750453caf8898db4bc9f94927a684b597d24618e9b891af656d7510710748c8b17551c60489a666349882f83b8f6d393232c32885236ba89f2fe6385b0bb124265b1095244c68a118d22c31d332ae3029ba3e2826352b21ea689591b4ec31a3f89198e38c9b97b2761235049da5651c9e8b5a1e664b0847ca5194938a711410e3425293716658468aea6c4ab88d35ade8529890589a21240fa16823662d7353c99aea2ead38a4932096c4a5e29e9b8d733a14ac097d2d6a68b59160665390f07b08d295170e36344cd3b2f258441c31c9b97d236a693b2ea27cbb97929e44c87b0ad280e431e9398e21c52ca522655c978aba621329ba2e236498899a223e33c5d4a084dd133452f11f24c9588fad614ad28d71164c54d1416343453b12f43d6506595e29caf8b30719968b92323e35c699070bb87710e58c2ed2722647d730d63429884291e23ed6852a0e10a5188f9176240f4930d0a4e28d23048ca51ec5386913e44d75052a5ea683391313e57c8f91708a36d4112334cc709e98e36c468bb1465340f263a46be8539632262ec989410528f28b83d27e6346988b54c2153b06da2e2345089b10729c5d8d70c222c6986399608a32c50842aea1e8429464f4bd05791f24e4bc45c6b0f609935cdb13d10a5fc58d1726653c8991f1a60f69386b5cc4bc6d91e0d61eca331c9893b25555)))))
(br 150
(br 99
(br 66
(k 8 22 0x17a0be1247d1ad314438790d23248d85195662446c4508face44c124af19e26c32a4e91224c878aa8ea1e44894326431432499444264cc911149324b483e8ba5742bc45149624264c528a2ec859420fa53ca294d30a2bc91941122444989891693245e94a25e05d14a509321e4284af1765053911d0db4451f13252cba9ad2ca256e4a7222436c509221569b8518992325250b11d5846ecb188791f2ea85a860b2b88558a10c41d46289929e474b284535a97848c888a2a5e49cb49196640894a10b0792852f2462ac498a30a22442c83c95d264285890a32250d11121e47c5092732a2245243589b222978a327448c6597a53852887852a226493923211233c992162e62748c86b12242c5294e2caae857852a5e8d8a09231461743c8c92a61328588351c51c5392644cd1)
(br 54
(k 7 26 0x599923a8a11061323c89111215e8c8649761111969a8aa06a3e8d49565a44442497515e2acc507d1125e851b1214626a4ca720a10992cc6491d156ba8bd0aa8d83e899114312ba91e1750f23a8db1754e42e8872262ad8505588aa289a8995944d49e989136474b485d12f284285110754e4224bd0351f448847a8a2722296530c4448d9452ca23c619391762f4b4989194264d1)
(br 72
(k 8 23 0x15e1e49910e4f4c49690995743124c9130f23142ca5e0794d457a720933151b15623612b2653521a464189691125283e9c629a2648d939344166528ab0d65244188913614c3e90f1862ec719450f62e88889c91e5e8888c3284c54643511d1e4534590534445599530a17ab281c8ba14e1e47516621c4d4a491930cc484989f0b2aa94113a2240be1cc1b86709e4449c8ea19e43c7d13e2ac2e93234418a4c8b31c64cc448b28b3604c488f2da5a4a528c4bc29c3a9325342989f03b94e6244d86b1061ec4493a0b23e91312f2cc9e853aba113314bb0db47427ca104e9325584ea822c65e88703c932584195390fa174aa90f344cb)
(k 9 34 0x20c518ea614ae89b29e46c092444a18ea5748daca2ea618770932cca6897aaa27c28c09f1e44192b29c3b9411562cc9907b134698888a2534265490d209790f23e538f65044f8211263d87d07736c2585f1ae4ac698931065049910e23e619130af23c14661a3625e28c859892cc75059a228c821c750fa5541a5811541d48d995232324a994d2824d5852742649a8cb2322aca094951426414e6d99646c2751325e1548898a5a44bc8994704536ca7a721862e8314791690990d2ae8b988a42c628b4862474750b9829817ca74e47517621c4e84c8752561ac4f9863c84fa660f26289c92b29e53488b52126188e309a1a53507a13a248ba94510e5346592b18a46c8e89f1540ee4c913216474a684c9860c45d90d2625a4558692361d47d312524649420ea32c590a498629cb49651762ac128931920848d94513214e2e9120aa6882a66d98a20c2e84b0fa18c36c9b1c621c498c30d627c5d8888c506591112638c9393e464ad9232269a94d28a09f264ab0ab34c524510af46c4484cb123445d93a5a46504e4cb29c464a307a06434e077554a2b324ac4d8f24cc649a306491126e9996b27a534b29a95c429d5307b4648591b0578a71663b90f0ca2ac3149b0be2283d0b24c98910d5a42d26586d8f63241e8621324788c9a212653455282528bd))))
(br 105
(k 8 24 0x47a725e8a136a49c618b127a21c2a87516633c2145ea2215e1624888fa729a80da15e42aca568b3162285690d11622243a94f14250ca598527a10a678b329c44c33cdb2924f4a19351624359511126a0a72bc6889921575027d0f4448990d11247d5514914e34461a8a22213e5e8b135c49ca28b310a2245d93d1ae2c49d09a8d729e474a18e35aca38a1a3e214635230a1a8a8788fa961568990d32c17a428c310e35c58835cc3194598488ea29e4d833cad23c3e86b91f30a5084893a3451b)
(br 93
(k 8 27 0x1861865789190e57c428a528a4648e852a3614e9d841a1654c498539560689870ae25e318af49ca71061925591b38c1354bc528c92bca290b2ce9b8618b5a5e48ca990b1268f842ccb23e1229189326e9f89793927e4dc4991127622c578e327c434718c32c48985a48526a5845294d047a5e4dd3913a2363c8c90a74449994510b464519b632d6b15a4fcb38af13621c21cd1266654a692310d30c58865a8a24eaf815a979c605ea224d43595d0ca4fc4190e2b48f94f24653aa624c49c6189b2a621d0b2761334bd7712f08725e53c99a229b83448f07e4d46188b2665ccaf96b24659c4cc9f1374bc27d7714f20c8f9b613e4bd1343c0da154ad0912c4c48a30ad214868a294248c889350d14e4214c90a28cb50422c7915a5299e2a62ca50448d6753c4dd130c558446caab126444d85ea322222953d12332c5885e8ca4d4465451350852f48913d2264e90d09327a32c58935524d7)
(br 162
(k 0 0 0x0)
(br 87
(k 9 26 0x538b129a4e45699e19e1dcb397529e47d1b13623e4793f1114dc4e886831a6e62c8f8b291e26ab588529e50c4da5e19e46cb493f12259861941276474918c930a50c598551462748691b34426a9793929a0eab0aaa0991a248883156528ad97319e1165393f11b53c8f98a0914e4568ab0ca4d48c8a72f429c8894726e9984445e8b5ace6194713e24c5889ba1a62c4587723e56ca788313650d0f16b1672aa53d772be4749e94d30650ca594106d15626a8794d14a0a74d468a465048e82b94f46d2f18313a56d3f09aa1e5a44295528248c8e8a51624653316929ea38a7931142314398c327e59cc396b1473445390f26a678978b10b4a5e8d91d26a48c8793314e8f8588c92ca294a08429422441ac29cb119228ca8897a824c8648b21324cc7906534457caa8834442ccb1ad22464d4a096752d0d32c30c889332d650c6590d23626e53cce8cb2aa50c4d8b49491928683b90d37e4ecb6a1e0cb1ec48a660ce26d8b4bc60c498aa9354cd610c323e474a18bba364385547931a4c9730aa5945893923e5a41d49b2c634413a6591f15a23c6896508f4dc9114a08e428bd4bc5853f232474a70c909121a5a4cb26a29c1ccad14643c1b56110e679b60b09b64e91d28e4ec498cf14a2844584e84e992194b28a50c220c3591f16d1e4464911735a51b13529659852a7211b4ec9a92313a24cc514e0c953c999872c249c3593527e194398792be43d1109d4f432ca389323c46cb109f2669b829cdb2f4d705912725e5e82c8f214652867a1a2c432d3528213632c5089125e594568da2965989d09117a2249d99913a24c5894123a464d114123a4d5490d11b69b836d0f4cce3)
(k 9 35 0x9f30659c5080ea2846332ca72ca14e32ca194d13a588e30b253c244bd03c94e2848699217a6884188f07b0b25390a1c62f4a50a712f2266198a1c65991b06d143292938ea59c8eaea53ca988728229cca83b1c643c2869c89c9422653529a2ce39829d7529a4783686a5845841d5192561cc4393d11238c91038c4b23658aca29e308d10598f26483a95a11b2444788905a344568599c6434a506495a4299e10a324184c50c54d4489561622b45282fa1a21e718bd15602399e2f5471a2264a19612163691b31625e39839aee21e4384f93a26c619b60573143d8a512669ca69392a61964f8689c630c5591b1dc1863244f889266524589131324bc9c8771364ac30c5688517a4d44e93319238c4c9b650cada1e25e5291b1562cd3703151b5d49c88d90f534ca98514d5942e861a6a13aa195513d44450c3194e12227453ac213e4d4315114dc30c9e84128253c8c87713e1a827cc33241ec85135272444678cb10a504a50cf2ccd7))))))
(br 156
(br 72
(br 105
(k 8 25 0xd50af5545d8b31961ac6d848cd5061aaa2aa6a8725046597a2c40aa6a8d713e29ca992320e36c3aa54c392c4939114d4614ad1bd3442156d05e8555544287d14e44c558b30a132c214d11641f51b02aa6a5aca79170ea345191a12fa6c4c494d2ca1aa2c9114f41629a86b2f65f4c294d27a27a689320b62648f0d65e4568b1282938e315646c6788986aa36c28b32564645554d0d547c12a93913594534650b399e9d88fadac68aa9351e428e6189b1ae29c638b394227c36cbb16617aaa8750aaa466584283956444c5ea222ca072aaa7a0ea2f4598ad18525455038d5526e4ac8d94d176508f210a4c83a8ad2c41ae1a91310731c588cb0ad2642b4952c215535071a2e2266389b26e24e4dca18bb56445d3d0c746c1543b9790ea24cb12461623c9aaae81fc9390f27635c4d98627c598bb1422144d4cb18e23e6a82c93b46c504d127a15a26a47cc310a19e8d8cb0b11968389f09f35427cc745d45)
(br 99
(k 9 30 0x284628688ea32c4c86514a1963586325620c1d48f13624ca716619e518bb29a14c4385989530c2e82b8fa1ec21c0e9322ca194d10650ea3146d1e42943495603c9864aca694649c4387b01a47c218509564448b836976514d507a14e4284d86da5e0ea9192b0a34648f885156184a78a52825e826430cdb127106478629364d4a710e50414a4c8a10d65986d86932c5d8678d112f19c4a9073120c4618f60d24285d9aa0ba142338832821f45d87b1961841e8852f41f44c84c8661866a956b181649e81ca6a5f4c4b7a47ca792703d2ee604b4865312164b291729e47cc297d2da344215556943441643588312aaa9351423145e84d0a2ac82c8938932149a86550427a358db0345543a8652b24f51108b87aa383453d0a400748cd11423145e842a665049aa9a17a27a6a8d21ad0f44d54d4643c8b2850a6a354308bd0b20a44c8da578156a0aba19e9192f1114f4355170a151428c990ca17a628a296629a344af0b2825461176a0a8a4449e8d714545c918bd2951b)
(br 93
(k 8 26 0x61a1e29c5691349c9f95127a24c32d112825341a2aa93f2222929e94d4bc3549f9530ba1ec5187d14220c598ad4d443c71a5611e91828c9f08f30d1915125e57c30d4d2ba48ca094527e9b85889f24650c5394509f2ba5145294124628d3736c558558d50a732c4585395a8f84dd1724632c8f93d58c8d8154428b219421c419aa27aa486a92f15668834b5a2ca589191551e462865a6a1aa3695e1aa12322624c439113548b8c31a22cd5d1494f43545914211b1b46894921e12f2b4d55141166a8d115e24d6505b2ac1b51903715a444358cb116464598a124e9a845d35294cf08b94230ca0850a264f46a8cf10e09b48cb12ca1b6a285191f24c3545e94d2941f451a6a0d516458935194d7)
(k 9 28 0x2aa464354ae89f22253c41c8c8d110e4ac354cf22c0cf4d4d529241cb10d558422c5894ecc8ad17a2cc3554d0cc8ad256458bd38c23d2f089aaa9b888a7a2ac3540e4688838b11e48f10f27c5286d94e2b423cbd12f2cc23c30a878f253c4f8b335c21e48cd54444444d8619621dc438931b629cb0847a262b45e8b322c33c978bd11671871a5611141c3552312b226879274dc27c9e8ae8ea27a588a510a4d5190670391273544a8a510a67956c38c29551ae1ae43cd528653c998618794ac4ccdb10f27c344a70c331418a618b20d548cb28aaa7a214369852ba5046894f4dc2ad130791325286a95a11e598938d138c21c2c97aa8883831458b0eae8658d735406667b6a33e31e83aca19e2f8b2ace2469b861a7a2cc23c314cf22667d272fe4bd1b0d517aaa90e034588d708f1ae4a8db093aaa7189599e1a2da8718d71b61c65ec469b53aa5046d8aa2c467ac61aa13e355552941c632c3d8930ae27c6d93b17a5045561432c7190a222355790d5196628658ca07a5589197d3aa41cda8b4a8e4bd1b09e92f23e6a8939c610abc92b2321945591b19eb285280fe919b51064448f91eaa9660d530c5e8554bd18a2c4552922cc4c84a8db2366889b0bd35c328ab1c617a42a6e08507a30cbeaaa61443ada0522ca3546283497a6195929e0d2a08154c691f1c645852a821865e8b20e4354791370a6998328696b42f4850659aa4c8be8c69aa246d28793454d0d11861ec4c88d1961d430c8f28635c918bd1422cc2a8da08b22e1dc629a735499865b1614c6f4610569aa618618ae2f452c659ae15932c4c8d72862b5611b629c59a6a57945))))
(br 66
(k 9 25 0x25e0aa184e31ae50448c8b29a32c23d1b15627c29a6299e17a6a86a94a19646cad0688cf46c0f66794246498832a3e19e6d82497a09224c8f18b4cc6d50f12f5541fcd733217ab0850421e659323454d23e4cc9393b17a1d433c9311938c889aa0d535c9788f15633c5386d332584ac8bd3141ae6aa2e1b61a4ac8a11aa2b2718791329b95e5142bc36ce312626c5591313e226ae86d90e5145051b11b226094d7048cdb4455911b2b2658539460b218aae89f1c632c79117077594438af13e1642b96111622ea287933c2f4979aa18538c8d8c29ae141614db19e08a1aa30a9a0cf614ab1b56b4614310fa2f4a502e94e46c3189308f32c24d4d11a33c3c945344bb1991aa48c4bc21e53a2e528f21a4308499320f28b88711e24c678a3665651641745092a1b429cbaa9225e26c9191310e28c249a20f22944c8696b42c248c7921e4ac8c9131aa21c51aba132164574a117621c188c514a8884c8956244bcab0888ce26c4389f30e35c0e8311a212a3e8a314aa6852a8222e14e2ac61282294bd0aa8a518a184b5a5e36c49849c3f16d1843b8cf48c2651910f2f68b84c9330f228468a222d62326893351c45c555234c4af05352f2642f45187d0be2654115f282ae8579a20a52ac9796d1762f51114545d1b31c1a22768b97a1f4459591321b6508308f21326782509519e3550f0bd1b6b6843c9932c2d84c4c729c5346d91b1a25946a9672ec32d4506da8220e9189194249c5393b2ac1165d8a7196344ad0a68ad19ea08991423449d91744c19eac86919613e31cbd06958410e50a8a0d26a8d105913e1e45692a22621c99574d3)
(br 105
(k 8 22 0x17509636c57863aba4a95535654c2553d36215d5d4599312aabda461342e830c6d84d2848d8cb514b2859a965acad92b31ca99b11b62ba9191922614e45d7b0cb43c0c331c6a94257a6a12a3289e8950fa48cd11451ae43c61a7609e95e6a8d11542cc8d01954522e0aa2e867a1e9a93127a4ec0fe1c8cb574498db06530c0e861aa622e47cd10d548c594ba8d54dc33d1b2c424613d1d49a9426390f2d21546186511a8895f354939372ce4f44195327646c2585d1b648c678af14e444468d111e554bb)
(br 99
(k 9 35 0x26a12a24d5d0990935dc1b63d84aa2e3d85b07b4d447c830e615c48d4b21e49c992561ac24cb30db32ca705993299829c679530a760499096cc854d1726c45d1b11719e6a86789321e3e98a0a71454d4c54bc33d110aea4606a1743ea6a2cca310e27c5d82649309b13e22e115a526251c6d443d992642545923e5394d30e4f49191110e132444b30b33545184f9316b45144d97618a117255450fa8d829d5512f23e1f46a8e31969a88d96612a0e8a3a9e1aa4d832c3d94e888aa8621964f84a8a30fa2c8870b3222a68a7a7aba94a0a325e4ac24d112548d84ab325941894513e174328bb26a61827d5d0a24d4628da2565748886b10651c2648f12369c6585653d2cc2cc26c9511419c3b09328c3284d0651742cc6d10e08329d451aa2aa3e94d1766882943593109513646d470b226ab6835aaa0c29e9610521b575036932298369861342284a94314712a20c2baea3544386509a114919a20d64ac3d8cb08a23c4d94d314af09314518f0d26d9350ae49c3e92b14a1242e815d2b19c23c6b14514a574cb12f4f4a70c323e4bc9886b2cc30cae8cb28e27c629aa04a5145749546c294bb04a889a6a1f4a79115749e94d2aa3149784d0ba1065994626a6146d18505192a36c66d0703a6d42686d57428cad89f23e23e5391729e9a863cd50344bc8f8930ba56d5509b29462851976c386194f14f22219e30ca322e6d87d1aa246ad8d1a36186258518d60d636ca517732c23c9f0a722e294439132367184a87d10652c6594d23624d070db11e32c518d53144d8618daba82c8952565b44189f10e26a5289aa0e1345b4450876144780d0955342544caaa1366a8c52bca1)
(k 9 30 0x4a851d4d33c5352f35a594c295508f43c284db19621c46c8d26a2ca4d56108c98621c4d87725646c2ae264b288733c4ad3534655487a4e5fc33d2f35443d3329e1864f8618db05e35c3b88b1962cca70cf12f26a43cc52941062cc0e9531ae1acab89aa5e6793d0c526a9189d8e62366d9070cf30c32d8511b23c5396212a314bf92721e614ae8a516653d370cf0da4449b8db20e29cba8953442ba5d4cf17529cc388f2361aa5993712a4f4aa9c619e718a72b24ac9784ca0e48c8f86796645d350459171321b44d9aa36d8b01dc52996184398a74d42caca17b4d5ad12322e1194d45396523e48c4d51733c328731b65a5850990d55d4950b328e6188d0d512a41c4689955436c8f0c3166b084ec659aa6285655530a594528db1aa2c5370db06757545c1d51121e4c9232765b4329a20cf4f49d9ae2ea4d4658d72221aa878db53453430c951751b4d09ad2da594b08c53626651b2bca282346d84515d46cc514a164438650a10d50a7164a515435c6d9590cb43d451a56b49786d9114d4354719370fa234478a31865746d93e27645c8893525e6b49e8870fa32c6d06594a38c6d86718623c4695e0cb0fa5299e3441c69a86b266614a293b0d545c459371061ec6b85d18646c688db246136578a111a13b3549308d99e35c9b88f1c64bc2b8db1864f49994607e1743d91b146154a52c4bb)))))
(br 78
(br 174
(br 105
(k 7 23 0x559962546188f0a798e538919662c42ccd713d51487825549162868538b318e48c5086929a21c8784f9622f25693d12a21e6aa6a09f264878a711e48ca6832cab41c6188521a4455910f03f45c6b97612a98a624d4a589527a5342148728e25ca287f13d09f564c712636c354c313d6a4354989624dc5e4d723641c448f215615a2accb17635c598b11861ae0968b93e15a32c9590b24e8788392613224c8f0c312226a6390f44519)
(k 9 30 0x10f3244d45506a2444793129a4f92b08f48c8590d22226a5246492a2b23249593733e5d44348929c5d4325075fc1929aa3246cc30cb53c4ac939c621e4284786d94e6289a9aa0c31aa919372a65349d93d28627c4d5071354648d84fa8244ca79ae043a36478c912627c8893515a14546c2aa919964d44f89aa2223664a2e0871ae44ccb1c627c618be23232cc50a2a369b8aa8db13e5185197935432cac83c9aa4ec498d713544c6188c95a1a4a4865ace1aaa289a9b64350f2ec11c9585b12c1e83b4d4458d10d521c5390b19224c9194918a4349e9432364444294f1c636c9913513529226485827d3551cba996514498ba9860ea27cdb1a2254b10899190969a9111265048590d26248ca28db236354af89727e5582595914e11945d352763143f93713248c498e31a22ac6196628251cab89b1c635c4a8d50ab28ca18939664dc255070ab3141a47515f2642964c94e1928b89190730c2ad1309398310a53cb594632ca193121a57ca380f6838be0fa6595642c88865a2e35c12cc507d20c132215112b2054a71111d42545d9c611130c9310736c9f09e94748c8b9111668d8648ab0792621c64aa224f429cc514736ca0835abe1565094d1262cc1e4d510e1aa55ca0a261b62651704f9aa35c8b98622248ca7a363f88890723648c1e54d27a504c484286918a27d491422cc6a89189e8f24c84291213e44461a3213246c83926478ca85186b2864dc8692b13e11e8b93123220e6198915559ca70cb2ec29c8530a12aa282eca335450c9590e1766d86aa26176354c543cc7))
(br 162
(k 8 29 0x5299613659cbb0be658830a52cc8d86928e2842cc9331c4588f9ae2b24bcb3a7e1fc5e450468a325585ccb326423e558a122e22c6893f36c0c222e4686908ca2e224368f633e6a97622c8f09788f9b6479750bb354a39351422ac2cc99196618498b326a4a84ccd72c41863c830d2f2243497529624c588951b622c6b89927c1b64c81e49932c0db434a5214265190924eca709a8b11aa4654919630cbc9272b44d414c8b8d11364c52f1861764785297142c9d94712635c6294b11929c4a8ad10d36c29c9943c26a2f8db04b1e45246dace38c9e90f186285071170b11dc5985526259c9e89712ccb12646c4d8891422ec458d120e1426186890a23c6382c5072ac264558499a222c478c31ac24c12cb12b42b45892a196538879071372c46389f36cd308790d262464b394110f47c4995321631c9d8db1865d85393212f31c4a93f24e124ab1ae2b4c9)
(k 9 40 0xa70a719626c2586733212a6496724611cb88288aa21ca48a10551246287f26246cc312f50430d0d1aa12f10e6186a93e0d4429411061dc9909893e6d81b4989372a63553513e5b4a68951361e4a187721a46ca09ae15aa786494a21a5548f13519659caa9492865b4a790b23623c428a521a28223cb68cb23629507224314214cb2ac504d10d709541c888a50921e53d03695a24c47835a5631443d4d12a36c2844a9672465b42a8c529a624ac8830ee2b49e89b4445553129e112a089ba3e26e26a2b43688930c4298514a31429d310db53436d1f2da6494310735c30d1b024986688418951360a4a78771a25044c9aa18686841c93aaabca22644a597b29a5d4b899d32e6a4264ad17958c9194f18a284585490993552f2b214e6d84f9ae4ac8fa6a46c1aaa493514250c529552b29e8a6a6206aa7a535230a4554368c2052a1e918d723e8686a9a212328c6d94325e3549591b29a1468683127aa08aa887a6a449965782e69a8f250cb695518a28cc28d129a4c4ab93f312132a491b2824343551f12a42c558930af35c8996619604fa1e9a9412361144993b2bc428950438d12bc4f9aa15e8684f84ca0e649c608888787b15e48ccb1e5350794344344453536c4bd4d0658db21644c8f93e2b44791235c6743ca62112458888d562453c99a7a26aa089e9a21964c418a4d5ad052104b093d30aa48ad2b25380c54d56132c61989286654c697d2b259c6d96d2826142bd5523e46cc92ec55429647cb08d530c6b86db6244c444bb4d49893d31234432d0d06da1e4ac8f91b1aa4c4a5a922aa43443cd5634224554d525447c5ec4b2ccd3)))
(br 186
(k 6 23 0x5296b12621c4a89991924e4dd670aa34caa88f0621e44d8e313e2842991731c296132978cf1b66590723a21ca71a2324458ad)
(br 100
(k 4 11 0x2ac4c98e21c3b95912a25e4d89f14132c6b8ad)
(br 76
(k 8 29 0xceb191d14125e8d85f0a138c46d49030a826d90f13e1566998e14e1e5191a221c9f88b2a203b95a23cc30af32cd309e162c288b14327c27cd703a328439350ad514478d73541b65688b0be29c478832ac3549ab4a5544287d0ea0ea5286a89b8da5186796610a6281aa578c50f2515514343324d4a288f1a6a89c90ba4749e86795630ac4897a1a524544c32321b4591631c624c8e88523614e6d89b2822cc5589a9aa4649e82c90e5246189f0da34cc701cc354d419e5191715a44cd50b33142c8692222155d01e43695e594a688d282164879455443e84695617403595e8e8a728aa88ca11d1aaa895a15e5988508521e8685288510e63861aba23a8c9a248849)
(k 9 41 0x434354618294bb15e14261a225b4b28ae8a74342ed690a121a8e86a98a3c8b496514a474ea857a6a0795757931aa69371f4d511e1343a9862cc8d9851c632cb098d07a1b4b496d2ca1428e83ca1a0d45594d17629430872083a3a6a8cf3442a6ac95d1aa5553d0c526ad483454d2f4079564c3352474bc8b30ca4d42eca50a714a2348898a2ac5e81a186354b488e9a20d54749a94d5e4c68bd1741b4595591aa698b28a56245748690a5045681464f4d512a688d720e43c5385d9375543a89f0a7282568591421aa9a8558bb2942b4850d721e5e8194850ad38caf0d5146869121352b4428d70ea0d4ae9112aa0850ba2c91b15a508290cb1ae41c8f8ab15a6a82c8ad34c2550d11b2cc1464bc5da2262a920ba214049cacb324c4cb20e5288712a4294d05d2cc184244895042983398626a4f48d8b334c2322ccac8c3534d131c31c42ac21262ac5993513e5345298a276534b1068986184878d70aa1e44f8c5232284998cb22e2cc589aa162156618cb22c0c3254ab1a22343c8b12323146d0a10539171e46794123697842886b3aac88d8ce122438a68d20d719638c8523a4ec3693546432d6108690a2626291e11e534b10b105d2854927a135224b496728246422d5918a2b222822cb11ae23c598390521142c91910e3688d27a30cd50850b21e4a69a25d82864b8d11268b86d836c9a8930ca3545292e2d23684545c689760d24d44793f10a438531195e4999511160db1a64cc528614647194b25e4c46aa1e0d333cc30479b64bc8792726a51c2e89319e30c5894e13d23a4889711e3450713e56a8a23a08fa3a5d9b621ccc8c52ba4c4a0865ab252c8c8d528e34449))))))))))
(br 109
(br 102
(k 8 22 0x16250c43ca51332a446897a6218e90831d4b30e20cab8c946c9b97b1495448c84dcc708543c4647d1a250426299a9a5449da2214b15e5cd2f2a24ec4f8911065051d10f60c2a4ab0a712f3245291b0fe5344691d18253c5894142c5044cd0f23655d3f10f23a3448711614618e3082d91e444418ab2ba18e5693f08f11a08e8d81f2ae4344bc5b1524849d93f1474645588329c8799e1a2232459430a5a32888a18b611c4ec8d12d4dc14e8ea5e2323447d14f44c23268ada43c50c3888d46c4bc639191fc51429d1d1169081f4a726c4bc3d9372da1364852d23229429d6b0c2214a699228644c4f94727e4dc9e921574514689528382eca714f2b4438c791e2c6879ab143464858930ad2a44dc8888610f58cb114f11e28a879962e632c9b9160e215256a7e2168d84990f0be2348e8bb0ee4ec4388b61c4fc3f95625e2b49f88b22246c8799e2624749097530517)
(br 137
(k 9 33 0x2fc838972ae53c568a126a274ae8468fa2642fcc928e272978d117a32c59ccf2ea29e4bc998af4b414a6887d10a4c44f8a11922323452d13a5549a84faf655c2bc48a6622c26a9793215aa2aa217921a46d4f14f3246588f2d64cca995727651c5f8cf48427a2ec969074d45e89917e33c648910af3450f01629c99f26e97a8e4444b93615313e46c3f8af2844d52d0852f426cc90c94641f48b9220794d45306115aa089a8ad232244990ad1321d4ab8912224e98e17a2bc8783e8c725a2ac9ca6a12f31c9f9070f6ba8670ee614ca81f4488bd0e631d2f4cc2646390f61c09929e8795e2acc38832ae41d6b04c98e298878af27a4e487139043a6a4749fa0e55c4c9162224fd5d15112e43cd10469422c43b92f45c1354bcaf35427e459171224349789c9325f89789922245c8f06aa2e1aa83857a1e1ec63a326084bc3ea5e51c5d8bf2c24b46493913b46d452a625e2998515a4f4ab8a6b1228a4bc952ca4dd411821394bca2932189534a296d11a3249b92d21490819d2f26e62cab90f24225c8c93d3444e490aaa2ce31c8793712e2653311612f594ca8c928a31241cab9335042d24695a2f44c9870cf2ce20c4387f33e5cc3e89717e62d192424dc5b4325455542c4c492a262cb8c145c4ecab9892ce504a989f20e53c5790f25a33d7b10704ca1e20c9f93e22c5784fa6e116d78bf13921c26589083a5e4fd8b10745c1f4999821534e445aaa07d53c659330cb5049ba5a28253caa97925c2823595a28a45d310aaa9e5ac5f8c715e1a49c8b12a6194bc93b26633d214d4a9)
(br 142
(k 8 26 0x2ec9109129cb687321626c4397528e14e518979a211221c528cb2bc2953110722c9a86394f5042ca4bc594a71164c4c292267853c154794d433c8b282624998af063524688639225a415ea3a320f24645393e29e41c8514b2322ec8d88b0cf41d6708707d3248c8d11c44bcbf0af19614e83a7e42c10663863a0e22c9b4b453c6392f15a8b845c4f236544858508a329c3f87111a22c28c9a88b2f46a81f4c911a224bb0c70fa3985196214e678519a22fc4bc678bd15a19e9a8bb15622c4b8d10bd3545f95e9089727a8b8a30ee5b4b396b2a64eca58b48c70e245d2f2362349f81594bc7d2bca1a6610ec68559160fc4fd0b25a46445cbf12f1a24646487b10e25d510a603e943116278b1146344a48ab53c45d2f41cc1)
(k 9 33 0x13d0aa8a72869793527a2aa276354a6a42444544444219611224ed5529a11c9b93515697a9e0c72aa4dd2151c2fd3f2bc156909362aa3046a93943c4eca19732f65accd9771623543b89727a9097d302244ca8a51324fca09112bd3305489ba765048883c899a229a95e2826389b053d112bd4314f19e43caa94d484a48c927e9685d8a712e4dcaba0e27211eaa93726625c4e93d45cae86392105356950c9a8992369789aa222a25f90f2ae868aa8242539932ee2acaf2e65044e4d11325445f8cf0d6978972ce51cab90f27e41c67d172baac90b10b0c71824d84d9622ec4b49d08b97a5486091a11129c531655049986105e95d45c4513b25e43caf011a32aca154c12ba1c44e94d2b23e88b90f324284568bd1622bc678a92362fd7514102a56d4e422c9c8a12b2ba8bb1928b85515a4b48689d29429487aa225e1f48b8a92762c521051a4222c5f87b0d22426586113a146c08ad2923248590d2224fcab9412ba45d354c41322fcaf0bd41c648bb0a94dc99854a2e3544ccc12428c843cbb19e5c4688c7196324a895920e3544c93523221c4e46590710a3443d89d29e12e1366584c8cb13a3251b0cf41c55a2e0bf46c8f0a195299825ccb42c16717e52c25d4f0f6658930fe17e5548f1362aca38bb26e54a62679525f97f0c24cc6889929e54cbb88dace50cab8932961ecb994726e1dc4d95126a9789f09da0e5388da5a131272654aa8871765495127a2744293725a4cc4e49913535423c4ca5e3450f0912b425ea09852e22149c90707d4d425c55cbf12f4dca38cf45c42d6b07d22ea784dd352624f48c85543c4d450d2f2ec4e4ad12f15545d3310728226e85a5a6394a306264678971564ed0d06548545))))
(br 106
(br 87
(k 8 33 0x11309092726a608cb0722944e97908ea4e6889351c2a28e89926a49c90a7626a4f9411751752ac319592d4182b487f13a4cc8c9812569f851d354e4474508899322723e86111d2b22429391932a5e47904ca26b589394b2829d88d9264442229393b24241c4c9653441329c91d544a68908d121450d69059d4917a1b44a8a12f21651d244cf1272fc4cc939214dc484938d126624ea796917687804712638a866887f1362b45d5491215cc484610a5a865a8a511a4f4565351730cc5f8aaa6e4cca08276608b317a33c56a962fca0a2219e8d85251b1332368e93243c26d13065a1e4ec5294117e236609331362d52707d13224e5a86d1595e4b486113a2944896d2ac5a4908bd2921844889d266349272ac6893f282244a496527a534aa88f14227cb598728e2cc568a389a8c66589309644449cbf2364ac3045652713246c8896527a2ccaa936222a8893a1e52c9b93b4e52f)
(br 137
(k 7 21 0x12217667499554d315a2941f4b545cbc93e24c19646c499572d654d552fc1764398212241c6094259c8681fc5fa2e2ec8f08b97626a5aa5e1073244d4c1126564305111354bc8d05d8c12ac29447a2e1eca3a4e28e2ed0f135097a8e8792728c51c16a51a6a49c889171a62ac23a699222145f88b91e2ba1cca694123a8688b91d14a2fd6911b1569788d08f484cf)
(k 9 28 0x11713a5d9752ce42c5590d444908a11664d44c84650f1f459c9092f32ca3821cbf1965049987b28eac842c8f17e5189092f21a2244c843c874e49a9192826789c90b2d4232ab9433065fca891b0f64fc2f8ab25e5a49c9330fa23c524b50b55654503e95527a2849989916a33d2f0f68388c8aa97e4348d9430b122c2fd271172744d4839561ec274870bf24449c8c91e1432ec9711a21ea8858a2208d0fe444cf28c49c504a32a2b482fd4511e49c438971223444a91121a534b4859aa28594a16a1194d46651710aa287f2ea5a44695111722c958951464344891127c2fc2946485d9562b4229210fa2845e8529968b860a0e14a999790595ac17e484479764443f8b32744c89319e348a28d12664349588721e45c5989713a3245689a97e4447309f1762ba2d45d90d1661fc859591464bd271264d822225cbf89d1963045d93f574a79170b116646c2a90d11e0fca98cf15a5f88b8be19e05d21c86a9e3486795641c53c9b49c244b52d61cc4989f34c5542ecc08d32d25049988923226453c69a8a8b93f1261822ecbd96d28649cac9221422f456a8e236504a19190724d4a59472ea2c49096a14351cbe8c10fe07f25d210964d89a89b4bc2655109e8d12ec5e88c96a13e4889daa222e4fc8d95124e654bb877132344b58b528e4ec559820ab21d2f0e6838838a290b26a544bf2945189a9271466c4ca9870c228abc85ab022b44644bc7720e2b4a52360b112a3e85934cc48565732142451712e0f2a485094526416abc98d30e45ca792f24e624a48851b4348870d32825f452919166225510bd5a43452133d1d)))
(br 103
(br 142
(k 9 32 0x44426a588f21625683192242c51cba9b532a4d4b29a630e8c883a8a5641d43e98e28229cbd08d8fa22cc909128252818c951451221e46511628c464a28b317a224c496d27a2a90b14a184ac8750e21fc469a21a24b85f8bd11a0890f26c4bc911244389460fcea83911a114d897b2d2578ad2321f45394a124648611794d46547f1352f2368489a6504ba9455441420f63c8690a5224a70892f44b48b1924285e85e88912a578971962b42bcd10d226a638519925146991348416508e578b332a2f4a2885244c284512a10a699412ea1d49a93223648446c839a6534b393126a4bc5f8cb45c46424c890af56434458c979961ec519210cb1462245910744c224bd1592843444f8519422243a9132e24bc7908946c2b24490aba82b2359af21a5794531646c599192f21743eac211244cad0698710ba514a09195d45287f2164d4a988320e4c81c94524428a2e89e932694908b1524b512708394730e9394e0c92145987b46cbd85394620e3f8d32322b41a65cd4f17561c59a862ce22c22ca1a4ea0828c3da8e214222428a095a28c9090d49c5049365450d3f0839163254d11b1a62acb29691815cc8c9072b28b88d855a4e28c3fa5e175284448ba962294ac8ad2d4cd)
(br 133
(k 8 32 0x5a4ac8aca8a19625a8d8b529650c6388b5142a53513f4642a8d11920ba3c89aab2ba89112d21446d3b14b14b4b444959232c489388d8cb12e49cc284514e22d4521e24e8692b2324ec5058907d28cac92d5a4282a294f30e1e49d865a3250c8789ab025645049121a22c5198926428cad11920ca511b2d250c2945151b25e28a2d9524fc49c83296434c3aae0a95145e8c92d2b082c622c4b95246c4b4a32954d131574214a692d2625248c8c954414a24438946464a49592ae53d111110a9174468992b24d4d32422862c42b4a50e222c3e8a18f62142ac5f8b315a2c4528790825d4595411270824591944428c49cc91124fc831272362b4b511b2fa2951712f234cd)
(br 136
(k 8 24 0x5a51914d41c8794f09150cae82aa4e22649cc702aa76ca868aea45c50d2f0a315e869350a30a50fa2c45689aa2624428d3d0d129e434af0830b69d8bf4e4790ae90a2b43c90d27a50ca08b126a1228786d276698575654c429c1225788f24e1425e90f1061ec569410d2122428bf12731c55085344988428c70af15632c3d88f0b62fd2714b22c2bc58a623182f4910b11b4d307923218c3487d3252d09925c8711e22c8b14e4b4910b11652b429085654298588fa15a229510c21a62c869aea28c1647114215a1c45c54329421439038a4e14451893ab24a8568b1154504458fe0ea34c49038a5616296a32156146938508fa4c4574b115a5343085394a2328b92f0630e25050d324cd)
(k 9 29 0xa2822d270a0a624d422d2711a6594a16ac4848a2626ab18295351545156912e28a4d56102ad13514670264a513e658952eaa18b18b326a3d89aa7627e1472d656448aca264a993b1665c53d192428899355742a43389a8c9142295130aa5682b4b52622343988526a6982fa658d14e49d88f112234a0919135264599430992544b8c92925a4ae959534294c705f8b51326a49c88d13d31ca508e14a5e8599a6262a68c90fa5751b18b2ce2849d96328646c63a0e18e908a087f0b622c5587b1522949e88d14323c909072b2464cd1a50bd4e45ea7a5a85aa7652cb88a2a8216aba89ead21a428c7d29216a988930e621c638c929a1262fa2e94710d09c97e8d85f927514b8851a9a27e49cab145236be898a9624e45c79294634c920e24e19d0f09d93d14229d1b21ca910f54421c87815ca915a41c5395329449d3b0bd5444994b2d65c4a68c74b429a878c728226414649c53a1e5287b2a25d4439072964ed430cb24e2d4838b598e28c515312a24b4a586d4d42ac2aca920e21c28ca50519562d82d97a0b5a6a5a99543c2ad4f0529414e4b18871274b48789361c2ac5198d0aa648588519925ad690aca4e25a52887126688558611a246848893a5aa882d4649565a4be8550f24eccd98745c46c11ca0ad66384d51710e2444995921a2d4bf44c2949a89c89fa1a2a52713d5a42d50f11a50c5048789954449d2d1394c41cca71071462266587353c2d452a761565449a92612d44c4e5355ac504a39431135445aa5629e8d89da965789a854a6249c688c9276434a294d48408f2d4b113d41c294c4a9a20ea29512860ec95849c4a943294a8aea242a58258b146c2aca59212d64ac8d83b126544a188d29c2c658855aea46c7b2c229a4281ed432b4082569b12b262445d7529a27c59965156434184a320e1f4c93352f))))
(br 133
(k 9 29 0x8b85398223a1455a44dd5945cb12ba11945c3b85f0fe21c4f91612f32d411272642fa29ccb18287955024e5898243a6a14e25459ad62744bc879460952549a93712e244b12a2284428ad0b214e5985891a1624c89d0fe939412aa888a28960b12364d5172821fc4f92608f45c5589714652822ccd28a19a4984c94625c4e84b0b121caa9351520b126a5652f15a1144c8a3294b591b2fc46c5382ac5a4aa89753d1732c2b50f096444498990fe2d65f88f34c24e668a921e304429551466886584b48b9364746894e2646984597e16252897a8207b11220ccb10a2b4a099a15cb293511b2864b87f13e5a8c704b07d10a09098e4d8b2a1e25ebe91b05d49d312a42a56b1651242d45917e12d152a390e24244844a6a0fa4c91104f49697e27c4593514611687952534538d10b522456899222544a50892824c4888a35b430446cc71512fc4384495a18ea194d0cb27c51911474132528c10fa27c88a7622e8c97a1820c721e32d451822ac31c7530a14eaa89513227e2a44287f12f31c31c6321e12a4bd45156939364d45f88d88d18e27c878d12222b42b4a710a53c4589712d28c2151d2b2544a514f17e9d85686386311b15c2e8a515625e8894e15a2244588d5044dd3f09f8932b47f12755c4f845cc750c4dc4647f1ec4b4a191725e5150f11b22228c3d8e222242829d271f427e2ba2552729c4285fa2e43cc1334c9)
(br 136
(br 100
(k 8 29 0x9689b03f0a341c9da4e5944d9692ea20ca594717c870c624c21c4f1335fc4584e90a2cc2ae24e53893296a798732a5ac459333044b93103891926e49c399314b49989931c4bc4289b09e5582ac63a5a4f814e97982132528ab18e5f8a793545c3f810e969490e624c4fa5e878146ba9672760fa58a4e2fc499812621cc4faba10e2322ac4e88b2764f8a72625945948d0c71532554317f12d53d5104391753d2715723243c9b97e04d94e4a9412669784bd2727614e5f93129a184a098518e8e84d93b17e86814e63856a2eb887f2820e24a91d07b434184a3294cd)
(k 9 28 0x8694a1cc8b8d335226c3e96d4e4126578872c62aa69887aa20fa968a51164886349b95e43c9391d30210a2bca312a19499185069a2e264913025a4538a12624742a98e1324b4aa95d24e624b490714e45c688a118eda834c9124e41c638a722e34450b2a1320fe5784126247463aea2bc699630f61657536a6946393b30a234558bb312574b4919082654b691d0871c4490639360a31662c87b18e2ac8692d116938879434c449d1d08ea4e2484a93213224e254418c624e9d95e23443c57a326081562bc8b8aa932489071429c8a72ea344249b532a3081f48505510a1322c96911a34d5523a4646d10f24e2ac5d8c722e474699a90af4645088d2621fc5f8a50e21844fa6a1132623445d8248ea1a23c8694b48b8bf10f25a1ec559072266983ca7625c0f2575352741a49503e8438aa41d2715643c988538438fa28c4593325e4c4ac85529a578b291a34c21a57447a4e44c2a8af26c26a5790f136499820da27c518490c11e4a489931a6051d045c650a6074699822fc9988b0bf2641a8b31462ec304390c11545e85743487921a9688b132ca85785395910e2fc5781d304598bd0aa28c7511a2749107915e29c6889129410e9383a841c651e49b083936478868751a425e4d9271272acaf02a25a128350692941e43908f1c41248d04f94e6985749f15e8c8534aeaca49c9592f16525e6252d23287823d492ba24c878114a522e34d8511a19455334b1))
(br 139
(k 9 29 0x6391b24e4743398528222643c978a72fa2fc4a85f98e2da1549389b89350c4488d2b5452321434850714d1d448535262429332f661cb193b2264fcc0867282a1ab2938a92d24c49b9412f64644857d0ce58d45141274c4842921534ca89515541c4cca0b0a19621d352ec44c44cc709b474731310a091310aa2865a6a464c09072a4c291d1c432c9793208728e555350a39352c6a79872764ccbda3a1574d45f09a97e29d3118e23aa188e94352422690849d2f474ca98526c5558d0975342cd191191995a53f21e608a394321e4fc9894d28a27e5691b2822649d89f0e641d5d03c84b97e214939591322ac4399646446d4d23a236638a715a41ca506386391d50c43d272b4468a911d2da8395508730450c60a322ea17eaa9191075ecc289f0ba2345496d14a538be90f1122d28e95526e504bd959232a299a0c4ad29e95d02aa48a5e988b112a14a5fa722342fcd305aaea2b46895d5045a4b09071f42d52111221c4c85cc3d94e0f68789c90e25e18e9c9221969082594f50432cd315615631cbf49c294638d32c6484aca3224e554c913118e4849da6a2c619c4593f18946ca18d313241c439352325a54d17506b0f62349089f9960fa2a8ad17526c9f18e12134c6390e24c2eca519218e13247ac607d1743987f11e574528c922c21c2b4a525e5f89c855aa634c2d45da7a1849382b98e2349144c46c4c8610c496a638871762b234844ad2324569191228e8478a716a34c12c7b11a13623c648991422a4978a715918e29c4e44e55917464a1e93847a3218ea6845a6a26a29c5cd2f4742ec5391912219c4596341c262278a909b43c5988f232498aa97b26a49c8c96b11a22c9b866c872ec6987b44c24e2ec9b1222cc6594d1a61cc8c93522641d3f05089e23cab08f25e44d3b304bd)
(k 8 25 0x306a795b2d654c358cd28246c2cc9332a4ec21c9397e28e318538f60a61f49f0bf32c4585398308e50c659a71066543194d2ec23629d4725c2653f0cb1825585586684bd3b32a5ac871562942ac7f0ad27ca704f214a68439a21a24b94114131c4ca0e28e087304518992d65794d0f609929cb48a30fe1cc4886917624c2d24854726a5cc569270519265a4469271326092d0910712244c90e1823495e9784c93e1468c83049a96b116538ab1321142547b0e624c5288513e648a985b1461264f45184990a539412661125a87b11b20c3f841a4e28e6986093225e5f967169464c705790e2d5192f628c69a5a53c9393d2421eca981ca5e23253cb5ad22322ec9f1890963486248929416a90a6a1820aa8da19c8c94e2788527e2ac4f8a528264853d2f232244a08a512f2d4c71211922ac7f0cb98d18e978d32325ecb196924e4fcc093d282ac89941cbd)))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000100085000000000000000000000000001, 0x10d5048008000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000000100005000000000000000000000000001, 0x10d50c8000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000000300004000000000000000000000000001, 0x410dd249000000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, true), (115, true), (99, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, true), (115, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, false), (123, false), (117, false), (129, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2.result
