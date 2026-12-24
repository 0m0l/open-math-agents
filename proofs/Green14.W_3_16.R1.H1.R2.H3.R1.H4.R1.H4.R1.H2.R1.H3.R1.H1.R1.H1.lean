import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 3 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1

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
    ClosedState 0 238 (0x200000000000000000000000001010044000000000000000000000000001, 0xc5008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000010044000100000000000000000000001, 0x1000101010010c5008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000100044000000000000000000000000001, 0xd5008000000000000000000000000000) :=
  ⟨(br 136
(br 142
(k 9 27 0x43c28c668bb1564957920648440db50938ea24e4dc4a8a55e559091206a4890b4221e40c8fb1a19e9d89b91f48c31c5d87111a2549194312135cc508115631d530a799e32c62a361a14dd390bf0991948d95316f31c32c61159204a18409b248c6b8c51262ec5593934c47c9c8812b2634b095319e3143150f2062acdb0b729eb2856d1b28e2bc5b8d92a65bc9b95926648c8f8d724295833d612de49c879432a65e5510ab20624c4b8b72a25bca38bb1023153733c529422ec4096329a256c590318b5441ac6534c4ac4097e102bc85da7619691862aa626e314d906710224433d6f2a6194db0d326e54d430bb1b6739670cd165132558cf0ca6b86ba3e29a16e6d8979b24949b8cb2c2524558cf31d070a516e2bc5d89713634c5f8b198e5a4ad88fa4e484b0830c7f17e364408db126264529652b628c48a361b249c4dcc75649588f8528ab14634c9c97e2ce4f97d2964cc2088f96e5855105da3e928a70c71761766d89918a13251c8f87b095534b7064aa60fe919562764e44ed4b1562645293e8382bcbb0ab3144c8cb1664ac5fa0626e31c599332563148d831a9a29abc850b5a1428f9252a26046499e0995ac5d8791a624e5585999e5445f8c3524e3)
(br 146
(br 113
(k 7 19 0xdb1462ac3a8af0c541c3c94d2ba4c45d8a717e29a2448384396e16153d2708d1d42345d8b718611a4398e2acc92920b32264c99e08717e29c478a693e6c899122216558a69861226795a0da234c684d17e1843a90216e50ca58bf20e31406d9514f17e938a699533c9b86754d286604bc9710f22fcc69374841ac3c92132236c9195d1335bc95afa26e0aca327427444d270c541c244ab1961743a8db09133d59)
(k 9 29 0x998b998ea397b2b64acbe95306791e5ecc392f18654cc88c50b55cd2712f4ec5854b0c34fc16aa58c52762fc6393f2a628c569561a631ccb12736c314a1aae0a135c5690253c49c9d0aca5e554ad9b26985ea462666b89f13329a5d94927e18e898938ca1b2408a70d317a9588999217631c296bd9a618a658912465586c897a96314bf0c74ec2ba4dcac9b24ac9d94f24629c2b24798a2fc6489f102a389193a09b584a68af13a1844dd4717653cab94909109e5cc2d45d0cb4dc4089d4cc534c712f5749d99e36d070c314632cac8b0a0e4ec6d86da5e08f5849782f55f06613ab9999106338972d252c18ab089166c57db133c32c9b8db276c28838564b092f49ccf18621cab09bab66986ba86081364ae93114e5c49193b3324bc6d8bd19218a4e943156244a497e818b786192716e4c4a495f31c6293747c0fe17d524b9a4e3243b9852ea5c4b49314cc6b8cb17e1769190714b116a38a70b317624eb781fd4d13a618569321923a8a70569021945f9ae21d1f15912351c9b099a060ab49cc587f2ce624a794718e8993f20e47c9b8cb33c21c33cb517e31c28c4589b2d21c48102c93a648a69321322dcab1472b49f8c887113297881a0e29a8f848a622ec57523099554d939c0c71dc97b2e51cab9272a619618e30c58d2f5bcac99b58431d850329a6538c90772444089795a26c4bd0329e27426c619b61962dd430b793732cc28692ae49ca58c30ee274a9a3e1574dc998b7a925345854b1212b44bc6713b20c2d4b312744c22697b2229265821d7d0975bc558411b64dd4f1272561469b93626e26c898b71461743897d17a2b4648990a2266b78c71594acae9496144ed1f33c5843c9832ea59c40985136534ab92716f51ca78af94d4845855305121c5249994d5f450d87055aba91890aaa15a2ad2b0972de2ac4d88b2064cc9394f4dc4acdb35d0b))
(br 178
(br 152
(k 8 23 0x33c67a26524a794324617e8193a176ad881aa61426b8d31ce19a1864e90f1a639d4705b9ce28c878bf09d44d1f0e71a647cb094a1426281d46d85b85a114409423346485394a14a5f89d0529022750323c54c8f8b790f36c6b8679a62fc91136739412aa314a789f17633c65861ac24acaf8a316e34c9190f09f35cd90d71b630c249030da0c26c8b5102294244c90d92fc56c6299a274364b714634cab0db12314f4cc6c848936738a70a131417e8793a1b6678538ab22e6b98e12a13a33c6297e2845ad130cf14314a6c8cd266738738d919e30ca30bb1465b85395329e1d4b689122616a4987f13a3151f0b70ce07f4cc558b55bc324bf1461464cc5a90213a49c911261ce49d430c512ab08a698634cdb46c08f17e52a4e5b41025f93a27c274db14e2846791f1960479b64e8a115e5b848c5d93a2949b16d554142899a61172743a9131562bcc511f28ce3)
(br 149
(k 8 30 0x993145386333244cb791b0f22ec488e316762c5099e0cf38d1f0cd28c91867a1630a5b8a497e16e49d431732d257d470c515638c5f95f142698388a714a236a48699462dca18a49968786794956428e4e84eac22ac43d3327e104274a3a9228e62d0314932d070b710b292559ae0db1c657c3897d18a324489495448d8af1ae0e35251f5548b83f9230ab44c1ad0714646c5cd1f12322e57893a061c65f84c8cf4fc554a494b20eaf8629ae9c8aa8cf28e26c938bf13a236555610db1a640d430992bc2651711f41c2645b95617e2ec698b514723e4fc2699e5242ad0715e45cc50a30e26b8186ac8a5584ba852a9628cd907194a2d48189d14636c838d764541)
(k 9 31 0x45c4e52714321635cac95b26652c2ac5a98529a54c4e89729646d7344c1c451a8211750d610bea4e48ca58b711750485857ab65b4538bf1aeb385652733c49d5f0168a12fa9c90b29aab8b9985286364e71230579572d29997d2a652c39d4714348cb6849c714e51308242c5594154419ec290b29648c48d430bf504535171aea7846d4d18a18aa989ca9653c5359d17ed48c18bf17d29657caca4e48c858cf2ae9f8a393311b5a4c39731ce53d7912712ac8885a9243c55cb194f1a93220762ae9cace9383a93957433cb18d62ae998ab1411c6ad80fcc528689893aa618a4e8a315e2541c9395044e47135213ab68910a5204899a72a62c82accd35c5acaf9431672be939392a6a5813a6c88118aa0ab21b22754d33a1d919e244be8ec93a4ccaf94d2262c94b1562d42093936aa881c6c397318744d392866a459d7d21e57c4089d2d253ca599128436c6795130a68cbd88733654cc795f21e5648bac224e5cd791612b638c67cb99231ce9985fa8625d491512c2564b69492822be9ca8e20644c499471ce32c9c9174fd0707184783f31464a72564c496323637aa78813225e4b896929639c6c838aa229c8590f292236a385448ba269f94d2c2aa86386185387f0bf30c2fd4346cc58a5a4644c44d510bb53c31c9c99616e50ca892729e5e43905da9ea99ce0fe8b8c514f226664bd95715e28c18673a661ce9189cb1649c2ec5aa8210444cbf0a1314a494b12743c204438628348872dc991922ae2eca10b52445186489329c49cc346c15ea788718a5455336c36cb78a18ea5348b9472d64fc739532ee29428c872c62bc28cbf24e1b6a595b266146658cf41c4fc918c314a28ca395318e32d0b0cd14e30c5f86692a6b85349d352554264a518514aa08a303894a9c8648cf0a428c4114324ec8828c9913a1d4c50a524e2647915724e0d2a193313a684bc969322244a109d0e426450a9209d2dd0b38d1f)))
(br 166
(br 108
(k 7 23 0x40cb526643c568bd19627c578bb18e0874dc7399e296698e30e313b43d5910f53c40d751430e74c4a30a335c0c749caf8b54dc52ccf1964ccba95912a35ca7a164848594b27650c9892126649ca789daea7191b1ce2de3b91707743c5d4d71762f4264b505690f614339171ae678b6ae68f8a596f2fa54c6385d94b49c5a8d31615049f85a9021464e93720656507)
(br 78
(k 8 24 0xe30af30c40ccf1072dca8867a421363f881abe50c20c839b64fc2669b84d94344ce70739868785bccf42c38219e36d6149c1c95f127206a18770cf47c39d5108f2ec51c5ba0e1ce36c9b08fa928596a18633c988950f48185712e194288db1c4598631ce23c254690c30d23c8910ee18e8385995e23438cb70ad1162c24c99a1c65d8838e31061dcc927c192be9872d22d2a1890a82136b988f9274fc44d3704a9c68b86da621669d8998ad1768d85b8b32b23350f0cd40c38d5b0cd42c266898cc93749c49c872ce2da908b99b62f29f88fa924ec40d311491e445d8133d4f)
(br 168
(k 7 32 0x6699e55c48859d1333d8516e674878951b639c266859ae266ad9070c22162c8568e293899a7e32c49c839761ce41c33d5952c49d47087a6e6c56d13750441c9b96f4ec10438a7222664893aa624e33cb39c613e43c73a862c24984cc5799624c478b31ae36c5d8b705d254468490ad27c59c4796a2f2a5871893176196b78d71b64097508f2f435c4dce733411a739070af38d390b51c6a9a3e1761aeb0883956196b690f0939c66484396a2f521)
(k 9 30 0x49c35c6786791e5648183b4dc44d170cf4842445686916e0e48ba6219a44c9310b54c16a2b4518cd4dcb99411922444c8936144dd5515919aa489b8cf5f424e47a0e19e26449041c4d1ae2dcaa8cb23640ca48871465644687119a3246d91e42c9d9412ec0ad2168989a5541c89721e34cba96716e564988db1463344c8b520432c5d95616a2b42dc9f19641d1f04d8b32e62dd7b21622c558d3146264579c609095654d072824ec35c6791f4dc4dd170db6a46489112166447c47a361565a49b95708d142939530ab4ec8d91f12289849cb523e0a42c8711363345d90222636c8fa6219613e2657b0ba718ea23627c2520e54c4d84911e5a86516e16e46c8d14b2bc5581dd674dc4c48f9276b419ea58d72b42d45690211f216489310aa1c41289f1ae34c468af1742163a8c756406932ca11ae15c248590e220452c8188324e23c1289326246c8f8490b22163886391a3a8650ba89820426c8d8ea508ad2ec2d42a97b2622344f8311221742485928c24e2992a0a609f20c41c9b16610252cad14627e328952d41a4bb0ea234988490b2114390d312721c9885f0af1a4a189b0922442a86511a1744a8bb08a22c5b9c62262042054b1a627c52c712ea15a599591b62dc5d93130c25c568ab20633c47cbb20e12a89887a3612a2dc569590ba51847cbb1146188b33441c718e70af29e5b86d8e72ec61836ca133c18e508bb19e30c5ba3e1746115f286334a38bb16e21e53c36caf16e46887a361c68182ed4f39c2ec5d0599226781486209a4f8a18bb16e46ccb18623e4a992bc939))))
(br 174
(k 9 31 0x2b6b9a4e5f49f9572d257ca08d095b33a0714bc325395442a297ac2838adb1a27ebc8a08899b2284659912b6a58a8987282a38ad883a065e46395127ea48899514ec2fc6d89d9412864e44c9c6156618a09962861c69c98e34236ca11072b651d4914f2cc41c6d89d29231d2f10718e6b86ba7e22673850a069181c6a092f50c2e6d0a26635170d343c49c2ecdb19e4ec6b8e719643ca715717931c8798d14e53ca4a362be4bca08d742c17ea093b296284a48e727e4e4878a722eaa96b29e5dd492be2ec4ed6f21658cc19751d159c38db522628cad95718752c31c91a8e1966451b10b13a46c48d912e652ca185536a1c440a5e24646c8992728e38c8f0a897114e57c6b917236a1b1625e5b99904154c31cbc94b2369f8718a8a86324508db1ae54c63aaa14613a5d4910939c6a58cd1ae13a2b44896d3642d66ba5e13f644c29a12a26d8658a546c30a389920e2408a8991555410a51a10bb2347507227ea88718c728c328bd15a9ca3e0d744cb389716e57c489272964fc44ce714e55c63869844cbc98e45cada4615a6b8cb19e6c8a0b1a4ec23c204d343c27249ca1ab62044895715b32ca78c746c284db0cf2264e846d5b13a282c68ab1411b2b0a0622e6f4698ab31a55ca493b11e4e449d4f13e286b78752f25545085e4bf33c4d867a9614a26d1314671851846c511731d4db11b294898ad10f35c6186ba2e2f49d8af9961ae45ccf1170ea32c9c94f276294e347d31)
(k 9 31 0x1425e41697122e14424842c6d14a22e5d8c317e174612760bb1352118645c5393b20638ca594a1b46d95912228c2e8b52044a840d412b429c4a87211f16a135795241212b45295b2165f4aca6e3c85f830a2e9893913b10e1c64b842c7190eb79030d724617629d3b16f47c47c47d3b13b26e8396138c8112348441c7393f20643c538b52165858308f0a74dc738db242af841c811449caa210b05905b986094468812b4e32060fe738d30d329ca4aa228439cb51b623e6b95322e46c99090852aa228c4888faf27193f05f9c66d86da7211e73871a5640c16ec68a312a8d88f95f14a8593104d1e44c4a132446c8584f85096e2fce314e43c29c5f4a132c43d3b0a211a598838970ba4c82e87191a5185d86d27e2fc538a30c940c2297d09542c8798613e29cd31392a247c34d0714e2cc5d86d10b2dc47cdb17e5a84785b9c65786182ed2323ca09072e24848f91735cc50e329235a134288690e24ec235410924e41e8b51391b635c878490a25e43893f292be84cb2a6285a8aa22e9885b85b98a4c54706da3e2e8899391b44088991f06342c8394a2b448879192638a886993f18e4b90329635ab78de8a0aa24ac388790622d4a5881654c58c0aa61864dca9ac23224789fa360e326e9191f0f228c46ca7a064ec3089729644d8315125648c47abe11f1029db1256411e38ae214a5648994b0e26243c838ae222873848ce72824acd68c60c68790327638c14e468a29884dc4dd510c21e4a5a46be84dcd306939c468294876b4be87108f2b4858d713738c2e2738e32a2648528c925431d950d74ac164164a535a5f4468812b2a080b4d690e62851484d9))))))
(br 131
(br 144
(br 146
(k 8 24 0x236302898a29c65cc738739b64cc0b52fcd934c0ec4185da2656c8f89f9c627acc81d8e35ec5ec47d5f61447ca309d1442742896f234364d314b1f639cb98cf4cd4d0a3196284568a68e35bc638c51a615a5f99555462432438d4d11335d6f0d75e42dcc71463125bccf038cab5bd75046a9613c5114531457ca5aaa12ec9857d4b2aa31c9997532628457b4a1ae2ac508af18e38d6114b36c52cd354c34cb09b271c4389f22657d7d27e3eca58db15f47c959372f25d45f9572e69384f48f89fade16f5ed33534da9a12f22be3a8a7256614aa8d326e2fc62ad20ab54cb08cb095976b18a319b34c34d4714b2fc6da5e1b228e5e8e314629c558aba56296678af98e0534dc5595e18152c718fb14e54c558c756c33c71a4e15e29ca795314b51c4e8db4bc2844e88b1b21b25e8d215e49c3f8791460f44ea6619e2e6a38af29a6044e8e72ed59)
(br 142
(k 8 19 0x3d93d0ab4dc15e9797649c2ad2b18f2bea8ac22e62e86d93d29c514e70d30ba28cd905f94e60455923146ba85da9a14617428d4b33c334a594d12e2ec738d92de53c9fa3613e28c679c61c61cea384a9422bc5e873a7a302678528ba86a27aa68249c6174a88d736410e508bd0422e4248d9314b70890a317626cc515e2d43698910217a3486299a3642ec9e94a27aba82554d284cb0e30b721c36cd594a26c3f8bf0d212a668af08d33c2ec204b939c33d570c536471)
(br 158
(k 8 22 0xe2a99f61ac6d89710234c39d3318ea68658b715e8b8af95a0b72b45d2c214224c738652c2274448a50c754c4b8c536432c649892c22b4628972ac678568a6942224b08ab12e2e4bd11315a2dcde9a72f629a6d8c519e38d470d58fb5bc5c8db18a38cea9a532622e638a35d43145bd431c628ca386291764cd088bafa19a2a6b7aa22a2a68a186c94119253c5f9cb5443351729a32ca3b6e18aa5aae0cf55c718db49c7396353454ccba66156a08cf1164dc878a9a56314a384d8e736c5bd5f1b11265186294d1ae32c738a30c524d1307919324cd30bb16f44c718db1424ac69a4e0c9504504cb1b2266739891b6284b191361451c568bdb125f8af9473262dc44caaade59c6b95b161314538678ab38c498e72ae25d1763c172a084e8bb19a19a54c6392711c28cb912e29e5785086212644a9a51c2e5750872be528528ba1c631c6b8a32b45e86399e14f2ed170fb2be52ccb1753151f)
(k 9 33 0x2f255c5e89f9b217a0a51e4ca9b20424485a9020923647b2ae0d9124718c50c5224a8996b084baea0a726c624bc94a6144a84396a13e6b8329022e84bd6113751c719a92f239d4b05d2f234838d612e4508738469421421b2b096e2e439ca50b752c69d791c433c2e8950fb29445d9d1723147195b17d5e4351125ecacae646c6d94f22e39ca99672b655c8f8a8ade25c585432be604675270db28635c738cb21e34cb1ada28e654739c124ea5836d3f28e3a8cf0499f650ca585cd614cca98a899e31d2f093a66d4847cab96b4cc648e72bec288995b29650d4505c84d205411131c61332dcd48ab2a257d731b627c324615a918e3344fd892d2704508b91128f835caf5ec4fc99ac20656758112719a57d5714f0c94cc4b87f3522668f89f04257c4d9410e222ce709709b36cb506924e604cf04989f2e4348cd2b60d2648ad2f62d44d8af1560b536ce706925e678c0aaeb693a0b53ec2dd4b15328652c4589b14647c8f14349c2dce314351c2ec698c710232c718692ea33a4da660b74cca595f1a62de678e728ac287d93a16e21c7394b116274678a31a68d9413654d3220ad48c31ab08c545c364a38bf21c48d77062a2ea18e71b628e48d5f08bac29f848d435d4a28a3847d4757ca2a5611212a64861d8f2945e435161334364a11ce2debaab2117584c196d2be5d5530c9018b226c91718a6a4324410e260541161133364a89571ce5dc958a8abe47c919416542a650cd9038cbb4cc8991b16a25d4710e55cb69172be22e698999ce18e4484499a1b2a08db53555))))
(br 160
(br 139
(k 8 21 0xbb34c9e95d26656c639af0d99a640c9992359c3656513a39c678319552b620c819232666b87391e1968f8628bb16351c97869a7a25e9989990347c254e350d4b0ea5941acd92aa12a718c695256c2555f19e152c8871a3e0992c2b29751362bc56555192628a5aba2c2644b9165165554c18c731a515a90d323ea189c862a46246a391f2fc5845856f4bc266de92f28e574a58e723e56c23cc51a750c4cc31c992865d4a5b221694ad652b22869da7acb82aca2a564f4aa9030c94dc4ad4723e31c4ad5327e17e286b2a365642ece30bf0ab5d4ae8719322bc56a4618a51452d654e56d)
(br 143
(k 9 26 0x234aa8ad05f8ba294d095215a3285c8922ea63c5d56d23c2b5c50aaaa22f4e28439b217435c950ea1525192f26418a518e312eae86115e4c98d2922fc2e83909a1326c8a90ea2282645f8cb13e628d714a33c5e9a10ea9c838d5538a5a4cc91b3426a41c56d0c21d4811551ae52d5316d25e57ccb943139554358bf15d25e50caf8b55d4569b531c33238992172204308c88e24e9b102d86294639c528719962bcc7865ace57c38ccf17a18312620c518b519e6d93b2ce57c4089731c21d392645f85c849cdb13a1acad9031024c84e8923221c495167524204bf272d8840aea0bf36c6796f19638c63893b1e3621c922091052204229a96c4c95941c42fcc50ad35c678e71f61ae36c679762de54c998fb1ae6386d89510e15d2e4548ad2564cc4b90315e23c43932134738a31f60c25d8752745446795f32c64a7a11b2dc2dccb0cf2d42766488b16a4f88d9ce15a7d8d90cb1b25e8b39762a66b8388a311a2d46c89d0d627c6795b1ae6382ecc74bc13a4384115255c5a8710b5244639b612257c32cdb5243249e8a49461045e8872b61b66b8b72e54d)
(k 9 24 0x3283891e2d65582fcd931c294811720ab4e5a90a91b2e28d3a8e5242bdb10b7956324594b92ec2ec23c992742ac408459225686994514b5949c8ab27631c52d5d36216a5d84395a718a899726e524a59454cc2da5455d09d3645793329251d2f0b78679c6b398d18a2a26d94b2e62fc6153b17a0bb36c91a922869986d8811c6156628a50e31f636c5596e1565e85289713a102d49921021c66c97618a18a4c8bb16e2f4b903b9b63645d8cf31c2dca5a66b282ec5f8cf1362bc5b8bd18a2446caca174549912921929cab22864cc5c8bf10e5cc558cf15e52c9d90324636c53d514bc38c2fd0306b2bc5e85f96e5241ac678bd3643153b13b0b725463b4e14a9784090e1f65686b9650a52ec4ada71f64ec629431c615255cdb11c2ec2544c9b22042dce32062d69b8ba0e359c678b79f6314478aca5e16ea1a9e9ea4e1c66296519238c5a94d4e4aa98318e1c651862abe63409933d654ac52c9d0a32566c8af8cf2ec2dd3f0c53069d93709549c59491856a564dc364c527649ca18ad98e5f8628b72be2ec268a9102184488a513a18a9f9af16f50c5f85f8d628a4ad47156069314cf12753433c6291e6d8518cf4cd1b)))
(br 176
(br 48
(k 9 27 0x1a65b9472f650c2dd8914b36cad8bb14b38cbb82a5135cc51d6551446c5b5131174bc5793b53443da512f61c46cfb06da8a314a68b710634c45d2f57c574bdafa54c5346da4e0ba266a2aa214523659ccf1a632c5b98714543c9b8fb22e314998b2aa257cbe9534ac295551131b638cab88da2e5ecc29831335f46992b2aa236a98c70c52369d85595e1431ae8bada2caa88a9aba2ca4cc4a9372be2ca9da4e2f6514544cf2ea51c579332da97a721331a68b8a72be574a18d935622e81863aa61ab34d2f0408c917e23d174dc21c499650cb44d0f137256a385490f0e29d82a4933ec45c3653738c4cca195f2ee58ca395318f34cd5824d0f4bc7d8e32dc4ec55d2b36c36d490879b64ec2bcc71b229a5f4b29a61b26b86d9c62062acbf1334e5274f4144678c79452ae549a114b2aa314e28d5a7ab78a9aee152226b7903196af855d471c61dc1d84d342524659b614544c998e31b63385093318e02a7195633614b34d6f1135cc549531732969984e8c628ea489e97d40c40cdb4bc31416ca919631c579274ec174408a72ee2745b8a5ad636d850a92764bc6993315e276284cf0db2744c8509332dc59c6d95f28a31d4f04c8ba284cb0578ba6c84d8ca0cf21cbd13d1c65ca9a2762e45e8cf08f4bc51cc51b25f86d8a68db22464b2a9289789384998e514b1a7a5e4b78ada9e2bea88cb8da16e35d4706d12a2e4648c738c4bcdb0fb55c19c658b19a61566391716e1475f4db13d206b285d8819b6cf89e979192ba85c95359c6b8af95729222e81a860bb4f48317d16f57d5117d27a4dce312f17d4e4931fc2ec6352f1c636d730c50c51969ea1e13632c6b8d3126a585e83c98a5e4328a595631c978b399a19ac58879752ae31c2a8a590e334c59676042acd733d1d)
(br 56
(k 9 23 0x1920cf31e97a26256b286c93b51c718b795d29650c99897a762543f8d92ae8b8b287f26e14c5f8a335633c52ccb2dc45c6991322c32cfb12f2262ec629b608f2bc5c93725636c62a061723344c89d1b2142648af0871742a49b14a0ba2a4b749c3644389f22e2565b8a518a654ab85daca2968d88d8a91723144ea7614a29a5ba6ea28a518a35c6697b15eb295d38a1949e88b98e2e69b95713344c4cc63a7628ea88594b72be938478c74bc46d2b13b22ea2a7218a1720ba57a8e12c5f84f97619e648719020d733c9b13b050972818cf1ae6d8578a92be46c5d8db17e2e42a86d11a3149796e13233c60cb73224e4224db5cc2a4a286d0ea51c518b70ee16e628af1b218a35c6d88d0da224549322e48749428e204a50bb28429475165254236438a52a41024ec6d96f136594818bf19e5da7a1426b89908728a50c819ad13e5ac248d731419a8daa6136315370d307d93e51436ca92ec368a513255cb915e24e5bca789ea0628e57893a6e272b985da7610e1e46998a16e1e4cf38d1d)
(br 80
(k 9 26 0x31c338b528a324224550672ec36d1d02132c5b8898d304f33c11eac9461466585d9c617a5b83a9b618e558d90b507523c5187b1264485b90208a5293607708e3a87f1b25142a8894bc34c528a30cf2f4208db1c61a6558a71162dc5490e0da08a28ccf176524a683d0c91763a8c71124e85286c8aa4a819e51936136a58db25e2546c81d44121c8d0db09b13718e9c8b506a49432cc51d436c528bb44c31c251060fe2088b0658b7192535892042049d15224a52c8d00e94e0c626c259762f42a84122433c6284996a2f40745288115218c8911623487134978db0aa2ed3d1462d4678a3a4a19e2ec9b15210e2246398a14e315550ab0db2d54d16e16a2b23145551433c5291a18e4e84392a19e2ac6d09b0752d54917c2746384ea2618e478870c928c1ec6788732c2945184d38c4a823cd351c5484692b1f628c5a8a512a534b72bc16e0ea6795e3ec658c71b617c528579b219ec2863a861a62dc930af8cb294a713d2ca5e8c510e4c8658cf11e0b625c274c512a1542b96e09e33c4c98e08a5d86d88734c1d42d0bb17c38ca709593a31c6989f19622c4c8950b72d45390204398a2d4818cb23a6786313e34c4a85f176548138b70ea3146597a1a61654e445d4510e5b8671322f418e229261768e87507b29c4494a3c85185b8bb13d2f46585f1163c8549b618c4f85e86d31c28cab07a28e2086291a3642724691225417aa38db14324c878b5a4e1568e8ea0bd31c5b8ab2640ea2ad3d13227cba89310e2346985d96e254548d9204d7023d4304a6d8a30ce2f436cc50aa2dc2de6d8da2a44f5170bb24a2f45a89f2ca1b44ca261b626844c8118aa284f48f1461ec998a916e2f44ca9a034c671d4628d70ee9785512e22c8d8408fe2ca519131362a45b94524c042514db274204578b71ae27438c4121cb9)
(k 9 26 0x2ac1d4b911623a5a8558db29ca68bf1961725cca393b11a4ac659761322d4cf127093a7a6d93a21e9b82ea661c64cd13044a3a6688796e12a64857cab8d71a6898188cf4ac4bcd91032564cd1708ba662be898d35942a4899a12f29d85946ca5621e978a919a2e4b715f14a17638d3b10355c33c870ab8ce43cdb09b1742e49905d2dd2706b85544c43852a56264638b726e13a32d0f15955c4dcd90a514329c4d8931ae40c294a90d7274b28cf2ae8b8674872ca274bc9332d431c65a7614e1269e972a28c097632c9996b2ae548d725e54ca387518e196648d913215254c998c92e628cb711a24e274b50aa1c65c857c871f69da4a0a54eca69531722645b864aea27ca789e9962345a9470b717e1545a8a29764a85a8ba1966689daaa256b2aa225e2a25a432c36d3b5ccbe9761dc4c89b0cb5fc40c5babe11c6b8978fb24c1f65d85dad25f4a59371ae4f82aade1a635c65a9e13e50c3ed7f2de71849a1e10eaba3a408114b52aa4dc66a7208d3145a8af0db32c1c8718ba2dc41))))
(br 168
(k 9 32 0x978974bc6c8bb0ba6d4208cf1121c4b2a26a29773066144ac71a762769c9793222b4205550e312f256d387519e50cc1979292a3887abe6b41c440d450309c65284496a154c485a9b217e12a5d86121e2ac811374cc3654914535c668a293a2b440c5d97211e648b2922918389372a62dc264c51921326c8b9102ae857c979474e44e53b13a204ca95347c5144e83115e29c9985d21e364679c119a314649910825b4ae9750a2ac8568594b79123249ba722dc67844c9f9b52dab2aa65ac979591029386685d9122b44e88121e2e4489791923654d10f05686c91e3341acbb08f134314cb44c6b98f1f64ec35d430a517229cb789319654c2bcd934d2f0592f253559089062a5e38a721564ed570e713f4bc9d96b2ee59cc78b725654d3309784d40c4794329617257c3121e5bc225571033643ed590ad4dc364679c626e9da4e040cb92de254498a536d8b36667c488ad17e58ca78af10e2646c83f95335c54cfb1962a67185ba4e2de628648b96842e4658db14e39c5f9274ec2bc5d8bf25e39ccf47c15a87a929e81c45589714659ca516a35c578cd0ca24c1436c45793b1c47d8b52e434c992a613627e5c98a156624cf1451722acac9231b62fc528bb22429440d4715e33464981322192558310821c57501c4655145d02ad2f27e5d90328a49c9d9535342d4678408ba1c491062c750ce2dcb788713d534528991225c8bf27632c67a3e19d27a265451ae2bc648c536414a44a7224e23e7d88fa7e2dca28558a595e2dc538bb4f42657d13f1b63f89d93e11229428a720b94ec4c8d318a28eb7ad224e23e9c94511f5bca18d348c18ccf38d1d)
(br 80
(br 192
(k 8 27 0xb717a62a2e5aa464ece30c52b23a891b2229cd6862aea674559494e4d08b2a56534c689d13933cbc90f1b251c50c918b723629ca392b2762a4409531728f82e49915633c5d8bd5742244e95a0d351c34d1b18e39c558ad99616e27c559492567d8a5ad62b2a688312b40c20513159176918ac9b62269f89ca3e18a56ca3a76928a692b12b2462ec5293f15e2ad591c650cc89671b6254364a4932624ba93b14d594da85d5532de2f6a59572864fcc1862a3e57c9b8892fa176929470c5674a494d4e51d)
(br 166
(k 0 0 0x0)
(br 208
(k 9 29 0x2a63a8a519249c5a96f15325e1c69191332247c5ed170a483a2ddb111a3626295f12349c2f59911b2ba47c53d27136254719232763645a88d62449c97ade4c818a4c9655a4c493b24e6b4c199167418a8d8b55bc518af48cce88da9260c5d86712b45c9d95f16e53c9b8b992b26e57c5a99d292938b7a5e29253cb993751c224b2a6624e14a5958547c45c33d3719224c56cbb1174cc594c70bb28c7191f24e9ea7205389a0b627a44c3097a2289191222651893a666b48f91b1c69c89532a0c2468b52a44f4718b52e63648f96f22e27a2365ed5b13d4dc4dca319d5948f8234d352445c548d715628c2d1532ae46c6393727a93a7222e2a4b791f26e54cb592b322364b70b75a51d07195b28a27a8e96f2ea2b6ce9132964cc4f56515b48c5152b26e09b99e48d5b2764cc49d3d1274ac38c99a2ec2849d3d246114979131462ca4a8a711a38d994e4a48815644e823c408c72762d4cf0bb2dc8d9232ea0c74f51f2de08a9989991b32e7185494913a448d911a5689e8b711315a2e4b791b24eba9592465149baf213918e644538d913a204bc8a59231ce29c4e825176a28b724e4dd6f02547c9991d146296a493b1494bc1d4db27a176256628259a648c4086793a1566d8629962466386d8d349c314298cf2dc33c9109399e176638e71964ec5ea6618a2ac639f60a31d43c88116e274d908709d2bc738bb16e1e4408bd29d590a9a5e28a2f44694f18e54c575371b252cb78811532dcc186989d4cd5929218e9d91f5a425ebe89b22666432d372361926c85ca3e5bc28c67a8e31c4193315f18e918919ae2b24dc2bd4711e48cd316b192938938b916a35c8119d25)
(k 9 31 0x15518e629732865dc5592710e2aa2362dc8715e4cce317a4ace292f1732de8e95f038c9f1ce33c5eab2ada726348f989172364bc9650fb31644c71825cb708731eb795b2ae52c2590311723e7186392f0d5691176cc6b48e9b612f2655d12f6641f68f8bd12a4ad53051b125584caaa0994fcab95b2d621d7d2b22be54c45d6f12755c959132b636cb18adb6a554ae91f4e41c68e8cf5e53d17d0975949184d112154468d92f2554ae99d1c5744ca84fc9949caca9203d0351b45ac754f44e51711d48c14d6916552418a438b929249c5797d29c4e48d1495544e4b532aba86793a0c70c72dc719532ba9e9751175544688931a5245552332a5e48d83493a56854c938d319e4ad5915347413a958bb19d2f4738cb2dc2643a9b20ab10eac8ce44c5bd1b0b72368f86992f09f3642dd391565e4439132569188f8cf14e2443c89f1122d4314bd13a5482a63495d0ea31c53a7a2645a91b36d250d31c62726595721e2445a95317a23c63c4994312e57493923356674b995b1b663871a3e2e4b289c89789111d5f4ae863aa61ceac95722614e87a7a2729195562418e9e8e30b26c98d11d5e4a5))))
(k 8 33 0x25447c890a5abe1346793b0ea152da899159274165892569285e55d2e4b28d31791c60995251d1652746c95f13e39c12d25071a969189296533c4f4255234cc6c4569755b45ac6554357415d5bcc59b523ec489eada2d4999954bc2aa9ea2e13a2f46785e98eac92223e14a6c96e04d5d58914a6d47197915a44c912b2664b799d1332a60e45645d1b6325252362ea3ed2b16e2eab697d12f266918489333621245b91b2466756515945c23e9e8b933a234ab841125524a78a916e35c24a3a24aa38aca6e4eda118a07949425452d795346116d0995946d97913e234ca8a52aa48c8e8e21b22362ac5cad638c9f9330819264d9591b6274c081906d9222784f45ad172f2274912b25554316e13aa683d11d2ec668c55a4a2939))))))
(br 101
(br 113
(br 139
(k 9 28 0x5692e5546c8a72864cc4f91b14222c25c8d99234c2ac870a913e6284c98e262484ac96a18a21c6486114e2d45685b2564f44187b12e5da8619cba9592ca4c4ae9392463649e8a79212b20f25a8ad31c102a1976236b389fad6286bd855a6655c25d2b09527c678d31525b86485493e4749c8630aa24c5b92915650cbf13b0b61024c47913732e50d4f1330f2228a199226e4384389b96e95813cd334a4ccb793163c50c206d2a7a9f894869b1e2f650c5727617615da50d3684054b70b74741148337631a6488ea6e0c24397e13734c4c87710e132a789711e8989f8c716a1e4ad89530e5ec508912de4ec818d326e46d0b29450c2062455716a5b463a824dc9d96f2d64fc98854916474909331761522dd3918b2765ac998bb16ea68c547c42c9e8ab2e665c9d89888b5ec62889a525648e832656a16909230a956c2b45f8a90c540d370c514a5d85bcbdaae5b86295716e2ed33055a7231c5f8b71326988985f98e17e6993f1762ee34d0313147c42c4b96e09b5ec69a6613e0fd3b02d45d9429c92930234cb88ab15262ad6063a6ea78bf46c55ca792934a65ca08c527246c5f97b10b17e699334ac1c4554c913e4dc859210bb2842944908953427c9995a12a4c8c50a52d41024b9390c51c43087b0d312c12ca91325ba863485fc314558430b5485572364ac5385b97516a4749892b236528ab91b5bc50c8d93616eb984fd0b18a89859d1b2869b842c434ec972f64e49981c49722cc3)
(k 9 32 0x46c0fe34a46a798e25d4315e194a494d1564c4a08cf2b654433d2b13124a819634fc4aca69252442b22dcb684f152534a08ab0ee2bc4a93120652d3f26c29e2fcbf94936665ca1a369d85f92330c2465f8a5a6227ca094919e4aca697b2a258c5d8a31a62bc81ace21c514959212aa564a68a698e41427d230c54944956b1674a469a26262a18ce919552724c4a094d4fc4f8a53262866385b29622c519492c62da6250313f4ec579130cf314bd891aa221d570cf226998ac85499e2dca71432fa48caa8911525045185853f20a9590329246c6992542c2c25445d97316e9f92918e414a59552864e49d9a1282216909312664753d0b70cb9055bca195109513127c5297e0c25785fada2b26282449f2a415e184b728a5b4458c319290a4628c9e94b12e27e53d4d0b733c2462c9294ac4845f8d314627c59caf2b256cbd85ba964ac9e9292668e85484fa9a19e5f869a4619e2d49b0bf15a6184c98a24664a262da4ac5b8c52f6558a892b25244c9e85b98a13d4fccf063a52bf94329a46c2b54924a14a51a1614a2a45f885a76292ac93315e539034dc25c6784ec3492e19e9b8c92665484b04723c2f8528aa1fc1fd2318a2ec2a409515d2327c25d3b14a578578ad1262fc528a11251fc8709f246a180daa896b2bc6489b94a15aa186299e46cc30c50692865744991b1425a4908750da17c2a8a526630c5a95118a4ec570af28cdb0a91b2244628b518648c52a160bb50c918c51b62fc5798e0c92a43284089f2b44a8a10ea31450cbb0db2d412e5495e1162b457a6e13e2d4930c531c6706185690e2845289f8b64b88594d15a4dcb796b31c21c0f4a557430c2b09712a5f82f8bf2d421c21c9719c20d3905a8951a45f82f92e54854a660c325cb5a961572de3f94b10e36caf04c9b61ec498c32a221c55caaa722fc8291d0a952c2955d48c2bc25882b3648cbb2dd1f))
(br 99
(br 133
(k 9 31 0x17a2643584d90221e498db25e2ca2f4a490f11e5543894127650c3cac21365b85aa5214226cd90a12cc2245a8908ee528a54f4a49432b25d4c2849082534295611b60ea409230ee0aac0855a525c4365410a526c288528e21425b86c8caae81e48722e17c8791f0625c4264b51ae4843898a27a096b082d0bd0872dc9187b0ea17c328629664c8d08d22442f462a82055284478790e24488110522623cba91b24647c4892f1421c4a094a1366d8b08bd1612846292529c6045293d10226d211842645a84c8ca16a36862a7a242538509612f4284c08baa822649094a1e8a6840b5a2f45295a25e4a4499212ae4fc5845352127a1425288f44c44c268b530a57ca093b13d65d631593ec8794905e8b724c2c65088910250448a7a29c52a3e25243ca308946c2dc7105aab2928358d92b444c9b09f1132f44d8d71025646d85f18a29c10c8f92f0f65ba8616a31417cb72cc970a198a18a47c972766842b89f94357c15cb70a123e6044f95561c2dd1b1214cc2d54112148ca489f9613ec585252ec16f47c9b95a6148b8511f6594ac8db0ae1b4308a50ea1432dd3d0d611226c4f94d0fe21c3c97624c4bc56946132538b30499325583892164450571141314cd)
(k 9 31 0xaf087156584a529e554569b214aac8558ea2f435c9f2da26c62a261434a4669752425b4ac91d1714e4a093325e56d230c555c48d5f11327a9f9490c5226988898ab13e56c8e889a461a69987114613c528b517e4ec930992261b229a4dd2918a18a4a51723a48447494b0218a918448c544cd312e3350f05291d2424c4d298912e2bc668ad17a5b4af89b0f68782944f8b515a2f4b291d12e3343d8c543d4329c35c34cc549444ca18390ca3342a897122204518b321e13e568a747c56c2255d2668d84f5292ca24ca194d0c52aca793323e4fc7f11f0990692ac3b88f102898910b54942393d13e18c5f8a314a226388a715e35c668919362523150f36c1b2878b515a4dc9291f2dc2045694126209e4883344489147c7103fa26508448c256c2dc4b11f67cbb856a9e4ec17e5a92615a204631430e212c75093294438448cd26ce713115b27a1068f83fac6a184d92123e5dd1b11b2be258918a513e28d3308115a4f4cd1332362f8b892322443857ca54ec285251ae246629132ec176a195d16e4e44b84a5430fe56ce70b717666899ab2286bb8911462528982ec7f4f42dc6b0a10fe2cc5a89115e3348f8ea11f1b2af8910d61d45e8a52b25dc738bb21c3653b05e94d24a4e53b34c1764f89129c57c918aca86b68448d9122294ab07f2661c44886b0ea5b4449732c64fca192912e2946b8a32264ec878448c66d864444a7246c289552924f4c091d087504a189197a49436d61091a822e850a421b68783895e246484418579121e55906909da724396a1562dccd314fb))
(br 141
(k 9 30 0x166a78fe42cb98d324610e166a78d92e64cd372c617c48c698832caaf84b98626cb712218c23c97a2e14147d432b610b47d2513722c26e5050b24645c97a7e0d34dc629712fa57ca19411761fca691d2463ec92a065242b45393722e988448c5083156a793f2c25cc4b9b604736c489411364fc5d8d92de56c6993311f2dd2b2260a61524a45394917a4ed1f2b64dc558649b248c4d86da5e24c5d8d322e5f84984c94d16a6d8ad0fb29e3349883ba565b825cc517c1b64b8a922447d6d0936244bca72b62be6c8a528629e69862a761a691853a2e0c5514509913022a4518db2422aa9488f99a85845ca4a6e4d8858d91f634ca292227636c8b97e8785485b45a9522f464a621292a5130a330ca48818a94941dc4b8aa152318649131b662844cc515a28c4790e1864c4a71361268b8bca6e10e0ba9b92f42c42c598319161364988717625cb710315220440ca326630c9b89316e44c314858ad1325246d8b743d1f33c1214a45d99327658d5f0ea154b28772e62e6988b293350c30c5297e17608129a43c47ab630c558a54c49b0204a54c4438c32ae2447109713623c4c8a11f65b815a98a861764d88724c4cca197f2de59448525022d5f3ed29276cb891a92126136548a517a2844887717e8984c4935b49b81fcbf12225c508c91521845286b0bf29c3285b9264fc3a8549122424a49f8cd09e25c5d8ad50d1f1312da26e1165195b10e15ac29912da10289abe2525e57d1134941fcbe9860ad4c4932921ac4cd1f33ce7)
(br 85
(k 8 32 0x8b8b710229c4990b35c35c669590be132628a10932a4258a509948c1428596e242244918cd23c3145094e1322486ba721529289b96a11327a6c94f282524a895b29a12c5b95e6986b88116a4e4989372f616c548c914a19cb58b316e52cad88327648c99aae16e42ccf10b2045492e2946497b27656ca59732c64c4b58350922b45b8932724943192326620d3f0a918a6d85988f13e2844dc8991d2923593910b3344fd2326221c6d8c514e3f848cd321620c3b87f1b6518bf15115f33cb685529e26c8b8b309636c8e94924a18c9d97b27e294ad8b714e7384bcaf16e1aec08a50c616a2bd290d74fc35d6309496f4cc929ce2b2204529630aa18c519b216e4cc9d94e7d862862a3a26e1b2674b596519e3349c93123c548d3226132628a145c475510db524595231f619e2a4998c512f42c4389b26e48c69a4a02899e348a72463345289b1a621c9ba5622e4fc678b51325344887f26e2945f8872bd03)
(br 71
(br 183
(k 8 29 0x266244618b52862e8db166324528b723e33d1317621c6d8a528226e929490c622e6194323e2cc4f85d96e24c204ac89334d0b02ed1335d7310b56c34d2314e26630c5b8872e61dca789b2b645c919ce22e34ca18931b22dc9f93325e48c6b91f52c25c5d8db2fc296226629b6166738b51130e752d310d745c4f52129219a55c4b8b747c5cc99ab626647cb58cd48c47c2792318aa189112918a6987394e1661ae5b9b21861ae5ba6e1334a48b92129285a1e0e71ae948b70fe284648a50db47c30d5b07f48c598629a62265d8d914e33c8b12f1ae36c8f8a92b629c5d8c51922dcaf0891b606d8332bc878bd4f415d4f24619c4ba3e226498578ee23e30d0b08b21e4f84f97621e30c6d8b716547ca70bd16623e619231949f85e8cd0be224488909762bc44cdb0ca30cd707f39cfb)
(k 9 30 0x13340c6d8c92b2294498c324615235d0b0bb3ecaa88193e19e9085daa210333ca710b10b2ec9096e1a155c818832622066b8988834ccc3899a96206ad857d312b2224be95730e52c4baca27e91a2e22e44c5d97e2667389285da2648c8b0d72460be5b89b226204498a52fe25ec39672ee69897923262534a58b89310fe244538d34cc244992a28789989ca46a0852d4d1764bc3499d0e2165674c52ba18441473a725049e93119a0bf1362e8d7145194408b2b02266a085ba9a0ba5783099a2829c85d9f629423ece92f0ca5749e93929a1448914e2d4a915d29a6c81c4650710cac886291216a3f84495e21e4d8879a6165136c8a820e252c57a7a4c8b48a7a629280ba44a422a4bd4a4284819870512f4458972ae6b8a516628c2dc598af43d3d12f3244a54f19a21c40c9f08b252618286949aea5821694a7a53ca09392866d8bf1031862d44399e0d752ca18cd0bb42c6d8b548442c668bd13e2fca58872062bc4d9a610b35c40d2f49456443c30a5ea485e8549b605d12c5796e14e24c338972722165b94a17a2cc550993341ae9489f1b61ae9090e25235cc30bd194fb03d89f126978bb035aae8785db0e1768b84d99e27e8585e8af1b66ba26b084cca912e1865185e9ae18ca590307519230caf09f2d68787d86194e5b88708194ea785a8bd19a29455054a3e324b99312c24844394f12a27c5f85f94a43c3a8d71423883d8bf21e1f65b90334c34c6b89f22e2fc5b9b21a63b88b90f1862dc9b0a910327a8b86ba1e47c5788710f2dc48d21103564a08c931425c4591f33c504b095b2d621ca887f2f627c9e8b72924945985494f55c2a4d70974a440d2309f28c45ca19234bc2cccf1292e25640ad0529251445d4325e35d0f0a90d743cd31291a6898818d712943c619131a65453342d37))
(br 148
(br 43
(k 8 26 0x14e1ec26ca52244c84c99a132229411211ac2bc7f05d3144843105e8ba1683086a1122685507914e30c918db1661fc24c61176334650518d3194909510fe3141484d0aa164d9042c4117e0825e8db504ce9251761e4690b0976264498cf1123643f94d24a1743290210226c6691f1b62bc6b8cf24a5343f8c522e9885785290210448ccd26236c338c51123a84988119a1d45104c97a7384c4e71f621e578a70a333c52d1f10f45c5d867a162629285b8cf18626c3a8e714a264971511129c96a21e2bc2a8970af294498790a5174678578a52dc294811761b65f82ccc5194738e228222c4d88597606b2dcd70b739c146329660cf1c4af0bf33414cb091215e0ba5b89f0b71064c8820d2334510711261ac3d8693143144984d9021a44588305d1e41e92519a295310259ae146a08691ce43cbd0812d4a9)
(br 36
(k 8 24 0xbe8fb2ecfb2165b8e71b6a18650ea0e2b29a10c22245a4bd0528c217656ad62645ac4154b2ca176ce8c297a2d63f86bb26634be92f23a09e2ec739855155116f1ae36c8b90b14a28ca1aae17a112b798a0a54c4449792d42625699a262ae85d84d91230c5688ba862dc5a8309321126782e98a25e56c3590f42c22cd904b2421846508b15a4842685517a2d4668510ca4385bc334b71745e84519e4c47d85e9761542882e98a364328fe13e2643f8c517a3a830ca519e2dc308e217d484c28c3106176aa8cd082574b285111721e5285d8e21025a8c51323c8184990532d4529b6b086785e93135c5f8e732250c628db4941c4ad838aa21fca28cd16a16a28a7207d8af36473ade47c518b7a165745d8568e20fb3647387119a2954b2722f541)
(k 9 32 0x12e0d2175611055047107112ca91b219c2c8174ad1e424c310a212659842ccf2ec33cbf04b1d453820a56926144e716b2f40bd2642a87517e498c20ad2642085121c314188a717e2643488717a4484f8720c528244c2c26299e624af89b0f66b8bf1ce21c5387536c5ac12e28cc51c4738389b60e45f8ad0fe0c4289860712fa57482ae29182cc5e8c250c8e8d317e4e45d8890fe4942e83124628cb88ad18ac086299a01ac5d224208a30fe1844d97a48c388c51b63346ca4216128a9096a1461ae2b43a8c5186474d9185164338a72422fc308bd1761fc18ace9851322fc5391223a5a8898ad64466aa20d75844f92329636c584bf03483d5048785914e0b4b706bac2d0835d6116e674b485da9a504aeb022c2438990b53641325a98617e2a46b8350d23c8b08b71342a4c0a0a0cf0bb39c5b85b9b60f41785d97e0d23585b8db05e27c3590f1252fc2d8be54835a0a19e2d44518620d310b55441ce5a8ea152668448aa0e22ec1c435294294348d733a27c4d8bf19a1c461a420831e45f91329a24c2262dc91861a1e2a2738fe20c50c5b14a5f48b8bf33439c8b0e749439c9e90b5746781e88b21e7d80f4bb19c22d4b1412a242cae94b28c1a47101fcd715739c53941246af86b05650c5050b22e19c5d85853324c4185396e09626cce9321ae458fb2a42dc54843cb715242d4d14e5a95a408af)))
(br 155
(k 9 29 0x28a548ba0e2568b5a820ba5a8b30a68ba5051f17e29c5ad8109119eac84fa4216b264174892f41749e9ce0972f45a8e71861d4a68ad19a2a43910f26640c5f9492824acae91f54427c27cc315a2d49086b97a2fc739250d7365230b309948c61030cd744c4bcfb33c9f88910e30cac99d28a484ab9ce24247ca713349443c5388b12e4bca58cf2dc33c9795f4ac25d1704cc7f6b4a0a462b25049790f24644c8ba8607f47ca686b2c24bc4c92b2265648b9430a74f50308799e2dcaf8c629a19e8b98328257c9294324639c819360e747d1d05a99e29c750bf34c26452881abe45c6989b13d2dca085b9ae474d909727a334928ad1421a12b45b9522a25a85692216e19a6b9330b22444b89f99e2668b8b51b2a08aa95d27a294358751522245194d14e69840d2516e45cb696f1a643c9f913112574a88cd20ac0a16408a886b98a50453a722bc152898408c916627a8993b07f39d1f14e0babe88f93b23a29c9991743c1fc6307f56435c6195f3064945bd132064d8b5a860e218ca510f2dc25e879a620652c8997d192294b093329e614ac93b28618c4ecd33ec23a449392d650c7393b22e44c6b8b70ea9186b91718655cb791327625c2251f1031ae9e864a1e1ae43d6b1132a2ac8878a313b44ccf10f27a5b98a0d72bca189b18647c6150f22e29c4082e96e2fc3ecb509b3242bc8994a25e0f25f86196a2cc45ca540cd905097a2cc494b70a90da538b519a206a08368b529a30c4d85316650c3f92525c4955714d07f4ad812921a6898ab8d710e40d230a196ea8840c9708927d1f14124a51825d6f1ae21ccf04fac230ca1955266534bc838ae22baa894930247d0f42c57)
(k 9 34 0x2ec4f867a5e5685d8991264ec2695234c7d87d85da7a2969293f1b25b91d036889206508aa121262679362426d86799216e5a89594a27e2d4c31311134fcbf09f0b716c4cd0306b96e698870da0bb42c9713d3645f84ccd733c618b510322c0ea699431aeae89ea3a8b85686b88b0cf2a4a18d32b236c4b85496e1353d0d71465089994a19ea893b12b22e4bc859922766c826ccf1b25f8618ad3ec4ccb506110b4f42b4cf1b23245aa420934cd1d43c5841ae3898a244ac8950599ae42cac89b24a6c8224cf2d45c52316145c314db06796a908999ce2a25f87397618a35c5389117e4945993e09726426c5391316a4945f9031f643c3495913230c891525e8b090322e48473a821613246989f0aa19429ca112a21c909031b639ca590324a9e91d25e48c5b8950da1543589f1a624c908692fc4945f96a19e4cc22cd7134324910b530c175410bc96a30c6787219244ca693b23a48c2f92525e39c5b89126235c4392118615436895132308678679864c4918d71364f48191d1a627c99aa257417e8785850b45ca092123a39c919132942dc528c30b540c2d4bf14e16e9e8619ae1aea08fb3644c49092312124627d0b27653443850a4a34c5f827d1740c28481a5602d8d90ee5ec9f9032945a94d2668b88b93327c7d92544c1ac5099e0cf2a4739ae5d902a291f))))))))
(br 91
(br 125
(br 115
(k 8 28 0x5345c92f24a938a199a35ca989315e28c9d14313e2a4ba8d7072494648830a928d330931fc278c31334744a5231294e45e8408d724e4741f92520a25e5594d0714a42544e99230c1e4bd27212e2348e92327228c4597f1864949498e2522ac928bd20cbb15528627424ea788b15e1ac2e9392624bd3d1331fc2ad1d11d51ca284155c2ec4f4929212529994e3324c8971fc4689f16628c5a9730ee494a785712a18e3349d1520fe408a09762de978a714207f31ca512f2e42e4bd47c31c2740e44aa4e2f89191e1ac5e89314629c5793624e4f429c8b1ae334278a91274e458c7708b52ca78af25e2f453d5706919a28c5c8af1562cca185325253c6b8bd4cd370c70c347c2a8412e62f42f8c90a33345c84f0d613a478668ad24c334a72522e623c9b1274bd1b)
(br 143
(k 9 29 0x2649d16a1024184116f045a36668ee05d92aa997524a4e4530a74a40f24e96609d2bc5a88113e51c9c87f0c92ec5391b23c13a2885aade9b8a092b106a78b78938bb29643c2a86d0b66189715e104ad1411415343cb0a24a46c3b89516a2ec3c89ea426288d8ce07f0766195f28e46c9c94f0ee21c26282a460f61286b26620c53c5a8a219c5183f83124659890941236628205412ecc70792464bc828a314e1ec4988714a50805e484c71fc9797213a54ca9057ade62c53d532524945a8a31062cc51cc50c7284274a39390fe6183ba162a25342cc9d1423153d059ade5c89e94e0af5bc94a5618a2e43c8ce282204a914d4bcdb13a3f97220c5696913e1029295d061484b898e25c498308ce4cc504c513114a534a3a7212e5a8389310a22049994612ea58618b511a126568c52bc16c5a92113a25c408a32542724f4408b914a25c9390b24223cbb94755ca11051274cc9c8a332449ca9139093a82a69762524152b0c72425dc4e56725214659898a568d9c60308511e4b49232ec498af2821766485d9421b4a88c51322e4bd)
(k 9 32 0x13918e554a294b12e28c8d9252fe57ca193111b43c2424c49295f30c6393926e2a53d13e4bc2626193718e2a45ca8e26e54487921262c08639271564bcb28b9236b9831c49d4f1062555709521624c9b8fe16c978c913e2a44d8b921e998998a312f10f25e958a328e48c9c91d1564992508349c55c6289d22cd711d25646c9788730269830cae97126251c4ea1e34c8d85b07e17c479392be4949b87f08218430d2713e538498a928654cbb84b2c652ca388f13621c5c9812e611e6389714634cbf94f38c414a284154729a63c519234e490891a4a4c451d3d25629e604558b50c64aca38a913628c3d89c9a623d3711d18a9c8d31022e48ea4e534b99812624945588f2424ac548a336c2a4639920c098ea3abe24e23ca709c8fe314d710b146498a293d28624e0fe6ba9a46c558631924945193a1594ac9e89315f4748d88d94e87862905125534909270c54e49f0db0a734c35c9d2622942953d20a3252f2842e42a54f0b55944b8b29863149c89b1c6948628348c52424145294225e9195104f12717c4798f29a126908668fe6b8e313d29a4845291d31c48d810a1aca8584d8c54a434ca192746c35c9789b494bb0c527a4ac9891b29e04b2ca4c4790821422788b156544a085116a2625486107925c4bc8714627c23c9b2ec1ac6d049c8d2ec9799218e34c99129294314959311525c88d8bb0d32e44d926126315570d317231d0f09298a0e49094b10b1845a8a91a64f44bd570d315c98a6e0989ae3c94e5e847849c8f4ccaa8310ad0ad172a689b106948aba462528e8a792f4e44c5251251266484bca92524945e8a515a15ca689993a24e249512d25d85488213a1a438a421762ac648c72b248c6994206b284638aa9926289092912a29a6989b13d23c928b90db2a6a7893106314548bb38caf)))
(br 115
(k 9 32 0x24e23e5d94b1ae43c528af19a0f65ec27eb589e9364cc598a0af6a18a69ae09947d2509b2ecb38365271722cc4f57b1369b831c5d95914a52c2d86727eb58ee24e5f98607211f2b4c326e1869e8b321e26d5303c8bf47c5789b2969c88f8b308124c4790f4bc1862ed1f28c45813a1745da8211623a7a106a782989d0e41322551f104598664be97f2ce4bd4d11e53cc59730c620c599632b25147713d26c1ae3da1e4cc3c89715e4745a8c75bc5c9253165f40bd2928a54c9f89ea1e58c2085312726c988460b947cbf12918e9c9b61162cc4f08d1322e44790f1465e84cd4b14336c9f96709d2fca9899ad61b6a792f11628d571710a59269497525e26e9996b0a126424c7f12936c4944192f2ec23d390b32f42e29c94f06da7253caea824946c8bb17a2844e5311314bc8ea3e9182ec274c308613c51a86284989452c64bc498519664e4ab93711626ca70c593914213cab87b18e9997f0fe4dc5f8b32ac14e24aa19214a424c5c42b54729d790a71dcc893913768416a949413224e92713715a11a308a597e6242d4a7099294939b21b2b283b89b8ad29d3305a98631c508c919a25c20c6197617e50c9d0c336430c20c7724c3355325e12630ca1a6625e36c498d95cc20cbd08b12f1dca347d1b)
(br 113
(br 143
(k 9 27 0x478af15212e2565785d53d286938d25746ec4ac692ec19e349b61551a4790af13d19e3495d3124748b8a16441b634a722ae49c3b97b2c6b9834a4611e8281a4678db0f6ab84ba9a274478a90974ac274568c52bc534bb21c30c578909769284b94d46c236938c32f65f843946069324628c315e15e5085da862362bd571750c94849e8c525c4148b97e28c950a309530c21cbb16a284988d918e528b91749890530a6c4c89a118a294c08414ad534534c91552645c8908a6ad248c959911c45349514d5e44840f5295444c482aea0694c4a924e11a4c4a8aba07a21c4a9055945451d06daa245d396740c241841a724149389092927a4c45092725c4c4928232d64744a8871424e52311b2424f4bd92707616c2850b4dc30c9c85b1b649d5118314355c4393d1466c89489724254ccc93d23a45c9b9693142b4bb0b914330c42cbd8b617c4a52305b12cc586c90e10e50890a4e26e13e4bad23d88d89b93d272544289953060ec2dac612cc594f23a49c6d8872465f89f96b2de45c595430af4e4998949214f44850b2a649c4151b23a9584e8a51321326d8951272fc30821d572a42953910b4dc6284e9923223645289d16a4e45d8bf0b52049884a992618958a92bc1c4a682d93230cae9720db5742653f26645c5d93148d411fc1b221d852f6574aa8a0965104554ceb224744a44dca9494474504a91b2554a509711b2a45d88ba72504648d929a52d31061a4a2d44a91d31424a41421d65186274712aa474a68d924226264b120c350430d2929a4747055524a28c1c52150c3646d94b2bc594ae9251522824b843946186a58d90871b652c3c8612ba6791d2644a4152928af4c4618b50da2546c91d24255579071192674bc87b54571)
(k 9 31 0x16714f49c9f84397e18c3650525229e4fc9398e105474414c726223ca112736ca18c508731c5488311e2fd1b2f616ca88db1562ec9494109ca6e2fd310bb27e9289295e26e3d85791b34ca58ae89b899322ab9432422bd2713f1432ae93aca1b22bc5d8b32622842d94b28634d2b48c34ca68c70db4e45d92524e2a4ac94314652d3305c9052ee18c5692328612c9c94d0d69f89915628c438ac9362bc931a505f92621c5093713747451b2e29ea38a5a4e6249299e4f41a45689517e12a2fc9d0951542fcb512707f2d4ae897314132348989424f4d305f8c534a5ec3b941272958959a649ca687b11e43821cc513a9b8b19312ba5942f98b24e16c9e90531c49ca697607131e4dc989a649c4f4438a71522d45d89e5cc4785f27e2fca505f87125cb78690c22369c8c70d64cc2d97326e2ec9e97b24e6185f9732d65f4504bda7a14aa78b0ad215a9189907f1272fd2b0bf46c4cc95a0a0d64ad370478d25582ed3d236439b209e0d20c750ca691e3244186704f4fc9b89f19e16a8d94227427a2754325c565710bb1dc5589526d1708289f1464ac5653f0d91fd3713751c415430710fe928a1a4224c514aa90526e8b8494d923c29eb08a1a425085099e0a2aae958772965349faca12e26c528692ba52c619ab12631c5193724a34c30d294f50b))
(br 109
(k 9 25 0x11ea99452562e4b58631a623e419631664bcb086b94226c16630d572fc13ad88991a4aa86389753c4bca78b323e474265290ba1a4ce98a11e2e43b89b2aa53c988d30c628caf12b05d4f49897b13d60cb18630ee2cc698bf1fc1914a4598af256262aa9852b25f4a892f55c908a128a4752303909ea3e614b899725e674b994516626c9d0c733c9484f13234c958c54cc31409949d6520a534a128e28e929290830bb2d41784129643c4e4bf08722c254c50c326430c5f8672e42d48793313a29c5c92b2a42eca10bb33420c3b8bb31c9781854f2cc30c2547728d1f069147494629312ae18e8f8a333d1b0d384955933c23cb332a264aa8670a135cc884c8a2256828aca9a246a896f286ab97112b6049494111b11b29a5d4c18b324e4848295d28e4bd4f08b32e28d4b1571464852b12b43c46c91b36286338a7927494274638a32ca52c3d94228652c35d9b30a284338c725e9ea3e2b2584c09431325c4a68a6a521062e46794b504a912b26d0b)
(br 87
(k 5 18 0x14d1a61569589313a1eca58b911648d172ae30c5189c93621e8f843cd34dc63925)
(k 9 32 0x8705292b36423d1b12b1a4364bd09e9b2988a911b1dcd3172274668c50631664d8284cf28c29a6753705eb3a29466ac26044bc66aba17a568698b331c19d4bc66a6e5654f0a326c2f57512b2368286caaa20c58469860487284ce92b13e0ee978712e29284ac479b26048ba42181494979412aa31cbb0a506933d3d09b9a65394342c13721cc299124a58c5a859aa68588f08719a41841a2e0a1242a78d92a645d3d26217421c8d946ab89594f12b4bc8b94348c364364d32fc21e22ea782b90b14546c558774ac6c9a617c9f8b31362ec50cc72ae498a18a510e2745c89b15648c2ad571310bf34ca694324651cb392723a5051b14331c5daca23610e2cc5d8970ce45c5c48311685a3e10f23c3b92b16546cb38bf24a2e4c32721162861ec9187aa58a18c229c5186905d3642784c99a2a4a785689d2cca6a1e25620c4a48b07b48d2704f23c4f46693617b47c6c9761662966c92124e21e8f87f14648caba661464f43d93111e9782052b1722566c9a621e52c30d2b25e1ec4d8879a69b84e96111e15c5c9372962642969e8bb34ca69571665086c8cf18a274c088b25647c48d0f2ae3b8b292b2ac142558c34e4256558559a61e42ad2313615c2a4b926e47c234b32f4928a7894921266152a287b186ab85497a23c418ab2ce504ae9470484bd22cb395128e28499a9621e53517059aae978a698f2ec484d92460a10ee23d5725e54c918d949c55c0c22a4b5966b097113630c8b92315750c3654119a4bd3710526e4bc4bcbb29a252669276745348287728e5d4b38a12aa485810930aba42544b598f2f662c50a7a19c6189f22e2cc55d4f13d1dc27a93aea2529592312924229c6c8878c262c4a95313d4acae8cd33648c9b87f50c48cbb25e8f8a582e52b4bc668950ee5942f53d34c484484bd0252426445087f364a18a92662ec918a790e1669782acbb6742ed7114326ec089089e9420ba6c87134d2542cd7))))))
(br 81
(br 151
(k 9 28 0x1664cac6678ab26e57c66c8d9a617a2e89894a3242e4810d312620464942102ac87f0d70b95cc648bd2a41ec6b9470ee55c6386b93e4ac8d8ab2fc51c49976245130364ab9ae21c578b917a27218a449561029d8c944c35c9f0d71dc35cbf1664842bd1f14c0b66ba8612535ca892b2865645e8af20a52c909412924cd23089a523346b8af2ae52433d1b0af1d43f94b0c92cc57c679b62924e94304f56124ca893b1922342e88713e1dc5e99d131524908af314918b39434cd0f13d13127a274569435746697b266544908bb2724948f8bd29c0a72451f0be21c33ca117250c528638a113e25cdb02f9b6498599b214e44cbd0971dc244b595a858929132522ac4f8d9176504988932864e43b8a723e2fc6d8a51392bcb505793d26687a3a16a2cc578630b323c1024397631446cbd0bd2444b94311f2e49186793e2c25f8a51564dd0304e4adac62445c83da3e2bc4e8a8a52494a18a198e13a9d89ca668984f4408911424ec9b8b92728998309eaa299899a8629ca3a061668e92115b16a3350f10352c5cc1668f9391c44750336c1b62fc668d747c284c713a5f4559252624a4319762e665c4dcbf0bb50c92a462ba294a698914224457c8715f66c4993b23a8d89889886514a4cc4a89917a9e8870875045c489122549ce0b936c23c314b91522ec2ec631a66b8558b925c2bc9115a2ae5286b93e2e664894a761b6599030ad15e6c85797a2522924ecd31423645e8b32062ec6490e10e4e4528a7152204818971765a894a3e29a8d82e4cd17636c558233522a48f93d1222945989490e2f49d8598d7364234af16a1722ec7f04ea7a2e4c939cfb)
(br 141
(k 9 27 0xc51b21fc548ab1c61922a4858549132f49899e2ec66844ccf40c28e7183248705310e8586698a44c21c599c6678c312a1fc33c6197e206a1a3e15f31ca52460cf314c48c32861dc2062e51f2fc47ca70c742c9187f15634c930c28c38a65cc388cf29611e818b947c224a10c51dc0a69d8c72824196104e23e52ce315f2545588f8fe23e5c48187f1c6584a1ace2cc29c6693928234ca58ab4ac4ac9736c0b2986a385ea46638a916638c3f8ab1267d8575312c2614be96d24228434c94a9a4143b95514d27651c448952c26d9230cf4ac5753708f2622454912126220c4794913629c5f9552ce2cc9b92b33a2543b92e18a8e9430c32624ac548b312b34cfb06799a23c7d8db4cc36c94a168788912a634a49791654c450c930c34a51f24a3ecab9370bf2da4a4a70a114a20c4894114e5248f05051f50c751430714a45508f9764e852c8e91a6c85f8a1a524d86c8c628e5342f5292ae2625c854a6e25250d1f09d14347d410bb11230c5109b284468871fc4e533129136234bc91d24a284cf09899e51ca492326650c8ea1e09149464539292534c089c9523424084ec810b551d2908d0bb2a4528bf15a9888f8cf28621c5f89891a1c85f8cf5041c45093a29619c52d4311e5043b9b208b33c618b926612e63892aa61dc4e8469b214e4a54317636c6304e937112c09390c9186a984d94221c4949c8a264430c5d8c90a221ca4ae230a20ca494326e26c264771b218c4595513aa089293740c30cdb1fd5f14d03f8a993621c28abe5fcb997655c2ec8d31e43c678931252fc252a1a96474ba8948a1a9a624a08cf0ee3ec9892e29a5056d484e7)
(br 146
(k 9 31 0x8595f4dca39f63249991308930c2b45b2e616630c8f0c72ec1b25089b157604b993128e2eccf0fb4e45ec679132721f6998478fe19eab9232522ac5c97a0cf42ca710b17d2a691a920ab57c26e639332ae4f87da262ed3b085a6e2ac4c8d71dc2b2325392bc1026b9232169584f84d95e718ab93b2a433c718d70d755cbf0ee2b4c317e4ac508b512e2e430d5327a29c57d1d17a5646488d1522bc57cab31250c9d8b319e2ec858e340c186ab92315e28e7d86b94331c5592927638cdb0c31372fc648bd03f9867d93b2a62844c4509b633c6385c88738c13e264d70812e5430a91ae33c989221f638c6d88715250c44cd7102468c294348419e4b85e95240cb49851b65249e89eb22192a18c097228690a168f854c98861a866c9132722fc5c881a7a2ac5c52909f31c1b28191318e4e8db1394ec4a48d09733c2e46794b4cc52c52c8d47c266a189b2722f44e88d18e2ac4393b13e5645f8cf2ec6bc8f8bb48ce7)
(br 161
(k 8 25 0x9b82fe949ce2fe989231295ec48c6ba966bc35c39d6357c39d3308927a4cc9d84f98e698bb44c48c949391524f439cbb2964cc6287f17f1474a49e92135c18e91aae24cfb13729c51c919b61ae2fd031290db27cb09231b25cc40d3d1262fd1d12138c24c55d2342c48d2b0639b6474a597716a2f4598bb0db4cc9c9212564a45f842c9f04736c639c614a3249b9391664cc958a72be1ed630bf0c721652a7614e61850a4609f4a4a69866b95d172244c293d142484bd95307b48c5986b1762f4648a527642d1304e98e18ea093d1332349487f13336c30c46a962a42b41fd3d2e64dc898bf12e4ec618b318e5c86baa673a3e131266618a998e18652c9889b39c30d2304b9869586ba6e2a435cb317e19a2a4d30c31ce574a712b42d0f)
(k 9 33 0x524cf0948ae98a8995f1135c4d726e2f49d862b42604aaa46132a894923a2cc30c284c719a2a51f11f1426d8112a8a3e24c648c71443ed2b0c51924ecbf05451f3ecbb11f29c24ca399e18e26e948578b515a2e25489547c2a4a50a52fc47d2b14e7186d8bb18635c5f85119e26ea98a7147474b08ab40d390c343c35caf90223e858ab93b11f51c558bd18e57ccd90f2169086b90f05caa220464a3e2ac6d9652b2266d086d8fb47455d6111f4ec47c898c31ae26ccd95917e34c9d90b21e14440a8e2269584dc6c93b2ae38a5210f69d214f4362388534aea3e40c7d91d332644a493d342594498bb1b531ca989b0448b50f2288bd27a26d294e40ca948ab172548812427387384e4e714d4dd1f2d613747d571a633c4e5031374ac4e84e4a9136718a89292045c840a7a246a389bac2252858718d74846c949504224858cf18e25ca397b29248862833d4726e31c8797b1392f69995713911a63c508752ca7189d1b226e6286790f18e59c9b97b18a9d92344c314db14d21e624288a914e2ec719f622639c5c90f13a3145393b18e36c288bf57c4dc2ec5e8b51862e54d1b654cb284f9392a438cc513a27263a3e09320433c618e25ed2909ba266982eaa890f24d210ab4ad31)))))
(br 86
(br 115
(k 9 35 0x4bca893713aa185d19e5b4d48d4952a09d5312254ce82054130a48c5d9270ca5f4ae9d515294894893286274da97d2ea5b51b17a09d50c938412ba4dc188d22be2a25c8d71362f4108551521a5a119d06214325e8f9031562cc3189b126274d4a824c84bdc13643c894894a867058109d494544a19a133a5d45a8c71166a4cc91b1525b4aa9122a2bc84a8bb64433d7115d2344f54910325e4949188f8fb50ca587d91a2964d85051f49c2665247f18e26c67a0a11a898a92442963645451f2444490f24a6048992953451d3905f8269724142e97d19e11f5045c9475353d05fa7a33d370cf25e63840b1228630ca6a5229ad482e881a8229440b0a2526451b14114a24cc688917d2d231c8132246c3114d5e4918c68a69f623e9e9372da266ab89491244d550a90ca9c92514704b31c329232d2534c695113a24cb682ecfb50452ae229a5448d8b913a17440b3a0b35c4d9191069274911c426c0fe9e902554999390e264426c8991f51c23e9e8d92942952724624c44cc892713d4e56d08f2a42ec644c750ca10a714314e4947f12e2fc29c4994346c4ec9794a2342e49f13340c24caf12553c558b30a6aa25a84a49294e5e84198e2f22869e845a9a494b68b52a25d861861a6640c418b314212c498329564ec6351b10327653d5d11320409a93a4a678a19332524952305d1662ec7d8a727a31c918b5116554b688d92627c2aaa8a5216a27c5dabe096244ab1430914bca503591a509b21471429e84b14a24c388b524a48c9b91b4e531)
(br 113
(k 8 29 0x2262fc9996d2d6204a489313e2a2919430a595e21c50d2724a8f88f8aa29c31893a2e26c2ae45a166188ba062a413ea192e27e19c4b90315226c579720af30cbb0938aba2e6194d14e18c4d8a921626481a362ac508aa94d14a6c8938a6a2e27aa189ea7613644d2314327c1ec4391a1434f50b20a24e4ec5f882a1650d1b11310b27c48a4a28605d50c9748413b5bc9194349c11293a3e18ca489e92742c4d90530cc705497e24a899210fe2344393d16b31c44d7d09d2845f55d16623e2169d9860b32a4bea7211f51c21c3f8892a49095e12b2bc61a0a22e14285936089af65788ba064849304f513356a691f2f26d4d098d1126541ac8d1174145ad0b2ba4ad6d16d09352c2ccbca9a18e525051274ec90a362622965ac4696f2761897b13e4e42fd4111230a909292ba29c4398113642c95949544cf)
(br 125
(k 8 25 0x9293916a1a4948bb17a24e5781dc8115e8f98612530d2302e882b89312469d8339221dc57889a3e2465089e83b12c48db110b0a14f44394a0ce14e9ca0a0a750ccd14329a9084a4a3a864084090b09149430c9d13614a4144094e29a13c4b8cd04a8f892a461424f53909091e284bb5bcc7048c4fa4a4844ed3d143534c70c729c5a9b21571422bc5e88714a4e447c410972444190f09f13b535210632ecc761426629a8583b14e2764f92917a364c712e23cab08da464e48f966216978878cd14e22c598a112246c5788d1b22ac4b92f24c2bca904f9b221cae8812e62aca592f0af24c54849976172818858ab152ab84784592228e358af1362825d88592648450c4991224224ca11210f25385d9565e93912525229c49cbb13a43c4993930c22440c81334d7)
(br 82
(k 1 0 0x139)
(br 161
(k 7 19 0x61a3e9189720629ca49332be4bc48c8195f22e18c9b8c718622c97a161425c9252f4224c74949b8cd11340c9f0899168b8959364bc3652725224244c859862064ad3306198e918bf51c30c9992f2be26d0f09d24631cb31032161fc26227459a064b8bf08131c9393f03f92699923063a3e618669360c35250f5ac1133655f15130c9789fa462043894911f274498b92ecd7)
(br 107
(k 9 26 0x548948409314f4a0976272919810a955c909550ab494538559160bd49cc30cf2cc5543893d102a880ba89976204ab844d7b1124e49492124c63c6189f10256ca99411169384730e0bb44c4095726212c4f92f57ca79251132ac9b8559663654d29216d0938fe2ec6398648c9793909323416ca91235ec31c5d9668992b47c2bcbd88927a364af93304b49c599230ab4e497a962e64d84853d2261531751f136282599a114263c5582429e8711424b98f11e4cc93121604534d90910e42269e86324e26c638c313d45cb79332a64dd47137126a488f84592645c338cf19a26c5d9022261269ea5627a18ca5845a261769989993e2ae338489210e247cc31572ac2a4b349421c5252f2963345c9b124227cc289348d0b0c08a12e2858b310b2ec4f85dac2409311b254c2a65d89d33c4b88708f2346254f15e10e6684e93e10b30d3716626233c5d8a12f54d17e2264986792518651d1f25611e2853910b2e427c57c9114223421c9917a364a095111224d2340c20444cae88995223e859262924c48b061a9a42c45ad60a11029ea5627a4d885aaa48d0f)
(k 8 28 0x9110e47d0313b02990e8190212c90831a5231cab8ab14e13b40d2b0bb10320495b1e29e49d6f0938d92969284091e4d80fe44d6b40d1b0810ba9b88d97e0b9a62a6921136624949693224ac9b89ea82584d0a2e23644d0f1032624948f8a717e55c8ba8e23e46c9997b2762fc5d92125213121e46d4d11a624bd89b29e61c8ba262ac9592614d44c9584e8ab12c858c726e5985a88715e9c99e48c44c58457d03494988af049c6722e81881a6ea68b398e47c1dd6f02251f46cbf25223e46c85a1e149256274928711024a4cf14e4d88192648c9c8262408ab1724a4ab90f44caa9490cf4dc4a51f25648cb78a717ea885bd0b2364944da426181dc478cd0d65bc598479261268b8bf12229c9b8498409764c49b93b44c24c1a48119a4dc9895617657824c9d0b35448d8c72be49c539372168799e48d2f)))))))
(br 71
(br 141
(k 9 35 0x13112936c818af9525fa625b4908b3122504a49431315d44a539132284db29a4bc4ba3e1a6a98a3a6621e21c6493913a2cc9b097a62bb82950349c2a68f9472ee4bc9396117a1944494e1134a4a489914254c628b512256c998d913649c8194d11f3252508198626c5091f13a22c258a5166324999414dc43c6689d0ee2849789b1522d45c8c926647c4598f1667d83150f48c36c698d92ac2d26d8971424cc6c9272423347d8b517a17a6189b2ec43c618ab27e49c5950328226d0b0bf2ce12e8594745c152294b58971863149391716a5f8b313148c505491263645088194e5344c89b1a642ce30db14e22c3d94318614357c6286d8ca16a2992f47c30d2716618a918a1a1e24e3b89b0a134c44c5d97a18a2e45a8a12b62cc3189b24a49c9b8bd1f6c2853cdb14a2665d94328e48c258c313649836c94abe43c3b93312648c9f92f16656cb089724e26c21d3742c172294db2fc11244cfb19b49cc290f17e53c97893364294b589b292414949771a63144c8d911f2d44990b14e2cc509c61868b98e1894c438d290db54c2fc8fa8e10e90834b4a2624e4b597d09651ca28d35b440ca3834a664a4b792127e56c36c8757c2a4afa0a08f9665bc9995b1a52f082a06524978b349c51c9390530c2528f85aa0612e9f92f1665bc998d315685835861a0a9b821c6717e10c6187f1a66249313318e34c5f99a24238c9b0bf0812d4508a398a2ac4d8b318e1422acd90bb1564c4549261a65e9371812624dc6c88913231c6692112226c5d0e33251317320651ca58cd0e356d1733c33c204624a528e6185297e20c3187111a262a18970814a49189519a32417e294c3274324a10892e4192a192924c3ec09e1847f19149c4a8970561544995330cb98cf47c17e8989315654827289854a8614c329732ee1551f10e5244c92512e2845588d36c31c9c8cf1522ac6da6612130c668bd15233c468c929ce7)
(br 151
(br 158
(k 9 27 0x6d8ab284698610a22fc8f87110217667844c8faae2ec69a162cc31c9309336424d4908f9b673833ca11a624c288a50c24dc7388119a2cc5fa060bb284fb0a527234c7385124a1a62e97a2be364698fb1ce414668c917e2f50f29a2d634c648a51662044ccdb15739cb394f2f61f6c78c7a1614a19a4c8939224dc8588140c4dc4dcfb1ce8f836ca68d31ae188bf0512f42497219a3144a84d16f47c6ba7214f2f657d891124e46112717234cd88db525510ab1ce1222eccf21e2fd1725215619e8188f9f62fc42cd70e74a440cd30fb2162acdb5045cc2cd131a650c334fb09335c43ca704d49c34c870d328436cc50972ec204509561f663d2513342c18e5090512e54c668b315618a49caf9052d62ac61272174a08bb0ab4945fa9218a2946b9b217336c6c90b31e49cc90d733c35d170539b619a2fccf2161748ba060ea2243c8870fe5a4329252522fc599512f5610e71b61ce8f8499a653cb5873a0633c2cc528c92ac295390fb2ec21e6d8d09ae314818d328a414b59bd1920ba678e710f2bea88c4b2217aae867aea1b62ec938d32ea13a648cf53411c948c52ac30e6791f20a34c6295112a9ca261922942ec9345d31)
(k 9 27 0x36c3ec44cc722e40cbe953216ba9691322eaa495903896f176274558b94c424941043a8256c5095133a4c97d2a6c88e29ad4a431444c498fb4a4144bd2ea13aa8862a0664443d49584524498711ce264819232865d4529591222928f912157584204529b22c2a8b121b2328d906535d310fb22435cab88920421e94957226a88988891929b8911425c43b894a821b2738cf0bb45c4c5031292a62445097131e55c3b8c719e39c819174cc206b0a1602e4fb1aeb0a1e244989415241a6ad8e726243ca38c70ab2ec858cf22e9084490b0af1dca493147c56c5752926250c6d8a912e5b4a49470fb27c6791f12740c63881a2e4dc89a9ea6819e8991f5ecd895715e39c51c8f98e2ba8b85855d4a43689496a4cd39069a16584ab89d14e52c5ccfb1562ec909431474c47387d9b22fc818cf22e14729a6245282d57333d312d21b2508b6a9e2e42fc17e6cb3a43c5caa21b25cda90bb2e61926c8a521eb08678d717a8585f8bd17633c48951224584819734cc10e3ed61565130d70be1a4a090b1725444488724294a8a17d42c31e174d30d336c34d73584a586daa629ec8850a6e1a6288a7286226b885ccbb1723882e8bd3224886d96614b42c409a148c2bd1f0db1222cc578539a68188185392936d3109115e35c2586b1b61b68f8c915652cbf0b329640c559ce0a734c6d97323e2fc57a420a72ec2d4af1561b27389d19215e3b8649b615e2e4558db2466b9f6928585031ae15e26439c930ba1268195f166176858a5192899492961ae485230ab21699881a8617e31d0f0bb0a933c6c8b329e2ac5292129248c5390b29624cd30d709334c2e9330fe2446c85d99a12639d210bb19a25827cb9204224a50bb2cc4cd230bb47c21cc93ed05))
(br 135
(k 0 0 0x0)
(br 146
(k 9 28 0x4a49e88706da46ab92129a25ca98d92b64ccac84c8db39c5384c95e4dc4cd5f0e333c2fd4b1561024d8a68bd11a2fc438a914e27c5ac6493d10e644b330e264678bb2fa57c5596149c508d70d709caf64f4a29470af4ccdb08faae9f8ab0d719438cca95f1722a45996b11a2ac64a4e1b622c9f0d710e19c919732b225c5a8c90ee5082fcdb1922fa6198e1b6678648d724457c9b11f242364a79712622d4938b312226d431472f412130c4c871106284284c93648f88d13e2e24e8949b6186275331661b2558508ab166274cf14348ce744c14349c1742f44b85b33c284bb1722a4a18d70c313e2e4bf17118657a8e142918ab0c736d1329254c9b9a62b257c6d8d717a096738d32861b61b61326b8bd5845d1594dc5c8c512738c38d1f05cb361022889eab25ac27a67952262628259c618a29e4ccd71ce6d8939a623ea1aa618a2ec1e51f48c4dc36467ab25fa0628e57c9484e9ae29c11230cdb47c9b86c8b516638d4b1771135852705849930c6d91f17a2853d055cc32969393f13650c719331a612e9ba422be176a386194e18c3d9852a64f451ce324636d5915919236cab0b315e226af9031b62be99850a7a23440ca71036249182f5592ea4e4a495d36256c48931172644a3a4e2668f9ce7d844d1f1230fb51c1dc6c8c513a5c5590d36045654907738c4851f1591429e98e14e5494b11f36ca7853a060a94dc5e8a10d3604685452525c4909330bd44c26eb5a3e0d644c8f99227a4cc639b6678718db29640d430a7122484a596f0a12f45c8c71862ac2f4a393e71c51d9d24628e50c91a9228ec08548b905352ca387715f0ee4f94f0b948c948a7a8617a32845956ab8a69491222049e82eb224852713d0872f53735d0b)
(k 7 19 0x4dc47c22ccf16a2bca110e1ae36ca929a2cc188508a514e47c6184997a14eaf871a2e2cca6850a0a638594af19ea888bae205a95e28e6789320aa88a71ae18c6d8c711a45c548a2052ac2174678c22d5290612a21d4629c1322a08cd11f2bc4985b29430ce30ca234294d320626c24cb30f235c4f8a90d723e628174a933c5846d09b28471)))))
(br 172
(k 0 0 0x0)
(br 76
(br 141
(k 9 31 0xd318a2a49b8775848294b3222cc389232164ec898db16a14e48a1e186364e31562922ce6c92929a4e440a4e0a734d2f0971b62d4a10d21f65e836ca747ca089b89394236c1b643a3e1f62841ed471b647cd89273221a4adace0c419c8f96d1b6315130898e3284930949a63648f89b24e40850961226234939911a64dc5989b1f643d4322e08117ab08a20d949c910930b936c8286927647c6c8e212238c698d90c31c57106d8439265c88d2b645c348d917a2ac599371f626c69a8215f47c57d2524e504ad92326e26c57c9b923252828b315634c87a160a62cc42cdb4bc0ee7d8a0a3e6698e069a4e4bc8b94e36c668bd16a2cca08e340c2f42d46388d0931368984997a508499661b6b8831186166488c88489b6604b8a3e10b1565088993630cb89374fc166488a209b3145d0c32042cd2909118a2847105398a47ccd11f29a59419ab28d917a40c4da56a099e1424bc4b8db19a2d455861a6614e498274b94a467824c618fe8f84d88119e4a48902947730c4d8d919e6147111a2a4e7)
(br 151
(k 9 32 0x1c4c52a22ac8b9265044093724a47ca18599030be44c5e98f28e1750b17248c7d843d2315e51c2e91305c89d42d29226174bd94f292638cf0b93146693f1520be244ab1135cc50d331455c4515232964e4544af23a4989ea822469382e42e4c525c669332f653c3187b08613c9c92713e15e9185d3ec24424cb91f640844cc59532b65ec468a92be4dc9192b13eab9332962bd1f0c745cd714a3225c431d232722d4949412a235c3588d15240c5389199a33ca385d08910f2865c8b51b228463926142224bd39c314534d73125ccce97111a104ae8126578c23144a5510d243ccd0cd172368578625143c8a503cac2548970a69ae1a47106711a40c3f8970ba2949117118a584314b91942bc2f9450ca2a4274b949433ca096a284408b690b246226579492e649429d1f29e50ca08899ce639b624e15e87850a2e27c898499292f46c89499e1e4548b5044a7a4e48e94d2924a4b398e27a24c388ab14e4a48e98a226a189e9511b24a4810b515629c819292ce144549434942ac35cb915e52c9c9271524eca185316a36c112b399d05d35c9d88144c44d0312a17321e6b98a13d1ae3185ca2621c5e89518a2d42e46b0d71e410b31d3d28a1c48e94a5085c8e3a065bc314a94956105e90f0d731c898cf152142578712529e9052e215292b2214e1728594324415c4a4af11312e5c84b90215e3f865152244494194c55c423a5c879152294b693924a4f448b2227c294b53ec1ac15e8b90b35c2bc9550449c6388d0e25045487b2a23144f8cf12e19eb59291ae19e578bd0fb364a1857a0619e899232ccd3)
(br 135
(k 0 0 0x0)
(br 72
(k 4 13 0x13a38c63b222f49382ea7a21c539471722a440861)
(k 9 32 0x9b1520714a4938711266389b23a21c50c69a2e24e598a9294a490358440cbd0499522cc818db2463ecd70c747c2089f0a91ae30c5389316636c8191f18e6786789f1664cc1c4c730226c40ca70b330c2486397a62862965334294e7059c71a4e24e5395512614a8f8fb1ae5788999e3142089f19aa8823ab098a2cc448e323e39c3889f1945a8061a3e3f85d224599035440ee5a8953221e52705739c8b9430da1941b49f0c62346b88314e2a49e94519a152388b298e288638b31a640c2cc5495e104678d713e2341fc6198a23e23e6399a18e3684917a604538622263ec3ecc71ae45c5a89319a39c918312ac2ac718a50d745c5546b95e2f436c6298e14a668498c739c1c68f95d28e334638e728a53c4d99e18a29ae08b515634c819a92c239cc08bd19e9b859a0aa0848c99849d6f15748cdb44ca4891a6e12c2b8678ce47411327eab98e5fc3386b28e7d8898e347c26663a8619e47c9316619e6b8678f624647d2b05a89510e719431268b84accf40c234679ce15e24ca701ecb50d6348952564f44d8a396b2bc498a71ae2cc7d82e663a2618e938a736cd315712634c53816a3e514828ab2be40c8b8e729415c498b30d713b44cd319e5e9421b61c62cca9136164448ab16a29c604c729629a5c9491b22f42a4af24e4f41c4338818c31744e8a716a314558b30961ae33d0b030a8e7d85c8d7042d6f3ecd91032d4810e31296149e83116a3142d8818e20e2cd9b612942c6d83296638c18415cd73144089d16a54ac22ba0cf19b36ca38fb10230851cbd5bc44c44c812162ccd95842e431246645a1191172738698d082e4fb1a636ca68af44cc72662cc31d0b0db40c66cb7a4e1b6b0885b22172738579b21a6678a586b23e49c578cf2062cc859434dc42cab0c51123646787927a40c2b89610b14e26c5a88919e5bc338d91d44dd4b1565f58507113d12e33c751b62d48128525)))))
(k 9 27 0xe30d2619372d654c9d861ada31447d0b28618a4998e254a58cd17a5bc4842249398e52c9193312e2467197311f21c49d3111f2e64cc71ade13c498b336c8988fa0611257c3fa8e1b69789b93145c30c3f8a116650c5490b43c648831223349891721ea18d905d906b395b35222c1b6b992648c364fb0a740c9b91310f0d91fc9b05d902364ab1211225049898907624c3b84d9b2136939862862445487f35243c6d8c34cca39ce0db43c31d3725e49c8b8e32266984d8a912626e2f50f0e2494458c317617a31ca4917186b08a3a0621e538c50932cc2ccb988936c25c4ec439420d221cc50c5194c48551ce23448a3e16a47c59861a2641426ca713745ce311f2821c69b8cd25e45d0b33c34c16a24421c4843f2945392f47c294931470c749d0521e12e29ccf36c43d3b1b20a924e4dd3b12a63cb588b09530c49c7f18a23450c939b62ae2d56d0a90a947ccf0b524c4dc938b934c2cd490a929c2d4d938c2a450ca516551c4a44d12a2246c871a6e29c628bb10e8b85497a19e4d86d82d49514e16a54a3e23e4e48d0b92446785e9b214a498b393623e9b86ca4a7384c4812acbf)))))))))),
(br 168
(br 140
(br 90
(k 6 16 0x41c478af34d2f18a18a6d8f7184ab87ba862fc27e6d89947c4b8ba9461b65685689a0d32042a8650925d43103b8d3264578821ee5d8c3)
(br 121
(k 8 26 0x2ea192a18d315e2ea12642cd325239cc389e976654d686dad6116ac838ada44c34d4523c4f4b30ce9928f82bce316e0931c4b30710341c4350d31242897a26647c49cb7166244718970a327a4a55d10a2943a85193a25e3089d90227a6d97526422c2dcbd2b45f89488fa7a42c44d452b212e08a4e97e38c23a289592864ac278e32be9988f9766196e53c6455d302684a399d17a0c2d69952525944f8448a20c22046d1752bc5d8a314f4ec266baab209d265450a186104a28c33b3a6c44f8af0928e8479652261ce2889f30c24651c618b7264698af1465144f8891044f4a291d05a2f42284115e2743131412f43c852ea694224bf26e30c858c917a13b0ce5f81c97642c498c917a8f80d6ab90a1029989f15e2742896921e4a45198a12243cb308951443c1191f04289e204c51662b45949d28a27c27a619221b44b8af17a4c848893aea29e9e8bb2163245e8ad1862eaac8a323ca7)
(br 131
(k 9 24 0x2944dc6bc53d1f57cdb286286738c91a667471856b0628642c4d8931c634da706a1232b4ab07125a2983894724e6b845a760f71c634d750a535c2a94712e2444083508b2ac612ce2e65748e89713a2bca38ad04b1b64ec9192f0f6362518ab22625a859ae1b65b8b292723e4088589328e246d39a60a70a71b4db0d728c36c9b11f2dc34c7b9261a6578334f72ac47d3b11f39d9d14338c9902648b574ac91d1264fc9793b28a1342a86d14e16b2649d07f2462745b86d1164ed4f27a0c46484c9026281d4a70bb20448cb70721b62dc7387f2947189e8ab27e4ec9790e55c5b90f2d2634c530a6542dd1d1c6574969320824882ec21d91216184474416749e862aea156459a617635ca31923025d4b49473a24f46484534253c2657d2b2764cd03092e6146d9732ea02299a4c90f5746552d06115621c62899276538c90ab0e42a8a3322565b10992ea3342091d0c42046b95a1c4850a190b6745186ba263b2684cd25e0d7264b9913216684654856c49d84295d0d32053d12f4b4295590654812cabf95d2b2ba89d8d72b533)
(br 181
(k 9 26 0x42ca19260f742cb710612f2ace7136266294f70621444d89f28a25c4e96e39c3a9132cc39cbb206123156979a61ee7185a47186120644c7393b25ea196d28a53cdb14716e36c5d8e31a65f8184851044bc4e8e712e27c8f8e329e55c308bf24424647c938d3226a18e730c21e6b9470ee21e48c819ce21e4bcb69632de7b8970a3a2648caf92957439c568921025b85baae10a20844c47543214b296f17652c4b90314725e5689192957440d772da4ec7128c35ca7842c611ae28cae85ea860c2248970ad0c25d8bf1c67b8428a51044cd2712f15a2bce69652ba55c308bf19227c3192234c9d830a1e51436c9586d8bb28628caf9ee2f46194527673856a0653855c4888f3dc9188312e30c879131660ce10a7b9271ce2bc4b86d89d96627c4e88b21647c4b8c3226239ae0a73350305b9ce2062dc4cd6335c9685b12f36c22cf716642ca302d83096e668c315a3f8739360812144e88b12e52c36d3f25643c61830aca1eea2831206628578b71862cc2286512e214bd06b1b62bc4289731653cba94b27a3342051328a5949190334c0612dd0b1a64ec5e9231462bc89889922216969752060c3184a390322648ce70651a1184669ee208b28a1a66474898ae9652ae7b9a112f0da66866afa5145f53d09792628c8f93b24636c9597d0824fcae9454a44bc5b97a2ba4bc9e93a1ce1ae8990f30c21e9790b34c7112f0ab3dc8994538c99)
(k 9 34 0x23cab2b625651c9f93713e73923216514514e30bf61c39d4f10b35c458aca1e0fe0528fe1ec8536c3192d29615d334f70cd25c35c8b0d72f46987ba1e0b73dca98e70b75745954b0d709142cdb0949b65d8a387bb2240cbf09948c4a4939236b42ba4893333454c939335d49e95a1d43dc69c94a8e176898c325a4f430d5321648c40c42d1f5dc3dc6d95a1eec1840ab21ee1ce99aea5188e856a5a594a2a76a189390f1a62ba6b94b23e48c574f71c6704b492b2166849d94f39cbb95f34271cb497f1a6524ab9530b362c5d90b2ce50c39d2936a4ec6352d0d715e524ad8bb276ca87ba3e2f68986555d67415e9e9275d42dce34cc09f1226dabac386555d5b4ac824c40a6651c6990f12e4ac51d1317e36cc38bb4744cc8f82ba4c9b62dcc695915a18a4095b2ae5b42050b0db2444ccaf12e18a5d9ee4ec5f8aea1e16e8e87ba5616e674859a638ca712313226616e7baba266669872761ee8589725617a2ed1317e34c44cae9c6266a58ae92b29625d0f28d2f)))))
(br 142
(br 131
(k 9 29 0x13e2dc57b621845593b13662862a3e28c50c6d11f2fc2c8a69ae09a28ccd17951c2059d09318a4484086b8b71a638c6287727651cb68a31c46511f244a486d8ab1464288794a0d69024f89b276144578911462ac5294d62421c35c3f88b2c412e21cbc9a6818cd0ea26c4f86996e07135caf0ab2242c4a303f0da50c631132061442d89b1e64ac31428ad624cf708319a3dcd693b2568f83886510234ca48af10e1b48f9c61ee2ac718f3136528559ce4c85d85d9a639cc48a508913634cdb1222fcb50a286716e6b8a313615f40c898a316e2ac528f310e5f8e71a6116718c95d44b49d899034ca790a4098a18a08866b125945286d8cd50c5184d8872ec624491430d3264968822244f851cd3244648bf0cd15e3dc5f8db1761343a8891444f450c9d8f315e3dc5f84116428aea18736c264c547c2645f8af18a1245189712d2dc55962192286699c618a5a94e2f226c518af06e04ba065899f28aba8d8a3e2d45e4c510a24e5b496a9a10e4b4af9452ce3345399f26a5d8a286325a2ed4714328e1622ac53a5a29e57858aa647c7986ba6a10a9d851d9751422447c4d43d9d16d2ae1fc578891225cc5389694d23e5f59d2ea25ca596f28a7386989d8e22d5b50d3064976668a71c62d5890e314e3149910f1ad1342c52d09f2ec33503071244124631031b424d7502698a2ec8509f2644b49a9cec88738b123e26a324bb524fb)
(k 8 25 0x2fc534665334f45389730e8f893a7a29c94887a8a64c44c971a63345d94b12311353c8f93b3dc30c8988f98a34c93a7e0e25f85ea6679967051a1e13e27a8f8a725248c9992716e7987f19a27628cbf2269e86132e49c588bf28e27c9f89719a53cd71232ec4f56d13d34c6da8628a1868fa9214624e8f87f15e4b4998d314e1453cd2910f36c318bb1ae39ca496d3ec3cd7504ca2655c9d98f17e2663ec7b8a7674a792d09947cba96d2922dd2f0990f722ca68c312e4cce3033462a3e7985d8d626c2ed5b12f39c1e631447d6b2b29e87f1a64ccb309f30cb38674f32fc6b847cf31a6594bb95313e2ec3ccbf19251c6b8db32a4ed43133073a8651a2614e0f68f94338c4bca78e31ae5ccfb40c4bc6b825eb593253ca392712f6445191f0f32fc5d8d70a31ee718a796b55c28d6d07994e45a064cc3cc8f9865345a8979f62dd2b))
(br 148
(k 9 27 0x939650af0b9aba9992b2aa6b89a92739c2be9998633a5956f0ad52c0498815347135ca7955312c2854ce750c5cca79855142bcd312f38c314579e604f1164989710a334938b31362aca78e31e62ec5a9ee26e574ad93b25e52c3cd352aa8f849cad2fc26a899871a658c9f94730629d7316e58c6d8c1a9e2fc699e623e3ec6990229ec287f0c359c1ce99ab61f69685e8d716e58ca793b17e9b87989b9b644c9daae2bada84b9275142ba264f308f8bf3cca594530c698bd1aeaa82b5130d728a44c4b8af2767d8bf166978978598d71f6a693b4ac224958b722647c5ed4d11316224c5f9e6614610d31451449792d2d64ad4909314534c0c4a79ae3dc9184e9b6154265550da1f69693b0d313a555ad19547c2cc3dcb72f4184b519513a6b4bf06b9325684bd5d17a4289591f17a529d28782b47d9264dc938a19852ae26d2d0458852dcbd12b19ada8c29a625630cf30f74ec43ca31652ceb58a283090f4ac4ad3b29a9785b893a6e71835cf727634c4d8e329e514428f326a28d131270b2a7e49cad8b555ca592f2563cd1f0899ee4fc718d321e1625e92d24e28c47cf364435c9792324e30ca28f326aa486b81f822cd71e636d2b26447cbb0aa17a568d319a1a65a85eb0a10f23e498a71e634cb293a1ae47c9f90f1ee9d825d2b2942f49b10f17a47c853a50b)
(br 154
(br 131
(k 8 23 0x969b629c7d8e71a6564ce8e316a3cc9f9372960fea28bf0db4ec55c40d4f0acaaebf8ceb86574bc84ed5b29ea28aca6659c71c1849daae578459334ac2c4718872ce27c7d8db52429d6f08591627c514a70e355caea5a1b65bc4f8b71c63149993f15e4c8b785da5a38c5f96a1e640c998bf47d2709fa3e5dd47049a6627c97824d33192738cd1e636c6996f1334fc21c4fa4e12645845ab26044cd3b08b2fd13226a28e91a60455652723e59c51479af25746dca327a0cebd881a962d42e674a6633425ea2ade29e3a44c85da1638c8fa5a1761326b8af16e54c7393727638c898b52b46452b0b52fc1543a4fb1162d4568db19a2fd4948c3ec48c9792d2b244c9328e4f45286b9162d424d3323e2066d844c9928c4f8a794e0e2738c916f126564a498928e4cc8f9e612e28c4f48b2b41b62b48b2fd0f)
(k 9 24 0x6b94f15a6b94b09940c930bb2469388592e09f40cc316929ab78819e611f42d3716f03fa162893f26e534799a62d429235c144b9a3e30d9b0f324ca712712335c3b06b92623e9393b3ec09335ce914e4bc670b756453c40ca79810ea2d4938fb29a8fa5a1e636c2ece909335c9d9591a6578799450caa3e5146b87e14c9797e08f93740c5a8a712e52c9eaee3ecb79812c634c5f8b71e651832e6293d3ccc093f2aa1fc6988f9ae28c53d2d11f48c3ed2f0b728a564a78db2663ec9da56061a9a186939ae48ca594929e3ccad0b11792ce554db29e5149d8f329652497ad625e47c9696b29e564568d71f64ad0312f0b59867997e8782acb71a64bc918af17e71825cb70ea21c9d9032922445192325e5e45a99d23e5149b8879e67389382bcdb27e27c59899192978e318634c36c4bcad47c49c5d8c32965cc9f9812ca4ec8188b2f2554d719525eb7945056a3e56c2c5370519330aa6b858986b988f926266aa8b518a42c14cfb06753c6452b0d734c34c6ba5e7484acb99c108e48cda9792aa3149e9ae34d0f0e956439c564b31b62b46692b0534f4ad8a315651c7190b176798a292f2fd13))
(k 9 27 0x47ce91f64dca193328a60c9d8ad0e959452c818458b11ee595233062ac9594d2b20bb23e919f634c9d94509b2d413e6d86d9762645b8c917e165264ac93b29e534f72ba0e92ecb523e9385347109948c5a8fb24c27691a660d3535371832762145689934e57c4d93325639ca394e838a392315a4bc739451a64acac97a0bb11f2666b874b3257ca497f31a286a2891a5626cac8c91452fc2fd3b13334c26cb541c5386b96254c9bb2a33ab78c33121dc5789d90e698d70d36545694d14d69428d8112f40c27a97a4e15428c9b0e229a8f85b85b94e74830d1f2fc1c4db0264d31ec35c871661a65e84d07123c4f8499ce1a66d8ad19229441c8b0a72fc50c738d330c2bcd68652b22045296e58823cd715e50c5e9ad2b227c539811ce29e2c43586d10236cb717e2d4f743c14e2acb38a315e2d50710734c5b8bd25630c5f8fb38c10f36cb713e2ac5384594d2866b8b194621e9986b9ee3242dccd0d740c5a8a6976256af8d31c616e35c49cbb1ee24e9ea5e0b71b68f927066a3e9798312b29628cac94516657d4d13634c4f8e35ac47c49847893a5e69869ac61a651891a8e2467b8af96b4ac34cb512f4cc648e341d0b)))))
(br 88
(br 192
(br 148
(k 8 25 0x42c30c4b89f0879466b8f7534a78af0448aa4588584a2366681e94e11346ca48da0f68b88588f98a1a6314a289b14e449e6186a681a53c338a722e22c738c50da334b282115e514b707f11b1ec568831164e87d9ae314204c319a3dc45a9a102a293b29216cb284d1651b4798bd0a21a8a50af17a28c2051718635c3d89d1d434c668c30e32dc958969f66145e8c22d242c53c5b9b634c718f710f35c9193b11b14d43d131695f42b452469a36ae83a9e606d44d6510f1ae4b45e9495142bc4986513a4dcae85ea9a8b8a58f76149914b08f15a1d42ec9d39c85949045a2e5e86b9a6226518ae90b16c45caf1133ed2504c8ca3cc478a29160ea1a87f17a6142685514a2050502646543c5d8a28aa1ae9f91713f494534f715e28a368a2a3628a9687d97a29a204369052b43ec40aca0fe5286d8a79a6104af89b1ee13a5f92d0812b435c7b86725a524318d31345e8a5574e9)
(br 146
(k 8 23 0x898e72ce57c3a9431074fc7d92d06da9a858cab422263dd5d0a6a76d68bf04b2bc50ccaa0627e40d1f0d735a91842c45a8a4b4ae96e147276ae90b38a1d5631570914b4628971a61ce3684d82a98a30c6d8651d21ec5b8e308b0db2ec50a1612269a8a13b41caf14b2ae518838d321639c7f0db1762be9b92b0f72f49687ba8630c36d0b1a60c541ce340d5911f1034fc58d1b29648cb794f2ae42d3506da3e2065f51311341caf9591031768585e50355c47c9f8b73665654b05bc6b942244b594d11e858858ca2749d8bf27e39c5e91351442c5356f46c42cb195723e46cae8bb28a50c5e881ad64ed5b0b5a16216a6881a6a3ccac8ac8561c65e86ba5a2067388f97e0e336cbb08145c9f5a41761a64da0e2aea393f1c60f748c6ba064ec6291f2860db6543a94d1435f42ed5914541c798839a658c41d4718638cb786da3647c9da161463ec41d0b4d549)
(k 9 24 0x17643c718b705551c2dc30a4644c5288113f1862ca236898fe4eca78878568fe0fe838bf15e1b6338b3087a2651a3e1ce4fc5f8a62365581868795a6b858d792ae34cb29072365b88393f29e2bc5f9571ae43ca4a9610747c8da460a67184c92b0cd48c5f8e7515350a389936d1f1562cc5d8e70a342c41ce311f2fc2b4c311f1ec1328da26276674a594523630cae94f2cac4a6a23c43ce913548c79a0613241c5b9ee04f1465ecad083a168f8d306d2dc2b48fb3a3a4575ad03aacad898d0cd18635d4d14d16c4d48390b0d314f47c8594353481a1e135264458e951416e8f8c328a4ec26d032ca236ad8a38c621e2b62785f17e644b293f1ae6988f88f93210e9591b42c46c5351f38d69107087a0ea78e313548c5351f05535c34ce904dada34c630d742c42c36a8aa4a5a23623626a918db11e2dcaf94d12b4ed451862bc3dcbf13539c55c8d9872763151f07d9234d48faca236ae9555d453415e87866916968a71e644d59057a5a1d4334a2a9a3a45d8f706a44c42c5d8f71929d92323e1fc629571e650d17)))
(br 200
(br 139
(k 8 22 0x4992e22c3191d13634c50d0f15e23a4884d8bb266568948da20ad0ad221eac8ac9693a4ae84cc9e9a64a44796d1692b435c5da162b2938a54b423c6c434d690cd244ae91b0dcc4845a1e12d6c46d1291e61b4ac90711443c9994a252414ad0ad29d6b0ad1224c825a2bd1d5a4ae95924e56c2bc7d91f2b24b44599a23e998579ae5b832847c2f4934a46690311b4142b4410620ea4cad2244ac88f93d21e44c6695920624589071294564e92ba3f8478af1161d45d8891243a4388ad20a5b4aa95d31266523)
(br 180
(k 8 27 0x6b94327e6b8af16e1142dce711f41c698534d435d2f10722c43d0b11f29c7d810335c738fb47d355b44bc9fac627eac94b08990f27e23e738a72ae1ce838b71134bd352c654cac90b4cc1354ac8f885a0652c9faee1946da9253c27a55d1333a2b4e30bf1ce8d83351f0fb35c47d531d22062a6b1a1e57453487a9e26656838aca11f53d1b10f2ba9788794d5652d11b17e4b4534d72665bc42c8d96f50c2dc738bf13235d4f10f4bc216a697615e43c859e616525a4c88b33453c668d72b443c8d94f1163cc718db1a62fc5d87399a2bc8fa269483cd2f23612d2650f22636c24d072da20e9a97505ba5e13534c9938c41c7997625e528878d720e538878e32364585d94b3a43ec5e8751b65649a8e9082284188813145f87193d30c1869f94b0fb4cc5d96d0c540c4cd351494bc3a52d47d1d)
(k 9 35 0x334ac93d24e4753321e0aa7d8bd1591b63a84512d22c508249322754d08f8da44c5e8a508a134408492b24b43a8bb594534408650d44a56f1852468197d159574b68999653165bc8d92f23e5b48594308a22c289852fa264ae836a92274e9332d881913d2ba535050968990daa48ae8922dc529132da204ad2aa29a9a87104909948c5b85791b14643c528b711d3345da5a092534f311b57c35d0b36a27a50d532fa0314f50511b09256887ab22364b5290495bc1322051d21e714a798d2661945689d2de154388a52fa414b29293a4132838e9040a665348e98729eb2836ada5544b50b1072b4798c68a346c35c5f8fe20e4b48d9ce26649c49d3d414474999ee24e56cb98f323659cb59a514241449c4f0fe674aaa1e15ab182365d92721e4f5352d627aa5896a3a3cd6f0a6a6a1544092e0ad21caf9052363a4628ab1e61944ca06cc89683a94929a1fcb797d1243684ea522dc408e90531c46296d2b2ab89391b11b44cb69633624fc28c9e8bb4b44b4312b23a4c68a6af626a3f8a6a9225aab8f357579083a4e246a19131e629e8d90f23e2466b95b1234ac5752f12d1f65754d0fe30d890d729a334a48718f722c5552f0d33cc4b5890969d244cc305351f4d491aba23e4b4a70448bd29e3a89719a1b4fb19934a9e83a91e2f206335c35d0b10f30c8da5a44c34d1d15d31a4b8a486a25a1447999a3324e81a97a4c88390f12d42c40d632da20eb28f30553dc5f8525354f4718bd22656905244474124a48a5a66116a699541c29293a163dc28c415b111623a7d88183242c35c8e8f7244b189aaae52d1f0914bc1ce9aa5629aae88f9492ee58c9592f46c2929a91b1ee40cb1b1255575)))
(br 12
(k 0 0 0x0)
(br 216
(br 148
(br 180
(k 8 26 0x16e47c959331f61946b8e239c698f307138c959267d84d14a2bc2a99534a4b5b50bb0ca2dc518a725e4b53d05b916c489690f6140a508b135432ba26c6290f216498b70ac1944b1171b42947509f0d446d250ad36c2ba5b91b11642c5787998a0ca2284b8aa2f45146d11b36c3cd85045c7124cbb0c51d45287a31e28c458e724a14a5b86d8ca5f45e8af0a52ec3689313c1ae5146285192d50c1344f028c256752f0bb04a8d85d94f4ac368b199d2164b48f94f1f6474b71c416e38a4a08822e4792b274699b515a09b09a4e8f60cac281e90e16e9290b0711142b45509e2f443c750844ec2903896e17947c5d8aa28c45d3309ea1e47c3109762427d45055614b285d9ce1463692509714a154628d346c1c48790b4ec42c2eca34b42dc5d85b1ce58c9d86d1365690215a25a47d9d3346748f92d01e8b708a27c9709636c4ec4f25a2bc5e8e22ba16c108ea0a44b4cd0971b41fc3116361499)
(k 9 33 0x47c715749d0da1d4da89a7542799514623e2dc9715d2ec0c52715d0843a58504baba50c858a330a9d81857947447d2501c49325e898fb24a4dc3a91f0da3143dd1d67424e4ed1f12642ca191323a4144e87511262438b4a0698e242c9d9890a215440889256498750dac683ece908a1b4108510ea2254907d9d2be8cd0b999d11f1c45ed5734aae8bca6e57cbe9452864ac2259519d32a9293d10f6141e628d0f216a48a4b120c252444b1a1d54d06111212e9289da366249384b8e224a5b90539c494c68b71d21c46297d2bc3a4bd0459d217aa68af22e28d2d0918e916e2946d91306a24c1d42107523c6118a3343a47d91f16e36c368388db27657d1b0711ee828e706135c3a8cd0fe4e8511021f61432751323e38c9593d24e4746292d11b1d466a9a1d2a4889146b2847c2a68995e3688b14657442c6693a2164b8309232f413a858e71b634c2740b06a1446684f25a574178e3136224930d31942743f8aea3e16c184930ca20cb718a4c8ad))
(br 180
(k 9 29 0x83a5a4b4839572668b9632fa4ed3d29a3cc7d90b2de0a2a2e69c85a7a36c40d0726e3ecada5e2f640d1312f146534578b738c2b64f52d52422681a560bf4b51b18a1034b49d94906229e8589d15e29e5b8c547c226bdb4a1a626630d7b0d73ecac885a92514a791b2ec11f43d3d0d345ca994d0fb69c9d8e32364b8838e90fe5e453d1f2165bc2ed4922625c6293e22645c3a8a110328c47885a5e1ce8f83fa0e27c4e88b081ab25f89997a2b2628af10328a6986285dab21588b8d321635c8f8e728696808a8b92f18a5249593711e54ccb9792760945e8ad40c4f881a1647c9711720e5ed3f11f11f54c5793b29a29a13aafa2634c1c45150742cdb07510241c48896ab24ec4cd0b13a5148983113e6484fc972661948f92d34a5b85d4751075345e91746d250579852be734e09b52f2624ad96d27640c45831a1651434cbb35a96822d2d1e6314ba91f1345355914f4aca48c5a7a1b48999a23e1074f52d12b5342743a92d2769988b8e934c4ccb19136144cd9d2b2314a4aca14236c45c41c8b942698bf0f33a4294b71662762b6a79f62068783599a19a4f87d91727e4ac9b95724a57cc98e92362646190314e99828ccd1252ec334990bb5b42949713e6b85d93328a1022dcd70b736c514e323627ab6845c6d1b62dc5f9491262364ccd38ca294524cd0cd0ea25caf0712f422d0f34d6f10f07140ca29372365bc35ca290f26630d9724a15e9f838a260650f4970710942dca1072204194313142928186299a13b1949705e86e315571034942dc6d042134528819765b49f92d47d1d)
(br 164
(k 9 26 0x22c992ba284978bb15e134518e917a918c31c6684c78578ea20e5e8fb1765343dcdb0e9134c6a3a28a328308bb15e075684c4a465143684752308e27c7b17a176328e90859b6c785112e28d2507b0e408a748670f663c3f8971464e87498d25a43d5911d0ca49819d2d18a5b49e9a12465948913b2465657509d09930cad02bcbd28634c479331760d4668c225e216a293a47ca691d0fe13d48c7509e93a1c8551122b505051a4625a858bb2762743f88d897a46176838f31d2155450a31b42463aab23141ee4c8c31d22b4a6a4e2468f87390711b53ca18839ae29e3093b12334c1fd1f28a65435d0b17a2b4b798f24e928368bd0ca0ca34a3a96548cb696f176534c695909a3a41ca3a03aabe194a18af0aaa193b1565148e8650ae5d8f313634c1e6afa4e2063dc739273152526e43c4c8458d31469696f04ca5a668e910b2b4b29b62483095d53c619952c64ecaca4a31448c7b07a0ea2a83aaea13a7494509a43c668892ca28c3690523a64829c5790734c5988f0e930c8d8fb2864cc7b8ae97a1ee8f88f8bd42c47492ade1324f492a4e17518648cb287f29a2fc5790f1ee41475125274c90829a66685752305551440d2526e6b841d251274cc879ce2064cc6990b15a15a719752ca5149e89d36c91)
(br 178
(k 7 24 0xb5a3a3888e94e25c69a3a2dc4984513a4ca0e23c264f31030d447d3310728c4ecad1073a434c6b91f1ee828838838d327e53d4512d2ec414e31d247d1b038a7a6188e95327a6644e89713d4149f81aa8aa684747124647c1a8a31a607147444892244c48e914553493a2627a2464cc48a6e1fc698d724e4fc4151f57448c8e8969c60fe8d9f614d1346953d3141464ec959131e62488f16e4f45093713a3a4408915643a517)
(k 9 24 0x2dc99848d3d1c64cc838b714324c69881a1612e18a8a03940d990e920eba91f03692221e388c33323147d87b89a40c4cd450fe3089f14629c650911f630c0e8620716749904c84d5149e8921451763094a18d674754742ea66499a7a132ce8e92bc50c50d336944cc246308b7146224718994f4a689ea263343aaba22647ce707101c53d184a68a312e0c24c88b14a8e95d1f650832847c7509d15d36d4d1a62dc48b3a694226a2afa28a8593d2be1235f447d4d0a6a4e9d98d0815d416e32903246a290b18a2265145b97524e47c6d0a2883b4a28c811a62dc7b89f06a1246294d4743114d1b65783094d27e014ab92708e8c21c436975216216a688e46c39d451453dc21c7993b0ea4748f8af48c0da6b90227ca14945141543110529ccc882942754458675453aa248911f6b684ec85883abe9391b0f753c15ea693343c6cd6309da1eae8ae94f31250cb193d47c1b45747548c3347d91b4741328e91b2ba2b56d14d1764f45b96d3120da4590b514474c494a11f1d44eca293f14e30c99a3a49474848d5d6b44fd0b15a81a5a2f220e20e968629ce2fc2f6ada2e53c2fcbe9ee17a4b89997d5743cce31335bd2531a0e717e45c2850711e315255142069289b93b41ca18e931a518b989d9f6284ae9435d417e2ed252de24a718c521650c8983d19a918c490b43c3a56d04966462439c9386da0e22c5e87390728abe90b14e3152512314642c7193f30c49da112d45c1256d0756343a50f0a36640c54d4f46949685796f2442455719a1eeba90317a15e0d47503594340c3b91717a928a18e9146664668bd15e1d47f07d9d2494a114a14f5341d5751ee3a44918a8e83294d24a22c5793d06d2844e9992dd59)))))
(br 180
(k 9 25 0x24a8b892a162dc494e72e62bc495571f61334951328e16e8f8ac9d227a0e7514859574946284d4bcb689b93d495172a65e44953b10738c45d3311742c5f82597a51c2fc79a3e1924dc5390b23e24c8b8cd1a624aa296d17e9787989a818ad899a9e5bca99472e64f49d9632ae47cb6a561452762b45f9471c63ec8fb4e2669eaaa0d72b644c4717745c5153b14b4acce94f43c24a8195546c24a8f8652164ccb7892a3643c49a9211306541c8b95d10b2f43aa4a2168f94721e4f857d1311e3cc205071952768b845d252b4a484953d47c45c9921e24a8d8621454945153d0d34ccab91f1332dc878495333a43368190f52441d1b1595b51d04ea66334a299d2765743a8c526e24445c6d292564aaaca26658c4f4aea26292b695511f4ec25e81a8e2dc5ed071134ac9b869d1352c2c6bda3a040a668391d2ba2dd5910342c15abd9891f630d0f073a0623e49aae1ae24a4bc8ea062b4ac8b711f3348793e2562769284cd7b44cc48e71c630d6f1070e944d6510318635cb28e92fc525450ab2ea4ecaa8e946d35)
(k 9 34 0x36883826a063389a9ce2b419d1f11d614414bf10517e3129e95f2a620a749751895751f29e29c4b90b2da474af87f2c64dc36826a4e514738a296e5745f899a3643d3508e8bf5156b11d20e2bc748fb23e0a65d4a290317e9e9e61d22dc24d1d20e2ba8d90b18aab8ba8c51f642caf90f11e624b28e92ba6958508da6aaa8938bda2641c8e82dcbf514d28af8b71a641c5f87642c0fe33a6a5552518418835d0715d40ca288f2aa2068d8e31ee39cb59571e62ee44c8d9271ee7548386128a34c0a9751351d40ad5549447cfb11d11320e9eb0a1328790b11f20e39c8995519a34cb59571e6514932441ae2ba41c912aa9288d89b0d741c3f8d307a134668c50aa224c28bd0caa28a307520e798928621225748da3e26a748236929221351d11d28a878ae91b26a7d90b09aa8a1fc26a91b4a26a8f84c94534cc288906242c8ea0a13a1949a8d319a0e41e85518a1344483123a4984d48fb4a414ad524266514a4a0e3ccaa848d7923eab883a5626a188fb09185d9cea283126a57c6755d1135cc44d3b2922bc5ea4a065579514598b723e575251467b849c95a0a878c48a2a0a9783145b93325e1245ea8a8e89a8baa0ecc8bc93339a714da9ad32a6741896d2ae226ae94f3122f51b1455956f22e071a4e5b4aa93328a1fc4792f12541c6984d2ca34a9a99919a488929495744959d0af1074d46691d206574aaaea43c5b845564042ca98f31f640c129551ce474615f52518a3348d8552ca2f4268bd892b0a314b695d2ca24a324911d487959524cc8838992244983114a2dc408712ea2b58d))))))
(br 192
(br 80
(k 9 27 0x9b294236ec848c355d4878bb09947c38c1849921ece82164ca0e6b8a7a560c51f6bca9a0a31d42a8a509a2747188b10e29a7dad209d525894d4068a294d56431c959d229231cb510a14e46ca595d29e3dc5a9230d710b6c57912356414a42b3a2167d83084d2dc5658906baca748548fb1ae34c8599d26a624bb0b521ea688d9c610a1ae4ca3e1793a451a0696822c7191f16a20e919892b24aca194f14f3ed3510a8983a55945c42c40d1f0a3a7e47d1303a9ae31d2d14753c18e6dab218e25a6b8b752c1d5a10a6af2a28ca8751522045b8bc93b28ad09ee0750d23dcdb11f2ec7989f8692dc9d11f2b6246858a70db1e62dc74a9e3dd1b0a390b1d4bd0f736c9d9371461ec438fb15e34c6387b9ceac969051d1310e5ac95afa53c9da8a15936d4917a20e2587b96e1132047389917a20c6989d5349f8ba94f46c5bd35081a0e26aa7a3e1035643dcdb1a628c36c870f639c4acb71324fc8d8a3a6a5348f8bd6b4c50c510231c7d9471161ec31cbb0c53cc698e91ae2648f86145d25)
(br 116
(k 9 34 0xb2a2ea78c31ae5ccc688ba5a43c5953b13b44c42d3732a12b45d7d4a48128e1ee574d286528e4b58504567422642c6290726e18e53c968f717644c3090747c3b90218a1858d1524ed4d035d2921e949650d2959471f629c368bf27e0bf4a53b0c5674c69022d4528a90ee2f48190726ea297518d5643dc9493f2d218a858af16940c5a8ac9522ba8d98d25a2f5252da1ee2ec6294555434a4ec8122e4acc29913422a4b695529a5a5050328c21b45ec918c521e2462647d86d26e1fc5391b2be314428ad6544a44d8bf27e1dcac903114ba896ad224aaa96d094a26a687b91359452853a0a25a3dc1684514a4fc8994d2ca8390210225a24479953594a690524a44cba9692765b51f12929e2944d9470ee4144a50f16e4fc42894a3e5d4b69692aa2a4ac84298a41d0b129154618bf20e27c4d8772b255481902334494c51454147b89490a252b282294e48c4a4a514d4b40e96d15a09a548c916a18a4c862bc87b91f216564a297d20a68549125094494698cd09a1649d06ba4a41441)
(br 72
(br 140
(k 8 25 0x6181849d24a39c9f86d2ba38d750aa2d41ae48c7b8e74946d96d20a1ae9a8cd2ca3a84e8e329c2fa928d30344fcc90cd47c5e87524c668bd0da5145158f2ae0ca82885aea0ea4095d1c6073a368283119a0b4a1a923cc275251255f442c6384e9ae3cd350b51a66d93235cce812a5a3dca2949082414524cd12e2d49293213a338bf0993cc2749291e56435a47c828ea51452c7196313a414ae812a3eb297d1031a630c9f94b22639c5fa6a56464b6a135470e307524a1e6ac83a8f62164783aa3612c668669260c41d45128a325b51461351d5750811545e83a89a1084c87393a2d4619251e62ac6d87f17a2042a8f72b44d42b22593514e42ca49451b55f491a4a24cb381512d5946b91f1b632489030875125564498b29c624a7b8a1b226a52d29242853c92a8e62cac90b19a44c5652b20a24aae846d4720e9d8b39c620a1b6668bd514324b30b6a8e5749b88135c1ae9691b47d8d)
(k 9 24 0x1fc750265071fc43c92a1623eba88594607741c8f8e70628da6a24a2fc6d83aa0e43c8b88f146538bd830a92718e352c2a8bf17a44c478cd36a45ca3a8a179495550751c511b47caa92b2264c9895941d4a490a07f24a2268d95b1ae514649655e54d04135a1d4f706714d1ec4d08d8ea3dd8d04d93521635c3684d0823347529a5f4b69652aa5145e8c92240ea20e81a4a5d43d879a1628c4293f21e634b2ab20c8af22aca792316a26492a6a554a692b29256c8998d1c63dc5e95a1171a6538a911f06b8ab264518a741c618fb25623d0b19113446c8f9c61927b8ca8bd126324128a310f29abc92352451c41d0b0c6216698e310b3ec46d1723e2a48518d2cac483dc75103216bca4a0da1445e89d902568c88129255e4891790d30c742c73a4a13441d4d15243cb29355652d0538ea0fe8f8bd2aa1542698d29a40cad8e327e3dcac97515a595050a28838c233424d1b146858309c639c29caf0fe11b42d1f09909941c47d2522e3ccd69591c64150307f2167b89b1353249d))
(br 148
(k 8 25 0xdb13b44c9a9691f6d68c51a623e53cc29252dc7395d2868988f29a36cab8e329e51c548a716e1c68593f1473dc69a360933dcbf11f22657446c46d650c555d4f33a2c69a8b50f75ac47ca30991ce9d92546446ca18bf45c4d44655d2264ecf30a195a4fcd71570c7534645130c34d45f8799ee29a968969a6232644e70bca6a4b53b12d6144d4569ae8789594733a5f4ae8d31ae4ec8f88da1622e9f88fad227e9b84ca6a4b41b6a68ad0c28799a11f4ec479c533a334be9132f251c1328caba23e8785ba6e2be5753510f35c31cfb41416c3684d0d26149698933a53545)
(br 140
(k 8 26 0x2b22baad8c71ae5bca3a4a24a9f91f2ca1162ea47c9909941c50cf30c55645f89b8d71ce5652516551d350bf2ceb68495575649b95328e28c919a140c958b70c224cb291b23e35cf708f1e62682ae928abaca684368a3276ac90a6346d4494c52564d46b99d2de2145653f28e47cc298d2ca5b426ad210318a4fd352da6359116d2ba3150f15d286214b499126a294286c8aca2dc45c4d2da1852d095afa11429446cc520e2fa9288396a2ca4489a9e63257513b51c42cbb0c56d430c4d25a6354503fa8a4fcb498d2ba564268a292b27e575752ca8285488d851a3e4fcae91256cc692d20a3dcad)
(k 9 38 0x2b4112669030632fc134f33222365187529635a718a6b3a23e91af214d1ee42854b3a1b49a8a788390f5347515a23643ccd09d85b1345d8a50aa1b46988f0ce6b45a8a30441166691220e91836ada9683a8b2a9a21e56a562364acc514d14d43ca78b544c07ba1e42d0716a40d2d56453517056a5a46cd0b122de07f3dc0fe6d98a42d5910a0f322e21d5920e5bc3b93b2aa1fca69352ec5753f13b31c29c6da3e2dc25c538c72aa2dc8393523e2ec9f9ce0e7564c30a58ea2f2a391f27e50c5b8a92aa53450d3b4b469c9d91f14629a7ba3620631489ad218ac68d74941569289725a2dc5385b93658c529651ae5b4aa8c21f643c30d2d0c340c798e716e1466985192d24ab494f12335c0c742c428d35e48b92315a39ccd04b492a1648cabaf216e6291720e39c7190312529c6b99121c24a44dad2da554c896936c276a69ee4c82e66da0e42ccc93b3145502216a289a10520c4538a917e928a687a21636862a566d4c690f56442d690e70d4055231572dcc484d26a46c228a52ca1844ca8a0d311f1fc5e5231ae31ca59574d4da95b10311f18e9a97d19a6281e9793dc314495795141d424c8fa6a8589d90a07f494a2a5611f31d4d0e75557509b88396b2d258c668bb1c6674a58552ea042c994ec79b4e44c3d9910aa2dcb48a30628d9454d45d5552b22362681895abc93f10a59505))))))
(br 148
(k 0 0 0x0)
(br 80
(br 208
(br 76
(k 8 28 0x28e4bc939331491693151f15542c0c55e4528c21b425e30a1e2d246d131792d485a6a0e925e25c611e629c5b90b18a4980ce4988b31d0511b38c5bcf71336441fca78e32922d495871b4a634b490b1ee2f4ccb1216f2765284d8da0c25e8d316aa289a8850c42f5b107f4ec738d324c938c50610ec718f71462365b83d0da5ac79862ad2554ab92b2de6444d5490613a4429b15941a6a494514a24c7196d18a594aa9b16141a631c3683d2463dc498ce10731c08ab49493145a43d10347c34d0f66c18e9a8f720a3a90b09aaf252818b6207519c1d4c514a21447d050622f2d88819d20ce7b90b35c24a3ab0a24a6649390f2265ea7a27a42d17)
(br 180
(k 8 24 0x27a1074f48b2da29c74846c74af21145d8c53129a88eab20e2ae874aaa28ace836a921032ac8f0da28c638d72e63cc9594b36c4f96f13b2b632440ce71e631c4389f44c5b8fb17a47c41c35d0311e1f6af89b16e9989e93327453c53d0746d250a797b1564cc41d5d15d2964eca393356452d911c6818a516e2ea8d9652aa4285b85d9570a75152512638ce08b2b3a27a4e892a961ae749a93225b48d95545c13e192a29355bcd89891021c4428a735a644269650bd4f4ac90315224d0b0a73121fcd896b22e52cca96f33a27aac85ea923ec1889f126514aa95d2162750f)
(k 9 32 0xda3dc4fa4a0725e83516a5b4ce89d1d2554c69350d28c207390e8391b146192858f703b36c2d464b4a216aca4a0d72ac2111f14e3148597a1a54745d85516a4cc4e95d17d40c859d20bdb4a57c854144949f06124c0ea30a6aa482146989f12645c798910d22d51d18a5482f47b11e42cb795913e205450a909d17a929452da40caa8c55d4022a0a34d3d24a615b1085714be96d2aa2b2ce8928da0d4128b528a2f4ba83247b2746291b26a1884f4910b33dc858e720e2142450528a43c3488166438c548690aa204b70e220e2ec718c521615434d3341c41cb74d42940d09d0841c48f1462ea79882a6e03493aba91f2a446d6b0a555cac95510a0f322d3d083a6a47c1853d29c2a4311450ea21451883a7635c79b620c20db49c91a7a244e90185072263dcb592326655c1096d2b228c3a91f075245750912141853d08390f4f4e9062b4a244879e620e46c9b8c52a51d01848512244d3d031d274d4314692da244408751ee47c36889a36215751355545554513d6c4b5b320438af4d4db01a39c4f8a5042164369591021d4629b128a0c4aa8912d424e3ec4f94b2ba2d4afb4a48c999452164d5491270912062ac69a7a18a3593317628c5381fc8747c8d8639d2564408b7012b328585587996e7b81d9b606121cb507527c2be6d8f32165149d8229926544f93513d31431495790850e22ea548b722e55cc692b25e5548294916a3a591)))
(k 9 35 0x1e6c69435e4b292d2262945aa3a1ae85b6255c5b91b3b267435d7511d5b412860d795748b85249992d6c48b90b0aa1a54d11d4bc5e95531229e3a84bcc527a0b9902594799031761267389f17a0ea96a3ac7827aa79652266994a20e28c8d92f57c27a97aba10a4b4bc896a3e5948b8958f31263144bce34f4128879465b84d91b5543154909e903474ab82529e3148991b20eb585b8539e625a8391b22657cdb071a3ea182aa16b485352d042a0e36cab8c725e27c738fb14d634879b51072dc2147f09a11314a5348531a55c799c6b484cc7504a1a8930c73dc5e90b085314624da97904a3159d2866645a9495640625a52d29242ce90e306d1d438c5396d21602d06a369ae3ec9990306d31409471176575690838da4b5270b4aea2686b8422d25284f5751c62ea628bb2ba1882ec4f53c2cab49d222613d4d18926628c748aa0ea5a9594d436c998a716a53cce9273124e821c711071072467d88ea3628c10736cfb2163dd4f14e0d34748515945c24cf30f32d4751d24881ae40843c870d646c6d99d0f6388b71462d53510f564d898901a29c8b829c4d214488bd1d2548214638931223cc8b96d13642c208590d21c45b8a54f4979892ea5545e9352920644d47514d664107214db2a505))
(br 140
(k 8 22 0x9a9651653dc918cd14949c24d132ae634b684bc498b3156132429ae1ae5e8cd17e216698859867353d0859328f91d0bd5642ae7b86d92f12f3dd3311627a8194b21614e1d50f0618a71163a9125184cc214994bc5a8c309a7186b9332b614e2469998e14e5f8e708f34c2f44986ba5a5650b05fa861266ba2e27a25c578a326639cba8a747c31c6988f9327181d49959c1ee4c84c85324c3547c7542c5a47f17e22c7b849b0a224ae8a71c649c8e97511e565b50d8a5a524ac8a724ec683a96a83829cbf08734c6190b0bf38c2fc474c31ce8f8619661a6939e636a1ee4156524e19aae9772be4bc9193f2264d51b041d2305642c990ae9321d48715a46c7388d9861867992f1a52863cc71a4e5649d)
(k 9 27 0x47c1950b2da2f456ad22f221640c9924636c73a6640c1fc85a3e34c5f8ad44c5e59507552415436ada2f2548514d44cc4c8a92065756316d099a169a94e03621e898851350538da4ca3e46ca49230a245cb199a2ea3ccb492f2c6083a7a4bd1f55ccc94b1130e947d330fb13239cab92f1e62fc6690548c8b92b236a78aa91f21648c799c60bcaea2fc879133325753507520e50c79a3e2ac4f4cc83513e5ac5a86d061a6a2692334a818af1ce214d88e349c1d29999516a102bc8a7564564f731a1491b4328851ee2d4288bcab21e60fe8f8a709346c4cca19c62d2978798d2af2ac8839ee3a86990718e4cc5e8bf0a317a8f88fa5e10a598264a717ea18a192f45c43c5f97529a1fc499869e8328850da74a3a06183f5e48d98d34a6649795d22e414ac8a71d4d88b50da28c1285501a31a2888f1352b48914d10b2b48b8e32962fc2d49917a28c41c9391f256214a791d10738c42d3317e1ae518ea3dc1c4739121f62369990323e29a858a68a22b45ea922d247c879491869e850d6911721ea693d54c35ca691b23a3dc8f98d1b542d2f0698c499abc96907535c8e88da661b6a782695a4bd35026435cf72662fd075e45e4ad1f6236618bd22e4bd230a6a0e5949a93d1a642d590d317e31c6b89921e3ec4ccdb29274a5a05186a0ad49cba95d264828a5a1622625666ad213449c5110b4bc49c4c94925e5dca59bd2d28d883ab214e2bc598a30e23cc738bf18655c9791b216565034d49d))))))),
(br 130
(br 102
(br 88
(br 148
(k 7 17 0x246368792ccf73ad331a64985395e0b64586b8cf28c24cad08b1a448c4911b52429c6ba3e116a084d8b706933c69891a3e61823cf71ae26c2b4a723e5286254316e46c468a928e294499a214a2d214eb28c32263c8698d712443ce307923644ccf0d334429e478d208b38ca48872b511)
(br 156
(k 8 24 0x7190722c4992f08b3ac1d64596e1166987b83a9160e4ab1a6939152424ac3b93708f2cc518a111226e838959c64bc2a4cf2f60da558af29c3dc19e45a36a0888869a366b8514d30d32ac458ad19e46c9585d9ee55c34d330ad10e33c2a88f0e22a4979c68b86b84509b34c5494f11213e568c10d723c8d8b31462944984d9c61a6458eb44c45c444eb30c1367585b0c12ec0ee4795e22c50ca708f2942ecad0eb2cc3dca90af38c21a6baf626e46cc317b28c38cd30ad11e1e45485992611e8d93b2dcfb)
(k 9 36 0x45c859532462342490d07d93b2dc2954321a38c8982b52721e8883894d2a443453c47d0d2be4ec7946d790fb4bc17649c858eb236294558e322628a9b8a75e50728a568ab25e0f46b8450a62dc5787f2e215a369d90a21545e4328e31561454d2ba0a28f2bc8621422485686d18645c9f92b25e7645592321c4687218111e47c3699528e235455545145692b2464bc069171f6554868711a45183ac548a69f6bc917186444558d715e764c11456444358904ed070a949c868752262ea88843c8d53444c490e334449cfb0ad1a57934209393b15cafaf21a42097522e7649f92b5742a571246644aa9895940d491242065286a69272564cc839a11421249d91f15a2949b9752ca514a39553224484bd4520e33c6b860aba3ec4ac8ba6655c1dcaf0d320e2bc5d8c311628c5992f2165bc6b85693a5947da3e0228af16e47a7e43c5693323e5d438c759470922dd451752753111f2e638cb893115e28cab94d182aa83482255731e5cca98d123e5bc52a9a4ec5b9310259c62744f84729e4c45b8929085990b15255ad22de194c49a912648c518c115a444ec9211565f48da2a0f6156838eb1a615e41c444cf43c8f84d9ee19e2ac2ad0723ea38d7043a222224d8af23e34c558f7312234a706ba1e4985984395a1fc6b94f1a47d826d0712e22a7b8cf14e30c878878c33ac498618d235c15e919f647848d4315a51c33c71a1e0ee83868a221127598112224ca30578cf31229c6529a54a921494445a4b688b952152188b4a8e49c2bc3509a4788f95a1441245507d8f75248d1110e4234b48da22222e568eb1ee29a4454906a488348fb26e49c858eb21a3dc8d8e20692a4a50a95e433c719462dd41)))
(br 109
(br 96
(k 8 24 0x16e1ac448930fe2366b87b2d64c494883a3e126a58838891261ec75a422524dc5ba164585ba1e266578a293725654cf709f0f72724a4570ec2bc7b81a4f727cab8b71241ee53c530fe5583f8558a916e47843054956499190452ba3a826d7b15c858559891ae25d1b07b2251713728a5b44390b12226e4f8972a226c2b8a310f46c26cb730c2f29b9452662467b92b1594c435a32a2a11e2bc6b89226e8589fb1216e1129193329e4ec95afa11e6182886947c498998f72ac35d53189584fb069242272c49792221e4a293107ba6635d2910f30c26cab1292dc2cc5105d2450d)
(k 9 31 0x2744e4770af4ac3c83912b434a7abe23632d43059a8632ce307915e15e348e20f23dc4788b1f645ca286588b4e49b0850f623ca50a188d23c5285710a27d0704928c0b23f8870d246c5198e0c245c2495a15a4e4ab1332b24e43687d0e22b55112114e43c899a90d21ec9191f0e24dc8d90d15a8589490b13a6840d327ca990b2b446a661192b46130e62435c8f9f60d28b83d8af14432c7509d07f5f48692928a46ca506141c16c578971d61fc909550e25a4b095714641cc488d1f6ca85693725246c6788b9261d48693b0ca1a42b91628646c4648da2e43c4f887a6e21e9485691b4e42349730c4e451aba26646ca186906927c838fa24211a2497510a1e4539391ee5449f99526e41c67ab213913e2145690d2bc1c86928414e4787d10a2bc6794d08f0ca4589308527c234a311f11e6189ca665d9125047b22e43c6b89d08731c4447514e0b25185713e0c6618518ad26c18e56a1611e3f88d14211b2b4a50b32ac1641fc392160fe3c8a10d411a50d4914913e2344d8ca428888959415249d87b5841a428c3aa223885690f14931c5593114e68428c8d14a22231c51872624b0ad221e1a444491966ac8568a5156838538b495aab8888c328a5048398915aa685694310f28c8387f1362325289f142214a69592249116e11923e1ec599452365d42e84994e25c85857a1e27ccb0499963893711f28c678534a193916c12ea28ab13a658af11562408aa791e2565281f541464174c29195c40a6c49390f29496e14323622ccb0fe55c2bd1f30a4dca293f13e43c438cf1a447c2dc879968384788b90e2448c88b0cb1262e91b08f1192bc6525207b1a4791120a422c5303491e99853c8b27c504349452362444487920e3083c87b29c07b45c6914e28c2489f33c2748d89488f174b72b4a9))
(br 103
(k 9 32 0xad27c6984794e42c23d1f0ad41c3d89b08f2942b4af10b11f2266194611a2b4bb0a357430c28a6189723623cad29e574445510c331c4649b0c327c464a311129c9885689b25647c5188794ea4851ab211129c5151f41c1ec5188998655838d0f14e21e6390b11e34c7b8a32cc910a510f14e42c3289b14138cad10f22688848a0e12620e889561432228ca2e2349483d8f22925d8af2f23084504f922122718f718e1e4618a72522ec5793908f2948b04894e2ac499290a6124638a49462ec9c90715e114348fa2925645f8890a54849c92911a1243c90a21e3dc5d8a50b21664590b08514a4e4a295929a44c858f21844492f22e22e5784ac519432ec2ae5da2e514388a71c68384e5071c642c978a728a524c70771362ac468e314e47822879112524ac86912610a528a321623d4f1391891a4ad2845b98b0f61e44489f10e4649792726e46c948531ee5245395a1165992311a1f42ccb715642c24e458ad47c47ca50e30e346c6992723e4783e94615a5088795e16e45c47cbf15e38caea0e15e38c5591b1462ccae8bf44ca9)
(br 97
(k 9 32 0x23625c459590c648c8797e5342d87928624c1accb0aa1968b82255f22e5243b8225615b49c937234465130e354425cfb04b9124d814e87a366984a50f19644c7d94614e23650c5f9a68f88d9292b24dc9987722e534a88528ad2364a428a8a15a3c8612f2434a088f8d346404d27c9b86511621c5d91b2246942c2462944b88f0961a4eb1f61962e8274891162ac4d8bb12e3d848aca44c8b8514eb22655432cfb2625043ec772a64dc2b5292f24e5570449d68d865a3e27669a4e07592224c8b9812e65946993113632cbf1464dc8f8b306943c3c9791c4514869152622ac9b9392f2464949590a72444796b08f3ac1127586915a8785591a2169187d96b47cc1044ca521a3043e887292156919f64a45f8a323e43c498d30a3274af07113650c4c4d32324dc29c878ad0e2624a591b45c4bd510489d62b4389a923645ca0846c91465270d344c8f8cb0922bc949394443ecb70fb15e434565452e21245691310b4a48a94110b464a48a4945252878878b744412e8781e48d252888a512224c458af38c444bf3440fe7591722643c8d9790924a4518b70a49d6574ac917252484899451462dc5791f24e8c90b1f64e4c7)
(br 91
(k 9 34 0x129129156252458ba0931751b22e23c604652a45c4fb06b084b085500e446a72d09712140c82992b0822b89c8ca4dc7d9070d60e45c4452a42a84d1362141964a4650ee41c4d84d23c7908d0f21487588d2524cd110ab07708f3ac558fb29a6148a9072a40c82d2fa58486b122c223424c5d17eac82a4948ba2ad190a70ca2884784696615c328ea1523ec439171241ec359655040d6c494d20e2bc328792824646105d2ae1562662b81d91e1940e4baa5625c358b5a0e6582793912e21c5586b13343d3b083a7257832c7f0cb6742ccf71a628c358922e29b8fa07f32c9d95a31c0f298945282464ba8590ad0421dc2c8621f49493a27206e1fc5d0c20d4a502bc4e9235c48c90b272504328b8b0213923d8905d31286823c5d594196758930934cc878a312e2743ea36272534a0b0a2769b9521526044354114a31c4e89b0f214810845164248750a20f2468852223885484a4cb15e26c5d8752c26048a9ee5443c94520e4641e4ad08d1ee5048b9072324283dd332f61eea287f22e484b48a321e52815cb494d11b2a4d342c4cc4a4d315a558a28c2a824ec2b8ab2ba584a894d2421d4428590a2234fb11908d0ea1f4be96148424234c594a5590a91214a50d0869ee276948a9304565370850f74a4389450ca1f4a087931cd1)
(br 82
(k 9 29 0x4e4e323e48c839a922646c559410370a2b5225c149965a48991b2a45a50b13935c888b318e3ac2ac9122250c8f84891e18c2c8b08e2604b889b196308b49512ec184af1661846925648c8f85911226c899a121646c758291665c4a9117485190894a4465890479963dd591330d2bc84986111e4ac898eb23627226ca79962cc568712a242cc49792841fc4888917635c598f228c2ec27caf21a27441c5713635c6395321646c8888d0b215e558a30ad3ac224911392a4a085089c98e15e6b9664582ec3d9c60cc8f90f1363ac2249f17e43438c570bf54c4990b1ae0b25588598e2365988f1312441e42ac9144423c4e4e32f21dc8f86b18e26c559312b4a705495e22c5984ea3607f2a4ab1364dc224bb17924e5388d8f211e8f89c84795e38d170a91c62b5690cb25c2bcd71462445e49c989236639593ec2327190712128a8d9591521593122c885ad2544189710721044a4512822a43894532cb08484cb53432c8b87b8f641d431294443dcfb07d996448a09292b4d1)
(k 9 36 0x29d190fe5e4d891511a534989512924dc898af1764acb485f9c634c24899848a6e42cbc9892765a4469172565349084908d2ec57a0e58429c5085f8bb15e1244691e42d2f0a48a72c244ca290731221ca692234c9388b092484859172f22351b06b1071a442a7214e15e299961491ee31c898e32c217e939312a234c8594d2446107f1391232a68384923645c8a92149ca48611495b422a83aa219685893114284858c72321d4a3090a4624c959152ea5849c97107749c2e9410ea564bd8a32165a4fb0cb03fa0e5d43925e292b68932c22728891b0c25446990b2d21d48c8590ba28c478fa0acaa25087b02a1241a52723626c3a8932d234c8c93a4a423211748c8f2bc2343e87ba2e2bc41c9f12725e4b98505d26c234a113a14c4cc4e50748c38c8ba8265869a1617e4587b8af3ec23ceb0eb08f32d1b0cb0cb46c4b93b12f12cb307b87f32c9307728ca905f488941524b2961244c092129a5444d8452265a45d8cb1c611e699312f21241a5390693ec5390b1164a4ad0f70413ac4f897146166bd8910ac9f65089313614e45c4389724624c4d8a32366584cd2717e26c8daf2124b68578cb464b482b8cb2a415e65a260ae8888ca1614e8380e4eb17625c578cb08d3ec2fd2310e2662383d93620e8582b9521464f8a60853dc978af2fa44cb28ad2169488391114224c5791722cc1022283917164c591b2464fc4d88f1661848d2921f48989313e464638fb0cb2a45f8719222bcd1)))))))
(br 97
(br 135
(br 138
(k 8 22 0x27a0ad2cc2224e94e7585989244c8f8bf13612b264b750ca49312d658c9191726626c8993723c274d70eb2f42565b8c79222f41a4231111e45f85736c15114b5841fd590b31a4991364e8551ae604b68ad2626584bd37364688b082ba6e26e6b95925632cc10b71ae4d4304db31c50cbc8d9196564cf08895e15a29ccb0da1844d5810635b42a8bd1512444d84c92e0912b47917b286164a8a6231c5a42bc9919629c639434bc17a29ceb19658cd90ad34432c4fa267185b8688d94445693116231cd3)
(br 147
(k 8 24 0x364b59b27598216ca197908f484a28691a64cc568b5a3e2bc564a29352742bc5ecb7089484e71594c454cb08e74a45646c8912964dc999a91625e4988891ae4a434a1a1120962949931215a2e8b296e48c1321a49d4d4274528ad48426a4caf22b22c24c9791825148f9134a423c949a216127452ceb2464eca19b22529885149914a3050d26612322c5e8d115a2fc2ce7594e14e6092b2624cc85ad62bccb12915a678c70eb13d17b4a4a894313528644c34a8a658d291327a6c8a2a1a252738afa420ba1326592317a3685995e1ae63873a6633c98a5e2a629c918b08a717e1fc2b8ad1574aceb1ae594b68c711e23e998aaab24c4264738a89a635caa8690f2a18cf1514dd11)
(br 75
(k 9 35 0x2522c24452b32ca695319d4eca18d71c64dc4785ba36ae89b17e222302bd9621b2898af13e22451826e959322dc949a20e2345210d111a6088d8d92424a86593d112364bd13547c5349a8c11b628c9109b4c444c67a5e1ce5285289d0b247c3649117a182949490912c43648f91e0b093a2c29499639c688b318e23c71897a2247c9903c922988888d20e32942956d46c364958c1075ac2528d113647c988c716239cb709d182126a2807a5243452ce323623c890910e34ac1fd6114a42c479372362dcdb075a5650cb18b39ce4dc538b313633c4a4db12135c244c11495b42dc60a6219e638959c6bd8518cb0b321a7382b9360fe6d88f18e38c2951b44da304d8bf2445288f0fa5244483290d11e46c4f4bd11214521ad1aa231c33932254294e32b22e814a4c8bd17e2bccb19e14a4dc2fd3538c4ed110c11629886d96e8b8588710b2584ac8af12b1a41a49117a2222e8c721625635c9910b26a6c85451136c4445791f14a24c5896e13236c6c9820b750c9793b18235c898a311e73845d3521a42c8995311e484a8858a6221654d2938d95)
(br 165
(k 9 24 0x11e11e21ce323e45c6584593629a89857a761166b8264a52924e9330a493215a458d15142944e8af28a4d52909d28abc8338af0b631ca71814c450c6938c9515a3886c94e1d6299450cf25638d2f09936c8d86d8471a25e4c10632ee5e55f0bd0c665838a6608e1748692939c4449798e1960c6a196345c5e414cb31626b836452a222f4088a70b62266394511146c298d70d732c1ac638b13045dcb68c728c9b09f10e1ce538479b64cc36d371331240ce4f88f38c4a4cf0db1164bcd7053a8a33c6ba2e2521945e8d115a514248cf1c665845a36468525451453049196d2864bc6c9592c64ec8b8b5863b465e4d714633c99a161581a45892244ca68159ce0566b89f06113e638ac8a71d6bd96112321a31cd90eb2755d0711c639c75894926116678d70891545388711723c4c55f0cf46c18c8d83399655d130598e22e89888915a26a5898226a0c6ac92928c0e318d43584444c704ca462f48892926222228cb12b2112608184d724c2248893a1666c93611631c174bd1625ec9d8a32b2304758cf1a23650b0f42b4304b1196174514d1145264868e30e723e2c66898e1f4524bd0993122c4a516d26a51863885932ac89e84c8ba2c44a84995a34885865a222b45e51b25e28d290e712335c6389b19e565130bd1ae1843494d162ae8738c74cc4ec8989791e31c9a90d2ba4ccd912311e4bc9582d8ae31c9e84ca16162df9510e74cc2b4859c636431d3518934411a88ab21b635c9a89f18e8b86b92f1821c50d2444f)
(k 9 28 0x9192925645d3d099252a484c92225288979113344664a68d92f25242dd234d4868554d126a9084caa24c431ca69311963443224c94aa29c623c50c692f22fc2b49f14e2ca5884887929491848a6a42c5b8539a61ce86815a699621f48588d916948514a52f22c84898e32c2946094629a445590b1a2232c2c959182244d10cb14ab0860aa216235c6589f28a2a2358b70b144432ca70912f439c6d91b2163f87398e4c84a8a713223c9995922238c8993518e6c84f48f28a4c4445292765e429d432362423486897e15a658870a72f42524e87d2dc2dc689772462fca688b1221f4d902b48b0fac48cf1c6664268d70e72242dccb17a29c5349a9b22343884693a1322b49108f08b32c678e717a1645386911c4449517e528c2b78194b10ea092468590d2624bd8bd2b208e2f4594345296549a9110d127c91894af65442c50d0bd23c7185e98e4c81ea9a58429a6390d3641325b8c221a46d1310d0bd28c1a4d91c6514cb1591624480ca3e9320c4a88b32d23642655913d29c2cd1313e10d264a307d1660fc9e91b1b2b08792921b62344f9232249d048c4f4444f92b2764dca290d27a3445189d2455d)))))
(br 115
(br 147
(k 9 33 0x15e196258b11362742bc990b11c411e2ccbd92b50c45847aae256242a19331962e69b8fe35c3b96e19650c55cb713c304464b72b41dc264ad0b723c65868a1a2ec558ba0cb15a3f92909e9a8658d92fc564c9a26bf9511664ec9487b1165bc279532be5741fc5695326235ca186745c2b454ca51d650c4695d15e4782bca51c445c528f22ec2bc559822269a88b8962565b8b10b11829085749911e224ba86d17611e58a1a2fc1fc459969c86599e22e22652855a424c44856b1394d431cb704ea7a8c8aa8bf0a52664794313912cb98d7176a985d8d924286886a5221a4e48c93125265a5e2862ccc788b1432b51f0d103e95e25c7b06b56c2bc8f0b314c32868a9612e58843ae62a61dca58cf11e558bb1431371fc6394116654c5d93625e50ceb0d907164cbf0a519e2fc338c132c594b695a2822fa9c84ea8655c9aa560ad29655d132a62ea5f98f28217e31d2b1132bc6b84895726e344a091e2567589599e2ec8b1411964a423d390d12568684ac99594978be90d2522c43b8c7176304458951662b44b95513635d7b10d4c44dcaf2dd11)
(k 9 29 0xc10992dc4551907d12f2cd3913552c9888ca525342b6afa1a29aa285ba421324345b8c132c12e26a864bcb78bc9b61c49a91907f2a6a1a8a5ac5185da7626626663b7a2de45863b0e176b2895b0218e4b8a1a9628652cc8aa22928688913332c12e8685191e4cc5d8a5a52266ba858d6b31d210db12f4cd1509a95134e575331964a4868d74451f13611928c9d92b15e4c4b693511915b4e4ab9592aa638468975744e54b1392aea28948aba324d8bd92f53455c5796f17e25ca59160a34bccb09ba964c54304ba8a22a97abe2a25ac9794347c13a0f65bd3729613c238b391e5786d9266dc4d5152ba0fe558608ee17b4e49d94b2ba5b48894323e55ca31395141fc33a5625e554a594d1194e48f98e13a0ee5199699a2614527255cc11562748691318e15a88860a8621a388af94326450c8f16f23e2fc2fc898f6156578a698e0fe4648f0ad0642ba8993919c1828ca6e176a185bc8f1394dc4e8e29988993728629c3b8d728a47c978cf52c2b48893617e23c8c8afa2628a9a93b2da45863860a8a26c8c8db2864b89c94b27626c4e8609569084e8608bd19e2b42785b1ae19d4b2724cc52ca532d1712b0d12dc55c4e8a318223c345370c72c63f97b12f1dc1825da560ab67d6d4844ac9b8ce4f456818e9c88f0c6274ae92f1262eca2abe52c50c971968b84b8cb1469a8b794518e89845c94891262639211464d89b890a5e2744d97327a504868b726224456899272a884e4c71765445193b24216e305371262ac4e8cb4544844d5450c72dc28ccb47cfb))
(br 139
(br 125
(k 9 37 0x2ec498ab1622744b8db14a63cb989b0f6182ab87130228a5b89791e15e8985895f48cb68d7057a6eb193b17a2c6568afa3e15a9a8137365390b62f4b18b72643c89d122344568bb2da42c4d89714d47cc712f32c4e4cf96f11e13a9791f52c564638ab13650c9d9d218e276a291f34c23c7485d09f1a45589b1261d44a9350fa164529590f234c308bd13a25c48a622623a69c94515638c638d104991e31c4e8e336450d371312164d49d9430ab15c638e35641124e99616e69a42176514b194b28234c488ab26a3a45893b17a32c8faba26e1314dcac89193d2e64aca5ade5784c93a4ec718ab07f1b2638568cb5b44ed1f1ae13a69a2a0d28870e21f44495f19c19c8f09a52cd924611ea18aca1a2464a8b114a2164844c85b10e1e4cb1410a528ab092b2624e82695a13a1dcb70c125e2945886d0b62b45b9211a612f6249d4ec0655145587f26429c6d1a613e6249d1765d45955f67c14e3289195e09a4e4b733e275570af0ad2dce908f26c2ac6592f2f411e578ab8a71a248c3e9b211e3d8578ea274264a516e63a4e13657c26e534d92942f4970a563c4356d12634c24cb712732c24d2313714a26cab8b731d1b)
(k 9 29 0xd312b32caf88b42c9987f18e2b5451434e44792f09d2bc5f95b24610d2bc9c8c112e294ab92f14e23d4b09d48426cbb22a0afa1a9c9610f25144cc4453931c15e44cc12ec18e569a615ec085eaba0c21329993a1332bc63a962624b8a297e1452b46087512e488659430ee5847485f1365b4af8c123e13a9896317e8a8275430fe2dc3b93b2e631c538bf14547d2136c1332fe2b44b94544c4f92b34cab03e8d913223c528c12568591926250c9c8af17e434748b718e1fd272a614e14e25cdb2ca4446c8b18bf2dc9d92f18e8d8939131b2216749390f647c49ccb262196ac9231262bc50d1133c14a2f4a6a722829889d05b89b2ca1e44e8bf36d5932614ec08a19162442dd210e94543f88a92e1b6ae84d90b52c36d1f2761b68d88fa8a2366ca6e13658c48c858bb1562448887514e304c71394542ecdb03f4ec1954313909b52c8b09c94a2c45f8e20b123d2113934c09b2ec652dc1169c8d33a423c9d14513a65814aa292142c9e93916e48c4dd111ab2466754308b2fc5fcd312132c9da3604897a14e4cafa2c427d110e929446d6721a2ac3a83f97e176444444a1a462948f05e91e222558bf26a4589d1452865b84f8ab11215c4e88b07e2ec5fa7614e11e5e8c125e2ac4c996939ae5b89f1a22c43b89d1b223c2c4bb063ac68c90b1332c6a19af15526a42c9191927a5358f0c74bc31cad04da728984fada13a4b8639161572dd2109131e9884bc9093161c4b95326e1a4a188912222c588ad2722ac99a8a12b5fc978b11162b4931332fc2dc5f9334ec12e2fc9893925eab88f32c31ccf1631365fc9e8cf2164cc468679211b24e5430992c625d3716d2fc9d92346ce3))
(br 143
(k 9 26 0x12749c4f9d24bc2955719e2748894b16632c51836c519ae2349389712657d1b1374cc4788c94e14e5689b9152bc57c9985b12e58cad95329649c9792319e6381d29a93b11227431cdb44c5394312648c8c9a6132464b70bd1ae9088d89a89a9b644822d1b2b65b4b19350fe4ecad08f236699232d60774d456a4e2369080826995a49cb71461ae25c6386395a9784f8ad02b9122dc8d9161fc278b350c2b46b8a730428c8d8b332c1946395d29648cba93511b55c4d52111b4bcb585299e54405db7a6d87f12e275450bb35cbba6e14e34c949412ae5446792123d1942c1b6ab8859a648ca593327649c8a93115e958485633024d4bb93b28254ca896f26e25c9991528a1a6939a222211a35c69a364d45152f23233c5b97e0e931cb195725e4d43a49715e5745d98f1462426085e4748f225c979891455a45193b15e34ca896e163112574a89134dca593b2925051507496e1453a4ad1b2224608bcaca4ec4789d49c2bc9892732c2ec1dcd324c16e24c6986894aa2a5205babea292f09e28cb789711254c2b4a734a52cc48d32da45416e94a4e24ea098f2265251b15748cfb)
(br 147
(br 117
(k 9 35 0x4792312a24427447ac2274659430a513a46c792ae2349183289e2fe959192dc27495086932209330e9244d904e96e1884d09511e60825c5391e48d1104915f2a624499111305730c10fe5d82948f2ac23c248752e618c1d89511234c3c8ab032504858478a7156064859822564baca1962945b088a321b25b8950e24e4444469821b4438368ba13a448444a728a1dd3504c94e32847a462225d8ab0cb09d1e43894a4f88889d1223044484d2be2626595a0529210fe2ec772be4797307927cc70ab11e58823d111a41fc1dc5398e1f4279291f650c598891965e82b56718e65c8c8c127a63cb286b0d21dc5d89116255ca58fb11254c5e8ab4bc4d41ad5728a13721a48a6657c2748c9961565e92927213a6981c49d36432c74b4211e4e44b962111364490cb1d43a4b7048abe65c8b0bd08b2c4564911a62746d2fc16e119274d927c9b8530f64f4558bf2562543b86d0bf2244885f95a1b28d85692334c9c88d9d21325e84b9622be1b48b09f2ec1545b90d3053b)
(br 153
(k 5 22 0x57a725549593d1d256c4d9a65dca095f28612c528b717e55c919532764bc2ac7f)
(br 125
(k 9 27 0x7f03fab257cc783921a4e49d88f2520fe23cc7246608538bd4bc688b113a25e57ca50c72b42ac63937252274ba99327629d3508f13d28a5049c98e50c979d22b24549884a4c150ca08132aca4650c3e941276544434c193b25e6ca721390fe2cc992625049094a1511554e4a1a4612cc194b2821acb08e224256856a561554bca59374d42b2bd8ad2a24f4bb94125e4ec4792b1372764bd353a4af04357b242578579621342c87933e31c749452dc9b8d12bcb0857ab252ca193d28a28a5389109b9231dc279b225c23cd72ca242176294d912326e4f45eda31dcc710b5042c45148aafa244b0aba15e5ecbd07728a97831caf25e42c589892824f56715f0a52dc9788d1122c45e83b3129a83b89c95e9586c93a1211dc95a76ab859d5717d29c8692b2822dd1b0a88ac89a1b29d95e1e460857aee5f4cf8e908919c25c5d09914a2b4b709756c23d1509d0abaf6538d942c4a45590d0f23644e85b2b642d2309917a1325289d0ce6b85b8d746ccb)
(k 9 36 0x42cb093d232234948cf17a6b9662ac35d2f2e6136b28afaa62165d95703f0ec35c19ca5182464b99392a63449f09f176a185e90e2b45385e8a732c32c538ad2742942242f45893216274943136216479ae2a63a8859822cc5395925c4bc2f45289a9b25950b2b24e49195f1291561eccf2225cc48d432a62b44f0659ae2c45396b2862b4888c10d74bd4b05049089b2e60fc8c9310f215c9e94a6b9351622ecac9391824445686b93e10b1965eca596b35cab2464dc7709f09d32c4b8ad2dc57c364cf4ac27c1d22249489b12227cd7242304bd28a166658294d7122514b28b312c5b86ba1a296a18ab13a48c688b115a4ac8b04b9963445693d26e59c9597f2be22c5da762223649c87f13a5f82166c9371135948894319e54c515191366b93d27625e6589794e2fca0847aba27a9195f16e4ad1b044cd729488846ca54dc2653910e26c35c9f11330442c8da46272b29730772ac5d87b1733a45389d1a22b45b92b31c5783a4c1863a722d69593d0cf50c274d721615eaf8bf13946d1309d514539212762dcd3))))
(br 155
(k 9 34 0xb71fc38c9715544c4f9590e32bc988718b75142dc8f14652c2ec3581fd3914946ce322a5bc9898e2765388d99e0359312326389738c33d1b14e2fc9b0e32c6a18478978bb19e2fc4b95529a5bc4694b2524c41fc364bb5445751b0a89b2a2a265244d8b735c1af46422697b3a29ca28bf1125642fd232f62b4e32de1acc588d1d24344d8cf27695817e8d84ea2a5ec919b62dc9c89f11615cad92f0fe2bc678bb1b2af86c8bf16e276a28a325622657981292534889632ae9a84bd491dcad3261c44888db02574c397b2de176979350ad31c8989733c4f90d0771b227d1916f1763a4d70c729c2ccc116f2dc33c5b07736d4511916e9d9591464cc2768d97a8585b83fa3633c6c8a328a3046b88f48448c2b55f09aa460e3554d928a2fcaf96e26a5988a94e13a0c12dc4e89118b4bc5995e2666c9450912fd1906094d4ad0d17f07755ca59454ec1391465349e9412322fc4e96e3048a9b21b2348a498e8d82928dabe48cbd0b350c1b25b8ad2625249d8bd0bf3a4448c12862ae4c52f242a88978639331fc4ba162de4e42928597111224446953146ab9292424544e95d1822c416eb79152bc31cbb2962164b85ba8629c8f3ac57c3f921048d310b228cb71125d8eb12e060a461f45d88d11e60c58a721d695863a424d4484691125785794e22a4f890a1a1215644889d11e6c82bd394bc595290c752411a9097a1152bd3b063aaea2863a9615e898518a50d923c364990974ec5b8bd35c2dc60c5bac65dc5198f1d625cd291317a50d1b0e942cfb)
(k 9 32 0xa32621829088c94a18e9a9111213ec42c57cc748c48d151132164e8cf1772c6514a098f2da26c7d93b2468d85b5a33164849597f2be75838c773ec3ed6113a4a48684ad234546795e1f69d9430fb25c3ec1d659c2d891b0e2ecb995e3ec3d9c625ca98ab11e4396309742ca282949889113a54d512da57ca18a326a42c4b9452f68989c89185dd4b464b4859a2a758a9b2a58c908cf14b1d6a2874a62272af98e1f6538126a591517661ce319e25c5393b11a44c7da360529c64a44e8ab2f650c6795e3ecc58294b397b2bd132621f64b8a72c642ca291b32c21a0a525d2128a3ed0b2a214a899431262428c824d0b1f6484bb1211829a88da462a24d4a30bb0fb28d3911b4544d446919346b989ca7a44442c51ad621a24c8992122248c9c9152e627a8c98e11b42d4135d2f0488b391329245423cbb2bce335e52c9d97b2c6514af94314e42c8da662362a21b29c8aba2a25c4e4514971d24552b3ac2bd1314e11946c989231624d4af91535c6d8cf1a226c6997e2be10d2167d87d9262364b9734bc6983b9b62628a85d9c6242688759512d24c49093915a6588da222521f69c95e4cc2ae758cb2ca6043c871a623449da4607594a4552f1a28c871973262344c710b1f6748514972364e4cd95f12f0cc2d9332e623638c4ea46604638d33643a46c97e564b7)))))))
(br 107
(br 125
(k 9 30 0x484892f44a8b11396044f8db12f2365282d0820da14a949325b414297a62236bc9450994dc536244c9411ce2365893b0a71953911b55c46d430b11321e48f03ba722c88dac21214e50d12f514b485893b4a44985797a5b8284a32762145b51b21651549091976214294991b64d43f8931a4272868bd34c0f25b85d942286699692c22242dc58a361a49d049cb70435390324544996e5791b14a5b4b12c20b72bc99079164348890b722c1948512e27246cd31c449c9b89926a48849d1b2a242c4b89b13d48c18c5f12627ca69152722545087f0e24d4294a315e5148689d1a66c89f848d1b49c9a85f0bb23c2f47b15e5ec2649f0a136c4e8538fe17a3887912234caf90b31c24e4f9350851164689d0f7252264af08613a4985792e13e538ab88e08913a528991c422c508aa0ab49d0b1a604f8a6508af14e34c3898e1423f89489d25e738508e72ec2bc2bd2314650c23c551a61c48587f14e24c5d9b224639ca188d1261fc4794709a2646d8671e42848694d26a4bc57957246544ae8bb12946c8a9210aa4c49c82094a2f4b496e6583d89dada15e4ec5ea6222c5383c9262dabe87514d2724489491565423c850bd46c4c4951291745089191b2ae174aa8a12da4c9451211232ec939691462bc1e458a6e6244e49d8bd4a4144590bd46c24c992dc27c9112924e16e16e5188912f24d2127e26e8a89ba2e7384e537352624b48caa5242c2150d122262a684cada13ea9961113514db09c92924e919530ba29c48ca131cc1)
(br 139
(br 105
(k 7 32 0x13a26ac093d0874ec9193a4e428a6ca825943d849cd927c264af32a27a748859565b84e8ae0c2168a78e91a41f4c70aa5b4a981f4d92f45a4a29212aa4fc8d85f0c619c4390f23e1e43f893116448a6a1a09331c559361565d84c8cb0fe1e49093923e4441699518e154b689b1262bc5d94e1569882f4ab24413e5b97e0af2ac9c92a0bf21a749211125a40dd451222f446c4e93207b2f4ab08729cb1)
(k 9 31 0x13f0bb36c8d83299e42ca586d8bb2bc46c678a523c2bc9f04497658822cb9a365e82ec4d96d09236d1b2de49c29c6513e19646c8f0bb42c868c70bb2ac4ec858ab2c4136195431b6b984fcdb2bc5fa5e4dc8c93528e54ca190b1223044c83b0be21c2ec7f29e1769395f21e0fe32887a762769f85598e18273843d1b21633c6391e276294af09b2fd6318c52c184bb0caa868d96d2622444e4b113e2aa26c4396d0b14c431d4d1228884d93113e2c4450e219e2c47906ca365b89ca321761a4989820f641c18d1b13e31c4e8850e22dc7d0a10bb26c5790d29643c639431222744f86614a2c43d8c117a47c990c113a2fc878c713e2dca69352627488d86c9561b27491911215e4c98d11a0cc46c1993a19e8784285598e5e8c121a6589c95d13219c2b88711e2429f8912960af184478bb0ea464c713927e3f85d93f2348790d0ab1215b51b36d230c109b0ca48431d3926250c9d97a2dc29d3f0b71fc2dd232a62745f8b115616e2164786513a32c364c72ec31c5591122a48c8392125e2dc4e54321e5792627250c488c113e39cc48a11622c6a988caba4ec4690d13a13231c3f95d1822845889f1d22353723e4c4ad95529a28a0bd4bcc726e275350bb5b4304638ab52c31c50cbb0bd154318b119e2727483a8fe17631cc10b79374d423d4328a4644e9b69f85e8a50853055f12f23e33c608b12968584448f116464638224a117a658710bb3044e86ca1611631c559322727485da629388c9111354bc31d390ab49c464a52fd13))
(br 83
(k 9 36 0x13a1ee528ab1261d646d531762326986cada1324689511b26c49ce921e33c33cb11ce19685826d4502d1943a9820db16e43c858cf0ba24c7389b0b7304189710720ca58a8a1322c9850994643a88514c3040ecb111e182329191b25246d8aa18e5081048d90f23e4644f8d90992ac55ce727442ca994349c2753506a4e44a8c10990e44484cada24c274a12220e9274608610b45144a981112064b1099196304448a11d44283293508f1d446939302524224db232434638aa11a36427c991125e88a8b0a522ae8f8309b22868c9390bd4442f51b0bb2341146c8f213a508951f433c39cc118e48aba04d962758a113a2953125e2861533ac9b11b06350d0b11e434216609261268f88d99e4bc21ca31ee11242c4889336c23e6d95e10a30450c3687f10a5e8af0a621c519960a323642cb727424c3195627647c93875a362244889f29654c5790b34c4bc5589f31d4f4f49491122a224b094931e4e4908f726e1a6bb96d2a24c44d887a6a236c1846aae5ec8c88791b54c3dd4b0db2a64ec87931232a18a1abe1b654d4709d91a51d2715323624e5995608d50c59a3e1822dca18d324c28e2ac448911628d99e0b33ac5b93e19647c4a53b39c17a2dc8b0653043048512e236558cb21a2364e8a29762764f446ccb23e2252715331c194498bd18e275570ab13e69a16c388f885a364e49f8b72e63dc47cdb10f29e49831c458f71ce4e443926659771794c42dca18e72369d88d9561291824993918e2327b8ab2364c4eb0db2864e8588eb1ee2bc638cb19e39ca311b1531762982995632d2703fa3627e7583fa1622a2952f11b33c3dcaf1ce434b305ba7e18c498bb15e13a878c734d6b)
(br 69
(br 181
(k 8 26 0x2528788984a50f2f4558c25a4c985b90f574534748561324a5450b7226534a09451ce5a439d0b20e1d28f8a312a388790a524443cd90614444a4c10b726e428a297613a23e5190b0a34ec5991314f22628d3746c4d5512945b8bd0bd44cbd90d2222bc738bf2a257c698711134a451d3511a50c3c8e927625460a7209ba223dd1f28413a8992922239cc98ab166226759391a64345da620b32dc54cd99832c6858530b730433d110b31967383a4a515e898244bf19e274838b71d65585e89934d27)
(k 9 30 0x2ea8d8eb11b27432c8d886a3e1d688830a321d2348d313a4c8a591b52447d691572ec1664dc939991563026386119e2eca5292234b4af250cb72be1343896511a6846996929233c5f8bb2e214545041c93847a365294513e4c87117639c2a9811271f469a720cb2bd13083a364dc858a08c7a369d88db2a2369e8b7afa23e9a85ba1a24c46d112266c83dd410a52ec318931a633c5f85292244c9506d95e2cca111f11a34c7911211b514938b73041826d81e96e87814a4d961504c084509a1d45d8530921b44684c8b70c24e9691191e426cc105a1562f4650aa2723e93d17e225290225533ac4451b1352ec18ccb0cf2cc264d314628e898c08d32fc284911ce1952f44e5113044a4930911321a43044b1468c8750e722243c899b22364a82acbf2742e2132599290c634c4981905a504c08c092a3654510a1d45e86c8fa154b712923e52c7b8a32a2146878748c128446d110ab1328c89d91b4e4db5749086c8be8a194a54c4b83b05a4d49d8871471247386da6e0cb50c9f2f4132318c12dcb98c08b726e46ca28d9122254b18ca4341ee6d98e27411e13c4f8c62dcab047a8647caf08d9b22824c8cb18e54c46c8c89f2524849c8b7304a30ab0a346cbf0a50db2bc5b94119e27c428971ce0ec7b9432161944e8bf2722ac9304e9b213a5589512231c5f9a6a7839c39d4b2864ec869392a6a782f4eb49c47d371a62ac598f717644d31))
(br 152
(k 0 0 0x0)
(br 76
(br 181
(k 9 23 0x60836caf06713a46c2b0d9122598ab03f34c25e5789d1564782086921a2c436929236514508e73054b0af14a2f4609960fa43cb701e90f52ca30f21192dc8d8890c65446c8bd1365b43489518e3f87b44c1a4931361ac9f8639564ec8691918936c18e26d23156434f714f3042c5450d946c6583f8d934c1fc478a518e3c83f8b728c464e74e42943d8529b646c858870a10eb364194db1965e84daa616e4e85e87b34c2dce706397a32c5089d16e4984e8da0ee46c978b7232234274cb11e558948f21432748d8f718ea2815e3b97a488c216e0fe759132be39c3d95112652c236598570a64bd3f1ee3042f4c703fa464d85b95627648cd311f32c504978d316e16e5589d23e26e9f8e72a2584af14943c850ab12f0c7226558ae1aca393b0cb3dc274eb0f219c8591f0fe17a738478bd30414a7590f1ce42c5596e09d34c2dccb2f61b49787b1ce2948995318e24460a8a15e2ac858b72c444c8f8772cd27)
(br 167
(k 8 24 0xf7123111236348a58fa1112dc578c121a6c93926c4b8364b70b146cd30c11b22143c89726a4ec978e71b6a993d48ca593b23e464979351d65bcb089715e4356d07d2521b68da863024e85b89d2723dcb68db12e304a98a1162498478b70f22744b8932943644e95611f1dc9f8608c627ca595325e294558971b6a285289f1624889b9231564d4b68e72a22bca58d312e3dc2dd0f1625184fd2321e2464991f2b614a8d89d14651448c8c9561569389f1a66382bd430c715e91857a5215e4e89705eb0223cd30a124c7386c88f2f61ee638af2ac294578e70e736ca30349b64a4c10d313a0c6558c7514cb)
(k 9 24 0x2be528ee26c8d8275452dc6d84e92e5842dc9f20e23c2144e8e916641c5291b16e558498fe246518294eb1ee1352ad2723e544878b32862dc7395e2c44e4558d915e2725b9a61961a6588a54a41dc1dcdb13628c36d950690ea589611352525b98213a0f25b9231ee43c369111624e44296d15e09b1a46d8b73042bcc71463284e8af13932c515292da2969a9652a634c60a3218e36cb288d2a65148896121650c9b89b09398e5591b1ce0eb4e4bd85989d514839352dc5149c8ca11b2dcd30534a42dc2ac4998e8c8fa1431662bc7b94b12e24cd90d931ca98aa8d928c46c8f93d2324e43f87b8b71361fc2b90a18447caf20e10a2a68d90b2ac31c434af16634824ceb0668886592e52831cab21a36c9f86ca3652ca28495b423c4bc55966488858bd9452dcd30839b21b2698c72724449f0a51663644b8a339c2dcb109f8d346c2cd1921615562c2953915350c3f9a926a4f418d6516718e1fc74aea55d2719328e39c97ada27e47c57a760faa897aa086d84d89d2c4249570e2194448559961a66c84891e1b68787f0349825088d92a1273644b8791262442787f11e43c8f8c131c2cc31c6d87f32c7d03293634c4282b9662528881998e18e25ccb0b123c31c31c7d182508e707f26a464948190e21041e86510a244db12618e3097a0b31f4609460fe13a42c8d9d624e3ac838612365ecd307d2369184e92943c48c698ab13c1f5390428fa5e8a30d91465084a9621d61fcc12dd5d)))
(k 9 44 0x8c926529b24dca98bb28619424c9516d14a4d87129211a749290631762ac2bd230f621c2bc8f2a614c898a28ab57429e464a524c19e2eca126c32c9f0da1424b8710559422eca08db31c6989a9232364548895f31c858572864ec879111262148f92722aae9212a2164b096914a2166c87494f4dc27d1906ca364485295d1b244c8f047a862763189350418e4f88f1941b6a095e18e1125d88795e505290bb34c0cb484bd87b1d229e8391b32a5ac898bb1d6448a1282444ab2f441c23cd90285072f45598e1644491b19e3a49105095e09223cbb2547d06595e2eca30a510a14c9489502f4d928a4846314a1b22bd230a1254284a30a224cb4857a52464364591f41f4d32dc15c5e8a523231c46c3892313628c4b89313e39c5b9b22ac4a90d2525984e42ec9ca361b4b5942246578578a531cb09410ba1d4b49290ca4642c82dc639232bc5988d9764d42823ea6e1265581d07f0fa4d8a10921c42bc5308d574329b234c2d2544478ab21a5841c8e92ca454694388a14e4249190425247d0ea234328532ba428b1853c5b942214519610e23e8d31661640e865255790294e917634ca89611461c49a9190ea144738b307110a5b8ae9422ba448fa2344893a0a53645d8f22723644e416e0ae6c8d327654da9574a893512625c2e8652c215d2ca584a8b524542f49f3a46648504226ab886cba229e3c8558d96546a48f1151d24e90d0a14449085789d4a415e2ece92222dc869d136a4d4aa915332545410bb4643a44d4ab242554a896120e1948688f2325043cada1b21fc1fd1b21a23c328410f234c4b929282468388d91441d2ae8b23e841ca129239c638ab1b623cce89f12e1943685d2c21763c94d0e22cc8c851252a288a14a3645789d2fc608b1)))))))
(br 117
(br 125
(br 105
(k 5 19 0x53c4c85491e3a4a3869112244ac8d949c2747f24244ca69531264fc578b1)
(br 99
(k 8 22 0x48c2ad1b1562cc4792328439d5f08755c5394915e9c88d8a69492aca08e75b425255af61ce3d84c8e327c39c9d11b2442f65581c96124646cb2a4e6084c82b52346cbd1272262f4cb0991564dca08e72a65245ea6a27e2f48a84d8fe1c49385590e5bcaf8b313a23c5794109b14e4f9d213e1423041949f29e55c5e85e9d25dc57a461429b827d3315e4dd0d0991828d850886182284530852ae3d8909ce132a084787f2cc5949c94109951c9087b38cb7)
(k 9 30 0x488a11524cd2f1323a4ab97a286609332860caa69ce4d44389b14a2ecab8e92c2ac8608962da4d49c8bb1d255c4d92603f89f2ca5844a89b565392862ec3dd2f2ae3a5270c12725843388729a55c528e91134bd5f050c7f48553093a72a3843a560ab2f4a98990ab07f1474dcaa95f2862c4a989f2ae28cf73042ac4988732e51ca78a51d294a462fa5bc48c9c8af1322b4bc8e91529b8918fa2b2b089f0c12421d43f86b0fa4bc5486509b65529302294b705e96e16e548d914149c2dcb10b721c2f4a305550c2dd3714f2ae284a69392923655f14a4fc2fa361ce55c6c8739561ec3048928e22c3e84ccab12a27c5d9422a474859a262365693510e25c52a8a08b0ee15e48d8f2ba2bab289904596e8d855aa61ee9f84cce727c24c4d9b2236598598ab26e49c4fa266085d14a4788d85b91b28a52cb4a5e1765785e94a1129488d96225e4c857a7e5349c85f0fe25c479c60ca4ec4793f15249cb28939b24d45288d97a176578e92ae51ca713a11b24e29c598a295715e24c2bd210aa5a44c5292dc24d530934fc2bcbb0b725291982564528e743428646c39c572f51505b952304568992761fc2b2609ce5141525b87b15a1d44c89f28e1a49893a1432dca594d2ae28c9093315f46cb08c14341ce4f91b2942dc9495e2521ce194b689f4bc27d272624d455ca521a5848da261ce1ce93a2a1272948691b25228c4998f48c1322a45992f2425b85b95e1ee5d8d9112284194c123ccb)))
(br 83
(br 153
(k 8 22 0xbd4dc7386392928e39d0b04e92b39c86a860bd4dc60a9e25631d6f12b1ce6c817694a6e46c6384613f46c430b70e927454d370a631cbf0b723c7188d92b34c63d111b25b9750f62b41ed571320f66083d8b129e748c707b15c26d530a523c55d0b14f50d270e705faee39c4796e38c8d8bd18e6582595e1ce46c9305882ac334449d83f996232bb85b9421565d85dc3311e2f465aae066a988896616ea18889a642d2727e24c718e727c4a44e4868653044dc9918f24265890a621394848d17713927d2715f5fc5dc65aae2862dd2b095982cd8db09f142638568992e257c9493111a49c4889d18e4855315715e5885dc7b1622fca4a367ba1634c3a88f2224ec498608b72ac5892b05597aa9869aee1ec2749f08f52c5782d9962d62f45788f2e61e49b98e0e92ac4f97e21631c9115531624ca194513a4ac5087d11e7385d8c729507)
(br 181
(k 8 19 0xe716e11e39ca389b13720e26c8d8bb2dd3f0bb36c2ccc72760ee46c8c9111624ec3d88738cbb18e2acaf91124e0a13048596620e6d85b9b251c674859652e63dca994922236d4305e8a64c4e71fc46ca304798e27e838e724c49c5944391e1566393b34c50c9d94714a65893816cb134c9b88397a60c718c713b36c1651908d9c67b8a310739c529312fc2c438cbd17e4449485719634c6393128e5780ca5eae639c8891521614cc995324e0ae2c49089115a27432c9915e23cb390b34c16e5e8d350c1b2a395326e50ca293110e1fc5f91122a34ce30e32950f)
(br 195
(k 8 28 0x1b63a4a393f22208c53d0b05b9468796120e5145150d13a0a6478739b2146438a509931c21c469562866589f05e8b74fc7b85b8c11522b45295343c5886395e2ac2ac5f0c723c23ce724c42c638a30c736c4797716229457a6e1b22866d8a317a31c5591914a21c4f97610b54c9d90f2be21c65a4e0be24e1dc9f0bd54c1e4b104f95317a9395f15c4985ea1617a5d88f1b62bc464e718e598438ab21e4c48c8f724e5dc5892b16e0a6739831122944f97e08f26e41cb722243ca985e93e31c4a4638b7242858b11567184fc2a446c992864690709d4ac2a56512a0be5682d96220e4989f2dca595315e08a454a19512965148688f0ee24c4f8af2426d89395615a27cc710f42cd3)
(k 9 27 0x2188716666c198e31763f8bf10754c98850962182558a50bf36c32cd30ab31c4a4931371451fd0b2960c14dc638d314a32c9891e2861ce9d95e1a1152838bf16234c869312522648a93e23652d111212523042bd311622cc3b9071c610a9b89897e2764dd1543c34c34d432ae2b46093729646c4388f1762ac34d530b757c444b121631c34cbf49c17a9a8b328a4a44a4a291932c4dd431d24e4508bb9822869f8a1a2221e34cb11594342ae9f84eccb2228788797a51c2dd3710d3045150713b2ec6384c91136c8c8c29372a62f4608bf39d2b1292a61074d54327c4e42a68ca0e5589d89fa8655c7494b42c36c5b9192da57ca18ab166154589951225f4a285b9821b66389f9262524784a54743c4ec3b9a6272454af9192926a49e9452da658878c74451b12b0911522846c95726e41c2c4c14ec2850b11e51c444bf18e1ec2ad530b750c5d8598ab2f5275742dc32c28cbd4a460d4508d9821949305b9829b860848a164783ca1a126578858879964f860894926a983f9b6274264498a531c28c9597e20e2dc22c51aa64c4a38932565144a83f99631c9d9c60f73046387d11e1c6858d913e1fc46cbf26255810a3655318e55c3b95f19629a4e24e0cb2dd9b2924ec4990b2a62bc364ab0af31c49cb134d4f))))
(br 76
(br 101
(k 9 27 0x41caf10d4cc4991b15a31c4bd2713653c48d0f1231474ac9a9432765449484e5232764a5270711c6878a7a5e18e998b30870b324cf709729e4cca52f42baad8a393525226c4982993948c4d50715546c51d2b1f4a18a78b356441c4ed272ae434478ada36a08bb96529a5442a2ad92b0be9389ca464d4a18aca820c81fd4103b83f87617c48caf1f43a8b315ca18ae81e0fa199b32b613a108a0ae62b45e87a0b3246d4a5e25e8c8939412b61669789720e43ca517712650c5295b2324ac9d9410a557c294f720e18e6982095b0a62b60cab29996e37a38c9984794a16c3896e294a4a4622c348a315a3045989390e4648980f0b316e1f887b0218eb685bab20b734c7191929622c5288721e8381f88b4ec2f47b04596e1dc2dc9310e2b4608b30b723c639ee0a54d499919252614458b31ee2968785baf6524af5ac21a4cc9a86129e1a68785f1c621cb72ca4a48c8932824bc8991b09374c49c9590f11215c4986d0fe2a46393615a3d8c1514222598978b724cb69452865ac5755111921a5289592f29e8784ea0e2328985998228c2cca110e26c534195452b423c2cd2722627c9789b07f14a5688c982638899332f4e7)
(br 99
(k 9 29 0x1260c63e89501f94213ca08570c25149b11634c4e4a124e34c1c8da0f44b8610ae1ec24c4d8ea3a44285d2321944a9562164bcb30b70fa1a4af04d95620825e5b95e4443c85f07e27c309572742cc4e92207748c899330774bca98710f242c3d88712227c719411662bcad07d2ca47834cad11e42c9491923615a9f85792a0ee2e9070ad3dc4fd110911944287d0a12ac284c110727c1f4b70ab16e5b48391b1a642c8a9352525247510b0a126c9304795e2b45b89f274db09d16e1667b94f0acaa64d85b9331fc49c6302b5270c26042b87d1269c91913a53497a262265ec2b5191669b88983f9272850d13742ce70af0872cc838e31260e4164850f61663192703f26c1ec3b95a1e40ee3f8b31225589709b1c623c5353f28422c4a83384d9162185916620e2b89d0f21084d8b31190b2284b70820fe4a89d1221e55905baae2ae73a1614f0ee5588b23648c3d9070c638c2bcb71661d85590b2822b49784bd1339c26c930c61ec24cb320e2322dcaf11313624d5713ca50228630a63f91503262cb38d307a25c3d8511261744289108215c328710af09c8fe5b87186d21c6d87b12e13c1b49312727c488fa15e284391813a408a508c207d38c4b8db126294278910f62c8348e92b4bd)
(k 9 31 0xb356439cae8b30f624c958d61d41d8a35643f85791253c1aa522c44e50d1225b44a8a111525648c5287f2b228629415c7d16694893a221262cc918a12ce54cb794325e5449aa1e2864444996112e27c7492f2a626e3595d14249c15cb344c2dd412f413315c15d132f4b991924616e868931dc16e15e04395e9c93544c4497a42ca08971ee43487a6e6c849c1dca094329a46537126256978952dc4b90f2da14c2f8691222c489843cbd27e59a3610e11646c309810ea2844396e2365185b8be05197a4cc578e72264553729a5248887b3642dc970a354c498b113e83821d0712a2b493843c93a365b8af34c0ba236574a588d124c11ce0b72cc57112184a485b92625c1265b9b20da34c4b949112284b10c10d225c738ca1b23e8ad14aa282cc3b84a96e608970349292824545b9b6579191621122c4650b741c2dc349b22525049c96d24e2c48a98112e2dc750ba16515e1fc8c9232dc9c8fa2b45291e04b27ca79232b21a427caf0f644c438890b72b46d93a02828da6e5b89f2524448788da5e22c489130a341c43d4727616e85851a960a92dc858b60fa27c4d83f48c48c21cb734c43c692f41230b60c65b9332521c47d12628c18c872820fab388b0b72b44d88393327e1a44f8511ee358879665e8952324345095e0fea28598d315e434509622462564bc9f96e44c8387b11653c858a32360fc6994d2922164d8959ee25e8789592f4d42948928a4344a8a13642f83e91e25ce305142ea4e4a48594d13e12c49d112a24d48c87392210444c8c96611e57823d272528682e8b310a5b9823a441c7d15a294ab)))
(br 69
(br 181
(k 9 26 0x609ce1842c8fe5243c9291d236c558931660f4c708898e578a30bd24e5b84653906423c2f5070962bca90939824a4588af16e50c46d071c6a382b4af29e36c8693b12141c938b716623c8c9ee22623c469431c62dc445071262744dca31620c123cb31071625bcf757417a5b9071ce544a29193643dc839192d25748d9271b24281fd0734c1fc488b71413644488f14639c1121d5391275848d8b73042ccc704ecf728e8da9224616e8d8c127634c9a9132c416e2186c8fe748229491d236449cb11c648c9da220f712caf0bd23666ca49971234dcab94f2de1ce7b8898c634c9d886a8e17a63abe15634ca3a0e12946c9c93b36cbf0529230c72f52713116e4845193b232444839ce24c578739ee6584486993a16e588a10a91292f49b9430a92dc7f0839527b8549c617e1525b8a12142dc93054a524dc7195e11e858d90c139c2f47194517e2b44d8d907d274608a111339c2a8af32c23c6d8b715e5285b8bd1264dc718bf0bf21c898a195126a534839211122448894912a26ccd9a611e4ed650bf54c1fca38ad1ee24c839b611e858e71850f)
(k 9 31 0x21a0e22ac4b18231c3e8a12c253443c5fa0e2543585e8ee26c8989191e50c41cd310739c5985e9d217a3a4508c11a6434a88ab09d39c46cc711e41ca18b30bd0ab39d394442f49190f27a5148c92912e23c3a88526a2fc4e8e91b2224548b332c48c28c918b31a6274479191f42a4d90e9514364510ea254ac8a28e7304514b10b11546396e18246c5e8c715639c889070bd28c5b8839a62368c85ea8617a7b9b620e2dca28950a92745898f2a22cc9c84a4bd3dc608e70cb17c6d8ab0c131c9309389f26e4d49d8692f4a2846c452565f9592624646c82f47f70c54ce70a92448692914a16627c932921ce49c2ac5d1b238c4f8f728624c5f0b11ce4785f9b628624e959a626e464948e742c2445285d4912ca4c4658f72ae5a4a28bd1a4c750451c31cf72bc9b9824443093b13e25c4995328610f2bc8f10f544484d923212943d0b13a574a28609560bd485070d78bd23283a7209741c5b95f21e50ca389b49c23c5e8ad34c23c5589f16e3043a8d31262bcc705687d2dc23c938b71366385b8c143d1b0e709b2dc0ae8793748d2b0a911e2bc489571ce4ec3b84f21e4a4869191b24c4c192725650cf70e718e55c5790f25620e44c6d85518c4e4a30db50c8d93b21648c6c8f71a62f88390f24646c9b8ab21625c479c621e41c7b8e712628a7488d95a17a2b5310d323c19ce30e90d2638b29313041a45b92b246579962462de8d8a386349c9d95b25634c878a384327cab891996086154b714928c51c6d84e8b14449b9210962dc9d9ce15a55c8d9ee13e2ace32fd4f))
(br 62
(br 167
(k 8 32 0x632a4d351c2b82591a16434c5b2324a4514699d214451ca508e1a6298548ba1a64b85092615234c5090d24e42c52af60c2b08548d31dcb70b728c558838d236c9b8578548ad93625c878632525b8db12925e74854a2626e3b86d8d21c6508548af34c0e225ca932c38c659210a23a45087727c2dc838e90a61d25791124224cab2f40d943cb70b749c8395321636c9b8f70aa28c3491e13a2a6114a112e34c9792b2261d44983896e46c7184e9965842e87483926a1c5391490d25048505e8d2948b8a420d25288f2d21648c98e0a32525e8a118e7381962e8e32561549f8db13631cb70b72843191112628c468510d23647906996e4a82ac27ccb15e5e8559d217a509451b234c3388f146274890db18e34ca185ea362bc8888d12a4647489d0ea23c91)
(k 9 29 0x2dc2a4d088f1d251ccb0a15c4948435891c62ac9486909e26c4b96123432c718f720e28c859131664649f0b74444985b89d15630844cbb26a464948e72ea5843a5111462348d90f36c19638c9b91926a4a47b85b2a4508e21a61c87507b891a4e5b88f21e44c3491122a464a49b208d36c658e921e34c890544d3364738a208d27233e4f91313636c4b8e92a42a4a498922a8389310710a20e748cb22428ca18b312e43c559ce23616e27249d071fc7389721e50883a220a3a6e3f9b25e84f8e72442748d8910bb2345992a28a9593709746cbd0bd57c9f85f11e1524bccb0bd25e9389393e20e2ed0b0d923632c93ae6071a5e514a51441ec7190b1a41fc8588710a388948bd11e738a186c9c64e85e85b996598a19073a43648590754c1642dccb26a4c48c8e7176498938a927e24ca990d1c626c464b30d216e5789f34c0fe5492924e4644e8932222ccab0bb1ee42c3a51b36c2bc7b8591a623c889191ce48a8213a0db246348d31664ac389531ce624918fe1444aa720fe8a89caaa50438c9f26a5a44fd295742c89125e2bc4791914a6387905b93e48c7186596644c2466595e4649591b12342c32c4d88f26e52d070b72d62cc7f0a11b24987392a2466d8528e71b6454909312824a44e96929242c9a91931c0d23a4c72ac4445495302ea0ea08b327e5c43f8c70d226c559a611e31c5789f1ce36cf712117636c738ab2244885b87f13e1ee5789aada42c3dd2322615e3dd3726216e938979531568882cc7b9560fe8da9227e2ace70a54a40725098e0a131c5b4af3a42bc4d8490e92dc508e30e71a52b2f533))
(k 9 28 0x4386932c5f8348852f424ce90da1d46d87195a1b64e82f46916e5b4d3093a2a9887b8bf15a5147105495a2746c8a515617e57855a324889890d1562fc6d8bd39c25c2b4549491554ec9c97e10a738e314a17a6c8930e72ec2ed0b0bb1ce7baa605f0925b4478bb28aa98af14a59c7187516e34c9c98e2264a454cbf10d3dc2fce312f36451d1b04d97aab844c9b13a2543f98e15e0f72344a95f12255cbf0f69184aa3250c2f52b0a9aa257c589434dc31c24cf72cc41cd30ab0b13dc698c70d34448f0c724611aa789308d2824fcaf0bd4ac6987b96611aa18bb15744c65d1136c2e62c4358a92fc3f86991e55c2ad3b49c52431d0742c26ccb162608a90b142c578af8f62cc6d8ad13a20e2c4d30c124c284bd35a0be6582a9312fc2f4c70b11b221a5487b3dc21a548b15040963c8c709e2fc234548be1241685117a1526082f92a2625784988f17e588a2a160f2ac80a11e2546087918e42c18cbb26c12a53d0b06424e3dc1e5592342885d0ea17e5885517a42c6c88228a2f52f2dc2bc5f8bb1222143b85d95610a2447506b2242ac3b9b20ee5e85482a51309642c93895176608b71372b4a28f60bb10a558792a64ac358551221fc3dcaf2842ac2fc8f2cc55ca79071b24bc9586524c2cccb1191562dc2b4f709549c5e90b31ce702b4792e21d5791561c4644a2a72176548548549565f850ada0cb18e348bf3a22dc32c5d87f21636c568bf5e44459926a144a09512942ac888ad34c4449105699d2fc6387510a444388d328632c3c8b74642ac1565497e3a42a94326254441ca10ab34cb68cb52425e658af1ce34c2685518e444428658d29481442751913515a3497e2a43888da522844645bce732c7490b12634c8902945dae25b8e71a62fc749111226c88d8b8a2a4c4909510cb112cc8e92221c4136428e90e26c86c94a2fa224cc951292234aea720a52a45b8e718e524aea525e8c29989f))))))
(br 137
(br 82
(br 125
(k 7 26 0x9793d45cb888b2f65a451893a6a2b4cb17647c9b94d2a615aa289a9451362b49f0ab12e68865897a669485691f17aa589797b22e39d3904c99612e16c5d929286548a326e284a789b1122443fa1a2726d86ca7e1832a69c873aae42cb08a30a127c5e89131c5891b)
(k 9 37 0x32c4bce326a4c4a8897ae250c38d4f19e43c6d86393317e73865a9a232b085d95a0bf4649107b46c26c390e21644cc790d944424e0d273a72222cc8bd2a25081e4cb05a274869310e246c47887b32548448d91c62a48d0bf0e332d791191074fc9395f54c5e45592f15a0e4a78cf17a544b099942c19697a5262404fa66216939526585597a19d23c7391f2ae50c4b89f1fc4fc9b13343c2bcd909b1ce6389c9260ab32c4b8bd2842f44b8f619610a879b614f20e21c468e712a1fc8c8bd2bca8945126164638e21e42c238ccb0cb3648f86599e6c46d9793125d8659660f24cc5e871a2e8883d8558c72f4678af0bb224a315310f2a4598bb0f68d8fa0578d249ccb1ce1b69b91712254c558791533648689d28a17a8d85084da7231226cd90b24a43c98e15346ca187965432c6caf21964344e9452362ac518ad1ec468364e32ec0c741ca188f5150b1272cc8b08b29e4d49f91729649c9c83ea1615e8389d1461e4a28911b22ec568b33a418c26cdb08f0be61ca391939cbc89395617aa78af0c617a4993f26a1531a4e34e417a7393515c2ad1126643c51d1b0ab2d697897855895a5e9c96b3324cc2ac5741c41d0b13a11e514a693510a2ac3a922638978f215ea88948e72a41226d89723638c7b03e98e2a25789d1221e48f8951122a4a30af18e18e7390b2862a4d90931b247ca690d1b618c549792161acb30a792e22c548bd2be2169797b1b21ec2ac464c71363a48fa2e2cc22ca291f5ac38c558db2bc4bc6d8e743c2bc7394620e8d849d2f23628c49c87a0e23c31d0b136999964c8b10858af13e658939450b24ecb4851aa29788517e55c8f8a2a9a26c9e8534e72cc26d0f0cb33c33c5fa6e1ce5c4ad28628a8689aa2212643457a7e11f33c4593b1261ec5594b13250c889334a441c86a3615633c4b94529a4fc4bcc70f62b48891b38c1ec0d4a92c4d1))
(br 87
(br 109
(k 9 31 0xa38672ca8b88d28627471a7e26a4c4a188a27e2ca6395f286cf8b497663427e8baf622e3a48894321a6988b94321a584af94d27a4ac4e52326a5fc65ac60bda728b94313948d570931328f8868f64a42fc8f93b28e57c9a94d1764a4748c130e564c69574dc22ec494d2be50c9d96113f5948689d26e2cc8f8cb13921aab87b2527d8889436544649c94727c48c9ba2a18e4c4b495723ebc831c9b88f1c64ed392525b48c9431a657c5a46396d12255c94a8e47d6b08a9f653d510cb26e434cf047943252284264c7159304bc8550a94c450cfb21a9c8b312222aa89ce1f64449892922e4647d16b16b29e9d9370995349a93d09aa9e4b89aa2a26a9fa1e0d22625b48f8b32b44985ea222ac2b8cd9d25347190d13a28417a2724c83f95224c9a8a1a2e5f48a9ce0a624cbf16f47c5ec8a93923445c46a1a60888a7e22e698a39290e74dc9c93e2524550f10f08545c4f97d252564ab99613628e39d3915a3a46989d17a55cc711f2221a444919252544ac87d1592fc749572ed33)
(br 136
(k 8 26 0x4cc4c84d98e5e86794224c4a8699624344e8509761565f8b31821a66886389129a4c4948a12a217a978bf19e2ec689c6272458598a5939304a189b19e1f46c8a59a22722844a87d5bc4b84649cab24c45994319e1f4564d11595b42ac98a6a1a2c684daaa9384986049898e9c9430f63055706127249c67aa210d4e4688aa266304458991a2519ce34d392765c4a695f2d2584a19552a21a641c3e933286ac8450a21844cd6d252344388553024c4748c115a22ccb)
(k 9 27 0x13317e2b47487da6e1c46086088731c3eca30c12642ec569c62cc2243a8991624a4d115929a2846087115213e4bc9d05a2b42a93132c4e4156839391a66787b13a4344688f09c93219e8b93123e43c9497a24e43d2f05e9a65d9570bd3040ae28cab2862b4ab8870f67d84c96607f4e451c99232454364d311723c34d290c73448695721e6585597e11e19e6585e9322c49493938d23043d2f1823a4bd19633c2444c9a21f63d86098939c2acc70639f63488a96227e8b874a624a42ac63a720d23ec2f47d8b31072ac4dd170fa738739a21663d88b8d934c45cbb0bd57c5f8638879ce6790d0cf13234ccb10738d591511ce18cca8912b22ec8f9374c4688fb12a1dc518cb2be47c979824fc2f4b30e745c39cb121e0f626a8b9a62525f89b12f31c32c518bf26e7190d4cc59c50d0711a434ca887a5e21e718e905e95669979162344272518ad0d141ccf0f64c441ca793121e4a48688716228cc110d2fc67c71883a6634c8793115a65831cd32ae4cc3299b162434b493745d4710719e4c45f9171664a44ace30e318e9c9572862ec5690d18215631c719960518fe559f619633c718878fa0d95649915c3ec32d071ed230e445863863a0e2668c8454c111e4e45489b13a434e716657c305510c71c6878948e32c41ec638d120e5f871a7e47c304ad054515344cf0c70d126257c4da664344b93f17a8b860a862727d8839d211e4e49989d27622c5f9172ec93)))
(br 77
(k 9 31 0xe729e25c83869a7e1f46887b11a16d29e3f99628c32ca91c620e5888b83ea0e0da6899e1f6988738b157c45c3e8852a6344b88990d21ec4f0c73042845e87d90a4c47491925257c598a311225c3c83a4bd2ec41c9112a1966885e95317625cc156439c38cc715933c589072628788397e1629981564a54719e5448797d11631ccb1221d4438a31464a42653d23c2529391b554b093f2a229e20885a661542aa9e9223027489ca866541228ba622867d97a2344a8659a222e39c9989f1a25f8738cf2cc0e941c718e721e5ac988fb2f42f4912162cc4b84c9465342cd430ea2345f87912aac8be8e912a2349997619606b31d0730439c1e4c70c218e7189723628c4a8911d22246093f0c72ec878569a21ec1ce8397e1d446aae2e86983e88393e6393f1292624fc5d82ed9f1a69c94d38c264b30bb1665886398215668822e9ca0e3a45d8cb21e28c6899e1c634c8b083a2e5f893a160bd31cfb48c1c631d392624a44c50f1324cc2ad0b1a22fc598b11f618e739260d34fc31d391b20a14e4588ad39c2f5550914649484faae1167184594619633d511172a61a65897618e0e32f49f2be998b30d31ce2544e4b31964c4bf0c73041c6ac93f34431d1b4440ad4a41ce949232f423d3121a8784ca2a2ac4dc9892e34c4fd170d34e427d3313f1a64a4cf13a1ce598fb12b12b43cbd93912a2da3a4ad22a15c5ecfb0a115a53c9f0cf4a42f4d317b39c5150b08f4643e8568ab22e1d45e96b1d29989d31c2a4679372a61d43089d1ce23441c91137224868b32fcdb)
(br 67
(k 9 26 0x2a45e8cb0a215251a0e44443ca10bd5ac32d2725e1968f8519ce10b1a4c70a911a388638f21424a89c8a92cc574878e71666c8b586590752c878558bd18232d1b16613736cbb055a9e1b68c98e1b62ec4a51b18e8f8a78c748c2fc465392a28885ace713a32c9494f1d2514549572be43c5d9472469384991f29e8586d91134c8b0bf17634c9396208d24e24e6594f146738a29b61129f859a1e23e49c9a929232195792361968385995217a31cd30cb2742ccb10638a315227c839852a25e8911b2514bc897162719321392323644f86d1665e96928a254658c733c3a432cab0e92a48f85497e17e4883e9a617a2850f0c726431ccf18428c21e234e72cca68658ca2fca39230b342c838ac9761ce588659161ce28ca895724c2ece312f0d61f44f93b17652cb090b20e32cab0e72b288887a7e34cd1056a6a21655863a32344469072be2ec5484c9c611e38c6c97a145465570bd2c42f4639a61822745689111e15642cc72464443f88b0ab34c548bb1d22c5270ab1762a45a44ba0e594a99271a22c44f8749a64bd3f1550c115a6d8e723e1845597e8b8264b48db2be5644492939c9f9571d23640ad32c7f08e23c468db16624c4f8a32ac32c32cc72f42b4d10cb156978a90a90d145cbb1352c42c4d312746cfb)
(k 9 30 0x4b91b21e254db04998e458770ea1ec1d48f1331b64bc8f90f0ee6643d88928411531cdb27c2fce303d9b6698d907b2a425e1524597e24e5589308f08b564c70c206e2fc6386129649d1713f25c41cd92f423c54c4f9070ad2f4c72642fcd113521648ca98ad11a27c8f8c122a1ec4b90f132344a304c9c65886d89f1a2598588d90449b68f86097a3448d92f3ec3044c85f8fe3ec18227c508b1445271073444e8ac951454aa88ba62262868998bf24ea28a58891526244588f5343455714d36c2cd0f045a324bc4d4a6a226049896921e638598869a2a19ce0b12b4509590c22a45e85591e36ca1893a0e18e749510c74548789ea3618e5188d9666784c8a92763ec6d8a3142093a0e5489913a4cc28433c3f8a327627ca9093274e70a113cab886a1e0ce2ccfb0b336c2a44ba3622ccb0679a28f8839c612e8b8e90d124413a6591109e57c9f89121e47c6d9a62540a148c8595655c8f90f0d625c2649885925243c7d87213912242cab39c458e30990b21e47489528c2a8710ab46433c7189f132498d30e736cc70db2849f18e46494850a721644442a4db1a42852f1661428d84f9c619e698971121b628a2a46927407b156ae9424988383d952468a30a217428d3308899e688639f632cbb145166464698bb20e43c6391f23c2342cd391264548c8512aa4444e8639326c8518738a31d23ec1fd172ac6c84b97648c3ec930974444c8559172726989ca360a124c3a49c89910a3648592923234c7f21e23cc70919520a1264c712f2aca89c623259836ca916631c4b88587191a51874a2e22e4a45d0e31468884ba626782a465a0e4542e93311734c8f84d2a243c948ae99e0ba4488b9ce1224dd35181246858449260032b29194325e4c49991128424ce913b15634c6591f2464a431ce912733c7391153c264b31330e931c738933ec9f2f47d)))))
(br 147
(br 87
(k 9 42 0x7a255512aa18e508a893a2546983a4c7504488970a9142224488991ec53d8b0a123443831c509972ae5dc319964f85594f2debd93f06c96e9584cccb30415699936839310ab1121ecbd05b9a6b08285332ec32cbf0ab2c4564658bb29407d53c3d8870d65f4b09631d255c9ea0e678838918cb1564853328e4bc258b114a4fc8f14e0a798e21cbd93f2c255caa88d1625045f96341c5b92b4dc48c31cab11e45848cac94f2ca5042183f0ab4bc18e559595f49f95541c588a52c257c4385728e1566788b14e4c49588f26ea585f4d31764849c8c117a5046896f1162ad3b0bb0cf1ed431330558d622c4da56738918bb2864cd2909ba6633c748bd13e50c9d869a521ce4787f1762746592314e59850d072568f8558d345c45c539471824449c94f1324cc4ccb71562ed0d0b71a245c8694129e5fc50d2b13a17a4785baea16ec686895127262cbe9551364ac5394f13a8389c8fe264274b31234bc488599b252c2dc3d855a46998528b316e2ad61131086a664646c94a5bcb086513a12145c5b8bf2be64c1dd730da1fc46935276318a59632a2564b090707f53ca0956266584a18a54ac2ac2ac9908c266c792b14c438a199e19e599967b84853b18211e7396126e3a44c9150a545c39c3da1a14a6386084b14c5885e9a62664ec9c9572422c45e89998239c8b88b025a660ccbb13134c504bb9172c26388a8bb1a6748639292768f96e16e25e2246c8c10a91fc2dc9932c4a85097634432c4f27e27229486a2e21c13a5b93e19610d4308e25e5e89c93627227ca794325e2989796617a7b84c4b72c5231231592664dc979352764aca7a72272738c727e5fca09612acfb)
(br 82
(br 89
(k 8 24 0x12f1f64ec5389f0c732c2c46c9762769190b25e8585b13e4ec458bd1762448c939242b086590d3a425e8599e1f63f8998e743c42c978e70ae2b455945232244588a90fe19c679a21ce33c5595326e5cc8c92b21a48c9d88b2723a56b05385398e7d92b1224646894127654d1b11b23227ca28fb47c2824ace72662ed430659a246c344a927e4ac2dd1f2a627c678909160d2a29231621165088d97a23e1a28d8bd1fc2646c8b12a648c4f87f1e44bc869221965d8738d91562444f87f1164e9ee2fc43c4e88b0f218e4d8910c62345e8bf1761fc5393b24646d11)
(k 9 34 0x738bb2169497d2de5143c8a921a0e25f8b707b31c4bd0b0e755c8892310e27c27cbb12e659830ab17eb184c8f747cb08e91392ae2ec9187f1d225cb091126c4591b048cc755c7393f276244448d925e29c338ab17a46c4ccf712313d2dcbb0ab4ac3dc9d9a22467491f162584fb09199639d4305eaf623c4d87bb1e3643b8278f20f72dc4e93345c9f8ad12212263855a561f63f84791613b2dd1b0f71162442787f17a1ee55a4611748cbb0c721c2ec9f09f0cb2c222c5d8ad31c9d9172561f67389723e8584bc3f9371ec4685710e27c6394e2c439c32c9d2365f8860862eca1aa619609b55c8da462ec5594122e6840991117e47c5399e41c41c22c7da462f2638d92824ac2c62eccb1f68587d93928a36442d410fb46dab0b73445885da221b217a85911176a98508cb1222f446c3f0c723cd5863a2213c364d10ce25c958a916e4c88394e1f64345891150c5f84e4c71222749787110742cb5899356444688431d250c9584f0b619c31ca74cc4e432d432323a4c796319e54c998b117e445171432a64cc4b93f17e9d88d8fb042a4210e6c99616e9d87914e11e4e8225212ec16e658d90f61a5450cf1fc5888697e176a989105097a345333dc6302a4cb25e56d0b2ae44431d0714e4c4a296115a2c45f91f2764acc197326e50c868479ce54d0f))
(br 77
(k 9 41 0xcf32c42c33c46d8728a4dc9fb1e52cd5a0e53d594e48c9952da455650fa544a589d25234499863af6484868e927e91848d076742668597b1072ec19aae0d488ca6e62c4896d1d253d2329623c31d2122a544a296127e839411a24f85ba8e13931d1108889d18e83a5619e4b842ccf28a55c9b92b0a64cc608971a25645d947222a985089999630431c991a258c1f4b711e364869560c741c4e89128e0cf41cab29c33c6597e4c41969e92128a4c4868bf26e584ab91125654d0f0cf12346c468ab33a5647485da2232c4e84393251c6889f34c48d730838d19765ec9099e1d43d97728229c4a93313232c4f94721a34434cad252274bf93f182a186790b2cc42c4ad1b17e1944e90d2521a68793128a2cc0a8ab0724cca387716e264539620ab4cc2dd4345c246478948559322f4284e928a304c713327c53cbf8e917655c4795f2166c81ed231fc31c972c213e538d30bb50c304b10c72ccfb0b729e29cac93f28e52c3d82588d96e1425d8d11622b4cf0cf2ac3f8bf13e2362dc22ca127e27c6089d08b574558991b231e6893148c24650cbd3ec53c41cbf1f62743f8ad1a250d3308b97a3b823d451194a48698f10e2ac156304a791e99867abe1fc3045e97e0c118c5ea3619e1eca58a6659ee286264176a18771f45889f17e31c598a091660c4e5530cb45c17a65a962864acd106319e5ac4f88f0fe5585b8ad0fe344fb0cb19e63caf90f11627c638bf2220a65daae42ce7)
(k 9 33 0x196234858d919e39c4445b942236548bf0a923c1b27b90727422c444bb2c4878739391f629c3a4cf23e4ac33d1b12f1a25848d88d94e5589e9392425142ad2b0a93ec9d89726e23cb717e44416e7d8689ce1f44c8bb19e63897a1e598838d91a225468c4593a2a4568c131e6543ec2ca7d96e638658aa18eb693f0fb27c344f7045a0e2166599e12f3ec23cf71a24445d96614f565170cf1f6444b108f2fc4450f48c2cc9189922245c5f8c70b31ee33d2b1d243c3a433cb342ca38ab20ea98858cb2462eca593b28e104a99172b63e8bf364878b325222c3c89d92b29c448d10a79070ce1c4b70d61845394b27628a9588b0f654c3453f0cb45c4b96d0d22cc4493215c41cab0bd1b42749f9391d253c5f98e21e4a81b23e9524acb98650f222c3692118e25c8890f33c3a49f09928a7d81b58d14f43ca2962698a98678f71524c46c899162918558a11b229caca164ac2366c8991825991f2ae45c888568891523643e89f19e2fc8b8bd1a223c3d95739c48d3b08c87ba5e598611a24c4b397f29e47c5392b0c741c8b90b2ae998445332765acab8bf20e48d0f0b1ac24cc4f92f3ec33ce90d119e46c91a860cf48c4689d28a51c5591b16247c41c2acbd42c4f93b10f45c748fb34c91))))
(br 77
(br 172
(k 9 32 0x2345d95e508e925213a4487490f514196508695e42145d8558b71373dc838e90a11b25549d0891424e45b8f72f44a8a50f254c73a9e112538518e92447d13130428474a162721ee3dd232864a4595374c4a593f14e654c121a38c518949762627389112a5145282497a2246c90b1d234cfb057922a095d08510f3048a93916615e8694122241ca98e71234644e4d32ba42c9912305b8c14e48790d12e2748a8bd2869889c9431d26587491221e4c90713139c1e47394a51430473907112464bb14342c3045e8bb2fa31c738a52321cea29410ea1ee5b88aa1e42c9307da62a982449d34c2dc5e8bb14e41c858d31124644c9c68b82dc24cc122a989191c62ec448d91312f443ccb1392646986097e41c28a6d853cf74e44e8989c615e6c87da7e5748a891a0e156698989761232bc9091933a4ac519751d255c8396b31d9b0fb54c0cb27d31182224748991b641d171211930c14e45ea621c68889923217adb88ba2a10a1f50f0792945988a9b21825e4bf28a27269842a0e26e29e8790722ea583ed3117a5d95d5dca090b4cc1ce28c858cb2522cc608ab264d1)
(br 153
(k 8 28 0x4dd0f22a4848c91124655c0a927260a62112659492327b8d955d392bc528cb0a1524949631b21b67491112666c8c98e1b2a088c9323444dcbb07d98e5e87b8bf2c44c4d30bd11131ca294d2864e45b8b11a255ca08991313ec55cf72fe4fce328e8a91114948c4485e9225b4528a195221e48d3f1b221e609191a22923ed2b12621ea28d30d32c45387d92b1b6524ab89c9475dc8c9ee11143cbf53c24632c6985753c9587b1765045fa0e0e929a989111464646990754c1765ba360a14c417a658bb2c62fc608af2a45b91b22221e5882a531162214b594b2ba5b48d95717a7b91911226436ce920e8b8b68638f71c62f4a9a622c4a092922a2fc8c84e5311122648ca2e22e4c56b27e22e7488ba221c68388393134c1fd1b2ac2dd0b)
(br 177
(k 8 31 0x43d2b2fe4dca18bb5ac9c93f22a12920e4ac5053f11b4dc598b59ee2fc52cd10b343ca51a6a282dc738a343c8c8c11164dc14652c4dce343c9c9452866d8bf12b344438b119e46ca9855d1b50412687a7e0af4850711b2424dca393f2222c4689531c655836caf34c41c1fd3148c6dd0b53c39c2dc1fcc114a4fc738a9292988b11c60ba5d89897a36468863a52584485451d233a8d863a1634cfb2ba0b73ec6796b2ae3a48895b17a294a182dd311522aca28fb13a26263889132126529190932f4db0db2fc3ed5311e9c96b2ae53c4e90d2a622c3dc222989b657890b326544896d3022943ece9132464ae9152964fd230c715a2f4d30e90db4c4a2a1e1233ec4c4e717e5d81dccf29a21c4b8ab0f2484176989622dc638d11124644c9c61575150721646d17)
(br 182
(k 6 19 0x12b10f1233ec8b8a716b50ccc94d45c7d9792a41968bad209145ca59232f2888a1a82988891b22643ec919d225683836caf24628c6594122a52488857a0e5e474a9e25631d0b08f4644ac838cb21638d1b)
(br 187
(k 8 26 0x1313dc9194712b22e48c8a9f65e43dca32d62628795d1a226451c36cf725245c588a527e56c43cd313122e7d87dac216ea288711733c28d37156a7851c5f8cf4c5531451a683858a362ed5b43c4e4c7162525312965e49489915e5445195d10f25254c558b110f48c638f753c17631c4c8cb45ca713712a294ad8b10f229ca296e4644e51b09498e7d853d23236514879a621e688a991b246839c606322ea190f39c31c948d942c46c749432f20ce4c96b17e444878d12ba48cb3)
(br 192
(k 8 22 0x2a225638c38c858bf27e43c958d15aca8a8a312519231a62bc32c9186896e34ca59611d2444569b62be638bf1112425e8b110e1b65b8d128a2a273a1e1c69c9072a646c85a9e0a98d92e252a8a3a45f8bd0bd2c438ca91222bc2dca31a6344a711b20e264578b72464444c5791a2ca80d29592316944436ce94c44c891a964644ace70af41c8d90b1072323a44c8d354d172ba272514a48a30694c4a889125222e748a916228a5d8d90a934445cd321646cfb)
(br 197
(k 8 22 0x7b9432e6a795b2a648c1513ecf74c45f8b59761534ac9192109196e5ecf72c2638364b715a7389ca323a45150712332c4c4d313914f20e919c62468893f12e2bc38c889a615238cdb1221f6608639ce2ae2869c9453dc50ce94c4515192ba28aa58870af9434c4738d320e908152659391563dc638911433046255314366474a62574a59194f418d3709c8fb196244c69a51393dd3122a3a49fa468b838d310bd2c45293f2522465b8e713136c28d2b13134c1c65a51722a5f4a28aba523a452d2320e548959232649b8b307d28a689532ba8786c89346c4ac6793725243d0b)
(br 207
(k 9 27 0x1662722ecf726e2564dcdb08598e7d871aa62fc27290a2e12e8785b9cea285314634c918911391ee524a18bf2967d9769c95317a5245f8e73329b8911a6272959690fb2a4658b89891a632ca994e53422c2c4a743c43529087a9e4fcca8c144429e879d212328aa7843ccf3264593f2a64acab939176b589fa8207b3ec7b9572d657c5ed2b22243c38c36d3f10d2caab95328a4dccc94d50c2a66397b3322c45d8639ee5acb890f48c5a4889a61f643ce945d311730b9a86544aa97526e29e91a621c64888b9ce26295858a36262a9836d45256262af9471a234ca58c71b239c4894f3ec26ea18c4a465f44c4e317b54c8894b1325049491923614a28265a8a1f67387da7e54457d2b4e43325e45d515242554a8a62ca8a5ae228a4842952b5845d50b2bae889c92b2864dc8b92341c2465153929e5847b96b0c14ac8c8d30d946c8587b9963a42ca5ad312464dc71898aa642c8d91945c29e98a220cb1b638c52d2353cbc93709e22a8b89713d29ca295321619642cbe9532464dca91455845cd1b123344aea1e2724ac9193741da9)
(br 212
(k 7 21 0x236a78a291b26248cf70a742c514989ce4e5311234fc5190b252584a48d90c1256a78bd1d246cfb0f71ce28a7d95f216444919320cb5147390b246444a69a225646ca992341c4c4839a62921d29895127a41c528a8a9a5844dd5b28a29e4b8889a254c8591b43cae84c55322234cad8cb15e262958a794543c4acf715352c8591913d14d4c5232365751709fa6241d95)
(br 217
(k 9 26 0x1391521c6a18f74c4a585fa3623687888966116298e911b264518af14f21e9195d05b9422f44c4e72c22bc4995123632aa19f62863ec5d8c714a46c5f94e2ae8585051b216434488a322a2f4888bf17643c919b22621234c4b72222f45f88b13243c8d90b304296a28ad1824448592312268887845cc49452a422e49a5652cbc92928230474a621c6888a193148450d190a62925189ca4613e858b9a362bccb13122e3eca28cb10e2ac8d9a608aa2e2a4bc9531154dd310a942c4c529132256578455314444c4a5a4611e8c85a4a48fb4c48c92914e2bc429154841f62ac5ea6231c9f8a32a638c45d231a69c9b609351453cbd94b4dca99950a72829598308614c518d312248d070a90a143c4a4bd24646c7d8e921641c46cd90cb22419c9915e15638c3a4fb20e54c598bb1391769191912317a39cd90bb42c4646ca36de87192218e38c5bb2a26242c8c9652a25248891517a28c948a4a1e2cc57883a461968d95d33c4849c96517a16e988a29324dc8399514648c8d95d3dc4a471895a2e4dc3eca32a246485898a4641c215211666d8658559d241cca945236698a29232421d42e84511a34c598bb21665424d1b3447d)
(br 222
(k 8 30 0x22ca791714e2867d8608b11ee9c89f90f5a429e918718cb45c558e70fb22e9b92b141434a91153a53104587da2e3dc608e94c421e98a464888788baf63ec69a8a22e838a512b42c21e246a5a621827b9431f64e4529452169484dc50d690a2a86a49394c44c4d31123649490b14a41d2114526438c4c8cb46c1e4305290492844c43914e2627491b08b94aa2898a822523a48a91b142ca8285311844a50b1453644c96e1452a6bc91734a6748a98d30a624b493d32a4442652929248cb896508f24459a32282674b29492164449189134443c4a4a922e24c8699698821e5e8af11a5553128c2f5951a62627488ba0e262908950691ce41c9f90f32a4e94512129485879069a626385e92246c8c8a09661421d24685094a5b82bc41cbd53c890a9a0e39c879491ee3ec919952166c815e8790b22e5048d888a6e4e54f264524949a23e95d)
(k 9 26 0x4ac46d393ecb339c309572169b8bf11b2a49f89cb2617e3dc9b9762862324992131e4fc9ba2e0bb46c8b9c624287865849a1e42d2912b2522c4738c717e43c9b8e325d4522a444518d324624403492e2ed432222156914b5ac525150e328a4aca911732c304f729a0a945c3ed692aa9c8a494319652d41088a9256ca595116e4e53714348c5d4a289ba2a39c3e91128232ca69395e448c29d0f4a43eca29d20db43c639830db38c9c8d30fb4545585ece34dc4accf2a62725a4a695f15628a7b8c72a65ac32d0f0a956c43d2b0c7196698639d24dd172a20a18db55ca8a1e91a9e98845d3112125246495a6e4447188ba1e544aa92312229a44443c9128a45450cfb23226e7b91753c1f654ca29212aa54487a62ca8a0a3629e5444ad4522a46ccb27a7b8fb222674a49791464a47188daaa4ac699892465944349b89babe246bd94b0f739c1e4c74c41ee988c74fca8a7228a4c49492322a4657114d42c176a28d92165e4a997132a3044296517a6244894922245490929584aeba20d95145f8bb23632c8599522245424d2b30610c298a31a624491a0e1370e71ee5994f2ae1ce49849a8e1529f89b849a4283859a1e0c6464c192145c2a63651938c46c85a521c64ba8a14c518d3246245c7))))))))))))
(br 87
(br 157
(k 9 33 0x3dc3dc4bca332c8f943222464918bb1164fc06348c5bd331ee6588b17647d1711929c5885197a34445cbf04bd331d25048c956364468b117e2f49f88b2868385f47712e21c5388d2861ec4bca312a2c50f1390c63445692f16e45c8c8bb14e43ca190725673828cbd0454a33ec5d92b39c5b8bf2224644851705da2a8388fa962ca87a6e0bf36c7d8b724c1968791f1765988b8879965849f91f11229c688bb1662fc8c8bd272698484fb1963126d9472622cc9f8bf26647c3044b8a943c50c50cdb25e2ece7121196558d31d226a889194a453447d5122255c958b32de604a19391422ac9b92f1523ec3ec69a42364588d127e16e7384cd172ec5cc504db25e2945d9612861433045d8891564b8659161824cc9f07d9b6498609a21f66c86893928c2dce70a32c4234bf3dd0d1351f4958a912236434523454b094d2d24e40bd3dc55932b1891a9620e4e54f1232545d8455492aa4f427d4f107235330d151c538b3a5e0cb3dd3112f1a21ee998a7484364c2a820a696e7b8ab1b24e4979f616e4843dd394a42dcb114b16225c4d4bd2465eca19292624ac9ba221074bd3f0d12422ec338a329e544a391127e48d0d0692824844e92912a2864fc9094726e0cc489a217a4485599636c5392b4645987b97e34ce3)
(br 152
(k 9 29 0xfe50c7b8fb13e2144a92f14611a1c665865166254a08a733c738c712610d32ca5069272568ab0888cb524498db14ab688f90f15645c9f92122a294309114d41b6678e71f62b4478c71c4b488897e4a44a43497a04dcdb2344dcbd57c0d29c95950c638a313e29c4986da522da868950bf2c45588b9294d4c10a114921e47c3a8510e224aa234c0771c64446d8e702214c4a8baa1a104498654e4588970e4568510e227411a256638db14633c288650ea9c87d92a5443093f23e5a45690f13a2488b2822f46996e1f617a48c4a96e2aca692b16224c5994b1a64fc978e70ad25e87899a5221e8686d9ee17628653c7b8fe15c3588b0ee22a5f8931661f68686da561ee94845a1e29cc11170ee52c3d8b326e29ccf1231374cc498cf1a68f833d6b29a34c7b93925e29c4cd152823ecb784cc9d2528f8ab0569b68b84289c8fa868998a7a1e45c5594d2725299654857cc125e2747d94d18e5649a9512860d25e8cf1a612638cad12f6645192222a0db1ec34d3908e53ca383f99623e518bf09d18c36ca50cb444a8a662c464d0f1162ec4dc9f16618e9589316d1f66245d8c726a4ac318d3162444a88a32ac9789c99e18ea59431334a4e9)
(k 9 35 0x13543d2327e4e4498bea66344518b12824548c92f0b70fe34ca088d092194588471260c752ca31f44c8a50c628c51d791262541223e98e22a8b8b11822844ccb727e558a08b11462f5631351525f4b193d2824549f9475ac34d611d229647890a6e33d070498db48c8b09984e8fe48c49a1e9586d94e2724cc9592f19e43d4306598e28c458db29627e8b8b119e454a1a3e0db18287a1a28e34ca59334a4246444958a343c5892f2725f84c8c70ee47c518571562ee2ee65a66256438a19160c64e45590d5044acd112b4dc2dc50ca54bc19631a2e1965384793325e364688b724c23c9997a0cb4accf20e2c45f9ee16b11a9589329a36c8796514e2945888b10f52c43d4727a50443d2910f4dc2426d96f1524553312f18e8689997e2864f86da224fc678558cf1b622c50d0f28e4cc588b72de19e9f8a8a6e25e5f85b8cb31d230b734c34c4e490956246484cb19e19633d151332dcbd8a3ac6096a18a1ad61a66393f0d911223c4a8912a2242508d12f631c4c93d28232c548f714a4448b0bd29687a0e7189c85ea2e4ac8a90f25e7389993725e4e45882669c9823164dd2f1224aca19ce25e91894a7e1268b89d0910fa156529812925650d12f2466c8e909d34c28d1f0db2f64fc36d0d23e1fcb688f9a60be8b92304357c28ce731c25e8f929246454ac891a2e2b2b08d332cfb)))
(br 82
(br 99
(k 8 25 0x16e242bc9110b238c9a90f25215a2647d899a6a4a421c9311e0f26587d8e72cc4d4598e243c2cc1ec6c9562b4108659b612e2cd1f13e2665d8498b339caba321324648d8b3196534464bb17e0c65688c8e24fc869c61ce1ac7185093e2745992911e21c1647b08f8ce18c5d929504458b787f34438c958cb25cb70cc8d938c21c771ce47c658a58991f639cb30718c22185bac616e32c5392e20e9988fa521664983d86c88732c288b727a464108a72522b4bb42d4507d0d23ec288ba5349a8592ec1e8599320fe22e5ba724c445d0d21e4a48c8d106590738c32d192522f4908931ce43ca992e1564ac9110719638c4796310e2f459a961392dd4f0a1445591592724441c87b0b24bc94a4628c2dc2c85ba2e4a4b48792da43c85)
(br 157
(k 9 33 0x2ec5e9534bc38846a7e1e44889738c748ad14622c4c85e9190d2234db2be08b9763dc9994b2622b4a68db38c9f0a79b2544a589912e8882f4f74a445ca78a315a22cc48990573dd2304f4ac15d1f2161567384f9f623e39cb308d821d2f38c9f87714e4dc4f90b16622c558559ce5b94b3443dc5d8e70d12cc8892f2723a50d0bd2168785b8a92740d21dcf713e1c43d91115a53c978e726e2648b83b05ba7e176978db38c1ce689461ce38cfb21e1f84a45b8952362347109a1443a8a711258848849a0e1ee45c890db18c1ec569c62369788b96e0c2879110a73a429c4b90f2be41cb114620e688e71665f8c285f91a0bd46c5190f10f2dc5f8db2462b815cf70f72fc3f0c38ae126a2a0e21e47c7b05b8ae25e8b88b1b641c598a72462fc8783e2520c25f8d221e4f95b18546473810cb71b61523b94b10e25c2a4612c242c6c8a71d22cc10c4591714e739110b71ee4c93a16e3dc999f62725e488899b424a4538bf2be4843c9590f72645090f1b625e748694344cc5f8a30a14bc8c90b1ce3ec599230a312e8384ba8a5588b89721a4648585694616e4f9231452665042f8a32561848d8f72e65d8998a32a236cbf38ccb)
(k 9 26 0xcb25e25633c878972dcbc8771f616e254db07922e569420972dca595326e47cbc92326643c7da9e12e3885d8d228c2dc8f2d22b25f84897a274948978918e325e3ec38c43d690ce8b9962d66788ba7e332a08d4a6e1765583ed894e445d531371c65185f89716e50c7ba5222e7389993921e10a5f9231f6868ab89999628c498cf2a64fd1f2a436c8b93f1764e44a4cf3a443c5097925247c5188b0bf3dc738e91f65897641c8c89d2521c44f89315a23c284ab1662649791f1d21c61b65b91711e4bc7ba3643c19c7483a4db24454846c6138c738b31a25f8538599a258816cb1a2e0ec5085f1bd46c2b88b2dc958672ec4c9531262cc5bc739ee3a49091f3643a4838ab15a2dd0b0b72722c4738e31b2a784783185b9666c885aae43c2dc509c61426d8710b324c2dc7497e1a245cad0b7126282598d147c7399e2662cc3c8691124e4748a11b238cfb04e8a92cc39c3dcb722c8b90b13e41c22c598748d113222cc08cf16624ca943c2a4ab07938c43c718f72fc234ad05b9a21a43b88720e5043e86c92919e2a4a591b38c544cf93220e46cab0d143c2dc8b09311e27cfb10b0fa1545094e06138cbf1433a49711b2664344985f2564645996324257c8f838c893dc25c43a162be6788ba0e1129485490b27442ce914d39cbb32d45)))
(k 7 25 0x5fa1e34cbd1664cc4f9352b21e450d230ca4345589d0532c48f8f71ce3ec48cdb0cf5341ec9798e17a36c5388d09d17a5f8999621a63c8698e311659834ca19c691a222665a486863a3e45c2ccac9f648cc109ba1e514a987d16221e638589f62cce9))))))))))
(br 115
(br 136
(br 107
(k 9 31 0x24e29a26c195172621b29a853ace25aa882c57549d0306547c5992f14f0ca0ae5f8a32ce4bc6d94d0f25ec5dd3948c49cb9a8629e85829a458ca5cd130c14641a49885185391710e24c4c8eb11a608cf1760ca8596232c5983045191a5f8ca858a625a9190971862646d8bf26c2c422c9917e2ec578b53140ca4b4c12aa53cb29690c22ec9c88d35215c389811363ea521b626c4d53124e5096d05393103e24d030a73ac3f8988db2dc4bcd911925c618a51072d436c8390f22c1e4c189726c30ca791928c49c4e50308b44c918db15d4ccbf1131154cc9897711949c9791729e24e8598109f06b36c304a314226c504b116359c554938bf32aba83eb52122a6836cc54542fca514f17e59cd48a7a4e98853a1681a6e1952d42d53118a5343088d15e25c4584c857a4e6a49c9820db3047d2329487713319613632d2717e4bc8388994611704f2dcdb1868789c85aa4e43c8b096a2657915127196234538af1332fc5e54f1362dca1897a0e17e2bd1913342c32d153ad6f23c2bc5885897626c598db18632c1869c94609e4290b12e1424889c94a2d43ac858a112f44c44ccf196314990eb4644e4a992d2662fc8588717628c26c9127e454a69173641322d4519629495616a24426ccf18645c30d130af314d4851072254308590b11a49713e2cc678cb09229c3c8b72a22149c88b15e2d45285b94645c4e51f0a525444d2f0818d29f85b9d61363e93211e16a47c9793f25a30c912725448b97e14625cc08a516a1c5891035a444c629232062ba4e44c8a312a544b511724e978235395544b50b0eb534d9091a621a529057cc540c8989723e3ac3e91736d0d)
(br 117
(br 99
(k 9 29 0x6107516e2943095511311636d3908b5649794225a438308ba0c2288490998c28c88c88c8c25643aa8229a21c3f8ab30c0a1184690925a42c8a506e1144d88516e1c43c93a09f2449995d3024b4d49892f22943d8b71561c41d5392d4a6a725545b9712ba764ca9a9122664ac95f089a72998575231669f84d92b2daa483fa3e23e4fd0b0a50c22dc5694b1229384883f90ea08858b7226498529592aa4ad2f12f0a149c5b8db454256a38ad06925e48a5a14a5245048f94927e4cca795d4e5191130ad42c3f9272322dc97915274991130ad2662be228fe25649895a9a50c8583f93f46424d35131116968478951665b81fd1f30c5745504ca4e4e4249592d42644990b52c1ec2b46915e27c228a108b1d427cca8ba2e62fc959712d46b0af1962cc5f8ae6082bd132e625c2f84990e30c3c8ad32a18435822919087264464791364e81fc9903224cac9821322e82092a09f12a5044b89b2b28c8aa08f93a4f87f1662acbf02aab25a81587112f2649c8438fe09d4646112a529a20b544c4391f0b213a4fcb325e52c6d86891e3023586097e0f22a842a621c529)
(br 134
(k 8 27 0x25a50416a8f9324c429a3f96212d264d91732dc2bc1955fcc32528f8bf4ac0ea9392b55c12a5ba9e2a249d030b74fc17e4e8b50c62dc6c871126af84e4bf44c186938af1b24fc9694b1b628c9191320653c5aa8617e256588b329a1c46d8d914a4d8478c312627c2649b26c9392d09d4a41046d2b2184b31590e424c851131443d84e91a13a6585794e24e30cab0b119630c5d08b12e32c4e8f20b126ca788d23e518588af0b2364b487914e4fcac8cb1fc2149397e0825644996a116264a50aa6885897617623e5a92b2844b4b38550d2274b48a529e0fa94959226504488a112a544918b71b65250b)
(br 85
(k 8 28 0x6311a46420e2264c91e4c41dcb326a1fc5349c94722cc114d2524c49792d052479352da1b43b9820ea3645953ca088394e14f4cc5394126a4549889511a4bc83ace20e4e8a51360910e44d90714e1649489514a308308db2dc4c4bb12d0db27e28d5d2e651c5d85d14e21c1c8b7136254528fa2162445986096e2944d96a07b2745684698214a5a8308594a42d46089229e27c9f88f15e4bc4d8952640e4a49626884ccc106091ea7899ace29e51889ae62066d889a0e2544e8970d12b4304af0490fa5a8bf88f3645b9410ad08f3452f22a2ed7d09397e17e4787d2662bc2f88328e59c538b3b166185351324e4bc3089b14e454a1)
(br 148
(k 8 19 0x16a388a21464c85d0610fe6584b88229cd10f236c46853a62214348bb05ba1e0fa8595b24e13236ccaa86262658468af44c6548f8cb2aa104b9b0a146978b305786525a4d47d3441252b07d2928c9820359162d49f12726cc29552721c4968a31a2214bf13507d2644d9691b62fc5b8b49622ec9d0458c32c45d86d0ba0d2328850fa32c4c4b56042cc5a829cbf06d0626895d0ca42cb115d2741e4db0b22aa34861a9a1ec2644e8b70931e42a86909d5349895532c428bb0790fe1a242cae8d6124b9832a324ac2bc518b10f2418aa97e216538aa94327e5e42348f2564e40c95d26230d650858f2554b530559)
(k 9 31 0x9c8d111f29c28ccb15552c8785aa4e36448c305432dc36c978d92d24c45b8e2454266588ad14a28c898b524e5542d5511332dc5e48b2fc47c938a717950c5f98613347c9192718344cb894b1411c4134a8a2a50c5114b2b649c46446a5e5c4ca95f21e438998b728643c5688b28211f2b4c31b215e6889b20ea686da160b317e1ac4e48749c499330fe36c53cb72e2126918a712f43c8582dd191464c49192f0e260c5a97150c53d4d18326c4bd070b324e2825f89694e25a998b6a2a25e59c7d29a48cd114313922d1354c3062b5530e21a457cbe92352421c4693530c1a51516a2dc1a4cb0911649596651c9f9492861fca792314a57c5784acc32c42c4b51551c48585896e1965191f23244c6d9321152645552f27e2fc8f9355c454c998689324bcb891f25657c5f5353641a4389692a21848a8a18d12644f923654184619492a61324b8852061649a93f1b247d4d0438c314e49cae9322d4528b11362bcaa8348612fc2fc490cb2dc4cc9f8b529a6c86c89f29e32d3512746430c57d6d302564364a511a42c49c9b0712d48c9a2b789588725e6645f86c9813446053514a1843e88a94e0c28c88596a1355b4a4ae218150c9593f14a54c538a32ea4bccc87f2162d48c93224e5b830c95a9a50ccc8a716a2fc9792723254d5911f5a4790b515a5093a0792c4bb)))))
(br 137
(br 129
(k 8 24 0x4e91924e2958332a1fc8b92b3165c4a593329a4c4c329e2cc564af19e24e4c4a8857a6652c5fc95a0e15e6889c94b33c5745a8cf23254c93abe2a2266a6a9e2725452f0c551c53ca694b4b4ab09c98233c618710c118a2ccd90ab2d4588794d426aa589692f2a24642c93513a30468aa65f84e8b317eaa83489126215e6287d1361b68b8bdaea15eaa8a1946294568235332cc2bc7f1332fc554b526a17e6c8428d915a21c5282fcb545c45caf146b28364b32ca6885cd5926a4e89a8478bf0bd8d6c18af28e52d6514b45c9784d8db554998a5a5a61a6e28e0fa2143c88b1429c858a5a0f64b4d10b355c51d9514752c33d431315c45a55f052b0a5f49797532a244a59432e218ab2896aba57c991591b228ca598128629467aa217eaa861a9a29a132ac8cda7269c6c84c9564bc264b50b54c4ab8bf4ad0d)
(br 147
(k 9 29 0x15a08b0b247c9915d0ea1532ac99284c70ab12a2b4ca91f26233cb509b2c44e858a5216a3d82e96a20c2c8610aa9c92d262142348434af2c4284468870f6264639161c44891931416a33d392520feac94b25a274a795b12a464af8f204895e4d8c516a4644e9b20913142bc991f49989b5943494f2da464ac8588f22344a89d2ba294569751061ec308989591b22744185f2449997e119252578ab11a08c5698b06a1643e89c94a2d45f91f3445b42ad792b2858264b52ae1226c82ac9931499aa203eaba4cc244671631fc51c8b11a42cab1852bc9b98222e31c5f89896a15e3d87729e3643e8a5182aa836418a3040358c52c871334a49b85b216344ab13a1c43ca6a1395b431c992aa6544e4a515133c31c4dab225c33c5f8c14c49784d92d50c2b52912b1f4264458972566285a85597e4ad350992ba8c8a19573526544e929139564af896a9635e9a9373445f48c9294ccb302d54707f4cca594319e45c910fa21c9a81fcc14e42644d8974a426c30425cb51f4d108b16a25ca514327226ce592d0912aca587f1314a42654731ccb09109e56c2523f84f0cc5692b1392cc4b8af2324b4559312664d468d4713915a15b0bc3333c4a54b23e2fc52c8f2a60ee2fc8c8ad0e26546089ba564cc9a96f2a6a886289d0ab304274b125633c26c19c8f2d431d1f0992bc2d45589d2fc3044a89d0aa6889211926c958d12fe132318ca8fe2fc2bc871a752c8f93508f15e2b2654b115a4c43ea5215d18c2b47f2aa47cc10aa92b4e51722cc3)
(br 75
(k 0 0 0x0)
(br 153
(k 8 26 0x15114a29a278b4ab2156c98859824c48c86ca6a262565290d91840fa5585098a1a246898a6e464309431b29c89a96a1e40c25791927427c30c8f13a2fd5d16f26a534ae8cb2440dc9784789e2fc2b18a20c498a314a579170ee1145684f1661c4308bf0f22846c89d0af3443e90b2ba16c850be9351825583ea5227c6d83095e0c26286289f4dc2bc5590a18a5449b97e0fa2145a8c52747f1470a34d44d4c314f50c38895a961224c8a685a9226284189895652c2f93e2861548c94a25e1849493107a3142ad4b2726585289f42cc7)
(k 9 28 0x15713c08b26c8391e2fc30c4c8cb1a2b7852b125343654f13e0995bccf52c13251a5209ec984c84c8b317e34455a9662581032c9b92922c5290d0ce1169a94352c7915d5a45bd190b31461165f90a1b2132b78a509933cc49810ad30c15630a3207d4d4d10cf11e42821461adeb483e88c9829486c8991a213252a1a1325895e29e4d44d4d11361b245827a3209917c850d91241360f49a9b23a89a861a326085bc989166284c823c992cc459350a527c60a161293226a46293255c979352aa216bc9313125a98e06291e6185697e2da4385aaa23645bca89564c42ac7d1296242fc55a6a12f2641d44da5223c26d4d0cf58c304b690e2da55894a6a1328c94613621a518cb1561b2469191422145f94a07711e534ab87b58c5a89b162294428bf13130c7f364589b115a5e45a8a114a2646889490d25aa188bad61165ad8714328c565891b621a534c312d256a882c52933c2c4518d1142624a69692ac2aebe9552464b56d0d92f69a91909592f4341552911e46443467a6e11e5285a98a19e9889b9b62b5630b697b45c4c8d905728c5652911730a60853c8b99e234c392f116868ad06b30c50c949a229e6d8869292fc45ca7a322522d4508a52322b46d97b4d56f2bc26c30c1b4208aaab22cc9b10e16a1c43298128e628a796d2ac33ca325e4c8c987f1445b5350c109931456a3215e10a29a568c1264284958650da1c45f8af10a6285d0608c545d3504d932619191a43042d460ae60826894314616d26c26da7264108ea0ad1fc9b84d91e4b4ba9a113e47cc48959b22bc5f94f1a261c5592f1431364ac598d94642c9352942bc958568ab18a22c9b1869898e9c89d)))))
(br 97
(br 147
(k 8 30 0x8c95d22e679329b8af22a5544384da4656d5909927433c4f1371dc2745ed3723c26eacb1e2fe0994ad5967c33c9bb061592b69ba0612b0d91824e4b593111aae9035648a92d2aa56c9ab2226e12a959562869483645a9322450d2a612a998ac8aca6eb78948871432745599612b274264c710e45c264cf25216e294cb2aa5bd0f16521a8f84589b09918331d0f08f45c528528951364d4a89872b6678cb21a07d3445aa522fe558999432bc256358ab23e23c8b85730447c7752c32c5bc23d2913a435431352a6328b598e21c32c771562e6998bb206978998ab19633c48d6f16a116568568f245c5b9292fc1169496f08b5cc1f9953061ac23cab0c617e8b823d3740c4b8b789e1372fcaf09b1224d4a08baa6e2ac5699e0c112491a5e2ec19e598bf52c19e23c6316645d431430ab4dc59afe09d50d0f13347c1326284ca1a0fe5b9172a647c5250f4acb1)
(k 9 25 0x2c42c49c98a2948684793734a17c9b0b20bf1fc4b8af17628c5a96f23e26e9192b3642fc47cb12dc2465b92b30454c9b8f21562daa990d23ec48c70ab22a6446d8cb2de55ca69174d42dc95a8618e2ce31d4d2e245c6ca1e16e574a19354a445c32ca30bf2bc4589b0a32fe5cd4b0c54ac639432322b650d510525154ac4a4a3a965bc5bd2f2aa16e9889993104f52d4343c3144d8bf10e32cab12b2924c4948a1a8e534a88ab2b65049705b31e86831d4b15355d370b11825d84cc4ac5452f22a48c9998a4c84e95e43cc496d03b9322447b0f226e4d848c9b1664bc999671372ac8f09b936a982348f08f3643c92b2fc0b22956d34429c95868aca8c8559373050356499a5e9b85f22e9184f1664a44ccaf14e2726788a9292e64d4b4a9615e958b7a5a256a984e9762a28684e53716e4b4c71395fc5fc4d4cf50c28ccb92b2a61168692926a31ca18999763068ca3e25c29a9581fd3732e45cad8ee2b4688b2a3213a9a8479360fea985999e81859caca520f2658b38c260c52d2f12f2a66d82753509352d7d0cb0994a56f08f29c26a4ea8626a51c24d2b14b26cc196f0b720c8f8a31b6638ae8ac84f1665a4959992321e9512a623294a662924aca9a2a16681a1e07f4bc29c7b1033048c8bb15a26cb585312f2cc4192d11e31c579332de56c518cb2ad63))
(br 147
(k 9 27 0x2ac4189984f8ab2aa2144187111a2d42ad1719e435032fc4b87b2960d633c6295521a2743ba161062fcc70bf4bc8f94307912a2965592f30a12eb98b113e1dc468958ae1c4234bf13a2168685a848d4b264998cf31457430559464b309508b21ead8ab29e1fca98a486319e282918b30b1554644a59373129695115b4a4296948ab26e13e6387f1ad0b07503c9664c8b511a2dcd910b0ab254830a12ec48c948c70fe2dca98ab0f620cbf0bb15933c3d91716e1fc58a8604b0c65897e2d48c8850ae2ac6c9550fa50c4f91e1ec5685a98a45c5d8a104a9664ca064d85b8ad09193369c2c86912e57c419191421325989795627c679223442b4bf05249922e3c89197e5449795526a0f23e8a11a24e92932c10b2cc358cf316a5848d2914f29627cc732c8c89495a2e68f8919350fe9b84d97e18e2b4a58cb4ac08c2b2918c610c9d15b2562745690603ba466388f22e194a78d113e18c4196f15a2fc4e92a10b4a45a89713a5885642c549256598bf1b258c3f9560a64dc64d2911e4e44196d14248c568b108b27c8b94f0c72fc52c5fad62744dc5f8832ad530a59969785f8c710b304bb022d411424b44ca6e15a6882795754c5a8bb0bf256b58558bb5f423c53060ab23d92f19e8190e21a31c33c9b12d18e4d50b0cb2dc264d10992ac32d3903c9964189ba0612216a3c97e18e4bcbb07922e58834463a722445a8b16242c5330d13322b4a88cf25a2dc5592f26a6c891848a06364998bb13a2cd192944ac4d90f1b231c4886116a3444c86b11e10e2997509b0b10fe2544591e14c26491141634678870ab1ac56c830ab4ac5d8bead643c3da062624ac5550326a434b305584e4491825a8529a22cc8c886932818870f62ecb78c7252bf886a5e0bb3064a8b30bb2c5430bb14f4ac2fcb34cc21c4a53326e4aca78b152caf)
(k 9 30 0xa592b18a4d4b190d2b620c8a96f2864dc50c2ed3f1b22fcb69490a343c628a8a6613a8a91948c4b45da5e29c4cd070db2565582acbf0bb12620c53982156688608bb464305470712d42c42a89323220c2fcab3140fc4893a182234990db10d4bc9708f2b418ccf40c4ac54c2448d40c22cc712b2ec6586d8c747c5f9491661c4d48a11622d43c98919e125032f250cb786ca7e1b25d8cb0db47d3516e16e4b42356d48c1162c49989319e4ad031961666386114225c5a8a731414a5082c9820bb294d91f41962944a96907228c998c516e36c2485931c6c90343c2066286c96a27254d1728628c3186d8d9534c486c8ca17663850a2a4fc31d0f06d98e9585d96e2864355f0bb11718a52d3927e57c5399e10f1b650850946658958d92ac9b05f8a7a1a1ec5189b31225645d6d15a16a9aa0636418a81a460bf2ad331235bc45c5991526663831455b4a65c498a53120bf40ccb957266364c48d236cb695f2de2b436cc708b2cc2c8b723c2d44ccdb43caf0c110f36c99a529890b))))))
(br 94
(br 99
(br 96
(k 8 25 0x31931244b52461c46d8ad13e1142983d9320fe45856821c45a2693a7225e8c89c9061964cc8991926eab893abe2264e4af0871352bd4d03ea261749191725625c3d8b50d649c50a8626226621c1c89944ca305695e21c9e8570ca1222b4890632641ac7d14b59c2455d0ad22c15a1948f0d60b48c8712621f40e9352569c8488ee1125a81c8ea2265584792e0fa364a330c13d23d272ca54c38857a9e4fc4f8cb0af5342e89892212ca3857a2a122b688babe47cfb0db11332c5194d1563eca1a160a193e4ac9999115a2448f9953125c4a6a262b22d53526226a57843a5e4f416a4ca521964bc6194b10a9084892f2ac2b50b3ac13e4184c91e25c8f87714242cb7)
(br 108
(k 7 21 0x4e49990944c464992669183ea425344f8bf23e424a307f22c878518fb23c1f6a1a822868b847d1342c5049ca4e13128c939760832ec2649b2562428596e29a2dcab14311e2724d9862262263587f15e4d45692b16e26655884976226938c51232fd2f)
(br 76
(k 9 36 0x33221e42581292286b296d1225044383dd235742bc899b60f6278a09d606750d2d15d4644249722a08730c9e8f711628450c7b91905d2864a40e212427c5d1fc3188305d22c4281f8c2918a98a10e4285470c321c2847d44c9b1431d6af830aa3a264648f29a60d231434a48a8851d65aca794125a4fc1fca1a2e2ae2383f8ee20c26c612be11e9983fa5647c224ad1193dcdb4e44a448caa8bd88b2525745087715d18610ecd88548c50c3905093630856cbf94f15e1945546126cd985919e50d6b12918c284439068984da564cc3d85087729e7591f11f51ca084f4e4a58fb2169384b843cc32124791f29e21c7b84799e0f723c678f652c5a8a10c249c75a5e0fe1dc7d91f25e27a9396e12b2260fe5086327e4d8eb21e47c51c772661ec418fb2164bc5700924d86510615c2787d10a899412661c43b8674e423e9194925a504948850fa7580fe4d92b0e21f5390ce1dc5b1f625c3d8912164bcc505a87f21c1748b1ee08311c9b08723c2b81c434a465087d09b10a22c4887d12e4cca50871671fc3887d1224cca388327c48c51c85a264bc3e94122a4b4429191224cc1c4a536c36c2e9810a144c114612321dc2081990a2443e98a0fe23c328770ae1c41b8b510a2940d22ea4e3dcb732c1366787716e32ca3)
(k 9 27 0x394652f0d226a2ea5a52f25a5945245f509296a684390920c4d4a5b42127464512b42b45f8b51463881a4ad2264c45190a29e28c9393518a0e559019967216478b21463a88b0b3a1221635843a2a44c988359165542fa84a9a10b1ad350b2326428711155a4968be9432268c8899ee43c6282e8391562948b92b22a49c8993125a4d4388ea65852cc31132862668a88ca2e22684823d434a47d819a164b414a1289126a1349f92d0970f54d14343c50d272b43e8b513e0da4a44a4be9b64d4a795924e18c4f8eb17620c30cab16a1f53908f1f645c8510b272458a18ea26c05d22c439331f614c3f93e1360dc3f88b0c22457d0fa13e5d88984da864cca507f25c294db08712e18c5d90f1d620c9987d07d26c3f8720fe14ca192f12e3ac4896a0c626c8c87f2ce5599613527c9c9192124f44d884a9a4bc3884f9762d4652240a63ec87266104238630bb50c3888507d23c6d94d08b30c57857a5e24850c90a1247d2b28613e9088b2a656c8f93326e212bd8ab0cb45d131472864dc8f93314c45c6722a10eaf83494d36a98812e6d9490d615c3387d50c50cbb1561dc438a54bc45c999311f6484c50eb11f15a84a162b26841c8871565188987f0da50cab92f0c225ca68fb0ee20c4886715a5253513710e42c7580904a2441b8fb2625944592f04f0d627243843a6a42c524ad28e22c4885257d22a4c49e92142442421139294cb14907d4e43549c484a490f22a42c1a8a308944d7101a52715a42d7d2e23dc898db26a664518e250832d090ce5645587d1d629e4f89b0e21dc418f71464d4b7))))
(br 85
(br 131
(k 8 19 0x5335c75a66244a48a945c4d8b72da8486309b51c54cdb1031ae425190eb28c26c8caca11940c75aba22e6587593f42c4fcae8d71962d4758a311725e9c9332169d87593b4b42bc424911520bf146214a93ac628759422c42bc8b89ba124b49f9334ec122999ae305152562b24642981b8c110a51c314530e40e4a314a1422281c8891f41629c96a1124584e4a542428c5891914a5485a8eb15929a4dd3311957c4d94b14b42c62853d3527a548ba1174bc4247f36d13)
(k 9 33 0x18f44cb384510e16c219632d25ec9694929e4248b9410ce52c5995b1b62829593f1271335f4f716f4ec304488a909f3ac338970a5a124d4ac94f06b0fe81a2e22e5d8b5a7e12e424cb0ac92944c478c13dc4b49884b1422944890328c1667582255944c94931212294628d713636521081a2642d2b5342846c8db26e28c5f8a922a23c949191ee49cb70364a344c9f90924e56428ca116e4842a4448a31b652c9f99622622c5b8b31334848a8a73dc44c3dccb5342243388516e9588c9275044ac2dd192269b836c6711614a6c95916a8b85a88995228d290c32c421c1f4c326251ca584f2064ec53827d1314e758db09f53c1a4b31174fc30c8f16e60a7216e22e272899150b229a4486b16a1f48c98231445cfb1ae2fc4d8912bc3045447f44c5694d0c22ec4b8a11132445ec2b08f2143380ea47abe8b848a822669a8b32942952b117234968aca2a18c9083f8f722a234cb0c31f6504b49491b24248a8850fa5182445c4a92565293b0c63051918a1820c328c2908a4c4a789a9f62d45389ca2e2bc6b83a8892942b5091891f40d2544c115a438c49711824282d4c11421f55903fa4e2a4508631134cca582847f28c9588c9ee2fccb0e43043055929a94821d2711346418c851ae1f41b43ec910d24a44b95f16252c9991e15a7586097607e15825d1932c23c8197e0fa18ca329a08a2c43286313d17e58cc3242464b98871751aca495b0bf4cc5a8850fa2663b93f1ee28c44cc114e2665d88986b4ac44c93996182758fe19659c51849276292448b1252304758479ae54823ccb1b2628ba029912578478fa4fca08670c22cc508fb08f244658a71ee2ec40ca30c12c40ee898cb4ec7588995a07f2245694a1121fc1f5312763ac308672a426652c8f0af3ecd7067314db0fb0a149c3acd916615e6092b2dd2f))
(br 155
(br 43
(k 8 22 0x2fa8a8bd9523dc4d8c52d653465c28cbf2621fd1f1514ccac84da422664fc5d8eb2dc47cc307596e958a394d0a3aa26547d9212665757d2d6564174c50a957c6da261291f64d94150c0d744d3922a9384389112f534a1a6a09b2be314ae93f252564a193b1f64c96b0964d45d8db45c2644291f19e23d0b08f0652dc47ca70a11543b8ac94624e4889796623e1fc4798625e53c2986525245c40d571174e5310a711ea1844d590c31742a8a928e28c9a8a716a9e98222a53c2fd1312f4249f93328228e4d92d29a42c1fcaf91345d07)
(k 9 32 0x11315e2cc8cab2424a682e9161045b8ac9b615e569322ec44cb1089932136a190b2424d45f91915a5182724d8ad2644284d0fa2fc5d8d222eb484395d25630c458a729635c2b2539120f49389f29a2e65985d8d22b4c1155282388ae9132a428c304ad1543dc4245f93328c8983e9b6342568e0a322dc2dda90aa60427c538b70b74645f87f564302919195441ae30d3922450cb10b74c430c6b89887236c9f91f34260860889ab251c5f9311b62dc569814a41f44d91f0994a46287717e2242dcad5c43143526ba7247c1ed330fe1625d8c10ad4c4518aca86152a4884a162dc45d0711f212246628ee1622a46b8f71b62dc62a82a6a526095e6a4c09310c21a48f8fb29a1c43b87595a0ee588d90a944c678c508b2fc2b49f1ae1522345f9130e25345649f224364c30eb2dc40d274d41329c8b710922c5185b9713522092f0ea2425885520e316ac84d8c319e1fc5f8bb1f62a45392f224224c14f45c4a686db5252455d2723e4846c99927a2e2978a6a0e4e4a8855262968ca284488a509b11930c29499a2622aa59210c347c26ca19f60a940c7b097a06578528fb3dc5ac56a4e2061245096b09e3ec57a2e0ada7244d031132bc45d4b19e3dc8f92d2425745395724e3ec8b09b146948528bf1462c4b591f22a484949591ee3ec4b14342c44c4d94b045896578a70f6838b712f0e249c6288c9432444c84695a29c5b96630428c458fb16247c4f4899151224844387b1463ec28c58a9a1d48f92f2666189f0a325e5f8608b12cc49d430b342c4bcc50b194635c978c333c5745a8899f622c819332824bc5f9ee15e19e564a1a128383f96e9182b4ab95e2a42b48b1221f4ac921044a3257c234a71622845491f18a97897a620b126246851d2f464508a923e42cc110315e338319335dc44c4d8ad18652ccba862cc2c4a18a523e42c508a928c2325796e2ae7b90736c8f))
(br 148
(br 43
(k 8 21 0x32c26c9910b35c8989f9d6549211134e459b0216e5789c8f749c08b9526588d26ac08e230c18620c899962d4579121531d65b8b30e236da905a8a19522ec598fa9782262bd4f3524cc6184b2722647d16629cc112f18251cb10b31620c10e4af0b136c234a708d4d4264c51131964d8a196eac825c619821f43889b1542645488b21e3ec605212162fc8f84c9825181864ca7236c4784c83e88714e5493917436da909705432c7b14d12c4e55d03f87d264b70a92665f86186d11a53c4d87517e51a1208d35c518af1134ac5b8a717e29a84828ca926c174b317f47d31)
(br 71
(k 9 30 0x52c619322cc314db4e4c69692664843dc939960fe4b89e96a2341a44b01a4cb10627c6d88715e54a1e2143a86bd3909957c5490b11349c4e4150d710e2e912132388548a7a121d4428b51f62cc4d96e1542247d0690c311653cc49472ba25c99152aa8a30458af10e9c8711663ecb491f21625c5a92121e2342a8a30ea58816a898b715957d392166f45491930428e658c14c41324645190b19635d810fa96832ca912e154a98691812b22343a89f0d62b5130a620c424b710e2bcd487116619648c32cdb16e3dc5993316a21c48c5987f2bc424ad26422636c9915a6183f9461ae1f4a78252aa4f435cb71522b4c10a305d36c608ad4c4312898c3166314aa9211ae4ccaf8ad1822729390b2c5570af2464844b8f72665649386d8ea15e5b8568ba27a2b4619311623044b1650e253c2d03a9622a8c0890a4ebe8be94f55450453c518b714eaa8fa27a45cac85199651c5b94d26254cb890b2924843a9361ee49d1909195e154b19410f749c998a30ea96a8612e07d2a43a86b1094c4539b649c29cfb15a2d41fc5496e15e5988c93930c518a78691522b49892711935c538b5304174ac96210a2342c47115428c871310552f)
(k 9 30 0x1049c8fa2c45c4a3332ae9d10c5242635590e2272568464cb3163147d815162c080fa32cdb5747d97102ac48d4862ab2c28505a92729684e53d1ae27ac087d1743ac6b97d2662ae608bf0e2484b894118a5647d91f2dc2e2548890758fa49c6b99927a44c8f8693053509913d28c5b8a915a304de8ad8fa4b43a89aa92505431592862a8c69434c444c8f8a310b139714d39b115a64cbf9890ea27a6d9964c44e5432e28485b8ad07b224538bf162314388a92622345247d4bc09732c5d93e28e5484f90a2bc47cad1867442ce85a46132d48849b6302a1854a5e1062a4a31812c41a535054a1e988be86b1f628c618db08250c9a86730a0d2c49820692c4550591322cea189b18a43c98ab2152132c08909825b8608eaa68538ad1990f76349388b18d4f41e8208c251cac9330871461363f85995a16e45851996848d488915a2dca393d11616ea6a5a1861ac50d595541f458c939332dc678ad146664d6aba4c8458b70ea1f4b51592c415a624a69121a4429761c40644686d0198ea49c448a70b711a5d8fa0ac1e8ae83e97652c1592713e2c45987107a1683e8d215d1f44d0b70e227ca196a13e2254d0c32b4c10db15a2d43d92f10a314168b71461a46d9472ba8985d15a59c4388d19e35c49cc314e1b6af85796632c424eb0b331444c5992f0ca4ac9e8530d636c5399f0632bc850eb0fe8f848caf4cc50c50d1328c35ca18cb0c21acb513d23e5b9320d2908714e42ba6d8f72264bcc89521a930428d5915449)))
(br 169
(k 8 26 0x2622468491508936cbe933242242454999091b69e8a68c145c12e568c142c424a191f504226608ad46430499ab20c144c99b0a13636d4f17e2122ae9996e1b630c2187f12e2fca089b35c50c56a4ebe96510e2cc969211365bc59d6313355c6295529a4c4a784ca8218226d17059d2344c9097726245cac95552c2ca5448494f2ea574ac9551524b4a6a264c58913357c36d430b115b564aa87d0992949694110e3045f92149c2ccf716e9c89e855d391655754732a272ac890a8657c48d4116e10e87887aaa15d48d4d08b45c465150db47c4b90b2668388991f20e2fc5a9170c35ac9986914a18cad85ad0317e3148c90724229c8f9172962144b8d611316d6315b21c1c4fb15b53c7b85f90349c25cd70b32dd2f)
(k 9 26 0x319964bc588b304f0ce0a97b0cb22c0fa26c8f94d1fd3900a9964bc998c152c26c30c1528c32c458a346413c51a860892322788b1ec22cf70c10c622c1d4b32bc22e13c7f11653ca59431663dc448b12b419c00c5695e2cc659f62268582e227a2647c8c842893a5e598a91460ad44cfb089484535171420b51ec3f94722e27c6b8a710628d0f07d95a45856a160ae1a43a8b50d609e3890b1060e290897a662163389390e1ee5f88c9466594a05793622c6b90f19e8990b41c2f625ca088730cb18b318f3ec28d4d09395ac28bd9853dc26d0f09b112908878a359c2fa898fb45c45c1129c8a92323152317e53c678d714e45828c6b12e43c2b64c9161ec5394f0893ec8cab229a85889899946838b183898f2c62928491653426289a1e50c8588707f4bc2cd1512d48444c45c433dc224548c54cc2625491928c26422454a5e47c8592125ccb17432c6b87d14a3ec4848b06b2bc4d8938d93dc5f96e2ae9188ba5e8791f08b52c538ad16e21e48d0709763c41887097a1e59861a7229625e8495d2ea41c969192924e45391758c43c988ce07f43d6b09725e7d84b8b350443d0b10b50c0cb1fd1310f30c44c5324608c5994f4cc53c249461390ae2e2388f60ec45c6b07b4845f94f13922c2fd4111726648ca78fb58c14c9b0c311351c630690d65686090e2cc4242252f15a524608a52624b452521122a688c9462465b95e3dcdb))))))
(br 88
(br 131
(k 8 20 0x2261265a889932272958870a945c4d8aca4216a8784c93b29c4ed490bf133454529232161362d5130c52bc508a399e0ca5185d95a27642c439232ca44cc14dc28c19ea28ca6885f99f2ec3589745cbe8d10d152448824ab2114344ad0d71e44d4b52421a2518b71324e8758c516f2bc4851308712627c568b727a91881a8214667887841a66132608b520628c679ae08b44c759331b62bcbf23c40c564628910d2758d708b53435d170d7104454454c51ae104968914ec3ac9aa1622ea289da5611712e62860932244314bf2ca0911748b0af28425cd7057a2e6784c8a92d422c7592136c1acd144cab)
(br 151
(br 96
(k 8 24 0x8712a2643c8ca1a46285d9122a421c570d709530c9709724430c4b96d2622446b8c51b621caf04f24c2d4438930d63acbf16b27618c81832a6e538485292664b447d351521dc5b96d28c3ec19d292cc25c6192e6d89395a2648196b12621c9188796e0754f44895e15ea784c92a2a42b4450fb15e2d8998c312621c6292745c24ca7055252564539152721e4438911525181e4ad2cc0fe318430b62a43588709624c518b71dc2cc7597e4785349a8d20fe26493ab208246893a8a2729888a92211a1a5692921272bd291293141a4a907f18626440c8f3acab)
(k 9 32 0x244ad2824cc7d83f9272bca78a2a3e48c4e4508ad44c2646710e2942aceb1262b2504b30911129a88f8ab2ec2265597e16917eaf93a14149cd705da6a06344c9092321e47c3f90d30c538b328c09249cab14e2fc2650d2d424c274991462bc3a8890af0b45293534449c598538ad242224939861a228d032d215a5d8d750c5245514514114d4e50d26a1a47108714e2cc7594f12e2ac1d84931412633c759ae2cc528d110e21a5d89d17e5482847f15a15e538a31ae2fc30cbb0911ac1fc968a5a4219c3594150c0d6ac8a52d643852d5911540c968a928a9aa6e0fe2b2628b511a1742a4d124e33c5d8bf13b15421cad0a34c42865189694806468915564a3923068986b68469662dab181c4eb5141e53104f29425c4e8d211255844a2627a3ec1d92116647c9b84f0921e45186b0e250cdb0818a530cad09d21c50c911452a41f6a38872d6594449591222b4898a515617d2703f986186938ee15e24d4f14f1863acc506288d1d4a19152264cc9196713d2d48b8930be43c2d89d15e3ac5494f35c36c758579a21543c83a9221b63f861a262965a8938d616c44cab07f45c498af9890962d43588a98a0ba938872e2294498a5a468197e0ba314949172b635c1752710e4848f94311f12c16d231ee2962f99e1265091e1261322d47707723c2953d15a4acac83b98a21e4b8628fe2665f88794e0a92ccd11290bb4348788f08f2743ec8792e1a22cc5f8d70ee4e52730cb7))
(br 156
(br 96
(k 8 24 0x27a3294550c5648d24625254894b7a0af194b70af079194c515f123194870eb23e51c8b8b717e2b44a48715e4b52707703593e32889099234499992ae28c538b535c13ebe8c516e1c42e875126114468a3154264175276242a445d295940fe9ba6245453ca725a2d4ab9133ac439032624548b9231ad2fcb287718622e9e83495a0af6a4b293d04245c5a88718629c3b8a31d416e758af24e1d43ad2306a4c8468692248f06194f2ba5ac5a84b25a50c9992124e11aac9992be40c4391eb68194194eb065235451122bd3512713145c9b93517e29c5997b2be23c5b4a30994546288b8892a422521089a8a26ab68a32b24c49b83493230c5a8a727e4b49d9033acab)
(k 9 30 0x599d633c8a9171f644c998898fe11633cd10868930926895e1d66d8628ca4c826d032524cc898db1263ac3186b0da2ccd709b13e2bcb50459a22bc5084b0d24d46d8b308a9d66287596a35c439212ac628f726616c7d8eb106152558a710e156ac88915a1ac9916606421a4d94123e45c4f94719e458919a20d7264930961265791e1545d822c7f25221c9189309e2ac6b91f11f5ac5381f95e4342bcaf8c50f2454908bb23e298ab93715a2bc8685314e12ccf0cf04593251c948db26624c7f15e24e4d8af9661e42d47115548c6b9151763388b90d24247ca98b31061e4a289b176a180d2136ac83b174498891d63445685aada2bc3287502a18a26cdb2644685523c2ac2ac8b4d4c30ab2f223d3114a11330c6b851cc350c0ee618395348a9031ee47c9994f1d6159252a19a219e19e21c9b29433ca910d2b25d814a6057b48c9994d6a450cb29374c447c618a5181594a6a7624250cb293b1ae40c4346896525a48d13176b684b50d2b2a0844ca922a4a4ab0c307f25245452a263448fa6a5181248b12723c5297e2664ec3ec22ceb136949311212b2514a0a6e0c54a445a4626e1c8a111f28c20caf14a1ee49c6b8938af4a48f1272641942ed2911e54830c8f1464c4959352768a8758265594ac27d3b2ee0fe5292d09b28ca791f11f5143ed4727e2fa276ac9531a235cae94749c3ac2fd473dc53531434b7))
(br 161
(k 9 28 0x9623e0a5a46234032b41241521a514c30c3564eb08240cb189927653c9391328a1d4d112917c19e30d2313e29c8193604f19413c8f25229e8683c9a219e819271740ba48cc326a27c690a30e4174a90c30f21a44892615a344a512926e5ccd708f136344b504f1a21fcaf0cf13a24647c90986434bb04d8af0fe25caf9862a4db18a09e13643c9715e4dc9392321a18a21e61ab210443ca29792525049b9331f626c9393207925cce98915a988a51210c32bc8796b10f57430d330f21745694f181264a08d216624e95a3e09e25cdb0eb42c2549489b2ec20c5995224e28c5d851a3e42c27418d290f45cc9484ea1e2d4a905da3e9b9ae5b8538b989f4dc4192d25644c4c875a7a1d6a787515e2b213e758bb1864dc30c7f14627a5993116a13e4dca71232b52907f24c2e69b9221d64f49891321e27ab68a70512444a49391321e29d4f1955f430c930c32dc54c89ab214f4a4af15927a5245c4d74849b91e60827ca31ae2a6689030d11b64ac8b8b51764b9271522da578249321a41334d46512640cac89a98648c8990f03f893ae624e9bb2a90875a562b4a789fa7a24e5646195d2062a48f0bb4b42a690ada6083623686330c028d11522bc8b8990d2c084d4c1244344a5061a1e58ca589f0fe3dc5784f2161465d91727e49c9590333c89)
(br 166
(k 9 23 0xac8ca1d622c20cbb1b65644384b98694832a5617611a6188b18aa2845c6527a4a86b89b9863b86b92d1222bc619322e615c6183b216244c289ba7a5981526d95e2069189328a42c24c7593e28c598819864784a4c511a30c23ca585625c35d0b0532ec0ad7b20628cfb08f2622429eada0a64fc20c479d60fe8b92b0bb12e7d89108d2243588705d30c174770772cc1d4628b31f64ad0b2ad352ec9d13757c9e89ba5613ac494125a0c348c9b08f33c2754502598624c6da5223e13a879322da688918949b68b822cc142c4486195611230c42c448c152c1c9330c336cb68cf2063ac48a2610f30c6d93f2824b42250313e28c4b8b329e3045d88999e3ac9dad20d25295a43447c959232664845d8958a653ca08909f61168588590f26c23ca507935c1e5370bc8f2868479412f262c9f90d25ac48459522761e4d10918aba562ec7598614c9b94127e186968f72663ec23cbfa42266858a91a2948348949d64349193b13a1ae598fb1163dc5192b18a28a21e2798656430c9708b26c991232b21fc418278d221e5489d18613a5d9372bcb7)
(k 9 29 0x61b2a3152327e12c9a90eae90f2422e61a5554a430d2d0691d616849d2929e61496955342644898825d48a893a7a152b482b89f0ca30c438bf17645c909a1322a284846b22649c3acc505727a4ac1d96614e7d91556416a948c314e4d42cc61a1e4848a9174c44dc8991727a6a47d915129564af13714e54c8185f86544c7d875a8a2cc57cc3216b88b88a793d17e27a3288913529c53c554a4195311761f64681949919c4a86192e24cd70bb5b40962b26d8ca4889b86ba423ec8991515251824835a5649c9b90359453c6d8d715e5b4a39851854b44b5310a92665f851aca2b449c85a7a21681857a2a0db2bd1716528e488918892526191e1533ec4552b1374a48685792336c538b313e4fc4ac4ea1e24e5f8988fb15b49c5d9361322b211e608c52bd4f0ad887a769494125a3ec908939762aa9984ea2a28eb49ae13b4ad451312527b88789b14f15a948598c549c1fd35256344aca1609b49c9e9311ae6044c54527e3dc2cd0f14624c23c3c9520a942ca70694cc53c971f62b44352b0d7454234bb0a922a48c9497e21e2749b94124617c5f986758868548e24d43a8aca425a4858ad294b7))))))
(br 82
(br 166
(br 134
(k 8 24 0x16d27222c8930c344a3206a19572824e50908927240cd48ab262a88390d221428c989521e4508a18a331cc292b05789c9863f879059a72549790448fe8493215ea78958a312e4c45493642c1f69c9090d21e46d89c9092643dceb04f12e61891a6218e8789d1525b88f92f12e42c8194b2d22ac9b8fb2264c49091715e244a788912125e679ae1f62da6187b22e5da464bc5187b96e47ca894312f1d48585511a45c6385484126c21e4244d9172a4711f61ac26cc32420b225e3886196e23e5489b216166958909062129184dae2688548b72164848f9172563c8958a91a25646390b244508519172eccb)
(br 99
(k 8 29 0x4f4c31390199672b44489347c7f1660c31fd1306da2e272959362141fc8993a28e26c8b9591124e45584d97665889a5a12f16665a42136136618b32b28784d88783f4e48b94f1a2214488cb31636c8792d262899091125681b644c959435ec3c9360d2b684f12a044988eb25a47c879864cc1c4af0ad1549085bc714bc52c6593a2ed23022cb88fe568568e22666c93124225c47d792b29a82ed431322bcbd8d92824249c85d8554d49894627a2828493511f25c4cc4f2424acb48a314b564564489a13026a4b4941214214bb109224514959b28589189893d26a308919b24fca28f708f116254a2a1e4b425ab79321964b8458991a225d1f0c32460646c94f3124c4a18d11462469993d1ee4b4b4a820b3242c0a5623e4bc3d95f26a48423cd925a4ac4da7212a12a9997611e3dc578a30d61fc3d9351364849d131214b7)
(k 9 31 0x22628c678af89b424a28619d63ec3093f11f15e4fcb70c352c6d8619ae4ac30d030b342c48c519761334e51704d96e33d0710a0a31ae234549660c25b88913620c30cbb05488513d44cb310e27ca784b96e4d48f89b061a2668859a1622447cbb0a2a1221d2132c2dc5d81dcd117626ca34dc25c618d145c25e5d88924235ca99371a23644ca0e07f30c214a316e5793a2b447c2dc4bd893449e9031360eb2dc438951ee40c5189126e51c2a87f48c424cf1421166b8689091ae908688b7364838518d921e568a989726e3eca790713a244508d744c4482dd0920e5791713236c3590f0e244c7f0ee5b4908191961649783ec8fa125b9430d20694bc972d20c43449d07128c20c2547f2443443b891564564550d122e47c3b89d1466c88b91f21e1a45792314646846822c7f5f48907f07555cac8693065b41984d16e4c43592112e274518879123649b30c8f09104f1ee254a58db27e23c6595a1d4458549120cb45d0910a22e839510bb284242478cb3446b84295e1861ee6587f2064dc4799e02e9863f9321a25184c91742c4d8659662169686888d08f244344cb10a35c1dca295228422c890a3274624af9352cc4d84ba16898688a31ae32c838f72dcab)))
(br 154
(k 9 27 0xa90d141c2887522e1123455919e30c46430c5fb122325495328a1e430da11221a53b3325d4979410a2152ca86593745c3a8e2112344a307ba765b95927419eba89d3649c8ad067a0e07a11225c68903464ad0ea234ac85924214614625c4bca920e6587f1161842a46796a1129e83095a25e5984589130c41c569762e856897216484bc89d15e5ac458ac9762a4691420ba22e569b205d41c4b96e1462ec7d8b798654c5392b0d222e344ad08922e5f85196a2322d4a90bb5142b4a11661425b889a4e146464939969c9560e23441844acc314627c4599908962c98844a8625c6895a22e22d37282113146358c31161dc910a31165984e489089364fb0c31564849187510e45c9890b1d64dc7b139122bc82eab21a242c7d0eb2165c4918752b2484a793124e0d68baae0d92b43e96e17615a558b30e222c499592841c46892124e1143c8870ea2d48b97e12e2ec2ac5a917224bc8a10448e22dc348ab2329c9311192726255932cc7)
(br 178
(br 99
(k 9 24 0x1452aa56c1309b55ca59712f647c9b8658861322ae65ab62dc9b91723e2b62bc6da329c8951375c4285310fb3645d99519e9188992b2d633d472be14715647ca089732c5d92611715a898770d651c498b59562fc8f9a71762dc3ec7b1d657c48c4991e3f81d836c8991f51ca592b0959121c43c87d0d61d4688898a28b84c96e0c2a0a721171743c9892d62acb394726233c8691956427a8b9472824248c9b22448798623e44c4e491a322ec6d897296434879460b748caf84495f16e5acad33260c9693f126244b68a315751d530cb28a24c51a1613948ccc8ccae22e2a397926e57cb4847c8b90f1d64ca32246958664991274e46c8bda121325183f92259d4121a0b75c5310a38ad1133649921a464a0a5a13230d454e4bf92b12a5145d89732a53c8690f1175048c8a30d632ca3931564186224ad06b28c5d8b515e678568a5a8a4b46c94142c4f446485a5a23e9c8a98bb49c9f92b10b1fcaa8ac8cf654136968eb212b890d1094c44e42bc4357c56498ac6c48b88b713224c2651908f216678bb06757ca29170ae11e2f87f14543030c7b29e5bc4b8f724e3ac5da324ac8b85a99608f4648695527e52ca293143c1445186593230ca588cafa2ed4309593236c5d84ca8645c7f06b17650828d1911e49c5d99e0d649c49ccb2ac43ca18430c31dc93abe0a34646592715a5f812c7115e16c498c3156214518bf1d447c478d90d643c10ccb2562845d8ab2dd2f)
(br 85
(k 8 31 0x18b2de58c9e8db11a4fca58579328c84c8d749c9f8d11524ac7593b2963dc6d887142214468509762fc214cb4e41968b8d94c41d68ca5a0fb1969c8bb17e235090a943420c9e94b27e40c9b92b2624b486a8223254c3f97529653ca090d1224b49b9460af30c44c5f88b91224e848a71423f85f91a2262261995216a3ec930939328685f90a10a568899961525185f4a7a064dd51099152234428bf27e22665a56152968618eb08f1ae9392b1ee8c82b4892122a4869769785a8972062b444c8b89530c9b0849392fc235171192ec41868a5a1769589916a32c4d8a141c32d0b12b11941cb7)
(k 9 30 0x19e1174e44ec7130c1e4bf2be49c428a72162ec5b8a19232264fd073443e88b05243c2c9071ae29c849191b62864bcb70b725446830c6b20e3885b92e1ae5086d95a15a4889f1192fc54849c7d94321e6194f26247c3452310a16e10a979ae2ae48ccf04c986b68264c32624888f94e16e8384c9522963ed5f09c96a16c548d745c438918eb13621c4186b1b645cbf0b706b30cad54c5784588d02fa2e22c9895708b5449691f30206b4e4389631228c98623245c4f8db2624b49b10a17e5488ba96232a18244c328c28ccf0bf3dc09e2b53949c49cb74dc25c5a8b72e265812a619f61969189c9d60eb49cb712321c48d6312354c48d0f12351c20d0708719e5c4a313908b45c21c8b95923259ccb25a5c51308d21e44c9893d20e2b45f8471f63ac099655512e23f8a890e0f62a6a8abe15a8c863d1349c1eca911f2dc44d1714b33d2f12f28e2269e8a929e3648c8d721e41c2dcb39a23a2a995f10733cb189f50d6f0a29963644dcd12be52c438cf22e24c89889a0e28c5690342c8f03dc851b632c878950fe1322796924e196548a12dc8493122e1525d8890cb33c2645494b20644c67a8a08d2864889b112618658912fc2142fcbb21e554969451862dcce9710ea144488a11711e4505591121520776c541312224994bd0d)))
(br 172
(br 134
(k 8 23 0x16a9ca4e2349789717626ccb11e16e3483513a2540f65a9321470b751435932154c094b20625c1a8bb17e3c83e8a112a274a58791760a22ac4e8bb32c4ba4214218eab9210fe26c33c5b9432aaa398d2a24283457312f58c9d8bb0b62749b89ca8625c234c30ba8b8658d142c285231392767648595117655c918950aa0c4b484acb716484a821271322fcc296d0b64ac9088d2769c89d2162ec8901e4cf0d12acb889512e9094128c13242ccb11a24e286cea5e488284cb1362569c8b714665531)
(k 9 27 0x618af96e19618622ecb89b9a22dc6ca7251c858b8a86186ec89bb3a62c4e55330a16ea791e0ee32d3109c93731651c8b95323c519310af8cb0cc2f9175d4bf0996245d88b88987f2be4bc9921e06926ccb1092425b890ae224e4388b8aa28c8598e4ec4bc1b23e9a24ac2728b8cb14323c9ba4e132a88909662ecb98ba97e0ee32cb99430f23d88ba1226e226284a0a4e50c4b8bb1b25446893611e2a88d055a4250ca08992765b83ba1643c0c312ea1a2e2ec5f94712f544858b7675451372664ec818bb09324455a320d94e4858851232dc8c97515e6244c8cb2da838232505273125d43f94329e344838d912f25c8193226c4689790a5b4908891764e8658d10d10939c53452f3021a46c88b08a764a9863a8642865afa4241a4950848d2164b7045284153344850853643509d1e40b736499a1e46431d1305089d16e4fc9da5e50d0919e42c518d291719e5bc790c713a2764299610a1174bcc68d127633d2737a23c4256f09d05485bb22dea98a9aa22763ece289b1ee4accc91321624e6c95615681891b024c8c096f26613a939992a22ac0a8b50ab284818d951416e42c994dc33c5f9890ab32c47a0e15e19e48c7f04d9866195725e23c44d890ab22445d43025054a38af0b20f25a98e256c084d9a20c71fc9382eafa6c93215656ca292f28e6586592f0b348ca39032be4289191717e2a8a1aa641c57c6188f2269b84d9461560fe9baa214349cb74e53d))
(k 9 32 0x10341d3318631c4b95714648ca587ba4e4c41c483a864ac4292d246348c2255271ee2444b94b2da24ea28d70b71451963494b42c818be9032da514488ae10b31c851234ac0d29c9431ee52c4aa3e33e26d170b328c30c9c95e23e96847d2d2d40f61fcc72b44fc4b5392ac32c4b4ab41c5148588512d28c4e4ab0cb41ccf2641452dc9f8752a65c49d96710e2d451931246ab8f713a33c36d432062ac8387597e2ed3709913933c5b89caae1dc4a85b9394245d8858a28914accb2622fd0d1511d51232dc4f5270ba8bda4e30a322d4968a892722e558b6a1a27a4cca190723e48c818eb12228c5a9952a25c5090c311e47c838b515a3ac7f1191394253712d25653c5596d15a16e3492716a41d4515f24e4f49699e4ca5e28a54447d0d5a41560c24797e214a981fa6e1b61764196e4342eca308f256464cf95727659855a8e2644bc8184ea3220e5d8b995642c5cd0d0ab51c0fd1735c2fc5d8438a31264796a2be9885d93721aa189708ba0648ca190715e21c9b82b97642ccf08c91e2de97855a7a27a3dd270f71469c81dd0d5540e23096e2326d88b93d27425697a8a0231847b97e1463dcbb32ca90eb24e4dcec9a93325f4ab96d28a16e0c34b4a320652c5f92f434b48548619968b84c92341c5e4ad14501f4349d90310345ca9843a6e08b8e22cbb230c45d270871325584c8ea12f45c99aae22e838638eb48d39054a2e9e8ab8a31d68589c8a90ba2545194325e2a65145497d12a1f43a96d5d49d98915a2eaa889120e2ad193444f44bd1f27216e9388493616e8c88315a4ac2b5170b742c50d5309d41c4f4b88fb21655c555852a624ebe94b20645c8391e1762ea8cada21649d2d11716d49cab0c30bb2a46392d2561765b88ba4e26c4ad1910724e4a90b514d9)))))
(br 76
(br 148
(br 161
(k 8 21 0x4e44f4898d230235c5198d2964fd4d2aa27e8583492f23252c9c9d622627234afa14f2b48f8eb14e28c6b919152b287592b3acdb29e12e6b85ba4e0f2498a59862ca8986d9521eebe818ab29552fa8994f4e425d811655cc4e48ca8e3e8999130358fa4bcaf15a4f4a6a2e165654be85b95236ca594d0d132c9c8c54345a862852d0d594aa8b296a654b18c127a226ab83c99d6349993f11312730c418c50ba2746d8cb0f229d1710d5342724fd656045943052746426d0b56442c24d130fe45c30cb505a98e4d8a9033d7d26c6595a1d649cb709335c8f818e618a792e1e8f70fe2ccdb51427418e568ce48ca592727215a658638ba4342dd5514e4dc5185190d0ca2bc5695218e49c869550d6564519362d414616e638eb05a53c578d72165a88314e2342087d5944f4448651462cca79652964e46589b36d09)
(br 151
(k 8 21 0x12e2cc23c2d4971522e89d15a29c44c0e5592564ecc697b2ac49caf564578c71662b45397131a24eaa82d30c518a3b124b41742721cab2868a38438eb1462ea1210a156564758870ad15943cb3174524af0851ec61abe2128f8a384125a8c8848578c116629c958d12a41d654a8a5643e81aceb14f694c510952c57c2a57335c29c578a321e618638c60fa8c92612730c2cd0f0fb424638d71961ae9988519f3ac4ac6193d4643ad3715b1f64ec558eb15e28cb52dc32c558a314e47c5b8af8c50a6618549ae18a8682a54f4242142a4674f43153714f21275889061aca4f5190c32b4db)
(br 171
(k 9 29 0x6398e598af44c9f9331ee4ac3e93b1d613e3dca3a1a18a538ac9792aa434599d500a5aa720eb4e55f0ad36c314a91ae2466790f23213d1230728c9661664687f07d2a428a548930d6224638c336c49d9f01cab2538548a745c3ac8996a6083142ea26344958cf16a64449d591ee4342bc9b6543046b86292b36c2d4c732a4ec4f5270b33445389b0c233d0b15b2e653cce9a526e5349e93f15e4ec7b9891ae234a38db14e2e65486195a4648590f60449c48cc719e53c9b96726657c858bd90b1522e8eb0c335cac8a71b6848ac83f982464a318105d29e45c3fa8a072232232cf9824ccae9390fe605590712b21fc150359663d89e85aa8a6188c91335c5650d11342c2d4569594244ac8987596a10e518ae89f26c49cc31092b48ca461453146b8cf1064244393d12e274639591860ad174b31823482cd1308f2a4ad92b3021fc7b93f26618a8787d1462b2858aca4643426c638b31868484da321522b444cc518230213a56b3e348629231ae6792613612e898a315a6d99609b4f4518d118a304ad92b14d1464acae92d28a1f4aa95b3ac4f4d715e1d61368793d14f42c849b612b4f448cdb30c574a292d27a8c884a6627a54c4f50b2662bd2709b94f42c6892b15e4656710d2320fa608ad1a24f4b38af3dcb7)
(k 9 28 0x75a564b49994b0ba3ecb18891a23dca793722e434858858c544c4f8b195a16e578598b715a548608c71d653c3f9811b62be578c321c44c8599e0c13142ac8313d2cc618cf1126b82be348a91166a4ce86b2b4438750ca4cc758d713a226618db2b284860cc322633c3d93f0c72bc3285b9ee104468751d635c6895910a3149b0438c706e4992311a152759471d32dc2cc3f9ae1ae1fcab0b7066618549363440ba36d4502b52cbd90b0a90e4d29673521ac4ac871561b6619230c32dcc50c51d621c4690b0972dc6889b5642a44b90915a2ac9f87f1ee6786388716e19452d5b11258c6794f15626c8504115631430a759526099621630426d8128c18aa58c124e3dc578a915a2d4a297b10d59c5188f8a936c1748f8da4cc9e836c4d8ad30c688cf1964fca78d70ba3dc30cc51592c693a2e24e53c6b9332ba56c30d2b1ee4ec758a36941ee4d856b0249cdeb120f247ca296715e6949993d1ee23e6da8e15e49c54a46156344bd88f1ee1ec47c8703f98a344eb15923e304678670fe754b503f98a16893986136918629ae1560e4bd8fa0c1126558d208f136b29672f224eaa90d0ea1c44693b25a534de95e17d49cad0c5186304b797927a514a99672ba2d456a8e28c2e624c0e47f5149197b2a424c515730d62b461b0214f694439631862b4578c736c29a568c11bd1f4a3b128981b67591f4345793316a3046b9450a330c565673026945693d2dc15e31c9b0af996548aface23433ca38899475f4598cb2764cd2715f2460e5590ac8f25b83aca9196518ad8a916ece8db42539))))
(br 160
(br 91
(k 8 21 0x1365193f18e3dc959151a931448d5d1a47b99925a534b2896a1636442cd71467581f51520e5788c84bc7d276919860fa4e4a78969ae5dca89954342666ba3e09d3dc8a87baca47c6b95525e42c9ea4e27210a8a8be8d22466c9430eb41c8591956441c59434a3e4b430c97a4e0693149d9ee25e6ca8a2b5232ba15c4e91f106254458970ad15d48cc70ea1d65a9590d612a8a84a85d1b66184e94623e6c83ed152f65753d0c72b53d0ae564aa87516a11e6187d13a47c594d71b21869b84f2ba4fca993949d09)
(k 9 30 0x3e85a98a15e4d8771061a21b49f10a21c2d468966186424858b523e6c89795225a4f4b295a15e2cc4f91f10626c6b92a13631c8c94616a32ca282998a8394d1375145694f2063447d93949c2acc512726c4f8629523ac30d2b15950c32c9e9392562148194346430d0d07521a598a312f0b31a2938fb13926c848ad45432d0b0eb0cb35c84a0e47c9683ad331462443acc716a40c23e9790d22a55c6598642c35d070c30ad50c9ca12a388b8d72a24254d11f0874e453d2f2761668c8ab28a09f2cc8f9ee1565188fa1a186958a692f40c3ac93a1624e6b895a0e1523dcac86394349c30cab27651449d2b13e41c858a312f1ee86996b58ba0d72ac2325598a26c818979662125a89508f25e61861861a5e35c75a1a0c34cd3d0d13dc47ca309599e30caf0af14318a5990908ca5e454c31b242c5198e10b2fa658a91862bca883f96a1526288515625e638659ae25e6c94311f2325193a4984795126e46418e3f95a24c858831ae26e9e84393609b21d4d0c727c24e9c87d206214578751190ea97884a9a24c9d8d72cc24c9390b13e26c6589696a4f4428ca2a242cd9042cc724e438b554c32c5992f3143642ccc512f32ca90b31b231ca30b6ade47c23d2d25654cab95d27242c8ba861860af25e849152965dc3e8b52b249cc71460d24794f1522b268830d4d54c9d8d718a4a868a0e13d2b48389396a10e5788c96618ea69430e23145493a16615e759ee2862bc32ca929e35c4d828ccb33c3acc721612a2e89798a86a461222746297716f5b4ac9530c5514868569364fca789f13915e454bb9451ee5b44f89d0fa5644998e1662bcab19618a6b8a2a161fc11e1d6559234e48189709598a978872a64dc568af2a42bc54a121d626c3aca995658c318832ae4dc91903212838598c328cdb))
(br 172
(br 145
(k 8 34 0x2dcb78912763aca790922627c2dc6199628c688ae83d50c8b99529a4e859a7241c3ac8394f2266085b93627a6785b9b20ce5080fc234c321e67c4994f13650c8384e96e2cc8f19e5785985451313657844d396cccb8db12733c8b94320e42c5b8598c54642bd4913d274365094dc1822dc4da322bc6c9993022ba8794d1814fc4f5332aa45c2cc26ca693725624ca18cf0f621c598c32bc2e8c533e4bc9f8a316e9c85792242c36459a120c54e46889d3ac464a1a92226534ada962727145b92f0ba1d6628b5a4e182a489faca18a6791709b6551531c1964d9361fc2f84daaa2cc498cf25632c3b9671ee4cc9f90f29e27aa389caba52cc098e2de318b72162ba4e54313d4bc23c208ca22e31c578cf2561ec9d8eb1464245b90b4dc32d4932a34e4f551122274b50b9857a5ea4985256286a696b0b355c32d511432d432c9b14942c4bcc51a215e424534629272549796e40d0d)
(br 151
(k 9 27 0xc33445a95615e6c8c128628c57d371392b6a8857a0e1b23294910d43c25cc50af0fa8a8ce8a72924888986521c22e4cd2731c4549b9d618a29c688b30ca8c8579270af33c538cb12731c628509661172ac9590d27a4546398628aa1818e9cb263dc4b94b26656c8794310d49caab3a244594eb0cca4e53cab9331d6694c694525641d490c71828cafa10e2bca290f2862443190d5340d6598eb15159418e8a98a5245185990e22a8c8658619565247d0b355444d4d119146455571131992ad451150ab44c664c74ac2ac5995107215ca4999286234a694518e48828c4b8ab0fe6ca1a18a4e46085b14643ca894323253845d3912a32c5996a2e83645d07f5d4ce8baa922ca9c84aa9a16aa385389e96aa886184a8ba468558c72242d54f05d454839191428489d14d22a18a559450c32cc8b8911462bc4e8518af1668688194e2263190f14550ca483f82d1869e844c7f07f40c4e51722a1ac538b34242fa8a884aca23d190a48eb31455a964986188793b32c464eb10924c9c94f09c9869589395624e2f8a314e21e514f726e2724550710f21423c30d2b2bc434fb07f534b708aabe11aaa8c512b5144e4eb29e2dc8384891543c455510a14244354310352425c1a49d27240ca891510a4dcc7a7a27a11eb28c3464db)
(k 9 30 0x15d29e1f69e8eb29656ca989ca8a524aa8559454cc44d0712732c41d191132aa4248c9b60c746489a5612716e6395f19ea18b29075e44ac8c93a1d632d0f0a2a3242495899a869b94f33a2dcb695b2962be7d81c9862be6592b49c5b57514e43c4e9152f236cca9551465249b89ca86868555335c432c434619131462bc5bd334e457c89933122a28a2a1e554a48871274f445489a1209128a57c6d8d119e4f4ab41c49d37145099a0e40cab46443c2dc7593332c818f712221c898af14641c0a8d12753b14f21e30c8194b2923049e9070629514e43495f13650d1310e24484a9a2561d69f96f19e28c6582e8b74cc4b94b21e266848514cb3329388c9561964ad0d29a858272898c334e54cb5a6619642d2b11950c879652aa232a290d12b33c3ad3f0a289120e42c87a8e2bd4d11921e84885a7a4984489510626e50c9b1961962544187721c304c50c51f44e55508753418a156106958fe224358f74e49d90f26633c6587d17426cab94d2162343487d28625c8f12211329657ca193f11e22c214af13e55d3926e42c4a8791228684e45d2662725794e13d2ad150658939869c87d12a2348a94d42423c55a3218a30457a0e2742444d91926622657889a0e21c3154d2164244e93f24c31c428ab11215e32c608fa1b42c86914e424479421560fe25c6189d0d626c8c95e29c8390936d17)))
(k 9 31 0x1572462b4658b327a3ac9d9473b22dca1824654d131862b5131eec090d05d57c604d71233acbb8c0a769c9d90a91230d71d644d2f06b5ed39276c4889a8e50c434b71a416e604695c42724349f8d2a4834a161131b25acae93f1ae42c978b1b1a5dc7593b1a50f113156275510950c4a7289af20c30cb3ac868c71b60d25ba7250c5195121e8f8cb917292274879712169989593f1174bc44c45c2ae45c3146903251d232fe59c8f92f44cc720e0d28685787210d4bd4f09b12b2bcab02d4ec1b6869ae15620a720a948c608d925e47cb595122e5e50f10d10d1866394327618e9586512e2145489320e43c434b7b12364d48ab10d5244e90b2a675844c6ba7270c8594f2763aca39a12f2274a997110f524c5a66b68628ab0c51863025b8858d485ba169198e292b58a99ae3025593b0c351c605371a52d08997b1b641c9d8652564348b9632ae0eb31447d4752c35d0316d3dc6382e90e2564da721d65b90f2e221e96897886a2e6144d90721e44d5f1b150c21e30489af241ca79172563650b045a5a47c6caa2a288f8d912323c8195317931c31c86a1641c21aa493b4bc5ac2f29688f11a1fc628a92e6919032664bc9d94744c20e2b4bbaf248c97886a9260537091a925e57d09b2ac4bc8f93a0654b44e896a1e4bd4513b216959172441d68f93b12d4dc518a2a262f247d3308211f4b4d91514ac28696a922ce44c9993b13a4dcba8db14654418442922918918db41c544a2a5e5b5951330a3aa236d13342554a797127e1668698129241c285390a945c63830d2f50c1869785696631c8b96b27e8f8548cf0cb1c53b11716628e5691a26c22699a160c70a947c679071753711f21a42c579572dc3122846d92f0f66396d14621c489032962a431d0b09515ca884791a18e2b4cb0a912a6b89c8ba18e328548b72744bc9c9511462dc8698614316e6188719e2b4d948d09))))
(br 70
(br 154
(k 9 32 0x721f62fc618d245c678b70a95c44882ec5d19e30cb888336425d212b217e628d114e15d06922c8b8b30d6608cf29a30c4f87d86b2b413e349222926892118a292508c091215a108538608a15c4569b20af1126087d1463ac2c8791b230c3b8cf0af2842bcbb1663ec28cd116e29d590a10ca1a4714dc0d728a3485d1f60243089314e28c388390c5364688cb194ce8488b21e4448a262444c568cb18633e51428ceb14f35c598a28fa4dc695890a329643c7b8b355c5f88f943484674bc85e4655153913914345d9930444c5699e1ae52c35d1310e2bc3c87b1861c4449212b22684f8bf15e2cc9998a9482dc658eb15e348448e22fc6c86c94620e68851986065952a68a718a2fc1c4d110e664410c32449d08b91326649c6908b24220cb593f1a25e4998bb5345e493952544cc85494616429a488a11822265481a4a95ac01d2111335ccb29e4aca587514229c3089d2ca664d487b1712a4a8a5e6c47d97d0b23ac9b8a345444c226628891061acc11f66c830cc115e3acc08fb27e28c6b8894a47648994d089982bf89d18a67493a060d94bca696e52452c75a1612f30c44c859b25245b95a1661a24cc44cc315e2ec6d8bf1d65448198235c2a4fb14f66444d171130d72a4608c332c2f2454c115a35c7daa61673046b8af146948a703e91520657c59d173047da5607215e1f48a8fb1ae30c692524bc248590c2628628a314215a998f71763ac538fb0c140c5b51522e1f46b8549963d8908d72dca4a7214f266348591ae6749b860a5e2b2449a90f6266508acb3226e2895131242c4e4aca421821f4c51134ac44c608af45c28a81921146164759162745645789c952a68a70a93442bc609222b44554941cab)
(br 138
(k 0 0 0x0)
(br 166
(k 9 34 0x1372262622246291f12e2ecfb2d22662768fa8a36451c9195213915a7d97330e53c54a5e26611e9c94545c35c3151313148c598cf40c5149ba0e1072bc658c228a23c8711726621d5308f9170a91953722c3acd11430b34dd2b02f8af0c5104c14e42c8a9116182438a31122b459a2635c3088999633c2bcbb0eb344306508a941c6c8b72ac33c5b8cb0f22ac22424a2e3449b034a7222c4a8bb12e2cc518d11591244d8ab0b231447cd90492245b98615e2b28ba1e2a621e98887a3ea490b13a28a28c5b93912a30430c30c5bcfb3044e8d128a42c15e60a2e1825991e15e30c759761130af4eca58db27e29e9790b0af4ccc10fb5242bd2b12a1844c4a796e1f645cbb0c52743150716633c658758d93440ba5248b982274b68c530c41c9b2ad210af956514364ad1961e491032a3e2745489197641c48ccf14942c5151708f2ac30d130c336487843cc32bc2b461a6211234459a4224636ca988f16615e5194215a4846193909d15655ca91a25ba1208b33c6a45687932c146849a2156ac9470d72bc3444b95f10e1e49198606735cb718a29e0823ecaf2f656444c8b10f2dc224498ad30c2bc7b9331962ec5b91f27e56ca28d750c0e45b97b14b35d37059a26484c52160a92468b8af096438859a229e20c658b30f61466891f0412a444d3117643c61824a5675982948212979862ec2a9450d24ac5b93105b9526b8a109b33c424950d12442b228447c692dc898d72f25243089131422c2a4eb1a226c61996212082519591961549892b4a432c488c345d0d)
(k 9 24 0x1391862bc52c8485fa262622aca494621c5786595a1962125b94b1ee24c3c88757444ccf2a432c850e2314ac88989197e5647d86b8eb2ec4c4b712611e59842d1328c49c9715a12e2469398624245c4c54f2b2578aeb1228a28e5652718628c578b72ac23c4393f2764ac9b8d72721742dd1f31225655aca6087b92122e44c848bea8a2fa898af1462a4b298245c24a72126428175452ca4c44d99615730479165302424891451262bc5b95a14624c4494918aae86593926e4fc958c30ab24c54cc5242a3857cae8d116e9c8972ca1643c84914e26c5785791216e51955212acafe24e1121d43593128a24c53c554eb16635c988c328a24982182ad8d114e1946788998a4ac514ad136a1828c5b85fa466a4425811131f42a8872b29c89703e952424a28ba17628d430a9286428af109224388bb1f6aa8eb26215e3d9a911611eab9130ca29eae8bf1a20a93ac4399661424c43a8a28a25c578fb0fa5988995d2425598226c570cb0e25149d0b3176344be82e96e1529b85490a224618710a192630c548cb1a22865ec999462cc5b8bf07f4ac44c650bea8e242498c316e5598211221cad1471266782e85faca84822660949286a28b315e12eb288f0521643c85791228c428a7212675591452752f01465d8b34e46584932a52432d2f0bb50c2dc971894c42fd232a42a48515e30c4d85d8af224ac88493a1c50d))))
(br 96
(k 9 31 0x449492d4859790622842083e88b1a4ab05a2f21c8289b24643c84645b4a4a5e558978d2534a19571491e4c89a12f2488a48421ae44cda9993120e46cae22922a82ac694c40e42093d0f21d625d4914211352caf15749cc88618a6a263148f87d1663ac3c93748452c3e8d94c412e4884f1424543e9275e42d45b4894e43ac9c8a263844855b121a449157555953522dcae87927a59455ca906917455cd70691543ec54a5e344518a716a0bb55cb28b5034a2e4cc9a95d16a4989796e47d311952ae42c5a8bb1962867592f15244889834aae5642285d25e2147d02a4931a44cc9f1762ba988790bf116758348ba0d223c970532cc224428fa2ba518548fb1165b9b625e50d4508f0a922c2a8970c620c358bb0a924c2a4b306932c518d114e0fa5a84d44f2be49c4b9590764649787f0c62ec4f8a9224870871f65685699509e25cac8b504b1f41f4a32ba2ec8c8b314e2dc2283930c2e2229592ba10a3c9451ae30c458d10fa124b28a71461741163e96a4641c8a2226152a292d23255843931027cfb3ac6297713342c8f96326218a8b95d0af2460b3314930932a5130fb25c5645490e226a28968872b415eca9123482a89f1952a4598b728a6b8214ca8eb116348a30ba35ca28a204795a349863454d03e8d250c7d827c652a468854a2e0d24480faac8cba8a5f49a8939128986b2f6624de93b2be5588f97628c568a70a70932b4c316e0c31a4bc959484534628452f24b4a19692ca5549a89aab228c538a92bc2dc3a8a23526b8b54e5290624ab22415e3aca59372acd0951322488690eb5243c8b6a7235d07)
(k 9 37 0x1b24e8910d10a1364988c75d42ac65a72164684792529a8509121562e8b68d9124284b711e0a34e48692f051a6a3e88f212065a5244a4626a498978ba5442ca448511661fc5389d12e1744f844926a18388b290d2bcb70895d41689c8820ab22490ada07d4a4611091e4154b69b20aa4e507089252b8832d3920ea0855a62272274a11225a82625087d0725e4688cb20e0d4488ab0b70ba3c83c8d9464174890b5112248284c71a241ca98bf1862dd392529a90d11ece88c8d93144289502eccb00ba458d732c4196e0ca9c93f26645c978d71fcbf0c21f635cb30d750c578559361d626c3ac8b2ba628458b71ee2fc9f0b71ee26c4d4bf0c2114559130f24e8658bf18a13e758d71365d81744258932ccf10e548550da13e2fa42ccf19530c5f8930f228ea28a190b36c0a626c988611f6549ad2726145d87910e30c24c9d18e658848bf19e31cbf8c32626555d1390c350d351092dcad0b996e4bc678b30521acae89710e10d624ab11325e3dd390b72bc6385b9762723c8931863e85d86395a27c558eb045274ae83e8f2196628870a94e45b90a1d5291b25d4b585b9421428389112a34811e9e92f0c2114a58ab16626c4cc8515e196628459ae20c2dcf70cb2b432c6293e21c508d228c15627c691ee2bc9086b10e36c32cc5176504b68a32746383286b98a36c678fb2122744285510e1164d85b95a31c519711e43ecd91222728383a8a230c1960964e92332a50c978931b633c30cbb08f2bd2927215a4289b1ae4ecb68d914228c488a920e448c08912e2688955342ed59))))))))
(br 109
(br 136
(br 116
(br 117
(k 8 29 0x9d26447ca70ae53c53c8d0872ac3187f21624c1565393e28c4b8ae96e0ad2fc4b89313e2665ba5e11f25e6392b41c4cc710aa93a13a34a8223e458574bf43c2645b88b25434cac89125a5088d90f2cc6b80e29993a1449a8450fe544509761762348d9312824d4948510ba244878fa29648cb994325654c5f827cd329a6398623623ca784cd3b21e18c948ab2fc4b92f09135c838418d72ecb11993024c4604ac96252453d6d1424bc91863863b0246d2d0b118ea6830a6a18e23650ad212926c518a712e644570458c2559510710c4bd)
(br 107
(k 8 21 0x46a36a08570bc14c14d2d23c50c9511b32c15581122a788d956156ca8558b28b146c8991f25a4d4770a9a1e1569193629a5b50d0571564343487910421a8191b02d5b4bf0ab24683847ac217a2366187f08a45c4588512e504309150f21a49a9610fa3288391b08226c3f91728243ca693f22a1942e8953021a4c712358c9d94f27e24c4388b11e6f43f8c70ba4cc169950da4c8308fa1e52909514e5b457c8f16e4d44d85895631c9488b0f218531)
(k 9 36 0x594c526e47c45c4597e33c43d3f10f2666388b97a1364b92f1561169684e8fa2ec12255a065042ac2ad3712a33c658bb16e47c6387d1660444e8bd0b21249487929c5b5534c445d4f26a534ab92d0d65ac57d3b2c60c4698a34dc26d7d08f5944f85ea1e2765b85599e2c265899ade29663881a1a276948b314d2a28f8868bb1664a498a86578a68574b7a2e4bc468ab2a64fc4887d4c4c297d10f4eca195125a5d486935282958148579332865f4a989ba7659486962214664a11171429589899948c2c851016a62314869551a415e48932276c08868fa1552bd2915d5045355156427615e81a9e6448f85d2a627c9190e41c2ce26d3f0be4eca88490ae4345589f19625a2f4a10cf1323e86393a22e0fe4c98a1222bcb11372a617a558cb21a34d0313715610a639162cc1f4508bd16231cbb05da5e5bc9b88d16240cae9734cd1304fc9d88f45c2cc57a6e22e8189f1172ac2bd1f15d54c3ea621964c88724641d1512323e4d49488b10e8589f88b8cf0e2184318b313a31c6591329e28c4587d05d29c1ecb08a22ac4384e8bf09d2c448cd30fa144569792c61c4518b30c643c4391a28433c992448594146c48c65c69a36292b69352865442f88b0fe1242fc6991e26c598bb14626e4d4a192b2bc53497a1a2662469b90d5642445e88b54c46c17e8da768f88d8bb2b24b49b8974a425a9791f44c40c5693e22a5b85d94b22a46c4789f16e2544d98e42cc3)))
(br 96
(br 97
(k 8 25 0x2f42b89c9352862f49d94b26e15c498bb2328b8478952da4d4859621626b97314632c5987d38c999430af65c3ad2b0bb2864cd1709a1e40f6719621c65988c8d60af2c54b07196eb987189511e488359961c6498a30972e66b87184a95e63a5e11e12a57885922234ad04798e35c818832564d8638b89291d640d2f27c1ae86937262594aa85722e31c8c95325215a8d88d96e2729a91529642d1f11f0b723c9d92b05699a94896a325541ad512da2529a83f92e2328d8479261794dd150ad31c31c4ba9621626c5987f09723c1ac871674bc23cad0a695a6388ca2e7185e89115d0f)
(br 139
(k 8 28 0x9490d0e30b2a9e5655f21a12e2f5430a11f45d82490d14340c999292bc50d8d09c9362bd554c45bc5544aa722b5151291654e463969122a690f15e4ac818cb10624c4e50d1552fc8d85098e2543a8af9221c63e8bb1032662eca6a8698aee2722acc514321a9d894a6a15e4385793246457c2bccda6e2ac718a69574346389d8c1abac489ca5e1229a8535332b222c4b8369629489fa328987184ba5648c4591913221c9d8455312768791b2dc2c416950c628c712657c919730ee98aca6242297d22a2bed490d2aa336a69350914643e84e4b14a42ba948c72722449935c15e50d390f221a45847a0e12a5b8e315625c4cd1b12240c1a50f0b75d41a51507f1421ae628b11221e42c44787f10e2149b1693122ac8d8aeab24689189b2dc3705d0ea15c628513521b4c48ab10e23450869124174349591641e4948fa464cd)
(br 69
(k 8 22 0x8d8ab935574a4835d6d0cd57420e4c9d69c84c88758c5589707d4a441c58ccd32a40c8da4615f4e4bf1131569b84b95e26a4dd0f099564a5847c8d91a4dcab8c521e2bc8ca7623e2fd3109b98a6394b2768f9072a22b48c8a310750c9a8e313618e8585353143c41c87a062367589d8d717e52c668bb18c4dc036878c65789c8cd1fd6b09b1323ac3ad572624dc5790f2dc1ae8184b85726e8d8c70c544c1fd352a21ae9689b8c613e8c89b11f2dc47c5b96226e9186ba1618ea58e309a9c65bc3f92321647c4ba0e09e4dc9893525a6944dd0315a25c5785798e0ea4289307f26221ce343d4f)
(k 9 24 0x1369b91926a5f9592361fc43d1f10f26e1ac569231c646c9898e54c6685796e19a8582b953216758878869d6b688fa7611e524899691662269b8235032263c832a3e26e8d8c721e13653d0b04db062dca893522a0f2af8512762f41fc9f1242dc590af1668c832a526b846a0643c858eb0ea5187b17a2dc8a9352a213b28d1913f2cc53c3f9350ce28c4891b0923acab0d71568982f4a316425a349552bc2acae826ca18c526a5d496a9e3485d0ce2f5310ab1035755905197a262578d74a42bc6b88791a2dc8c84d8b75742bca497a232a8871ab24d423d291569988393115e4346b8aea522069792e3e84648695e55c919790af53c2ad071190c69a97318a33e4386291926643cc71075745648d15d42c0ac278af1c640c8a94b2665ccbb8a321e4d8498af47c43c9d96e18e28c20c9197340c5ccaeb3210a878a6885a5a1a48796d10a0f4651512da31d1904f226948b690315e4cc9b95d1464a432a7221e4eca698721a44cae90325cd7027251897206214c5062ada50850a162cc359431192dcd709723e57c7189310e2dd3b1568d811eae9ae1ae8685089b31c1fc7725621c428868ac98e4986395e16626cb707552c18c4787f41c296b9a1e11e5cd03156166978518871262ac3f83e96e43d1b09f08335c4a50f20e4bc6b3ac99))))
(br 88
(br 76
(k 8 22 0x30c53c6985a2748f861a76186598979d618c5688d0c31a6328678e241c34c4e8758325b822c718c32064542485a5e85e9ae1743286328c2791b12e0642288b0fe174868ab075124174d30650924684b8755b42cc9d0678bd33a2cc8985f15e26c719430af5b435955604a08e22082dcc329e0ca6b88f1166288786996e4349c95f27e47c5586195e26cb691313e13643cc504b95e67875a0e12ea789c9350ba2cc628c30f26b8d211b33c4784d895a362b4c32b21a65586193a29671897853a3e45d0d09b1d68a8195130208ca6b8c32aa0d2478ac91a0e4c50e32f491)
(br 52
(k 8 26 0x1ec5b87719a244558c51a65d99e818d315646c9a9292164ec3391312620e4f8b712e2065f91f11b3ac3ad0f09ba1e2dc8391326c26a3887591e43caf22c23c19e4d91b23e16e7588992d41c334e30ab8cd1d4af22c05a5b89b19e4ec8986720e3c88a17e3348d8ab2765045d9392521dc499350da1c4d711f17e5689885b89c93644c5f8b79221765791e22652d8907f28626cd714f0bb4c49d10718a558568cd2be2dd1b09b2727184d83a95e35c1489d12e2450d09b11e22c23caf0da1164e8322a791e668aaa1a1ec2dcad4a44a53545c2dc47843cb72744a8bb31e5dc368910934ec2525244886d0f68792e1363f81ecbf2bc2749a90b18a25448a5e0974ec8f8ee2520e29d9ae2824dca59592264ec9795509517e9c9031594540daaaa1e17eb685f95e1375eca1929322ca894a3e2b28689498a1392fc5d09d4d426cd745cc3)
(br 60
(k 8 26 0x4dc1369b93521661c698a6136838b708b3ac9f881a1e1d6978970948b7334d70cd0d333c5b87730a4ac114859352aa35ceb07f26c19e6ba0626e40d0714f0a64d45b93b38c4ec8389b2fca713309335c4f89720e33c7182d2ec4a46b81991e3f8d32861ae868e326e52c8d887a5e25e4b8ad3343346989161caa88b0d72fc35d3b04dd434c44d95f29a34c4ea0621a1164792f13140c26cbf27661c33ab208b13a669760fe35cc396525e52c48b324d5170b792b26a4dc94a2e46c9987184b91617cbf16647c26a8b8bb4bc4f8669ae1ae41ceb44c46c5b88793626e9586997e0765682fc7f27427687a0616e43c6b8c616e2752f16d27226ebd83f9a60fea19351ae8b88b90f38cc3)
(k 9 33 0x5b94d4c49f97d16e594aa92d15e61ca592f1c49d8459d60a66b84b8bd18152cc308b2ed290753343b8830c32b425c310550552bc5191a0aa5082a8af2544e4518a108a25c8388f2821d445a9219e3689d11706ba0646c26d0f31257c859351a64ec418459d6296574574a689d4c445c45c7f0b620ccd4a4752820f66180ea6b8a615e6191a18626c95045d0f1aeb489f08a186cc8ba25e0f66188b26a4a45b917154234a10cd1b422c11a4794328233c5e95e0bb234d718a12a6189894d1941d45d26a0ea698ac8da13607f234c49752ca4b4a095e33c598bb15638c8d8eb09a174368c310627ccd0eb1c640ca34e445d0710313944c4e4a089c88f1144e82912a8b89f09b0aa40c8b06ba6245d3b139116de843c8b3ac2fc254af25e35c878bab322742a9862ba5543d92d26a5347596327622c6b90d6547112440c5090708a26c4f8830821740489711b1d45588f1160ea33c11a629392be50c2a86b2166685f1362ac20c5b17a2fc234d313e23e458c306517e0aaaf8d32bc334a108b13928c5786508a34c558da2483695a0eb22c9507f0aac094e08b0ea38822c335291d428c7590627442c8390f0ba40ca09330ee4d8669ae13a618922b41c8459260c891))))
(br 76
(br 117
(k 8 27 0xc30a747c8586308623c4d4a713910e1c44db4e13e4bca68330ec968488694fc47c8b31c4986b2b411e4bc692dc1394bc9f83f14e5543a87f10a53c4589312e63a3630294831d3f56430d0f1460c31268785d27247cb309994d2ba2b45389331c31d2d057ada52c439550e25344f90711a124d4a3e5448794213a15e6191f23244c4d91b20e5942e94f14e3e89c8b343431c978a311625ca088d0822442c88f0fa274869562da2acd70228a791b18487ada4fc15e24c59a525d48a94d2aa41d811491fc48d9507f17407731c8788d27e40c4d8c21fc910911aca88aa94f2264ac4d9072a260451a721ae2480b47f564bd)
(k 9 36 0x7f45c5950f15940c2098108f2442dc9f0fa4341fc4b93a13a2f49c87d21a2848d23e08f0ecaf0f247ca6893116569532aa1fc32c6b21611a5e834ae6272ae883aa215a9f84e45746931c8712e21432d030e32ae1fc248c710e208574bd56450c2bccf1c632ca69592aa1648f97913e488578fa43432c15e5098e5586383d9032bc9d06981f9371066392f2ac2d8972062742f88b23e5ecab89110e628578cb0cf34cb344c33c15a579c634cac9292aa124418578fa284598ab21a28c4e88984ea1e18c5b9191562f4458a332c116578458a332c3f1335cc2acc52ba54d3b05698e8d88a89b93348cab8c08c71c61e423cb70fe565392e628641856a9608245857a5a22e81840cad34c4bd0b0ad16e8d842cad26c22e578910af2753b09d25c4bcc50af2cc32c9494d2f24b4b69192aa59ca49572a612e598671362c64788717a46c6389992338c38d370e3092b2825cb31750f08d9965188d90315e4ec6394311738c4e83ea1a22e4a52b09742ca70a19352aa1f4598c512254499a2628c3f9972162dc8c85ba1e8f82dd1f0fe4bc3b89710f4cc9693908b44c43d0314e14e6393e6182dc2dc4b4a71958115d1242dd7b2da2365595107d0a72f53310f1841f4248fe1b446ca111e4342f4c70a322c3c82ac8b0fe124a890316e2725187908dada40c9b90b29c2086b0b44ccab87f0da44c3c89327e33c3590f19640cae8971a460440c970d6578878971465981fd1b21645c368610a343c4990d14e23c638692261e45998610a14346c40cc30dc87853aaa13e9f86322614e4785d0f22ac578b3244d7))
(br 148
(k 0 0 0x0)
(br 80
(k 9 27 0x4c47593f2661313ac0b429d3135c534ad1c641d3910d0d72dc598f22ea13e3cb2a0cf1d65390f20eac83c83c88f15a2744295126a1c48585f53c2ac8d2b241ccaaba1394bc3d89f216654aca261ae4386b87926c262665591360590850bb23c8d1995943d82d15a578ac90e10e5e8794e42bd35098a726549a9ae8b85388d08d28c4787110a1845692229e11b5f45588512218498a2e0e2998112ba0b4cd0da4794e28c418d70c62145647b0e22722f8aa98a2ca3082dc6ba62598aca262064e4cb17a2664d853a922464394d262578c51ae20c4d94913e22e5395d14d4ec4cca30af1c411b4e51718c438558af32c2ac9b966184cd26a469950f2248578cb0cb35c4dc9189f3144d8bd0f233c6389ca3e3ac2f50f26a2b4969160cb2343d89f15e594ba96d26a5447189d21a4b43888516e1d47d04c4274af18e3889710e2ba5b9492fab486108d2369c90711e14f22c8395615e488659660bb1f4a48f21562dd5914f0e222d0d15d0ab91627c4b8b71ae3ac719763d838a6a2b410d4c4a783f5a41365b8c213e9d8b4b0a18eb686392611e32cab2ea18a2bc9b8bb5242eca491a2ea5746ba7215e5745bafa1ae9a829ab29984fc818d716eb489111643c53d1b09b1e4568cd2961842bcaf89b19e50c698930f632c628184af2dc2dce30d74d42ed1b05796e234ae8cd0c28685684591e2565b8d32ad3945c69)
(k 9 34 0x11a579862fc3888520e35c4b83192a1ec678ab0ab17e8b8151130bf30c57c9d8872b435d7d29e1a6558478cd434678668c727e44c6b9751362ba658bf21a1364e9590ea34d170b3554136254af895ab227d1529e4342789710a578c70b46686d19e2fc558570fe2143a84d312094869590b25544faca18696865a6a3480d64f93a2b4519160bf2664f82d30626c2d24fabe5346785644297e3a89722e28cc504d11a1444b86695a22c3a8ba95e308ac8af13a3e830c9d02a2146989318a26a5548586710a43483959234a7043a921f44588b8ad2ac538c32c25348595526a28ca88569a627c5f8ba04f8d731219cac90714c32c6122e30c6918e29c29cc509f0ea2cc8b8a71565f85f8ab26c578a32c214833c5f85718e1fc4b8ab1364b44f9592aa4d415cc510a349610c72bc3e8a71466243913118a1844b8852ca23c758cf2b2cc830cb308d11f33430c9d29c4d94d0c318c45d590bf1ec30c5392e41c6b8359172be5342b8d70fe5644e98e1666782e9260f633c53d0b25408d334a71d441c1c4c317e4f82985994e31ca30b30e228c7d0cd14e458f212e0af5f4898eb26253d592d65045f4d717d1848b8ab2f405a568cb24623c5785906b15646c6394110e25c8b8c32461fcbd0568324bca48ca0d629c3092a0af95aae93326e1fc898cf1ae4ec4b94f22e02d184ab0c35645f8af1163489d84b8af5ec31c650bd28c5987d14e53d3517d27c066866a991e1942f50b25e1a41fc9f0f22bc4a9351d426a29d9513e2764d5ad15609f4b43923611ea985852d0f2ce8a9b0a45c2ad4f169164348a7a922c6a0889afa2545d09aac2614bc8691ad5a4ca9492b25f4a085398e628638639ae2cc5f4eb22630c978bf12a2bc9b8390baba86191726e41cba8952762fc898af38c10e23c578bf25e5695f22e5b4a78cf13e2ac0d256a265646b8e359519)))))))
(br 148
(br 88
(br 87
(k 8 31 0x13d30d2f12e224548d709f28618c228c318645c8fa8626c298988521860c896a660c418c550764783a93227a5489314322cc104dc898d755c359433049c91f2420c121e25c9b6a41c54d1431823a8a183faca5342484d0ea1c4549124b4bd08987a195810bd1590ea1c4989823689d14a1522862a4c10da4ac4d86b28230ccd04482497a9c99e136182548ab9125043387b1865f81d4c10ca1553512f23e3ac2650d2422fc5294e12f3ac9893311f29c3ecd71ee33c6690f28c0ea224991d643cd30bb16514d60415ca527a434369594e44e8990bd8e21a68fa962721fcfb12e1f626644a7e2269685ed4b43ce911714a3ec45ccd0cd22c718cf1a62ec4b8c30d743c0e8a78621763f83b13e1764e8a914f47c0633046b8e313e34c750fe4ec8f9324acb7)
(br 94
(k 8 32 0x1650a61ac9c9591f64cc9f8672763ac9a8f723e50c499822368d86b14e26c7f2aa4b4bd9330b619c9d8c526a0d2a18eb29a12e2086089b28632860a724c825c991b41ae3acc11d411e608d74bc50c2cc25cc31d647c3385719e3045f8ab1a4cc83fab24ec9a8c509f9d64cc9b0921169c82d3a425c5504d8f7276458931c433cd30449ae5d84d8412a41064bceb28c30cad0a69692ba1ae999821568d8cf09b22c24ceb09b17e35ce914e28c1c46d0712b531)
(k 9 36 0x236236878f72620c33055f0a95ac35c5326a1d635d430eb10f30c55a5e1865683d06b9366294113a1525f8d30c32ec35ccd04f88d9863dc6989d43c8b1433ec4c4e903c952678878f70a74cc294fb0a330c50d2f0c319a50c186598d72dc6289d19e16e5046b8bb27233c9f8ab13e53c7192f2265f8ad2663486288798616ca792f15628c44c9f14e34c679329d89b84d9ee0ea878619ae2fc338412823ec1e4711813a435c669520f2368a50eb1a630c458ae8a51523350f0a946c22ce91a443c5299e29c20ca788b1353dc898fb12f43c618b615222c9e94f0b61d475822d0f1ee33c6bb021b4a58ad1a62269c8a32652d22e09d1fc6090b28634c22ca916e15a668f719e15a4f92b0cd0d214a618cf22e0c47b9122cc22c4f8548d22984f94609d1d6458e92362a4528a319e0c4978b34ec226669470692946787122e1167b8bf062a78a29321862dc3393128a334188a517e28c4491735c5387486696e15a52895a624ec878539d64bc598a30bf0bf43c759860ce294978b31ae33c87a2613e2dc9916c2746197621e2249b9312aa1aca28790792dccd0da538690cd27c33820ca31ee6b847a5e1ec7487598216ea087115a2742a4518450d714c3a8ad0da22c4e9322623347487b0d26986b99e28a1c4af9351525044e8ad1ae5286997e2868b8458bf44c22cbb1661ae28c4488f17e08e5749d08f2ecc30fc1869d9f68f846c38c991d26193915233445c1accd29c2fd1f17617e4f84c93614a3353f0cd28c30c3ec9f30421e4d89d19a16c528a32864e45d89f14e4788f8c314e7584788905d26c45c690ca5045293b13225c4e8fb1162b49a8a31767b8518990c13ec539171661465d89e88930c19aa7a16272c2830cc115742c8b93606d30430cbb3a44bcbf35c93)))
(br 76
(br 132
(br 94
(k 8 22 0x7f13f0a91fc4491e08a0fa5b89252c3121ac8f16c2dceb03f88923cd709c8921748d94e15e36824824a5e518ab91b21e4ec2e8a1a560742244112b1120f93f0c24b88ba869c94f25659c33c6108f2ce3144491325c518a70f63527584ba163ec42d1f11f30c29c8d9ae43c57c518b715e5043e85b21e9798e13f43c20c478cf0d65b81e94e0d23f86594629eac8549ad4e4598704a90a95849c88a0fa44aba0f60d331c890af23c2724489215e228b30cb16e4d8978b31122083587b14632a9a11616e106528fe2a423c8b8b62bc50d1304d91ec58639ae0ba248578ca25e5184d85291e2dd0f0d328628c6d0d3146598878c73ed3d)
(k 9 32 0x45c15e25c7190b2dccb1d646c08b274cb43c186578b747c2dc9f0b735c3ac5789f1ae5385b85b8762785385392e2bc2bc2bc715bcbd8294c08c225c3396e20c4f98e0af14e38ca50c32dc7f0a706924620c8984513e6594b126ae85b9461964ec3f8932ac52c35d850ce50cb584f0672bc719661c644c2297b0c22cca591f2166782accb03f8ab32c8b91321e08c9587b14e614338eb10e47c9d03e93d21e4acb299621c4595e0d61fc3396729a4f48f88713e22c3d8a715e1e4cf0bd99644cb08ab15e6742bcd723c23c5587f0f22e8067a2e5b99650c8d92e19c4583e95e28c5993321e718c094d23628c650af24ca90b70549965784788731c7585294611e2a47f05b94a538af1165ecc39452a64bcc72361ac2c8391064ec498a319618c438ab19e1745391227c2a4b3117194368d74e40e2638b70ca52c3688b1d628ca395d0d627c6b8b314d2bc9b1a609d0c716c97a3e23e5988b12e26c46c6790b0b250c4b8598761d43e8c314e4bc6388b13a4989c93e1862a45987d13a4bc4d94618686833d0f13e1e48b88b0924344d8c3286274638d71a420c4587f12e2cc7d88f14e35c4f95614f2565744e87d47c9789b09e5b8389650b62863d89311620c2f83585e55422c538a623c35c650d75ac27c539360d75944d95612f43c3f8c72563488ba1a13931c1c45d25e25c8589d2dc22c4b8a321c4bc21d612cc584518538ca114c332cc5))
(br 82
(k 9 32 0x4e49e9ae22e4bd4f1391d64ccf714614f2f4388a327a2a44f4b746c14e1fc958af0ec47937136ab86390a1ae9a88c8bd15e968fb0bd0af1d66544998e8f84bcbd18e8785385b9ae4e8638538c712e3acbd42c1d663ab215e5e8d70a955c7597b0ce17c998870f64ac35a7224c8585790a0c24d88313a25d130af16e8688991b28616e9c9c627216e3acd70eb46c959132ac2f4478891364345591f10a2bce903892d31cad05b9ae5985591f14e16c5191321e434718334ec35c5b8f20f626c9a94d2ae21c3492d16e22c47cad1524ec59a8a18e26c3588314e2aca093f1ee22cc695727651446c7b92f2dc3dc9c95e2265144d95a15e5988d8599ee5182bce343c2dc6ba1667818e898a90a947c4e897624a28b586b8f63a4678b7246878a7a7e4ac3a53b0e946c31d170d706b17a348bda320d28d8830f229e5388995a2263d88b88da32a28a19f612b5144583b11e35cb721a12e214bd92310655822d4506955d3b5942bc7186327626c5ec9ca8a236af87b17158c86919504214b1a6621e2325793b11727e43d4513a51c99ab223250cbd84ba1e4fc9c93b11928629c3da66232ac854a8a15e4eca78972dd2f02c9c64b4539330f626c9189308a18c8686b887136638bd22621459a1627635c4593513621c0794665818e449330d624c8f14e1262f40f4af16e338479d607a168638af2162dc498eb28a46c7f13b0fe4e51f10607a2dc5b14508f46c9711f28c4e41f0a71061ec4487604f47c790cb2361fc9d02798e274578250fe0f4478eb1120fe9ca5e25e17c6593b2664dc5b89715e7189782f9962d68c83388b46c5192d15e2de9a8b70fe1ac1e49d27687889835a8a2f49d867145274578479d623e3c88d87626c9a85790f4b45bd330971fc2bc8fa721434e48d83895a23e1fd4505ea5e8589b9d611e5b89b31c6113925a35c8f93b1d628c8790b0fe2dc74959434c3)
(br 162
(k 8 26 0x32c22c34986296448e30c218c4bd4931c13c9f27226c47ccf12610e658972b426cab04e95ac7826d0f23634ca909f30408c51ccf27e22c53a7619e43cb31ee10f23e2b4c30749191365ec999862b4cb0ad42c2de61a5a63c608a92dc1865b9190b747c6394f27e33c7b8ab152a084983f85492e0f4cb08a1ec1ecb311230c3685487f18a2dcc106131c4d41fcb983d2a45993b25a2248c8fa236558f70cb13e31c368ab13a459ae1522cc29c499ae18a6394125a18e3492f12f2ac2cc8c94314e43c9d9ee25a458c310f2dceb)
(br 172
(k 7 21 0x4fc3dcc145c718b29d6186578e31962cc4f86b0fe214c698253caea1e11730c7589f1562cc9d0b316e858918bd18632c678fb182628314c14ec3326095712e5bcc08cf1815751307f16e3ec7b8e91464ec6994318d2ba48c7ba3215e89874b3242c3c89d1563148b0bd93519e34c6192f44c51c1fd1725e314bd14629c5b8e32763dd391990eb314b290b0fa6350d)
(br 62
(k 9 26 0xda2bc2bc970562149985b91b27eae993296c793312e5ac4f8a7a5e3a4eb12f0ab3043acaf0f438813c60aca27c598f216e26eb187130c59541060aba1e4c697d156ce8998d715e182879190e29d84648515d1d635c19cc5276464c10850d718a608f23a446d994b45f4cc93a046332658bd07925d350eb0c59d612e608cf13e8782cc974bc43caf1613a412e85a862162a64bd0f1ac42c87a660eb5749ba4615d3dc91a8e1d242cfb14f28e0f2aea3e0f21472bcae93f53d1705e95d1461466795535c53c59cbd5ac1186712621474a3638c296b183ad5d0b21fc2789714e2743d0e2618759572664dca98cf2f62bc53d430f24d44f8c313346424c4e8390ca2cc4f87917a33c33d1925e3a4c7a1e0ca7d87490f48c448e34ec43c3889d13e2cc5e8231650754b4af04f4cc2f48b9471335748515d2f2c785eafa17a2bc4f9172662cc9790b555136f424c1266b9d6074a1e46cd74ec35d1309daca4d4be999236236ae98213f3ad1f06918f3058d04f2761fc4b9631ae7b821e46c6b1ae0f4479822ba3a8e913e3dc53a5a0c515e9d8ae8ab44ccf1130c12bcc70609990f4969430e2504748a0a363324e986ca8658830ea3dc4b86598a38c118c706329c5185b0eb24cc683a4eb2ac32cb303686526e524749433522cc639ae08cbd0d72961ac368851d24d84b83d10f28c4f86593a6185e8e92bc25cae8fb0c5186878ab9ee2f42dceb4d417a878b315e5947589d28645c9ba2627644c2dcc714613e29c2aca33ac43c5b85b0f2618a19132bd2d60413c638b71ee67cab8d490a574998d70c125e174748cf53c52d990b74ec082b295525a1e85bc4f6546551310b25d0d)
(k 9 29 0xd70cb17a21444cc711435c7b0b61191ecaf08c9651153b089a3e12e35d0f0d6224718750af2f44e87f30c30c21e61a762f45794f28c4e4878569c61d46389d1ee4f82f50f13e4dc8f8ad13a2ae43d4f27e2150b10b0a19ae5e91f1231ec9d84e93e23e618598b60bd31d650c75f45783a853a369688d9560bd28c87a6a16e47d393ac3ac2765b84e9964bc6118a18a3c89d91b4e4194958f719631c478931c62244b8ab15e4dc6187f216608ae8cb0af2f45acb326a2569c90d25a6149b842aae33c23cab58c1d65ac67b1645c308ab0eb2dc3ad3926c18e5e85ea7674859c9b92b11238d3b13618b4348c95e2ad9f13b13a31c4b861a72568214b7086af29c86b8eb57417a9cafe15e658578d72ac2ba33c6387f35d1b1b127426c610e325c3ac578bd4bc2bce90612b54f13719e45c8f8d713a4ec8d8c523242c2bcd310f3ac31ce915327297857a6a1a64d49715722e99a2619e21410a4bc4484f236aa9352ca608751a634a6389a93a0d72a4c509b1842cc4492e08925cc31732324ac47ceb10a27c5589b0c144c44aba13630c638d32b42dc8995526a26c618c525a74b2a0bd15e16e6285ba3655c7f29233c4489f126479ae34c0fe2cd1b2c62cac29350d75ac718fb10f45c58cf732c32c5b33a2ac2f42f4af3a41668d8d318a43858d0f30c22eaba7208795e47ccb2ca4e45595d18abd835c74a1e968594bd1b443c6191f276274ae90b2361e4ad0e318a2a46187f2724d853cbe9792921ecaf0b730c9c92d13e3145598e1d229e9c94716555c5950f1ae15a4f865054aaeb89790a93144b86b8cf46c152389660c531cab15d2751311b16e2f4548bca7217aa48c323e2bc27cb316b4d4eb60469))))))
(br 116
(br 98
(k 5 20 0x89a9e44c459561ec4f89b24242c8788999e13a8b84e96e1d63885d8f21d65985114625c538c3)
(k 9 29 0x850d316e2cc8b93a0fb34c3f95e0fe6b83f8ba10ab28428608cb1d6578a3a2629e3ec65a1e2266984497e17c4584993e1a6598cf16e4d85b89f10e16e3e87f22e22c79089b2a6049c91f0fa4fc2754525a5942750d10646c2dcb319ea184e9331662dd0b07f30c2ec21d1f10d57c2ec8695e2869585d88b33c598fb0af08932c5388721635c6793f45cbd84cc59a862ec9d08915e4784b93643c45c4d8cf21a43c9987f14e27448cbb23e5b81fccf16e32cab09b2ce2dcbf29425c26e1fc5194515cab93f1133ac45d0b23e5283e8da12427c650658aecc8611175747d92d4d40af26c618a38cf2a65c44b92144ca293502aa6a4393b09b2dc33d0b0c329431d1b0fb0fb226698b7236968d210a27c4b8a31261944489d18229c45a865683e8665591646c6917e2dc53cae84143c9782dceb42c1f5991911643ad410b74e427289a2e07d295330af3ec26c1f47108323cae8971662ac899ae12e2bc44c5718e2fcc305292628c428559169d86790f1432be4d43ea26ac8176575a929242ca19352965549d8bf2722cc692b22482bc428899564d91b13d1064b84b9764cc618551964ec1689a91b24c5f8b318415e4d8711564f49d93510b1645194d0c224c651592825848597d0714d4aa8da29c11e1f45548b6c4a58c71391864d8971760b25384d8920642863eb3210b35c7591321ec084d8a5052b62618a700a1240ca7a2163ec7593321e614579132721949e8c253410a53aba0e29d84e5131d64cca693b0ae54c9b95609b2145d84d98e25c50caf29a2beae84daf60ae9a84909b2ac1c845a7614a388820fe26d592244fc678a522e2fcb390f0924ec8f92f16e42cad09b15d5649d90b1262dc518594af11b25c53cab0ab4ec899590970fe47c9fa6a3e824ca32b22a8b315a6085295d0ae2ba8d8a31d650c03e8fb605651a430a7e2ca46c7da7a194998b30a51460f4998e252ca68ad3321b4aa9354c4bd))
(br 96
(k 9 31 0x9c96e27c22cbf26202b96e3e96b1d622435a860e41447f21422d9b0aa10a3682d2fa19499899842a2e3d84d93e4d4af09b13e438af8b71364d43e95616e44d1b15f15e43c988eb23e2fc6b86b16e0fa2248f2161e44fa5e17612b214af95e2ca5b8d70ba314988e21ee08aae9660af19a4dcb702365b976a78fa25c358b310f26cc28a2a7a13e5f84c49b314136439c6236574f715624c3148f8f611627ccb057a3e24c558e31369c89b91321e998a7a5e0f62bca591b23e1f49c83da8a53c9f8870af3341fcb72161266b8ab45c22e4b8934aca90a30890892bc25d1909246c519161122a82a94f26618c7d035c9f224390cd1128b8428449161f4ab11713e3c8b32623a85b86389c92f16e276ca89daca32a5495e5742a4d49ae3483eac22b2a68aa85d4c4a29f60d25648b83a99a43c1fc9a95e0c71d47d136514c304ba623ac27238c6926a464a1889a2e0b49d9592bc47c4490e16e3ec46c898c712e2bc9092d2964e48587b0da2ec8b10e6b8578891d43ec550af1d63dc9f89b05213129e5491b24221d553521949684d8652c60cc8b90a5bc262579761524c44788518e4184d9561529d8908af25c13647c3d95225c5596b11eae85490f0692bc5591744c25ccc92d2422ad3513b2622ac89ab23e8ae8a58ab26c5483fa629983880a4712bc35d3107d1541c90b24c44c578d723e3acb311721e4cc8d83d17647cae9391d631caf90b1ae2324e5a926226cc30249862dc5d9392ba31c7b857a9e4cca32f42622166694303da6221c9092d2bc26c858af4cc2bd351314ec0f41b48f11b1c4c31572164e45149f12e46da908b95e5f8d222cad)
(br 68
(br 94
(k 8 31 0x7183b0ae3dc6794f21244cc719e3dc2b94f1ae18c3891e2a49d8eb17e06412c0f4a529e0645483691e4649d94e34c35c2b4a5186534368d3104184124a90fe4eca786d0412b47d90e0c72953508b08b23c5f9190e215c439491a64d42b4670da3480f6458a929430c8f24c1163f94f26a18c3885b0ce4ec54aaa1864b8568d725e5581d68d9164cc7d87594e4284e50910e6248c87511615c2947126a554209a92bc11c2aa5287b2123ac6b8970924cd1b18608e23ca715e12e51c5b0ca236559351f43ec8988cabeac8a68ad10a212478931092ac388692726b4acaba26c27e4d85285722c33c47835c572c6458a72a45f8ab1ee15618e848fe10943c3f8bf2721ec7d8f715658c4b0ab25eac897a761062ac8c8f71ae1ee31c8b0fe1c46910e10f2a45592e113294ad0a530ccb)
(k 9 30 0xaf03186d5943191e6185789d27c9d8f712e53cad0ca2143a8d233c4644e53525e1fcbf0bb35c1c4eb0ba11b11723c27c6398615a578d25849c94d1961fc4b99a176459592122ac3e89b14e28c5482b429a514552aa8f8579c6594b0a6a2743888511e2ac4f4b29454645946304fa8a5f4b49550fe564b09372664247594f10e43c6ba1618608f184c71f61f4558849762b28c84294e126318578fe4e52f12f08fa165cc1d8632b46c4af11f1fc9c99a08b31c758f7119186578870c65cc9a8428fe23e5d87915615a9c89d19e35c41abe28a216a1861a5e4e430d5f1061f4428cf0ad29c5d830cad4d428cd755c1c47d9391394d48795f4ec5489b11915247c9a89d21a5544d8852fc0a724d0b0c610a338518ae44c4e8498d62860d28587119e48c8f10625e20d730a321c31cf70ab98e3f8538a335c558a28b2a325f88c8a34ec28ca946c0f66385692f18c5189c95e4cc1588c8e309e43c8d86b26621c5189f0e44e86b8e201a548830a72ac2a47d12f42407a16caf0d75349e92f2ca46c3c88328a2ac318ae2664d85489b2124ccaa9352fc15a6389d1462a50b12f1350faa591b14328c30851936464858cd14e2b4c332ca5))
(br 83
(k 5 18 0x63175091ee46c9d8371d61ec4985190e4cc988e30924f41f4859362bc56939)
(br 94
(k 8 27 0x12e21e5ba6248c858872364241f56112e4648f1091f651871a760e22bc8497e16e1c48311717e46c9b92b1c624c22d3b1469c8978920711269e92d26a4ec5187d3023285f84cc6b2dceb0478af1c54d0418e32dc7d91710e534ae9390e346c604bf21443c758711f64c4a6847a5e628424998fb12e2ac8fa5e45c698eb10e2f66788308f2fc45a260c62fc7d88584187129622c91a363ec3ec3705d43c8f10e2ac2ac490c553414d2f14d25c499ae26c46c22c22cd743c7d887a122ac4247b0d62c64b89682e9ae26247845a362125b8ab11325c53c4905b1c47d1090e226c830fb3dc0ca45a76262998849460478fa8990a1364988796133a47c9190b1064e44994d05b1c49d83e90a14f43d131172fc1f49707d28c7d8309392668494a6582089895e4ccad)
(br 52
(k 9 30 0x5b0921fc4f99a479451471f49d86692e20c438a513626675859a1e1668486790a1766b84784294a4249d8eb13627c418872fc4585d89f90923247c9995e54c4f8970d73ac7b87ba764b44250b21e12d23ca790b28a35c7590925623e4e93b12e978334b99371664ac528af0714250f17e4e4569432662468b8a9923176758e302ea9e2b44b8eb1c685aae2761ac4e88f15a2cc5f8eb214b708311e5ac438851362668990f1166988f92d08f2fc8b9330fe212438d31d62cc274328eb1ec1f49702e9d6a48879261d621c6790a11e21c498ab0fa35c67a2614f1f49993921245ccd0b710e504ad46c4249794513644c879f6087a1233c9da364c4668eb14935ca189d13e26c9a98a116a79091165fa2e194a08fb23ebd9852fa57c515190711246b90b05d29e3ec99883216515350ce93e15c4d88c91e45cc51652145984246b8ba498579ee08522650c528f712652ca285fa2eb299e10a22e52a3608507144c2185d236d88b31261fc248d719a5153d04290f2bcbe85d2662f6ce96327646c9a90b0fb51411ed89ae08f594aaa1227c6684e8a62362bcb59432c61249a8fb1ee5148b145184b70fb2125ac2d93326a20c9e95613e22c8989716624c3d90917e2aca28cd136ae83f89f0f65a4898931661ee16e718fa0fa4d85b8ca14b5949f9133025048493d2bc1249d16527a22c8b99a0f614f43c7d1162aca5058d0f1342bd6b23e42c8997914b50d35087a7644c8d94121443c4bd093ec4241247d10aaeb1206b44c195092c607ea5842a6651cae9451430fe8d88b913236628999ee9c844d1715e4d47d9812b4cb)
(k 8 20 0x2fc4383e9ae1451f52d07d4cc5848b0bf2741f49789f12e2fd3b11f2365d82dcbb1664cc5f8eb21433d1710f24c12e3e85586e44c175452661c64642ac5d23c1f49f13624c1e48b0b74e44cc4ad0f2cc44c4f89b2325349e8879164289783728a2dc6249715627c9d89d27220c4297e2125199621e28cfb08f1f52f2464cc4988711613332c7d9170cb53c8530e4647587f14d2ac3acbb01ec8f10a979172fc18c49897116534d712f0ae2ec9f0e32ccaf07b0931e4cd)))))))))
(br 94
(br 113
(k 9 32 0x25e3dc428fb2bc50d312064b42a291a2a2868b93908794f10f4c4c11ee4d84484bcaf3051904643fa1e25e559829a88c89b26a5286189132c1649894625e4c51b20e0bb1f4b71171654c4a69351314e45b88709228c5a54f09126c4c52311916471097ad2124a49391151c47b91b0fa2dc83919505192c2244458cb2ae1fc9e91728264ca18979231365049b917454c095d1234e41fc4794e25e7d8a1a3653c4290327e3dc6790716e4c84e5652e20e4a8935122624a685928443c2868b97b1d119ec4852ae2304a688b8ca22a579354c4538f711b1465b88ba7221e4390723254828e57a1e19eb985795655c4193711621c132578bb11e214488ad1166388791927e4b45d8ab18e4dd870875744546388b21e2945d89a95a20c3d91b19655c479861960a657af619e132564b984521e28e8c93711a326618ad2bc4388b5444c42a48f2fc4d8234af15943ccb9370c74d45654f20e18e5d8979522ba8c97b17e2ba6789ca5a0fe9fa4620648c2729198e4dc95865a622b4468558c70da9a8619033042de53c58a7223c8b07f48431c819192ec4653345d130cf05b04f3dc5d9331f61dc284a717e528c12422668985f9861ee504988455592fe584a68a52d2524239f64cc6185694e25e4494f28e29e2a52319e4fc8c855a262cc5f95e0a0946678a71562dc338f727e524b4a0e9d887844a42504968a3a922149b90719e4fc29d1915253c5190316e21d0b)
(br 99
(br 133
(k 8 19 0x8c8c31f61aeb897d256534c4a7a14e21e6b9814d4ab82642843d35c6784f10a2ec58cc14b44b45291912e51cab8aea6a8987d850a2e9f94a9a9ae5c44b84794e26c5b8a310a2842494d2aa4b52109eafa534388911425c49f92d18916e1243899d232244ba88514a34ad212135c8d96d25e13d35c9929a3044849710a072488a19462b5490664d723252a8214947c89853a421429f8538fa27e9981f982242278569862dc25c99a5e27e5b5413ac2942946114d08f2449714e2caa489791f246518ae912292c086240f549264a126629a9081a4892ed09)
(br 139
(k 9 34 0x919d23e89115629c20cad1592843045585914e1442e8930ea3a442a720ae448349320d2998a1b3646452c988852c61a43e96f14225c5da5e1324bc5094a21c4c4d314327230e1fc0d64d8a51a4b591f29e09b2de9caba6245652b0994d43eaca2725584dc6914a2aca78930ea4d43e98941c4888906914a1ac489350fa8c8c11394bc4bd6109eaaa654c596155c5649a8711d298847a660aa2454d13d09b4e4988ae04585b0ae2bc3686b126b29190ba1365281a4a13a46583695a9c94d0cb2ac60857a5e14a5d87d12e2457d07d2c656442a42898748f61594c49c915266a086295f0da3489b0a2154a388723c558d307f62420c9989b2dc53845a3225c338af0fa48498850a9a5844649108b5044849c94d174286508ae14e2bc5b8970c23d843a2a2fa24607f23c418a51a42946759421d1f0a1106bb8892662863d89c87b5342954106125c50d2f0c5454124508fa19426c6d12211226caf07b29c991390b7132624a126624627a3095d26ca689ca5e25e368970b75043e8a6a42154629313a5090750935f43e995312184b788522a574a6852a8211219846451244988448c15a44bd0912f44c26cab0ab132214e91062ec2644d87f14a23c1ec331162143a85729c624302aa96f2be24cc491f25e5753917729420da9181664488a1ad228e8493132a534a113d1552c6226a384655f50c26d3726214e658349824bd391875844bd691f614f48d1b10a26e2ad6f08309b24d4b0ea1122640b4388e9132624a14fc4c51509343d6535c3a45384583f91e5349a9632ae4acae94b12e4543686510e3ec418a5a5e1c43e9320e256855022ca54e45693612e4887521e15f29d1b0af34c2b4a1893304c3)
(br 145
(k 9 39 0x22650c694e5091d62949987d06a212a99425342e8479221165d8758ce20e4bc699352a65344594f2665589790a1070dab29770ce2443e931266534428ab26c0cb20e5750910e1643a8611d62949793329a9c8210721f44508394a3d8464912b435c75909504083942084288750f64646baba9c9331c4564848ab3ec2fa244ad0fa5644d9860ad0722ac8921e34c4d8cf0ea578ac884a725b8628bb0e2464a30ac9122bc5694d062184848711365045b8a35c42264bc8f9074e49f93321e20e3386d09b3ac0b793647caf86711e1ec6197b34a9caca4bc4e5432e2505090c31aea5828ebea724cca5a322441fc851090fe5b88988f2be18c5b9191364fc26c8994316e1f5092c64cc8794b1f65792d0199862dc999730e25044d91b19620c7da2a22618c479432a647c9a8870e25b53929e5c4c095527a1366b94d2921442847d2324541a94110a3f8891221ec6186557407705a41cb6aca5549997d04a9c9350321d65b826a899420dc610e21943e94d25a4648a9412964bc3d89110a62823c438892ba6b92f1f641c5b9593dc51875857a2626c4388f0da12448875a9e2dc5f5191ee5685947f29a4b44888521e4549a9712324bc5794102ca34a0e2948d93f4e4519710b750497a1215e5699e4c84ccb795d1a44cc75a7229e978899860922a8618e225e8c826d333dc26c7b1150e24c4cc8ab3ec5f4ad1460ea5b98219e2ec8791b0da1c43ac5243092f0695b42a87d0da849422143d86795a0d253d1314f2669a83488911e4d4fb18628c1a4c5061b3260484885264e9)
(k 9 40 0x2ce41d0953c558a31962fc9b9612d235c5797b2e22f66192b32a47ca487d2b21468a814a84a265245196926e8393f2424b42bcc146430c75057a323a4988911c45094b11323e4848a8af29615a61a862264556b09ea122ac6ba6628644c358771564cc499d609941c4b8a308523cb704fd1b25a58c57a324847494b2665c4ac91f0aa0cc3a8a126250ca71212324e48d91514229eaf853d7d2666b8b73dc4644496729257c388e914235c30885296534aa96b2628784c8d70fa28c4898a11b53c5b91f26e2fc50d0711935c388ad2b2454619310933ac4c4c51d2a0828457d391064bc4bc968830ae4854b0f625c21e4c95e5045d8ab14e6b8ad25623e7d9152b221e618b71d20872842b94f09c93215caf0aa2443a53322a2663e843c7d25c1a4658910ae5289c88b2e2484998571844bc9989711620c678558973a43306925e5d820c691d221cad0693ec2943893721e454c08bb0a52b4ae89110625cc304188753c8a95d1ae1ac618a51561d27d8bf54d1308c88b25aa79492b2244d294d2ae4dc53d2f32a2728f91529607144ca59a529a4dc8f9775749587b14e505071210899d24bd4f2ba52c8a9331213dc41c7b107504264244ad14a2ec49a3e1262949b97730252c8a95912e57cc31212dc264a73ac0b725c6914a284488714c535))))
(br 141
(br 133
(k 8 31 0xb385b88b126284ae8a511259ca38772921ac4183192e27e538658a74f45989e9861968b943059a9a908a6a668488baaa41c9b84594d30e29d4f18640c469671665c44c8a9122464a192342420d1712f5845f4a6a925ac4855512308f4bcb79030b4535951952425543e8925744bc1fc492d225c4589196e2cd4109e8bb4845399d2ba40c598911525045714929e6ad33047a7a504458bb0da284539570a95f4a18548a7286849615948f8c585329233c488973061aca189e9862cd3735c2ae464589212d22442b8b895225e244b0a662e248d4908b16ea09ae1ae24a5a1ae242a78a7a6e5746188494e16e9985ba461ae968484a747ceb)
(br 139
(k 8 26 0x84a464cccc8e90fa4ad4114d4e44991526e1414249ca8604ca826b90f12f2458916d0dc4dd5508d2665b46a49126e29d3b2561c422cbf2e61a4918ad21e548b48e95b4608a114e4dc5b93906ba8232a621221fc5050921c212b694d2aa4ec248a13021b4ab8a09974c47490f3142ba48c448a127221d0917629caa83757c2a49c9a61ae90884897141264c30b493911268474957332b690f1232dc4255f2422823d841aee0fe618a6b2a1a4a51692124ec349552c60ae23c1fc8b16e1b5411410dc878549092d2c089e95615250ce90b0a7a58cccb120ad0ab2be2fc910c111e2b4a90d73a44256d0b4305894c413284826284b629e9572d26a54d055a824f4490438d714a4dc98b3e2b4978932c62d2618989822149d8d34e56514d0a914aa095f26616e2953d1823124892126e0d2a1955048a822d29e853c7f4e4bf96f26e286908558434cc19d2f35c21c4f54f34c27a539860d32a45b8a543d7d)
(br 157
(k 9 29 0xd733c5980b51f1d65bcc49692c255c6990e63cbf88f93357c2fc67a6e17e47c67a9e1332a53f03b1ae978528d73dc47c5f9372862cc6593926630c698a1a121a45706bac24bc8c96e1462a44c9621d64f4c692d2121d65f92f0a34cc5896319e1b49b8c319433c90889907584338772624fc34d0f23e1d63281e8a12dc4bca51ee082294e88912426b87ba6613d43cc312f04f35cab534538584209526044f5491422c47492115d2242a86922a4c429ab0a121ee1526a4d70a92dc698bf0b44549ead213d282088b099622416a320891160dcd715624c568b10da484538a32921d2848ca21e47c5f986b8817e5487d28618c698b35041f4992661dc568a32323a4505092263045088918629c4906d14e1f43ad3711f20c20d0f0a915c508b115a304988a6a721d62fc5184b8872444dc890cf1aea68c115528621c4f1894fc2a46354126e4b4608aeb0828c538b129a0892f30c13d5842c9152ba1a43b091504ab8890519524f461b524c49c88b1d2389690d720e4648494327233d630a913250429d5f26228414654ada2b45d8ab1493041745488b4e428c878e210757d6904f08719c3ac610d21ac3b8bb3a440c6b94f50c2dcd30339321b5190b42dc3685098a50c3a8ad23222428cbb0e20d6548d310a20e8983897e304588c3125650eb29e3766b92f1ee1843e8cba9255cb08aba9a554a5a9e1d69c9950614cc4f1635ac9084ba2a0cb4bd091a621213d5f08c9692722454f26e21c528c528634caf96b24245484afe25e8989caba16e1f4628b32ca554aea1e06e5ac4b9431262945186d05494a48853a2a34c4f5130a54e44252133c12e8785730d7d)
(k 9 29 0x910d321e0d29c8b313f21c535712424cc4c54115d0cf4e5190b2a824cc9093129ab68a6a8627e8aa124dc2dc370b70921dceb0a394f1123ad0932e5bc87867a3257cab963122294b392122a5549e93316650c9bafa1465347597119450c3881c50716e1f49985faaa214a90a9266184aa87b282214e908f4645983e830a825282991930458820d4f31e5b4878c51621ec4883f91e33c9935c43c568588a52e25f8d317628ca19861ae2da679ee27a58ca79611194e4538538a51fc595150bea7a898eb2ea5549889c9626542c6989391663dd5f2422a69685889129e4842850931442430c8d10a13252867a3e61c7b8c55342fc6794f1ee35c710eb0a31328496e08991e32d090a62fc3386b0e21046b88916254a722a4b097f2e60dc658b70f624c608851461fc4256308553c35ceb0c36b4ca91323e57c7b8a717e998292919ae30cca871166454b191308f4c4999210a23e8b494f15215284933112264be9611755245f54d1311d69086b8ca0d72a52d054a669e8cc8898d72a490a32b88a78a493335c518b70fe1c45f4370b71223a49f92312b5f4eb0d716e9893704c96ecb82cceb57c2dc23ca92062b42a8921d6124af962176314c35052f))))
(br 85
(k 9 27 0x3f903044d2129e9a92d1622444d8d72ca5641a51929a0fea0a0e23c35caf25622a7d88393b1ae4648192b11e7b8898af03057329e8992d0ce9a8a32922b41f5190a92dc959072821eeb2889a7a4c40a67b89ea268a87d93328232c96a062665f8224a529d2f1072763ac599312ba534748fb26625e1ae11e579123ac438bf1a622c54a2625e50897a42848908508a92dc339151464644787d14d3ec3a50319644c424758b72063ec2bca315a1ae7ba5e17b2069c8a324225aa794b12d1f46b8f715a2fc5893b41d2308509b93519626c419992a4909d20fe3ecd08bb88d23c890cb14429c591411a6144b709b8ae182468bf0fe66da70e90b61b49083934e174b58851963084d48d282c484685724423ca11351a64cc6908f1125885f88f2b44844d51314235d0707d95e4e4ac9372da484849930819529d8470af1fc2bd3514226657d131331268c8ad2623145ba5e009a0e1d2579351335ad132462665b8430af34c3ec218ce07d2bd3b02792e6585787d1963ecb48b722a29c339372423dca08bb1334fca5a5e0b717623d3329e32cb29ae11e4843f8cb20d6f163047a2612297a7e5ac568cb31a504b497b1233ec5b8430ce4ac8a857a962c62dc8b0d720c44c4848f2ec58c3b0d62852f18226cb99232324d47d88308f2144391314b09626c4392326a4dd070af5ac4246715a32c53a0612123cf70ad34d8b0af13d1d230465a063ec9595d26e17553c9da4615e368609360fe41857a6a27a8989788d182488d31392767b884a6628e4f52114127648c9a92126e32d150b18b620e36921266244659ae27625e41d092424cc315130bb35c504210916854d5f517)
(br 71
(br 133
(k 7 19 0x1535048c94313f2dc4b9171094bc818a72664f425e58d1714e0dcae94909621c4dac221e21ea692f484aa8b098622696867a6e21e2a64b53328651c584998a525a2be36a420a92ec5b0a1a5a418a692f3ec26d4b0c125a458a99190c64b88ca06232a08878a7a3244c4ba6e2ae2a6ba94325e919ae12144c9f896aca50507)
(k 9 31 0x54c8a9711665342beb08be9391766a55117e2f68ca262fa50a1255441cab94b53c5394908a9ae7b8b08a79ae96857a42226878cd95f2062dc9090f4cc8f85f90f031a264b8d714e47c9098622647d310b295e25c9e93116e2a48f8a33ec09ea88a399625c4693918f4542a2898712fc59c25d5358c43cc509715e22659a321f6a184b8fb4fc4cd4b0af1420d64ba4233c3ecb714e1f659c67090a7e0c687a0e1f619c988bf47c12e8997615e518f75bc41ca79310f735c1dcfb50415343cc326217b0ae6acaf44c518b30c540c2bc61a3e33c2ae579761f6bb87da9e2965ac8f91529e9089091529c40d410b19ae7b9074dc2ba1fc5bcae94123e9c921162524aa93d25a838bb25e19e9f8ae8aeade878a18ce17656844d6f29e988a38c125e61867a6e17e2f683a060cf1fc55d0732e60ca58670a92ecd713713643d3307521e4dc13d312dc28cfb13114723e978989ae2de5d8b78c355c3f88997e26e568b728643caf1ee91840c0cc8d182578710332a44644f55f29a3ed130c348430c97057afa4d8ad0d715e488504c322c4384489b1d422ca516e11a4e4af2ea2b44891512e618c515222c508b710e5742dc9b1312944bd192964fc206a395d163504989ae2b29e897a1e26621e98a9a27a2ca9889fa326a47495909faf6c38be89e1764ba260bb1163145baaa43c8c899a7a90a6e2063129c897ad21fc4bd0913d52c7d89ca863dc879312ae212a092123e48d4f15f14f48c0f64bd3d0bb2c69c890a6e12e57c918753269f8232be95e5653344c4dc9196e06b0cc6712132c7b8aa8a6a468789c89184ba621984ba8e61ccd9830fa5045286b0af08c2bd372d62446b90f1ee45813c8a8b70ce3dc8786b0ccfb14752c0665d9670ea12e878c509b2441ae4d9161363f857a461acc35bc1224256f0ce52c6185b2d621cb18971f6454878348b72324252128640c830752120663f8851762a4568a524d17))
(k 8 23 0xc123e3dc8782c946184a78a714330c9988aa0612f564bea9a5043026ba1614e26c6992114a42d0714d2166644c52f44c5a49a98126243c909331865051725eb891f292574b29031464cc87890b2a1354848193321e4eceb1492c228c97a5a5345893d12d6044cc4d4eb42cac840d655044d43ba62748a1889a0e2dc98a7245c5fa7229a988c51a619b48cb714622e9589ca861175656114d5c4838cc9392baa083ac6b99914e1f53128250c4493b47c4ccac92b20e3ac3e9312a6654a09715a447c9da9213d53c8994d2e26550b14115e30d191392820aca1e4b8a34f4caa5e1823a5210c325e484265130622c44d8bb8bb14622d0b1ee5247594f2624e52d08796125a2d9312821d2ba887843ca91f5990da29ac08968691dc43843ca955c25e879575244bcab90729c465210c111326461ab21f629ca314921647ca094b2b248c9f8a70a7484eb4d465))))))
(br 88
(br 154
(k 9 24 0x30c4481a4c30da4fc9691f00535c991ee2fc186498a61862fcad09912e2dc878ad27c5e53124217e16e618492261526b84193228425c5f90734c9d0e933c2244c9211ae5389f44c97514a987b1122b4539311d62942b862a663ec4bc608570f61dc7498622c518b322a2f2524548e91661ec3a88b2fc910992bc30c4487d8c50f66b8cf15e1d25f8194970fb2bc6b8a145c304568bf27c264578ee16e0824c94e1821767487717e4b4908a116650c56a262942948b09941c5642b49914612e2fcc310b29c13c9f0219867d94113a0643a4609172ca504aea2a2cc3d88b15248847ca715e20e488d718615e35c5f8b330441d991034bca089d91f3522bc508a745c50cfb0e203f47c7d85111529c679173a4574dc22e1fce920e1d6112578d713a4c8759161222fcad13322e4b48192b1423dca4a8a2061d43b85f95e284bc9490a63ad310eb29c2b52108a932518fb2ac1826194d13a2a49c90312f2bc7b89f19e17e5d8618c114e4c85293b2dc2ec4ba0e21e518a491342ce3)
(br 139
(br 172
(k 8 27 0x1e440d5f12231457c898e30452bca19820cf2bca08e328a29c990cd42c6983b8995ed5715e5b4859432562869b9450cd24c25cc50cd2ac538cf1a62fc5094126c43cab84ca7a5bc9d8609573ec3044c95e132b98579574ac2bc9b8a71243054317e11e7198617630c5589517e4e89c830d39264858d321e3343c98143452886852a763344b89d9325cc4e89b0c32565799912b62c24225430d2f2bd3705791eb284549ca1a5154313b38c246868d31365096e24219a9c8671a61ec498bf19e224538b70452945d4291322443353b1455044ed1541c2bc559432aa1312ad3f12e6644dca525655c5bd1514d30c55d0d29644c4dd330c30a5434608ab4e42643488694aa086990d274e9)
(br 184
(k 9 27 0x8d86b84695e4ec4187b11b334ce88f96e25ec489b11654846c578d713620ca91f623e5b81b8620a4619811a44dc9994550c2a4a791315e50443d2f1131824ed452640e24bcc093b11a548d3116154b688919a6c42bcc4a8250c8d8a51f630d4d0a90e325e3348596d276d48af18645444aae27a9083045b8e319a9885b94a50c618892423c84c95a12f16e9885a126a2aca2844e8978a11c4a399d1435544dd5d2964cc8f8818a933a274858d346c51ca5a2a23638d5709e8ba59589066a6226cab8651162943680d3622ac1489d27a5686659d1122b45557527a90816e1baea6248d88b5041c44f5430ba694c68a532a6148f8a1aca0ca2bc43cc34c45bd571b155450c9d15d236594aa8e36241c52111b0e255cb98891363ed1509d2364583d8609035d5450476743346989b1c616e23cc314f46c898cf2b46905b9521528d8c12ba51459541535690a29328682dc970be5bc8f8a11162c6578578d715c46d3b0a58c6a78c0a1a152b68665372de5048694a2664d8578c11ae55825e9b91b2fc5050d2742bc678c344ce9)
(br 178
(k 9 34 0x8f236092294e9182122aa8249372fc9589b2de2bca911b7443144d0c104446cd3156152488a109109b3048d01b92230446d572ea674e88a51a4a2818c6687712244c61b5297834ada29ea1826c8f2dc0d24888d2b53109b38c14a748c313657ca18a0a5e41c5b8c11c6334568a14f40d25791318245499038a821224c90f14521e2bd3d1421248996d6643a86d1452243a49d94d09244c5d8cd1824c47b945434262ab9031565548d94b21e5749e96d15a1743a86d122224ccb122f62beab94d0be1a4898d32762945b8c31222b4839432aa2248a8f20ba1c43a4492562b44d89b9a62dc2b5431431d44dc24a0e55c26eb7a1e12250c40cd71422941fc4946c46c838da0972b4236549072822b45d0da0da6088d514286348a516e27ea288d0da718a2838a82cc82dcbd8afa3612e26c8d8a294224c4192b08aa18a188d15c46cd34c4cc9071e427a08e22952124558911862844687928a1d54d0d325647cc494327644c7d94d1c658c895a42860c350c7f0ab5b42d11e14d2c6af9131ae67423d43514c48558d32be58c9d86d18628a8d9431246a4d0849386694c496916c59cce8a295d27e5aca592b33a554b98558da11ea18cd30ab48a18ae44c6285b4dc236a28a2a86694579376644dc4bc8f2be48cb789bb3e624a394b15a11e6193b0ad0da515311451a72ac7f05691e51c1fd314fc2acd313f5cd7b14526244c9f907246ab83353f19e2a44c92f17e2dc898c338d39)
(k 9 26 0x87ade574c5887aae52c9f8f710338c604ab0e96444dc47ad20916051b0bb1d235c93043d81194310e32361dc390931e423c74a3e0d74c44913d2845bcbda4201a6044999129e284e881915222c4c8ab0822949085699a448988a91c63342a8750f26c4b48896743a50d0818af26c2acd716f1f6554ba89211e48c9988b0b625e50826c8f0f22a44591a2249d8931a66683292b2068d8819c615e35c8d9861c61141148f2940f2988cf16e34c99874ada2945d89da362650d0af04585d95ebd8b64cc8f899abe265374e438c9991313b35c8594b28624c4b8c526234c4e4cd1820a426c9918627230c5d9371322751f0e313633c98952244ab90f242a289d88f96e2ae5a49b9452942ea6b8ba15ec485f1361694dc4190d1561fce91331dc5147b1573ec0c45b99a206618748a519a5151b08d22c368ad41ca78492562fc548fb0bb38c698cd26e126228ab1360cd1248f0cd2da568b695e19a3686696d1c4294e91169c8b48e92da5d4569853121c4290c30824c8b485d15a30c19c56a5e4884791b20e1ec459551c62949b94517515a4ec5798d2da1c4ab91509146c4554320e575690a92644ec2e8bda8a294558990a926c578ba955454b98329ae9c89e95716330c8f93b2627484e56d28a5750d1a541))))
(br 133
(k 8 27 0x5b897a6e5150f2be47c488892566196d2b216e9083a4bb1dc2850d11f1fc10f16652c3b9551d29e98650cca9872f24fc9092e12ea7890a0e17626c9b95929240c3ba8225a4f8878bb2944345c4b712e6686689b881a1e61a6613d55c9696d1d22943354d3ec2ec4c9331863ed1318319546c24c9687f2ba5e48694112d46c7490312153c2649f087986c08cd0992dc484a10c314f5051f53447ca09810a13acbe8971334844f50f13d4b55f10f18257cfb18509f26c4493d0c1484264e90c321e2d8328da1668d89e8fe14930c970bb5042424b9f61864e86196e09923ea28a2a825488d896932c08968fb3357109741cd70652463348f9212560e322d0d226124cf09b10323e6b92b1222945c4cd15a2ea264e320e124a7)
(br 145
(k 9 29 0x9b90d0fe29a4d9822b4ac8b725e15e27c27c244629ae6050316e2b4990d75045989b90321a5f85b9a62ec678868479228784fceb0534dc988bb19e1dd6f0aca0654ccd09b982314b693b25e2dc22a9b9327b8264d719e3dcab07714726d070ab16e15a6698921e50c2fcd317641c9d02a4534cc4d90f38c1dc2cc3d8630da2344e8a314214648932134c093117e132af9431a60d22a4b717611e6690346c1fc9b8eb22a38c4e90d27a898a503497e284c392d17121a8f9430ee26c5b8af11f43c4c4e32422940794c50f1d24849e959276274698bf2062ae4ed671762ac3a4cf1c62362dc759034dc2de879812ba2949b92119a33c8d9992b234c2bcb71d6a3815ccf50d4f0bf2723a49ba2628619a8f89d24238c5d8af3dc2fa6692127221e89a0e10626e5f87593b47c5783b9ee26c46ce320ea091625e30426444c8f234568a31d22be8d8e30b343c46cd30ae2062649b08f31438c89a860ee1d65792d23e5b857c8f089434b989b26e2fc2fd1f13a1765b9432266b98615e0ea2dc3c99a2842bc8909d1a41d4a51520cd3dc4d956182288518c614953c318ee1ee9d83dc9b27c1827b9220b7334ad09b26462822a6095e8982bcb70fe314a396320620c4d98607f5249c89ba2a6242dd5313a2a44c8869533324549693940c55cc30772acd711f3a4fb)
(br 151
(k 9 33 0x5b53914d5c4990aa2fc62945115236668b8ad21ee9083dccd5042a8913145486313a27c28cc116657c498af2861528986092e2249e82d9761466691517e48483899a1e6b82bd1317e41c7b90f56447c4c8748b893215d1321e25c909072363f87b86b9321ae8796e4c452853ccf26e2868693f15625c958549ee19a8d88d8ad2fcaf88d8991463f86696619a5b87b9ae1ae122989391d2454c50cd0af40d590e32362ac489394cc565211452c64ed0729c2bca1897146504568ac97e4c49e8629ae41c3151513a132599210ab2ec6685096e43ceb08d1ae44c504c503a92e4ec7497e22aac852d1b53425c9b95e22a25ceb05fa3690857846a3611c818a71731fc46cbf0890752fc8f1392424c4710bf4ad0d098a262fc538a31ae24857cbf2742ec2687f14616c7495915e25cb704e95ea18a19c61ae2cc2dcc50b723c568bf1c68798626e1314dd7b29e6244c5530a944c2b56d25625a2aa9ba4213744d430b711f1524ac519213349d197314484a69c6113234ab13126ea089088f14e52c318912662646b86b9ee4b4629030af44c234564b743c5bca39430c655451933132594a690f2824ac7f434fb)
(br 166
(k 7 28 0x314304d70eb13e3b8a120611c8981d92e2ac9b8930a14cc46d2d13a6b92b10d2bc33d592641466b89725619e89a0e1525150f11b2563028f96e2ec47c8d99a112908558530ab2bcd31390eb15c9e8e920e3345688924223e2486693a226559161492da609430792dc4ad390f72ac718869123a4fb0458a915c9c9891662742dcd708b5b42dc710764cc568e32944dc46cb70b743c43cd712e38cc3)
(k 9 31 0x2560a1a362365b92b30c898225434343ece32b22ad650b724253c868ab15950c4eb1223e46c9f97d13e43ca78cf18a09e5b9d209346cad0a19061dc20ca314215e7489b9f61225f874a261a64488da7a0923885b95a1a65589d113484be9162361248f92b1c6454a900ee56a3655ca293f0cf40c7d8f72b24ad6521a28a5b92d18a0ba5484895905d1acc497d0aa1b4e92425387ba660cd16e28c47c8b226b289f2064b49595311b33cbe9571ae4545792129e2ac8685791f3ec99a720879863148193f13e33cc48d316e55c2dd811520d721a2b57927e3ec7ba5a5656515610d46cc08ad12e40c5597d15275896a2a23e35d3915e1947189d1651564349ca564cc9905713230c558a72f257c699132aa1944e8f25acde8609320f2a7896ada286a29891312a45e52146c484484b73ec46c7b9214cc29c2956528a5b4c48996a443c4c8a71ee294578c32063ec62860a260c43152d31286860ab222435c5194352443ca48b31c657c568bf11b30c53869a6e1a62dd212663ecaca7a20644c448879f613346c55982265150eb14e5144349913e2fc50cb715a2743acf71f6236898a52422bd1f0618a746ca289f0af22c9e8cf18a2dc87899a262647d8898499ae2244189f19e2645b90f1f65f5153a5710448ab14625c4885592d32a564489324dca796b59447c62a2a1947193d16543c8992b152275070759061dc6688f96e2fc988ad11f2942366b9d22bc24c99a5a38c46d030bf30c18a4ca7e0ee22ca1a6e3ec2ac4cd1b0bf20c4c9591ee8a861a562861862bc5f9312663ec7b93f524b49572565644ad8924413233d1b41d41)))))))
(br 82
(br 154
(br 113
(k 8 26 0x5091312e464bb45c4c89c8890538b6554b98fb11648c9931ca589953c4b93b0fa29c9b8fb1ee4b4a18bb16e5788ba6615e45d031571452b50b13318e24c5d0539195144388b25a48c4b8b70bb1fc7b16609795e45c9930c2cc4bcaf20e8782dd071f64cc9788b1321fc5791312642c878971665482a4af089a664c84b8b75149c8a29ee12e9d88baae22e2784b90b2842a8b98f22966384b95a09d5148594e29e5148b0b5a966199628c43c898c70f22cc5d8c328645c5689d96e988ab91928248c979032aa44c3d989272564bc8b314e2b4bf)
(k 9 30 0x13a8f96e27c7d95222c6781f46b13a5d92d08b1dc538930e90c24894d1062243a4a111313a5782a4af10f25c459312ae40c3c95128a2fc908a71226585488796e2fc5389129ac485d8bf1961a42ed4d5640a91ec9d2cc2742fce928a57ca693325e33c7daa613a518658972062cc8f87f0c24c9192722b41ae176419230bb44c759332a42dcbf07e284568184ad2241d25d946142538fb16620e17e7492207f44c958b31f648c349331d641c9909922e15e318fb0fa2064e88d14654445d230754cc2644716e1469c85b89d4842b4a1097106266898f705e4f45991912224c5f83e91254996558196ac82d88b1061fc4b89127a47cc09324e8264cb23ed484eaa6196a288f9d21dc3a4bf0992dc33a4cac21d22dc3f87b25a4bc4c89323e32c791615e43324c85a2b48c93930c23e0d2578632244992d045a726588fae21e49894106184722c1dd2f0f24b46782247929c245070c324c4387f09f1c43ea320c61e43887f2841e432c91186bc8458618ce4649689328221cbc97613922448ab22721847d94d0eb624318d70fe1f44e8750e2112348278f223e5d9792821ae839312b23d861861a3213c9c9790f2564a093128c5648c92e2b21fcb715729a22647c2bca110e24c518509564b444c631892b43ecb705f22658c96a3207e2b4f74e415649a0e0ad14e9c9d603095e30c53a724dc438a30ea6b83088b1120872bca117335c8389b94e0979331fca10a12bcab5bc19c9b8fa2722dc4e43d216658388772442249d0771472bc45cd70c343c22ca125a55c29d071173ec464eb12f42d4b0a112628c6b91321e32c97264c7))
(br 178
(br 139
(k 9 30 0x1960e5090988767485b8b210946c748d22240765b93231eac85ba722822b8b68b621228a35c669311228d9631ee4fc839031762b416ce90855649ca861862dc5d94510e2fd3d0570a120612246a369b8a285729a21a74a1e0ae4d8658b710a2fc7493f1124f49c90715abd89b84ca1a8585f95246417e74820ca92262bc3a8a110a24ccb0af35c45841d452825d84c8a110a5b8418b748c2a4cd13620e112748851323347f2ac3342ac5b99635c245310578c63f8a786e16ea2831a1e1192dc830af13643c6b9370ab3350307f46c48d0712619e56881887a461d4bf11f15e26e488e923625e26e4c8e925c988b794b2361c4468b74e42bccd30c8f1311f44287127e43c3d8792ae53c4988725648c5393b091234cb1362dc2326594d25c2ad070a9334458c317b2324bc7b9032ae5b46189717e5d89889b2b45b45b54546c2dc9b90342c13b25c5d96e564838990f626c538cd11624c429030992b444891186a19c61392142ac489962464791b0539268587118625e578498cb1762bca0a861454644d8fb1864e4ad0839124645f94107f2323ca3e2dc4fc1e411e3195e2148992f2569c94f04355c7b90f28a28e8f8388cb23e55c678f729e5144291308c1ec8f95a0c6a591b11f22650cab92f29658c52d4513646c8798608e7189c8750b626c7188b21e2368590724c1ec3187f0be23c6188526e4b9322869885d8a196e28a5cd7b11204450c9f82d23e6a4719370b758cbd89c8498d2a292f29e44c9913d644e889e84fd4310e254448750d29cab216e26c71b4227a24634b2e1234e44bd7b53419f50c7f1362b4d0ada07f11ea294d0e20ad1a445212554919594c44c50d0a19962b89e9092b28585a50d10a5b49e92316922571284c7)
(br 133
(k 8 22 0x1962dce312d23e25c9787f14629c8991e21c8386590d33c1321164798625cd710a1c6668184cf1ae18c448cd14e21c5713f0a146c9e90925a1a44497612d30c818cb12228c3c88719e2145d92b15a8c85b98684895a7e132ac94d16746c8785390a554a58a2a6e47cbc923053859da330c71a96214b48cd4b428a5b89714e2b4fb0872ec4b447d0909929c5e4ad12644ca108914b2364c8a11f68684890912b25cd884cb324b4428cf19a5a45d863504c70bb11e4ac4191319a2244d8fb132464658e32be18ca9)
(br 151
(k 9 29 0x31c5f8a19862ec8d8a309132c5685910a4bad28d99d1ee43c5d8852c252cd292d4641a48c8f22865048194f0dc23258d5f6842be5ec5793f2248194e15f4248d01e5091868cab22324b56d0308c329e55ca696d24638c5391b4f41a42da5a0c34655921a23498b12232564428bb15a29cc49715442288c88488d19646d611f40f6848849512bc538ad2841e41a5092b25b89b88f8a8a12448c30892762ac9b96b0ea214538c2534112348e22122288c88d1e448cb72829c8658ab1432245b9f60b746c44cab10a0be2eca31190d624c8791329a4c49c93d17e224d71091561fc44c3887b2fc40c3710a1f453cd721e2126691e23627a5f91f2aa4c42fcab10a22496b123ec44c5b8fb232719520bb0fe8d8918544bb33c75a12272578a0a0e19e11e578bb47c48cb708f43ca18a08af29a226a18b74342724694e1862a4fb3a40318fe61891232578a120e3dc30ca72361e42bca310333c4281fcaf2ac2dc8189321e548819390fe71816e5787930c559392b4152489192e223ebd86194615281854a8a16e5154314508f2a4278931221e4428a315a8787194b206869960a31868d8cb20e38c8791311b13954cb18a7a5a38cac90f4643ac5bd2d1c64fd431955ac6654b31c99)
(k 9 28 0x41c8c94f23e50c47a122b49b8558ab2645b8e9196be87595a173424e30ad2fa48a822fa6a51b095a72c489caaa4fc60415ec0afa3dcac93f30e5ec879391d29e8be9431d26248d93f2aa3e82bd092ea4fc9bb2a28661840d3907f1d651c488e92ae47cc294f286849910722729e93f32aaf83f9411425b487879152b88a091315e2fc7187d18620e8490323e2ae9b94f063a8e54ca78eb286424a5a325c4ac9752f64fcc0af22fa44c7b91f27e2faa18e93ec0cb15a40c99186a09815342a454c8d9329686590f4c41d45684c95e2846b8ab19a2fc5d85709a1744687d0571e42a4392e23a440cab8879d26c4a89394c4bd87b0c644c5d96d17e2b44d97907f30c2124cb0e46c658619ae2ad3929e5c49898e18e3ac558cb23653c32d512b28c86795917e4886b8ab0612ec668c31192fc32c5f8cf0cf15d1f033c9952c2657b2da6c40f4619315bc9f8cd1765643e98ea08a083aaf22829c8791793ec719b12a609c98e54c8d93261a5a168a09071c622c63881a1227a57884a262865043acb71762fc549095e44e442a3220652c658a125a2fc5788b1c6674a8913212b88559472da5c4af9551122fc4893d25a3ac40cd72a2655890cb16e7d87d9d221240c4dcd730c2ecf70e921287b32282544a194708da129888da6e262879991375642648d8b74b50d1070e92dc33c1121d97e3dc2b4cd11628c878419520d728c1b8991d63345f8c314e5ba361d25786191b2ec0c324432ca91323dc458cd1762b4318678a92dc87a36565450a94ac30c5b8cb2b221e95874a8a29a5d857a260ee30d1b0678ae4487497e286988c4a5a868bd8678e9514152679461767589c95e1ee958fb0a932c5853f05d8b68986591b11a4885b8a13341123089594e5f9562f25a49c8a311b4649b88ca8a4b433d0d262212959030af15a2ed1312b05b424bf0cf3347d8c338d3b))))
(br 166
(br 133
(k 8 27 0x3aa979371d650c9585092e4cc418a29865b94b16628c30c9314135c838618b329624ce919a0f25685148b21246c568c30c2274bb04bcc713e1e49995327e4348794f25628442aae3a4668cf20e2b4910ab8c331c478e315a448669521671dc6398526e484424a29124ac2dccd12341c2eca915a8f88f9092ae21a4c989152ce88789712f2dc59d231ab4cc5051f11f6749590d097986518e30a131c624ad32c30c32d1723e46c568e321e2a467a06186186638b30ae1646684ca8a5a45d84795238d2d)
(br 139
(k 9 26 0x1c6b6b52b88591222844c8e93a230d3d28a48486977272144052748a923411e46891112ac84b8819ae2b4284cd1524d871a1215e1864e8850fe186184b70c32642dd370893344884cccb16e5dc4989b2a48384495a2ec1965b8bb27e718848b712222c418750fe122668bb13655af60ac9422dc8d3367444587111228a548910216845b4450a29524c99e18609d5c45b4ab18615eac8229d21e4cb0cb1448d8549762b82ec4ecb707132c4285d8b735c584e92a42bc9108f116154428771066782a57b4e4568d49390a928a2458d1f622c1342915a1645d85490a2f6848cd2341c4c30a91864d8424bd9392ae25ca296e40c4d8e91222ac56932a082dc9911f30c97891112638ac8a10f24c4679371c6196639810639968488496e23e548848a910aa0863a0e4ec818564b71865d8638b718633d1b15a14b2666590d3a5430ab3362b4d09092823365b8bb04291a1ec46c8f0120e487977141334a918e085504559132b22826b93233e40c284b70932a45587f0ce4dc8f8ad11b2ed2f08d2822725b9d20388a23a48f136184238831761224b8d728231c5687914346c5b89c91f26e4ac9e8972b23a49930d5f)
(k 9 32 0x274612e226c208fb25614440c6b8b312a4ac2887b1646183909d264568750a94f4264770bb3a418874b3a0a92c6a08fb19a2bc3891321427479189224d4840cc35642652d0a7a7a508308d7156284969534849c84e5531865b4b193d1394cca18570a26b49888d1221767484c8fb56454d4f0fb1864f8bc86b9325487189115250c30c994245652111f20e1373a55113253cb6a8216815e9c90330cac8639f6057b0261a4216e1883d94216e2a49098954c2ae619795c440d4f0839034e4aa8cb02253cb8a120b235c8385d0c23ac264f71071c49ba8211a206a99092ad7d0890d74cc638c499e43c959590b74c43a5371511d24dc8d94f1366057943423e5988497618c558970951dc878f70cf35c19e3a454a82578a9941334424550388c29985586322c7d832d0f30c2da9c845952564848559d2272838c494f196678548cb0c21c461a824680c27b91b1d628c57a8254ca78770ea3ec388791d22b415ca11092342a4bb0cf254998a099a06b15e4c9ae1564dc4e8ad21a4583089d1c62ecc32dc2dc1dc3ec89196214598b71c4b086ba422b4838e31424b44586590725a4883389151432ca927d3b08d90f22641ca907f19631c9989c8eb23e41c8796e16e1e438d392cc6255103dbaa1e4ce9d214162486a864c84b541334135312421ee4cd592d221e33428c1dc4b8ab32c868b71d657857a861568388984b8999425b98e16e27ca191f19e334b34241121e4992665684c88f0b741c718d70794340ee4c9560c72651b0992b441ccd0e343c435592425a437025c9d32c488659321fc244cd143224958e315a7d84a92b14141cb49590ba4dc4b8e90ce35c5188506e2b4a78892ec0712bc4891e54ca294312e13e15e74a1a35c13e4dc8905a2b46ba1e1e450c43d9d26435d1b139286718b987731c0c24c95121e424909692b21e413284b3a0c4668bb2dc23d2d30d2f)))
(br 172
(k 9 28 0xcd07d5d5550294dc428a1264838eb28a2ac4848ba5e55c45d030578bf45d1331254c57d474e41c69c94331228c4e96d4ec33c6389795f45c2de8b95f20e22ea2a7228c909894244883f88d031c428af45d5520e2ac598b399e664992d2a0845d434ac44d510cb04531c4794113a1a49d8a34c4186264a2aaa44c8392f1765b45089119e544245312562ace912f2423a4b394f25640cd29511c64dcbd9892465b44293143c11e65a3202652b25c5988919a4cc83a8a484a58e92464dc256a2a8240c3a4bb113214b6a160523a425e5793241c50c8b14e1d242cc19860691d229c598cf09d1d52f16f4cc718ab06a2fc668bb4241322250b28621eb98b73021156112321e9d8a890b5043ec89a722463a53112f031c3d26e9c89d90a2464589d2642ac9ba06212a08bf1432448585799a0cb31d0717610a10626e618c72649726213632c978b728426c1a4b70c342c429433a5170972665bc604854653d12b12b4e47d87d99a30c849470cf44c4ac4ad5f13a2869ba2e272a086694524425e4ad3928a5b4e912b1574e49b1d60994bcc18a331253c4491319e30c5d8a29d24850b2062be62474a1e1224e4b887f206215511512423a52309b4c50d)
(br 116
(k 7 21 0x2fca908d2bccb1372fc274ab23616e3fa2e42c424b31160e25d8be99e2722889da561f410a658cf2364c84e49989b1168b91b2161ae5d8b31562fc81a1a16e2da5da3e11f236548ab16633c3b89b15a2fc2a85121a255450af06b2dc4d82d99e1fc1f4bb11b5144250b0bb3ac5681896621a514bf1a41dc5548195e52ca994523622e4b89ba7a58447c2d09328c12e9b91b2ec1ac990690f4c3)
(k 9 28 0x212be8c74f45f9c53426a4cc8e209192f464cb21612f5155708c99657884a3e11f30ccd04f555751751454bd511191565184c55510921650d752de33451baa28a2ea8ca0e0aa0a41c95a2364656101aa8ab682e640ca79aecc90a1161857909714304e90a5ba3642422e1c48daaa1f45693727a6394b1365442151904296e1fcab8ad41c51461a561452724dc5682d0551f14529e4dc918eb2125b46192b2964f45151f15a85986959962ac569a92725e48c8272aaa2eb993710948c31ceb10a0cb2dd3b0b73dc5984653d35c48c4dd172bc30c9ca3e348838971ee24c5789d28638c56a0609718e3488495e214918519ae679320358761d65587598616ea28af07131c990ae38d2d04884991f31c958818b32749d9511ee12a0b69687d0d240caf29e15e678ab1362dc990c31342c24c94f19e16e9d85798e272758cd0e2428bf4341c68b93b23e2ac5f88d0c342c5190720633c3117b09d32c42cafa12584a888d15a2ea8f8a31614344592d10ab48bb15707d2ec8489c90945c8585da3e2724cccb08daae47c8191e14f2dccd16626c22e84897ac25f834846ce3116658eb16647c3f89303ea2e8185b8b0a0e5d847d0311f4ec6597ea288184ed3345c2fd1b2862365983f97628c1968d96e2768385a51b55c33d0b1612367583885ba5e20c458691323ec758ab10e51c838a30714ec8583499e8488d82fd171061ec6b88532c5190721648c314f446c6b84ca0e4cc584bf11b22c57816a3e33448cfb256176859314b4a9))))))
(br 76
(br 166
(br 132
(k 7 25 0xa48cb166578770c345c44ca28eb25c8591b10b1866b90718e1d65581859d2dc20c759492a49d2ca13a4ec4f4c316e43c899176044d93912a1ae25e27cc72a615e4b91b0af2ac5188b0f242c5994509221c9d89789f11a1ec5992a5084785b95608a639411262246190b34c156549810ee21c8d91f18e42c32cc31a632816e46889a5e12cb588711e22c9e90b28a25c3c91b2844bcb31ae1944899e1962545d)
(br 72
(k 8 27 0x4343dca799644c7588323623c4b85e48d9132b4c70c3514194469822ac13a658f71fc91986504b193b1661d44994f10a21c4b87f28a2acd311341c34ccf09d0ca2ac2cc8d35c1ee6589a96633c8388556440c658ab26c31a4e857b021fc4d94521a33cb28c145c18e274838972b4818ab25e18c468d71961c43f91721a74823e639d632c6795928a41c0a656a26214a790d1ae8580be6b9430325744b84f2161744288f28a4b44d996182598c718638c698cf20e4f8618e328c46c194d725653c478599ee33c639452265648b9071d26282b4cb13e2bc2bce308326c4794514534c758428711260b43f91310e0e41987b314a9)
(k 9 33 0x1522ac838cb18a4e42ac59a264ac34cab87f13b2dca1a361528b8d491b22e30d6111b2267183ac5b92b29630c51a6a1ee9193a1522dc56a1627643ce905249c996604af23641c628a304b98a7589c90d30c41cd30af33c33a4e9d2139435511070e9272524758d32bcab08b95642c8693620e30e9ca3e54c859430eb4fca58c3a1ec088f23645c0a648d812ee2bd3b1072ac45d7125e18a608a3949256d282a5494f42342ae9c8c71d65c45595a3156512f23ea882bd3d3a44e50d06101e89798e5788b21627ca990d1d289863a6643c8d84695628c5984389e52c9d8c10f21a67583098a5088782ca918c311a9ca2e42c869072a252c7b8eb2f2292998e926c1528f90b22e5847190d2c65ec519495042d08d0f21d44e86535d6d15711b2eab6b2a6243028b8c716641c2bc9ea1e314028558870c10f64f44b9610922242c95e2cc3299d10a2751307b2162bc9b0a8a462cc95889a5e86828cc130c34c89860889b3a578cf06043c93a38c9c8c14d4c309a982a48358c526c186878cf22e4bc7b9394344156426a31cc327e4cc958e925e41c7b8cf13645c22d3b14225c3f9590879663dc6386530426c6198a0612724590d2563a4ac93325e4ec30cc11ee0f419ce319e1fc6989711f2745096e3365584d8c516e10e0c952136274568b71041826588b0cb24c4489b13e30c3b90d12e0975e4b318e1525588da7218e978a8887a5a7488d863a7230d1703f92a50896a066b84b48d98a142568c113e26c618b31393dc4b4b70c518687887ab227647d0d3ad45)))
(br 154
(br 113
(k 7 23 0x1594545094727e4e48195e4ac25e5789720625e6086594218e9ca265148588796615e8c8a31132ac5388c96e15e9d8919ee18643d170b62b5131964dc878ab22e19c3c89711629c519572862cc5b93b28a104cf0cb1332ae4dc4b91922a578f70cb4ec454b70c16545394521628c418b32a42ad07)
(br 99
(k 8 27 0x3ec43c772bc18c2748921e3044bc7d0fb21c2bce944c44c830af2dc13a21c9ca3e6f4bb9570fe1f49fa8a10696893089a5e3a4a29491225586191f28c27507056a2e42ca709d2ba0fe608a716e564a290b29665858d134e44597925a21c9b8a71f6579571130ea9f82bc6d47c7b90f20e42c1483c95a52cae9452842746592e0fe1845583a4a118c4887d14625e5390f0a142c2854b0ba1942963893a0fe8c85198625cd70a71560ee3e87919f28c2ac50a6e16c44c9d2b21964b90b0e221c5b98a13328626e41c3489115e5ac9f9a6568630fa5546b89318214e3f83e9560ea9685391f12e24c8994710e48cc5063056a921a6578c27483daae06195a8f90706a554978e91ae25c3f89f25a1d43e8931c447c1451851f2b50b12b2dceb)
(k 9 28 0x19629cd718628c308890ea24c1522be758618b626e8f893196c092f0b714e4e4d48a932296828ca1b02d680eb604ac9165b8a90c328c791453044dc758d225a51455d8124435c4f8b71d24e53f31443c42ca934c32c8187733c33c1a4c12bc0f44587913e2a41c93910e29c7b9533021844988913b182628d319e32d490a29a621c838f70eb13e3dc8b12e4fc30caf19e568338d70ea18c498891064e4458c11d61dc6b4af1a621c2bcc344c35c5992f11728a206b193b1152dc45d7b10f48c24c4b90b2cc419861aea7835d0312f1891a4a4ad65e4a888b88718a4fc5bab218635d810d73dc12e8ba9e2a22ae81a4620648d0b1174ac45c6b9791eea28a79452568f996234af2ce574565032a648ca7859a6e4fc6a5790cb45c6b845c4b9a92bca90b331432caca864ecc088723e22d1310f12f30c53cb710640c8592315244c4bcd73ac2dc4589722629cc495929228c4888f90b10644c4994911227ceb41c104224c498621c8586589744c7588796e0b4585791995142bd4915241cad0b70d494e1dc898b747cd32745080cb2a5070fe4cc9785b206244d288198258c304af15a8c87594e1ee59857c5f0fe2b49993f19e244608cb4547d86b87711619c9b86598220c538ad20e2dc698c50fe515170a34ac06313e3e92258c36903067996a283e91215e509391a941c4e8274bc95e9984e9ae20c20e1a499a8a1fcc513334c35c4f9d622c568b344cab)))
(br 172
(k 9 38 0x48c95a721dc3d89f12e5044389112629c8a98e52418e8ba5e5442ac8b06d26c41ca32763ec8190f42453c1366950912a3dd3912f43448d4911740c4b88494b5044ac8ba7618e8784eaa20a499654509454af02acc745c87a8a16e9b843d3b25e2dc3595d12e6043c88f20e40ca2939234272919153ac0af1d442a7225ca58fb21e1eca888713e54ca487d28a4ec8a9411393ac8189134c22a87832c9190f454af14e3ac4988aa0634c43ca31066181a531c75a721f448d43284af8912f61ec9990d21e4ec4690312e3a4a891504695e31c32d154bca984552f30c31d0728a89811a2d8468792dd390af4bc48d5116343455d8f1134dcc684da8a5e4214871031f457486a9215e51857a1e22e5399e0c345c45c959232dc89a160cb43ca186196e09f2964349f9371224e91342c4d9392823ec758f711534cb323218605791325e9c9070c355cc68d240c48c9b12a2153d06b114ba99511a1c657c8795316e26c7d8f720e18e8b9031468a847aa2186a48579561514bd19063a4630d5d05b90330653c7188d092579952a628c31c9f27e2845589b20e4ad650979474542ad172a641c27c9ba2643d3b12f2320fe61a8a20621e59a162264bc5b897a8a3dc879553acc10918852325444e88b20625ca993b44c22a2ac4e90d14322ca491348c9d8479a652c23d030d629c4b85ba162468ca1219648840cab9494249da661369b88990314529c9189121a5b4aa8691034549c9490ab28442a5e2162745593728c26c8b9822cc274328d31162cc519863dc4541ad2f1422462dd650a142caa9452062468990d3acc5)
(br 98
(k 8 28 0x5747d1166393f0d616e47848cb71fc47cfb2564cc6906596e8389b12333c48c9f29634c0b6678cb2a44b865a5e0cf2a421c4d8c72a29f92612e9d87d8ab52431c4593b136b5846d5528d091332464fc594499524dc46d0d2121569694512331c7d90b11b45c2755504ba8a4781b8849465b832d2313e2aa518fe6b88d96623212d48cab22a34c4b86ba7650c2d893097a7e8390d0934ac48cb292d42c2749696647c554969950b70fca33ac07110641c8f87d194429520b496847aca23447d0d18e274910cb23e0ec5183493a4b446d6d1225244d88593e2ccc3)
(k 9 37 0x4243e97d10658c9d06932cb694f28a4ec2b4c312252c8188f8ad29e1f440ca18c732c4356d1d211a5b9192bc2bd51072594279390690ee3aca48418eb1162345b88b8c623e818619965685b90e1069d93f08d4243f8c21861092dca8903216658910c73ac8c9370fe4b83b93b2da3a49b8ad2ca574a290b1d62763acb709e25c8c93927c0ee4fcc71373ac9b0424c7122524ab94b10640c9c8d226d070cb28a7b82455511e20c13f2bcb712e40c458d23ac9b88fa9213a9591b0b73dc9c96520e26c6b09f9d64ec8386b16e21c2544795e1f4a289f0fe424819a60af4348d88b32a20c6194527e5544b899aba31cd7057a2a30c1e82d28c15e5447d2da4284f8af4b408aa12658af0c22b44193a1d6cc9032ca244a4846ada4e4a88579a64649689b11e558434c327253ca29071ae15e638ab0c64644d8639a64985786b91f1960ee7d93a1ae7b92d27225e718d32cc45c4fc4b96e22e08622e999032461fc7b96332caf1071ae1aeaba3620eca8b084e93e50c3190312e16c419094ec20c871460651ac4187113e23c3f9220d675847c358f715e6b96611ea98ab8eb4dc35c8ba8a25a53c8394505a23c2d90312228c75a1608313a5b86b34c45c579c60fe498658af26c32cad2a415615648c1b95728653c248fa2548f8872a61c42dd451090fa59843a6e22e32c8f15a548569361ae858424479524e49b92f0a34ece321a31ccf)))))
(br 70
(br 154
(k 9 32 0x35cc12a4cc8870f640c538eb29a5043b89318a15e0fa6b9793043ace929221c650af28c1947594e1072a43a46544c27c771f61843a49129a182598a48a20910d27491316e62815e54ac2a0a6e0d20692bc2266293e534248a31669b8931f629d590d732c1d62bca91171a47d8cb2b41593a4a6a6e2c9890c10d29c83e9491130c12bc3051729a185371f62b48907d176304598b711f28c790c51221e47102129a624348a30e229a4493a08b889304a39730d63dcae8d318a27c27d071462dc5982b9f629d371316244c4210e24e45694215e08b9963e887246504a915a22c13cbf1d62464acb700ba489965493310e3dc5f8d315e2dc3685f9d6565150d720e5d83dc33caf1225349b8872a4458b71a62065d9591d6338838eb1164dca78412b24ac9894622632ca59151d625c5f861484112248911492849d08b9d228c6598a0cb2721fc2bd2f0ce8b94505f15e4b88b94726e1ac418b321c7588ba6627c5185311710e4844f94b2564549194941c454b714f3dcc12ac35c578cb0f6174c494d2c20ee248b314629ca08ad18a1c45f8629d21842745915928a154a992f22e18c4e8a717e4487930c1ee4ccaf17e5744b86199629c3092b0ce17456857a2a16453ca91465047d9032161828b87b0e2514838182578609424bd0f19e45c6244390f19e8385d8f610ed489d1172b4388bf08930d130449863c8578a12dce3)
(br 172
(k 8 26 0x12f32ca128e12b2851726e424288f72bc154e916e16e16e8b90734c0a4af20643c3392b26e3a4a290721a44d2f0cd45c890b742c2847194521a25c838e91664a85091608b2125093728a41c478b30852dc8599e11722625d0715e33c7b88b96e28c458872ec41c8b9132162cc334bb1f63dc288e93140aba2e4ac339121ac4a8b318a978b71d2272659861763c840c31265449525311d14e40ae9b8f20f24e57d0cd2243dc125492262dc459c622e4ec4b87ba06ae88b90f58466c97a8a0f2bc90b3054d1552ba4e46689528a34915)
(br 160
(k 9 31 0x2da74a961d25742499940cbf0e932c2896129a25ca29150bf15e32c478e328a3ac2285133222c2495a4e40ad3a45790910e5e48a85d1a46794d0b24e4a28c2544858b712a2aa668bb17d1243f8cd07d23c988bf29a8d9391d60fa8f8ad0d702d47c7b9061d63d85b06b8eb2c25b49ca765347488f15a34c4ecbf1228384ed0719655ca38f71ae1d2418ad19a8188f8309ae3a42d8eb15a4381a53b4dc5249d94d0c634c9b8ad4cc0fe5945fa5e9588d84121447cfb0691662dc21c7588547c56a1619638c5693113b47caf024a764e47d8f70fe3ac40ce90f624c4893111b28c658ad15e38c8b08fa121764787597e2cc55c3f8ae89253c759311a441c8b0f61ae2ecaf1a6131184cb0af17e4887595a1964e4558e915a998998eb21435c849f629a4bc1091b0d25542dd151162569c90907f1745199a1d25741945d2a638c8f9372062bc7d48c4dc9789713f40c1248f2562065f86ba3e12e7485ba6616e21d5705ba3e2fd311a611e6685b8f624c35ccb03d85b8ca4788b26e21caf05d2445b44890a0af27e1a5312b5172a41692445795a274518590926182fab29d227c7d8f721647c8b85d16e544cc94521a4545d8a32c2534b498a0c54242cc9716e29a0b73a48696130a269711842456506922e2dcc48492144244f0cb40c2ccad0cb17e8a9990349d2bc8bb0b34e438c5d12a33471)
(br 184
(k 8 32 0x25c9d02a4653026b8eb2421c43c87718a2ac9996f12e52ce92360c4908790ea1449d1c62b43049b0771ae97832ce93ec61a620a93a461854b024842a5a525e0c4068750a2314388bb2a216820a162da604c48c08e2868434e93022a8a4b62292308168eb07221c6b9492845b4a491218924242c428711847d8c32a2304ae99a13a3149f8a119ab48448a951422c7d94521a3a43086b94228aa39890a9334d8826a165b4619492a2bc825c548571d69791b10e21a6b8770a195121644c549124c4cd1c620c2a49508943c2a4ab1a61766789b16623e5b8558793a509)
(k 9 31 0x81982334b485913ad088908d8cb2249c8873344e895a1e2124b9310214344189b26e1466b80909d19a3c8711661824a8289d2d08c51212b45b9861861d2989092441641c8891d25089c83045b9911d65844e9214cc3c9810893346184e8cd1441566691b21a9cb4213925ed0a8a1454e57906195e4848f90f16d46c3884f1a633c5589794241c2364846191234cbb0e92cc2ed0b16e2550906594234c678bb19a314618c14c44c484922298042848e3091a128d91310951447d0b14c959520cd2623dcb68989f6142a287d8822729084e8f213b0e4169521422ec4bca90d34eca389d4242a49ba1630c3a43047914438b4222829050859684274e91d124414850a122a48b09d272308b08c345c05b95e28c5d93b0ea0950910a1547d8cb0bb22e32ca192b5f41c8c10cd52445886956044a102cc49176304a1302194958e22124e8c30909393046594f30218412130d17276574a782755f2c234ca19533ec8391b1420e4cd1564482bc228850c266909292288c095a09d0fe4bc4394223c659031ae5244492b1862066093f0ca584558ad3a40e44e424865334b08e313a4aca90ab0cf22e25c7b90f0c25e50d0a135c2855313926c4251b1090c2668024a104a1846696d1964add11c6097ade55cfb0753345996d2565e48f8d319e2ec6586107246d490221941d49d0a12b405d81238c2588b0ee35d09236508fb1962b44e8e20af0830e5171d61ec8492b13a54833986152274e90a2988568e924589)))))
(k 8 29 0x11345c6b93b1d64c42bc8b232608509560a418243953262524450c71392acfb15912422c509c6184470a64ec2e9310893acab850a0e216658609ae1fc148390d21243389f0e23e818e448a13042b93327241c718f61423c89b9661662bc9d19e139156508eb29c44cd3022e608d2488892322cc9c8a72fc10b224c112e18434871232362719170a32323ec7193e1e4418bf14e4e4598cb30c304458971131e4338bf16628c328eb0ba584388491861f48c98a0876a4208a33026543d9310e22cc5f87d10629c4582909230c3c8eb232314b7))))))))
(br 133
(br 103
(br 136
(br 147
(k 9 28 0x113187544c595b4dc6698914932a978a497b52c0faa49575e44dcd92062f260c564b51a29f853c9914b344c38cd16e295750d118e44c668911422b45aad629e292ac93f4ac14a1a2cc9b21c46294909787e21c22ca50c352c4bc4a8b23140fcb5036b32c893218a348cd5043a4ac8d92965e4ad894a760915844a9791d256cacace2568f8791422c4a78588638d21f4b78cb29e38c87848a9627eac96d2b61969d84d8ad1421f4658bb1a2558b398621e5f52b14135c504e90ad17a5652952423c26cac9954fc3a52b5444fcaca261c61629499aae8ac95d14a6643a55116a1624eca1074aa28984a9590f2668d10d129e9784c9b28685ad612be2ec91164d9322434818c8ab635c4d848a2629659c7d2ee296918b0aba14aa0af23b2504411611b22a852d795b42aeb390725632c7190d4ec2443c94b2c4504a5a5e2961325296d26e43c539772b6644ae995176cc830d3709923ca08bb27638c3652f5440e359c9f8aeada505791a418eb08b09a2575290a09b22449585920e1a43688514e22c58b122524dc958b727e30cb09512826a4c499a968745370419372644589b8f252ca50d96f418e6c8aa132588559134a42645e8b52ea52c458a718a2c4688491424a5a904ca6e5447d19514215a48b1232a294539892fa26e3e991282574e90978870f24a5973b25445d8d118ea485252f2263a45894b21eb6855d5b2062263f92f352624a48d338d35)
(k 9 29 0x1674dc46ce90c34bd3b14e47c0cb43cc325c4dc4b4538d30ce25c4198650c8fa9611f4dc538771244dd0708321e9f85194b1664bc850a321e7181a22c4b698629671a1eac84b91b2464b4245592761dd5d15962cb8a5a47ca695d2521c65192b12323eb399f13e32cc88e92ea21eb296d0329864d52f04c98638c3d8a11d2214b68b756438d070834fc8729e21a2ce434959860e29f88314f2444389a9c681830d2d1d225a4588caba1228d84913f53c9481b8a72c42c4450690b11e4530e929a3088c848aba3e8a69371c44b50d07d08b1a4a10b10c224496959504cd12f0a114e6695926e0ad12a2cc5a89f116619370c3166ac8771b22850f27e63840d631c657446d4b2ae478a594325a56c9b88f15643429d3f12953c3355120e2928c94126c3069d9372865044bd3512f5b44ec9b99a25e5ecb19762364dd0d12353c3a55110d40c53c53d1b25e4a49b89f1164789b93b2064bc970b79631168d9372a2559ae10d2f2a8823c55a7eae89592e15d4fd3515128c4caba26c508cd352664c497d2ea5b4bd92b2d241cc70a1a5a61d6312d4bc4b55b1375ac0d62d4b58d92e226c508692da3343e84c8f22c44fd5d4b44b97d52c8f8918bfa6ea784b4c70ae2ac4190d0a31f44d95b29e1fcd105aa32ac81562ecc72565a59f2b225c8f8ad29e35c9ba9a38c10e9b86117661830d371a6534418790ce5a4b195d16256c6b95f4a513))
(br 82
(br 113
(k 8 26 0x25c4ec1b92e9f8b318e48d5731222e2852706255749cbd22633426e9390a09b9329394f0f25aca691316233423d450a42145093b2b407f49d572fe584b59132465148c88f2ea4a50909752c212a6a1e28c4f46654126a5a4bc9092d661ca588312e4648ba061032642b4cd2462f45ba8609943c9d98624e16a979b74b42642a41e423ca91221062789b14e2845587525c3ba7a18424e9e8bd40c25cad0a71569789190a13e40c8713b28c49d1332c4589f917196196a284ba7610a8685199a22e334a593b4245f44dd0921a5089f94546424e43c5ab429689392d40d1b08b0459325091922614149cbd14d5646688994615a428cb1194ed07)
(br 99
(k 8 25 0x84986618d121227c438d92b44b86c93625e5588b05f0565d8159462ea26a6ca2623e66866a5a1292b4d094110410e5694215c226a58c321e42443855d6f10e12c3f92928629c2d8bd23e28447a5e10ec084792e12e5188b2640a1146978b321e484d90a5966ab8bb19a63cc0ab21322b4a090a24629a48c6128628c4b8cd176214b70b309b9452dca993d25658c5399b18657c4b94b55c44c5b31e47d270631452cc558852fe2f4a0859a124dc49d2312f21e5049e87917649c8b93730c424a30a32324a48499a8d86896b27a50ca284da2e27c5d84b16e23c668b514e22c50c46d171a23186894650507)
(br 43
(k 9 32 0x9391e1fc899612de1ac584670b69787907d16a4b96b12355c23c8310a50c6689388f2dc166559d2166a584197a1664d85e9211b247c9693b26a534959170c640c5a94322c53cbb11328c2f455cb72564b43f8a3176a9827a479273a45198643c2f44c84b8939d24b48f98653c9182649728c43ca690a1095bcd10c216e6686191219618ca90cb44c28caba5e2c2558518a906922c3f94d2cc22c618ab22643c6686193248c3888525a2a45a8a329aa58c591723ea18a18b34fc25c49cc31464b4bb4a42ac15922c4d91323d2741c1b27484796626c3344b8bb2dc5154310a1364c90725a16635859a9625a6d4a30a31368789384594352c5d89714e1044d8d10ee43c969869b8285270b72ec2dc7709747c49ccb0cb40c264b511216a6189d94609baae4bc6b1122ec618554b50d0448d210953c30d2d20e1529e8d1ad229e22484aa625abc810ac21168685ba7e2ae186c092d2f24c84c9a21092069e90d45d4d10d234538511810a2748a293d24e65440d6b2465845acb0a5a24e61830d3b20649c3a4511b28b866af22d44bd09074b0a83aca07d50c308a716a48c3c81fcbd26448c8523e344658a319a4bc345210bd2248b832d1723e61a5227a5844f497a5226e5190d23e2763b9070995b448c9d86ca4e54c84a9e206a289791a0ee254911033444eca296116626c65909252434c313b50c30c9d9232a64fc869453a4244cd5051b)
(k 9 28 0x6188b07f28c5093f20632c1d22097611628c830c31a22a8b507f11b22c9091f10a23e938948b326e1d2938871b24c83b92e44c3653f0d162c4dc9491f2262a44287f27e25c18d1b16e3584b8e92864fc8303f966214ad045d5730c938a110a47c35a5e186264459361d22c45682b25e44c5b08312e46ca30b12363a451a1a08b46c938b11862448988515a4fc51a5a0c60568d94522e6bccd89e92e12e8c8a313e26c44c7708988325c9392925a48c9932c174938952fa4fc438b10b60ba658a312320cac9431194b486a0629626e618b30c221489830ca2a7a2c52723212e16693a5e0fe14e458ad12e4a8568a2a36a182cd2f2d443830cad20c22653ca192323e4a46716a4644387715b46c4f8852424bccb1572ce4f446d2729e18c458a792a50c419531ae81abe296116938a72b22b4a283f9622d41b8358ce44c51a0e479352266ca5e48c4694529e4ac3fa4e2525689524216132c59c595614fc21847986254a98ad25c6682652f2dc2cd4b12f28c28d7f11616a0ce4881a49522c6c87f19a48451a3624e45c5998f2a64ac9b9812421b29fb1615a5d84589928449c8316514616a4c93514256446ccb41c20e958224bb364a58a0a3625636491b021b24292904ba8a658a794622e30d213a45044acb306b2fa658a307748c8b92d1414342b56d2d227a28c8523646441a061762dc1125d9171227489799a23c458a312f146a58b30a332c838a28a09b21669d90d2424a49690719619651a3621a514668a311e61c459532124d453d172364b503534ab))))
(br 91
(k 9 32 0x6c90e2a4b89692b22840d9136a091f142214c397515632d2725e45c9927e9fa4647c959d247c6908345c47cc724e12e978bb504688b50f217450a1226a87884a361364ec9504384d91a8490f2361544bc5d142604ac8851a23144a92b26aa689d8b50c22a44a9351964bd190a11192647509da825184d9354841411a4c095918e28c4a87516a48c1a4a109b214b89352642a9454f4054aceab99109a31c8729a1669788f08747c2b88308b314264d1136136428ab91f10a5185ad275649084d9d22d52909ea5231c6c8a11365443284f5092464fc5d8d320e595372ea2128d92f0978b31675752308f20ca99611a654527063932364388a928c0d28488b14e2d4b097510a184948714844a5351071364d4a893f1464bc909c65e9430549452ca48ca195926e544539210ab2c29491a1d44189b20e314c49750e231c9e88515a66815a2499a2844d88f2c4264509692822c49da1a16114525e54c558e323ea08a10f22ce9a856c8f90e4f5290ea28a58a4e3352d08d92f29a1fcab88da1a598558e9142a9894a6a2c448d4319626cb18a184710a20c558a119a16a588952ec48c508b613d28a234508cd54c3a4b3242254978cb12920c2ccb118316c4252343cd7)
(br 145
(br 37
(k 8 23 0x41c5e8cb2822c4ab8e909b4352725647ca18ac90d53c32c871270bb41c4d981146434a694325e9b82c462d410f20d253d292f22b63e92f08732c4fce921a9394329a28c3ba361420ee30c9388516a13247a3620c4392f2ce2cc4f97b24252c8790335c27a41cb394118f142588872b232c9f861a5e2cd2730271937534549750a2624be96529e4ac628b52da464a88cb02d51b1c62cc9b94d15a4ca82564314e91761464dc748c72f42f52142430ccd)
(br 46
(k 8 22 0x2c60b88d2d485e92952441d8113f56449d030bd162244d74f4564565274344b47d08997aa8889927654469090851272649492d12f44c46861a8608f46c5d90f10a6b89ea0e26e4a4e91b20d2c49511094645587509399640c6c88d10a3a4838bb5645650d594234568c32a266ab252c8f96b2366044889b28643c58d3d26e4fcbc94f0c344c5249b91b1c61d43094b4244fc9094b27a524a18e910a43cac91b10935d2904caf22de6191b4b4292849161d22c4cd5342ce978c70ee54c7198103f41c5d89790e0cb30c7d0aa22c4bc8390f28c32d4f2521226b8e90c34dd35)
(br 28
(k 7 19 0x1274bcc308d32ca18c4a2653c6b85e96d2824f4e90c35741f5070b12d431c899461d2234cd0491d42c43a94134432d4d0d314d14d2347184719a568a6aea1d48c9211d2144c4a120fa5345e90a25e6c8cb4d45e90d2321565052d2e250c49ce90ab28c4b4619a61c6878939ae21a818938559ae4f49f87946c1f45ea5204135d4d12f2de574a5913256624a88598c32da2d4629595047491942499)
(k 9 29 0xad122464b2858b62084b89291272a2103504b29790ab14640c3a8771661f91b2445b49b1414342b54d1131566b86ba3220e46c74b0212231cd91135c4949321812644512716a2c55908d92f17632c2187718a2a4288750da594870992d42649112f44c21d211d2848364bd1544487727c418b31362aca684395a23444ca30aa424264212422ca288e91762541c69a8912825882a895a122c52903b9032d5590651466286584a87f0e2604419326c986122236588a90a62366288da864842446d20e29a5048c94320e1d4ac8ab24215a8989518a638569961627488511b25e41c5052d0e232c7494f232484d90c316225450976348245350c6156548a112a11b264899071d23643a90e2ec468690bd26c1a5712525342d58105e9322845d8ab2424a474a121422a82d487136254898c50cb23c5d8e930c6114d0b30da40c429270912b4558a91124c92110323649c7508a6c4b885496205105a4c8488c71522d44290e1142b8630642c4551594a44a50934447c948b1334344948a90ad49c6b81916a28432c50859a3631c4a4b529e2ac29ab695a2b24a88d9464c8504d70a32363a4b692f30c5d83b95a28835c9b94f12d44d4d24e2d4289192fa132a0922252318948aa18614683893a5218ea1865ac618a234ba8a254c4fce30a31c64a4318512b4908939d216a2454f10f0ea6b830ce94dd351293341668d8ad2861ae9790709b44c9f91f206186ac88b26e122938a10839166696227e132315413121443a8a6a5e4ac7195d2b231c26c4c8c728c534cb226334949192428488988495a4bc41ca31961f444cd910750c4251b2422127488d823a5222649d371c611e638a30b119cc30b307f26c4789f2066b858919065364752f403))))
(br 46
(br 154
(k 8 27 0x4ed2725a658a591a5595720643c6988b14e1242d4872864dc22c3288d156748bb0d32f441cc495911a17c9d848966534969032862ed5313728c32c5d94311a568518819565884390712e0fc5395729a234a18b115a2cce30b324e2a89386993228c5398e25a2ac265372ae5241dca691f51443ca595b146818a1a7617a938a2a320eeac8571c624e16a4b44f88d15a2cc55a8a6582cc6598111228c990992f4d91372ae1562c5453a4c313714b25a939434a42644a4b0a4e25e879530974dc32d2d1451fc5148b242242c0855a0e1d25d8948aa40cd7)
(k 9 36 0x1495c4bc9623a43350d18a2a4a792706b94e94856aca1f4152539961292a49da2e2d41f4d11451ae8183192219a1d2176569272565942891a29c638c516a2450913d1d435cd908918c698cb1064bd090da1c4598a71290e29d9651863643a8a31092d4104b115a0b4224538b51621d4548c312430cc712238c1529786b9370e29e8225094a4a891e1634a490a261ae81842432c9109111221c4593b2c62ed1b14e2cd3d37a0d7224ab98d26e2d4a4a521d4388b124236474a4e1222c45508d8e34a42893728628ca88e91f43a484b2a5e844c938874f5070e911e534b49432a2344878c0a2e28a4693f2963149087b14653c49c9da262144f5030d932c3a48709b4a42647d12f18a29ca492b24249c3a93d1a22ec63a120e92121a4992ea214638cb11a48828a849214bca19292d430c265092261a46c84ca4e2ec65aca11a2c4cd13b19a83ab227a212186aca5e50c8998f242514949071ae3351925a06ba5a3a48394f21e26cbe96245c194a910a5443e92b10e2448988d2ca4fc84840d0f22647cb187512d5247494f22e23486884a7a5642b52b27ea6830cb148425aa69891d2564849653341b2af9092fa48496a4e2268c8515270a935c5988f99a3449685516a1365885aa9219a2d25893d62414665a1219610e8f8b31a250c748b1292334ad4a42122a57d035a126b94f2062149689e8ea43c2489118e5448989e8a4a6e1545889e851a124dd2916f30ca192b10a10a8989120618635d2d53453c2a50910a31c899630ea43ca889e8aa2449fb12041aae624a89d15f5271816f4534a492f2fa484939196542e26b8fa2924ac9b86ba5a11e31d1309eac2938a994325e1525188995a22674a5224ea88a79094656514911744ce32f56b))
(br 102
(k 5 14 0x94ad646c3e93b2062845488512c5348d2c211a748448b12b42a565)
(br 132
(k 7 22 0xea2d434d371464fc599d245c95879196296948a5a5e5444a4b0ab20833a45192b276244ca8ca2ca4a44a5590a93a45d97d51412e9792931c90810e4a49097a6f4358518cb504959371a65656b1595144dcc7159146288228c320618ca4a5e9e84dd2f2363a840d6b08b47c6385e94646c4f5210b310640d3f0bd1543a93b25ea685982a4cb4a4e312c3448d)
(br 37
(k 8 26 0x1520bd4dce90b12b448a6a0e34d52f21a31c3a885069a6a8389b9461a42c49b159194b54bca586595a40c2b89b91e28ac798653c4bcd71451ae588d31160cb17a23e4887f49c4790f3a430c3c9c6186348a092b1a643c8c93725a4bc638e329a438328cb1ae4bc719434ec4bd0d0e926c25a40cc328c34c71a0e4c82f52718632c2525e9d21a41d48f21a31c2f50f1461272c49b13540d7d23624e1ac8791f11b2c4b18832562426588712728a4d49594b40c21cb31455341162cc5d90f3a48d8819626b840d2718e285590a2a4e4dc40cb1306a786b9272b248446c819351b21f4ac96110a284638831664c8ea18646cd30cb38c3a5430b084718e4346b9972ca61ca590f2b64d52709393246c6385da6a16c878a730c2521d4b31ec30d431c6978b18349a638ca1a0e16352c5d90328d6b)
(k 9 31 0x28a2069e86652f32a1f44390f22e6b44288d1274348994b232574505071273a49924211a9489da9a15a1621d2559030ab32c910cb4a4248b509f2ec3a45712731c41c658212ae534a19530921542ccc71c63a8438c71c64a4bd09115a2acac897162234a304ca5a5342c849292464469612ae1c49d8e32421544b456a5232c109410cb56425c6591f1624dc55a4e2568182c455a5e44c63857092464269810c64a45da8a0ca162a29d261830c9712f49c5144b99654c838bb0aa28a9487f30240cd71130a921c9491320645c5390f25647ca79191c6979372642b4550658c52fa464ae95329e8991f14e2ec53cbd41c06b2ad0752c17a96a9a0892ac9b90f29e4649494d4f4908d590325263c5d94d11313265ab209238c38d132c420e8985d9969d8658e320e54c9baae176a18598cb0cb2f4589d20ab264a593725234c4683c9d250c5d8469b21d25e84b9c609f29625c558bb0c69798e0d90ee58cab92b28647c9090f18a40c52ca726e38d2f17a3a9860bb5142eccb12744c83855a966248c85da5a4843a52909943c2ad4d2066b8898c719647c4b92f17617a9498b11a5dcab863ac626e87861ab2156588549c653c819461ca6a1d23491b)))))))))
(br 97
(br 135
(br 136
(k 8 29 0x9d28620c598ad3064ec564c10d22d4cb07f2449b88b0e20a7344a312e2ba25c9391e1a65b85190e25e25e479b20a7564c7052a5e6b86392f11632c4f9591595bc34d2b15a3444d86b1331a54bc94894a563444d89e2925649a89b2ae60c8f94726e9386594625e35d3b264294950d3256588938cb08f5645e94d24626e4b92b0a74ec5658b13b27c534cd13735d032960b0ace524ac89717aa18a1a5e52c52d7f2de4eca392726a2764d445a3e292949d616208f2c5271592cc58cc70951fc2cc8712b16749cad0b32b297810eb298e13c3f83c92e5356d0a59812de50cae91e53496a4610e66818cc107f264a388729c564919370e258d71047a5e334cb07112e29a528ad27c4a44d4c1a4e4b4a6947236286918b88cd286979d60b149c638eb2f4e3)
(br 148
(k 8 27 0x14d26e4eca293d2565288713648c598d712e1e41e45194b10e25c598e229a5645291f2c424ca707225a24834a6a1a2162998cb2dc1c41f52d0f25a84497a0e32244984e8d22f4224d31352c45b95a14d27c31ce31d634c6b8b511614a22c34a362f45888fa562dd6b14d08f16e46c3d14a1e45bc4f12d126b085a8d60b65185292d27697835d5749c1f6498892c27145195913e4d43ecb70b64b827c5292e0f42d44f0b628c4d893ad64b4cb04b99626a9d8b3a3626aa284f29627ae285aa5a6544bc95ad648c8f82dcb521c610bd9264dc9d9272aa1a4259351962945197a4c8a48469962c42b2499f62dc3492326a14e2d45b9ae64cca93326e28a9d8584cb5bc29a6ba3e0fa4bcbd0b50ea2f53d04f9265acb783c9962dcc599517a48c9a9635ec29c279d62c29689799925a5144b4b72d647c5e92349c29c598e3334c10a5ac21c45193b29a4dcbe865a564d46688c9612dcc5)
(br 154
(k 8 25 0x1822ae14e6092d29a2325185ba563068fa6e24c182a28d94bc304628d225e34c6b93d18240cb10c532c598a50992562c240c1e92b0c22c64b9194bc688a4a7a22e65ac24649b9712864ec4b8b723e224a716f13ec484ba9a35c12e65a4228aa585b8d923e34487091932588659464e86092f27a5e85b86916240c2e84e94e344518c10652444486591a2f45295a16e52c65cc12ba49c21cad1465646998e1b21a49796b1a22945a86097a24e56856a5a12e3f89e8d12f22b4ae9710c65ac5e94d25e1fccb12f15a4f86b06c96a278969572c4e3)
(k 9 34 0xea0819235654918e38c8d8b535a52cc0a7a29a4845b92b1a238c3291a25e8c84c84c9965848daba09788a5349388d09e4c89529629c8d8711824f4b88c519a5f44492151430423c5a8691b25bc908cd5648c82dc479275649091f11229c348cd5145347509331cbe8ba13747c8b92b27632c519032422444f989182334bc8c72b460c4bcad4b45849393b2464b53d2e2604992a25e4b48d929252c4f9190fa0b4518492fa5bc1f46c98e46c628690992b429c5b96b092544bc9692924646389f2e21a48d8ad51425eac92b24e4ec8f8d123629d0919ab2838c9723613c4a9371d622c5187f0eb2dc5689f09d35c4f44b94d15a48c9b8952966048f0cb11b38c75a3208f32cd112f3122b4a6a062328f88f98e19a2362b84c91e1a4b4903232968979b229a12e658a69462b468a425282d88d9264b44d98b14e4ac7d8969c60bd92ea694b15aa484ec9719a49c5aa6e1ae8f85648f1ae5acaea0625a0e3484c089d206535591ae2d545023ce31ae9685152d4f423c9d0e359c5653704ba7aa482753725a8191f0e3345712c4554438a329226c958478c70a712e10eae94b46c9ba7a27a5892112d09b594d912d25638d6b09ea365bc959510ca2b49ba1225a25a56818449484958a50a53125a4d08b111240c9b891a8e9e86b86524c264a49c6a68908a525a25c81a3214b31c8d8cb3262421958111e1234f49989e146588b19c62ca4dd2717154419644aaa29a6c865a32089424c89171825443297f1364ccb694324e28c719232aa4ad6f13d40c5355d5f4bd))))
(br 107
(br 140
(k 7 24 0x2f46089d0fe5744385a98b4bc3f97f2f48f93b2fa2ca6092913a8d87909351427a8d94a44c55c8992932c5149791f4d420c3c9a62364bd1111313e52c978cb4cc1a41a4892ec16a4c8a51822be6589f13a4d43046b22281848c3091e4bcb713513530521)
(br 176
(k 8 26 0x528265274448493309555c4393d1962524e94912614a4f4bd0bd4843655f09b12e609031fc1e4448c111a2745b9760e92f44c8791222546289d14a1d29a9032764b45b8932225380fe6094e2cc5b86593a4446287e1d255852d3311b15f2d66591149c46d370e926c4985e94e1c4364b70f212a62844852a9a9084c8b394a9484497624224c5b9821964e91e13708b4a52703223c969810c140c2d645a962526986998a2ac44c9d06097a44cc71291d24846092e4f845c994d4b595511223c888450aa1f4d90da4a45385b48921224449c992224cc29c670ab2ccbd0971563648d1111e429c558b625419c1dc18e3b8a725c478950d64c84c8a25a49484c8e21224484c8f2528598529561244f8a70b624c304c76841566c98a11e49c5bccb2745b8628559121e44e8c12ed2f)
(br 158
(k 8 28 0x12746c236a0a6e0bd3a4625410f20a5504991260e951c93a4613749cbb94513724ebf9135ac45c489892ce34d8f22e62c499335048992317f5c4d296d1375aca2aea282294a28c757c1631745dce933e5144187534a5b44390946c3caca5448f08f0a546c659711412c45f07494b18eafa9a2bea184784b15f31ca6893afe24ca2982167294b58c124631c2791b4a40bd31c5296749c898e915726617a848a546c9b8c11095343a51728a17ab8852a5211e4e85589d4ec3044b89124c46c529969784e865a5e4a481a6a1d21dc1dd2f182514b7)
(k 9 29 0x48c4bc23c1e4994b44e93328a29a58b524dc1569695551cb5853429a44a92545a925a594b4a1a08f26c8d097a9a5948994724e484aaa121822fe13e182478588964491b26e4eda94a40ba5aca391ea08af90925aa188d89b1625284ba6a29a2c4b48791164b49495129250d1104492e40c2784d9132062cca38fe6586a5291bb48ca29272921270fe47c47a524cc918a2aaa242a19471294dc8190913b23e3650d22425c4fa5e1132364849a9796a4770a69124849a9112824a4bc955166524a18a64dc2e98125e55cb497d236bf84d8ca12c3b99112648cb690908f484889472820b4bc94909f50dcd1372461dc8b935282524889472ace91270899452ec292a090d49c2c45a93517a908939660ee2accb4bc51cc10bb45c19d291a60b549c8b92324223c4887914a13cab9291824cc9f0978ee8f899a8605650c5588f22c2ec9d0ad8bb4bcc08871b21e423d552ba5a48985f29a51c8f9574441dc8fa0613e4cc3394311e22c2785f0ca638a59412ee5a4be95b2ce45c156338a48b2a125dca291123e554c58b313a4ba5e07519620c8f8992aa22cb399f0f2304748d3296a48a0a8a1952712f5ac20d330c74a44bcbb9572ce554cf9212664a4a688717620c59a46276a1a3624e5044447493e2aa9986389521a0e84fa8613e658af9622222ac4eafe2462ac4ba3613e57c5288b5bc3048d8e945c21a8d9652de254af8ea4db2e13326c9791f0fe49cb7))))
(br 99
(k 9 31 0x8f2451112e4c96a57c4492b2de584444d11362aca68b317611f444a319a294ab8a2848c9a9331162f46125a48425ac4a96a683eca2a9a948a594a26e5d847a22222938cd2b416426a24ea092d27aab8a3264948569a65ac999110b524c1fd1b2dc34c23e4c9a257c4d86919a2944889e13a254959271f62b25b87f13657c5d8ab166294ab9b229a4a448cbd30414a4c8cd13a52c999492be2246088fa52444568be1f61f6ac98126647c3054521209134d132321824d8a5ad62324b8bb19a55c9f14716e515430fb0b71453ed4d236564529431268b92f1452ca2b4a490d22269c8c9292e22f456d1327a19c27a93891a2247849a2e11e2f96b29a11e9084c93e33451d4314125624cae89713a50c9489f15a2426ca1215728a938672864dd4b1272224ac9095d226604b585f29a58ca193719a9685e97725250ca685f22e61c6693721251490893a468d83654b25a2962794926e2922964ca8a64c5b91111117a93856c9093d49c5e96d1664b4b894d12627c27a4625a4f49ba2622266a5e718264a594525a334cb88947c3a95927a4cc335191232b25754311938c282569692b25245a87d1564cc9e86b51c869210e349c538a5826e598ee47c498970d62ed2f14e9a88c9410ea434969692921e49e88930233490a36282344ac81e4ad0b52cc5da9226a8c88d8b551c49ca711f50c265330994b448c292979c64d49983fa8622c23d5919a254a38d314e4894d15688824cb526a5845586b14a29c38c8fa224f4908cd4a42ba2ec4b94b27a1649491216a4384f0fa5e84c8b515a2525589f11e48c4a84bce314e49834ab22462ce38d4b1568898209b87526a16c2faae4c95b2424a44f9472864b49e8932dceb)
(br 91
(k 8 22 0x28a4645197b19a4d49585f24e27d3703b9a60fe938eb10e24e479213640feb79f617f264cb14d16a304b892126a28ca08bb19a968930c126e4353b0b38659d23449e9371a63ac7188b49c6085f3024ac4f52d4a426e32d272524ec7594d1274b48c91b1364aca19632ae043a82939352a250c9694713e5c4c194d2763ace30be8884f43a52125c1f63644f8a713a938931fc8693714d34c3a493a5222c364bb2660fe8da2e11e38c4993b22e588938938fe535231621e44e91713e718659f61f6304438fa4f4568b349c498a72863388bb16314958758cd0b69b8329b230458943126a28a512a1964e91908f4843650922243432d1b25c38c4ac9758c62cbb11b28c59d334bc2c6176a29a628a424b1a522c66883294628a869571452ae1fc95a4e28a49c570fb25c34c9d09732c4dc5192912e20d1b0d34651f)
(k 9 27 0x8f05da5e81859d2f3ec5152904bcfb27c81a6a11ea3881ad626e3ecc11350a626c4e89aa223ec94aae26e3ec7f08f111434a29030ee4f4948ad0a665ca39d62fe3ad1b0c12d64dc8d92d28e34d5f0ab2be08f156b395117d58c4853312965cb2ab214a5e91128e4d49685583fabe65c9690330e4f8bd8671d27d8bfa766582f4cb4ac4d43ac3ad2949c2785b12e0caa38514eb15c13d8b16a1234a44794b28c25cfb26e1a25d89680f24e95aa29232d6818758d143465c6687f12e2f49a9132762ec9396f0ae3ac568d11dc51c9b9451a22f4868b51766981a275a96246504ad1765444ba2228a51ca892121240c3b93b26e8c82b88d8eb2565e8489a223432832a6a27432c9596b4a459c598932565acb112926a2cd4312f3ec0894a5a90ee1129a9d22564d4d308d9a24651129d1f09a84ea5e2c4948e90fe55c1969491e42490833a829388b13706706b13e9b9872fe2f4b1a5e554ab84789f32c4d54d28217d5855f17f26c5155b09aa5e8f865a3281817456a5e2066097615a32c930cb46c2be3ec909293a48992b23e69860811cab14a6587727a1272de6591e4dc32cc593540c498a55845886594e2ae948dbab65bcb18bb0c62265590d29650c9b8348d917a086a583f94a0963b89a8c616c748bb3ec29c6592619614a9e9211822f49493b1622251b4bcac8a549c5d9571455345854129650c868b0a362c44f52912163c49d4709d24c5849e9060a555cc094344c11eada6eaf8479272864dc2f51b15f40c9b0bd47c4a4a28c124e958a291f2422f4948c12c62ac9b8bb2968c87489f34c9745c0674bca387115a29632c5e87723c515870a73ec51d2d17f3ac2225390e50425d1b2469388d90928a4b4a5a6e17c32d6f13e22ce3)))))
(br 91
(br 117
(br 135
(k 7 20 0x1463a45988d94e2c4194c12122f4bd4ece908d4841dd5b16a4d44a9110d356456d830ea4bc35d2312f50c5285e8c128c6dc52896a22668ae18226e4d4a893d25a5394513a2846c84d91e26e69847a1201e29e15c4f35c1422f4a721259b16252136888d915924c848a316134c3b8ac94546496884a5e2b40fe9497a1662c4a7a364c89492314d48451890a864d48c83b95360c574b30b135c28d2f12f4dc2f5090a7334c5)
(k 9 27 0x27a4a4839112424645051b08da6ea190904c8ba99899a1a07b38d23137266215371a624c8895b212434239715042c4a0a5a4f4a6888a521d24a49e92e08634d1b1272222828d9092662947495625a2cd4324210a28488a464786b93326ea393b1552464a423c364668a61166996b15b1dc6ad230e3396aba4e2461d29ba1228a8c86ba862329d89e8c1142444ab98f19a146588e313741c4f5212ce1c69d98b28624d1b0ab29a4f49d827a364848496715348c9494317c3463b82ad3728a51cb59830ee46c9b04f182718932421a66b846c7748ca186b8e359c458260d1936918d189b2ac2f9470ab63c23827a0e11955d371112325149493527a2c4608a71763385597a156b3826a3b9b26982792609e63c9b8fe2529d9434cc2a693af6a78a388893b49c999570d626c21834cd715a26c90b0e2822f43a52929a4d49689348c2654314331c8c85ea0e25c2ce4b966152848a31c64f8598ac9290fe4f45d8e91622a42985e9824b44b4cd053594938558bc9d2564d94dcc183a4214b2ab24f45887f4dc5598119a1568892d48c2529b9c631e46c668952462849e9211624a449c948cd0be25450aca4ec3f8a725a444d30464948b35643093528259c5592d26450d1117a1429e850a422ec6698e17a5042ad5b1a6498638431a629e2d93e2aa464b594727661cb493727a54c998cd111564588a517a4844854d0b111c4651b1110d336659455a4e38c8da820fe2349ba8683a7e07f18e2ac9e8ad12a214b59c623c8c8c129e17a64c931760ab23c608bd18e48d3314f56c2a4a30e309948d4313331449c9708da8216a96a6e26666813d2310e2643b85da6656c3589335c25c1f44b48ca822b49e84530e2e85088e14ca18e30622369b8bdad612e4f9661ae5bc5052308f4a42a5194252f))
(br 107
(br 105
(k 8 25 0x26645c6c9d24dc9d91f3024c87921a1d2a28999452c242454a522528792d10a25a8d87494216a49c5d8a70aa214509074444cc9398110a1748d90920eba88d83493a29c5590d03c9370a2b09454a4a887120e4b44299a11b266a090919a2d44e92a2ce2d4668ea2364b48493323e43c4fa3226a534458551262544292d2ca284a289d19a9e92109da36236838e921e4449b8a7a660f29089a9420a92652d14f4a451466a7a58808f2a44592159c5090e4f48788306915c598651261ac4f4ab04692153c4123e27cbd)
(k 9 31 0x4dccb4a4a694328e48c1062c474a66a789a8ee24e9e8998772c28490713546453d213025148b8fe0a6478a791647c23c9989d302594c793b25a45c8f8cb26e4359b123116b1849c2191e19a8f8d90f60bc4e8a107e17c5884193d1612cc7f26632c91a36057194358d905051b25253c8332651c2a645a7a3f893a0e4641782e87e29a2f8b789e32c2d92313e24daf046c8b2de434a294721255c7f0be5fc4e86709e4dc1161dc8d8fe2749e9572cc20c5b126c389185b08327c9b05f19a3a4918b113e2381323b92d49c9d97f2a624c23ccb14227c58890a9a50cfb0832364dc4e86b10e334599231d22841783f0be4cc22c672ac12748c548ce53c5386b16a2365343587920e5aca39192ae554a78334cc8b85335e334cd88f13e58ca18cb1263ed2f04252924e4b470d1f54c1fc4188520e4598913d3ec589670a16bc4392114f0fc294d91211164f446993286444438cd16260d1b11f26e4cc4703f106cd82788f0f64ec4383f26617c4eac611649817a3f906274938ee0ee2d849c7f23246c4e93b25ac38419270be558a083ba66424a193720e4b42ad270be5ed2307707748c438a706621455c934bc50cb19530bd10c9b847a660fa234d9083295172ec24cc788d8b788daae4849d23e4bc2655b2cc4249aa860a6158c514d2524189093522232865899a8656ca791b2ca26d17033a7a484978930262a4669270a648c1598129e1b88bac622e48c9489316c24c2753315c08e59a6e37648491849826a982cd351621947d8932424b45e9172ca44441af612654c45c8ca6655ca191b25a4dc9792323c56c309212ba10a549110b2ab647c3b9173a45984c93a21c4a87492613223641a860ae3d84e8a6106534529110f6478c522c23c508a50d21f4c48950ae2343a8b78ee46c6c8850852cc668a90b30ac32c7f09b23632cb293514a234328572c6358918b60a6236598f6266a18999f645c2cc8b13d0f))
(br 102
(k 8 33 0x13708515b444a682a4490ca3a44e8469a21a229c8d94762d1f0b1434535331561a22a447ce92768b8fb0c5a222528f92710e4b4a793b0ee9b8888a2a3e3a5750b111ab584a4d11525344a8fb10a5049b92d0e2b09a625a9782661528b84e8c21263e8d229c4d8874a41fca69612a4b283c93e45c32854a5626d290610a94a450494b52554690e96042a4a089f0ee26d79029a9a152a0ad254453494a8a4848d09f13c868bb0ad11a29c3ba361410ca594438771361648891a46c868ad11421e948a213aac849c8d1061528788731246c2789b1765d42490d15a6882746931411a8891b1522b471129214cb05884fa9a4f4968771262ac458970fa1a44a89d34c428712123ec8c8c51d425c5d87510a1fc458432c645c9f9532862cc518b10469113a4ba93a46c8694a29a1a64dd1127a295071212822148c852a52638c1)
(br 88
(k 4 12 0x53cab89b28a2ecce8ab9f624c8f84da5a604628a5)
(br 132
(k 9 26 0xa0a3645cd321e56447d230999a66391f31ca39572fa43c9b89511a9589b90f5446cc3f8ab12a46d27032c74a82104508a691f2366c93224652aaa1d414a51495ade69493a5e1b23a46397606931c3a9332462d48787931447c559332861a6639532363643a93711a5e89392b26c53ca314f15a104be8c72565843c989106314ba850ca79425e8712e21d493a4217a15a14f47c9792715221eae9432aa2d49932c2b4a505852f32cac8a51161ad2b1362ec908a34a432c4bc871362b43e8710c22ec5489526e28c274a52ce4851912f0cb1d24b85e89e0d23f89797613a208590a1154294ad09d2d4288a30a50e22e88b14d1e4638950cb21c294750a794508328687887a5e2868c843a76156998d332c4a58114e0d2958999364c874a6e9e81d4cb1294bc5187912a68832d291291665745e93749c9582651f31c47d4713d033294a294323e4ac5188743c2b41a54d34c50ca68e914291831c5293228c3e8d310e2f4ae8ea1a63a44e91a14f4bcbe92b2c25d49e9272aa4a5210cb0c727a529a213d31e639372ae4d9f600ba54a5265865847a5253ca54f4a1832d2756431ca129a18e4994713e18e9185092a4ec2a4d108b90e6c8604c71b29b8a32420a921c3e9a62424dc948a3234e3)
(k 9 27 0x12f14241c8c88b2524ec8fa8a23e7d84ca5a1324a9512420e331d1b10a2a48793329e3a44184d48f841a422564a4e3514968718ab46c15cbb09743c4a47d8ab21e4b45d96320e504a913b4cc2ec8d90f10f4cc42a5e23643833890a1e564b30a91767499648c38ca30a3344a50950aa9969e86918a2344590712e27445ce9129304444749421324a4fb17607d4a4bd0cb4b4564d90ca97a9089192f08f09946c9489725645c0d29198e1b25589d1a265832c991424ec8bab225e21863b06246ca90708f1554448b95b0654d45591b0b54a422e6c8be196444c71352844a474847aa251495b3a09d5553b0b5252968950994f4908948a3a228783e8908d25e9a620e1d2888bd2764845d89b94e4acb387f16553c4595725a47c4d853166a98ab8979320fcbf89d12f36425ccb0991b20828b9a104154c599071fc6985994523c0c247897a224a49698e33a4ed210cb22246c4b8851822b4548752422f57514f1b2419c64386889907910e51cc48ad15226c2cc6b13b364c38599562662d83388618e8d816d0f20c4a4bb0c71764cd6312e6586892a54c838558a88a0854a523ecac95123c68a7a0b6978638d121a26e5995924625c2826c9561523d8ba8d220c508fe196364888a729e3c86892a7189992926e4342ed231662b4a988b20e364e929527))))))
(br 94
(br 107
(br 99
(k 8 27 0x42443c939091a629c208ab1429e887a9621e9397f21e3045095708213c5395d21245d3d26e212284d32862ad1b09141c49d330a70b514a4cc6991e1c46c883a962ac6b14b5bc21c9f16f2be5249a9411d643d110850eb28e4f5270b643c9b94b12e11e43c4f9260cb294949071b2444ab0c1196538364a516a214438712ec4b49e9072852f1232962ecc991b21e49ca988b1a68f829c3fa7a294c39190fa14d2ed2f25a33e9a8c11b248c1fcb7a661332248512310a4d4879f61125a8658c11a616c4992f12e27c224751562d52948432c7d93316a244224c12222228c8c98349162949925e0d32249e92e1a6222529d611225c9317606914a24d892842324a4cb2ac264d9067d7d534b59232a651c8f93742513)
(br 85
(k 8 26 0xcb48d23504cb58c919d2534a889ea660bab782ea2e10a4cd1917644c48d291231d63d89e57c2267593e21212e9789f48425e2d48b89e16a9094b12e22caf94a12946d5d0baa9634c3693311a284a68a91162ec48a6a1764983a44f25e8885745488b46c899210b50ce9a8a122213e6c8889629382951b14e2c4458a115232d2d07d05e282458b52662ed0702e88d424418428d24443689119613e698448b11422ec8895349c4245a8f614227d070fc2468d8bb1a6484998492c22846c95125a23645d4d1161ac46ca592127a2c497a8e5b424422c8914221c6c86b294236529d21b288849c915744443e83194a4b806b2443e88714e26d7d0ea364458c5174a88a10488a91d22ea8e5750919f24c8f)
(br 71
(k 9 27 0x8b08ba6624c16cb113d40c9b0a71ec21c8308b27c0b64d8d913c24c52a0e3ec504971031265d84984f50c06925c3a9332324d92d09b16c5385291657c438fb51c69819d5f25224c878972363ec418d328646451c8725a658439071d2b784184b94a13e969292de4cc40d7f0b6232498fb1a63588189984da4e52a6e26658c5da5e1d225d1331aa091b2d22aa948948fa132c084cd2943c5f50318124c1ac488994244a521232364154aaa922863028d98f2f64bc9084f92630255c7d9632d2a98d908940ca496f6244a452b3a27a212a09a92923642a9812324dd8504f490b123a57d33aa3840d3d0fa5f43aae21d24859512f2364a4458a0a4e154d489130244c83a5a1270921d4589374f442448afa1a6448c50e221c6c8a0b12654b88bea42126979135d42a4978a512e2c42ed531a627c45899a0e2aea08839222869b90316b17f32d2d10908345c818d346d4d12d24e22626c630d920c26d4b14b54c4f89313d29641cd312f0ea43893a062362c69789343c294899d214740c939134dd6517421e4c84c8ba44c908318a61365d82783f4a4bd89e95d2d653487a0607726c870bb162664c08a51292322a94b1031eccf85289e24453d372d426d5f07f0b513c5489110a1f4a58bb20ea98b2a122a67d8529062366983190324c32c9f25e918a09332c250c9b9232d230424e21d6d524d498125a162948510b20fa2c4990872444b45394326653c9494a12e29e5da5e25a4cc9b9232525f4b694f2925051912953511)
(k 9 27 0x25d271272ec2991907b4b44c90f0e93ac999231192224d893a920ca698749092cc7d84b8cb1d254d0f26618c598258fe44c3a49f0e90e432d231f44d4588539d22a89e92d60443c9092d30232c99a9a1324982087d1826f51114a1660faae8bb09929c498a788229457434a1e0e91c4551521ac5704b9321967d8a71264cc698b52222a43f0748fa1d2538b507f0fa2d49f1524f4528551572c42d09712149c99a129484a4651d2252b28cb2da5543a52108912e53c749211422cca38932da24452a9a4448c9750ee8f85d89f136524698b32464282ccc116a2945089f152296b18d91222143ac84a2651c18c9a92e48c3ba5e0eb4a413ccb132364ae95110a304a384fa5a0fe0e9155294cc2ec3da5e1515f49e89325c4a5531334443a50321ea19071652aa15221e2a4a505a574938bb26e5ad3d1494440fe2bace1ac1812947f10a908879620a522d4b0a124e29c65a0622220618c4dd1115cb78eb0a61dc4443308e2ca14a4f4328ba0fc88887152424489061363d86b052a1e11c508a732c184294a90d64846c8691222842d162278d302d53d1749708b17f1fc6986b0651ec6594b51c1d2458b106610cc78771a62424b8bb47c2948f96626e9789e858a1e5d4b38879d248429c4713717d3a4838770e21ec9088511a0fc5096b2eca587494b47c9782e8a72cc444a39962226989213d24252c42a9e1dc5482a45889e10c3f8ca2d403497625a9e18c5a8a92842ec3f90610e758d31661662147b0b34bc488a548d1b))))
(br 117
(k 8 23 0x25a25253859a361dc185210fe4dc22d4d2467194b2cc998ab1764f4a78b10ab11138d6d24256c898ca9d21a448a4e1664b871a5e5049093324e1849e8a51262d41fca72822a4b483fa3655897a2213c2ac52c9f27e44c8d9c623621c89a6e24e4845388b09e4ba0e1660ca9ba3e13d46c5582d0922cc7192910e4fc38d0f34c34d091351092922128f92d4bc2248f92f624538568d620e9e8528992262b48f8a749c03f4dd3d2aa57c969411324bc8fa362664bca58a55a41124588525e1c45350923e9085092d14e44d1112f13247c628ab29a27c88a5206b29c2147f14b27c2792f22624e5a8b28b22e2664990a744429d29304c7)
(br 137
(k 9 25 0x27e465072422b4b59a626ca994d1324bc7d85aa5229e93b2627cab32c418770ab2c26987f2d627e49824cbb23ca98b0a6e8b883ac609f32c8faae1965182aaa22424dc8ba9608f0b52ad071f626d2d054a522246c899232444a988b26e4b42251f2a252c3f94a08b16a5aca791713225a5493f41c949c62524646c8e94cc1574bc9d93327e52cb587f2da22cae9470cb2ed172863a4519232a64dca88fb42411922c3ea425549192d2ba3ecb8937222182948319291569989a9423124a441c4452723c5193225a4cc5585725648cb29431f645ca3935107484d908f17f2b5091270996246052922213552cab97124654cb788b28e4a51912745c4a50909aa4e4b8449c611245c9992d16a55521189242424a11331425d93e25a1768c8d90a15c42954d222232624349320fe3ec5702e91238c8c93e0cb535091091b22329a8820fb22e264849964dc608b5222364874fc4a44c9232e24244fd191c616a96937146212559334bc4a4664fb0ee364c29091a624488a3e638b3)
(br 113
(k 6 23 0x14131c5bd230a14dc9f8b513611e5054b15220c31cd330e53c2fa5493522211ea49563ec34d1716625232ca795d26a44469a1e08722421c9909918421d110aa28451ca929c41c4d90f2c420e4393d1494a52149c4f8a3)
(k 9 36 0x2ec6325654c5581ac4bd631425044bc992ba4cc2a99650c25c9b28e11b27a449750b21849785112f6244a4712822b421c9796115a46c528a712e22c9925654d2709944421cc1109364a598e2ba51861c5095508cae87711e51c3193d2429198e6042984c92625c419430c71ac49c551523a4518fe1271273529195d2820ba4c84b26a0c2a391932c3ec530aea12959530cb50c388d918222ca58d2196264b310953c24c59884858cae9210d649d09146444aa92d28e4d4a198e1c4608519523a4cb2a61265449095525a4d44195329ca5a3e29a28c14663927074a4e9483f0a760ca3893ade212b6849ca54bc424411094843a4550c710a3488d84b12628e4d8fe21228c9f09b0a32943e9552ba0d2479472224d49732c23cb32a621ca5a1e04f84f94a879272c23045d8a30ee4fca382eca721c21c65156659534ec08712748c8fa5e6592b0b61ac49884a6650ca788311609e518438632aa4d44191125c43cb3048ca08992c2554a898949c498a31526588329e2cd3d0a32565749f9910ee464c186b126444a78b313e4d95329615c9d92223e21248cc74dc5881a49389110e122a78b5b064ec5584994e10e49caa98e6594726a11f21e4bc5582d13e2448c84991e1266399652c4ed332aa4d425e99a4e52850c9989f2aa51ccb0d624e748ab26e52c5893658ca9a2e0c721e93814265a4e4387f13d53c21e5193d53449d4b12748412e4850922e8f858490a4e43c5991f26e52c9f1612369d86389f444589a614a47c1c8a329612c4d89328e5748c92b26648ca88424b589f11b294ae99656c918b0a6a4aca891f25a2c488a4e14e599532764dc87a060ae3122826384389a89b106489112a622269a92292908638d32ec11e488872a431c4b8a72c62ec888994bc484699b218e364a50872c474a4e53507)))))
(br 88
(br 107
(k 8 23 0x2f9521762223c8632d48f26a4f46983189a96a27d070b522427c0ca8896a94868d1b20eb485a50745c4a44485da2ec484454912626c524c512e136948411221a4b48f62225382444f8d31562225a89709f5144b5810ab4d44b4792e2126948558eb4bcc513a6249915f1451b113aa08a112360494824a225a89492645c254a70ab2644d49111a534349d214e2ec274991564bcb31172945e40b6538890fe274839411eccd08f0ee7d85749b24ea789f13ea4a4e24e3358516625c5d92f4443ed4b11143c9084f94f19a25c8791724c46c5da761262ed1f01792626d4502d892448a7886892266a687519a50c9d98523e2248796922e81843c9b09b434488fb17624c5b48891e9682e93b25a12e3aa7a758790aa1b49b8450b61fc40c3f92d21e4d826d112964bca78551225c4a716a29a9e853a420cea28534eb4ec48ca691147c444971762d68b8be9f6328949952da0caa7a6a41cc1)
(k 9 41 0xd10e317550c8687b2be1d6598a129c388839d250414e434e311648c968691422cc9926604991129d0f2660fca302ad27266514a191b0e353ca740c49cfb13b2062b4878992524d493a2e14e3b850c334b3304869551421ec298711321ac2a4d11d22745196b28212e8392b07b292534389411323b9330cd3ed2f0eb10e344508772d428c284eb44c2cc9695d29e0dc2293f38c539411162d49185b152254349d626c9b9452264cc4b8ab22e22e818910cd49c2acc10a7284868e91f64f8818b30b62844b8fe1a23351f04f0559a24f9212b21dc3488b2665146691723640cbb0839d620e284e911b222438ab07b24c2f85381aa0e688cd1111d25185391b2b43447da9a09e3347f0cd13e24c3d87f0eb5347489147c49c4fa2e23e43c7d8d21271274449f44c41c8b90323619c4c8e91564b8968e92224ec8f976698888ad28247c44907266114388fb10f2224348b85b24e46c1e8950fe40c7d8ad344338691763a4a50910d121c182889030d128c445072be25a459412661265a83f09a16c222839562a4154bb107514508690d147c9b83c8551762e9233ac2525994a12d2ad131f625c8b91e11b34c488690a78ca438328ab2224ec12e55a7e27d0725e45ca18558cd4ac27c4b95727624c4192b14647d1316622e8682449f40c194fb13623cc5))
(br 107
(k 8 22 0x5f226888444bb3a4132279211d24442d8c732c0be88888a2646c74a8e0c642822d2d41c4a44a5111d24242151b26a2ec8d0951232744384899a10a548948cd25c8492113552c4245480324220c4492922c274eb1112d4484e90cb0a1334b327c2643a4a92463ac9e86d10a22ca592105d2542643b848a225a8918c5234265171451228383488891a5d89193724e424a292127a264a123c4449494f27a25c9093519a11e658b318e4988d96a4cd4f28e44444937132534af82f1161ac4b8bb0f641c63825cc71763a4998931061aca591b17c534b326a529d33165d91312e0f6528430fb18c3a8a690a2264c89a93a226a3899821cd91523399f0d651cb189929625c9309948c488448992d41d25d9291526689f05289e5984b9960d60bc8391306729a9984b8c64445053714d312268889421f4295692922ec4cc3f05327c2252913729c6248c89ea9252c5d9292d44a50931d2f)
(br 131
(k 9 29 0x22c539221dd1111314e4f91716a222689490c1224628a91d224e3344994d11645c9715908991227c8c8ea524908fa0a131c628b50cd3049b2ee136113314c711625c48c49cc71523e83e9a646c9913519657ca388312626a8c9531a6a2831c912f234c62a821461134b465927142254564cd03fa26998931466382f9523a4a50ac92f116534968e94448b88324228ca589328a5045291b21c29c9a893a263149b94112a22c518972964848d8991331a6a28998974bc74a9e14229a2944b96110a304518491524cc449451234d4444990875048d9962b444ce908732e26d4923426444d350ee51c4994d28224e658b522e48c32d2125a26a2d4a50874bc4f9c61354fc8894125a4cc10e6594622ca59271a29d86985498a478c4863a225049d9491822a47497610e4fc6693312a13297897a261129e98b09f09f2652d0cd5e425c9d94a28247823ca52b4a38e90a546c2654d0a52845352113b28246831c43aca2644a97b06228c0985d06090e31c2e87e1324f86891e14ea38970a72b46988c8d12d44cce9444eb)
(k 9 31 0x1211674a49714e4cc81869a6a6588b1130a728e5349088d32c284cd1366287f1352d41965a47493725240d3f1293344f88b2964ccc1103053a9e4ec5a9a68d825ccb28e2b46091e2d238a2269a92926e3443fa7e484419532c64cc40d1b29622ca50689030eb0b2609090e32644452b0b3234a706094e4845a8eb4d44f8c51b2111122264a7909112539a65040d34f55f21a44c948b3a3614288843a5a12929c8499a23638d410a54849785392f08727c9f8a52c64ac869512924b45f51114f46d030b194f28e4f4a293357c7f32c91a4e0c99964b8a512f0b332c688c530614c4186719344c91a4e24e478431164cc518e93ec23c3d8a32063a47589f22246cbb028c5395f13f1fd110f66983086d1270612747516a2843e88910a13e44c9912f28ccb242116a283ed134a44f45f53521a26a9696524625a49897a8a10ea6893a2252cc112727a45c48c8c9414fca295b1f61ac4a9210cb24e5248c86b25a2549087b2824dc6915a57ca593611132c4a95b46c0934bc990ce28c56d1b26e51c32cd309916656a120c257c919290d251c958a71d43b8970c6122448899260874bc889810860f49091712e3d85b1361f412e9f93a658a68ad28445858c4f2142449391115a46c25c5f10a1f45089b0f622ca589526427e4445f25e46c671464dc1ec7f2942fa5351125e4349e94b242514b08359261dc8d87d18a254514ad0a542432d2d2ca14a509373341fc22259d7f4fc919471124dc4851b0ad23652935049c96afe03c2ba264c8304165115fd6f07f08546c4f06727c2649991b0852cc888d118214b5249313e9784d8f60b3444a73acc7))))))))
(br 103
(br 139
(br 113
(br 102
(k 7 30 0x10a5685923226c9787f2258b0f2564a087d12a2ea4884994e122d08569521523b898a762ac5085709781595a5295912617415d29232478588da20624269a0e0a12b49498e1624a4c31072363a823c4b9622b44a49b2e229c978ab1261f44a8850fe2b20f29892241c284c70ad40c175150d32fc8ca2229a23c558a110a41c8d)
(br 97
(k 8 28 0x15910f264b491911e1629c8671a244c8aa22222558931122343b823c8b29a4549097a0f22fc9711a4a4308892944593915b5641794d0d626c898d10da19c9099621e50c9c88b27c4f44d9532862549b92117a4e43d94e09913525c9c9962242191326e19c4a8b12c6484b51391221dc5a85a97a3f8a18a721e27c49a5e0591e44487722260c3f8a68ba1625e90f26e28a4e4950fa16290894a62434978948892fc4684dca529d1b05e911264245091622249493926a5685284bc9550c8993d0ce484264b508f29c2d5310951ec11e9393124256852893434c7)
(br 82
(k 9 28 0x691632c419950cb090729a9e88196254854897b526644190711a44491ada0b712e43c58da92a48d88193f28ac590d2225f8a18b71644f4a09321994c5351750b751451535222ac88d8b12225644587f2462649b1310b3962b492f0389524d48897e2ae2c83c89922caca9e09943c891450bf1526591116222c8da5214140c9193713750cbd9591654fc9aa7212923cb3a322324dc5b92a27e1352b44ca062d28da761414f49a95925215c4c92308253c2e89523228a8798e0b52ac26cc712f56c9593b0860b66588c8c713c4b80fd3f58440cb388d10a2a4b1a0e13688a261412d446445996234505070c72dc568972368482656544c991e49d93122248da512a2fc10a2da5e2344a4b11612242c23c96a2444e4ab9232a42649caea094a7a2da121096950f0791471a555c5b13d5d455d3b3a24fd1911b2764d4889612262558f161272a18be8b2a5ea988d8cb25e232889392865b49aa8225246d45084842b32514818a14f432c5088d1e4a993b0b160c32d191610cb4248c87f26ab391105891e59ca993b4e426c65a261624a92f12b15325c3195b28a4ec4197e3889589a939222558b110626c458c712a2fa898c5b2243c84ac608998e2c53916a1623c82d9960c40b64c8d12c223cba8a126263cc699921e4286592223423c16c7f4bc15c2ac6911a8494356527)
(k 9 34 0x8d2448193544c698c727e1048795711629c8a897a7a12cbd15a46c1ad4116243448d4329a12214d2265e84109617c9a8b12e254939092988488bd154282196988b5a5e162ac8930ad31c912723485aa52139464c79230d24dc468b12d25349e96f28a58c69a0e1222c44c4ad14e1648c9294442c429d1111a4348a9712724d4948a91e42c45492a48415a88943282234449290fa23c4988527e15243c368910fa22c44850d3d2ea24d1b2f44e43d9320bd4c48888d8a913258a9e222ac91918f18e1d43c88d2825642f4b115d4448ca4e1572b52109908b2f4909962361e4888c74544a45496b2324e43f8d311612cc095918ea28918cb2368683f86997a8384c54529c2265892a162559361560ad28a27ccb4a48193b2a65943e92128e29cac8b52822350904c423c5d2ba2b4cc8852c224d652b215a88858a7a454a2919212488892721529490d26a5f849ca094512e34c3e95918e4c8aca224c42548d17e4bc588b526a2f4b7))))
(br 129
(k 9 31 0xb12fa4f441d412b20b65049f94b1321f483a72244978a519a53c9f849a82b284cae25a42f4a9ab22b224da5141234b1893aba1523154d16220e918618911272946695a2c230d1512f47c48d3112723215a5488d0a11c46285b17611641cb10bb0a55b4a1ac614a5fa8a478ac92720e44ce88ad26250c2a54d4d411e5295915e58c8a8bf28226a564a2820a625a42ec5fa820b63a82f4bc1634bd1319a588a981c9323d84d4699191521ec5d8af44c5f94158418a5f90a0ad2124e51315231498885246a685889914a464c784cac22fca715928a27aa684b8938c3244a28b54d41ad410a91475048f1652824f4ae94b28e455670548af142a795918a51c535414c43145085e29a918528c514b62c57a32658978a112a54c5f98f2761454bc89ace23c2a4c515906b5050915348c514b1145335072ac50497858c62a261b2244c314a2bc16d0712a334244669692c40da319961162146597e1394649a9310bcab08a24e38a2207f23c53d6305e02591e9189350427249d3d1ac454938fa27a50854858a82625310d717e2c4618cd262d283f93131449c9ca222c62966ba8612650d451652822466c88921211eba89908f196286a29522c68894a13235c4a8970d74445088d15a514588cd0bf2ec8482eccb2942ec630ad24e6184b8f614a50c83926388a0858ada2946954318644571083909186389a60b6a72548aba464ec50891a623344e4c50cd50c618d35351b)
(br 123
(k 9 25 0xa91564993511611e5d8b112b12b1d29885f2ce9189191b0c63e88caa614a2dc1362a53146c9a8b12fc24c919752323a4629590b11b54308f20c34446ca151412b294a149c46c589222e6464938a929648c5a8bf3642e69195b2de584a992b2f412610c918911d295a7624619729e224a39674e4938b12b64845d95652c2f87715a1ecaf12727612620c9b0ab48c990568935942149b15917c8c84997a1d458d932fe15a9c88f2965eca284c8dab28890f22444b8b55f41ec830628a93564d4579214e4a11190fc4e4b59454ec31c628ce1365f49d97613913948c2b49ca524d49893b08d2ed652a6514ac8a793f58c868b2a9a4854317d1390be4ac4186b252638a92f64c48c95d31a4845a89128a2ed811430f62f45a8bf21a6c8558c75cd1304e4a291523252c4c83308653c66a562ec9d9212acc19432ae1ec2f9274bc15e559291361c43d9450ae4d4478a588c96120c1c5450f60cc434af14b5aca3894a6a262ac8218ac94a9da861564643288f0a50dc5a852aea4d43692618f4d4388114ab2942d529097535131132f416a344428e914511e6c94a2265491b0ba94a498c614a2344acab0931568d855a6a11e5e9220692ac3a8633365344691517a07b44d2921a08d365392ae0d94e48a8b726a2f45ed2916168cab90f2329598311328e989772824bcad8b62ce50cb093f2b624c4191b2ae53c9793127664c2bd0f484cb)
(br 131
(k 9 31 0x669210af212575390cd2c4889350af2462d2136b194b23226ea1834956b282ac9b564a798e156b0831d4b27c4648f0ae29a9788d1629c863a421561874e49798e2fcad8a92f69a84654b2123da260ad4e45589c8fe214468b1282484a18d923ea9844c908b122253c979412a65589b35c12689a7613618e5594111a2c43b8d923e4ed4513708312310cc59672c22ad3926a14d14d58ca78b18b62fd3916d15e909350c720cb38888a124255a262122ac9a8c647c584d705596d26ab2919282a285b56328a49848c6515624d3b2ec4ec5da2a0bd15615e6c4b08bd2f6365134e42ad410ca4648880d2a596d1d2584ae9414e4a7845a3208a9e8572ee5ac3d98e47c31d2105595e9a826eb2a26a18848a0a6e8a85385e936a988983f9091a4d987b3365dcb391f12a51ca194f2a65849088d162454a0ac6132534908a92264d48fa8a057a72a691f112464a191527a1d42bc888652c4a299a2122f488935156489a613924219cd19730e2a59932f62e64195d30624c2b9151766585788f55c4ecb292b16548c908c5a8a276a185d8a5334334c504315658848c5da122fc589212f41411fc21909272919af336364338ab28e54c5f9452765a4a59731961ac3d88b35c0775946c9091d25285b96214a658c617a18b2f46293617ca7895109514428d90fa3a4a18b134d1b)
(br 107
(k 9 35 0x13944c1232648c95e53ca09474fcae85ad1352c9485d22a4843883f11e22693937096514a9826c5e8a52442486d2425a4a293b1b23345f8a716a8d8484af2824bc5887928a23c3f9530665b85897350c46c284a916e334a986323e3645a8a727620c5789f25e44c430b486723251caf2961069d8cd16a27c5e8bf14e23c3898316e54c3f8d61130af3a46c8bf19a2d4ab0394ec2185d30612c478b70fe50ca98f60af44c9095325e50ca28e911e49850c8da724d44e4b70953642945090a42446d2923212a214a912624650c4191e2362fc8cb160854446d08f1564497606c8bb18c2f4628b726d1b1264583b8bd18a1ec5ba1e27252c1fd1b07f1ec4ec2ad270a550c4f91628649d350ab0fe9191f1261b217e88a1e1229789b88b16c4444d97611b1fc888bf11b1b43c9231222423096f06119c2c47722a16a24e45a961565d92f1264783f9111112ed1330ca69431321c43d94111a1ac878c50da14a3c8912d64d54b16e0bd52c8311b11c52c3314b2862d4888610f25acd199328e314538b74a45488508f21e318a58418ca4ed73062a361b45a8b748c2969488f16c19c1dd231069f8888a914a5d87495e2369784794525e48c93035a4e2465789925e24c6195625e46d0d01302b13552c9489fa9a1c484846a1a579432ba30c5d8a194b0ee47847a42122a289344ccb)
(k 9 27 0x26c50c4dc20d1f1941ad392b44ec3b13715c50c50cad4a42b41e45d24e564948948923d826a1dd392322443e9324a4ab0638d92d23353921413e50d3924249c9f9a732652c9d8bb17e18c5582b0be9183e85595a214ac88337615c0992b4a195e948c70e23381364ca5231c0d24d87d1621ec938772965086512e3644d4911434fc4a561031d6b13e9c85f2525d46194b0ad1ec5f9872e2464b09354dd1105792912e2446196123e17454a9a12e9a8b124e4fc0e4c69752ca4842c45d26a9b8990af31c52d113a410a88888a9a594a197125248c26d3f2125150d12f26259c0e2638b193253465c8315949c2b93d242a1897ade136918264c5136948888ad232ab856aa614e1ec4fa762462b4bf0ad51419c3d83189485b8c698898986186848a713d27e5f945099252294549264d826cc34dc3153b46c534ac92928a25297a1a4f44d92f27e9487511a51c4fca3a622628889e8ae294c19152324d45649393130c2953b13150c11b294990a52d4508499521242d8acb06a285b85497e14a12e61a5e24e74a1a13529a3291126249c5292231650c748632bc11a8d8851b22bc5a88d94a9099618e08b61cd9a62584b79530934ec0ca9d8bf27e1acb198b24231ca191b0c329c9aa6e15950c4589316e2fc419351d23f863a3259c938939314a431d2313114d4dc8491b24e31c2b22a53115e5a4692a64eca1a561624ec8c91b2542dc4989d95aa285884a9d2869a68788f))))))
(br 136
(br 113
(br 104
(k 8 29 0x127156248c3254acaca25c1f55d1365d48a8b321a5342e83e8c25249a9290521641e56d08b15a0ea598a32760da44caf0af12f0f46191b21e25c7d0af2dc48c40d132364ec1054d16ec083e8af18646c5987918e22c1583fa062493209216615e5b9322b485038a4e0e23e8b709b53c2bd3b13b28c31d130b20e49496929213649d590990992bc850c64641913915e4b49a88521a1643a9292da2a844c2bc7d0fe2dc665952642785d1351e44b8751142da939590c653c8392f2064d4439130722dc9d81b4710410ea4c95925a5785b92e26a9496220628218416d3918e9389f12f4644bcc306b22c23c0f4992364347f07f25416e464af28c4344d52912f2648ca762c4a5)
(k 9 30 0x15e186528508c30ca1b43f8ab0a51a4cb0a1254598bf09219c3d84396e44c0f2504a885d22a489391c4ae8488579862943a8b708a0e49c8a70ca1c4bd05395e2983f92f13e14227c752f21c4288792320b2a084588a2ac44c690ba2864a8c314a3e843c50d412cc4b88797e31cae8450a22945751907e01b5a4712721242986394617ea79070630922ac619391361eca70692bccd05b89f0a21742487b136538bd1164280ba05a694692c626c30c39524b48a50c34b49129a29c9c93b0e253cae8d32265445b93517a1142995a4a42d61751c5272bc2941d9861861fd2f0ad31c1ad4309ca261ec9b089942ac83e89395a3c830c710fe5648697b18e23d410915745649f0659422948688f2b220ca189b53c2445787d0e415e3f95629c17749d4b25e214ac9660c749c8d96eb388f20e46cba91307214a3892f2061ec4f8359421a4538ab1661f48683096e5748a88525416c5b8912060e53b0af2061568990f13e5185782b4af44c3d9411666983591311349c1fd350b210e598899420d6a185789f0fe5189ca7627649cd311b25e5b97a0951650dc3386112e5d4439865ac8390308a29c558b716614eae87b14624e978baa3627c9da324c86990708f18c4b91b1294c4878a515d13119a9190f1564d93b25e27289825ccd0992ca4d8670720c43184c8da0da6991314a0f623c2a92d12e0e4910a52bd2711b14d0ba29a5793b14a3342d98725aab8458cd1b422c6712e44c55d0308b43c4c444c9934c9788a0ce1c44c93b09921ca68a307244c4dcd314c1c448c4c9360e49d92f22634c57a1a15e2953509112e2544383c91e1a69d90d1462bc2bd3514a2369489c93226ca71270c608718c38a1e2caba887a9a16cb684dc93936918a08da0e41e45510f2369685ec8b2ce5349d92b26e0e43192f2d29c836a1a1228983895e4d4c30af2dcb1))
(br 129
(k 9 34 0x1a625e57462cd31b218c910c34546885a82451325e23cc093229c4594f276122988590fa15e688839421225885252725e52c9f8612262bc6903e8b109218451b16284cd0cd26a8a89798b12f49c5f88b0d323c2c93107f2cc3489516218cc30b112f28e618a131489a6a3648c95929622c689412924e49184891e25e23cc310618a3b89391929c34d3b089922668b3a2a0325786689912719a3ea0e11e1625256b1a244cb35f452c9a8c30fe264b38b3142528248d3142464988a51b23442f2ac2286989921c4ac578d31864d4a38d71a250c98a9a15423c628d729e43c978a312a18c1c8cd2d25b42a8850f21243e8d14b42cc5e8c5176124518cd0f2454a68d11c458ca686b92727ea48a71274acbb87b2724ec52943093a9234c52a6216a4e49d94b29aaf89393144c6289388c9ae4ac9898b18a6184c45e49149c6c89919652ca691314d51c5254317911e4e55f1792828c8668b10b11225f8a729630c89b16226162918bf272534b99ae2ae2c42ad690b14e45a8cd23262aca2262968c9430552724644ca4e232d488c8b562435c5fad21626998d4b417625c55a4e294d792b2c64c466913166978668d71864bcc48d90c657c438d31a28aa362722262acaf8fe48ca494125a4c4b68a70af16a318284af1a40b2509762fc264418b32262fc478390d2588a1a7617e0d2578aa16a4c4d7075132a889c8d72626c858838851aa24c8bf0aa344b69861322bc9f869147544189810c21b49687108b1462fc1d4b54e44289594255cb498a0a51e4628c3146504a888507b162a4859334334388d934d0d)
(br 131
(k 8 27 0x4dd374dd6515d50c19d6b2ce51c4b4a344cab8b52c653d2d24e28c6895d2faa589ba92232a08bda5e47c282b2a561a647d4d11311e528ad9190fe55c52a6a12215ccf91621cc2823cbb1a4589410a613c319675bc2eca529a20c4e4a325652d2312725e5784dcd345444cd712632c0192d4d8a5a294b688b17609159c5d87f2561222d8a50a618c41a4e24e2449699a084334a7ad20b64dcc598126a51ca88cb29e34d7b0b2a462948995d19a4ad8d14f1392f28994613944c9b97956412d52d1319a1782d8bb22622ca39ae25a34c6ba9a454ab16326cbd95d26a1565284d9221365184c9266243584f96a899771134bc2965aca194916e5cd6516a28cd314b1ec49d4114e24e458a69394ac2948997614aab85da2a2462843d92f22a44ccd31c2dc508b129a4d44889aa6e25aab8710a3454b1a762324dd0f)
(k 9 31 0x9f8a386394259c9d92914619c4b8870fa2c45995f2f618e136588d926a15e508358fa584b6834a32246ac88311e1b259af215d4e5870a693b4dcbd94313752c4b5670fa5b427d350c7564a895d2beb5932166c484885686c8ad2bc464bd1664c83ea6a132c3989162435270910bd1f51f12708f21c2648f9312522c44187f0ee4f8bb0ab4e41ec7d1b2284574a392946c2283ea1a31cb503b91b11ea385598e5c4bd92b25a19a4e49593503ba5a308bb0fe64c1329ca9a2568d99530e51caca6e2564b8b793754450c465672b62a2959470534d459d870832c41ecab49c26d0d30c1b22f49918a2c40ee4c9662ec4c49f92d1464e48d89793211e4f84788a1b25444fa1a4a4508488a32c4b51370bb5848f855a8e28c5893b11946c3b98609f30c518b49625f8b996327e2ed4d35c68891a6e28c8c9492c24acbe9351292fc8a95d25e9d8831a252c0692fcae94d0fa9d8b192f30225c4a89109bac66446515a2d693a5648c4ac5353b47c53425d294c4c31652e2584b48612ba2b4a687916a4c46899613232c5194a1864989193712d32cb08d10d626e698a126c14949cc3136a184d92715e4c4b32da618bd1661d4348b110a254488d314a544a693f25e56c4dd672763a4508698cb276988b2a865b48aab209130c3486184516e3c8492ba1842987d1d248c498a1166668284d304bc9150c3382e90e4d42b49b12622c4b89f14e48c174b51461b25295917a1226998617a74830d271a6534498e90a15649189b1272945193f26422c6c95913234c91b0e14326a6189b2524fcac8a50ea2145a9a2638a196735265c418931664fcad8a6a46276ae9851232fc3b84dd3b1d2b09ae1462fc668b709b14e588ae96634c14eb2ada3648c858a522ca658aea760f64c835c995dc2c44ca9a286528a18c519a67cc19712322966c9861866883653125a5248c93b2d43444c5494bd1b43ca094f))))
(br 145
(br 113
(k 9 26 0x13b1192bc879312b231c9093514211a504a5a1244c214cd17e17e458c30528932dcb509b0852dc578c32265e8618b526a0b546cbd224116528f20a516e424a911b344558af2263344fa5208517a4244d95d1864c4a488d46c9112f15e49c0ee9796b27226c47a2648430c2a5391e4a08154a5242438294b546c2a44897e22650c9c8790d143c5a86d2ea48450a8e2120b6528b52dc174468c30fa214488b51fc15222d2708b51c3388793e116908b714221c21c852765e99616aa492d11221c8f1225349c8830da4843b9590c34bc9d8d126e4fc6990f2262bcb10548b10e22dd4f2a2564255392f608ab788d0fe34cae90f23612f029504a52a61a45e8688a10fc8d85eaba087295790a5116a185b8bd0ba468459621962ac670bd21527054a6a21e6583897a15ca985590a14aa685791a1a458a262362f40a4b10aa51cae88d29a4781c4b12ea5448c8a92721846395d14a6686388716a5ec2d5190f2524b695d24284a0e24c5e8fe17a618ab06a21c2345e8ab13e5989491e2125b830a7217a418c70a21b44a861896a522a4489121129a84490926226c4688308a2dc4397929e504a510a1e42a4478b33441a43396206927e46939292684a116a5689e94f20e294868c70fe5742e87911643c8d8ac81ea1e6182f483a7a20eac90f11a15e32d2f13d52c2bd75043a0e2bd351434fc2f432c874544e430c52aca8d85651905d46d2912927224404d072c422c8d9152724a8c3858a362dca18b3a5e1664a8b51195ec55843a7632d41151435270c316e15a12751caf15230c870872cc27243937454c58a0a36435090a795d2f4588c309b2bc1d824d394ac2bcab12215e4acb514d43c4ac5593f4bc2ce8785e8fe1e4568a112621c5a9960b632d3b0a92f626c9d8c725249d0d44c99)
(br 123
(k 9 38 0x1270bb5949a8d91462ac21c6b82a52946c284b712a31426d590ea3655d1352445694d25e2062ac8d9620b141caf2929393f11a4bc8796f2a258c8a91927a1944f8ad16e54c244ab29a1662ca9397a4d42acaf0b60d746c879374a42c48309ba0e4e55912605ea4e8d8ab15e8192b0ab0af41c9b9432529d8818b328c9903f86d2ae5443a9590a61848a9492724656b25243c23c8d33446c2ec46c9128e2b6ab87f0b636446d3b35c9f89d9074dc0fa3a4a933441ca38b32ae2dc9f8589564549b09b8bf18a2dd3b22c4ed6f0589562cc429431b22062145e8b317e4b4e193b14a22c6c96b2de51ca99430b157426d9f46c41d2f0ab20c54cb712f5ec2cce90b12ed270529562ec518d92ae3a466ab209b264ab92f28628c818b313735c668712bc03fb1a8db6267c9c97b1464ed2950409b5043a8b70a62fca48930c23a426cd9276162668a112235c2c52d16f4f51b2561428793515a485310a09ae314a192f2f24645452713d282c48464bd5745745e8a35242649d8bb2a2604628ab4b42acba98930220cb124213d0b3264d708f50cc09752925757112727650c2aa6a15657851a5212741cb70ab56416423ca91b24ac3c9294c44d4ad2d41164a4cd15a3144c93516a638838c50518b6165574bc846a0e4d86295226ac48a5096ad65784d96225a4d4e90a118a28c3f055aba418338aca72598b295d17a6ac8c92d1464ecbd90f0ac5ac5989a98e6c85781f97a28e54a521d220ebd8a327ea193217a1d85197615620e518c711e5d41996a08f09b31ca99370ca4c9430764ec264ab10668c2524daba28c5d8b12b51305184c8b331c94a262b4469410518b6a984c92622632863a0e22c4ecbb13949c2ccb70a355c41c8f25e40c49c4d9432ba56cc597146cd1)
(br 131
(br 99
(k 8 29 0x15d04f857a4e9aa26254ba97913e5287d2ba5ccc796f26e49c579a12be58c34a7255c9784e49793252cab848a32605591595244d50f23613e4b52112f02946916e22c9791b2ce34c9926a28c74aca9e889889b122ec2949b15c15d44c74a7243c9e96b29e2d495957242524564d323624e4888b54c2642bc9b8ad17a574489432d62de5952d25e4f4a792144c5d91b5340a52545584f49d410534529422ca67cb997a57c5352f0695b4534af23e13eab8ab9a246d3912f5243654109b05b83a4bc3e8552844c8ab3a425eb284788b2f43ca4e48509047942224cd)
(k 9 30 0x11e26eb38e92f450a4e35c6685048f2ca2d50916518cb697662ca98752962ea264504b297b12a50c8f84aa324e48f06d52c23c9104c91e898cd34c2fc66a0643c3452115e1a622ca98d716e3345d8af4f424e5ea5a1272429b93d21e2bc0992d2942d45f8bb0b64184c8978cc9494dd091132943356313753ca09192da232a58d72424ec5789ca7a10e8190f25a5189e94730e5aca09391371543b91f2924ac5793b29643ca990310634c568d12e65885d8571469a81365ea122dc5a8371ae498cb0c495e424cc9372de29240c4593b2b2344a086d4e45a8a098949c4ddb50b55d4534b1189206654a795316a2c4a0a8e08a20607e9c81fa3254c2954716c26450af207e4694915a2c467c51d4b24e0fd410bdb165054d0a6a72464a0ade2729baca2a2534a095312229e81862a3214a5a89c94d2c4568594af51c3a4a6a9224e5ec748912a662cb79495657304ca9a16a22a5a132272668bf25a2d48985f9aeae8534cd212908cf863d135bc1425297607e35c658b72f628caf2b224e9d95312734c2bd0310318944d8b0e94849b85895a176114a793b26e4f481aba9a9561030e9524bc95749c3e8c528656c5e48c8265274e463c4132a2d4cc98104c8b122c658d312628c9108b18c21da30fab2851aba199504ae9032342ac772a616549c5285f8d22c4ca826ca58ad2723652729240c698bb286a084c9d224c3b9531465e881a9a17613940ca30bb4b4a191917e11e9e8528bb2d42dc5e8bf2062d55307f1462945d96214a54cab35c9085d5410a3264389b10ba1e45bce9302624bc82655b35a624229790d25f4a4a721412344e54b5349b921424294224b1272574485093351b))
(br 129
(k 8 28 0x15727e2fc1096249faae3344c8c52be34c23a9e19aa393b1868d90f13b59c29eb38bf26a56c9f90f62c0ce568bf116464bc95d1664f48f2ba3649f8244b15249d947131624afa362ca32c57065acab38a0a5a2be51ca4a7216232861a6a2824f410e5e5410fa654848c346c5e52d0b14d4990bd166ab896931272ad84bc9956527049ca515e9c94f12732c6690608e1bb11b21c55967316a79591064e48f26a535530658bf424ad8c52622c46196726a2bc7714f0c551cc593527e95897a3e1410b321c5f855ca528c0ba518910c62146692753c294bb14210e2a42a54b2f42d4264c32c41664ca9a16262a3616c9a9ae21e4fc09932c4f8932362ac5da122be61a5e2145186188e19cc585289918aa786595e4ec2c4cd0a917e224588659326b850899544698a49312a232c32d5949d0d)
(k 9 32 0x13123e21c8c93d2b22c49a8c35ecc595909b6142f54709936430d6728630ead8bda3e0ee9d9354e44ed4b08f1b24252112157c9683a87915a9385bc9b4fc4e4478cb9472ce4643895b29619ca188f23e4b4b893126a638fa25a4549098727e59c9d87729649c5888726ea7816b57499159424d38674e52b0598ab146364468bf19a2ba5ea7223ca78ad21419d0d1272ec30c9d92d09959c4388aa8e14f4d47d24e14d30d093a432c534e912730c4289393250c9d813ca992928ca1a961564dc3fad61325ac4f95e6b86193f1622f6b5a5e0d327eb28870e250c978559464dc2ad2913519624c651761464bcbd0bb54c28d590ab4ac868c71392b4b51a20a92260f26b84594a658ac962132294e90b71d235c528cd5341944d8871324fca38894242a444c991623a4424872b49e89e8a52d4534968848b99162b45a86295d2f45295f4c44846b96e292c5884a7e212a38a4a7615d35d3d13134d1b0d725e59c4185b116166749591a62dc938a6a12a9855d3b0ca44c4a92f34424e46c9a93b28e5b48a99611ca893d10e0ca32c8d84f2965c54d30e254236279ae4bc4d55330c27e6b845a7629468a861135ac21257452a264c54d15e2cc3e9351a22dc1dc59a5e2268f8b50ad2566184c91615a28c61851a6213259845a6a4bc5b91f19aa185e9091664bc4ca366383b8b58508a91a44d96e58c3a4429ae51cb38aca4e44c1dc610ac96e3e8a18b72ca638891132bc6684c98a2fc2646c986189564d116a0a14c49d9131ae34c978af13130c264b51a23a46696217e2dc989891672a459c93ad648466913186664698891d294a1a87941)))))
(br 148
(br 123
(k 9 24 0x20c4b89594343435ca30a94c44c85c4d10a92ecb595e0cb1ae50d2f5044acb312b2fc49d87095921294cb8d724e5589594154c9a850ccb57c21a95a6e21c14a514cb4642562a4cb16e3a4a684da624dca9a1e16b2b243c5294732c978c71563a4428aea6211e499370834eca993952c1d22b446a5643ccd02f5275aca68d12869394511a1e44b87f21e1164d94a24e57d470a558c2f42652d0e418c59822d4324e58ca517e2b44b89b156574cb052a8625825ca18bb2945f8a92dc196a1a761ae14a1522b89b32ca3087214294a988b24c23cc71433163a52b045b0214a9599932a634a29272ba5245a8b115a9885144695d3a426cb116e1248787d15231c5699a8d88789f18e2cc17a4c95e20c5f8369760fa558464bd13651832c992d42d42e8a90d23d85949923418e5a8a32723a4154bd11a4c4150cb16a2145988318e1962f44d8831452cc639320332f48f11a28c4f94a16628c4d96233421c578a516a26a50caf9270e20ed4f0aa234548cd2622c4ad0cb0ae13e4eca30f611a5688509215a638968af2c421c6534513)
(br 113
(k 8 22 0xa351c32c9c95b28aa58b38fe29653cc730e2729389c9794dc31cb489399628d2f12f4642bc5e8b534c1524fc689474f4a18cd1624849d866aba30c1a6a3a2614a2e2be9a12ba5ac638a1aae5342a49da8ea58a49131869684fd3d24234c668c32264ed4509928a8c8958b728a44c8ca5e1312f4be95b0da684b18c28a2aca50458a7a4ecae863a8e132ab852a5a28e514b1a9293a3644cad16a5ec69852a6a20c3e88d97a334a482351b28c59c4c87d21a4488da5a2323c89890a28a2949e9592f226430d131135849f91b15b2ae574b58aea564fcac94542444d1932c5e454aa60972c246ca510a21cd112d02a2bc21c4b2c416a5493113230cac94b29a5152f12125e196a599b10a5645158f2ba4d48995349d0f)
(br 135
(k 9 24 0x4389b146564988c521a3346b9871e45988b14635c9893b0920b7574569a6136538cd14a74854cd313684824aae15d34c47ca7152424ab8ae1322d64d9091523e8958518b18b32de4fc579572fa54a1249c5ba5e0b33a4498c514e19c519572764643e88b26a4bd4b13b1322a49890922635c669570fabc82cd2f0bd2a4588ad10652c4596a2320a94bcb312e22c4188524e524a591f34424c26431d2719a314248ad28e9789a9a612c4bcb10ae6185a85a8c30d7124578a728e4c8ae9d22125b85e8c62966884594a16e2948495221a2b45b8bd2120d7194989523a44d8850fe294930b51163145e91f15c35c9d8a50aa534ac92f26218a848af1d21fc4d91928c2941a42650d14a8489d90915c468598b511928cc30a32bc74a5627653447c84849c995ac688a52624f93d31e25e318688b518a1c43c93b24e14a448ce0c66b857d672f24f4c992731e278b3afe2cc132a6a563022d46884da1256452ac22ba294e944ccb04d98a44c19cb30872dc2a53109b2c42cc264b735c2cc11c9316e348898a32be17a2cc628d115a84aa618a2c4c3147186698424a91623a4cd11309d916424688898d765c4494616e698538d32b664c9686928a35c4b11f2d42fa8499614a618ae0c49ae548a322657c54d471a6154258af8c516e1a444a121ae988699860d2668922261ae5e92f1964f4174b314e2fc4f4c30872242a42e8e258444c5195a14524c2a96a25e5b8d119a2951909b08992e658a316a2c451c4b14515cb09491094f424c5f87b162338aeaae1365384d88b53444d2d05d2326b8b58d74c435cb710933412c11a8f9261a4589863284c9092be1ec4584c95a30c5a85994a2dc988cd0a5224294d131d1b)
(k 8 25 0x30cad17e1521045d25a0a9265350a935c2a846a620ba3e85187910e1ecae8c31126588508483fa8a4c86ba8631c2a64c92b4e43684c8f253c988551361323e8af10a6282e99a1a615a5e9a63349d8b5a8a4349e8ab25a50c5d92f0fa2145d19630c6908d21a5342b45d0c54d4e90cb0891323345f8a927a5194a07129432c9c8849462a68d87b04ba8a9a8528be2bc990aa4c432c7d06b9323c8ad2d44e416c338bb12e1ec5d15a1327488f06946c978cd14a5882bc848638a32f4618b54e4af84c9d223d590e913219c4787f30e54c598bb25e498d1))))
(br 113
(k 9 35 0x26e4ecbb95328e68cca9871514f448851a5a14ab488d0a89328a88d96753c5a4a7ab252444d0d28252c539570295572965494d2925649a9512729888993530c18633a8a2364ecac92b4646682ad5315132c3387b3462fc5388f11b18c8c93b29252c5994149c5cc4c9a919a244ab9492d24aca88bf296454ac96b14e464a0a7e25646c2bd2731c909430a30b7ace454a095913549caf11e296a99492864ec5cc9693b58c49d450af25a908cd41c1a28a8b295218429d2716209930d4b1492b2a2838a620af2d44c94609917ec490a2328d8b98c316a2bcb49492b649c548d1a9646c17454a62214bd14917a29c42927152286c39692622cc50848962162688b52b444c514cb1191962bcc325a214a4854a625657105bca52ae22657a6a152a296929249ca58688b526aac8c39662b286ac253428c3d99a8789385a8389072b22351314f49cbd29a50419643a6a0911f49308729c1c4a794b2621dc26259d155ac958a695651c5390f24e17a0e24c96a13215249a1a57843c9393222a46d4112c6689884ca2661c2ad270cd434a0893a365880912accb03fab2579322345a9a212d1dc9592708753c4ad412362fc1dc5f96a10d49c370b68aea588d94e2824e4a6959296838285074d4a18568579a249c988a743ca540c4b46396928a4e4ac951286464b393522a54c909630ab15e4852727e4acb7)
(br 129
(k 9 28 0xa68a6a1219a8f846a821521261a42fc4547d1fc628152864b441c9107147cbd16b51454541262334534265131865841751523430cb118722a47ccb52d315ecc3967316564a08a8b2e15430d5f20e50ccc93d0c6196be889a5a1fca50be8a55945f5592865242f50728e4c4a0a4e1961965297d2b25acb08a0a2a28c30cbb0ea2591e29a9d8ac8cba82958a6844c99296439634d44f454429ad796744c54afa2b2a49710a74d423d410272a0a4e529612e224c544a7a6a4fcb492b08f272ac88996252ca494d62c26a9393f2d25cca594911a4aca69412cc25c9398a165424a6a6220e4e417d2712e52444d311071ac5f8f714ea9823c2651358c2c4618b62cc18658a6215a668ac893425150b111349d2d0b1a6a41c6693d2624244e44fd272cc1a45a8d12c4a5893a5a505452ac1b40ab24d0957c8993d25a29a2e84c82f97d11a12496949142c487d346214a9049a82a288996229e9d854a62165175270bd1132a493a8e352534288690992725898a29a2a48499a29e23e352a79895043a8a127a3349d91314e0d10bf4f589424284594a94c4282b28c31664c45954549c1665491f4b4a546c2924c8cd126878658b30a6a124c87d1762fc5a96b25a0a3077264428371ee1669d9521d42a4af0a550c50d4750429a528b31745045a88e0b3294349452c457d5914e0a5514848c6146424424cb12623d3115929a54c4f9491265accb8b330c50c55084a9a1f45386d2922bc424a693b28625ca39310f6584248850e22bd4105d264294b10d928e294519864685a89c9622bcc50b10b12a4cd0b0afa2cc29eac9455cc8791b34a1c49693149d0d)
(br 143
(k 5 20 0x236a994517a57c44cbb15e5449b97b2324d45b8bda864acc39412ae52c478c7)
(k 9 29 0x24e16659d6b2864ec9e97b2a625c8a8bd0b3aca479450969868d858a1a15e46d711354fc32d0917d5342f49305b0b58c726431cd116a5192d4d45e83598e2344ad4d0be2c42c4cd0a335c938bf30c30c5194a13228cb30a309d94307a35cc34dc2587717e2145995b1ec15a16c668c730c54a8a09931ce916e26a534cb05990926431ca5159344668bf1452d4534a918a2b22a4a48e929a5882c4b3126534b74342de2a42dcb30a3434534654243e8b10b6858a56628b30b157cc309897a5a82f4a35ac2dcc710a166668638a9232528d146c1469d93d2a65f45b86327e5449b865a86196a693528a14e638ae878748851964643492d1092f4bb29e5040993449389bad610c438bf13e1562645b0bb1ecbd81d89f28c5e89b9b2899490a693e4645e9a32922dc4384f0ee4ac538992829d895ac609a956898c62929090f09393525660cab32c2fa5d91e2c650d530a297649849ca996b5949b96921e2dcaf89ea2a364a78ada5a6aca294d2422a628ca692d29e4846952717a29c294bb4d444d430f6504a48cd31d0705e98628c68d1b1a359430cc727e3444b5470c35642c52710f294186a19374d426a5345893f312294688cd37e5948d95943d2b10915c46cb330e53c11928c96b4a4dca68cd28a4eca48c724e54c9095650447a961ae0932be4dcab92d1712cc3a50d46c9091929425655a6a28aa688d97a2c411b35d4122a28aa79322e621a16e8d907242a29935ac2a45b94d20e454a891926a2c4bb0d9236688318a623246d2704544332c5d8c729e35c4f87b26ea185a94f22a41c6b92726e5785584c84995e8689f20e4dc8da76166514bd8972a257c9b93b17643c9a91922a52c35ca7a4e61c6894320ea982d44ad152ac9088711e1328d816231a366b93718e27c838a0966276a18579a214120e48463857162528872eca307d334f7))))))))
(br 136
(br 97
(br 117
(br 135
(k 8 21 0x1c45384caf224ccb98b2462fcbf8b319622ab791f1150aaa4eac85fa561594ed4909d9474552f13b3642dca8ae23222cc538bf2960b34bd714d412e9789aa8649d831552924d51f0c1a8647c9793b4649d0b98a7274b88c12ce50c958ad4c447c554bf13e29c2e8b32ca4384787f0975bcb09535341aca994d24624c98a5a2f416e29cb129651c4acd323e23e2cd2706927c978978a715e2fc5192b19a2dccb17b29a14ea4afe12d34452a32052264bd0652565a86889aa324acc117f17f52cc591e9485394916e32c5f9190cb4a48f85fa624ac59c335611b2a6a3625e51c5995529a4b4bd85948713e9a8958ae23c29d310990a751d4309d043a965787f17a22c21c6c97e15e6083c94e14e2bcb119c5dc438aba624b83889a93229468a520872c4235290b326425ca50fe5445e8a495a32a958a994326251ca749ce3)
(br 143
(k 8 26 0x8714e51cb997518223d5529693847aa213a958918fe28e6989891b2dab88b984cc9d11e539322365c4a38a8a922925049d262cc8b797162c29c528ad2f449c8a8d91d2264b994b2a223c4f92e2e624ea59712724ad2912f2564a48da862724a468a9a15b59c3f941292194a393b22a274688a6a564cc4ad432bc29a2883b83b97e9d84f9322922649709f4a449cd10af50c2fc4ba5611a49c554d129d0d12914b236b2a32252644a69470ba594659432922bc5192f2aa454749392329a8c194716d3021fd392564c452d432925c4108a5a9a24e9a8b697a2969789394712750ca592925e464550aea324e523049d67236454b49d222c5e97534cc7)
(k 9 33 0x5784f9c62c24ac246478959c64689597a206388a08ca2968c89718e18ea1891a5a32a5b8a59032ce5549691913e2dd354bc2758312b18c2fc469352b65589796723250d330e34344bc5fa5217b2753b097a724a49d93325a434ae9412922768c85f95620ca1a3629653827d2909d0d129cb097b50d2919531c8daee69c6988b08f25c14d6f16f54c23c7715318c5dc8311b21c5fd5b3362e654c949670b652c279c62e6a384c8e30ee504b98a890e4b4999472964c48c94948c266ca9031675aca592328ec78468e914a5bc5643b98f2ce5b89491e658a18e32724d4a386b2662824ccba9312725ec9691526a5b8cb29697852c8f0b314a7188194e61c23cb73360cc25c5b1a656cb9b06099106ca84392e9585cca70fa38c1d8530ee20c4a9af2de56c9795618e182588e929627cbd08f129274558bbade48c8d8999230ee22c488988d920ce30412824e4a89592f25bcb0a8e2e6818439a717a46cbc8ab15a23d530aa90e2ee5e8b713a46d6717b266978ae94111669c9790310e68cac9472f6594aaafe2321165885114a196688bd1d22ad750ab2525550d0ab11e162318cb1d25cc0155512f13a3f874a522f5490831669597e2ce2e65b8532de20c14a7489d0e21a6464bf92213a6883d9a136422cab2fc4641064e89115a29c3897e15ccb11925ea1859a562925bd1b0711964645e8ad16e09d2fc389b217e464cd0b70fc9c8570da2ec688c113271a7693850caf13e5fd4d)))
(br 113
(br 135
(k 9 23 0x97234ae91928615129c3054912f246a183f8ae0f448c9b09b31c534cd08d21c4b8a393345c52c99a5229a9b84e8b2932174528c11963349784c8c14a5195645952d26a2d617a8c89b9192aa644578a74a45aca69374ac2bc8714d5b44652f12f45426d2d057a564b4b3933544595350b30158fe46ca72d611e5688c98e22abd8cd08f2c4464969362e85396b23226ccb58c4b4256b285783615d5ed6712d4bc4b4cd58c2b4cb17e48c4f8e20ae63c8d9370d914a8b88ba6a06922ea196216219a8b87f3041a4564b126c1b2a5a9a0f21a4c487f2b22bc388bf072335710635244d4bd0998cd0c21824b89f2babda529884a88f4a4ad0b60c4c18bd0fa20c2649717e2ae5285ea561fc4d51705889952cc98590fa25c871172744ac52c8b11e26c9696619a3d815c4a92e2cc35853143246338478fe28e568998aaa2e5f85697a4ad7b0b310e48c2596718e22c9b92b2bc12e2d86510626c3f85311e1eca712f1162a219ca70fe69c4b8af32d27)
(br 139
(k 8 26 0x26c9badeac85299a2345583fa321362786726a60c31d2f02889d1566888691a14e4349a94d09e6088f1065d8acace176106638711224f83f91926a43827d1526a4a49ca622664e53b05e8ad25e638bb44c534479672b64ac9a88711a18e2ecb725e5549db1e1065886393746c464bf0a52262b45593111a4d4b38cd1222c4c78bf22c5fc6c89dab22fc970a08479b24a4bf96f11a5f4971415d42ed1928611e99841a722642651b1a516e25c6712f1b433e5289915a2f40cca712f2ac5646c97e0b648c418ab15a338fe11b29c438b724663ca394126c1fc2fcb118245813d6f2fe25c6088716e29c5fcbb23667c9792b31d27)
(k 9 28 0x1228d8af057a461844b94b2869b92d09f26c5449c99a464bd9350478cd2329c92b14e2349a95125ea385e8c105297e0e4ab2725ec5d8c70bd46c2343696226c2f4710ad1623c8234b289b0fa5ec52a46156ca9a215e344b70bd0af2ac3c89b11e6c85e8c616f16e4bc22caf21a918bd0d62c45593526415ec697b1564344d9352ba54c5fa5225e2525fb0625e2fca7047b064ba4e11e4dcc795321a3349896d2d65c44f831d230b62dd472fe2bc2ce54c4f9712325649c95118e91a5e4a44dd2d1235345392b26a9985e97f14e2ce3f92f2d6b1891ace3645e8d114a254c7a4e26446d372f617c368cd1822ec2ec528951674dc6699f2d624c5995e1224b89f127544a19530c6464959354ec2ca8c9552461625f86589c8ce6342bd4b1674dc2699f2ae5743d89bb4617e4592b2a6938339372ae13c3c85f0f620c4988f26654c458ae1324f89b0b68a515e534b793518f48d4b2565ac5ac7f1274bcc70c79572561fc5e95d36254c97a4e4dc4391a24e31e2fc5713ebd89394b2d654cab93b28e4cc55c9992725a5a48ca5e2de2ac9589d2e243447857a66574a997b2962944d9b214749cab91627d510ab08d4bcad89d08f21cb995d2a64eca693313627cbb0aaa4e4a4b796b29a4ec2fd2f46c346554b78c7162938ab0fe5349d89f25d13)))
(br 129
(br 135
(k 7 23 0xb084ca562a69a8bea462f48b813558c992ce2fc5988f584ac9494bc5256504393aa684394d33422e9a9472b2aa852ca894727495965464968958a74ec4ccd72629792e4d8a337e334bb88cab221cc18a595e34c52d8b07f27c23d331772965f832e4da623145726a13693893a5604f8a315cbf4ec4ecb317b13662ca496735c2b24e8c11a71741d85714613ecd87f05d4ac3d88f29d37)
(br 139
(k 7 19 0x2a628e9a8274cb50456555141594b18a0a2a13aa693905f91e9882fc8f11663cbe89914e4d89994126a266a3847a4e48c9d9531354bc8a854d2f4c4b19562826ba7658c978b993952c195131ae23c5f8bb13556c0fcb0aa61734e5590ad3444d54117b2b623d4d1972269981fc8f29667c338bf26c182a596126a2fe9ca329b8a08ad94b28e25d8f2724bc2656714b131555370515351b)
(k 9 30 0x16308f4e423d5112b52c4ac710a70ee6095509158423cad09a9224e8d102ac5e85e8fe488b1272364ba9335b423c7484b8e22744898a4d4692448d12e3644e8bd11e4cc266468e914e4b4a4ae22944a8998fe4e418a7492b2caac89a9562761569a9161564d8ac8629d2365510aba6a544870d32760e26289b3344d5194dc26c528cd3441fc2bc438c18ae4ed371264ccad8d144c5c49b89b93a0e94ed3511613a3f89b8ad2b24b49a90e13aba89d8ca262478aca3226a9989b1e4bf064d512d652d351665249d851935454388d12aa4344793217360c256a4b2a4c44cd1925a183435392ae226aa8b097a5042564cc655af2bd3710d48c6bc554868bb8764ac2992f2bc6c93313756c9a83f2ae5753b10d10d4dcb28b5a26d385e93931ecf89b90d54c55c2ad7317a22c5d9232f626ca988f2b62d68993e26e8d89d83898314e4e8bba1a4bc5e8cb09f25e4785ea362ac4bc868fe08f1d255465a921d2ba81a5751c46884e9b235e5790e5fa4e0a51512b4b085699a26e6088996248c458d10bd4ac699192bc9d95b2a646d4729a08f49cc194109f48c49d3127221aa693509f4cc48c3f0be5dc4c5571572fc11e4d84d8a8ab64f9630bb44cc185f052ae25f85fa329b89b90e0e92fc1f4d913226e4389ba2630464cb12f43065f9912ce5ac6588b33e584b68a99612d689b16047a4ea99671965acad9632ee0b149ca496d2b65acbb97155c49d7f1374cc4dd4d13745423c5f15b4d57d1131a121a5fa761475fc23d370bd48c454bf2ee17e4385f2e214a44c51a32162a693b46cd7)))
(br 107
(k 9 24 0x59d331fc8a8d318e15b4cc6395322a7487710e48c2f84d92323c26d8f15646426c55899ab65f91f19621a9d86393b22c31cad8bf4bc5847485289392a5f93718e34c538699233061225f97d26c2fca397767c19d2f2868d86444d92328647c9b929306589612ec2d4364a512e0ae588932521b22482fca5162534a191512e4785a8a617b29a4b8ca23223ca70bf11e465910932dc244cb0a51625188c8c72464cc8a91b0a66089d84a5274bc478970a31614bd1b0653024a95d16248c990a9a86162988d92a24dcb696123231c4894926d0f0ad96a48c4cc50d2d08f544a684c8794a4545695846084b493ac25a43c9290d23046993927c6285183144f1460d22f4191264dc9f0ee24e168a50a34bc4b89795625e5d8b588729a45c9b85f2f634c518ab25e63ae60f22664c89713912e5a8bd2ba304272bf8fe26e9a84c87d27c574910ab0ab4cc1fd375451901164c8954e43095324e4ec3b89397625c544a55cc8d8b347c28c4a4d328654cab9370ae252938972362ac9688f2c45549695328e4d48c823c9112aa886c94611628d392fd13)
(k 8 24 0x10d2321ac9a88ba5226c2f89c87b1464ac7f17f26e5bc959471361fc9d2d656caa89c848a1a5f88b8bf28eae89490e29ab085a856936274a591f14627cc70670d12bc4f8532ac26c2488b23e2fc8f0b10cd52d2d05fa66a88bf96b18f21a45c45c63a72554af12d18ec18ad96b64c2ec8b1552965f88b99a32623c66a8e17e48cd390d35e15e4faa247d270aaa8e056b38ab17652c9694d2de18e1d86321a4ec51d272568d8a191713e47ca697b2d21fc9d8c71464b827894a4e136a186122a2ce146a192923c26ca711513359ccfa6e2a68f85f84eab2644575292465b49884c98e958988ae949232244b386717a58494ab22bc4f8c75ec2fd1b04a4bf60c4f95905fa2a49d3723614ea184f92920c48d2b2329d81e55d0b74a423c6907f3441e97125a25227d190b14542c54d3350f)))))
(br 91
(br 117
(br 131
(k 7 22 0x50527153274b489315353c538ad9534fca38b29152829c9731394cc54c6553319a304a395f5742b4528531264cc5f8c10ca3345197525e8c8ae8cb4ac0c54d03e9329a852a5a2f425aa392f26625a938a716a6044b4938979323044e93f53c295611535cc2651929a5589c93f08b50c9584aa664bc6549ca822d4264a519a638559530ab454bd9431464e49a91929a4b53b12f28229c4395d14334c1f4699460f29984cc5b2e64a89392e2c4e3)
(br 135
(k 7 21 0x13a2769887904e94e8a9852ca5f42754d26a11e4aca69352649f8748b11462625f8931ae4ac50d7d19a13a8a849aca918478aca564d466ac24642be4c55b24650d2d16f15349d2f0a793a578975a4c6999232604988a7a4656c958a3a9a5f453c9aaca4fc2c52d0209321a4cc85a89d2c429cbf0625a55d1310d2308748c109332cb48b30e94b47d0539821a44b4e933424d2f4a459453cb29621625a8349320cb60d4d0a32846c91916f4bd1b)
(br 147
(k 9 29 0x4cd5916a16a5885399a9c96122a29eaa858a5a4d40eaaea5226616253b621992c4598ab0ee4b4d0961352c38ac86b87b08f13619c3d94e2ec2749aa6625c29c7f12a58853b32bc8588b52465742c9433620b24ed3326a215950872f42884c5391952623c8e20c71e4599872664d42d5292c238ca508725ea883c9391a459c978490d23e85e49b13e48cc386b16650c6987f14e19a2b8a512a2b44e9164641532c44a885166af8538952fc5080ca46266468bd0594aaaf23c9591142845915921c29e458d22ac978559650322d43ca320752548c9291563e81988d2325444a82b90a14e5594f28648ccd30425e9c8c21434bcae89f3424c432d4f091a6225c4288d29e38c598530825f898a660bf4cc6913322aac89994f15cd90a50fa5543491515d2ca5553116a08525654c2989d0fa6cb1a2ce969b107d5441f5393525d4ac88b19a1c54109d26232aaa9593325441a4712ea2a25092d0a24345a88694a07d275292c225a2a6aa9992ea4c4790694d42746996226a4c45694131c5e9d20b398e438aa9d20e92866586b10e5cc95995306464538e3136196b386710a3e8caba22545a86584e90e38c9a89b14e4cca790d12a1fca508525e59cc10c113a4e43293329e22c5a88f0ea2aa4e450d1922a4cc790d93a44fca7943232ae89c853a52528638609c64a83b96125638ca994f2aa2549ca1aac84e8ca8d2588234e91621f4978851a66b89784cc7f38c5051b29e0fc4d8949d227cbd0952ac99)
(k 8 30 0x262a385e58b2821e52b264588cd2a22aca987d2c225654d190ac932a18265234a4598bf05faa23029c94312b4a4559191265a95b0d72aa9d83ea629f815ab295d05aa46bb94117554c8c87d0613341f4bb2b607748d3b2724c53f53c574a0a2a2aa4fc9589712b2aa8a9312762cd2f12f4d44ac59c4fc5fa56ae98d2c215f4ac6ba9a4ecb497d2b60a519a5646395348c7196f176584b497d1564e54f28619a8c91526a4bd3310d2522b4638610d72667494127629448cd90cd2c45f8a194f2565e4ae96a60412a28d231d214a638b12c24a49906baf25a43e8e94c52d03fa464588c94e2aa4b4504a784f2561ac718c14bc9989b0991362ac4b87d254a18479a616a51825e308c128e6c8a312a274c097e29c5888b0990661466c859ca348c6091911e2aa156a7a5e24658855b0e0b5364bf0a32322c45f9a66b8588bf3351b))))
(br 113
(k 8 27 0x41c9784cd172a24dc8a8830af21d3b0d91e453c6718e1fc1e497a6234c4b89d87f28e4a4688992326251b09c8b129a2f43597122a63c5586115e9891b2a24644c92d20e4d83f84cab255a6a56ca0ace32cd39831062562f92d26e51cbb93b06593214a6556726e4ed2305d8fe8382728b8fe4d4d392d26e60ca393b11ebf90e4cc53ccd8672f61043583d106266ad8ab26c2b26893114a588ac832d23156b39750fe18c358c731e50c9997b26a434a392b2625786889911e5543c85594a2cc45c7b27632c4e98d18e29e5042952346c48c559072ec1969195e1355cd3316297a4e13641c4f92f2662744b8591590aa2645889715a2842c84c85b1a225cc111a578aca5618ec084bca0a4e1846394d3625ecc09692668b81548746c18e4c94a1e415e508d24a83e8c714a15e4bd6326254c5392b28c1563643597b1a64351705615c148a30a6184999310a52c4bf)
(k 9 34 0xb091e19a9489313e12943c4f0ce21e45874a3e50cba96713312950c9da2e2b425e8b87f2ac959590a52744bca10b1a4e2bc87093344cb26e15e4a8971622fca98948a899b0cd2bc589351272b229c50aa614e35d4343c54c8b12919a958264e91629183350f2fc4ac5a8d71964e44b8a115e43822c5791e2b66682655b5641952b33619abd8cb41c022a6666a9a1f4539510b24646c88b16a264545552825d40cd45c5388b43caa87d282464a88d91422645a92322aae93527414d2526688b17a2645a92314256420cb109396a43894aa61421325a9ae879674ec2d50d07f15e2f44e8a116a604284d7132364ab34c14d5dc8b93b41c868bd2622329188696226e978872a62940d2748d91a23049895622e2c55925632c3a49d2525d85389f106654c09591621d2348ad0ea19c5e8d910a284458991a235cb304c52934ca393b25e48c2d49d0cd27c344bf20e2ac4b8bb29e4349c8a528c2d42d50f0e91e42d97513a214668d11821ac9b9531620b145c319612b24a45e8a50ae1acb993713a3a4bb1161561e49512e28c5988397e4ac9b0b108784a96a194308851a65a43f88b45c4a4a30349624c84cd393125a43e92d2844cc50aea58428cbf0992cc55845ace08745c969413642651935c4cc879231669785f8cd32d1b00d6688978d2668cb0a32bca08b513234d0728e19653d1708b99a95866aa61d2988b323621cc7)))
(br 88
(br 117
(k 9 31 0x17eae8d32d617a8188f21a2ac8d93920e54d330d21e43892b252624bd93528661c3f9572764fc26a23c2792b1369992625c438a617a35c22c6b95729e27cbd97ea088185fa7e2b4a994311e274c39772ce55ca092b2361ec4f90f12e21c83abe13915e46c8b20e28ca79411ae1165e8bb47c22c1ec21c4f89d11e2923d84795608f1156b15a2be21c7909f0c638c830ab41c8b2fc6649712335c5da4e26a9782ac8b10e35cb309b1c651c4992b29e4bc27c51c4887f26c4b8a30e22844a88f12334cd709d41c2f4434d712a578ab2642ec35c4193e22c3d8bd2364ec9582463c93633a1e3c88b2ce4785d12a104528971220794c4338970aa104a08e24ec12a93a3624e5ec869d217a1c97e0aa8f8a309f24654cb98bb12e43495a8617e4a48d8a34bc54d070bf25e4ec5e85fa1a57841c9b2744984d9560321ae1592b21e28c57848cd717e2783d87a2b29c8a10bf46c47c931272ac839a60939034c48786720e4f94712e24c4383c94a4bcbe953072154488990bf275352d41a46b8930721249d94710e25c4f94125247c8799a1a647c2529989711a14c5190f1a66b8931664ac8186987b0872ce40cd74ec43c4f9c61a6838698bf2a626c3f89506235c49a3623c2643d8c11ae34c065071d25594e0aa26624697a861fc4e48d0874fc4d871a4e54c53857a1e1c669887a362ac2b2879660d605a0ea2a91e5f81492f06229a208bf13a0e224a5215f49c97949266574918bf0e243c8d84ca522b2d49150924d4351394341a6524552368f84f84d89f1e41c84794e46c9190d23e24c49cab2820921ed2933412e29d69294d1)
(br 113
(k 8 19 0x4e49195514e2064d489a5e22c4b9292621763342f89906923c388c112e8b93713e5d93b1222cc298a51163445189995e52d7b068a0e5ed2d23626a4c50f0972665fcb79370971ec3349f16616629ca4a1e2f43353b13211e26441c8b14e2349495e22e1e45d8572954308ba6a2bc998491225f99a2fc998912ba58ca592d23622e8785314641c344af10325c43ca70688f69d85993269821ea395e20c5d93b0c643c8f14a2446095d2ce2f4278d348c43c3d90714e4d8a392e07b48cb30972fc21c598a39312bc0d4a707e25c479160992bc56507099266478348b62f4698bf2ac29c4ccb2a525b44385ed5951c9592f12350c9d9411292644a53515529e5ed3945d27)
(br 107
(k 9 28 0x4c8c188686093e4d96b0768189709b16c49c4d9351ac29a0ca9ba063d82650d47c44c8725e09940c4d8cd1d234c930995bc25c14d334a415e94a1e09f1324d89710e4bc8791e0ee40c9392f0993144b881a9e3351b0af1265f848d3319a28c4387b23623669a822065d826c9941c0a31323a448a2648c59a665589d83c848a929196f10346c4eca312e20626a4397647c10e3c83ca769c89b84d8d34c4b789daa648c40c9114a47c9f04f91365439060c9b2449908f2368788985517626d2914f17e24493a5e41c244699565a88189b93e21a4992726a47c9495f09b34c5592f1665383d95d4a44a51b1424d84a4715cc23d4f11b634c283da1a2525d8390b499a2496d2ea0bf5a5550ab08da524da9a17e17e29c7940c1369485da9e1e46289119c3351526a13615f1e5031292ec4a8b530434d410ab1361a49916f1dc23c4ca0e18a0451c48397627c5e8870f62a63349bad22a649834a520922d8838950e44ecbf11312a608aa85da264ec3287b20646cb48bf1e45a424c1ec9f13616c7109b2ec8388734c2f46093210621a4d8992665a46d069a365382bc490d2264ab0a526226c2f83c9421b43294112a104d48ab0922649a96a9c84d8af11e4342aa69a52264558a71032f42fc69ad2504a68933a517)
(k 9 27 0x2fc26c2746890e45ca195929a9b8538af33445c45c3588b9369b89896a16a4dc68a4e1a24dd7d09ba4e28c8b8cd5bc26c4eccd54c2065a9222061dc439161362525793220650ca743c45c9d848a4e4b8578991d229cab09390e26e8b8ad27e1c43344894348c4b88aac624e3c90f14d0622d4a09352742ac9917e5547489341c22e7493b0ea4a49c87905f9363889914618c3d8ab0be344b68cd46c122878cd22e8f8b784da523689f24e61c3197327e21c329072060af26cab0ee28456a2e20e0a141cab0f215e4c95d14c27c8b16713e4d41c95d0f24b41ad073444a45353f25c27c598912461163d97e1564fd3b12924e574a392327213e66a3e19a9ca2e19a5543d2b251ccc98d07b5a4598599a219a458344af2ec488a192e2fc51c50d392f68188babe27248d271994d415d3b0ab2729689c83354d5a4bc95924e99a6e0ab41c9cafa0f68da2613e2662261ad392923a4af06d25c8d8818e924449cab03da2e668a714624d0d))))
(br 117
(k 9 24 0x98a3e10e878d71554bc5f8ab4a41f443c6b91f0b24bc5fa52248c09353a4288539b21565b49c9411d216d24e55aba124a89492aa3084f8d72842fc51a2a13616c910a114e1044557d1d22b22949912919429c55122d28c0959099554d48bf0a74c42488a25212243d271322bc156939ae47cb30c10a543c3091f1b2244a09075341f413ea79d25cc958bf24e1d2329691c414a559032565a4ac9490a21ae4885293241d610cb12735c978439a628c34d0f25a1560a7554ae897196294612fc17e4389b1c4a787488718c17e4d8a31960fe4394f48c44d4309753449a360b24bc3d84b09b2b22b4870591ac1ed8109925e20821c5915429d290a12e254c4f84f0d6624d48590825a4c0931252388bf09912f2b45a8551952842849f09f4c4e91390996644d8a717e1acc49592d227c3a94a14a184ab0b514a44ca98bf0d626c388a113e10e1c496b32624b48751564898e0a12b2248a3815a9a94329aa585b0fe26d0706620c9583ea4646c2bc3e8b32364aca7a1e4c81fd070992cc41c9114243c5912307f21d270438ba49ca717e13e20e979231062fc8784da4e53c5588394e25e518919166c83092f24e14e638bf4a4e3)
(br 107
(k 8 20 0x1174cc8d8970ca48c968538b321e48c5789f0ca16a698cb14231d670c741c1162d4579b248c2d4c723623630846a7229422cb32fc17e46d6710f4bd490a10bf45434d1b2a217e9a92d29a558999172064ecba91f08ba5e40ca0a3626c23d0726431c5ad3913e244cd93717e11e54c3049f1768c84989b93e56c9da660fa2d46508746c54c8d08f14231c48b122662d44f8c50c26244694d2ac23c214ab12648c9a89ba2e31c2653315d234d944c12e3e8899822946994f1762ac4d8bf4a54f0fe1425d93113e2643597d29a24e50d292a2236328429260294a56148c4d951282282aa8af22e6a42ed95262584498970ca3080fe508aa5345d89913e104c712914245d3508b22e1ac9787b2864cc9191b0872ec44d6117e9b84695625e51c4f92322e24c3288b9564d443cc7364e9)
(k 9 29 0x4bcc722e6588b0c25249994b1361743e8a529a55937146156464c712215c508590a12943e85190e2324794d2061ec46a0e898ac9192fc4acd904e5135bcc193529a45499aa647c4651b1394c444cbb0872cc40d0f08b098a1e1845694b2443e8971262bc559071421224cc508ab28252c3598e0b343c9913147c15693a2e21e8d8244ab246114458650921c42447d08b15c464af2be18426e4f9230d631c990b50c7264870ac92d244aa8c762411e559b246d1308d93236449907156284bb9412a6519a60d912627ca99a649c2b29b86543c978a720e196558a51829d8105134a443c4c4176a79432da16ca489da0e4b52f25220e6c883956578879a62626389792926e4e4ae9332f631ca18a126291897a3625e8b896a322624d829c565170a753c51cab1352ee839950a761c31c5da82123504968ab26a4ac2b8a7206578c3a76438818a11320fa2e8438c20d91424387b236538a098e0fe1c48c8d91228b88ba1e1323645790f1664c4ca9492829a82bc3e90e359334bd2704f88ca5e1544647d15909927c6c92f12f4d5174e44684cd1730e59cab8d940c2ec7b1512324884fa9646c4cd2d05748f25e464968af31c6588d2661f45587b49c4e49a8a12321b23d84c93e15d49c9bab224e57827d2d2446988d057a722454d41d13045c9ba6245444c22d5d49c9108d5a425e9695e13eaa8491274e4464a52924d4539292fce310f1562fc598a526e4a4a693b2622bce9))))))
(br 139
(br 97
(br 125
(br 76
(k 9 39 0x23cad9470b634cc98aca864ac664b727612e71ac2206c589e98e54c9b831c53ab232c478ab14a12e9b8cc8e227421d9105aa4eb691f2aaa284d5456c42ce978af2be34d8d12f15955c5793d11e6b4b29231a654c9b94318e47caaaea3b21b25588f3aa31c5787f5844d8d32ea9e9a12464ac9b8950926c4aa8b7332be8d4823cd915654c6397b564348953625d5891272c440cad0aca5e5e89b93552c25e24eb0ab248c569b12ea31ca289d13634ca5ade28a49cab98209d1610b514a9787f5146893d4d47188f15626c25ea598d34a5d4ab95f0fea18af16234c5b8c72de2b44bcc131248d7104b8ad5144d4aca965bd4d040d1327a9a9892b64ec3389b2a638c479432464ac9b96f0fe34c638564b729687b020f649c56463a7a60440d573a414d36457ab28685691f24626c819270a53a5631450a549c878e92c68d85883cab223c4dd5517a32c8f80bcc115a32c9a8ab13a93826e748c123e58ca73645551b4542bc31c699572dc9b9430b71744d85b93e18a2785b92a25e558979622ae4ec5295a0e34bcbd18953449ce90bd14525c528951a65fcaf8e918e8da8226a05b8ad19caf19627a878c71362d41fd613621a49a810ecc832294e90f228660a4e21ea28a292621ec0829c930cb49d1b13515eb191f4a409527a21c5a9232826ca4e32c4d4ac8c795f12a5049b9635ec2d94d1a624e23cb188729a48c8f869a6e4ac498713644ad9f27650caf11f1e44dc6994552c4d82bc572be4ec4f457a4e51c4986523e1132ad350af48c8a85796213ea689ba828183f96f19616f114b195e53423d030e211ea585b2a6ab85a85a9a623c6099f25e52c559ae2822bc5b8792ae5b45a86ca7a44c2dd2911f4d45154d1ae12a16e578870c64d45a94b14344c368791a6ac8175590e22dcbf8d72962ae898ce26cc70254d929431d411624a4498b746d39)
(br 88
(k 8 21 0xaf3042bca190f1c64a5591430fea384b8ee2724bd8f14735c438564391124f48f83fa8e4348a92117a4a4a70538ba2ac4e95a2bc818632765b440d2705a27471a5e16c4d8bb0721e4a50af2865344985b23e2728196d18a26c2f88748c9a89589e8438ee2546895e5cc4a4d321e24c1c88f8f223ea983493112e0c694a1a21a9d8b493a38cb70af04a96e4789b92e29ca1847aa62f425c48a9612f2bcab2da24c2bd2909ca9650cb69552a6574b7a2612f4dd3b24e7484bc5d9470ba13d2bc8f96e26c5e8932864794b0499764555314e4d412e71a1e40c43c578ae275571032725a4a69431a65c45e95f16e4a48784789096e21c4490f24d1b)
(k 9 32 0x252568d318e3341d234844caf24e55c4a54330440c9b3025b466a4611a6887d18a2520d2235230f24e83a5233642bc95032c66abe5b43a4c51a24ec69860a4e454819570bb26ca390f12a4687d5641823a4af00c0c14a48f21a28a688571c646c2bc972da4ec6c8cd2b2314658d713a4985783a4ad1a64f8590fa314ac89705791a6c8931a21e45d8d74d40872246295923466824e9489d234790793044a94e12e23c4d90d2da5a8e9234ab9810b21e423c612ba4ec4e4d31293442bccd08d25c4ed0f27a45493894a3611a8687d08d4d4194c51c631c13cb513a5b82bccb08d3a46389b2362dc15e4695a0973a4cd50432c6c8a70cb13a9a8ad2441821824f94b1a6a68610f2504304e91121826885b99a23c488ad21e1566b8c708929c5a8ba32e24e9e89eac250450d3928a3442f8a18748d149d290e954c4e49790f4dc25c5a8e94d42be9792726a8184b84795e22448893a6a276b18d72ac32c87a1a11e49c818af0fe3343893a38c25c9b139252568bb06695e43c3c89131c40c5956d16515f21e52c48879174658e9176484d90cb4a51b0164569d219c4683b2bc5a8e321a25c5d89d2dca502b47f09791eaf83fa3626c26c9094b23625c46d433a42bd290949a23a4cb2941574bc6c87923c24939312206748bb5644a4b707515a6081c9a6b482241b5212b4a08492b21126584f08791308d4545644f29aa19652ba4aca384da7a226488909294c412646a5e11238843c9b5a4c112f12f3045909495a32c87090ac63044992746c22a90846a5e0ab46c870a544c484711a63149a9b224e1225690329a26c5384899635863893935124609931594f49592f2de5349881d2a615e9b846a4211a4b8a512912126a5789359c9d8ae95618e4855708f46c5051f3a4bd)))
(br 113
(k 9 29 0x1621ec2dcc109750c4d85b94e23c1d4c70b13345293913e21e97844a2a17e24444847a1ec08538b122a5745b9391394bc990b72464dc418ab10e2ec4783f97e27c458ab88f25c7704dd2f2dc418990bf46c4fa7612643c4d93513e4cc5f8c717649cad05d1f4a693b2626092f15a51c918930c115a51c27956184528b50d21c489823c5d15a4bc9985aa4209b23c3326225ea184da2a46c2090f10e6385388f19c1828992115a4586b09911e1b4c09310ee5b44dd130ea484358872762ac5da7a14323c22494a4e604b687726a1542d9391761b4b111b2fc2d4608879622ac56969112454910ad1132649f2f417624cc717325e2ac46d0f26e24c2648d29c2ac8786928e1d44588f11a4c49088717646c6343c5588714a1ac268bd0d2164498550ea1dc4588d1764c53529a50429c9711b27423cb50ab2fc2d47110f27c23d190ac89f1e48d87d07923c24cb989f16a23d2f06b2744ec6090e11a9082d97e5b9b20a523250c539a50b64843c92926a5344e92e12e6c8d1132304558ad17a4cc3383c8bf11e2f6ab825d5950c50ccd2422865e847a462528d84c88d2b44ad4d04e8f21aca68bd19d0f10e09325c9d96f0864cc568bd1324e49f0264a517a8788d26a24c5f93919a12e4f8871822b48b0a516a484948ad26612e4c8672dc14e27c498bf43c16ccd4bccb)
(br 129
(br 141
(k 7 21 0x27a2724249e931276274bf14149c5d94a21c4e49889925e4985f94e14e69863d3d2824dd470b126e52c5f9ae2fa628a5554a98cb28e644ad9152e2244ca9892626bcbe9410c6ada314938cb2be07f2fcbe97a2958f2ae3644ca4618a4bd4d)
(br 169
(k 7 20 0x4bd4d17a2c4b098928e48c9b8a69551d235d3d1a63049385892f29a34cb98a695a49cab8c14c415f3a48f24ea08aea3208b5fc49cbf25e34c5d8ad2760bb29c4589b2262b4ab1821131194dca397a24ca28a527c17647a9a14e176978f61ae2fd414e423cad91924e52a728993135e29c5f8d709659c8f97366c4e4a294112424cc1145564304bb14b4bc5153b047ab69187e27a2b49891528248c9d)
(k 9 31 0x5d15a29cad8bf0af8a7162565391764c4a691315a47c5f95b23c56d350ad2322c4ac93a0d709952c2649b24e4d5451764ecad8572945aac243c8c84b1a25b49e8690568a74d49d2b626a5f85704b2bc12c750712945549790922a23449d4123c1c45288d22a3156514515aa68aba3e28a23cac8c508e35c5389b09d17e2b4478a519a468478ba14a2bc62a9a99931052a8a9c8a68a396a5e99630456449c5d2667484f8ac9392643914d13906723d45136304748479ae0665d88b0a68e94cc8c935262ad93b08d274930a548c31623c315612fc4c89eafa51c08d4cd592ce334528315732fe93996196564b3a3223259cc113326c2354d017d8f1225a4af35e1d2af945127266bf93b09ca6a2ec439272d25144b93b4bc49d091394642ec8f06b4f44bca6ace11e5fa26196918468a71a649c9a9472263049d94d4c4ab09f15e19326a58cad9552bc3f84fa26748baabe0f66b89c8d916a2f8579a21d28f90f17e1390b227caeabe234bf913376282574bf2961ac5d8d123c564ad95f2721f8cb9711395644795b2622fc9eb4e06995e57ce913e5fc18a749772be514a095617a272ac91a11e5f90f1591d45dac217a1220ca9c98a334588d12462ed4d05d0cb956282b193d2aa9a8c5abe5348f82e9769785792f0d61d21e444a6a23c5887494e2fcad09906b4d4568b185517722656c6b96357c389333a458c5915f0fc2ac3b21e0ba4e427c8f234a50ac94724652ccf8a52be3445da7225c5f90f26c584ac874a9a4bcb488f15957c9e8bea726084c8af2822fc2ad4b1761e4688c127656cca97126a5651905849922623d2f27537)))
(br 171
(k 0 0 0x0)
(br 87
(k 6 22 0xa1912334e92861c89f122274628950c520c3a43f0e22860e4ad44c5d889a9a15a4dc8fa4612c498b71434ac5f8a7)
(k 9 30 0x434638a70c746c898265431a2554a396731621c6b0b126c3647f11b4a413e5697a17f27d391d22868f85d8ee0ad43cbf8b72fc4b941058886a96878c70c71822c45a8ab4bc2dd7f3261828a834a4e1825d83489e16e3f84987f16e2ec5a8ab4e42dd6f0589822685b89da5e3b84c8c72264848a95b17652c8793b6044ec9f17e22a49c698c73a43a4224c70a522c4e8c596e2868c852a5e1825d89797e8f83081998e4788783b8ce22c5da3608b10f46444c99099434a509b4e42451b0da13e3c8c510e47c9784a49924651c2192110e2749c9332365042948926a2524e45b84c8ba21c8b23e5a88d04596a1ac8d9470da2349992f23e24ce91291d2194978b613a538539822accb11b07f2824bc4a96a3a42741b92f2dc488930cb16a4f85589a0fe43c638b713e534488c60ab16e32c899332644e89113e31c8789323c1fca70f22ec31c3f93324e27420c87a361124788d9d22de32d7112f6a431c3fae611e2a89ca9a26e46d4b1352340742096e0fe2ac7717652811eb294a0ca5ba320b5264c108d2fcd909b04d8fe43cbe89394a48494a362da17e8d9162964e446ca52266382c55f23647c90830a1ea1848c9c96a1ac2d87d1b223448c9111658425aba1228a81b51b29c46c46c898912954d0a70712952f047a7234c9304d91e5d826c7d1890d2448750b12344a49907d4644898218218294a6a1432644885b25e26c9d8d327c2944f8990ca4ec999132524d44985a89143c5392f23e16ccb08f18a4649a89f196558529168d94b13e14a4785b26e08f22cc708b1c42c84488f19c2a8478da1321325a91b0cc49c224a51f41411fd2728e24d6707d3044684d94b29c13e26c8b19426c658672aa46c478a711a2484d9620ce1fd3311b2523093b1567497a6b8162418a1a763344a8d13164a45fa1e2f559))))))
(br 94
(br 107
(br 148
(k 8 23 0x87306658831ed9f07b51cc48ab07b5cc4f96312754c890cb1523583f96e1162dcbf08f19699846c8f2d62345b8874bc1521accb0aa1528496316e2345f92608b1522ec5a82d0aa658bf34c31c484638bb32c5f87f15e8989e83292f0c22ac5d4c408f1751b10e29c469472ba4d4499622360b534c7d90e2bc4f96712632c10e2e8d258c9383f96e1f446c658d650c0d28d9624cc32d2f05aa124cc9787b44c9907d1312a46a49a9764bc898898fb2bc5b8750fb16e32c9907d1065386591327c264931314ccc10a716a51c2a86594a54c6086724627a879312c64fc9988d0da2c43f84d8bfa865751b1560b532cb71812bce9)
(br 99
(k 9 28 0x2821a4364851d48c9391823a42244912f1f427c991932a6b58bb0992d4aa8498989963ec504d322c5382644920e3a44492f2622443394243c22ca5044942142838659322441a64f8c49262ac8b07f3045ac458f612687850a661565d81c8993ec22d410c091241c348a714a4c4a08ea9a83653525e6148794f2125a41a47486598162444d094f45a53313e9a8412a651c4d97525e4ccb48a530a4259d04db12674388e91844d5610d90fa294848a2112aa848d8112658cce9331d24c8909131d23045547d14a2aa4d4cb23626a6c869a9e2869e89e8d342497a7212f5844796b1762ac9191b13654ca194f21207b6253d2729389a9532c28c89caba139604a58c11425a4ce909454a083d88f142504578a715f294284bb0e92ac1fc9322624e97b1e0fe26c5295b28624c90855a460d31fd1b09f4cc46d1507b3048792f09f0b621c13d4f14e4845a88b0ce2463d84fabe3028a90f32c34c659993ed735f418a6588485556d46ca69912c64dcb096931207548d4126c8c99307f49c20d0f2620ba45834a659d2a18658d64bc24643d4b27e424a187f2c64c4a992623648cbb0832467d89197e2122848389f90923224e659120e26c88509326413e498fe3a51308713653c4253d11b1fc4291f20e4c43588995e43c41cbf34d65)
(k 9 31 0x8b32c908b295e5cc8a9952c653499ac21fc9893b24654c23c2a64d85957b286be889265372765ad392d26248c85398226e9884f9062fc54c54d1941c2bc5f8850ea4989999626eca91540c5b850c91848b12479311374bc40d533ec15e9e97b27e232a59732c654c439332462fc58814a478478fe244658bf1626a5030ea20c1997326c2bc932763ec9784796ea082953743c14e478af25e2344982dc8f0ae12f23c9daa65484dcca91e11e609071375344692f126b385b9420af23c50a260e42a49b90324647ca993b50448c83962294bb08b1d22ed350899761964194708991e7d8479360e49a93b2e654d6f02d4991621fc579414e45f9a610305a8e92a69198921c096a3890a462444283b34c48cbf11a0721ecb10e910f21d65043cd318a4244924e2e93628e659430bf20c1748b2661362122a44911a4ecb38a12ec21c818a78964fc9893329c48c81887152528294908c520c65841a8614a7d93b08311c4843326e2769f89094e18a878b11530832ed6b08b29e3ed470751762faa390f1966986989b2fc14e9da662b92f03324620c4849b0a93ec20c8703b083264d303291e4cc908d624610e1daca1a6468bf25e5ba362362464789308b34c3654b0bb57c2152104f28422c8908f24448c7b15e16e1332ec930f6978479331a62bcb111b2fc8989f13314b34c23c5788507b34d132a60af51d230bf57448c41a362842bc9f41c10648ca395326e58ca78bf1368d9212f657ca68b726a11a579d223623634ca911e3a44992f32cab)))
(br 113
(k 9 36 0x5ecbf3125a4b18a108f17e9793712f2aca69390aa988bb18e29c2a4f72521269a848ab217e468a68c726c4bcb120e07f2fcc493513e10a6c92f2764547b89311a5b834a421524382ea98aca664ac897a725ecc48f726a29c5095d22a4a49088d1363e826c1a4b72523642c8a90fa4bc9aa626088d89b18e6983891225e8c89907f05094a4784793619c458658fa23432cb99352462345497e08a609ee11c878490da184339292723648d8bf02ad2f18e1148f1fc2448b0aa1b2428559291962fcad11a2363e93510f19614a5f9152243dca10ab304698bb08f18e22455856ac64d8f604791216c509471ec198451522349e8d929c1293045d08912c1c91948414e529320d92aa4a49a94a0ac1fc9907f20c1acc70ab106508d312f2ec469210ce11e6096e06b0ba3f84f11222c53c9b21e1f6978d30612fc1f65294e0852945511a1069087e1362acb102e91e2ac53816cf709929ca091b12f2eca509b1ac23c7f1472c44889798e1129081fc4793f30e43c9b25e6089ea6a2b86084891e1fc15c5689927a48c81a7212323ccb0b7152a084e4b70b74a49588d22a5051b16214e4d4364cfa72504c68cb0cb2445d9ee07b184244cb16e1142c48b1b25f93b0a70ab14e7b8852524842ac8d8fe156608538cb15c56cc70d91223382b9762da1f4488da9784d8c717e8790e9382fc5645d11a48c499212522eccb0bf2b42947f0bb4d44c8918910fe4849493d13921c21d35056698c10594990da4d42b8b51a69c91910a1a435810c9b27c9893f2b62ec21c5f94f08b27c97850a4e4cccb11924427d211b21421a4c106b06b21c6c92912224e4795a638464ab05291eb08c706cafa5ac658c74e44e55716f48c1fd7319b0fc588479762469f85693e2fcf712109919622c60a6a2c44893d16321c4e48f15636431c5584893e6744c8cb4644d48d09111e26a5d9520fe2acd341d13)
(br 123
(k 8 28 0x10304395665a061a45b83ea524e49782dc432bc3f8d949c32d730bd9f65b49c8a715a4991f2961f69589c8ab48c40c65a3628646c2b8909965344f82d4cb40c4994a14140c8d92211e4a45b92b13e2bc91a661f6b784acbb2ba454b992954c13646cab2424ac9187107e55c4f8568f63a45b9531265f8c70bb06904f93230409e4f891176be84f9162945f4930563364ac74aca6387526c0cc5d95a25246826c8193e24c6508f2ac2b4498a51ec23c7701752116a55c489332c260c50cc70ca2796b116152294594ab23c31c4316547c2ac8d1191562349313d1292ac29539232314a186511a4cc9a95f1eccb13915658848cbb0bb3ed530cb1365544f97e8983a4ab0a52ec5785596e50c938fb11b40d3b)
(br 125
(k 8 22 0x569b2578890b73a4528990a932c2dd1b15943c20c5d06c9372525f49a8a11129097615e81840ccb4bca58989622c255c870b7236698638cb25e4884c95925230448ce90e95045889f0ae358431652dc4c9471233a4c385dab60ae8d94150c46c94996286504578ad98e5285789f28648c5b86394a5047b04f2ac978584cb1362bd03097a8640c2a51b15e2c4910cb13f46cd349c25e55c3b89710a21cbb15a3a48791b19611e5289914e2445b92613e286294a393d2ca4c455c9091f2ca51c571434d45d98e3065bca393127a61c48d3f2ae1dc4b99613e23cab09f1ec32c3d88f52c23cbd96f29a4d4ab9530f6978be87511652cab92611e15665a06262182908e925e9b831ccb34d130cb13e2dd3b)
(br 135
(k 5 25 0x3644889f24e2124c4cb27a19c2fc771425344c8b10fe1f44393b2ae3047492f0872dc4b86995e29c5288f)
(k 9 32 0xd309b0ae638979263a42a4bf1320ae4885091517632c8f88d2322a43e87725eb586593e0991426994f23e27c8c92f21c12431ccb4fc27c4991e13d31c5f9672b652c4592b13e21caf42412324252c1ac9327c959330931768483599613e4cc9f92b2ca2b84db124bc59449835ab28c8498a14f4c709f23232c448992de4cc568a91622341fa6a1ec27c2bcad00fcc70d619431c574e44289726c26ca782b91f31c4698727e65863a0e698838ee15541cbf1891261fc8c89727a2bc568499424784d50715a4249e92f11a2c4a99630b61ec9b92208b1226590730e56c136698fe20e5d8a692e47c4a4af17e55c748ad1824bca989311e43a261622522ba6215e0fe3ea6a26caf877106464458932a689887122234548b10c70ae2bc838b10ba4242183ba6624c358848fe69865a621960fa579152b60ba4b9531064cc639630cb49c988e91ec08931d0716213c5793124e5d84f8af162338579821d28d8a706b21232c3d8670ee29c2194f10e52c57a5e1d25f88f2ac0fa0fe1c44d845a32898498962428d8918f66384991e4cc44d3702f0a11fcab1063a4438a70712bc548bf29432c06b27d134e42a5152aa1a69e865896196a0869a3626e46c388c115a2849991f1624bc4797622646c8c95511e4bc9707d29c29ca194a09132c99855a0e2ec41a6a156b1851c26c48a7a5044251b272232528acaba48ccb04495629c918e91624bc6509f4d45f44f9761c43f96349c2b25585713624e528712464d4b191326e5f83d89f54c32c5f90928e48c5287f0ca2828d8bb2a627d3103da0e2645f4ab2bc2c4989268188493d1362144f96710e234124cb08d0ec53d5925e1c45588495212131d631091065285d91e3044ace917e194b70658911061ac3e85b12653ca988b15e8994326e3a46092f14a29c46d0716e2ed3b))))))
(br 113
(k 9 33 0x1dc65818e4c8b55944b8bb336274908950ee304a984f0f65042341fc214c707d12e659451a64c9210a14d44187717e43834c772c42c42da7611a264ad91b2326c858a629386586596b55c4fcbb09f25e1e48695529a65d3909768453d1b1362842ec8d90613532c23c870d91fc4e52f06ca5e3dc419432ec23697ad226211eacaf62724bd3d0cb2a44bd2951432c9a9370e226c8d99710e0e25a9a20764fd1906b25432c6891b1dc1fcb189898e10a7b8951a29987b93319646cbf0d91b2b292b0e2434ca94512f55cd13624c4308a911a1612725cc4c9a26144e8711365d4aa96550426da10f60d94f46915b5f44a84d8f21569a833e6caca6148695526a564998951361c4918832ec2153f0c713250868a5208a0b63184b1561ec998c724628223c8715b1e421d351414fc62c8d07b15b2accd98715246d2f1766585a87f12e12e949352fd2713f28216c538770f621cb393d25e1b2bd86589e1b24f865a4e27a3649c9a21768d89c89d0c2214b097e236a18bdad209759ca1a3227e16c21c972324ca760bf16a9d8a124e664949391765894a11a31c930a103c93f29450a7a21c1ecb53125041961a4a08bb4f43c91e24c25c9d06592e19c3f95205f31c6c98913a2ac9d86726e4cc959410d61fc31c3387f0ee36431d2726e4cc5592b27623635a7a59c9906890e468508d1254694868951525d43893111a5046892929a4f8454a69324a49384fa8217c9e9a614a4a43f97e083a9a4689b48509)
(br 125
(k 9 31 0x16a2541ec6bd233dc285211293a4a98879210ea3192f12924cb4826a664f72bc4a8d314f1a6438bb1390991d4cb1d20c12bc8d2ba1828a893a1e095345212d2136182638f21ee26c628d31760c5264c72a650ab224213234d592521eccd94113e4bc4bc750749a649c5d85d9825a4548949a21a64c8a791e15753d232bca98658c6d4857874a82484978a16541a2106948ab8d25ccaf10e2749b91f2a646c508c52c43dc4e8868cb55c909372d254d3b0f6578ab26e4348d96910f4a42bc450ab5cc5a8a71a62b44e8699292a443c7d08d4ec49d350e932c2c49789715643c8d8f724e5a4548cb0fa4d43c9421ee2c54118e063a9a454a09352d2578cb1d42c4510b11753104e4588cb106a793b16a5a434d0f2ae1a68a85890d1265d4ab8ab10a4f42ac9e9d23148a8629ee3485104e9a64c88688f3449185091531caf236c08a78cb0fe23ca694313e4bca991f26224d450a90c12ec3c89d0af1a662c3c95723e2b211e3c9260775a49d0af48c34d6f236588698ab3a453ca094512631434d5932c2ec6318e6688785895217b53c989631964eccf85daca2ad3914549c4bd1b0b111b43c97a520b14d49496a0b525258893156274428cb2769085157b2e6152938a1a624a4b79630a92145951b276a08908691d411e509290831a65785d22a5843b91b10a2726593b28ab49ae0c72842846b92319650c389350971a4b89410a1564208c64a411e4295255c8f93b0ab18e5788d8632c4046638539ae2466593211a2841fcab2520ec1ac3f9322a45383f9621425d8658f247c830c71362841e44c9960f23d96924223432d2f03933432d2915728a1dc68952142a98479ae23e5d8868d11ae5881a4f724e35c3c87f14e2ec8f92120c31c5d83b88f32c97a362189187f3a41d229c9784f91e659632a635c5887d0cb1dc5585497631c9589b274a5)
(br 123
(k 8 26 0x5ccaf09595e334bb18f4cc182469b217c5384997e1762b4594485291d22744591a2940dc9f2824641e4d10af49c9b0ab12926d4504794a50850d2347c2563192323e50c578608d117e418934ec2ec26ccd0b6124349591d22a45092727629424e4790d2bcb10ab252504458529b248c8f8710f250c688b11d418a9393213218e23ca509b09b294a287b0ce318ad0af43c62852abe2be2381d45a91e4b87489393219817c9b23443c639392ae5144699a1b22a45a8a10a9264252939311322fc3386626287935033514264234cc18c43d4f25e2ac4b8674ac294579334ec95a869490d0c6578450f24fc2a8d10fa5842e95908b314638b528a2842864782a4852ac958479b22eca504918e9a85045594a53c9da360ab2949920c23c5592b21c2b229a4697510a21c3894515a668a124ccb)
(br 107
(k 9 24 0x670cd2bc52a464bc62d1b2863042bc9187f20c66897a42274199761d24d81acab26446c750a743c9393a5da822fc878790fe304a98e914e23cce89f14226d3311b11e1fc5789f21e458284bb25e9a91f1234a413aa18751452642bd291432ec23ca1a3621c274cd03a54110a578792422ec879452769987d2650f23e08c538a128a2ed330ea27c3d93110e4ec8d86310a978548579062143c92918a2745289911646c6691a19a2ac46c870f227c3652121a24e74a4665816c2793f25e57c9b88711e11e3b89d1392845785093b114272228f20a42bd292ec748a7132588504bb26a32c45845a1e4844cd290a91fc434948c3a8a5887524c21c4c84254d13220ce923211620d2914e1563e8668e91e42524e88528a11a5497e152335150e95d4908a0a7a0af2ac8d846893534950559322bc2d9192521c43c8bf21e1fd6508d89d504b509d89d9b24cca190f2a45a92127a9a84c89496a3a84a9453065d49e9211322364ec4192121c3c89f28411429a8fa8a11b0dc9d1d24dc4e4991692362654109d2bc2747496a29c4cc4ed454d428657a5212ab29621412c45d96b2e2262266749670b11dc84a9a282b0899a521d29197519a46c6588511b2d43a8d9434d3)
(k 8 30 0x11a662120772bc9927a2c435945194588ad0fa25c458852a6594559413342751f34c212699330fe6383a4cb4d40fe6992f0d653ca995b23e4d4870cd0c732c998b11d2528a70cb49c48c5645582bd39534d329e49c27a69a2a46497899a8221e9a86394a9582354d43412a838bb24233434ccb25e29c5892746c196579090cc3a453a5223c2b22364ad0724255c8fa122bc3a5291764ec31c65a821948688696248c2bcab11e294830cb2863a49b8a714d424a28c70cd46c4587d4c420e658a52fc29a29e13c8d89524258c4fa0e4a41b8d20d6578a70a28cb41c3889d21a4848d93119a4a47d0af17c34c558cd21c1068791b2c4424bb05f4d443cbf11e4982ec99899ab28492b12e314a08cd116214608b117e2bc9b)))))))
(br 113
(k 9 29 0x264608438ac9151761f43d92110e9b96e15e454aea322864784e5192f423d6d236236c78bf1574d42dcb11960fe1d615a4fa6a3443c89d282244a68950aca321d69593727a51ca49550eb50c11d4b29a4c85e97e1d65285297616e5889aa620b12729a8bd1c42650d0b71628d84b4af2ae8988c99a9789c94d286224488c126a484898cd31e1352b2294990c22d4488d91562265e84f11952ca692d2921d69093119a17a5f88ca669786c97622d511150ad1b24b56f1824645b88cb1e32c8d8b11764d818e9095e2fc9a92d19646d2904c8c129a434849d624224cc115a5244a8a528261c588910ce44c254994bc598bf3020eea597b21a424af06ca2a29a524a597b2524d498a422b46593b2129983aca18992825252f51c2fd1b0cb3344591a24217a8c9890a49212bc5da5e2544e92d08f0b3464a5022a57932979494d431cad0990bd23d3904c88f2f4b114b15ea0826458b5e4bcbd8bb1f616c6385d8f626c46a8604798e4bcbd19a4d44e89511a1e455c9e9732921e4c7863a5e4c831d2f21c182578eb176274d91fc57463cbd46c264cb0a515725e26cb393232c969352422c4b704c8ee32c9ca7617b294504bd1621752c4529395649a8d916e5f865856d2f23c418bf2f60ec599530fe22c234ad12f13a4dc9927626cab04784f132579530fb31cc987b14a15e5b99f1561969c89b23694a4e24e0912c42e8a3a9a1362b87512a2745289907124c578b32ee1d69791e12723c4d90e1169a8608ad4ac18245ad613624d1b15926a4242b5132ba4546692f17b49c9498e19a23c8d11511a22c9f17126a1ecbf02f94a2d44683b0d913c5c4bf182132568468cd2bc4a52b32d0f)
(br 117
(k 9 37 0x13232c7d96e1f6438b391a09d2dc9f1034d4588bd13d4a4275730ae08723c5690313a0874a44e8a48b7a6a4493e272dd84d49490ecc8b7b4e15ea39732328f83a4a193e0ee658af43425223c8ca3e15c3390609d99643452d292bc3ba56b29313025f48a97b2ee5bca39211825649e9570991dc15c608d91165b97325616e3282bd2f4d463cbdad64ec264ac93314a2c4698b71a23149a99727a4ac2ba9a27a5e85ba5216e8689588b2424e88a8bb2424cc9e9291625cce90b750c3ed1b12f11e1d9274dc4b5531372da4c4999471a22548c8c52ac62c046a39330fe9b84583b0ae0582baa61b2b789baae0af2aeb78bd16f15cc59ab68c17a3b83fa0654c5313d2b25957309d1b25b8a59032e66042795d1794542b9394d44182f53727621c588a515a15c5ba5626a21ccb1414341fc2756f16546c5e8b9956346978cb28e4352702f5373a48d8a34a43a42b82b94621c9484399610e32c9d12b51c23c7716b4342c42395a1d232cbd47cbf0772321f64647f11926a15e47a6e17a7484787b50c3ec2248f15450c7528e14d4e4a09591d22f85ea521f68d847855a5223e9a98211e1dd2705f0fb0ee568931823a52b09913e2ce1d28f9591f61ec3394b26655c2a87727a1f4958b51225e8570ea24c4a8bb0872bc5589d23641847847a3e27c9489d23657c9394717a4ac2f9a609915e1fc1f8871dc3a87913e50c9689318213a9496e638869291352ca28e948bd21a6593d29a2ae9586596e0bd1c45b97e23e4389a95a26a23d2f0a191ea98699430cb2dc4389346d0f)
(br 125
(k 9 30 0x478479462825941329c956909092064553716f0bc3043448f2ec2acbd109262a689305188f2aa9ba3e02655f49cb3a722b847cb196d40c2f52721c49cb794d23e21ccb16f5dc5eca09712b24c4668a302ba1228c589592ca44c909154dc9584f2e6ab89790324e4e89598a1391274bc8a93b29a28d7d1269a85bc8f9214dc9898934e5b4629351061ec65977089ade6ac672c624d8b09388f2f69c8c52569489389489ea195e26c4255727a4d4b2857a7619c5ed2b2869b84f0af27cc585b19612b2bd291270ec9689312b1374251f04793511549c4958c2869b9272b25346512124e24c5191f4bc4549d2dc11e5b9290b74dd530af29a4b4a095106511226ca89532be24e4f93750c4bca330216e6695d0b745449d032c68689689395f4dd1b11b24e1b4ab949122364c797b2a64ac5e90351c55c2bc89a7246c8696d26215f4dca997b56450c4f1415242bd2924214a5d8cd2ba0b75651504d91e2ec8d97a13e96857d651a755c568b784dcaf4e529159524304d900bcc15bcad8872be5e86c84f97a748abb1e1563a45ba822824a51b0e90d92f4bb49c484274b722650d350295094e410d2929a5b49884c9d22525d95d0aa1d2968bd22a33489a3e638a190d0c131c4e8ab0ce2dc5d8a308d0fe8d86285349cab6524bba361768689331650c4e9530498eeb989aa7a51c4fa5e252534ab92f27646c9a8c52862dd3714913e2ac4389912a28c4981d2a22ee9e8752864a423c5d87f14aaf8b726cd7)
(br 141
(k 7 23 0xa5a1e56c4f4998fe21ea68a598e2ae59d43232504af8234b897e17e8c8d32762ed3713d2a656cab943282bb96d4e597292464c595f26e17c3393b126c78ab11631d4714721e59ccb09b97e3b8d594717656c4dd5f49c62c34cbf4a40fe32ca09272fd2f0939391630bd57cae97d2ee9b92d09e17c97a064ec4c8ada9a2b6d585f926232a38c71764a4870bd5bc54cb7)
(k 9 36 0x31d0f19759cbda8656c35d4731e4ccb78bb2561fc458264c71ae4d8638d74e40bd28c4694b50c5d8a5162274671062cc1a68f8ee0a643caf06391f0f60bd50c8a8cd0ea234ac8571ae878931a2698af0962ec8f08f1ae438638ad2ac8684f54d13e2eca39392c626c9991911f4a4c11290ab27c958c52b24d45289b1165ec5e8bb3a4bb85ec458610f65e92b2423a4b985595e5449d869a3e33427cbb1829b8878c706722a5445299313e54c4e8432ea58cbd95b3024ec699470c22acae8bb35c9c869a6eaf8364879652be8987f1391662acbd0af2b41a643d1315a6383a4b79732be2743f86721e8984495a2ec528d91824f84cab2524a093b49c23e9490d11f2cccb1190fe57cbd8448a313e1468caa62cc99997127232638a193a1dc2cc9b55c4c451d152425249c8ab23268cb190926632ca694127a52d2f09ca525c4a089d21a2ac6592f2fc21a9789792b0bb14d15f4e51f0ad4c49992b2769b89b96621a6595e5ac878a684385da562c45e8b308f166555370994d52f27656d7d1373a443d5304c5372fa4faae1732b61dd7d156434a9a4e26c11e9c847aca654b896326614c3a89c96213326e5dc239563141d8711269785593a52c52c51a3e4ec4e486a4e2ea1634dc2b96b2ad3513714613a93aa626e4ec2b939296ab89b21e21a6597e08ca72478b331611e4d89b97628cca89bae25341ec5da3e31ec484793e2fca593b0b6a9a4c4c48b9a8265c9393b17e1d50d11f32c32cb891927a21cbe95f29ab584dc3d91e57c5f99129632d570cb43c21e5193a29a2753535d0309912155c978cb13e22c958c72b2534b7))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000001010044000000000000000000000000001, 0xc5008000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000000010044000100000000000000000000001, 0x1000101010010c5008000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000000100044000000000000000000000000001, 0xd5008000000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, true), (132, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, true), (132, false), (92, true), (144, false), (152, false), (160, false), (176, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, false), (128, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1.result
