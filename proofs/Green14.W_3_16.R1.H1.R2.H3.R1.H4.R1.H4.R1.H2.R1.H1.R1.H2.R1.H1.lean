import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 2 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1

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
    ClosedState 0 238 (0x200000000000000000000000002005004400000000000000000000000001, 0x100c0018000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000001014000000000000000000000000001, 0x440d4008000000000000000000000000000) :=
  ⟨(br 132
(br 140
(k 7 27 0xbb14a4c45492d2b648c2a51f2764dc5689d18212d47c6d9a644cab8598bb28c29c5289b15655c4e8a315a47d2f098869a6e4bcb723e7585e8a92066588ba5608721c8992f23e448ab176568bf31236c498510892942a4650fa1124a85d8d2392389590bb0891b41525da8ab2896a5614e134c10892ca29a608a54042045397a6386354d28a2fd0f12b0992cc102b394b2025e8ab0a32242792f08245c404bf0e22ea5285d18e2eccf)
(br 150
(k 8 20 0x1861d64fc50cdb1a628cb7166182939030bb32c23e5d90624418d244a394336c2eccb25206647c831825f86d851aaa2b4489030b730c5d8ea08b294750e4b7092524548a502e912408a72b46882b4892542ecdb0890a71d45d91724424447cbb24c2ce21d1f12230c5d95911636c2ec4b22ea385d97e25e6098e196392564c70a745c89a569199f2622049385d9522b4488d329240c1768995b2be8b893a8e17695856a5e1221292ec5ba7e4ac4ac7509113cd094722e61c69894abe4bcc70bb2ac51c275172f24a4bf1171524c9ee13245c528488d12eca285d956534ab8918b3a566585296e2565986898e4bccf)
(br 152
(k 9 28 0xbeaf2409c11636045d9610bd2443ea9a2dc4092b684bf869574a39c90d0887af2a692b28e244939c92927b8be8bd514274248091462a4bc91b644208d08ba2545f82a643c9d93a2b4a68611a6ae94b36252412a6855d3a26c4a48a2724a39812f2ca8ca8755a4c48a682b4810b215a5e8a28d22ccca8ae8814ac5f895152d086db1228e5e57f36aba849d6314f5d4b0869a5e3ec2fc7ba861768f850d634ec4cd670f748c2f69194927e50cb393b067d6936c59d7d15f3dcc391f45d4711f27624e47d2328c2ec29c9115626c5192725e304618eb1a68d812a9f99612a50cc711a2944e8639ee1ee8b85e92322c2ecc108114a6886598616e29ceb14d29e5187b86798e3ada114322ec489f8953ed0f59414e49c4893a174408931651025288b93324e43c7593716634d1b11716e3ec698a918e8f87b95a4acba94d5540bd31c8795329629c911162549f88d16e45c25c488bd36c618b31752942f4610c4946678c10428085d4ae8a68ea554468aea563dc256ba94a34481082144146409d63424a8bb0bf274254710516555107515224c5588d17a1747b8ad28a4bc5154d0fa29529)
(k 9 29 0x44d0129d671372b444da10a7674a38b089150d2f12f1f44589ba7626e2fc53a66156bc846ab22cc32c8b8bd43c31c9b9f656c29c29cd31d625e7d87da7e43c5d881a6e8f881aa223ea988bad2322544ac854982be89d8bd06391232e8f8c5a1e6145d887ad60a2b687b96d50c225515c42ad6912f45d2b11f12b545890db1665648f85b97a54c8192b12b625230c713724e348832d630c4e8ab16611b59c9b9762ba31dad06953436c5d29624c51d23146054a8e274638d24dc518d10fb19f4dcbb3dc31c9388d9762cca590130424ebe8be9f618691937196534598a32043dc4dcc72b42a22ecfb24e2cc8b9434ac09636c498bd1a46887d15a14e4097e25e1b65f9371d63ec69836cc72ea9585b4a88c74ac9b94b2be594c094d0fe32c5f96711e7bae20f74ad595242d6a488717e149634da89d4ac4ad2f16549c17a95aa2684c482054916649d4d0815648090f23e1c434c9916e294cf0afa4e3dc3dd172960a71eea48c724e6d86d98f2661c4bf3125643dc9318943c5b8ab85698e8f8c48369528988093218ea68a5554236808f722e33c4b8618d34ac3e8aa91217eb283d0bf2ac388b70a72aa4aca91551d463830c54a8613ac493711746c4b9761862aa808692b22ec4b8311322a4a50c32362024c97a1a23dc5507b98e2fc4c8c31a632c8d93f1662f4ad08bb1a1ee9984dd8d59cac94b18d36c4b8c727e2254d06d34a7542a89d31a9781644c95a22431c8f91711629ca90a936c14822c891546443888930c5c50151529))))
(br 140
(br 139
(k 9 33 0xa3965326624bf96129a4bc2c4b713f19c9584b94e04a6387131a6d82c54517a1d4978992664749588133c1b4a3a9627ecc85889b14e5849794d3322f46187a07a528a68bea8a4ad750970972f45f88322621c638ab2ea30ca58711540c2a28a29024c4388afa662643f9530db52cad10129212a6390a1674a431d3326a2144a5830b228a459310db5d49794b23eb18638b70b133d2d0bb07250c978b714e4e82cccf13a23c33cc31762c4b194d25e21d0f10f16e5d42f53319e4b4ef03f9450da5b8ad10a254bd9650be2244b88126631c3bc9994e54c3b8539361023186d9662ac22d0f0c740c2ad2f132274a90cf1765142749689da7e40c25d912c619eba8a72c43bd4b0b32a44286798e4bc258c310e44d570bb0c72b49883fa6625c818b313f2a42ec9d25e15a3bc5998626459d0f05990f1cc2188712d44c979372da40c998632922ac3e9622264185da3e758758779861065f8a691d2cc819132024ac5d845a8e12c2ccc72864bcc1)
(br 97
(k 8 33 0x479432265c48185919620c9584dc9992d2525183091e20cef0ef2fc228250149121fc2c85132a4c42e8622dc29c9b1262f4ad0518d32ca634ab92b17a1648787f2b4750ca1a63887d0ad2ac4b86d8a711e26c5188317e0f43f90f05a2ac9490108933c1849703a24c228250e2528294810fa24c449712921643a8d209728a5f8679463bc5650f0a71de2ac3ea6a12ea18779d64c8094a283d31c348bd2ec10e29c9187509624c8921e2fc2b4bd10225c550453325245b84c97e29c8507d0ad14618c878830b277853a565940fa779034d48988f17503f8ce32c438a71562dca328e44c8908b4c423c712864e87584790e2242085d0a656c2967798b2b64745d8b728c3bc9b1061468994330431c8183090e404538cb19e36cb3)
(br 153
(k 7 18 0xc23098e298bd5844747d13726457d4f31e0bf2b52f06392617c31c8f0db16c41a8e1324bc5194e17e2643a88329e34d5312f1b62cc51d655ac5fc4b0cb2d64bd0f0a72ac2055710f051a1eb58bf9761562ed5713f2628e8878712f42ed2d12b4dc1c4c712b34c9799e0bf25c9a8d31363ad1b0a797e46c499131d65fc2585f9b617ea392f16131c9595711d2a25ac9789d33cef)
(k 9 34 0x25c518599a62a4ab8eb0952b48f98e294948871d61a44e995167264b089a8eb30431ca91562c426c4195b2f45d84751f2cc5e43bcc755c2cc8f92f2dc57c24c3192b5d4559954c43bc41880966478599791352fccb29c3042fd5940c27ebc8810a72c45e99518e4ac3f89d176678b68a30b73bc5e8a9aca4d4b495713640c658eb16614e3ea360a723621c2c87d1624ec51cc13bc5e8bb26e26e698779662ea6385399e2ce8992b22c23e5e4778b717e654a72624ec9785f97a2f26592b20631d0f12f21ea18678ef534a4813a6592b26440c59d0f33c43c7328e17a20626ccf25c32cad0a32dc2dc4d87d3042566790f18224d1f059af66349587319655c5e89b28a46c510ef0374fca292d2564bc3e8cb0a21cc8f94b2066d82dcef2a421c4d8b32ec25c12d372b640c398cb10e17c898ad9664bc958a934c2fca38a916e23c8087d25e47cab92b21e4289694b28e25c9f822ccf196878518e6196b18608a210f32ca923616e2f45f9630bf25cdb1372ec2fc679a653848cef21e21e4795f1762be8f8ba8fa44ca49030a736c6989925e75ad609713a28ccf1022b4b181d48f97e698cb1353bc4fd7d0992ea5345da763ac23c77a1e1323bc6784b9761de879991845349da361561dd2307113a5d53116e043c232dc3f87d3bc13c46d6d2fe54c5197e1944794311d33c2c4bd03f96243cbb08784f2dc479d619e17e5b8eb2465342fd1d14623cd322c09259ccf1565443b97f14658c898db19661c87a5611d25647ca311e4fc4286792e58c568a918243c7591316e32d570ef51c28a988612a254c8985f8fa28c9590331646cab85bb5e3ac3ad0f1969b8519354bc34c9a94928a1b69f85e99e23ead8ba96627e958418b32ce7789f8ef5a433d571d616e8786da6e21e6585ec8121e51c5d8b714a1b6af8eb15f304698ab25233d3129d4f))))
(br 148
(br 93
(k 8 26 0x5ac8f11613a4487d23e61cbc9330fe21c518c30bf24cdb19613a7d87b8ad23e9590714533c1169a8bf2622b44d94a1ee3ec4588f0d224c308bf0fa63816e4d90e3dc478758c72ac4b93d1465e80c6368870c2294ad1464f49a89d29c1541b43097a4689691708f3dc9d87b9164dc898c71363ac9986992b2be47c3f9172fe31c75a0e14e658c493f33e7d81fc8711628c998fb10724c4fc8d2b4a911b1163ec4b8cf2cc27407aab91b3dc1124eaa21fc154870ba2ac28d330a94b421c2910709d36cc309d44c4c4c703e8721262c8ab2fcd1)
(br 128
(k 8 28 0x17a0d321c5507d28c1288d31a1b4428639562dca48d112f29434cad12744c31d330d12fc31ccb0689164fc9a8d326427e63a5615a30c4c86d51434c5b88b46c4bc678a526a8b89f8650fa32cb105f99630c9d0a191222c9e95531a5acbd26a2dcab92f2844191b29e44c4e8bf0bf21429c2365f92e4c84e94a13231ccb01494e18e8b8c352c2fc4c9a33266248992b29a6981d4bf16e588a594614e2fc63a3e25e47c9f8a3344db0d317b2fc658a30d333c6384e9861a64fc8b0d3534b3)
(br 142
(k 8 25 0x458a72621f6508c309715736cc78a32b42843ecb7116644539312f42a49308b17a284710c308b2a55903f942154ac9a22ae2f43687133c096ab9320db2f4968ad0aa22c4387d19e564b10679422e8ce8c31620a443830c5ba9a7798512e29c5694a1462646894f19e5442a89747c27e638b33261469695118622c4b8a88fe4c4eb061a7653498b122946898e3ac418c3aae57c8f85d2a22c44b899266564a79630db45c7d8cb083186164588bd33d431632661b65985e94624c5593d296174528992be14e688b18eb49c4c4a79ee30c65a3617a30c5989f98e33c8f8a734c1964c8a51a25fccf84c94631cbf0bf1323aca992b1a226c12e539172663447b8549d677820c6d8b73bc968ad14a21ca30d125a44829ca9132428758e613d3bc9f94b25a4587598610a6585a4ef27a4cc8994b1b632c5f98e34d6b)
(k 9 33 0xa79b609d30c1325f86910e284a785d1123a8730d13dc4584e962aa8458c326223cab88724e47c468f714a5249a8a1162344a30c33ec30c5189720e26c529d616220c4b93511a41c9f99617e2c830c9914228c449a62ac5482f95b344a528a4fc498ab1362842e8549f62c43bd350aa1623284f06227e3682aa7b9063445093725e5149fae22fc658c306d0ea4b88d083906698eb0a1274b70bf33c34c26629ca119e30c284b120c4d82a4698a316e418490ba165b111315428cd10a10a42dc6d0ca12e1647d0b70ea344618310c2124148551c455828ca12644697a26636c2f45499621c8f8ef0991625385183f90e5f865a462ac1a622c9d1f62343bc93146284c305497a34d530c30db2fd1711709d1166d94d1de1a6a28538a291a3eca91625b8a52b42f445c3f93327e4197f14e2fc4e8458b2142518498a72a46888f9a63ec1fd2719633cb30bd0368d32244d86d8e625a5089686d1d426c390f712c5987d8c31fcad0c3214284692b22a4678ac8299425385e92610e6887d26a294c706996626c559370d33ec5398713a3446192f13f41c568a90a33bc3bcdb0cf32c36d3318745c898468cb0ea1f48b97b2661b4418a89463442785f0a333c4e88514a22cf70932ce262688c326610e2f84491a6fc9d87d11605587230c43ab233c2586197a22447c5387d25e28c549261126d9420a1154ac88530a5246886d156234ad88b1d41126d8ab16622cad0f727e5285ad451de4cd3531c3dc4594530e4cc7d8ab22e24c568750e62cc6d8a92c52b))))
(br 142
(br 172
(k 8 30 0x204598c33323444188729e6347787b99e194368cb17e1f41d41de4dca330c9593f1563044b4d10cf2cc2850110e4c8688519de538bc8c11a25b8215010fad08c289a19e1653504b8db0811422397f19e4282a86229c5582384a4d42d642ad21421e82d26213f2659908512468a7a18232c4b8bf18e2dc2148090e26c6792a17e2645b8e22ec0e63ecc707f2aca393723e22c134ef0c73ac31c870c73041fc7d8391a229cb70b710e5d952204bf1a63ec958db16629c4b88b14231c5d8410620f4438ab0ba1c4cc82526a1345b8d112a5284089a892588aa9312c214e2ccbf0a72ae8f898aea51ca18228fe2aca685b89f94e40cab91f2a616687a9e13f29a5c54f68c1643699e12e2c45094718e614258b594e54cab8db4cc31c53d2b1b62c4fb07527a1545892d3bc2c4808751f425a58a6a34951)
(br 180
(k 8 28 0x28c28c4487d8b2498448bf2dc10a4caaa1828085e89913f24c488b59824ec871712fc9326489a7a404ab8b715b6b42dc4f63c5358906917ed084c96b0e42857d09e8d2a38ba96b1de244aa8ba27a224cc9b61011a4658ef19e2245b8aa94e0d2249331f6588448778552845f8710fa0ce7d82a9a54dc224591324ad352f226a1131553d04a6241884d2021f4265752f22156103d2941548088515522411579312584c6b0a16713329c5d9133425ad3d13227a599170853ec528a10fa6241e92a067932448a3af21c4c69a1182368678b72f25547d850a4e294658c3182a888b84491609a34caf90f3ec3ec9313216e7786396113d2844886d1125389ea6a2ec224b12a40e24a8bd14245c5483914a1842687503491b2f429cbf1de1242c8a536c519792a274531)
(k 9 28 0x5c4a913f5545c47d8b0923264be91b0931a22c8890ba1553d0591f650c8b8db2d65f434851a56408b68a1b6a1529ea6a1962cc568a70b221e448c212732c67a021714d4d298d07daea9e8a56441d644a5a16e25457ca70ca2ec688bd4c40ccb08b704d634808721026d42b4539262ac5550119e48c7509a9325542064c9125846884d2461d4af8b8a9a1329983aa5a4c5812a21de1829a93b13546c4884a90a0f447d2d39a704c89850d22a24495753cad875087912544d6a862fc4d4db12d704c299113546c2848b8b7236214b5a0223e8984d5c45c4c08695d41f62646d84d2be4d43fae22fc31d0124e0e4348ef07aaa92306d2aab0844a9a29ac681c58d25a2845391f2aa25ae49352a498b121b65d418d5c4a992725a614c4b3204626626ac2112aa843d713ec43d1f171604509524046786117ed080609a2ba8855441b53525a44875012634b686926226a4c8921525889e85112d12d2242d696a7e2d66c4d9a7a684be8b708b5444f4db0855357116d14e36c8d90f0894fc9e97529a2945f9a212ea39230f74cc2043930a1231b4658f712eb083a8918eb30c7d8ad15647c658d3114988344ef13331c59c45a1e2a67d89d88da7ab8853863a1e3447b9331329f8439421a229d1f19911f4b4890652c4a9036aa240c4c94d33c224569ad15214a638b10aa6343bd2d08a11233c408d33125b46387d1324a8bf30a248638b72da1d44b48923e2cc5c47f0b74f45c4c317133c24cbf2ea4cc5911f40579)))
(br 150
(br 164
(k 8 20 0x3a97e634448a908750cbc817cf71deaf85fa5e17e9989899e29a7d9473ecaf93519640c338a71b63ac978bf2c434cc113f2cc344678772ce52c978bf1b66188f0458a3a7e33cbb1b6344758cb1822cc778519864d418677a5e9189e8db1522b42cccf31c4bc3454d26a33c5f8ad49c21c488b585f9621022743a8ab33c1ccdb1863ac638a392b304598678eb32a2ec2e93518631c55b22162a68d20b1204390eb12421c6392f0a718e2accf13a3bc51cc32242ec6d8c72a517)
(k 9 30 0x9a8a318645c77a562f65d8bd96e1f6104a188120cd88275132ee59d611616344f4e491725e52ca698d344184588b728426446c6d1a41342093d31c344eb5c4074b08ea49ca88458991130ef2dd170a941c939510ef4ac26aaa88f24e538585173ec14e2ae9aae2256779072868f82b51f39a114ae95f09a684c709589916e634b0ae21764e95133c584a197ec48b896b1322fc4ed1b19e5d48395b18e2ec9793f3426d49e8baa564dc9994d6540a11c92a4891a2b893d36a1d42b43bc4c8a95c4b19330ea4e847c7b8ef2a58d1b5545810db17e2948b8951762a4da84ca7a0ba3122653523e2fcb11de20427a4c9a22846392210326a33c778b0a865b48991f624ca86918e4ac391030892ec6396d1863bc4c8b68c72f6b388f92a36ce687136a2fd470cc8f76553102fc5593232c608b70bf344a38bb11e34c3bc8b27e2263dc5d9b61a63dca70ef2cc3dcfb0bb31d711890e466c56a4633c2c691a621122445d98928a25e568830344895c44ca8e5743acb11f648c1ca3e1463044587529a2b458cef545790754618b3204458b717e214e0b12744e28c735a14e5486926a2487d822822448aba67c4087508951c5683bc891964bd1b5e44c812cf72fc17e7b8ef1f62ec5b8d11842eccf0a927a9588f8f71d63bc458fb1762dc9d0c71a57119d4d428c2ac568a11f62ec911d631c449316042fc54a2e1de998b218e16341c2fc8747c3ed330c722c4fc3ed1f554618aa8bb29c4fc8f89218641c9913317e304638a73bc16f3bc7d95b2ce55cafac641d230b11766784ca5e4dc41c8f8d315623e5d90310e2fc6393b2e2a388183a9072eccb0c7054a26214528a1344aa9451554cc539352e2264f706796614644c29c871b62ccc326216633c5398e14e688348850e22949a89209331c608638ea2c84e8c113431c6097613a264cb0c708718e838ef26e548548c73dc3dc678c128e4dc8394526658a5654559))
(br 188
(k 7 28 0x5903927e2cab2878a50b2ac8cb17e295471456240f51b02dd0f2c654b8a102cc8998fb2b42a4d30ad0c620ca70c21ee1a26392223e48ccf054ab246cc497623608146cf75242a48787b8ab2ec598bf18e094618cf0c20923a8a516547c51149405312a2554b896916244c44899)
(br 152
(br 84
(k 8 22 0x5e94e28438927122234528930c494e7b820c693ec1f634a5e1ee148c49a225eac8be9590695a45690f0a29985d8349264a8ba95922c5a48d8fb1165d44a89114a276ac94636236cae95918209a6387f3924082368797629c5685396e52c1449507f2ac9d1832be46c36d172ea21e93893a5e5341fcbd0db5145d4ac946d08498ab2d634443c5d9432d63191b16b24e9982b840959106318ab60c5b8684ac8b7664878bb5345645d8f722c4cdc91334ec29cbd3025144d4878a1ab249c51ad21453d)
(k 9 39 0xee8b92725e2ac2e8ea3ec918d31964ac4bd351263bc6383a99e1f4518c310a2cc468bd0b31642743909a6b4569d102495a31c348c10692f49586796640826a9e8db09a23c5987da2e6d446ca52c20b32549d11717e2f55511717a59d470be87145ca99472aa2369a846d3f644c488da1e5149e9761222543886997633cd29890bf45ce4852b6a51c4f06da2e3ac9e87319e3bc36cc728e32c59a8627a2ec308ba13a4f49aa560bd2442549d292555750bf3046935a28d6915d09d165244d686d97a1745188d256b4827471164be98134a66442834aea17a308a50722b436ca11755842f52f0ef17a2844a97d3042fdb527aca80a55d42592333c598c30a133a64446d7d13a4ace488d88d14a2cd9531248c8f9b6392624b297d2ea1049185d11a33c5d4952f46908d94231d4b0539221c93d09132cd693518228ce899925e808468ad534d08a387b8ef43c284c727e2ba6d87b8da2d6aa8a517e59414e638db20248d2f1010ea1b44696514a24813a958a51de3888101d2cc5f8ab14e624d68c1254306ae97b2ca4ccb0b4a16b1a49dad221e4ecc194d4d4ba83bd0f1ee33c2497f2d25d4558d317e54c6d887ac631ca3a962ba0faba8a715d4bc9aa3e28e18295a92ac8328590bb14e174a992a3ec3e8ad0722561d4813022886092b1862ac469955441825b8204c316e5188d1662aa4984e9432eca386789d4ac52cab0ca26c539613025a45e85131225452861122544d1))
(br 86
(k 0 0 0x0)
(br 154
(br 164
(k 8 22 0x5c4958239121644ad43059274548eb0bd34c2a2a796614e608a7a0e102aa87d87d967166a2867aa2116b784ba6629cbb0cf0a94ccc71a529e2ecb498151c31c2c9860cf18631c9e8ab4acb39de24e5547f08b0fa5f84e96308933c5f8c70ab30c59c7b9273048185da860a72c42ecc12cc28a588609665541e88d0fa248d894f2ca122979528b81b44e8a32fc61848a5e17e2cec59511122a56b05f9222acef0bb2a259a360871ee4492309d33c224c715529c145270922cc4095917e0f4d1)
(br 172
(k 8 27 0x2650318e3dc40caaae25bcb48369694ac599612742a9532c65746083909212b0ddd73128784e96327e31cc48c11ee41d57050d712c641d2b27e318808995343ed4b07b93a52caa9014cc16e808a71a656ca98fb0fb47c67a8a17647cab93f2962dc838c71f64cca29520d140465993266124458c716eb28b193f3465acaa8d320ec187b9033021645296518661c808d116e4ccb494b11f2ecab05199e22c9b99b0b24ac7790718236c5b8f70cb09d2cd0f0ab09d18667976322588878ab2a42c4265015352315730659caa97f055ccf2c656caa94d18e47d2b6c441d3d12b53cb298715d50cb08fb2669d951)
(br 36
(k 6 20 0x1a42844a8a9014a28cf5a41a49e87a0842c9063bc9b93d20e32c6992b19e256518a91ee4c895a4e2d228c9e8c719e27a959270aa51433c9502aad22a4349c92c47ba1e1b691881a3e112288810a5182a892f)
(br 180
(k 8 25 0x2a255d2b32231c599550d21f6112ab9611a20aab589513d4cd0f0c3266b7867b061d656d4b1532dc33c4a9832aa4f44b94b0d2838db16309943cbf0839862c855c838d30cf4f46da564dc3fb3e12e9f83f8b72b64dc838fb2ce43d47073162778878679623bc4cd071b651d5d063a1e18e538a10b241ca90ef0cf59c3bcc718216454867a0ea18aa8bd18228c5890732229cb581649d344448aa96e28ecf883883122bb8838ef2845984388320e5f4a88b762c1a45f88b16e29c689760eb41ca906958c17e99832cbf16e2cd5d2d63ac618d12a20fa3bc8916226650a1e2aa32ea3a4e8d85f86d942087274c108309730c3bd4b0db244398ab2642cccf0a719e2cc8792a17e5d82ec9d2a42a44d10f17e2445dace0e22e843ca12c40472eccf08620cc88eb29630c6090318e08350cb39b61623ac528a71564dc2c9de44858ccf18636c838a918e3044e8ef4ad17)
(k 9 30 0x16b11f17e8794b12f3ec4587114a30c0c236c990a72747b86718e3ad1708797e47c91036aba1e84896212a998548508c7196879b512f30c8f8d221e47c7d94d122448a191f20e2249e92f0967785546d0a96442c95b20443c2866d8c119e3dc5886d2022dd1710f0f4a690720c22eae8a72c25d8aa94d12f574598c716256c6da562d617e5c45993213450d4b117404618ef19d744d085fa0e54c998f708a0f44094d27a2c58108f93267ca692b16e3bc58a46154a88678cb1d650c638ef152714489031ee0b1224608b117a284f71328787ba0634a6795b28e18e778a792a2c68fae20be1f68f9b60575c469b06162103224b18c71163bc758b31572a42ec50cb7166878c35c4162b8a9a256b78459b68b8614c88a11962cc7d9652a247d711652a43895b51453c678a72ce63cb78ef2b6a588f94b28a2a4a1a0e1321327bac22c62cc3e80528a254fb18e3bc5395b2aa1f4598779912742089508b36c8f8abace13a244a10b35843ec4e8b09ee54881b6a14536c50cf7595710db40421e7da9654c6907f2c22c48f8d30e222c658c720e3443d067a023ec9585d28a41c7786916236c548f748c50c8f94b18251c8397f2a65fb121a6122758a19961967b8c308345c978449de2fc2645e8d317632c618b71649b9511432a26d4a696d2aa2648395317e6893346c21eaa94b2da59c2657f1f616e2cca2aae5348384ea3e4ac608a93620f4097554ad932014489b52562a41e94d23ecc8b10422048d8550b2938598651422f42688d2a21f42e9c5043cbf1863dc28aaa404678c71563125e85d11a3046d3a22ba348210aa0f4a288116216439)))))
(k 8 21 0x5a44cd0f1a233cc8850d0f29a4dca38db20e6552b0c70e45b849a5e604215234bc998bb16e2c44e89714e2fc348919812d25750f0a125ea684fd2b41c19e958db25eab89586790f574c096526e22699a8aaeb229f95516643ca69572d2724c091310a514978c88aa24ab233248c838b716631cb4ac213327e23d691b629c519813222c4a790f2362dc6792f2464489baa216b18e5e8591a66b468889246654a8a4e0bd166344cf26619e9588d97e30c6d90712b31d49)))))))))),
(br 132
(br 164
(br 118
(br 131
(k 8 28 0x10e65a3e819190f648c9595911a4f4978d715530c7517a3dc24625c4d95911a608af27a4bcc70f713a38c65b0a2ac6788b97e0da204469bd30a634aca8a5b42f43dcad1945144f4892ea35c9c8ab14655440c9d5940314f4752844bc5788d13e5943482295611a4489d14217ac28e32542bc35d752aa27cc282119e3045e95209d4bd4d06184999e8189b24638c1a49c98e1348b88792a10659c9c8ad13a1d44d933186aa875a5616340d4b15524e4645389510233ca30a31421d4bd12318e7b89189f35c444b584d2aa5048b89b12a24c518cf2fc2b44a88f15e24c4e95606933c5554d1ae2f45f8ad2a4b5)
(k 9 28 0x2c25ccbc95b654c69471ae25e3ac5a8c332a2f45142a9ad2aa6987ba0622e35d5d2b44bc2b51f504585590c349c314408a913a2ed2d12d18a8c97d07b95a5c46386d38a1f45aa72272b285a8a18d3254a09232fa654619c615247c4bc548b320638c9d95a604c297d2b2584a0a7a2324dc2d4ad25a4e54d0ad14f17e4f45d8c32064dca69232d412a5e8c22062d4c50bd1f42bc569c62ea634ae9651021ec8d0b512f30c9d09d1032d52b04a97a11a628a713e1a45905aa7a5546289ba060f671848cb51034f46d91e1ae4a92b2851111121634c5f9430c5574878d710b3ac5749e9ee49c8c84650b0fa5b475939286ba85e93959433c5952738c1d52d10312738c204f72662cc6b92d2ea31d551195340745085d02a18c9687d15a1d42689d2242fc9592f2a4a312749d0b276a38ad30a20d3d1162ec5f8a917a2ccaa86995545c2cd3309b92738d4312f3ac31c534b548c26e628bf3dc3ac4f8bf5144f48b9b626e4bc2a56528a36c91a1e33217e2866389d1ee7146156d2d41a86d28a2a49788d11217a444650aaa8a2a8a289228aae88185191229c7592f2aa2d4c505518a2ac8588d25e3ea562ae584a186da565642254529a2ea918451bd2a44ea5a0ea59c2ccb50db27c25d5915752c538568b52fc25c5a88a2aa108d31531ac5548b9ee1946b4a989f2564ccac95528213e32ada2ae268568aca862a45589f2a65a44ba8a11221ca189731442ca18caa8a564e69c93329f83ea7214e2a44eaca08120c538af27e12e4795513a31a5688d0fa0db2d4bf2da3151113906b51c268ad18a4ad2f47cc109f1552ca51438d1f2864cc2f4d30e6182598a31651465544a98e1112542e8a318262863a4617e418bb42c36caf09733c18a2b4ae8ea4e44e8bb085a3eaa96529a18a3292312314649cb293918a1b4950ad5145544f8bb15e2acc740c2ea8589d15a5351910312f47c918c527612a5f94d28a554619d635ccb))
(br 136
(br 146
(k 8 29 0x43c5f8d510f4ac5195729e41ca986192b51c41d3b09f30425e958ee50c3ed3d1a61f628cbb13f176758608a11a63acb194d2fa52d330a714d27cba85d2041969599a0c127cad12b49c3352313347c19e7d96609147c4692314e13e8794720e28c679c620e4ac9183da1e47c204bf0eb21c33ccd12b23428ce307b1846a8718879226288389119e698919ae638b288d0253049e8409d61844d85094e1763a8bf10f12f2ecb507b16a678a78e32563ac9e8fb0c2518408cf32cdb0619072d41465097647c2ec1f4a730450c5096f23e1844891a20e25e618b32aa52c3a8612765684f4959433043a8cf1227185d92b1c6638304fb1433ad670ad16633c5a97e1421464890f24e5d4b79550b323c8f87d2766f45a81b42491a2fcc11434fcc50e327a6147583a9021f41c8a711f5446786096a43c5f86136cef)
(br 158
(k 9 24 0x8d02c5399727621c654630c520e6184ab8a33c5ac2119616a336538cf1d46735a2c29583b15a10766c9513b196628a395d5643bc678c319635c6d8d35ac30eacaca1b64ad6f0db2fc30ceb4bc272978fb2de2fc9f8c52665b4b59074dc41d8505eb4a244c28b311a304568d293a24c4d19530a7192b16a9f88f12e4dc9d98d32a544998eb2ae33c4fd631060d65697529634cb2a162562d442c81a7e1de9c8979d65743ed330a159425e6295e0ce6b8930c768c9d8d32de2565f9852ec2764ccbb1822549582eceb5acb183d99e1d6a38d30cb17e25455862966718a3871ac6ba85acab14e244498cf0c52ecef0c71572c6858ef11a4cc978d319ecb84fd63042838718fb13f17e8593b28e41c7583a9a64bc6d91e1662f467cc71c634c668c11b62047788d13a268779ae12a3ac7795a8f84bc972ce69ca78a99671444bd571954dc6546295d2da644468ad23e6144a8a135c4e435cc55f43ed4712f17328e62b8a15e51c8595368c2d662ade34c4dcb19c54ec234779950bf2f4ab98d1d62d46d8930bf42c23cab8eb1a651ca9a3e28ee28cb0c65f5750c35342d434c34ca10d61426d8cd0c52759b07b24c2bd6f0c32fc23c6516b6146590b33c1b69789714b47cb79631634cc759475951b)
(k 9 36 0x4a9261425a8ba7144e42d1220af244d50690b22849f0b530cc514b2b42542fd792ba6346111f0c240aaa2f4468304ba98a07a508c12545a98d35223e6a48593f36c5d9731361969585650b15951cc18db28c2d4baae22b42ae63ace31a8b84acc552d550bb46c41c71a463a22aabc91f56c668779074bc75071a6e2ec5f93f071a3e858d713734c758af9f627ead8a39460ea9585e8c22566d91b2464bc669756541aa4084a97a5d4554a118a0cb1d4af1a63342fcb50615c4256aa8db2ed510694ba98a36cac93932a5755531a2045e83911a46c918cd0ca2aabcada0ea114978bf1861745987d0da35a348611823342d4ad2a21946a86a90218a718bd11a269c9061860b2a1145786d96a29625630c4531436c32d3760c13e578569822d4750cb35426c9d93f20e354658db59c47c43c65a565d86592b032032608c3176354a35548d84aa461aa978cd27428cae93f29e45c6b8bb1aa0cb176aa90b30a2cc5e9a509f3149f8ad1aa53c8b8c71ae959072465b466afa069354cf0c108f9c641c750d23544e8ab186184a78812a60db50c838c316a9388bab6286858cf18a22e8186d19a23ea388d25e1b640cfb0cab29331570d748c839392b65bc56ca38d31962f4608ad2869384fa662aaba8cd1c60b549c99aca1854d)))
(br 145
(br 146
(k 9 27 0x28c304a71aa3ec6783295225e1c8514bb3dc1d56314741c2f260a1e1764883a9ae1129581ecd525666cc50892b43146a9662f23081d6519522664fc2bd470d51829c8699661a4f713343c3dc9c8c5276a58bb8d515b3144099128e32ccd95318695816a7bb1a02516a28d8d2ec4cd791421469d8a79a62a666ccf0c232cdb5f415a448d198a4b4cd0c70a934c6d9bf35a2cccd95318632c6793b10f2761446995b46c36cfb1473ac66c1450f38c2ba638b541c31c6999a15a30a9a1424ac568c523e142598d520e1455113b2a4a9b4628c698691862bc468c114329e26c6590f1f633c6185da5e448a70a738c25e54a5607429c8b27e0bb08d0f654855224518b50af34c0e4ab14e6d83d8ab1c629c5781d1024ac9f88d18622c3a9220579ee60830c4d91b2664bc7b8c768c6985536c678ab8ba1a65184790e2d42d475046952488a71341b65d93f1562d46399a0a93dcad0af15a4ac3a8cb12230836c5e4f7236d18a719e3345187b9a630c9f96625e43c678d723e2d55113b19e43c0e8a314e35c4bcf731571)
(br 150
(k 7 22 0x60854822c9d3dc2eda30fb3044bcbd354c10922f43d88f23e28c6596b1421f6978cd1475d4c512f2b42564bcd534c2b4e31416142a46a8895149c8408c517a31c8b8f72be2b43152b27e18a326a28e32ae614ce9392d68f89d146b885c4cb1822b23dd456f41454d)
(k 9 34 0x47b1a60c584cf2d646c658e2a161eead8e337a05135435d2f1d62ccc09aa55c669f66742487b2321a34bc5995b2165046396330451c62a6e43c4ac9bad638c4dc644d746d9512b2960bb2d67b9aa2b68cafa23626e6aa7650c354a1862a5eac83dc7192a8387b8a306bb2a30a7192a5689790f30a35ca18ad2ae46d790f719a51d39038d79302ac9952b65f4d68bc95b216b193915aba85488396a2f4354c510e3042f25652f116c997517558c41ca112b38c30497a1e4e42244bcc32b4314cb04a8a14bc5a8bd36c0c6958db1765ac5e53927e5d57d1071f6564b09431962a4598c312a9d8be8bd1854517d12f6545e48c96130a4aca19755744bdad08f57c3543291b16667823c8947c41d4113725650c5db022f2b5842d8d1843544d2722bcd30d486a86a98ab094b35a2c2ab9432b25acc09831075e4505851952b451c83aea5155d0c16f4504d31951848f9332721945a883afab681ee839aa2661ae5d81ecd50cf41cf715f61424e7b95e1468ca0628e4390f07d9aa4e4569591d643c578cb18633c9d9470514bd3f0a30bb3dc8b0f72f44fc999660af3549caea21e3ed0b02d483a6e43d7931c304db0c738c668615341ee9593705ea56978b084aa5e49d0323e46cab94310341c204b51b632a5149b91f35aba883a722fa354b315ea8850c22c5d9eea28c98954bc628514bb32cab869ad64fcd498135a6742f250cab96b17a315455b4515850c55f403a268c52d447d5113a18d112608bd25e6546293734a2742b5852a25f4ad9472324783dd7735a2bca08c329633c56a760068d8cd1462d62a22a29791223e628a323651cc0aea1d571)))
(br 133
(k 9 33 0x23c3154b09b91e9e8db0b29031de2d451d4d21e4798308f34c7da5e1f64dcb190f49c2d48da864cc24446d4747c958b0a5a12f3142e8a91425b4b896306717e3acb0a7a43c998930a69572d42ec8798a5d4314bf24e34d1b1274b44f4a1a565184f51b2ca5d493b0a25e17e3acd69591746387b2e243c958538bf18c4f8b32866744992a0bf4f451c12aa3aba47c718b317624d950d34b4c28a112d55c40869ae25f45754329a568618c6847a3e4fc5c56b0ad5d423d0f4bcb19190b5a5e959652faa28b891f32a594c797d2b236c8b927554584a885151f2b43a84909117624cce98530659cb689723e43c1a955314a097d2360213155d12f24e46cc28812ae4648fa7a1525e49e89d36c29c4f4c719e49c8c893afa5657505ad3d47cb893f21e49c514a113a555650a9534cb11f2566d89333aa285518a23e31a9587d56447dc50ea5fc5155710f654654595454644fd8509f23e58d7519551c5948f9715ac595ad12b30a3ec5695732a3bcbaa820c55157d04512b5156d0559ee4e91b17132a664d49852ea5b48d94113a9b86da9a23629a8789322e47c9587518a5a89b9431de0f42a8fb0bf4aca397d2da5e44e8752362ca5aa6616a938538b326e5047b8bf23e4bc938a391f654564b51452c2b2863b0a11e4bcae8cb31a514b18ef5d45ad331654645944796b20c28a5394755c1025aa9a0bf2ec2fcad24e51cab97d46d3d049d4712647d752d636cac84498e5145f85d152274a68454b4c1096a3e25a5f8b1a8a33c55d590cb24c5546389d4ec9f8b5a6628c08b4b4bb15a51d190a31715ad4317525e4cd650ab26e9388ca9a3dc47cfb04b57433d1b2fa1455bc448c72ba0a7564c51a351cb58ac92d34c51c510c555456453cf72741d46282893a678315454ec514aaaa22ae5857d4acd5)
(br 139
(k 9 30 0x4ea0e0abaaa19cc595367cc1895ac24ed4712b0d52743093f5ac4ac3353746c04eaaa34ca093f27649cc13348dafa2aa1a66a9ee11e2daa3a862d223641c9520427ea19571572869997f2fa604d2ae21695acc7838d434ccbe961236b284656520630ca0a5e1332821dc5e895afa6549d91924e234d296125e6091b2da6d84a8b2a0e4bca396d0bb46c554ad155354b09714e40db635330af47c5d899a864ec9f92726e4e4b88a11742babe9952e228e9b8811b659497aea09515e2fc4aca9a864ec50d752fa23eb298249c5d52f175284ab96d1225855939210e3046a8ad17e1749588f8ef28655cba94b2d6b8899b2a2545aca18ab98241c2d699aca28459d7d2241a67b899a3e54ca190319e9788f85d9822d4db16105d8b50f621c1289a55caa895634baab21821825d82e9aa628b08a10cf41c4f89712a614ca8d515a2286d95927e744b49612ae714ca97511e724b58ad2cc3141aa99b2a305370650aa314615140ba44b2ae4999352644c095d18d11f3ad751222f450844aae3347186ab4a614e8955097ad633c6693a152275ad18d5645146118513ab08978bb2ea55c778c31d638c5987d17a284c50c11aa2b277a8223e4984e92f36c2066a8c14e52d)
(br 151
(k 9 38 0x19e1d6224678d747c514515593dca889d0f74fc14513454ab27d8aca321d46284092a1ee1f6548ad27e584a69391ae9688c9de10f565270f72b25e46296528a17447cad1ae5449caea1f65655d0b091f5652b14d46c2b28f8ca95a3ec7592b236584ba9394f432c6b8fb2563ac7ba4a0ad2e2095946559ee9297517a574b285c4bb0bb33d0f0c341c204549a61ae41c9b8871aa2545e8d32ea4f4cb0879764f4eb0bb5645749d099a4a3aca1a3e1ee968b2a821751462b5952de4ec508af12a354b88c31a65944f4eb46d6b15d18a28aac896945354ba93916b5949394d40c21e5d89d19a4cc538519f61d66987baea46c3dcc50d32543867d9ae28634c4d0d31466386b8f717e176699aa21e46d970d31f68386991b2864785f8fb29a5cca09592725a47b95727a574ba94324e31c8c8d73bc2ed3f09697646d0311b2b611e6989b946146778d714e2bc878bf0d341c3553f18a678958d715a274538d317a3045f8950fb23c495532661273ed1b0289de31c5e8951aa2bc699033ac8382d50318a35423cd347c3148d8bb20e8c89292d1ee3bcb99272329f95632a928c53ecb395d29a35cb28d520e2f4b48ad28261cb785e92e4dc559572a62fc678af2d62748c85da6643c3bcc710f27a758d30fb40c4952b06aa0643c5f8fb46cc351c5749699d1562fc5d94d1521941467b8a19766eca98690f61d44f9270a33bc3ecc30fb43c5f85c4cf32c75a4a24e4a8ce8ef2ba514bd0cb32a9585e89146449440d7531e2fc6989f0922f434d390e64cca9a3e13d1d45489519a5351b053435ca12044a93928c8f84d27e514b5012a8d96f4f4d71f65c44f90f25650c8f92d2742a44088d0ea24a4f8d293d51423cfb1465344e8b51362542ac26ca913a49c1954321e4ac6b8a196a13ab78cd29e16aac9ee2e25045c4892b24b44a89d17a3e83190328651c2044687523c3e9a525a49ca6aea266494c3304db)
(br 160
(k 8 33 0x14324c5d47d903664638d349cca9633521aa6196951c558cf276302c793f1274dc99893a0e15f47ccb1075f430dc911f2e250ca998f2d241cc09852fa4dc99aae18d3544fd555b43dc554c5392b582acb598118e274b1a0e042c286b98a182618cf2764dc968839960ea3184d266042958bb4f40aa93a2ec46889304caa3e4b4db1552b2127266aa88d17a8f97d67411eca8ad2fe6f4959692de6a4cc99d31a4cc6282119e50c4f4cb1aa4fcc2ac2107286aa8aa94749cb0aca57408f4f4ab92647cb28d713d16547c9d99d1aa174baad630a9b9270cf57c28c4a8b28b521c2d4ab17e3349993f2562f44acc511f2ea2ec628cf27e58c931aaa386092b24e23c9d8971764cc9f8cf1de50cce9b68d89382d449cdb35ae49693027153d2863bcc295526e4b54d)
(br 166
(k 7 18 0x5e4f713a33c465072f25a867ae232c49cad0cb27c594bb0f71469c86bcbc8fb2d5331193542ec6a8f74dc51c28ec68db58c33d7127e31a9995d2f22c6d687b8e32865fcae9795ac5c4b1b3a31a5686d976928564b51ee878ba9692d65f4498bb2e25655504f4e30a93dc6d8d32362665da4a2f4ba93713a43d81)
(k 9 34 0x719251ee5d44b8ab1a68f8929b624a41ceb29e1ee938554f723e41cfb3dcd499b2fe65c5d871a3e544b59391d64fc6396934a41d471072748186293331a27c17e8388392650d1f122ac83a96b14330c5d0fb5845e48fa6e2b234c758931663ec819aa13a3ac5d8db14630c62a1e2f416541d590db2ec779030b1982879d12c233e9c8ac88a33e594bb95f12a3bc309d138a224819511eedd841cac8db47da516520e40c7790f20441d8f11f4cc599372d6a28c69814ac0e347c6d90f15e28ca79275943087d28e1d44e9ad46449432c305070fb4956316551cc098d2569e841d3d1763ac6954731a43d1b08391b2b22f45d903594878b299e24a2d89d31e2cc638ef26eae8ad060a4a27e678cd1c62eca881d5270c115e2ec758609de23c3ecd318e32d250556744946195abc8638d312633d750928ea3d82a4e31963ac7d99d27228e509031b61deaa9222f42d628e9285e27a5e98a12549c9ea5619e34c5493312230c304ad1260f6628cd17a2ec0c13dd2515a41d2b16c20e9595d43c1ee3045da4a2f4628cb5142369e9532ca27c518608c5495190c113e23c718bb2d643c8d96a24a31a9385d9274f4a795d28a5984b9072663dcce9550b549c8c93a0af3dc698fb2b252c4989d1d646c8c9aabe832cb2a3e3046a93913931c59d3316b4ac6bd6f1395dc272a2abe33c7d93f2c253cbe8b585ace33dcc68b31862d6958cb1a63ac7d9650af1c647c5148f0f72d4668b3236266659b62de1ee7d8619c6be87b96328d2516b5648183054543c554b58a32a61d45e88d0c61aa4f9a92c230c95a6e2b63bc5f8e323e5a47597728646cbe8bd2064ac6193737a43d470ef46571)))))))))
(br 94
(br 140
(k 8 29 0x5794518e9c8213120f43692d035272134839b52d2624be96d0751ee3b46591f09a1642ba9c98ab289ca3a6545954513928a6548e8352362a85d2445159d08e96e43c898b317e1f4519851de31ca296a0fa6a8411030ba4085a95d28a2485952f2fa1228ea7a2fa04a154951aa5681aa40aca2d44a8ed27648ca28c50ba4f5592065741d5395944f56d3125f4b49610a22044ecc284556410e12a8a0a7254be9390ea2a828eac9391ee5a89f08a514390420b4b0a9e9392fa9f8c293d44c27a4a96d1741d49d96130a2ccb689f13d42c65040a7a3681d4811344f43a9760ef1862ed450ea204ad1aa2ca968ae8fa60840939011c8f12e16c338b512642c5d9223bc838b72b21247508a144569c936a1f4d08c50ca174a294a08f1025a965092104128510b53543554508a20e2b25a94313e54c551de1026584786b19624c4d959194594c11071aa3dc690d52b425e5a8914f42d47d0ad1aa1f4a28ef2cd4d)
(br 176
(br 96
(k 6 29 0x216a287f2a45989713e654c2825194368258aa5d41aca70220d45b8f713d14e4a8538522ca1c88d91322e1343692618d11a269aa17629cad0691d413d2350b14e3dc4909314e5a8838478ea3e83dcb52ca514ed)
(br 84
(k 7 23 0x1cc5945110627c969da1b46b0b51a43dd2b23a0b72d44bc912ec3b45d9460f722e5a95d1463b49694504541c570691fc2d47d11a07744c418fb1de4ac8e93d42c276838b7216474969260ed2d44f49116e42cd28bb2ba4b44686a32c1962e91b12641cb28ca0ca5683494e09a41c9b92d16544cd5)
(br 83
(k 7 25 0x272ba8ea5948580d1da314a288d12a3d8b72dca2a7223a5a83aa7a49c5f81d4b536c8580d0a13b49586299635448c5a8752545747d1a41f4268c523a2d42a86a13d2d5110b522e5942892307a49c8e88216e25ca28cb11e41c39145294052638a31d62bc0483928a354328514b413e2ec3a8baa7216e8e8d20d29595906a1942885d5391f42852d14644452892092a88ad)
(br 80
(k 8 25 0x979ee2ec9e92f30a4cd3905da5e7689eaca5b43b5590830f718a4788b14696851a5613344ccb08f27a25c5a8290fe28d2704b98a27c768bb1244f49792b31220e7687d96a49c8b92330a5b51b12d28646c4f91742c5685a875126134c694f1075f45d55d21649c8b89f1de5b4c28c544407f5ac478da0f64f9470955d4b28bb15a1340905a96e3dc3e8752caa889691112e1740880d1162d46289508a134a88550920f63e94a107314659c525a3b432d2b1f625e858ad1076242dd5108f3bc31d3d2caa2825ea28d21da529275340ea3dcb713d31c859170ad4ac5d4ef1262ea4f87b87d5451d)
(k 9 36 0xda444514c3144c505206546d30cc559c338121fc498bb0c56344584a9da474a68a515a2d41768e8ed0f615c1ec62cab12a29445cad07f2fc2b46d0ee3ec2fc9308f27c534b30a44f45101093e2365998a3545505517527a2d46d97d14a26c598d531a0cc7b0440d61ec1a8952da12aae87f0c559c8e94d024c68630221cc368ad0f40a4294ed0224745a88d051315650a513d514d083530a634b291d1342722a8a309b134134a50b60f74f5650ed11e8386d1111366a87d9430f43bd1d0d532c2165192a3a82d4551ee1347d1450514f45d03308f25e48c8d9271deba94624c5d89f30a27a5a8ea2fc5988305a0f43b4ae89a11e41ca50c39a109e614999071f624c5d8352a63aa221463683a8ba08f2d54d15d1f427647a8a2ea36c958bf0666583b53b2b40ea0aa7b8511562bd2d0e61f48385d17e15c9988315a1fca394d28a6a831c768ea4ac1289e8da0f42ec552ba18e9196522e0ea8d8638c310e25c4d8831f63ac5f8b30662946710b32c25a4f8933542689193b514c50a315a3551d0e424432c22d072264f9272362365985d9aa25c234ab2ca20e5153d03592a2e89b93d1f61947b91724e4ac1e87511a57826876a0e1b47d8bb0ed1d4b50d507b46d1d12322611e9786b0aa27c5985d4b41aa468452fa1747691b04d2d54d17508b176628d525a034a68b51f46915d18a1654e4109453b45d83d0da4b4a687f09a5b86286d0ea4b44688215e0ea4f4b525a32ca289698a24951)))))
(br 80
(k 9 32 0x8f9070b52ca41c52d591075342ecfb07516a7ba522969588f90748c1de4ad291da8d90b1450bb1548596924e124cb0db10b2948fa221764dc9c89125657496946518910ea1a4c69831f641c1096f0a356c8f9c53621247b92d012104d690b1da594c51454741541896523a514950a2a3e27c7694d07f4747baea06287ba522950726e53c7d9692a2252a6a8a29a0486299646c23c5b91b2d4108a309116a8881e86a20e315650da514c28d31766946196525e9c9950122043e9890812948d83ea2242c3489157425e45cc095131488aea0c5545ad0b7474122ae86928a4a8949dace85a41a455cc529a56cac8151029498d26ea283e8c55444ad9506a18a4a88394a272ba8ed2222e852cce8b71023ad451962a448887176694ca9a931a5d41a6ba8ea30c7683508a44c5195a25219642c8798a5944a4969332ca51862a365348e83bca32d431c3150f26c5148f9da17618a88a2e23a7b8ad5b44742ec174b72462349582a95a41cb697d0b720ed085b8ad21c4bd4b0551b62b48399605d4a456aae2d276a8a0bad88910fa6344a5590455741a97505d1d4514a512a1f64bc2491323e46c5187513e244ae92d314314ba896ada475110838452a25acae88d624ac8591263b4488a512a1d49991325ab2b22031d954bc29ca340c999292764ac228b317631447ceb0a36143ac4793b5945a87b1951d65d4598cb24e59c498a723a314b70b51d62ed1b07b11e6181244bcb529c5d9f62062664a9a623e3150b0ed1f649c85a9a0ab32c818910b54bc8f8ed0a316a5b9752363ec9d87da8e2b64dc47d753ac0c71fcc512a958499a6122a6a0e23e40c9593325a4ec41d2f27e3ec8588f91ea28515072b4474249953a268440947226174a18ed27608fa3a9caea42c5152905ba8a5983488a27283894ab21292b59118a25e5a9813dd3d)
(br 200
(k 9 40 0x354a90ca1aa34a8a5d43e856aba2541a8750913144a59d1454741a48788e922b28368b50ca5743e89225ac08314269172ba3b4c4922ac8244ad4f4634ae98216d1851106511a1142a9692da6b4c49950a908ab28499da1d4ba8a2a3a0a92b5290a72462344a4ad2b2304da8650ea6a86a93d2caae80b72d4958d319626c578bb2ba9e8ad2523a8d5444574348ad1da27c8796704a1d4318190615148f8b51113044f55925443cc50fa15a14e6a8750fa9688253c8392d2d64ecad94336a12f594b893b22eb98a32366a8bf08a2522a848b0a1945a8308c5254252a2ada1233544996b1b62fc128550ca2d4210a92522552b0910d43dc9492f35a654878b71f6134ad12917441d7d0fa1d4768565450aa28cca8c516a1aa488351821f44a971674234568fb2b66746292d5742344912d5d40c2a29654742b43a929236124608b518a7786a8c50fe11e488ed12e2345aa2615d185111592ea15a8e95d25e4b42ba565854aca28f718a5945d86d0654a4348914f41529491d27ac08b22ea5149185b8af0873dc8f86d0fb3551d09a44c2343a8ef4a4234bb0932463e8959da31423e8eaca2eaae82dd4529551)
(br 236
(k 8 29 0x2da23a2d45f5110a2304468953429e84ac814a4ca989029504a882eac29414e45393307d474d890b36a28a9484d0ba654468354cca82714be99536a4a45b8350ba6289ca2254440864d6d14e654228d51822343aab22525643a8252ea5049c86933229c28d1d182134b51412b2544953020c54e5a908895917646cb5849362c28b528e25e474569512da9ca7218c1088f0eb4bc7d90b20e46c899c5362ba88ea9a14d2d57d0a2982ca8a898a1a1544d69b12b2534188c532a4692d1111b425e628b50c54eca28ad0fe42cba9222ea1224bd0b2666143294d1ee2ec9594711a4b4a89590c231541023cb5205291a116e4a4a68d21ee2d49f8bb20e44c9992b25a3145694d6053d1642865f4ac8969aa25acc93b3522c995182604c49752a416aac92921628a4e45a8ca4448e999302624a09952fa6b41a85518a5a4ba8952a21764a4a68c2ce8a5)
(k 9 42 0x770634e4b593f36a42cd299516b5a44e55d2e215aa08c227c3d82d07ba7251c8599536a3eca523e4b45b49e92d4445043d09e9da2e89e9411753b44e59d25627c879a5139624639110f74745d85d2e2104c097d25a2a85211414a148ca0c21082eaa20c45744911a1b45748e9021345740815a48b92325e44c3093923e1f42935a1134f4ae9816844e52d1f6664c4aea1a14e4a52e215aa095132a3a89e98207d0944795725e0d4888653020f41884936a94813d59ca090f2da1942923a4a4e2852a3e12a1948eb3a16c6129e3ec4690b1021390923dcae9af4f4898ed25a1028f8211f6234529515d412a244292a2474948210623ec4784d0da23424881024228204650921d4c15942889e952033982474b297516620c28a7a4e44f491152544a096a010e518752442445507a114268650ab2da5047d01e92265836b3a07b184a54e4254a086b16647c2587b1763b48892d2dc5d45d0a3124188410a42456933225ab89812a24a42888d3144f4398771961ec32857a8230cce84b07a1544392b1066848791d38a0a7474658752ae6b4ae99d30aba8492fa59423411a7b92a5742547b9a620e538628ca47c3dc62a261349fa7218a3684ec839972fa504a31f419c41c8993f2542a865083a723d83e8921465b98e2225d8a0836c46aa22dc9f9471767153d1961b45056d20e5f4b292e2da0ad57446a8247488b321da51ca09a10c5444674888aa6d457487b0a6542ba9cafa2ca5d53b10b2b4910659224ec2485d0ea2b45b88f4b45b4b295d2821757108da7a4ac2297509a3b42ca859751d45951d0f73ecd08b30954442e8888ca66423a3aa3e272b692d1411da4b47d1755c4ce8bb30411127a31c5b8f70ea3191f122ba8ba95a23ac297d11d5946090709a664969020a72168e92d60416aa09524a459))))))
(br 84
(br 146
(br 148
(k 9 30 0x5d8d7594a13a216422858ca131c43937166694ab83d97b0b52044687d15a11431c8926ec09b112b32c296c487d996aa85957b21e4dcb79572c62ccc6a3e27ac2855d67112a688fa8a0c7045204a10db2cc46850a5605456831d3d1646a86d93d18e658a557423e36ca12aa51c5691b2864ccd89451731749593b27a55d530891762fc1c88116e2b4be8350b26642e85baaa5149e8a70ca294d891f3bc1551f45a9420e42885914a08833263aba36cc28cb33a1742254d23e3549e9b107b15a354d8aaa594ab86510431231a5155314e194959c9362b98cb30a14216aa6ace08a5bc3699d0ca2948d8892666c4ca9de18928a2257335a2957d27655c9ebb203bcdb1a5552560d2d58529462fac29950db33c514d511a4bc11f5554554c4ec6da7a16e6bcb38bf27623c638a511f2242d86511a32d651071de47d8164425643c9eb1a5946394b05087ade95e05953436cb51123545686511a1b4de86599f21e51c6aaba644d88c1840996a28bfaae38c52838d812965fce49b13229d84ec6d196b28a58b29c650c29cb72a619159465a7a6945985d15a51c91a3e18f534b28a52bd3f0451761f406a5b86391a1ee838ad28431c3e8fe0bb23a0f4839422dc568c117e38c0a90215a3dc2ed830f60faa996a10f5cc418d71363045d8e317e235650ae86a538174a117e448a99aa29441c651a517b5149f85daa628e48c5699933a469b505d6046f5670db6b40a82e95b3ec2b51d1aa29c13f1b56b10f36c4091d10e234538bb59423c838c114523a328b71d65948b1651422b45f8b31aa2ca1884d2d427c5d94a1f51f0ae93e2842049f8ca2b4be92305d094174b706a19ebb8d50db1ecb29960894f4469a52ca578639071c626c5f8408b61642044d07b224b28d514a32c578ad13b14a2dcb355579)
(br 151
(k 8 28 0x1122ae578cb634c196f2b631cde8268da2d46352d2ea47c4fc6d8a6a1e3acba89fb221f634ccf14f58cc788f8b729c53cb187d9434fca68873dd650638fb31a269895140874fc304db5948991f29e34c135451d62b483aa61ee43c6b9071361fc5f8c129a1425d8a513b2246a95708932c3e8a72c22b55d04725a16c3dc99856a5ab081ab326a4ce97532a6242344494247cc89de0872de2aeae94715ec69954ac2bc5b87d8ee41c759130af2ec23c6da7623a658c68f75349686d88d14e2b4968eb2261965d8ca9e8ab9f652cc697526e5eca695d286658659ae63c2854724e1ec5593d33a27e284f70cb1ee5193b13f41c698879d61963ad1314547c3ec35cf723e2943e8a30b729c284b50f730415cbb13d3ac43cbf13b23e1fcba95724e25c4d96321e32c6ba266d89d86ba662fc2ed3d11f36c1988fa2626c518448ad28447ceb3bd79)
(k 9 28 0x878469b652c938691461d636ccb11f6345797529a2cc6989f9ee21eb08594db54c19e36d3f46c2c25144d04d604319f619651c57a5617659ca68a304d2bcef0b71b628cde9751026d47792b2a627c4c87d16a114b286915eaa85144d15a28cb28a70f65d4a10a103d88a678251d653c34c6089915a54d1f1531b6d4847c95a669f87d9960a11362443d8990d267a361ee16a8f8bf1462b4ef0448ba5d42681295a5786d8ca9e87b93323e3ac838bb2262e87d0ca25c5086d04d2042ec8315a09a358a99c60fb2051d07d27c33c1dc9f7241b41117d0b7135910db234195755e45c4ce9561ee3d80e4469761285d95d0f708f38c9998e1b647cbf0f758c3d8bc8bb1c6698cb0bf33c1c67b8d349c2fc8f8a324e58d1b1bb2ba7586d85191e32cfb08f9c6a9aca09a16e36c8f08d19c8e8ad1321ec4f8ab04d47c114c104d52c36c253bc36c7ba5619e17d5ad2b09a44c3184788336c6051f15a2565d86daf618e63c59ccf5345ec36d1d1222acb1aca16623c4c9611161dc5ec8315a5b87baba19e08d3bcbb54c5746052b15a54d911630f72ecae8f69e82e8594c11c64f83299e11a194778bf11646cbb2a62b41747b08f93e6582e96e1222dc134a320e1eca508f96e28c6588b2363ec60a3a0bb4fcd515d2aa54c2356103b9ee2f27192719e284291710fa8f96531c894ec32c4742848d1aa5c418e33d7927e41d3b0d22de658e3134142ab94b226a987ba560a155c71895a7632c558990f612855d8d2bc3dd2d2ea0a69aa3b8af0650da6385701a2942dc3d0a332c36c7baee1b6ba9430a51aaae92d0db1ec09abcaa611a1eca12248f811f43c718cb68cca92d0a24ec699891f66d9b551523)))
(br 106
(k 9 33 0x5d41c84d3922563ec8991f10e0f4348f709a2ed652ea114594650bac89d905d554409471552b52d08715a059644ce88b224ec9471910e491a8a029a82595551915748d84a6245554d05545319e42cec8a726e734a29a1224a6a3a095514255413120e4ac9912cac28448a092a42c9988984a3229690708d5348f9d931256422439342da85949991f0c11167b88e94e10e8b912112be83915543cc49595b40e61b42512a024408211320d41c95911a0f4228692740ba958c88d21948e8968da15a5988d06953414d4114d4bc5954509725eac895aba2da3ec08941362624ae8b6b02594c89454fc25a3684698e1fca305d11a3ecae8a508a0f4368b5116274874a412f6448d0da18e7b8a313a15a89836b6a5f4c2975191554328952ba5348e94105742e92743ca292d0be5f453043926538b5a5e29a918a2b621551ee674678a6074b3a8207bb3a29a762aa2aa8f96e28e8b844c9d92323e1cc3f8c991325e6445f14d032242744504d2d44100bab68c716e969a529a2043297d2ea134a28955c4ae89d171614188c2aca0942755536a0e419d514b6955634858912ca1143288113a6848eb62624ac852096a664e8a299e29c2784989d42caa84bd4551c21d1d1462542568e86521e254488c73427b84ad4523a1ec2e9071322444a9372260c4329752da31aa69812ba0e42511d18e44c3ec5cd134b49384999642cae8969934fc3eccf13306cbe81ee63a5a5b87d93f51431d0f0c741c4fca70d722640c83a2e29a19e96945216458474bb28608e638d315619e2ed452e62b46588b8930e65749792328e6b87b8d712c174654ac8912d2b628e998cf14735c87945595611612ea1742b28f93b0cb4bc31caba0e2ce41dd50c748c595755144a55d16727e7b82551d554a582ed2f23a22c9d844a46584a594d2363dd030872525988190f28c5551311f27579)
(br 90
(k 9 29 0x1132dc4f95512648c859170395d4129273124ac256639da2ca3d80d26396e9488585d8ab4bc359172ea0342dd291661f4cf075a7a8e8a78599274bc9d9072ce2dc59893216479751de08733c8397527633a7a62441d2922e4ac4aa3625e8f88e91f22e44c9392b2aa6348d8ed6741ae5147d96e4ac819070b298e4bc3d8b34a431d1f0bb46d4310709133caa8b333a624529751762c2328950c71a43e80a2b091e1f4d714d2dc2091f252a080d221c358a712a5056105f534b72066d85d8b0a362c25b9070d24ac9497e0672042884f503282368b289a1dc5f8592ea254a311f23a0fb20e5b94d0cf49c899912b24ad3d14613d284bb07226c3e8bb91e1b638c8992b11e28c2dd1f2fc23a5b90325641d9d0ed6242ed0b14513b17655c95a7a1fcce8390b713423c28cbb2568186794541c0e49ea3e9780c433d750a11a44a89b4f4584bf23e134cc9c533a624b8a360fe2dc8191f1261345d945504534718a322e5b48d91d1ae21e83851469644958650c726cd88508b22fc8fa522e85b843a06194ab89f27a0f65f95a18e2fc8f99116110725459883113164858819ae1812822ca3e28c56828d812820c48397e23e42c8eb522c228234a369e88f85b91b2662c297a7a282aa81aa9a1f68e88159499)
(br 80
(k 7 23 0x16e2e92b12941c5687b046ac2769cd36a08ac28229665b41021ecc88ba1a4ac94d12258436996042b2a8a28a0881025ba8a32c258ad0ee49c518910b2594a6aaa674ba84a824c7b98e32c8584b2362e8b310b08441cad07b2ec6792929a9e83482109a614b28a713624c3f91b01a0d4518770e6244ba84a2244e87d)
(br 74
(k 9 31 0x1744c8c10c48f8af2ea5e431c60ac25e4558ce2fc698978832bc2fc5d10b21c95a8e256598cb0512dc2642885d256769910bf1963482e92223e234ac98535a65463937266c081a4c09da6ba7a2948791711f0cea5645c8fa8a14e4684681a5b4ae9ad30244c528ed22454c858ed1965c4d69892ca2446b90f0fa45d550510d21949d085ad62cc6584513251c5b92727e21c979852da574d69552e26248b89d08d6747695a32a918499750d216465824d3324e0b555302226754890da28eae86553d46c8b80aa460945289e89391b36c8b95d112b28608ad47c2b40ba63aea768ba8569da5984493a0a227a2e8a50d25b89e89d1123b58501e98d17e2bc0c93b16632c4183488a194368ad0b22dc1b5652b2614175814f48b92323e4c848c5d23e59418869515410304f73020fe5b8608f724c8d8859962f28f8c0a7e9e81f6318c730a6d5411712c22dd451de5e49e98123e4fcb291227a27a348510fa36c918112f2224a717912f28642c818b3236ba98d3b43b40e8152f20941682ea7a05d4f5450636043048d0b31949f8452b51d)
(k 9 42 0x1321166094d11a46c534890cb24c879471025e4535291f6474584a388327658c2088925227e34a6d94d5e423c3b8a719e46863899164234969760f718e5d8f61962651d09924d3d08f23e0c48194d10e0629785127a22c8384789a2cc11e8f92f27a41c6b91a20c17e8589f22e6443687b10e56856847ac2968b096526415a5d8db0821cc3d88317e30465965164312c893d1325940884d1662044f8831a41741759d0db5c4e296b25e18c3b93713e21e7d88f98e609952ea40c1b660a4633a8eaf211f2ecbab121794bc6da9a11227d9105d38c3045909f1cc208b293d1a422e4ac9f23ab08205891375348e99e15927ab294e1c610267a0e29a5982692227a1a84f85d04a2cc5f8e3282104b09912b42ec7787f16134c22cd729a1dc2ed0320e29c304c719e4685d8db16631c9308eac204a4f48e8932d63ed65264650ad10f1ae2ec2599519e47845996614204970820d29e89f0b2264b75141021fc438ba25c2b49692910e3d8590120944f8859325642083498d252c8aaa1f43b4838968892ea5191f10f174ec883844a5e574a297e27447c83af20fa174bab2225648c6d92f1265d82fd0729a5782bd4d05b2ecc8a522ca274990b0a5a5985d8fb12d22c4b844b2223c2d8b308a27c4189d1025b8598a09762dc958bf13243c2ea3652818e2f2182a3aea4bc6b90f17933c9f8a55942098d0ba24c4f8ca6548b9993225c49194135a27ab68453125f4108a316e674ae82ec3292736a4ad2d0c119e4cc968cb23624d3d5844b4ed2aa1da1750709691b1943e89d2641958523a2b5a9))))))
(br 174
(br 129
(k 9 33 0x2220bb31c58c9d0c33b43b4c51113bc32ccf4bc4ecf709698a444d50ba8fb2d252d2f142294a88e30753bc449a90ed5044a8c52b63dc9d96d51c50c4a8ef2a227ca78d542c0ea294ef55428e3a9ae0c751c4e8ed16638c7ba6e1553dc538c29562be838d7060a26a3863b2a1de9e89c91a2c2bb8529394bc1fc4f98a2aa444a09861764b4bf9592be4bc9c9513226a87792f13e2ac598c312f314ab8c298225a6584f4c74446a94f42c146968a12724f4a08c533d2b1371aa64409344d2d22236c628955846789c9374bc3155719141ca1a2e25aa6895955354618870d62b45395b12f59c598532d61ec508cb29615a9e88f1c6256a1a1635c7d8ef0c341c50d3929a36cbca8a1ee2aeb093f28e304684acaf21ee334a095913a42d4d0753261ee5085da9a3ac6d8c319a26ed48cb19d504a88cf0cf59c4dcfb0c12b52f32215128e9b8c55b428c9b89b8c32d624c2092b3069c97519aad823d5b4b451cc69833225455f0cd2a228c95a9e1ae33c52a222728b85389c89c98a564c714530c4e94d0ab504438d715a08f504c119a53d0748c0914e49592f1962ec598a5314a18529de21c888a389ca0e34cb1aea1de4a9850ef42c19e62a4620ea6883a7e13b41d6913d20e55c97aca2ae9b8889ae2226a8838d319635c5d883abe4bc2cccf1aaa088393745d1b0c118a2ca638c329650cb899519a274ac8aca6e246564bb1de272678b2a5a272518b28c52ea48cb0a16216958ac99605d96542ca55343151b1374f519)
(br 119
(k 9 30 0x8388bae615a6698abc94d22623cce87192b4dca594732a62456843a8a1b655d2f0c55b4a10c29482b52942c4c8c108797345ca894d1dc13925eb99612ea45c4c951216624a69428d84bd0b0894a53d14d18a5d4aab0227a12b58456861216534c08890b2498c126ea080c563cb716635c618bb1b631c2345719b3341b47d14e15a28c450ad0ae958518bb0962085b8bb0f4256b58b322d290452943ac959132e23ba4a0ea44c3e92b2161ee4f41886d19a1f44d8914944984514724a4c89d10b16eaa89592562442c8b97536c2b5290b095b2862b4c296f09a24c7192b68445c9d11218a9490b28425e504756542254d2b206252a5a2722b4488892864bc5e42ed390a512e56a8a264225411593044e46d8992c2504a592f22ed48be8ad6444e45686933a564a888d122224c889912a5acb094322e4bca0a261662b44c89d4f4a68ab92b272534608bf19e31c4493d36a4a52d13922e554a69512f22557517546c44c97937256322b59591595d41425ba360ea1c85e53924c46d7d21e2f2948949596744b4a5314176508ad0ad30c2ec9f1074ac5f8b316b2ac25c5acab2c69e8990b71766785589f05b2b45991b38c2b4598568ee33c6284d0b71d43e8bb0e451c4aca10ee6387b93d15a41c8d94b2262fc6686111631c368719321f4468f62521323b94a2261ac5292f245254ec09913b38cc1122122a387d21e58421ca1494ca83eaa256c244a513b5d46449313b25667848a1610b2b638c5db22284288348aa3ec3687d09a6b4a689114a1852d09698230c50811e0e9863045519e25c3f90721e564a89791665343693a18e4a89da361764ad390528ea275170c39512ec6789127a304ce856b2256451d7532a4b4ad90b06394e4a850a722752f0ad0ea0c43685d8fa38c04a1a4a10faaa93d13a654608a52b22fd2944412627a97aae2ea968c293a60519)
(br 109
(k 9 30 0x27a1112dc9e8a32363b44687d5d45589cb0a534a10c711494816e9e88594e3dc44d170920d29494d28455aca1429584f4c71f64ec7b895a2e43ca084e4b7186125290faaa85589e96ea28398a198e53caa84b9ae4ac658c311644c8d90f1d692831c752844a89f1c65b8510fa1848d89110b32c87845cc735c31d2b0b71244684e92530c3387b15403d11b1d4878c72dc8b88b13a509750c21f45389111a678b08aa84b88a58c24c5b03aa224e89c9c65340494219c4948d8fa075216444758e321e03412923284a30092344952b094a4a28c0a96506a248348a20723081a42a94243c0499d3526449196125628c4687d28253491125514bb11319e1427b83694614644c8588f32a4448d2825d44888892a2568b9660128eb2869292b13a534a103a196558a71252ec4957506d1f42ac8d33a30a2ad612820551b5450922444a9122fc5142762641f4ab1667b8bf1ae928eb22e44c8d836a521123f84499625245cca9852ca264ed125256aa90b0892ec2fc8d9260b74f40ea448c7494aa8bf1251f42dc350522562282aa9a5648b814a8a40835c752744bc918599ee42c9509917e42c4a8d722e38d1116110b22e4ca5a608494c71363ec8d8cb13a0bb4948892f0f6264659852563ed0f16e2545983dcb7226554c10b31323046591b16e558254c72aa2dca70bb1462dc598fb32a274cf0bb2568b81552522242c3a867a3627caa91322eba99a24622e608669268c819d131062449c9231ee24a508cf19a43c558b322e3ec26c26d4329e12e718eb22e09f38d130fb34c5f96e1421424485b1221f4338a71662fcbb0928ee8d86389f1d63ec8d97f2be1fc6790f4ac4b424a449020ee5b90b13a2cc228910771849908792a49851c8122e4fca29390ea43c95923236074bc889464a5)
(br 99
(br 80
(k 8 26 0x2949912648d2514a48ca684f2c6949550f735c7584d1293142551128645c8787526e23c2650b1c61232ac45d2b09a5e4678c527a4a44b88b0d61564890f12f30c254eb13d42c41c41d632f242d110eb21633c7b8930f738c8f13924a6694e12f30c4f52519e5b449976123314968679ee4dca191112643c3343e8631265d89292224aba84994e554114950cf34c4450b10b1223a8539c6518949112cc1d6a384e52f11e4dc4d9631466284941153b44c495553dc41ccf04513b15ce30c51241b44b13b20c0eb4a4718f712a8993e14a1121a44f0ea5d83a84512a22436854d39314a296545c1ee8993b43c4ec3ad231c64c838c75252252929865b8699752ae58caa93f28a534bb95f12a18a8395b1ae1132dc959c6276878a711148c38ca311324629cab12f15529cbe92318a43c9b94529a8585550b2cccb)
(k 9 34 0x5e4a52825348c8ed24a11316e4a9120e43a929052a5e3b4859411ae50c8b86d2522762d8490b2b286927a14c8926e124468bb2324f448d7506a4bca193912f29c9289d91e2cc244a30ea1265b82440a9aa564108750922347d0691220829c92a0ee254a508a0cf0ee929692821245e420a724f48b8c88d22fa8c83baca3098a01d224928528ee0d449844c8924a6a84512ac085287b9561d4b28cf14e2dc216529592aa595911c6534b093935210f24d190933b45146927a4c848817e4c8da33c5392917635c558b33541264c87a14e7594d0ab11e1a44904993e2a8499c61aa5b8a50fa1152d03a88589c92a3485104212448c890899aa9683088a628aa9321da2169193d2b256d3710b1f441c91a4a246698899ae13e41d0f0b738ca692932c2ec1b4b311229c498cb1341124a89185b92f2467b907065d2522491a5625a4ad1921e45c4650b12a1eea294a05b4b4ed0a5564224591264a49e86919640850ce321e42c769172564a49682949112ab08690da1042c93d44416628c48c4fa0e2dc8785da725053b11324c8c820d25126224a68694a464517097a768585d89290f25e48cb08930ea4688399e2cc8b8c8a162549c86944442c2dd3d0b7314cb0750b24a4aa8cb1c62ec0e8c54b4cd13b13d18a2fa898eb22e166ab889ae65644f5390891352b1392dc55ce31452564f5372f25343151912b1dc465650b287b4ec718b313b3ac65a4a20e4ac978751961ee44c4194634ca39171d62568589c9c61466ba46024c890924bcc509f5946d01207524c5590232c5987d2b21152909eaf2132928951664ac978d722e8888596523224ca19552563b43acc524a11271871a2e1c6228b30a335d2d08925a2ac196929290524648128a1a43dcd512331438c7b8ee0ea4f5110e327a42c968d71d6354768a31ee4649929cc1))
(br 139
(k 9 31 0x1a5314978cd1ee9697d14223cca969312276a087696e5649489593913220456b3a6043055713746c164930932ae6043d95911e2dc9d92a126b68969370b0a569c89c942aa89b92b2aa5649789c98aa182c222d0b4b4b994f12a2827b9570d34e46b9432526a8314674890b26245097d1da9d8be98916eaa895a9e56494a8a1572864b52b2ea5acc797319a4bcac87518a2dcc093f644b289c9472528886a8b1a2255c9d8bf21625c34cf731a35ca3888a561aa6289592a1ae1767ba46142ac86a8c512a4ecab8bf1a6978c495b2de52c9b90b2d251cc6aaa0b7554408b3282304b28aab524dc444a52da6146aa52276a18608d327e2ecb28911a91427591118635c55d474e5130972ae2264993f13946c48c952564dc55d452964bc16e758954ec6a8a599e2526684997e1166b85ba2283854ce322625a55d3f1393b46b8cf1a652c5843ba5e5b4ad85da162ca55d4f12d2ceac896a8e13f24d23044982958bd8c11d69b860852a72a18b995a2ca48d450628a524d0710760519)
(k 9 33 0x9c8ada522b67d94f30a504b6865a6e24c859910bb16e3ad2d1135845149ca321164ec5d89325a244a52aa1961dc8984bca12767d8aba5a10f58cf74942ecb189114653c4b5370c32846b850a26252aa8d515725a9289194334c4f4cb0cf42c7588597e09325a53c679ee28c4b8d727a52c698cb17e3ad7313f4ecb3043caa94f1822ec8992d3ac6699119e35d3f21627e51c879632e64e4ab8d74fc128752b6bc84130a674b695508725e34c4990b13ab097532227e9688b22628c669f650c33d231c64f5110d52ce1c6928c52268d8979651a65447d9411ae50c4991b05b9ee9189fa7641c2cd112aa4f49511b0d72ac32c9328e3ec888659a6334528eb23243c32d0b1c62164447b92f14555cac91930251cbf137076a824fca29393024bc349ee43c889231f62444e8a11d69d811d251c65fcb394b226624af9992d254c4995119608214a52c32d25224bf87b942182c4a5228e24a2d86935a52c8998113a6acce8932a254c65ac22543045fa165643dc89a5a19635c5f8f710b4ec335295043dc22525356204969592526a82849318a294ce9572b23b44ec65a529c87b8aba1627689b222168c851833ca343c30d5732654c398eb0eb2ec2ed1313b34c33cf710735c285474bc2ac6a8b09762b46099117e8893e18633c43cc50c335c35cfb02490e38cbb173304142a3a261f69d84f85fa1e21e6b99628e6985387693e758518751564946a94328a52c528a70ab33c32cbf0bf254669910c5564282b9aa60c332d3d0cf27a3b8354bf19e3ec4a8a51569d86053d082565470c317e156928c11aa2951141c13b2fca317628a678cd13e0bf16d810bb21c4ed0b08997e554408550ea26c4396f14e2844e8a513e4e49f94f19a2ec5ec5da4a969ee45885828d2327e2fc4f851a52286859ee17e6187b92335c50450a6e19e9d88599619e8d8858d32c26a86090b3ec4a4eb2cd2b))))))
(br 184
(br 140
(k 9 37 0xed08a1dca9aca48c5187d0ba5e4a384109a1842a98514a2b41672063dc164db2d43489b226b28cb0c2224228b294a16a3e8410ba0b22681d0aa36a134ad0911022b59d5340d723a2ecb52464dc7793f0825e4268550caa685d1022b4312c215a5946d32a14abe8cd0a50cd1760fa528ee32c3ac6594e19a348529c62761a4b502c8612644496114a57a4a1320e31b65a8f71761142c8ad49419e348ad1ee8b85a8fa132669790bb24ab28ed2061844488114a5a4488ea05d5346a84523e55cda8cb04a1b40a9853021a4b09950991aa2eca786122654c8184510232c8d90b594448cd5b453448ab216a16635cd515927cc086ab3a29a3558d0ca5f4959170ea5943693a1d6244b2892a7242c8b90308a2944e9692b26286aa9a5acd496d2fe624b0939132d29950ba6446b5652ea14a5687d0d52ea176528ea0c2128410568c22c85695e10e2646909926607a274a52ea22e3dc8b1652bc0ea57aae3282b4d51cd2944e91229a2245f9430fa34cba8610ea174b093932a2b455052aca638295652442958509d3b432cc5062aca27e498b6a8e154ce9ad23a5ac768db1662443e8810ea2b42e82eb2a1469c9852b23685952f27e2bcc688b26e2cc958998a53bd250892da5645289d334354758cf196334558bf166154328bb0fa134628c71da18a5a031a3a1c6c29c534a18e6a9654e44791314a3144e88111260495)
(br 176
(br 54
(k 9 30 0xab11224a5b98a50c7d8d71663499d2f21d427ca794121645c9c943594224a2a3a28c17e28cc108d4944a99d0f712a31cd50622cc630424952f24628c5990b22e5049b99d06246c499392860d24691e18a3e85189a0c54e40c81533a0c4ab8ab8ee1345194111e5b43e9452d43046288d40c235130152825684fcb5444ac85f8ad1464bc478b726e44c71862a4a13430423cc51d44bc8bb1a30aad85b8ad3dc4947d1255946783116696828a594c12242691b22244c5a9da2063145f8ed25a4ac698a315a08f2246b90312654c518352861d4b288798a0f7494fb08a0d25a982182898b30fa1c82dcd522635c9183528e1945691b21e444da99516a254be95927451459c7ba4a1126a91d0390a43188d1111a43549d10328a5586a92a25a3a892aca24a5951309f28a2aced2440ab0b4d510f5943a91b2221ee1c69f8ab9f635c968cb49424c18cc104a8ea569652228e8b289592a6688e8bf33c25eb299530a5048e92b22215a4f9172065ac85860a8a33c390daa065944996a2ca495130b528a768a296612b0ea9695927499)
(k 9 34 0x651aa45ca18b717e31c899550520f46903bc52a4aba87ba5a03ac689319e42c5951d08a1881906786229485995282614c6965334329320a403d2642288712c4991116e6a8bb00e8e3264b50b2a3a24c718cf0fa4fc858bb2226843041d11a23c5391316f1b646c4187d1c61ecba83d9ee074478cb1aa44c1146a87d16a4c8874942dd2d1a4750b518206a2d8af1764dc6a90b2aa2e83dc3352d21608aaa9320a4ad1551542aa14a9691b19e4448996d30a1143129a1325a995282514468650aa594ed0ed02406091a174498b711618923206504a28c71661ec6a9171963487d1da4b45298a2444480820abaa0895059d06a0942283155528a2a87d0c525656c3549191d53ca188d3426d4c686311e094068cd236348449da1da0f4992b226e3044c91b23a9c8668aa98519aa09c91854e4d082dd1d19636c9c9a12b651c97923062ba8c50353b4ac9a51d454d6504c97519a634b6a821a5132224a832891272bc8304b705a0346590b5546a8d222e9790f2360d4109231261822097d29a2941a46508b93253ca690f236b28db05b3bcce816cc52fa6546a87f14643c5a8a50421d5110755644683055525a3543a90f16a24cc29590fa194468a532a6741097d1547686a9222249d03489691e40c278311146592b17e2b44d8a716628c498db0aa2346385d14a2443e8891342b47b8ed2165049c87729a4b4599792ca1946285518231c5f8a32b213425a608992364e48e88e96a2aa5688ea4651ca683aa4a3b4ac87d1141a4db02b4752aa36c6399d25a0f4608350ca4c869174a281f4312942740912222439))
(br 188
(br 64
(k 9 30 0x4fa9a0723b8750b61d626a4a16aaa86b5114744440d1553dcab91b2aa9286d0d6a225a9231a635c8f95a0751ee5342c95a19a8886109a44c931962aa2aa35c4793724646c8f96a81835028d2523a5a80d1a61ec228550ca674a684d1740b34fd5129a6345a88ea066a84754d31c2d424a1c8c314632d4d15a488634a7a9a29c6186d32a1dc8f8ad23419a08a778cb27e6641a9a516a1b46387523e29c26a4a60809d8ee5a85a99a9291d296d88350c223404999206134d2aca11d2ca5f4391226947785d11a3043084d27e44c8f99514a2226ab920b713b294cd27e664e485d32a6f4d286d0a55443a91f11d5546a8a695a24c8191227648c9d02d4bf4756d04eaaa4a8614b291d44447d553b4304024ad0ad0b347c528a71222696502b51f136818b317e42c5a8c113e6a84da1e11f3044d96b2aa1749b8ef312294918ab1662d45691d0624a925514222a68bf1223341a86a891a9a268e329e5f4ad89533a2743a9132da55559)
(k 9 34 0x3682291aa88335112542542913a3084a98e08a1c97d33a12ab28368952da3145a9654e44e49293e0c21150300c92a1744f90308d2b4628ef0220a42443916aa282449516a274db12519a254ce8ad2062745285d23636caa8ef2246d86529eb28751ee1b685819aa624cc69852fa5ac9196d0fa0f42a81d0ba1349b8c722646c779032aa674c105a8ad4e4aa8452a244c609da56424a2445f94f21614744c7190f31e42cc7126b28ef0ba2ccb598d1255545150330a5f4b691b2463b4494ad16512a8889c8912ca8e862855d392b692b3a33a554be8ed28a2d4a98c508905551048a8a40c4991b2163b49c85d1aa114b285a8ea2fc2cd1d06b95a4e48d2a22aa334929120fa2445f90f2264448591d2a2224469de2689791b23e2545a91331a614be892aaa0841d5392da42c7699d0fa5448e91111a24a3089136cac8b211a40cb29550ba31cac84694a0b266866a260742b4ef13e0cd054b29121126a85a9b60931647d04ec891ee5952515e40cac8932163b40e85d2222d4469393044ea9a12f5949c94514525431))
(br 156
(k 0 0 0x0)
(br 68
(br 64
(k 8 29 0x6f496aca6d4d298d15a25aba80d1aa1f4309690da182a285d04a9130721f41697d2ca6b41e8cd2ae4750b2aa45d6d145194918614d5544354355510952b46852d0c159491b3a1de8d8544d54bc4b4ed29a11d0baaa92b0f628a6588f14d3548992325e46ca88ab25a2a86a91a28a19aaa94a0830cd2ed3b13e1a48f88daea43c3685b8ea21e9188faa232c1d48f8650f7334c10eb1eea28b2aaa35a958a69ad28a8e848ca52b42e86b4c72566aa4a0aa2dc8b8e30da3ac678ef2da3049d)
(br 119
(k 6 27 0x252b41696d2d24b4c888d0cd11a1f4c896d26455d4128a039494c51a4328c511a5f4ad99505947c8d8bea2e28ae6892b6a5d4ce90b15e6a4b496d28229a9684d206608a2b0a1d44e8a5)
(br 44
(k 9 32 0x33d6b28e10b5acab8d71762bc7d8eb19e18232d1f13b43d2b0fb21ebe828c5d9ee2644b8d3186304578eb19e35c7d90f23e4597529a2568991b19d4bc27c27d4725e29c8fa4a0eb12cb71451162bca8860a8230c678a092d3144ad5510b5949d85d0f72dca6aa60aa95112f51449a8e5048e90b35a132a68b70c1614b693e67424d912365d42e8ee1824952304f90f4aca69431f644c6791b0ee4bc4a88793b51c918b733422c6a8ab8698d529cc107725c488d711a0ee618cf155334628ab8b71164f85397623a57857a3619d2dd2f45c1aa9296321e42c49429d1f1325d54522e28a978ce86d0726549185d4b4314910f733424d1d05553448c47c4c8a73dc618bfa1615e87871a9a216658918b74b46b85f8953ac5fc7ba2e2ca9785589f0ca2544c89694613513304c71552ea2822a99133a5b4a8899b2a32c4685d0ca2866292328a1829791b14553447caa8ab0933ec8d94d12d156899aa18a48ca399a2aa4b53740c3142e8af1221d4ba93728622c1966091f09a40d7f14116e4dc969ee206898a18b754c154ba99d2b42b4950c233c4691b29a7691d0ea5d4458ed2562fc4996b0c62ec668971451945785509a28c3e99d065534c12822542e860ada19aaa8a291f42ca889291a11f4944aa26244db)
(k 8 30 0xa331c7d9371914fc8b8a298e3dca39172b655c9b85535a9684d2d2b58a2b6a2ae5b9cd16d16e22651a8625a23ea28fb22650c4b8a326e2444e8a295a28a4c9236145152f13f6a428213eb59aace8559b604151427d6509a2448e89d132054ed19a11328e3ec9b9032562442ea5a474568ea33a514628995443551b0514ab04d2dd4709b54c488438960c73051d13b22c2e863a46116568a308b256a885148ea3e04a7b95119e32c3a9b625a474668a323e48ca9a6e9283b4c119a32860847c4eaaa334568aa982a084acd318a35c2dceb12b3ec898c133a274d51471f622ea197559416ea29b612b67444d3f2eaa884985398e2bc5fcbf21e28c9b87196e35c55cf70cd28a6d84f9f68e8a28a511d5bd2311f33a9788ba360cb13a569da4a94d))))
(br 166
(k 0 0 0x0)
(br 200
(k 9 30 0x1a41b56525e1d49193b14a9697d23a6d42e97512a18e4b41f64caca2ed451753342a8c51452d43e8de9650fa5f4499572ea36ca28cd14a1164e8c50baaa85946d13411f256174658ad2654518ab485289928a768b295514a174268ed0aa3145a836a8a5d43914512a85aae9697f22e4bcd514318cbe91b33a444315250d55ac274bb09a13a0c855165334ba834a3a28a5685d92d3b41aa4e9bd2ea3342e8c524a515551452d44b45a86d03196a928952ea3a8778a2a3e4acc689d19ab48608950da3e8822ca514268752aa5d46292516a2948d92236a07547d2d2223bc355132360ca2d4db146554b384510e44d650c2244968b34942a85d09a25a45cc51554ac57cb786da86694858bf2b644c6a9172069788991d1de46c9596d07a6342e84d0aa194368c5165494cd1a123a568628fa0ea4a92312d266768ba8db2343b44a847c8f2d450cd505d31438c63176132aa85aa563bc9286909a2342867692f16e27c5f8650da3049f8ef12a1ee4c95aa28b21325142644512d3b42744d09d5b4c2955099444a79432fa25559)
(k 9 37 0x12b33a4e8c223405aa4a554819755441e8611032942685a975594494295554b44b4cb2d2408ba982154128c50822aa4e85212d314148ad16ab688e8274811112ca2748b8c21492a08411d2565547538a594968c103aa5a5d4a51515a4216474815acce8550a44a8cd11a5b4128c50c424aaa8b513a4882e856882a081489296d2d224a3a9022743b5411822451b1320251b49d95b5945bc750fa6752511a52c569471663bcca9850ad4dc818ed2fa5d44a84ed512061b67687d9961ee59c6d97557c8783aaca21ca58b5a6e36aa395303d24a254ba96544555088aaa85847c77a2225460a2645c4fc468998952768ea462462548588d1254449d8c11da52d2b1651254748b9372563051b06d11b2d466ada1651daaaa8233a36c8b98512a4acbe8c12765b5a1095aa212a7689196a62856922044d651d4ba83d0da2fc9b85d264d0891060aca928ef33a1543e9412da31456a5a2c81652d2ce40c8b8ef26e4acde85519a08f8cd595252643e87791a17456821cef1b659c819172c642d7506daca2082b49da4a19aad97319e47c3e9672564dc96a3a1ee4a9692822752f))))))))
(br 194
(br 74
(k 9 35 0xb712b36c504286858a11d424da110b55cca8b3aca2821ae6089136c504ab1815d53d09ea169b855d3d14aa988f92714a30507044a827690f12b15a1d4d686933a284bc89eaea4dcaf965122204b190f14a6251b1550cb3b43054314a2dc838a0aca6253f09f2d4608a30c623c899571da5bcb496d15a2944f96b2c643d0b0f62ac5b88d95126e334838ed13e2dca790f27ea989fa4e142b2893af2236ba82266b9a12fe64438d632be564595672162a65695106da7e3ad2b1910c1104ef4f436d6d14a49d1f444594132938912da46d415842246550b5142b2a29912c243c899750c149cbc8752ca2748d9aa23e0b9a220f65094b47c6b8a721e23ecf9030c2294d48ef36c5591b1112caa996111f3dc0c14f5531b65052b28a9c88f8db0b5352b28b732a644b495b0c551455cb29125d4858a2b12112d085a5454dc4e56b0c10ea594c890b564408b2a221b64e96d2363b5170310d24e4939812ca4f5191411435e4c091b2c26a43a9c519d624245191894e4d695924e28c88a46182102304a080a8ea27ab28910c222e9c8695ac53887b021552dc8b805a1627a8c9272724c85acc126e2b4c087d15542c48ac246c3bcaaa22111554a10e348c2aa18228d1927a4dc8fad67b88c830aaa6a86d893a225147790f0e32dc2b48792635c4e5170a29262bcf70cd48c2bc2a8b7222508888b73546308899a27a568b723648c5e5390c15b43ac8191b22e43c778af31235ca1165179334b48c13325b48d92342c334489812aa5b4609ee2d25e5452822f2514d54fc1464c8913b51d)
(br 54
(k 9 40 0x16511133c5f8889561ae56834d292dc818ef12b15a2245089599e31c698cb42c48a7a27c0608cf18e9e8b21d4b52ae044ac99d31250c658cd0fa27414891272224b0a8218e0ea6091312233c558bf21696896842d2d584508912364444445f4b4a566053d13d23eac85052d674244d721e1652845f8b70c23043ea72256a889ea321461469587b29644c438bf1661f46090f1122744f8ef4a4c52523044984ca7232c668a31a631caf9591d616a8988dac640c4fd2b17e3dc4ad0b12e13242cef10b49c284554f4b083aa5a1f44485a9291964e89693e2568c891059504879b60c117e13e6289c9ae4ac699812229687d12e204488b32da5a4be95915a3345aa2e09d4b5231aa0264408415949c93d26e3bcb706096e4488719a3a8650fa2ac598910aa23e569414741124f44d88b01236cc10150d2c88c89322d49684c88a04227a4c85989922e9c9610db2ac32cad04534ca1099252ac82d4558d32524f4a13b41a4288611363b41089914234c250c49290f62d416845304474ad1940b24482d0cb084a08d53141423551d1825444491931a5648105512332c4c8c51b648a8a26e1ae9e8e315a2965945e477a7a2fc33cc719a15a54d670cf57c43c4f9b68f8bc85fa96304f70ad50c4fca1a564b44ac284c716535c6a9a917e1f460a7223ea2871ac219e4887583f85b9c65ac75a3e43c8d855a561eeaf82851b1962fc958d533c1fc334810ee21c4b89b17e4e467961072184128750fa50cdb47415a9486d996584678910d311d31c2dccb15a334a10a1544969120cf2d4284b7112204658a893218e6a86799a1424885a9c616654cad48d25)
(br 64
(k 9 34 0x1252a653ce48991daa898138a6544e97d236684bb94b08925652c6597748ca196b2da0aaa2230463a7e50d65181534cc9691552da5949698d2d250ca685514a9495901b6aa8d731a5aa520ab1240d1ee4b42dc4d1120241249913a1d45686baea33431cb2867aa2335252844b4ac8cd3025a51707519a1126083a95a5b43289147418e5a847c28d2b26e49c3a9813626847687b0625a97524a3028e869156509690553045446689a2442249d15a0b5444d09250aa4a42287b0d25dc3351d29a5a4ef0c116a2b4b48ca38aac833d8d2222b4aa8a716e31cba91d05a1342a9669e85d4678cb12420e2dd3d3125344517e1842a8c10ca2454511d28a6a8aa90722e534535251254a42b4932b26747684d13d1a4a296515125265866975224595111291462522a92d1122523a83aa3a3b4ce92b0ba8aa564cca222b28b8229320ea2685a95a1592d54528415a8892d28a3082a9aa27a6089116423e48d4524e1534f4c495f2ae9289d19a5d425249a9a13d13e4fc42d4d2cd1114d0bb4f448d0f1295144f4d731c2526385da9a2fc699450ad29a859811aa334abaaa16a534528d523613e9292913ab282acc116542c1d4ad13a65822229cbb0a32ae5bcbb8fb35d3d11f5547b85aa9a0ee9389399a43c3049f12924e46c878cb0fe4fd0b1115d46348909ea3e24c2687d3b44f45a98933a1dc53957274535230c1514488a536c47c154554b514a185111111342d88908915a9489113a24c669453bc1145d4752522240c5451aa594c687d18e36c2aa3a15123a3a8a985ac669552168f8f724e6da7a1b615492a522ac5989f05524a77894a9624a16a9491d2aa2ad3f09f3b42d40d0fa2225282a94d08a2689ea8a16a568334290c44a49d28579159137246bc9812d24b4b28750cb3b425a5150b4f43551d17549519)
(br 34
(k 9 30 0x64418a38c7b951042b093a1845544f95a13a28821dd91649285a94124a6a82c24e9255ac6509d33c2dcab04e8ea4f42c941272494db0c10a4222b290b2d25b48e8ad0c22ac92b5211729a4ea321aa9194508b99a42c5181d0d488d8c091f36cd0a7a464592722ca8b9112d4504f70721843348ca4a0ad49496a465146a82bc6d9114f46a8ca066a5a4ac9191d2d23a955111232544b51aa514444a29231452b46a8cac88c89550654b4a693a0ea182328e32223345a945584991653225041653d232154949455642646d855222474928fa0752745a8aa8b51a4558c528a7685148c8ad0a2584d48ca1191949ca5a274aa89f1061f45a8550520c4a509e86b1d4458c63f92707525c95a2252c2cd290db45c45c5507523c338f72d436c66a5a0c48e8ab2460aa5449484d49427c2d4992b419a4c84ca164a44788b1565181a436ccf16e5a8cd2c21272d54d14607f2525a9662729183a95a2ac2dd2d23a0ea5952521c1a545095a2233cb69651563148e92d2c2514ed042c992aa2ed3d1962ac5b84598a18a9687f23a48ca28a31ee494a888e95a15c769591245849d066a4a154248fa18e52942018a46c2909e3b42c95b1a650a2244c948948a20c4750723348c850a4a2ac6a94d0ab1f44e92313d184a287244e9291848894a47579)
(k 9 33 0x3082b4992961969693d10e494be8ea034489450751541c865aa24a48c9591b63b4b286902dca74e4599950ce3b447965216534c88491aa3dcd4859541017a7a3a8ed15545c85932106518b28ed2fc354ad2d42062d4915e419e41c638830ee42cac92325a5147b11d23633c5f96529a4988f10e32c518aa96e0848884924a3544d05d8659165689f16e2fc15a6aa2e194678ed1b631c8912527c6797d2ae24cac9750fb4741dd5523648c7692b2060d62d49909496e9e87ba0e42c16e6da220c736ccb0f72b44a46391d0ad42ca30b713d31c871d431c24a2dcdb2d4224530b723c338cb08218e438b2b023b4b694d1323486da8a124489420a68d25a8bf1965b48884923a5447686125a154d49190ab5e4448fa0aa2723a95124646488850a4a1843e9590578db16a3a896a2e6944389ea6e27a8592b18123aaa88ea322aa5688eafa5b4a88aaab225a9180d29a07492932194cd0ab1224445982522e0aa51426a723343096d0ca20e9e8448921424b5751111f42564dc81a725149e850a525643e97916642c918a3139674b51da6284b48e99926e3b42244d0892dc1163a89325a42ca688759c8d8aaa565140931d5532165684b47517e25ca29994fc2bc5b83a93e2fc691aa13e3287d0692ac1f559504d081dd3d5e4134b30a2a8216a8592d23a6d83ab224943543a92526e4acb68a28ca6a4a688faf2565190ad4e40f7315410772b4448692ca3343299128a25a8c8db2b23b51713d27288828238c7522ed49591596541c896b222247b82506b42c4f4972365b44445a8ca2162d5191115f46a94d14d5144b52508b8ea504b291127a4948d80d04a334a2a3a256564ed264c1)))))
(br 204
(br 74
(k 8 31 0x1ee2fc5ba322ce50c631da2ccce9411f68e8c52b631cc0831a6e4fc5050716523c4e4a52261395951f0d54acb499513a28e1b6a190b26e4fc3b52b32a6248990711f12b49c584db26e3ec24e6d91f306a185b8db3522b42a8751da9c95b0cb16e838604c1a2647d3f11f2265d449d0327e27e8396f26ea385796f2b63b48f860912605530c742c224768d547541554504184d53222ea4491f2f2654c091311e6945289d18a91876965444093a82aa98d2ea4ac2090f2da48c8892f13ab0ab215e3148f98120e46c3159d342644bc92f222464b689d112778a1)
(br 54
(k 9 28 0x474504b2ac20d318e5b85b92b1026a8db35c9b8ef2465186297e18a2a8a7afe2cac084ea5218ace91d0ca2cc3dcad28e11d25668435d65272204d511717434c6389944450ada2e98d2864bc228ed28e144348610b2244ec87535a6a49c9655052d11d1654e4b506aa5a50595024cd519e4bc7194732a968ed16a56c948ef20e47c9cb1218a5945b4ad2463045a89c8591da5b43098127e654448970fa2451d4645057d1395e428e65462ac227e31c759131b653ca9a2215a968469c632ac091d25267432d7d23e26614b33cdb0a32241d5610a156c4bd4f12219e6398d25a50c2fc33cc71b6a389f8bd90f28e4644891256ca1ac608336c4fd4711a56c8992d1aa2445f8c13dc51ce303d9429c81fc4fa3e17e718cf1ee24440a3a1134442ac5b8611124e43b88b1ee9f89117e62aca0c514728496ac21423dc7594f17e2b52f302304a191f33a5f4949de929691ad1aa089ac296aca2d45856d0a2104ca97d10230559)
(br 44
(k 9 43 0x24a244b2997284839471464741a83915e24c2290b2da24a17457a9a354ce8ad1663bc8b92b2060441fc2509a0a9a4a2856521624c778db24425227ca123e29c639172562cc5f87720624cd88d51225d48e99d1a45944dd03464056b1e8ca9a7696a15a888a69812345e47d0c20db4a4658d508d16a638ad13e3bc9585e5652522354d0fa4448b836c69474308a688e9250e4ba88d0c2ce9a904794b2d4534b297d06a1146587d464ed07513e1251aa5a92232a722da2ca92a5a29a03d174468752848918d3021a43e8ed2b6595411651663bc9590b22e654c09ad2522fcb69190a133a9687d1aa2ca4485d2826282bd192564cc5382599614e8f85d12f4e4ce892a462b41d49311d5f48b90b2da4442d4222a391922e32d650ba24c811da1a4a08c53041da52c818db22e4b45084511e714d097d14644ca992325e1f44685d282535390ea16a284b2aea67488995165604448d52640e336c63a521dc8590322e694968352222feba84509a3543088898a25a4485d11a4ac3e8912322b406da4a3a8892226945590322e1349688d122b2a3a266be8552bec889c82b44b8ea3141a844c552ca5f4c6a4a1422e8a58623dc59a522fc518d507b8ea3087d1652644a48114d604354bc8f70d21f41ea3a272488568449aaa082723aa525341e8ed2166d84cc1a42f2863bc9f93729a5b89706a3dcba9470b7494478ed2064ac40cad12242c8e8349655043dcd51391652849909928c132a097e1263e841ca129a4088397924a4acba8c5142c096a15a2864e4ba8d50d231abe8991b54dc5793f0a349c6d812acaa088393728e7683a8c332c225950cb474a688124a644bc982aa8252154969b125630c858cb06a0fe4c83f8ee16e298ea40c7694733a41d5529a2041e8650fa244889411aa30559)
(k 8 38 0x56a3a0b716a5ba4a0545184509a1f43a8349966c444844982aa85a95a734555b51a537a63456b3a4fc46a52252768bcb02302624b490722e305751295b432d031321945288e9aa44431c16a9483929e6d428481b5a206c68611472957909a6941759d2da474494892aa24a264568652ea658d69aaa6823e3046baf29294f0db51c468911320ea4a48884d01a234a12163b42aa5aa9a474819a5169634ce96d22eb2844856a9a2946a93a1330b51b65d4228ed09a1951134a594295270b524c9798925228465a9a08e8a5142bc989252a695b31c9f8baada45c958768ba1d46ab9208905d4a48b925554b29111d65b448a5a12f534295750ba47cbe92323a30451c8eaca24440cb51da1d492a3233a132aaab218212f2252915a174818529422645552d2325a5a9))))
(br 214
(br 54
(br 146
(k 9 22 0x1b65091f18e0e4a197b1c64fc164c10c20b333c55cdb11f5ac36cc716b23a77856a5e2ae72455d793425dcd19734ec4755f16350cde865846a3e9c825cbcaae61c5e51d272272cd9a1077afa34d812322aeb988f8c557c45b1a2725dcca92f3022fa8e8911322b46992b11127647d4b2beb3a7a2c60cf272508eb2223bc608189c61de47cad19a25e628d55e48789f256a982691f33ac488985b9c63dc628b585f9669598716b11154c9f111246c184fabe21e0cf2852b18954d2916b674314cb18d4bc47cb71862643b16a1dc959891c61443344c9733dc4f86718d1f4758bf36c4444a44ac471ee50858cc51c68f8ab95a23a2b47b17e77aa24b44dc8e9de5ec9da662ae9f92d0c14f49c9230c51b6264b30c50e45689e8ad16648a2220c6595f22641c759332ce27c8797b25e48d6f1a61863148d91321e3aca88d315123a5192318236c598ad1952fd2b09faae22c16a6d88b4ec28d5f15a44c488bf0db34c52d5113b5ac9186d9664b4f715106917e1f49788f19641c6289122243ccf2f63d855cf70f654c698eb21e4746d88787b33c8898e2a64e4568910ad48c888958ef314b589f996624878a9a3a13236c7795727e48d511116543152d38d6104190f2a25cc97ac62c612943cdb16354c33ca993b4e44e5a1129272be89c91abc8b1b1a21c1424bd0f1964b49e87ba72c789117b11b58c87ad60cf4fc71a220c743c9693d2864eca988b0f66344888331565)
(k 9 34 0x17eb08c72ca2dc669a91421829c896a222ca94863d192d4a097d2d2544bc96d13925e2a61868fa865b911182638889961b6679191da6d48da7225c54c811122725f96159436d9531a1116549c9de1396d45188d32a22469a060c30cf40c858eb1b638c778f708593262cbf2863042657d2d49c88d11232d2b040ac616c1288d1122565095608330c948cb16e142889652741421424aa72e28639229e81024196a504c49692fa09a6099d1da4649c8aa2d6504268fb36a56447d2d24644ca89292a60a34b4274658b09463dc308559820c27785597e2d53d1951da2c877b3a25ada9194ac182958ea1de5b8619112442c2959aa08340d6512d45cc50354cf1ee9588d85f840a56254c11461b54accf16e25665a7a32a3b4968f717e2849112d4649c9662ce0fb5844446a93f4ac408991426a48f9913122563a9952ca4649ca5a272be9692a2254bc96d27c31c9f84aa728785084bcb52824a459b2a42c4b8f70452fc9c8609a632ce295a13240c508498a11ee33c818b0aa657c50d2f23e2c250c2c8b0ad61f43b93723e55d413424642857913d4fcb519630e52d111aa6745b4c08939531534ac47cd511f32d6b0f716a6546306318440cfb1951ee33c658b71121253d0bf16640c668b71de48c768db0aa5e4210b71de3351108899e47c668d319650aa216d16b4f5b53523dc769413125e430891062445390d519e47c8cad21392d4b089716e57c8b89f21e3bcce919122224bcafa08ba724aca1302674349411825a450c894a41da4a4b57145444d0934b51d))
(br 64
(br 140
(k 6 17 0x5d89a5954d0d2674be96d302254494ab94d474c489ead215a43c9d2ea2b2624c691f3026a43a89515a918ed0c09431325d4d5312968ab96729654c919a52364bc568ed3022545a97d24a5b52b)
(br 80
(k 9 29 0xaa8ea22223e29c7b8d485d97d544da90333c11cc71956044bc7515a5a88d4f45544752b6241d5690ad5b41329e88396a624a88a31da4a99d1792a24484d0450aa2b4658ed2da2543493a23a6682e883a7a8891b25e3344f54d14d31cc096a0aa5984d0a31f4605cd27e0aab4a8894d1365a4c68b3112bc8ef33a2342d49d2da16e334ad0ad1d42d49fb6a9483dca88ea33d750a9aaa22476911342604978a31324f44ea5a0c70bb5341696721e5a9511da69423ebc9511eeaa8b1a5a286b68a6b1a0ea4a99d2ea3344e88d09ab286252d23648c9789f21e4ac338b52ea2647687533a52847cdb13b2cc8780f53d4bc5f48eaaa2f27798911d31a269230893342252d0895d40ea4f92f0f629cba8eb34243c9698d29ab2818e5a8cd14abca222a6302594759b643c55d7305529c4f84bd0f41c36d551811ec4d8ad13f0db554b313f62426cef4a42d4aaa5619a08f36c668f728629c9b97633c8387d0b55bc256678ce20e65836c83ace1ec970db12b2d4a30f720e4585bb3a19736cab89b14619c5992b07532c8387b14e2b47f0b709222c519750554745a9113bc0f49e855175224ab54525)
(k 9 31 0x3025aa7a9285686225497856b2a244e296d11a16a609696a4349b103d224ce81d5692fa5445f5251222d45519d274604334892642741e98d3025b45a9da05f9125bcaf8691ee4dd1d30259ca992325e634b68ed2c6ba850c9e91211a1d5252ea40d6512f051a5e449b12fa554a50893541516045ad9536a724ea840cb56342d5650c22444684d13224a5299d1515d4634b28c720659ca997d2ea668a8ada19ab4b5250cd889d0aa3551113d564554529110cd604ba9591aa5b45aa9a1754ec4a87537a6047696d1554fd8900e311263a5226c31c9f554535732ae24a55cad0c15644a5690c15b4c08929aaa992f2a219a18e5a92f17e2251d1251d42aa949da2522a6929755943549d0c7254075474e319e0a7554fb0b53ac83832c7f44c2ccf714d56432c2b51d4a4222aa98214b49416aa6a5246c9183fa3a184268890a7302134458aa234898c39220aa4b89b43ce48609562cab1808ea8a4a4a4b495928616ab291d4bc4a4ed1112ca4e85551d2553f065a7e2226383109a1d42ce5aaca2c60f4c09d50b62242684511a6a4a88cb15a6f5250cf63431d1d4f4077304b514a19a2c63b8aaa3e66c2ed2321e9282a9962544882693a5d40fa2d40e85d55416a0e92f0c226c191253342d5a9055164b385a922634ba88d12a8882ec1f511186254638bf2d44885aa7e134448cb474db063cc393f4f4ce96d604ba96912a59ca990b126244978a50a5134aa89d13d304ac84a8ba08a1c6544a694a27a5a89e92a5d4b691b23a888aa94d11a24c2222dd5513e2acca85d1c62243a98133a2aa527784bc8d9a523e1d49391d4f41d4288910aa1c8a68fa1845549d0aaa7a5f4d291f246ac9692da16a3049511d5d4275511113344488eb3a19a268b1955594594aa94a23e6aa06bc8624889652664dc4c96b0aa7442caaa50cd89a11aa5644fd4d1254f52d)))
(k 9 31 0x9d06289c8522d4c6b522746082d0fa1d40881c6a090b14e4c8f718a154310990645845101d5410cd595a91da674d88b20ea8f85689d8b218aa89951dabcaaa1a62fc1da9caca6342226396a314910a08ea9c85d14e1966289c9da3ed5523e46c979d139262491861342274b49112da3480f45d0c12163a9370d25b49589d1221175d4ad2464bc893020752de49c53855216314488c68b2286b2aaa274b68290824bc919812225e4a8ab20af1a64445196927e54d5526e314ce9950cb6345452b1515b48591b2464bc4e9426444e47688d0339b12ca889952da604b4859282348890690ef31c16431182224991116f41149cb1a2764bc4c8ea1842d4c68b1a824fc4e45aa5e1443050b1de184c089ca2216e2a87a1822fc518af15663477821c1ac779322acb54ac284d314124e5b8508ea2568d85aa5e14265850b8a0fe1d42c88898220c478a31de1de3d88d16e6285aa722e80a4d2a226f4ac95328234c4490b236654c685907a1546285d05a1d4911550913146088916e1d49d02ca225041889d0ea1541488d2a640c20861195304658892b53d1270c21654e53d4645947b9aa2ea14222e768fb0c75e4a09332a236c7792b1432ea4ac518992a25aaaa4e43558d0d54642eabc9a9392684c89892d248cb09392a2b682bc49cbc96aaa92f272684c6a7a151282da975604284a8818e5aa22aa98131a4bc3a8d31121846a975282ca8a882dc56aa2aa93916a284cd1951665d46a8b726e26e65836c8907a5f85f8a13b48c869a7a13222e768f72a25e4a99031425a8c616a2a24c865942132669412725b46aa7e0594f4b69b50a2644c682d08a464c487d1aa5d4d093915527e4e4753051d)))
(br 142
(k 9 29 0x1192ca1ee46c97a7a13d3dcb314b2666b99d087246a189e9121b631cb49173b44f4939672868585a54516a958a18b725632a6997b12353c818979965955113335451459c5ba7a3b44fa6e0994f460969312584ce94508935476a8236a256ab9656cce89c537a63ca59a91b6c09910ad32cb589b9825b4ce8da933504352aba22326c484f5613126d4998f72161962e8812226752702e84517e42c958ef4f42a869122445690ad184224b4885a227682a8b55440d45449e96e1ec2d4a32ca264669421611429e85baa2a2aaa2763545b93915517e8b96530250c5791112b48c54c6ba362567d88ba5e0a72dc2bcc11261ec859111ae22e5f9b61f62563ec9789f1da9397b32c1ee4bc4f98234c658ed053a4e718a7a164648b94540c4e49b95129e50d0f0e32362fc978752065145091111242c6b8913bc63010e5f9322dcb511218463cb299a2aa2a94f13d4dc55463a5627a222aaad22445545ab123224acc5973122624b491f18eca85aada23e4dce49950b260850a8a28a8c876a823129c8449513553f)
(br 118
(k 7 32 0x5a8290ba8c22cc9f92b16a9cb52144d899531431c8115a604188bc8c514a0c4ce989154594412d2111554b69655440c82b5116444446913d0b24c8314b52845958d11116651c4892b21e27c5f9b531a6249c8da24e2b48990f13d47c5992b246674c68a56844e8b28b550418e9e91225e595170528c536a5e5392da2ccc89812d26c456863b1232c9f99513a4ad19)
(k 9 27 0xd48a1444a884c8c22f2a98690613dc449273144c9b12da114e892b312294c08634c1224d48550c24fc29551166a0852a662ea4444457928ee282654138a6445085915a0b4bc99a19a18d34a8b8690b247ca08611a55e488a72b28a8869132644c48a71b638c8f8b32f20a894149c5388722247d65141174c4a72204b50cb2222b50b0b70c10cb2fd3f1322ac2ca50c838d74fc9592f1645ad4131218a9c85b8c51963ec559031de36c2e88b12e2049b92323c1797148c9aa504c485d27226c610c111236c4d87719640c5589700a3183554724636c4092218e314a09610c634c488c12cc1b44e4c5122174a10610819aab29071123ec778811b634c228a10aa33a2e87b1660c25b899062529510f70622fc8791911e51c5b8225a145c7788106124459cc12a60949f95a18a2944c99115a4cc5090f36aaaa8a0c1504408ad27428e133654a716947c958478ba46c8993f0812742b54509595632cc54bc18232c0551f19c47cbf1474ec5085fa3650d0b30212b2369793919632a3bc6b92b2728f943302bb815a899190d749c47d770db68da13024ec7b0a388127ecd98128628685aa614717e66cb0af642c999673021034bc858ab46c584b4907302d18a3a2617e31ccda7e28ea9847cdb14e9caca0a1a5e5946b9b60d24ecef1062765688d8ef59c5996e15751c2b53b089982958d72724988f9392c221693aaa12751c51cfb113314598319130c1274499ae0d2264308930b2478608d710e3a82e9222ea1755506da4e46cb70891553051f0691121744e937605410d730e0ab4ad5f1b63bc24d3b0ef38c4e5372ea2444e895a8e0295e4a189715e31c659072ca4cc818db4bc594ba94b30254c4bd4729c32c63a162ca35c5996d1395d4da9952a6342a889ca8e60495a3e20e47c2d52b296c88654d717e5b4ad0a9a965844ad3f19b55c0945aaca40d554453d)))))))))))
(br 136
(br 92
(br 144
(br 28
(k 9 36 0x1a61d4a30bb2743ecc51660aa4b8351f41462fc751ae36c8f96a0754bca18936441e63b8a330c28c4d04512e2c851b5a35a16aaa2aa24844d795f45584b97a13e33c5e87718e2f23141699112e20c4e91f1f4d69952fa4ec2caea18aa686354d1e65f4929c534a0fcbc97566417e3aa6a24a4d5070f31a418ace9852fa2f43a8c325e5e49ab9204528cc682517a3cc24ada16a09d0931f4a30d20fa798859f647c71917554be80ee3e8d727c638e313634c34a4a11e1a84e9251e60b42c94d12e1f8cf1561475cc958bf19e4cc4d8e334a714c698607d4950717a18a564490a35b5490598b55341f41d45f96a34c38d2d18626e274a48d31661a4a18c356ca6aaa29a9985a93319e2ac2d1555f40fc3b89b25a534188974942ea3ab3217f53d3505f8aa2c89aada3d83a96e26a0c55349a9250b23d8492f2328bc8ac849af20aa718c317936d551555f436d3319e18e3bd4d062a7e858aa8756342d41889a5b43151b14d2563cc3a93a18a494ba9630ea22eaa9914b4850c50fe46c698f316e26cb688513a4d46d1752aa1649d8f32b61b45b96d34a614da9b128e6849281de3e8cf20e979132960ea9d8f334a2c69285911b1b45557d1254cc554b730abc92d26aae82fc6b8c709216a4785aa663a935179494274cf1562f45b8c34f415e4f49f87b1a659cb686d19ebc9330ca16a79836b924ec7186909a634248b729a4d51d)
(br 44
(k 8 33 0x4f8eaba87d19e2cc5589301a5e456a5a4997e1141d47f32a534235250a731c9984688b3ccda84989a35c618730ad27c1d47d15633c55075634494bb05591a628628f325c05598a2cc4787f10e29c491b634c5f8c31764cc068152ba18c499791f49294611634cb71790aaaf25683536a5b48e94d32a664c68c52ea2dc5192d064126568ef23a2cc5589f18e2ec268872ea25c6284a0f4554690ad1b40bf14e3aa3a2b4479ad2fa30cc89b532a42ca48c50bf1c636c30e4990310e638518c730c1e8638d218e29e5f95eaa88d2da05b31471a9a292315251250b66782bc7792d3148f8a71d6558468a31d630c3e89298e3f88e91b4cc17e5784a2aa1aea692e4283d96b27a4b4598b70d22b4928750fa1141e86d13e09465025ca33141886d0a734d35)
(br 188
(k 0 0 0x0)
(br 20
(k 6 26 0x18e498bf1ae14c5d8d24587f27e46c1ec8f95e0f64d96a17e2482491e6341e9d90d356429c6d8bb07d21c9989b11e24c9e9463a89eb9225c1d46d0bd15625c4389315e23c9f92d0aa26c2986527a628628622dc1d4ad)
(br 52
(k 8 29 0x24ad483b91336a41c778a498e14e6b89c90a11f4e5432d42fd8d16e136718fb14927a6784597623c31c8d1a63a83a8d31b416a1ed3d2ce6d4c699d3023ec8f8b725a4d4a689f72452422b3216a1ec4d16615d29246c968d304a3a85b07a1b4598851f44f4ab12e28e14f1e62ec5b1361dc9588505316e4baaa1869e89b9c655c4f95b22e4ec998932de53c9594921623cba93d6a56d0ef0f46052d11a5344dc8f8b311e4b4b391328653c9594928ecc81ecbb2d45d55d17d26ae489a8ca2ba50c5988f33c9d)
(br 12
(k 6 21 0xaa95d07a1b4ec8b725a6549296d2ead89911392aa6294d11e07a1b58d05a0844682b4268bd2da534aa882a4981)
(br 32
(k 8 29 0x1490a183d17e42ab23a897176aa9c90a55349991d2da5749293d1860ad4f4c88a523410aa694906a2cc8f9a52dacc827c751b41fd3508b9071166997511a27c4d4cf1861a6568aa90a4e8ac8850ca0b4e49850aa1b49294d2ba52435d3d19e5a89293d0ca35c969171663ece89cd15d6c40880d05a0d4368551952bada831a53c756a4069331f6575911551592944d26a30c4915509d16a3598531a0eaba897266474b694d26a332928cf0cf4f41d4450750d4234679f60f66b84908d26a36842ca3949554a684511a53c6189d16a4944b93323a5b46790a2cc531551c633c8e88528e30c999c924a1b4ae94d15513aac96e07547c5a8be97630c678e326616aa480d39a1851d4450ca534ce82d13d234535990da5b49aa7215e7789b02a2cc5d8d714a2dc5e8e3186aa9350b62ac4b96d29a1543284f8751862ac168bb04a1547b075114ce89a93a1ae9e84e8da27a2148791a494c5)
(k 9 29 0x18131a4fc9b89b0ef5ac2f4fb1b564492aaa15e3bc92a9218ebe93314d2b220c5787321e2565e81dd4d27c5b85b8ea16e6398a4745655d1750ba98ac091f0aa9a82bd3f2fa52ca396d29a574a49372664949a82d13e3f834c5f83598e24a968ea25a9a9332da534ae89729414a6294926a21465053c3e8eaaa95d0c5524be9330bd5346d46994a4749a9250444d4a49591b41595344f1a646827d4d06b98a564de8c28aa4cc7994714e47c3697d525c908f1033cd3d0a51d40a9c517a1165299526aaa8ba93e26a6180d30a0fa858428aa7341d4450e34741f56d2761b43288d27a4ccbeb420579164b4479031de1144f86d3148e8d326a5749e85298e67821436aac8f30aa054169ad17ad89a11863155526a7341d57d1561b432842a9218aa688d23a18a4748599d2fa51c998c30ca4d4a694931cae93d1345d434c7523a034d28651d631c579470628af27ed88aa97a2348e94708a352ac87198e5d4852fa1b445c839a530a35cab90f00a5b4ac83508a1b46391b5742f462a6a0855543689f47c314a394a18a998b699e0daa493d4e42363a88b12e26cd28f311e23492846a920f49f8d327a2bcbb))))))))
(br 154
(br 140
(k 9 32 0x13a718af2b628c41c30ca329657423643aca5d41c63a8c629699b2e29635c43d831662968b9071de1deba95b5ac3cc879396b407b1f48709d264cf0e347c1326790f2667643f8a592d2ba4cc79b2e2ac5189316538c5e88f8aa272d686d165134db08718a9f877b6a0475032364ec319072de4c82109a50c62855266c88ba85d4b55247509d58c46da137a27eae9474f4052678931c61fc6790f0fe47c998eb13e5a92d1a6094498ea0641a8310319c6368bd09f1542d53f0d7134da88198a18a3e845c8f8d21863148710633c9d0db1ae1f46286b12e1085387d13e30c188ba98a2f40c89304a2742746d28c34c6787d1458110f18e45c678ab13e0f63489987d13e4e49693f29a34c2d8511822bc598ab36cbb0cf1de1c68b8ba9d646ca184f9ae13a958d31754f4638bd09c9612649e9b613a4ba5e25e28c5d9a51260444c88704598a34c5d84d1261dc5e8411d42296d2ba6d433c6287d25e4e83a84a0ea2a94a0b29326949e8bb1160a43484103221c7508716527c208a3186264578971a11544996a144639b517a294bf)
(br 156
(k 8 27 0x28ea8a9e778679f641c9786750759c294838a3ab630c8b96b36a5f5a91511deaa813ea8b0a9580b555475392194cc86d594a7863d9d544da8a147c1343ec753425343e8994cc2846147d1851d44bd832ec10e36ada146167104285651661ecb50ca6d4de80d25a20c1a47d29a024095a114a4bc2d69391b23e13e978c30b52843593f5d4c50a114e1944983693e5542696534a154c797e36cd694d1662aca592f0aa134be9850a728c228bb0da30c678c5142165304690c741cb51472ca30c7d86d09a28c83808b5a18c718cf0f32ec8b17514f1f6614135072d43ec9794608a2a8519263d822d7503549)
(br 164
(k 9 27 0x9f12e1f436a1e5d8ea5ad9d2ca6552f055164584b2b2216631897b0613a60d6309d1f6418c50a110647d3d1631515fd4b04996a5f88d8ef1f6ba88f9172063ec879ae0bf2d47189e98a1b42d44d3cc7b07d0142d643c4f8f68382844e87d1ac5946194d12e4bc1f46318e4381ad2f2ec5d56706197513e4e8679030a631c538d71de30c930fa2acdb03a96a5f89e8b2aa2028310d31761a45919c18635234cdb2b652ca383d99e6549d0b231432a9e92f2ca1b44bd270a1164be8b1a96a888393d2fc47c818ef1f651c839c32ee5b449d1b0f33ad756f414c58c628fa10833c459b64cc349671a638c6284d25e4f4d686315e1b43f8970450fa5089e9762489e8db25e0a229c4f8e30c64389707513e4e9ad1561b62c84f97e0c63689e9766083cc7d90328e4ec9392b1f4be94b2ca3046f4591c6aa866cc88eb1260f64f9751f64e9cd17e3d8f63a89e9264ac24cc11de3ec5986519e25c5f8ab08f9b64f86daaa6b41d4608fb274b51550341762849eaa29287d8878d26189e87559c2c8bd0a113e368a8a0ed28d688b13e164ba8bd11b29650c9d89ba063cc999251663ecaa89797631cc509f20631d6505a9511d53d063ac62c6a590f05d96a978eb2da14e2a226a4e27a9989e8c60842ed5505aaeab2b7a14e21c5eb4a18a5d45f8c71ae41c9e96524c1d4e30db27a1ac1d4e32665d47d90724e2cc698369861f68d8af274a3)
(br 212
(br 168
(k 8 25 0x2d49e8b718613a678d70524942744f4e3035b8e6786312b24c759320fa1a828b3a0a2b29850b7092268bd06993a52832a5a02889724e29caf94f1ae518d6a5e3e80912621c4bc6509d2dc9e98a13221c978a31b618533c8f8db1d61324e86849934c6d09a3145e8a509416a3284394636cba93d0936545e92530a124410b5b3a6555506b0fa294551610fa6149e84d051b0a0742099909a274ce8352ca3395525a24c5845517a294a58872ea5086d83b8999b61b66796a0cf27c6d04f8f64e80a4cf2645d45949d0da69834c9d2dc4aceb0d70fb2d447cdb16e3acef0d32f43ac289763a81ae3a91f0f624c3e8992d4968312fc04a2ca4f4c299d32a36932554268a111628c4983698a0fa314678bf1264b4128ea1442283e8aa2ec59)
(k 9 26 0x13246c2e64b4c2aca5fcb397d2da6d94b20e20e5187dab620e034ca87d1763bc8fa5e29e1b68faaa0db6652b1750491268e99b30a1b4b697d4f45941d53d34a1321449d2fa2da95836a4a1ae8384d17a15421c818fb21e4acb39072d413a4392b24a4b4c513d23625ca395f2a652c8390f3cc1941a49d17a2d4268c50aa1644fd0730c4acb393d07747c878e355436c2666d947092b69c909e6d441d671471d47d06b89d264928eb1e640c969075d41324f4690fe494c38ab1ae43caa96e09ea567791b16e2ca9992513341c638b6a1e518518968b52563a8251330c4da85193a1568f8552958113f23a4947d81ac5a93245c7da361c6b388d89a2ec6281ac43a363d843a0e25e8787197534a9382752f4cc4fcf311b2ea38c49604aa8a508a2ec128a108266446da509a6d41b5650ba8fa2890f24e3ac0fa628eb1a64e88d9265182d53d21e45c9595316613746d9b12b4cc26695926302c18b29332567d84fd3d284274eb0e31f454c4eb322aed094f36c2645944c95b4dc959330cf53c2a84e9de96ac214a0ea13329c7b14625c3e89303299e4c96a14a2d85936a034b692d1650c4bf))
(k 9 25 0x928a881d462aa21c629e5aaca9292d52c336b2b222a2a685a9255d41b45a896aeac28929751468e852c508cf176114595b423a3e83689f1d44c96558452ca5125154da8678d32748fac238c8f83d96a2ecea92d3926f4ca99d14a1f4049ad09f5d46ed9112d6d40ef38c9917a6d51d09a0d64e83e8cf0cf2d434c9d14e304da8a8a3e4382754709d4cc6b99d09a52cd689723e16ab2b8a97829c5d91b25630c7596a1c6638d2b6a032458ef1651643ac718cf1760d43e90723e6955125a2f4544311911341d452893154b697e2644987b1d41d47f08327427e3a98216e7992b14607b2d41885529c2759d0751345458504d23a718b0b5a0eae294d0ce8cf5449f933099644593420a1b2243cb18ea574275332564dcec9cd0b52869285bc752661a4189ad30238d6115116404a3a9810b247cb2b425342d4ba965614370c726633c7d92f27e3bc9b8679ae31813a998ea0ea13a9991f094d68591615449f94d1825d8b2ada2a2126998c123e6440c4a891f16a29c99014db)))))
(br 94
(k 9 40 0x1243a8d318e28eca8a13224642bc7da5a5acec9612923a8a70b6154638974bc29212c754ac9b8c1b5aca842b62604d09390fe5d40682912e5f85f91618c7188712611e3f8a4b1a1466d80d00a0f64281505a2a21a8831a62cc7d0d30fa50809034d2d29e2bc428c71896d47520643c8f9a127ec883a99523e31aa48291664dc2fc6990f01a20c4989f14247c4b85526e2cc168faac8146ba9ad10624c478fa28852c7534a4dc9393f0fa0428ea578d30d6024068eb092a893903a94e22ca78430ce1ac319b51da1f42a9c60ac8ea518c715e2d8b30578c71549f0a49272b20892e0841041905215a2884287a284450698857446194f22e49cd896125a6d4509473b2684390852b218aaa2aab68a88da19410a71a9a4cc0ab3cc4925619c25c9f06a20c498870310c70fb2bc8b87d1e630c850c720e4b83d93e12e1a8b216e25e578aa11425e638ef1863cc650311441f6719392925447789f1d429ced063aaa5087d8ef0fe4fca497d12e22c6d31410a13e458ba85123cc887f1d40c8310761dc4180d03a0b41296d14211623c438b304a2847d04e5555d4c8825062284b686a0fa3b49708a18a0ed4b4839371de1dc599463ec1884514216cb6897104564a89a618a12622c899da5444b8aa1da8c8518eb1a631c1e8410aa1454d0a59162fc18a9691f31cb68768aa5444b8ca528635551a623c34c5518e0943289a18a31ca891a0a713eba8931363ec878b723e2bc638410322b41289c81d59511643c9f91f1552bce696d5444b90a194a684d1510e424ca10da4cd1d0a30ed1461a15d5391855644ad5101e9463ec3e9a12b66348b93b0fe25e9caaa1daa4871a320aa998ea1c62c828c5b88f2a21ec7534c694b195a11e1885392e23436aba045aaa0e4508bf10e26c29c491d4518d33920944b9590ca4cc25c1d4c73141b4311864653d)
(br 164
(br 109
(k 9 29 0xd281edad142a885084527630c4d89f07a349161fc3985518214427c9590f1064e96a28c5682ca47c872d4a18fb0b29aeae88f063116aa93307712433c5548728460c508fa2664f8ea1551d42663a85504aae89b0121a81d441aca1a4878f32866149c8351661f4cc8ca0fa0d70c4b55d424c4598309653c5945a8f60ea4f82886923c6184f95a2ea328310920e96d0510fa2b45d8d72aa6145796518e23c0e8a15346146b939053842c456544b0fe30cbe94d12b18c9d9270c34e4348718a88311ec3481e0f63a89bb060fb47d7b55421c2299e29aba833c390d2498b2a6609235c1d214214978ed27a2b4b28a103a558778c30fa3ec9591f04a5443483bc4915a1de1428f93725634c7d8c7154438c322e59429c958fb2163228b92f1860fe9390aaa8768ca4f45908d8ed5941255d0fe534c280d0aa2148787d2344cc33c8790a23463850a2e21e45ce327a116568eb1e623c5183a8ad0fa234698c711e28c50c1153310e47c2d8559d642879a7a5382fd773064cc958cf1c653c3ac752c61a48b88baca11a9e84387a08b91a2a95a0125a899a765d83f87d15e31a1d4ad17e33c2eca70c313e4585d81a2ea6383047d6f42ecb30af2ac4d83d03d2841f4a33b525)
(k 9 28 0x43c8f13e18e628508f620631cb50ca2b4314ef1251f426d5525621e4946b8c72ba3bc538b50fa554c106324a4282ba6391b15e6558f45c2ea0eab2aba2acc581de4698a31c30cb525623e50a7a3cc1d4ad0fa17630c5787f1a638c4d8ad5545648511949c3ec8b9634940fe29c7798631c428753ac3156d1550854ac93863a3247c8d88b1f63bc4ac61a7a2ca578618c749430c639251d65985687527a234459e61d6234939c618e27a6191734c3bc9395613e45c599032ba43c7793d56c23c23ca113622c4299ea58d61de2854d0d70fb09d2ec60ab259c9e829c8b13e5ec5590712b49c8d8af27a71861aea1173cc9e9070c6a589597b34c1162152b12e46c3d99e13d41c2d4cf1575542d4af0b51869381d4595d42bc8503aaaa2bc798c30ca1b50f0855b433c539ae8185e48c9862564dcc19392eaaa91b2965442bd1f0c34bc214ab2ba2ba6b85a88533c16456a7a18a23c6b8da778314c10f34949e83e8f3097114778c5182194b52cc1a42148b9250d22c8579821423a86d2ba18222c8d0e33b426c468f60da9e81d46d2d4c721c4f44b8778752ec578a587b0ef534554752663b4b28af1426283e9652362bceb07795525e6190a5344b9861b4418ad2324dca78632361d4b29332163ad271e610a216779c60871645d8c5186538768ef29a49c8592b26638d070bc9752a23041282d25e7789f16a594ae8af2663b4ab0b511630c4289398a18aa693310327c7692b35c43c38c9f49410b49c7d2cc2ccd30a6925214618511da27cc728c0ef2562c87b18645d550851de1f48c91b22eca80926632ac681d0752d4d68768250ea9282d0a30a8a9e24a1893e214858e309f33c5fcccaf213e30e4398517646c679de2284cc4fa2e3b47190b5941555948531c10a5a8ef2ba27c1d47d2ea154638d222eb68228ed34a134778c715e26c498ad10a594650cf4f4bf))
(br 174
(br 82
(k 6 19 0x7a29c46821032104b28a116a0fa248268aa3b4678750d713e22c678bf09f28c544ef29a0c4598490742723a8cf1463b4c70ed1ac1f4870d311a4e809)
(br 170
(k 7 30 0xea768ef1c630c7d9c509a25c4387d4bc9290f04a2ec29ca13026443491707a6b4097a7a56cb51bd0f669445812b42a88e31062dc095251d44b8718fa24a38c50b5a0330f499322228931892744bd951255f411336c698fb2064e5791de35c8b8b71266547693d15a1a44e8620d20487699505a2752d)
(br 186
(k 7 21 0x1890720631c9e85933c718ed25a4e415435d2f4bc5b25a22c9291b04a4fc991422c83d12f2d438cdb0a116a58c639030b541c8d9da03a2d47191906428c870d3274074978d313a21ccf1d40ea0e8ef2721a62a8312342d409)
(br 90
(k 9 27 0xed09d2646785d93e5941153309f24c48c3f09f08c27a22a5e14236c7b0b2a7a27a79999182604b099112e2746909c9471e62ec691153d09f1043f89d04223c49a3227a0488986b5340cf21c21c750e6509190ee29a4e93313624c558090fe2683504f845104ad15118e33c5d8b312e2641ed4d0e406b1d49c96102208f2653d35a228b312e0e4118d69421320494d06a134490fa07d19e4e8492f21348b8d717e3b42668c9322b43104f85d91e13a678c71d41a87f1665343e99d14419e36c5f92b2663cc3e91b126304751164641685d95a2a60c8694453b43f83047527a4e89715608a34856513296a68aa0d236c8b8c738a0d4249192ca2b43a841142024c48514941424f8cf2760b4558c32360ed4ac8993227ed689c8f652c1d45da660ea1da614b7a728b84e4ac98d2b64ccc8a565e57d07a1394cc3ed592965449faca0ea3b467a4632212e9e9032a29788384f48733c8c93a1f431c779070754f4464cf0cf274599571f613d564a11ad2661a4b2b321f59509e93a1166b8970fe27c8c95a33a695c51131323cc839172fa1f456820872928da27a14223c5d86ba46256358c118e4cc5f822a5e6743f8ea0c41d49313d494048ab17d1f4a7)
(k 8 26 0x751b644cb38b728e41c1ae5d8971a69786d99e4ec38c6da960991d44684131c31c51ce34f45987d8cf06d9764bcc1a1e1769993d1322cca595718e9f86850f45c11a458758e336c438990e6256518b312e45c1423a81d31c6b4490ad30441d3d13d1a4a70978bf38c4f98533a604c488b1f618e4cc798bf1c64f483a4a22e8d82dcdb54422e6252510324a9e84d33c0da1049c8c11d41c9031396748d8cf2a21345686a0ea28c458db18e284c484904a53aca1c6c88b18f322e4e55901d24c7684cd3d274ca89e80ea369426042c88b0db1c6568990cf5649e89ea721331d4c712f2b23ed035944f45535a3b43ea5a0c304533d0f28e19e839652262dc6b8090d22cc6383553419e4c86d8359826546b8cf10f2ec9f92b30a3bc7509a1f42a94d1663b519)))))
(br 194
(br 54
(k 8 23 0x9ea7abf88d13e42ce6833d3d1ecc898905a6649391723238cb692d08d8eb1e626e31d032162dc40d074f44f8fb2a22d644d2710a45c19e3ac6d9326249c8e306d99e428ab15a35c22cbb4b5651232725bc478eb12e5aa7a474968b718e1f4958851de43cb69460f62a81da8e9895949f97928eb0869871a4e1c66389599e16a31c2ad131d641c8e8f315a9f8638cf43c1daa194713e4dc8388798e5183d8db26e3cc7d957060a7e51d1708b13e878cf2ed2509b89b99e4e491a7a3ec4687d10a5b48bab22ca44c28c3b4ab1422dc4ba7a2ca7d91922e1f4c5)
(br 62
(k 7 18 0x29a928a690a13e3a89ca3a11d5d50312519ed6955544545030ca2aa3a991114554a8a5a14710eaa94d11a154559bd25a33c4d0592cc2aa3aa2e04a5289588514e45c5985525a33cc5021c75164304c524a43c5d8a319924a188a53b4544a688e84a778b5)
(br 34
(k 8 27 0x1946281a2aa15921d2b0ca1594f44f9470d249d3919e46449c509191dab289ea9a25c33c4e51b25628caa9272648b8264628a11669e86911e33d2303d9da5296ab3a2e7192321e58cab91b2724fc8187198e36c7d89ba1614e4796d0e353421c799ae012a4a50c5a9b616a7795b0db40c5289722e2fcb699e6444ac5fab218e8990a091a7a194cc9892c25948b92711e27c1b63aa725a94d24a20c068a214d0db6b4698a89160d2c18d716751c36cbf0db44c2695b1792b65b4859132a28199114d5648b90a0645d8ed27a194628b20ef44c214c722e2268184391335c214db0313b48d04b90a0ea458d71661344688f1f616e5391711d42c494ed0ca3141ecb515508d3b4538bb27c0b738d5512b5443286296a36c5345aa161c68b8bb07516a76844c5daa29290e60838c544db24e59c8b87b21e27a5fa4a4e48c95912b22eaa849d5542c2ed4d13d1a4284c50bf25c2144f4a72aa44c6296e29455)
(k 9 33 0x9c90b1f6744ca81923a304be94d34a3b4c69a12a25e411d1f641cad93f19e685391d476846b0213f27a3a9031c642cbb8b3272a88bc8325b4a6aea4ac8b896b5a1650aa3ab220db155d9179034154310bf2cacc832872092474859472863ec9598d3b245cbcaaa0aaac831c328a313e5f92510e2ac17524c7198e4dc839250ee1ec478b310e36c3592716c3387312e33c2503a93d494be91d2da534ac95512e45c458ed0ce1ec4c96510e28ca10a713426431ca320e2165f8fb27e20667842d9f0e33ec1aca699e1f6b9885a366d833d6720e04a9588597e535471512ca928664c8aca495170bf22e4b4a690b27e28c2688f1f649513085a561d6818db19e2f2638ccb2245831d4d2ca2a295ab2428bc838cbf21459d470d74f44f5250fb24a5d84f4d72344e49e8bb322958304a727c2aa3a9da2640ea9c89911a3b5172b40694ac8b0ea644c187726e094ba91312e12d22d030aa4f44f84294e18e44c4f91a10e76889a2e2ccc5))))
(br 170
(k 0 0 0x0)
(br 82
(k 0 0 0x0)
(br 95
(k 5 20 0x1911c63bd651b62b4b697b2b650c8383f9de6348b92d4e4ce896ab26542155108a1543e92b)
(br 204
(br 44
(k 9 31 0x12d2da53477943103474e287198a4ac072a691d23e3b427e2dc6511a20652ca690a45d65165674214750b29590bcb38970fa1d46d21e43821499a9a1d64cc9713e1d4d48d319122c819591762b4ce8ed16645c9586b8c513296a2636214d594778594694e4850bb2b4d288225a0ea1de9690a0ef2154d09941c598ad256518428939c62ca678ed21e25a564c08baa9a3b45d90f4dc7785b4ed0ee604c887d2868f92b36c25a1324290b17651d6506d93f4757919d5647792b4bc264478970d2284858bb11627c8b98111a6346299101a6f43e8ed2b21d44501f44cc853154d1da1b43a93915a1144692f1542266357965411f5b49682513254c4faca6b4958b30aa3bc3154d2f24fd5108f98e3b46d8e31d48e8d71763cc7d83b8e330e49c9f14741c51cad0db62c250a5a7ed68c0a6e56ca780945d9b644d4329a072de85534a18e4fc7687d0aa56d7d16522c2cabc98a43c20871a5a4acc68c696712723e1c6578f321e2f6b1853ace53c04a569ae33c5ac97a566d82298a0e336c6786daf654c5d94727e314770d719e43c9f8a314e2bc5d8c528e5e4c08550ca0481b425099304518bb18a14428c7501a4b438c4114235a4681b4990244ac9b92f2962bc508c102a0243a84125a2a93ea883289f8da33c639331765f4c08c50fa56c4b8a322653c5092d2cc10a52c2545d25)
(k 9 31 0x2f2a88544bb133304d88eb24e34c6392d1161b61ae4b5372ccad8b0a9e50ca38209ad12d2ed1708f0c66785685d8cf142234624758ea0727682554496a7e166584b388398e45cc54946957d0b54e4c8818e8e86ba2e6349c94726e96863af2674194ed13f2d476b022e69783319e21c718f32a65bc9b98308398e38d4b29e12ea184f91d49c6b48b14210431c6791f11354c699671163b589089a7e9988b8ad46434ca349452c2d5471c642c4e8d30e331c4b59b1252b44fcbb07546452d8d14650c2d51d236b089292f23a59c3ad1354444c47c35cbb1c69284e99e31c35d17033d3f49497967216275893022a242cc08d70c733c5d84d32a3b44e8b50c4082b098116e2ac4c89d11e214624b084a46c6905a9763ccb3b5a1251daa8b3a0ea9c8928b54644fc66c75aa653d7913f1ae2ed9136d6510f20e0e3494bba9624a5986790a1766d8b512547489844c5acdb25e4b4bba4a714d70929076b5810b518a8c8c705dac2604568e335a2148591f13a3148e8cf10e24a8c9772bed29912fa4e52b062a5aac818eb28b2a2e56c8c8d74b4a88b32562ed6d0d4aa2314ef))
(k 8 27 0x163114778c72d4d49c511f2344c8bca3a15ab28f308b16a2b4a5a562ae4fd194f4ce8628e2a5649d7d1a91547d87d17911d1de1ec798ad20e2dd3d05a234b28b2b3aa89170c70bb5952d1792143b436cc115a25c6990725638c296b098e2569e87196627e5d8719651794fc628c747c4ac43d3f33c5852d13f2764bc5952d15a3029ba2e0cf264968bb15a8ca4a2564645dada0a588a143256a5b1a764e69a92c26744682d34a40c7797d5449693b09a274ac96d6240479da4c91708a2848daca0f66789eb1a5f44dd1d0c1464958ef09f38c4f4ad10a4b4c496d0aa1f539)))))))))))
(br 140
(br 96
(br 76
(k 8 25 0xe309684a494095350ba872c8812a6626a1a8539ae23c5a896a16564aeaca1743e85a4999c527e6c4a3aba3345788532a2d4ba83185b8a715ea196713e35c62cda98f13e675390fa5d49fa6a1754d5370b2a6696881a3a2ba858c2899aca2ba7987d2562145a90f15eac8ea15d38cac92d23a5346150b3aa5d58d029d3525a495651262544089f2562ca858b323a1743eb5a03737a2d4baa6a6b48596d31a5e44795947c4dc5d51f1de4fc978c323a0d4c71de41c2dd1f32a53c5a86511f4cc5d43294e1744e4c2b4a204d890b1ad206c88f3254ac8ba89caca6c4599953223cd5d1652063bc47cb551c58d250f34d44d4499792666ba7a0754d49780534a5944383919a23c4283e8620d49d)
(br 44
(k 9 30 0x17501baea6293f0935953537a1549514937aa393308eaca3696d2160e4c683a9332142152d2b21c6a6838c644a72b242cce8d71d4c2975022154c687d5742b43e84294e2684d55d2f442cca8ad2da354b28c55e40db5ac4e4a70db18e99853a0641c29cef25e14e6a8439136f495083b229a84bd793223cc6baba2ad3d0a70852ac9f92d26656c6a8b31462dc4f86d2ba4f4629ad26a92838d6529a46c6d9571265d49f96d27224a8e93322628c6685532a174ac8d535a5749a93d17a618f31ae27c8faea6f43e84501a236c29472164cc4ed8d125534e88a490a474da83d2da1754949a8722caae8a692544c1549e89a34aac86286549318a1fcb695927a5f90b08b2ac22c8f0752545e86a98632a56822ce34943e8ba8b2a4a634ae9332165b4ac8ba93f2ba9e89510a5389f93507a5749296618a24c8f93d17a3541e89a2ba1144a87d18642c6a946c88b28552ba47cb69951aa27aba98512a564575331256b44958d1593bd790b198d0fac89850ef38c629a935a3cc9e92b28e2b52d20426635c208a336246cbc8b32b24f4818ef574204ae89f2b22bc5513d3541e93912515a534b698d3526b46a8c50fa22cd89a12729686d92d0946683f8da2ba6649c96d29a6845698d2f4bb)
(br 36
(k 8 29 0x102ae9751a632c6190f18e858b71aa2ac6b8b32da47c9694d26a11e2ed3d0550e44d45e8d51fc2d44d07538c578408b526c176c881d4e35245757d15e27ca692d2ea724d89a149424a2f47535a0b4229892fa49c0ea9e9aa4b41f53523a5b420569075216ba896872684063104b55946694e0d716e30c5992522636c2e8451361b4a696a328d68a398e4fc3e92b22e1024f89fa5227a31cb287d5646a8b713d61438d2d05a8ea9a84f8ca6c41d5a11335a4c5)
(k 9 47 0x12ab49912ca624cc929352634268512b2524ae92d23a29ca682103211f0db1e651c3b90311638c41664ba8351ae314e6aca4fc9e9a11769a995252634c497d2f25a4ac84d44e8e31049493f09a0d49c9431962ec5f98d18aa490b11e0a71060d64f88216c2686d09d1b65b8cb09d1dc1a88f57423e208f635426a2fd654740749aa5a0844a8ea0ba2d44787514e188ab06d29a4289a98608a3e8428318320d42e86513e4e4b48d52fa474b692d29a4d4368cb13623c9487d0121fc718bb1666844a97a1492d4d49a12f22ec71a4a0725689e8a48520f40ba1497924eba89f01d0c698a148931c62ec92a9a0ea614645c54d4032928c32162f45d9292fa1a84cc9e83a5e48b9250fe38c2a9471766b4368d6a527145e81486aae8c68fa31a2689aad205d2d4634caa7a2ec5e99d3221d42697d2d256885179254694534ba85107a27c569293a26645391702a214c8b1a5740912962431454d252ead48bf815475574be9751aa18aa6ab21865749e8955b41d40a53d0d736c9386da3e21440cc524a1346449a89b012724a391f09a5d462a2e16a5f89518eb284bd5d14e5d4168350512b4a68550f33146651f2742ba0c93324a2b4a680caca45c2f55909d2cc4282298a1dec686d14631c0eab293d1e6214518c70da174a68c528ee884d0121f4e49a906285294a5a1754f4c694d1361f44a96d3926a4269992d28e864426a4a274d294f28e654b286b8754f4c289e8ca7244f57513d4745e8852da5a419456a9a05ab5abc8652ea5f48e8bd0a435a9e9aa24a2069e98a18a4a51709faba5b4a689d18a96827c650bb4b41d55d0b545c618850b52f44b4d5564314ba88311747c1d4a70c61ec2a8c327a1ae328bd0052cc0f4b507547455893146275350e481))))
(br 52
(br 90
(k 9 29 0x19a538bf0da2163cc6dac65d45250b3163d89a9860a7184d512612ea684fc9f14c4a45d0bb1347d0758ea5b83e90a14e3bcce9562bc26a3e93a09a488990618a699e3e8af1222646509d15d1f4ba8c723a4e4a685f9da2862ec6d0bf4f4274ef26c2281da9c91d22641c8194721e4d45796350c558a1926116488b290b1d641c778af21e5d49a96762c50cf307d3344e89f2541941954d15627c9991d24a4f4ae8428f617e148a3a6a0ca4089104985220c990611da4f4950b70a7195290aea167788d94321630c818a7082678b187b1342c63d8fa18646cf307994e2fc40c7b2ec2dc9d1ac2ca4a8bf0f640c938c32664ac429231365347693d15646c5d93f25e2ca8990b13518619c5b9470b73cc9484fa4a2ea5fa0e09f40c5b91733cc50c527a1e605a679331ec4cced0db58c3cd2522624a9f88b9d627a7785f8cf42c22c9f8ef31a58476a3a0fa3bc4e9aa27e3bc758d531c9388589e9323cd4d2cc36c8e82698e4ec999232562cc126b584d4d43cd3d09346c134b71562361e6459760af43d8113d4fc45c79a0e17643c8d8ed3140ba79ac62743144299a18e6a846c5daca41cb893f23a6782ca4891b1e6b8875106274c28bb28e58ccc89f21e4ad0b1b51711329e917176274ef18d14b13eb2a528f8428750ce46c1492b17e2063b9231aa2dc4cc4b9e619e6186a93d2cc2146d0ed2ea4e48e93d0da174a692926c5585392218e22c368af25e2ac9e98a08a26c4d18d26628e9296327e18a9495d29a3e8b08489035351304b92921e2042091d0a64ec9f9b655c9c93323e31c5992b24619c36d171de44ca68ab0ab2444d9760228ee5ac59975156678632263b43689b30a4d430883264d7)
(br 146
(k 5 23 0x15e5f54929a10ab28611da4d42686d04a26c3285d1564893d2ba0c24c8128c52cc4f4db12e1f4778d5)
(br 118
(k 6 25 0x11e4f92931ce32464cc678d723644c798cb17610a9f8c30912fa598c2885534236b29612a64a4a693f1862fc9791335a2cc5d93d2dc3e89f93a18a958628ea5744c8db)
(br 142
(k 6 33 0xa79872553d08a0f43699d32a19ac898916b6042a9bd04f4cd255b534a6641d49ea6a08b254911761b54d53313d5b41c84d16d5a4b092d10a19ac68d70fa204a6965)
(k 9 30 0xb28d533a36cb38c312231c578bf0bb2cc4c84e8c31764bc5b8ef17e36c63a7a13a8f85d0eb4e46b85930a106244ae95b12638ca391f26645c9590f13e21638c6594927a244a191f20636c5792b1763a84d35a174cd1654a43e85391632c9d0ce3cc368830991f47793d2060fe194958f31061b44396613d2cc6692219a30c93027cc31de4e91716622c418bf2bc264db18e17443cd504f99a19a3b90327a31c778b309e20c6d8bf0525d83e9560a725e4e9671062fc551031d646cb192b2ca51c308830cb43c8b85b9b63cc7785949e9aa6381d4a72fc47c4cc9d2ce5942e8f316e7183a8933424c85f8fa4a85781d4bf12e3cc6d8b70ca5386d0fe674245670cd2ac618b30fa24c1c84d1764a4591ae9a84f414e4bc4f93d1de16c4512e9a9a505b92e4a8b295613eba93a2442545518e13c6d8bf0ba194810b8aca3548504f8ef21e33c9d2caa6824451cae8c32ce9a87b0ba6699d166584a4820d3d25e46c9b89f1e643c8b8c324e5848f09127e45c938f323eba8d0a5a35c3e88529a6341c8bb1024a4b2b2ab98910d681a069e8f329c38db51356f44fd3313546c4d54708b354d284885a30c2ea61a9a1225f46189f1aa4ac550b3634534bb08b1742680a87a0f319a9a8e331a33c818551d413530e4aaea6356507992a38d170b5a6a2cc33c910ea3683283da6a15436a5a19a2282285b827c873cc6a8674d48993d0871b44cc9513d2ca38cc697d2ea61c8990b39a30c4f5031034ac3099626a21d6109693d3cd29065a6aa48c388b20ea689692b10e184cf27433c8b92720e43c6b96725e44c244bf09a0ca134c712d26c0cb4d48b98d2ce1ec3391317e2ecbe8392921549127c94859a9a0c4248278da1745b8ab03312a4e8274951148106b8f313a1848188118e2ac6694f5348513510e1667984f0ba4e48994d19e35c5f8951f4c5)))))
(br 48
(br 76
(k 9 29 0x9c8eb1a62ba5a8934d4be819ada6345688fa7a2cc19e23cbe96d4e4658810b2634568aea7a2147b031c950ca4bca529c5d4e30b547462c43d1f34a58c8988527e5d4b38ad11e6689a83531a164428e323a4f4409865349287790318e24a2c8350ba65432885093254ba8a3b0a1b45a85992533c6b46798619e8e89e92538c2d48e8a32262142c93d19aa683bc6d96a334428a547d7905a92a2b4ba96d256674ca98d2fa1ec2c88129a2722955d24a614ed0a70352ccbc8cb11e2ba9e8ad2742063bc5993f1a622c8f9954f42d54d2ea0d4d88ed3421b42c84f45f8f321e33c53af24a85a94a2144ea164b42365a9271b54ac4fd330cf4b44f51d2ea2669284cc3535c4943699a1032b4be9ad29c23a3290b6142ba568b22141b49e9c615a334678a52d25b4b292a2ea6151f1ad10e2ca328cd14a4e8b28e329e21e9985955347c4cc8f9e64bc5951d1a11649e93f05a99e6ba6ac89654bc951da1ec8189313a29c6383d8ca5284ea7e2ea3b41285d12a4793d1b60ca6185983a1751e652c7793f25643c429532951f21647423c4ec678db11f2fc9789d9864d53f09a867a5e9f975146ab84f53f1da27e75a9627a998429e609610d0308588f10a4ac61b2e4cc5349ea7e3b51b10b2663b447ac61da4d46795e1de2fc4d4cf1d621e818af5ac114a50cf274b50b508d96a9f8e3156044518b312a22c9689d15e24c538c612f36c5586396658c61843a0628c9688b15e29c499ae18e20c5988f34c1c6528ed44c6585913510642c2fccf136286538da92a13f50cba98d25a1ac4ea7a17e2ac4191e6689785a97e2dc7584e9de4ac2551738a6942d4d72da5f45951d1174b442ccd14a1de928928af23e6594d2b571)
(br 36
(k 8 21 0xb31752d47d0d52ce32877a5e6d49ea6a16a5583d81210f28c9793d0ee6298913623c0fd6935a644a502a06a3b85183a32c1161e92d1341dcc31353141d41ea7a474494d50ba4081a86518514d2d4a511419cb18ef2ec6292920e3b40fccf28c538650810771f4558eb0ca2186183f07b21e35c5d8ee3cc970479029f8af09a26d490750fa314cd08115e1864fc3a8a715e628b708a5d42924583a2946b8d32da4b48e8d521425c518b221612e1f93f0ee1741dcb70750ba31c598ab02a2048f09a2ca4291d1aa22cb496d1a64b46d)
(br 44
(k 8 27 0x4acc50c54bcb28769963cc4783152f28c0a72552f1d42bcb30b30c531c838ef19e1224f4a72ba1d447a1619e3185b85799e32c478c7096204699332164a49292d3543ac3a92619e7792a6694e12c4984d2264ccb696b072204d292510a25cc68ed25a594a687d4742445983930c2262049118e18c3a8d51b63bc9489311e3d85c49e99a4746a929292634b688f1da4949694d2ca34c6187b12e2286293510244cb695d1da4e4bc96527a23cbb079925644be96d1d617625a10a9988b92617ea4876996b291f36c4b50b2722ca8e94d1de0a35953d08f0b73bcd505fa7a534ccb2a25a354a4a7e11e3550303a9021ac368eb0aa3bc81aba1de1266db5a1aa9586a8a32cc4884e4a4aca3546592a2166689e825085474a68210aa334d695d30cad)
(br 28
(k 9 34 0x22e12203523c25c6510e2fc35841956408a302a26c40c6a8822bc28c9d2d43b8b51b63d8bb2a64ac0a85f9e65f4b3840a16614208a30da38c928cb042354129390ba2dcb309b29a244518af1261d45390313a4948512527a06a12e5a891204968bb0b31562ec2582507a154968b70b60244d8521170d4bf0bf4d4194a70ba1763a8af07528c45c3b93a18e26a4e8826285b811e1a87e2cc198b707a26c518a712642c3a8b8a6a0750a46d0822746196a1dd5d0768ca14e358318ea054518850821b44d8af47409706729c2f8c31065a9ad16e4b46a8a31a6408af13608114e3284f14626c5f9261742089d014136978c70ee1025391f14d4745787b0b5354275351862fc2fc518b70ba494b308f244ef0cf20e0f42e90f23a28c3185517e194498b515e29c048b70851d4024db21630c2449d3343145984e9aa13c314cd18e36c3585d17e2d44508f08f24c3ac8ba061542291b10a5345789d28611b1a65f97d11b43c2fcaf0db19408a8b97613a6584b8da1025b88b8a71dc2448e83aa7a4b47686535d6506d9760b723c5597e32c668878da2452506da4a5352b0ed27a1b51f04b4bb35cef06d0ef17e1948115e598b282f8da4f4d52b440c33c3b9070c613c3f89709d24c698d70b50d546c969de5185192245c354a691e16a2e8818d61463bcbf1174bc1b4cd0b52066d86d8a32264bc9c8d318621c6b8a70ba5b4669170ea4b42cc668c515621cb78838ee47c978499b614e948d74d424d1d1353545f86a9de3b47b24a2147d)
(br 66
(k 0 0 0x0)
(br 12
(k 9 28 0x10b1d42dd3511714e15432883136134474478ee40c598478bf2c68588e9e612228c328ed272594ae89b23a4d45b8f330c33caf081274aea7a5249498524a5948388324e0141681d2724d43691d15e6396a0f31861545f9024bc5a85983522e6640a81d17e4b42a87523c244a30052ac5b985272174c50c312d314bc82524a4d49c9852ba1742a91d1444d4524c50840cb1ac4393a1023ac579171de31c1096a16a2ec750b52fc54c5aa2636c2040749117428ccf0db4bc2bd1d126135274b70cc2ac628b526a1b63a99a07536c4983a8ae8a331a6649588f1656b4812d45785f9a633420449a2e0ca4f45f8ef22c5745aa0616a24c5d0810b5244ab03523a42cb302cd0b22e35cb51762bc5b8a70421446682515622cc30aa23e1ac9d2b41035d4a983518e13a96a7a614d89893325949493924a4d4b48c53541962b42dd6527417e5b8772d432d2f0c542c144db05b8db1dca30a315a6684e8961022d82748733c2045d08b8db2b4638b308142c2a84b02a274678cd10e3146591e06b2042d85d26a2d4328518ee6180d46d1342cc478db18e3bc1d4a70fe2fcb684f1ae3188a0bb15a3146796919a25c9a87513618c5948b45c57833028d5d204b30c540c498478329666a8668b7534194ef0771024d49d08b4e4194ae88f19a28cc703509a194478d6a163cc2e8ad244a5)
(k 9 33 0x96a162540812fc4b8f32062dd650cca685523a27a2ecd50db1da24c9f87f2566586a9665689e99a075334a48ed2ca205850b71aa9283bd3d25a5349c925292ba84392d19e25e9294d1aa2dcc50751aa14e6284a9022ec798b32529a89a83392a3547d0bf1aa4a49c84b31a1341294d30a1f49a97519a494629560d52ea4a86a98a23c4392f0fa34c409171da634b692525a5345d462a163345d0569254f48b85514e12e12841012174558651aa03a57862966216778c70a34d4ba87d1ec4b45a431d75122116da8a329a1e611651ad62e2ce8a3b2a0f6c288bada122998a5862a5e2fd6519a9a8b285d4940f6b2aba0999469a8d525429aa992f3b4575890819255757908116644c6692f15a31d2902ccbb4d46391319a3b4478ad24c29a3bc6a89520494a162bca508992e2cc5dac617ed68b19361fc40d1b27e12226c7990334c208899160c52364e48f8ed1ec350971745785f926528798a62ea338551965246d93d1252b41d41d0753343146d23a3542d0d50c54b4525c906a1042e9750fa4741085519a1669a82530c08712e30c879022ac4d86292a2ec2044a98e2ea574b30c70c7204489261263cd2b03f1e652c4992b1d62ed351351f4672662b68186d04894e10b19c7718a40c2048f03a26c19c950673b430d070db43c2546690f18636c4a50724c36c40cd718e3686d85998a30c819e612615a4884792a2a88587b1aac2ac60da13558c91134334ba8b1a5e204a50b8a7a624ca8d283a91e6d4caaba6145284ec8f534ba87591741c8e8a4848a7a6186d8c340c4f4d526a2ea4e4c28cf18a4a4528ed24a4d40cd4d2ee6241ad5d25e30cb707715a2943689a9f81de3b8c34f41ed0313933c2769e95d5244d51f25210e4997529a3140846792a19e4bd2b0db3b433c0fcd720649c758ef2cc1f4ba9aa13d2fcc297511e314668c31da53467867a1e4a4a38f320685a360ea2ca4f4952bcb5)))))))
(br 72
(br 76
(k 7 31 0x27a05d05f09331c0a80511e2ea42c350522b431c7702eae2aca7a1fc168478ea24d710f617c679d526a0548988f0fe4943b96507a5f96a4b46983299616c3b4a52040f44d88f14e32d5d09f6146682fc810e42d4851251023689a8812741d47d13d29a2cc5792d3625d4d498119e3b4858932b259459)
(br 44
(k 8 24 0x29c15e129da22c6691719633cbc92a27ab287d1862ca1c9750ba1763b42e87d1029285689e95d29a5943e8cb17620445a4a268518bd4d4494ba9170862bc459992924b4ae88135a5949a89527c18e768150fa22c658c319e24c5d9752f22669a8a7154b396549431c4d0aa6149589303e8ee9a84fa9a1868186d1352cc4d53907b21638c6388507d534cd0c70a20a8a6ab20aa9e84f92b12629c599da1da27c9507d12e1865f97d21e1869a87190e13ea787698e10a8b97a22c3cc598bb0f32fc6793f1ae186838cb09a2f481314534458ed24a4744781516526a129590ad4f44b85d22621627c52ccb2cc6d8cd0cd25465)
(br 28
(k 8 36 0x9a99505a474c29752ce43ce49b51da6340aa49af24949c9612ca126ac81504d0fc17e9a93f19e2ecc689d5245788f2d40bf2045d89d2d42047d0b61dc4d8d315e3a81544e96a1285117527e1e69a84fa562bc1f4b312d0814f5031031346b84098e6285d82f96a0ea5f87d1662bc3506389f13a20c1e8af04a628b332c17e2d47b09a6683148186299a38c8e90b1f4268db1de31c558629862bc7694627a2e831cbe9651666293523a4f42e8750aa2746d0408e31ae28c5792b2065341298a3348504f4c31da6343f91d2bc3147510211e1d44d96a1f4368b30ca86a3b45d0b51341de5a9561866583a93d28c28c8515318ac287687d30a266b390f2fa2ccae8778cb1d48f96d23a4d49f2f41b4ad)
(k 9 34 0xb529c168b88c513e18a3a9bd25a16a14e758db1a6baa6a09f1d4cb0a723c2fc168db31a5947989757425e5a9351a636c8e92d13425cbb06a10e3149504989f3143d92d29a5789b1352cc5184b8b31b44f4ab07512a116368369662ac6199a12a0423687f1b60ea329da27a30c3f8932ca0d45a8108ca5686789329c318ca3ac719130a731c29cc31364741e8ad0b62265984f4653b42b4db06635a5649a8751345d8ab04d2fc2d49512d15a33c6d91d15645c768da0da3d8d31464082a85a94e12842c4582fc7b20e23e0eaca91e6742fd852d43b54d13d17e6285fa5a2a84d0b51e64b49b0c532c3143d0ab0ea2ec62a6a28c31481055a7a3684f8af29a23d8d15a2ccbd04a969149494ba88f0aa534c52f209a668668ca0d47d01d05e87698e2a82a99e4782b0bf0fcb28cd08f28c2fc5a975204094d723e17a2fcc50518ea155350bd2b45982a92a0ea204a70bb1c633c858d3156534598ad2f21a86b52d29a614b692503a5d45a8cd26a3294a1262ba8591725e0840a8bf01d18a3a867a4a0d42680e8ca14a5684bca52ac6d81090e0ab1b49f09d0ea2fc65828881a5a1d4c50ed2b2298c297524a0f53d0b324a3685953d2b48104e90221c558632e20ca569860ea27a1dc4983d15a0541f89d204ae83a89a5a827a4996a31c5f8cf0b632c518af1565f41296d25a1340e92514a2e8368558a5494cd0b50da8e85a8798ba0ea5296d08f1969689e8da0c661826b0a2b48e97a0b53cc658af1562cc2f88302a2f42883a94a084328670b5474128350334942692f0f314635a4e8b318e33c8392514a9981688130c4f45d0799868ba6a0c885))))
(br 32
(k 0 0 0x0)
(br 82
(k 9 34 0x35ab22d4cc8990450a224c2d9a515613457999176354628552742b25ab0a13a9a816aac89497650c5388f0fa614d49021daea835a6a2bc2a89216a5e8ad27208125e678bb15a2bc898ba98a0812dc518af34c2bc331532f43d8ea052ae8ed25a1143b47d15a0d4810ee0ee5a89497a0441f4768a230a628930a31349c83aa6a10c8d83a8aa2bcbf0315350ee1948116a25a5e81109a144bc8ed24a1544e99908ae484c81907a27c5652f0b56243e9026a427dc934247c204ed24a2493509f1942d4538bb1c60440c865392684b29991da8582fd29114124511aa1ec4e93915a1da2a8c521c16e1f45d93a0440925d89a2d42745515a0925c4ed17a4e5ad12909a4281348583a85389a358d504d23c6b82d4490d42d51f15d5e42fc451661dc2f85a8c7194114ed05f8b71d49909927425a2498a01d23c2689717654c3d89d1aa47c1a8aa37a5690218a2641e89f1aa5744e8fa09d20485022c882499a0ea1dc25077a5e2e84d43e9324a81349486287b10e0a48b10b0642fcb52f223c0f48584d3b409a3587b28c1244394e17a428d504d146b8832932408768191441944c95a0a24e8cd272254228250ba04821)
(br 76
(k 9 36 0x27ccf0c61d44504a0240892f0ca0e53534a23cb2859c1f9431162283511e2ccc315a2ac274af0b31b424d130b213c05b86a9a93a44c5984f146164959960ea6d88f9ae1b65f818b2a31c2e98503f85f09f88e84989eba995266b895704f114799a520e2bc5d08b7543b4d71570e417c7b0b898e3287796e9e846d3d6140f31de5fa7a3a82cd1d1ae3696113d0930ca638b71aea686151f1261d53911f4d44d43bc30c819ae9e839040a7a1020e9661750be51c9ca7a1a82fc375941dc6d06716f35c3d8bf16645cc290b13e47846cb33b419c47906678768d711648c3b9352063bc598350db1352464cc9c86b1143693f33c2fc99a1630c23c2cccf1266385f93518e95aba1861ac3a93a5a845d3f37a4d433d0f1a658c33d5d06a614938478da56c31d330751142c8ed2ea4b43e8e34942d49c9250b229c3e90a06390315e2dc3588d90b33c7690716336c568f34f41b476aba5a8278cf1d63cc8796506638c5587f14616c5f845094428cb14e1d43e8592542ea42c6992b0fe24c1142914e38d5d01a0f42d41e94330ab891f05a5f41281d06d47420c5593f22e4ac8789f15a0624f4bf1950f41b43aa3a2d49509c8ea474be91708a4ac638720b2b686390a018aea3aa5a5344f52512525a3e83a92d1744fcac9396b447438c2dd4319e27cc784598f47c27d632ce3a81c8da2d458c5d0fa9a829c0e91f22e2dd3515e22c56885274cd0cd028623c8f97e5a91d25a1b44186542c6b8d31962dc750b513e43c9c85b2563b43b46d06a4fc3297d2da534ba8d325a474cf15e1fc16a2cd3d2ca9a8ba94e26a4f4590ed0ea1c85a8ba06d33c1c8590fe29dad13d4944e47d0ed21415e3a88538c49)
(br 94
(k 7 25 0x4b84b8fa5a8b30973b43b48302a12d29c598ca20e1a88708396a6a85999614e2ccb705aa7a29c418358ea0d523a4b4751f4368ed28c2529a85518d4f45905395d28c6394d1da47c1a8650aa268a495a23e1f4598592ac4f496936a795d1aa26c6187d22e3b44f52f27616ada86aab249c8796909a5f4b683aa5a38c41d4d2524785a93d2545349490a0c740c5392f18638c5f90721e3ccc5)
(br 90
(br 66
(k 5 13 0x24a534638c51861dc3985f0ad13e2fc399590921a81d1164742e895)
(br 36
(k 8 27 0x2e98a29c1ad3535a08ac68d514635cba84b0c61488f09e1742a83d23a0b327c5180a0a30741548b10e13c8d9061f823d3d1dc1c812c338520b429c730aa20c75036c670451dc0687b04614c318598da1485d25c27c5385d12e20c798a318a27e5994d23a7686a88f146594534c505418a3b8fa6358129a08c618370c64d4d491b0ee4941ed3d01a1b42e8724ca85527e4d52918526ac08fa0745643913d5d425d6514d12e768799753141d4858c71860e4629250295948f1a90a69461ec5d8db17ea492b24a57435a9e81487d5749583e99e27a629256040be2282d0eab28ed22c8e862097594948c523a3b435)
(k 9 28 0xbb02a88f55c3f08f1d46783689f074518a193a18c23d8300531425c6503f0ba194638b71660b4228d63061946282d08a4588d97e0aa2fc358b305a054398a315607e6294e15a3145b8a313a3b83b8c515d2b52b06b08b1943a81e8da0da418949662742a83294e3cc174c501d23c930bb13321e17c3f87516e4fc838d511e0db1f52f10e4b8858d61de4d4958c71b6558479661aa114150671750f68985d9b618a6b82ecf32cc58cb71aa0aa4785d4670f62dc30c8f4bc40c7990e0ce5683e8c519e176818871ae36d3f27c5d4ca8b323e6d49491d26a5947693d10e1fc2283a8f33143985d86a5f836c9f1e62dc5f84f02a08c19cad0c6246478ab03393e6286da0618a4387329c30c6b4bc8ad0c64ccba8ce1148194627a2166d8ef23e2ec40d650353b49a8c546c256a68b72a646c1987b1462fc6183a95a0b46a86d18d4744f41ecc54d446c8b93518eb283e85557444c3a8651aa31c628a30662192620644c19cc31033145693a1c89518d296c69030ed49c36d1b1161dc9e83d5346a9b50b8a7aea836ccf18e4f58513d4fce8830d95216d485c45d4945649514b14d40c7689526658c4f53f5e42969e9712561f5bd31231a8e840c296caa3a495711955e44f47b25655c565a538a6742dd8513d314c690f18524a32a8e99d38ab184fd3d4a5811711bd4f49783935a724c29492369a88188f8d718a29679a7a2e242d4d11d1e67692709ea3e8d89eaf2494c4862ab2ba847cdb2061aa75887b4a2ae6b87708b49c35d3308f1ae40d1b067635650b712b14c8985f8fa0d63d8b31da2b43ac8f0121dc839030bf4f43ac87a3616e4a8338db3cc45d632ea103114978092926244f86d35c08a338b711e5d4c757429)))
(k 8 42 0x27a8986a979634699b533a26c9694d2d25b4499950f41149d23e23c1a95a25aac84e8120b44b49289a13d274750ba194032928da018a4a56b4a1760f55d0b714641c7785f15647c9788706a30c8b8a74d4322518fa0a722c1aa9e8ed2ec328968ea4746996d2d2574a68520bb24c8f91724a3b45905d9b61946989294e47c838b70394d4ac83b436b228b8ab19e1b61d4bf0d316429c929353556508b91b02752d0e4c323a49445aca174a682c96e5646a90a07d21c550a71aa2142a87d5d4c284e85d90e0831141909d43c1487f116194d48750b213c2e8bf3142064f4c526a1f4598ef1aa13c5386517e1746d8a30524b81e95d16e2ac598ed18a1544e88525424853485136134328b708a1da538431a6064494552b21c69686d1862ec598a32da4d4ae93d23a0f4c7))))))))))
(br 148
(br 52
(br 80
(k 9 26 0x2a827c2f1ae2ecb52ce38c1e83a8b531c52c4ccc71766286383a1ae27a638ba092208b38e345c1d49b08b8cf18e634698cb59d070b311e4e8b68da10721e26e31d6d2fa9a93934a47cce93d1655249298d067a4a5b4ceaba29a574c693d27231cb53340ea5b8c704e8c721c8f1ae1ec4d8bb3bc8399a3ac2e94b21e33c5d8d713510e63866b2a6144946396d2ba2743e8ce2965a88394b5543689c94926a5b4ae91b31a4953d09f1d408a658cf2cc19d170d63bd2b09293d2ca4b49a91724e1f61f659a9e1d44f50b0cf14caa8cb12b34c4ac8d93d25a6b89e9d60c33bd070b32564d90e074d50b715d14f27d171a626c3a8c72aa38c5752b1252c634c8d96513a6583aa720eab4865b1a2aa7792d0aa98e53cca92b3424e48b9253143bc4e9252562d4969aa25a9ea5e18616e1b45b4c545c4e4b527a1e63152b0c31992ecef15d354164629562cc3bcaea4a898a98eb0f323657496a7a2364b513029aba9c9891555a44dd9909fac6c2829c535b4938778cd27a2ac8f8b72c6134438b30450eb2d4a707d13514cd70b542c2aa2987d11e4e8578ba0f62dc7516319a13a14caf27a4bc8990b23622ccb05d1632dcc705d92e20c4581510e2ac5995518e2083ed5d24a2742a88f0fe31cb492d2da32c2099ea782dcb526c2741d423c9d0da4ccbb1a62bc30c8b2da5244085b93615e6683a0da26a2a89a9863ec4d48b0cd1347683a8fa26a2e88118523ce30cb26a34c5d8b54acdb)
(br 164
(k 9 31 0x33252c14e34cdb20e30c9796713623c23c65a420fa428ab19e3b46294d27a18a59c5d92f2aa4f5651353349d165234234cca4a020aaa4eb126145942bc4088b09a3b459aaa35c274bb19e4f4c2b1a1076255d02593d2da5949a92f0ce4e9aa2aa5fa1e5d9e6484598ab2164dc4986d9f619e9e8eb1861062cd1b2561168386193609ea3e4947b1364dc9590716627c2197e2ca5340295521438a1e6b298919a428ed34a4f4aea7e1b62a845d652bc31a3d8851b41f4aa93a04597e4b8a794e59c9793d07a4ac4f89b0da1549f90715e014d70d4aca5f4a695531414e3cc9992309f3acb190b1ec7d87997618a6692b04597e8389093621426c6d13a3a814c999430da534c489b1ecae99927e0ec41811166174c706b9e60f65f85fa0e1b4638cf1342fc2fcdb2ce52c2ad4f27a4ac29cc707d2140283b15e0fa1767988f9b64cc8594d15e58c3ccb327c21c9308525e1d46d9362ce36c428ab15e24c9e90608a1363e89a09f41c9d19c22ca58252ca6942e92125e4f435c751d623e63885354b510f29a2fa9e8c6aca4d4aa8aba962fa9d9770a596f6a45985d19a154628bdac64d46388d2ee4f4c2b7a17e3356d06554b2c61d4a739a714ce865157694639853aa174558b319a234b791b27e6f58909d2caae88fa4e18d5f5330b30a7afa35cd28a1b0a58c3e90f2ba2ce468b34943149d24e5b436c40a6a174a6b322c652cb785390f10e694c2a4a31c614ed08534a9f86da4e2cca689fa7a46c149352bc1b6409bd13a2fa3e887b1a4bc2e81d47d554115891da53436cc2a7a1251f55d1a531c2744d2d4c1)
(k 9 43 0x1143286d3148596325e1346d9131d634c6389312e6949e8251aa3344789b156635652563b4d69551de2cc3e81d2da4b40a720e14e5b9132c64f467aca0d634d551562ec3389b0fa3326a466ada16d045555352cc4293a614c69250c52aa4b4c112d6244d4d51854e44109a9072ca1745f91325e50c998cd1049f91729e6346a8ed5a41664cc9d5342ca9e89f2d25b48d0a58bf0c729c5b8a69de10a55842a260f43692f27a3345d98a2cc3e88f12e4d45905a8ca8898fb03a38cd298d25a34c59b223d8699aa31d550320c42fc2515541c1e8cd0da2342486a8ba624be829c9d2dc0ea2089b19e31c6b8bf106684c28b54f4c09390a75b42a8650d532c7686ba9a08b554c28b517e4288f0b290831cc51762cc0683d12e24c538552046045945948115e3bcc6a7a0240683d0aa174128ed1664849c87d34203d83d94e54cd68a58fa2428583e9863046b58d2d447b521b6b28d35543152d05aaaac4849565334ce862ada5a4a68d50821495d)))
(br 96
(k 9 47 0x314368a71943b4451261492d44d06a5b4a681d052554cc8cc95a4b42b55d06d2ca354aa93a06423e2bab18f318e634a6899a260529d863a86d68c281c96a41c1e8c74f42b43506d80a2a89e8c71d4b696900d55d595590598db6b4aeaaa18e2e80a5553bc10727a029bd09a0744d9990ca2fc718f36b4c2863aa61d4c5036d650b5554c49791d61480d39231cbe832b62052d288d029174b68b2a5a274634cd02a0d42a8752b2665a922ebc8a71a631cab99506a2ecea9770da0544699d18d5f4c29651d653c8d93f18a72427653c779bd6a45381500a1345683d0ca5e436d654f4998599333b4938554b524a0ba598d6b3a1940a8352faa887516556421c5503d0641758913a0c69570a5252f205495855392564c48752fa66866ada31a3bd4d0fb312134a38d722e334ac8750aaae9995248103291a24a188b32da314289950ba0fe6a8452ba29c0c89325a534cc9550722744105a82aa2d5ad0ea40b1a6742d5891555f5a904a334e49d1342564d89392d22aabc8bc8ef5342d5172da4b435abcaba354cc8ae91a2747d02286d89a194639a51e64fccc875204668d68da3b4128350ba428928c68695ad14657c4990f1362b40a58d0fa714be85109a495552666743291b27e0d4694aa98d4f40a89e81a1a5524cd0aa2140a4c6925292c28928cd18aa88beb9218aac9890395a44f4752042049d0815b46a814882234cc92d764166408aa83a8175552d4368aa8bb354493922569e999524555d90ca05aaaa148621020c89f29a2341c96d1062b4968852f42b427a24ab2963165654539d524e2b41e9026b44f58d18d2faaab5206d3158501d1446354d2da564614bd05d624e89a12725a49681533257415d204a8a9210455032094228d513a2141c8120ea20535)
(br 80
(br 36
(br 64
(k 8 31 0x5558d0b514a9387f17610c2d51b1da33421e95b1a5a8c71de0d4e69b514a127634abb22154ceb9229ebe8c51914d4b782d5850bd6353d18d0ce674899354cca588593532a5342c8a510a1b616a9e8cd644978ed22e9f8334c55b4214c68a4a9a46cde9c927a45d6514d2aa5949f9854945f4a684daaa46c719a927a16a9f82c98a4d4554551dad680c36354943c218bd14b2de53cb530a4fc8995724e5f48d96514a334b69c962433c62863a6a2f4c698914a17a758cd4b4214c28a526a41ca49a61676341ded6aaa6d4718093aa6146b8d316e2f42152d33a3146b5072fa18ab68a5155594a68caa6a53c59452936352e49595440fa654b792d0f644cceb5a5540a8352ca2944d8e32da614a7aba2aa574d68155551f4519651353344685d0da146334a787a08a18ec290a1c657495b1a2ba4d81e8d30aa174668cf41c768a691331569)
(k 9 31 0x4510644c57489917494574cd2b22c8a52723b4629a931a0fe4291a25625a638d616e31c730a490a3d8958c71341ec618fa10a1ec256578b51962ecae8228f630c5305a2dc558730826d80d6618a7156314851da2dc8b92d0e62ec5282298e19cae85d8fa718468db18e2e8668e3146196b38669b60b46a8a50cf1746b8410bb16a25d9108b41d350d696a4dc938d71962acc688d39244c718412b24b40fa38c4507d574268c715e0b4cd0ba0541f4a516e19e35c96913354b3038c8b1766192d14a2cc5788f3920554d42cb2221463822a260faac89a8ba3145b9de1aa2ba92a7a26c25641866a1e3bc2e9171aa116aa8618b51aa2ac6690e0f636cf30ab1fc528b70831de29c5588b186314898db27c18cc706d95e13e3188718e2dc528be4b4090a885d1ae34c6a8cb15631c67a922ec3396d1da44c9e8cd26a5741d05290710729c9a85d9c614e518ae9351fc174339aa3e93d34a1169683d1da3145745916e23cbd0450450f317a5d84f986358228860f66d84d09f15c2ec8d0228f62345d0833bc574d70cf31c0f62f44507b33ca30d70cf2d435cf32cc05d9e62988a1044d90718e3f834c5523c18a31d6306a55836c628c70aa34c1a84b97a0fc0302a6742b88f0fe5b81ae9a8831362d42d4db1663d89a8fe1543346d9070124bc5e85aaba4f86947b13e4b4ed0d718e1365d8570ce28c9ea4a0bb0bb4bd2527a38cc291a1785d92b0bd27a314b542c292b18b510f22e2dd652da4281fd3d292544428c31da67436d250ed2342e96d1ad1b6d09694dc6d))
(br 44
(k 9 37 0x2926b4669863345b8b31b628c0484d3422ba334b19851b65d93b22629e59d1f0b70da9a81fc368ad1661349aaba615ad19e928a895d654684bd1020cd5f4c515d04ad7d11a655a931475a7a0eac68d28c28da56cab8bd226334c6b222ba4f5390e318eac8575352b29681ed3517ab682cc9e8cd29618e43c3a913574234898811663340a916634778ad494664db2b24e4b6af216e0c5694ae8b3334cc93925a1345187b15a6145e93531aa68336298da03d8da22cbb1ae41c558eb0ce1fc568410bb1d49f10e0dc27cc31460da22c22c8d31c578a70722056509711a22c858639262b4c687517a4b45788729a0dc408ba19a24a2e87a0699b64ac8b8b3494ac92d1162044396d29a574579da0ea14e5794b0a74e4268d31662b46182a97a0ea29d2d075574c689284a24a0688b1460d42e8ed5541ac1e632c5e8ea574d693d18618c3585d95a0663388b29a33419a4f94d18e4f4c2881226468aa5b420457a5a6342ec250814d41e84694611a0f45d0cd59405f204879353347b1141d46290f2660341293d21633c618bd12608a29cc716614e4598d0f628c2e9aa31a614c89792fa3ac6386787b1864cc299830c7564799131d62563bcad8c338c2ad0b0ab1fc5ba9a18e968a8a5e25631cb69a625a8b8a69172da4aced09c8e32bc3a90f16e30c768d31e61da959b615e6a8458698c76b46294f5541171acc32b4594a69a13525649c8af14e4b46392b3341d6698630f62bc799170ba22c36c8f8c712e34cbc8a30cd28e31c3f87b10e2aca74946647510742c6647798a18a31c6991738c43d6d12b26619e6d867b1a1f6114ab9335644ad251a53342bc7f2b6a68618e32b430c6784fa5e36ced52485)
(br 70
(k 0 0 0x0)
(br 94
(k 8 23 0xc341c3d85990e1b65389f0c723c5b96a4b45b49e92f2161340694d2aa2b2968830e621cc507d0941b4451aa16a31a18e5a8ce4cc4d51b18d33ab499909e9592d53f2a209636c3e9692b27d8d525618c9e85b0e40881c90244c1093533a5555d05d3229681498a18a1746d1d44d4ae80d30a0946a9a61b60d64790722621c41c41c7d25c398659162aa45cd30392dc155204b72161745548f0fe25e6d96a0b74d423d851b4614be88b0754f46180d0e653443881314644ad12f07d0a49e9aa2a85d8971161343e94a03d8ea4d4b710e27c0da498368fa534c687b25c21cc70751cc1f4830c722c5288204d8da5a96d29a0f496814a6a16a4384d8421040a84513e294128ad10635409)
(br 174
(k 8 28 0x4998e34c6795b09f3ec26d170c727a838e30750aa538ab10f0ea568b29a135c5e49eb0a0da614ac9954ac77845c638b72263bdad2cc684ce96906a21c3aa6a12b20ed68e31f41d4cb0c70b541c878ef22e35d550568ea6a81e8b529418e22836cb71de0c716e6d8d70fa32c9f1d4558369660ec1144f0b728c438d50942dc12f41c812d4128f30f617603f8ce2dc899020943e96a3cc45c7b27c44c2d4fb2566d83a9de0ea2d45b94608a2682989f1e645c478b71de19c639ae2b26981d48115630d3d0c70d74f4b31250ea568639aa1c80742ec6d26a31c75116072928b49963545295915630c2ec7d3322cc4106d2fa6543d88710f22e9a93d0b541c0e96505a24a634b699d36a4acca9592d24d48114e0da638a533419e30cdb11e41c0ae618cf3bc2ccd30b33546693a08a0da5a9513425a4cc9592da674c69b532a61477836a6a0342088702a554128d513a29409)
(br 28
(k 9 36 0x958bb14c3e8b2a9e30c718629de5b452c6d8799261b613e6592b1f42d4578cf12e334618c51560ec7b03d16a5181764f8af43c6792712e19c518c629e8b8519de0ea0a31f4ef18a3342a8cb1564e8d54d41d49a8cd15626a77a0e1765689b03faaa07330d3516e3140688218d5253d0cb08a4b4c70b506399634cad8ed27c778b393d314498cf1762ac3d8b715a634518d501ac282d45a47d4d44d18d644639791794fc558cd534ce9d537a6948d8d32a24d43356909fa9eac83f8a8976aa85a95516e3bc299355f42565a9da5b414d2d05baaa0873bd3527427431c6731ab283e89a0b54949a8acaaa7248986a0b534a564558c77144b8bb10729e9792d0a6334c501e9767189b05a8a313a228ef1b656835c6da4a24a978b719959458d8d163564b4951236332968659da34a9a82a9a61da898638b514e518ad0db1de4e9c91d430ac692d4f4810229b61d4338d319e23c578ad25e42c6a8c518e2e80909586195e51c8991f20e53d552fa4fc558b718a3346a9990b50cf19a578552aa314558b709aa68a48cf226334d09992728b85a98e0c76152d04127e1ec228c722e928aa8e608131c968ea18e3b45d087a92494628c725a174579de1e63e90a00a63396a1f42d902229392da0241282046715527477a6a16a2e846c814f41349b04538c658b703f9023345789709e16c129852b43344109d354b3)
(k 9 34 0x1890958815542b49a96a5f55104ac3d4958d1355949c82cc958ef1b67348b8ed34ad68350aa6a43a97d1654e4638da1d126a6249f90f26e31c539170ba24c438c536a204d29a92725f5ad3344d4b2a7a342a680ba368db26e44c76b524f4d098934a6346a8a55b4594a693d7244fcc69395e4634bc93d1aa1549cab210e10727a46c1156505d6248109a154b51a532c22ca30c32b4114cd0b2b529a8ab027965494778c722e4ac699593524d46d0a88da4d59d1a91ae4acbb89f16642cea8b2af26245695537abe8d28817242cced11f1de3129595524e564b293d236c696d0ad16635c63a9a051a562d5250b5554b694d1963e8ac89fb123bcce86daca554698cb156154b6877a6a3148b8c70f41d4d55243692e518368f635c638cb16e2ad3514e1341a87520e061ada1ec4394b1029a98a1c652866b6a102a689b15a354d29892fa53cb299d2f263476ad2063ada368cd22626c5693d2b2354c69890aa968968a788b94e4ac7189b16649c568cf11e1a6268af18e32c559b610f1b4678c51de2cc5690b04099e228ab28c216678cb1f46a8a504096a314638d31462ac0490e27ac6b0a035aaa59c6598514636c7181b53f4f54913e0da7684106d594b694d1551f40e8ad0414b4b489ea726341743d151334204351aa2940d05b9851d44791327a28c618ab15a0769766d8c70ba1f4678ab186368618ad21c1b4568761de6283f99a13e31cb504fa6a5b43d8cf1862ac1d84f15e334da9ad18a1141d0658fa598091aa29425)))))))
(br 48
(br 82
(k 8 37 0x25c5f8ab2d25e8af0be34c668cf1ae354d29950490bd2142f52d17e2746699526c9a8b514d4cc1f41f42f4bf1246a8cf12627446a2e2aa1e6a69660fa43dd90bb4e4484578bb19e2ac5f8b50ca234149391552cc319d919a53815e4b4bd1a6248cf29a334484b38cd17e9a89d11a3556d05e8a71d62ec899071a63cc678cd1ae2344132a09499aa21de478c89350492f4090652d24d419042882638124aa97a7683292d11461525135594334813325e4ae8ad)
(br 70
(k 6 20 0x2044b8a70fe28c334af4943a8718eb166204c721630c498ab164128524c7186428d50594841646d1de2ba5e89d)
(br 78
(k 6 12 0x855246783da6a26a9e85b8826d8ef0ad8c6778a330c408ed5541d4cb0779464d4d50bc96e3bc6a86515a59495a26332575170651661f4cd)
(br 86
(k 8 30 0x1544bc59076aaa42ce28ab0e4bd1274b49793305b30c9086d9164282ca7a116148a6a7e0851ec61b6a3546686d2ba05b88397e174578db1061b48b484428cd0ca0e4a6af2136214b50b52baca8614591865e4ae82c96e49c8791f29a6b4a4aca1e612e718a715614e428429da2a289a4a1490971162c8c3554668b50bb494494db06d5b4595370853b417aaa96d10a9c8aaad257517022cbf214ae8cd16a36c4d842a5e1aa6b8650da0a7554c34ac3545b9661b6214969b50930d3214590b52dc3985b9360b530c6d85227e9288f8931b62dccd01e8b21d41a62c8cb17a2dd551864585f8fb11e17e29d0f0fe13334c9f96e32c83aca1260f43292f1862d4d720435c2ba4b88f126484459252165e46b85d9b61447504595d15eaa88314f50cc29252fc5986a9865343546505397e24c8594b0974849785e96e0b29687db0a36c5594d214ef)
(br 106
(k 5 24 0xc321658c7d85f8ce428d317635d550ca4f4b49512ca494478292ba1b49a8cb16624a085554b4b223e88b)
(br 54
(k 7 26 0xa88bd2ba2acca8cd1ae3b447979634d483d09a20c3e81506a674c88492d2544b519e31c2f88f27e0f47686527a0526b8831350e549204b6814aca11425c7525a34c4583a8bd32a16c6988b2da4b49b03f086928410b225a49485)
(br 50
(k 7 23 0x5b49693d24a114b28810b510f15e6d875524bc8e31e62dc7993907528ebc96a5440696d24a0f4494850b526c9697e1026b89a8ed29a6785793d12d2fc590af34c29c4d99a32c35c8f09e94d15e4e42496a4d4b312b3bc2148b)
(k 9 36 0x558529e80505a5741e8a736a20ca89850fa4081509a04d6153512109a2fc04aaa1660fc670b30742a8af32229a4282584294e1ac5d95d15e19c1e8ab25a10206b25a5194d0ce10657820c5ed0f554970351fc5583e9da4293d09a0f40d5352ba2c851c850940d4044878fa134b519616a598d49551c631c968d31762aa2088b0a62dc1e8af1662925f8cb0b2148022c887190a3e8ab02a2aa409a51da4f49c92d07a20c9b2f428c2aa2c94e2d4678551763cc2f81d2f235c2685d1962cc4588f1142f2554b514e764c889b30a4b42a83216631ca992b1b64d45f8a314e1540e88313621457a4a12626c5f83195e4ac8b8521f4278bd2d4cc98931a0f40888b08a3b4ce82f46383d0bd26c8b8ef0b536c6988b0a424c5f1da32d4932220c1a8412a21644282ca5a5a42dc5a88505529c578450af1642f8579060af164970325e4478409ae14e65842c8334c1463e916aa81f4b511e31c2f8ef04a13c458248821140e8351ae34c5b8830b216c659355742ed251d46a44d47d10629c28c750aa1ec269253222bc4299a0499026d88509ab2851829c5190621c20d0b0299264ccbf2141a8cb08526c176418fa0f4148b30518b30a44d86d8858cf236518fa31c5b8af1492142296a051aa62bd490b29a8538838fa15418caf1e62cc5b8cb30c16a3b4698bb1ae5749e90b6149a8a72f230c979560a730c3e8ab25e2ec214810850d4148252ba1022ba5547d08a4bc36c8508530c6355115e5a8698b722658c5599917651cce9692a2574bc8a30ba35c1f4f31c6a98aab2a2aab68164853b42d53d0b315e2ac2083508a5753525c1d63e84299e35c0d4c715e0242291e0810a43e9b508a2bca893533431c4087d2aa214229511663d8c887d4941026d99959439))))))))
(br 82
(k 5 19 0xc2b523145f96d18534ca883aa5a0ea669990a34d456896b9215914e2b55d0643389d0aa21490991)
(br 44
(k 7 24 0x1b15542fc216629211b621c3994e4286dada16e5553d05598e96842aca10a2fc9f03290a45896b1a1da7584b9a62cc214598bb31a43c678b72421f4be99522e4b43a93d17e6682eccd0ea10a969462164b45954d17a17e9088d23e29c34d850ba3b49e8bb0e31769295a0b315abcaba12e9a849aaa21c908cb0ba4f46682d8a34946b8152ba568ab06a33c768eb1764d4418c70aa1f43d)
(br 70
(k 1 0 0x125)
(br 154
(k 6 18 0x14b34a34abeb06c098518554c9e96d07b16eb282d5552da90b522da9695d0bd07a54cb299d0ca34c96b625a42909f17a1c89d0c52365f4aa88b1a63344eb22199524cb051b2227419)
(br 150
(k 5 18 0x1462b44585f19623c4f8a72ca1f45998133a654a896d35a3342ecc5)
(br 164
(k 9 31 0x6d99158c759270fe33c5f89711661c639890753349f8bd0cd2142a82cc9d2560f4ae8f303245c718d717e31c458ad1769085e85532a33c638b317e22c9f8cd27aac836b527244945db3224a329850c49850ea322538c6afa9287db2a47c858ca92631a9e8ed1330cd43c838c753436c36cbf19a30c678c759493837a6a4293220141a85d0f69e83d0fa71429ec4aba17e5699948417422cc397652cc68c317eaa89f85687e0a84795d0ba1b43293d2f436c5d8d70bd0d4550ad07d28c9d14d0672b4852d42d45192f22e42c6d8f312630c718bf19a4ac33ca7a7a2ae758cb13632a5689d27649cb68851de8d85e8bb0ba4846b8b315628c5f93d24a33462c0f6909630ca45c4991e25e4cca700a1465989f053a5e0d45f87b2566655d08f2ba41cbe97a27ab284f98d53420e4796525629c2886b0ba5580fda90ea17cc692735c5649092755418642c4f8ca4188d90a274b509d135a506b8f30f653492895aaa5a89ea3600a2a87995608f535990798521ec5e9653323b46d19626c534aa90a3324e98a09d554428bd2ba29a668d71665b49e9a608a174312929552ba30c188d72d40a8350ea064628b288fb121f40a99d2565f43a8c53342a96d10a12527c76b322740a4ef17a7255115529a4945d8cd07a4f45185f83d92b35a58c438c31d631c67b523343a96514d8725e31ac88bd04faa28383e87a312ad8a8862b0ebe8bea9e3126b84295618aa688791b2ca31c9390712b61dc91a920e768c685396525e9f81d2969e96a1ad20e1f43a96a0d55d03d19a4949b0bb34c49)
(k 9 30 0x9e84fc6d4944946501a19c4959930a0d41e85f83a99a33ca717e47ccc9631062aca79b60bb595851ae0ad6b4091ad2cc0d4a68936442e853cdb13e1ec5388b2ca47c1eab234a7682b41a9ad30a6d98d4f4b501d53d153534b28fb2d4b683d46c334d303d12636c3a8aa2d215aa69592da4283e98d27a5749d0275ad30a15a428b536c2e8a58ce22d5503a89d29e2fcac93d30a9f98a06a56442d55166534b28574754f4cc94f17e0741d4851a60f4c702a8ab1462cc7687d2741ec50c7d93b22c5f8aa88b28e8393703e9b64e83e8aa3b43ed1b0f64b8a70be6acab8bf2362cc4183507a0745585f95a18ea58c30aa2753d2d425c653320972d4a9a7e13a42862ada0aa69a423321d4ac96d242136214bd8b315a63c0c95b12128c4b8bf1ae31c45aaa694c29debc817e9286512e674768d309231aaa85246cbe856b0a0243e83102a0d49095934a1472ae69436c6398d554938ab2fa4cc52cd9a7e27aad86d93e2fa554c313d4946b49e91759436c27c312ce29c49aa219e2fd1b0a42aabc98931a054929512ca6b84ec9091658c8b92b2ca55c998651854fca8ab213d0a49097d22e22cc489f3b4b505b87b1e645c4f9592661492b0ce5f424d3f18627ad68bd25e674b29252a262862ada6642a885322275a9)))))))))))
(br 76
(br 188
(br 119
(k 9 34 0x30c47c47c7184a20c2e91d494ac9750972fa5b457aa24745196127231c2057529a428910da614ae87d0e49e88d0609c60c728ca713e474c2891136174578ea06311f29c4698249c8d90f1064ec4f85789b11627cb7156474950950aa9391066086b1562dc4f9c629c489b60954f4a6a160c138c8588d1225981e95a23e5285294334a6149b89513e43c2553910a49c304528af1164940c83938a4fc24e53a8e2442948532a1c62e836ce321630c7f0c1204495370956b455c9da7a61555166071982aa90f2da46c9e8c313e2446b23a5f88d8671162bca691d23e30c610758d622c20c3f93b30cab9131b648cc289512f304558b30751426389eab219747463a9a2ea27a8e94d46c2446da3e494b50918bf4f4ac9131c6754ba9992ba2bc2d51b30a2dc9c89ea3e1f44748587d0b25b4ae91b1c61d43d8a1254538a51b6498408750da045304b514a4e88f95d11355429d3d236534d70c31165b4c087d23a4fc4b8a72b22cc4a89127a1461461b84aa4e40c49d390c322c35d1b04560455d1d08b13c51c4f4d71b621c5444753d2541c84a86a2853f052d3d2043091d2724896a25e156a390b2941711749392528e5a9592725741c86112e0d42c87d2fccf)
(br 129
(k 8 29 0x19a1d4528ab15542c498b527e9c87d0ba274568a51662d4b09512aa6b4659da4ec304a18cd16a4a8a1a8e1da8d82d5553ec6b89389caca4eccf0e344c1ae408b54cc4ecaaae21b441cba9552720a71d452a5e2555d14d2aaac8a68c2a0e42c4aa460cf0c729c5599515a6b45745aa0e9783298612a9b8cf95e19e498ae9ae15e574a898d38a35c5a92332ab88679651654bd1b0c76144bc538c31964dc5993323620c798ad42d3d155065aca19a4a85a8616b53d1432b46189f1f61f630d0f12f49c2d4d733244d1d)
(br 109
(k 9 28 0x1370ca50c4089515a654c291316a27e2d63b49f85d2ee8f9531865c5552c20e346c7593f1271da89a9a1da7d8468aaa3e9d81ed1f24c3083a93a2e25385a96531a58c47d1342c047a9a9ba3642c8f99e10a216768cf48c08547c7189d08a50cc697524e594a983a9daaaa5e2162dc50ce35745947194f1ae574b396123e24ea1a662e224ec291f2baac82dc578ad254b886d09531c9f8d70608cd754d69712aa1b49308d5742dd230cd29c244ed21633c31ca131a27447c4bc4990b2b230a5c49c8911ae2fc53a3eb2836b2a25eaa98d0b75d44bc8f93a2ea615230b7284898ea0aa83d9ae3f89347c91876a5e5744e88d84fd1b1141a85d35a6049188333c6188f8c742c17e35c678770f6274ae829204c28af2442745785788a7985b8cf18e4bc6189d2163696a9e85f8fe2846b92726e4ec9788d29a1741ac653b42189b2661dcb08a692e1da9e8a718614e6688f8c204a4bc408ed2b42b49790f0ad54c3347d0c76145f9c6182ae86690f33c1550cc3d8ad47c4f95d04a3aca18c32d525)
(k 9 32 0x859c650c38ca89333021b44e91b14a8f91311f3cc47cb50bf30c47cfb11335cc11da2449990b23a5c44d821c8587599a3eca71364283a87a16e30c358cb284a687d16619a4682151f23a1f49990b10b3349503a8b24593d08509f29cb18d71e643cb49592720c309485aca4cc9e8951943045d04a9551da1949f2b430493093184254a50930d71ac428751561fc5b8c324a334b50ba8ea2045f8952b2544a691d2160ea668b30750f42e83a96a0ba4987d14a18814e92ae2474e682d15e4cc475652d25849c84e51d34a44c3e98305ac281824293e1963a9612d24e5990ca2940e6668651164a86648396130a4e46093e35cb52b220ea693d0c222826eca866aca52cb493925e584d297d27c4985b8c11662d4ed2b21ae9e8da2aa2d4328c32ca4cc9e8cd14a4e86591f1da2aca78b304f867494fb28646c58d3d14a13e6b99e9f829c83a4a5645294d29e266898951264e4a193d1163cc544ed24627e8d8e35744e44f97f28e08f4bca3aba56448d4d12549c5745a94712aaa89304aa7a8f871a3a1c652d710338c11062ad3929648c4589c9a62cca19372b22d4c79852f649493849a9a1168e91f44c44cd71272664750b09ca5e67838cc130e2bca388b27642c3089516a33c8f8d71968784f91f19a294a195716a33c838ae9074bc38c8ea4e27234d3314d5844cd2512529c5c50b2b22ea42c3351f30a03a5a90724a9e8839ae13947492a1eb38534b0a16554b98bf20e254a792f2720cd4751f099a0e2553d07523a9b88591305d284439a60ab4f48e8b525e534a389b35c4750f0a713d1072d50b5744f41fc1fceb16658c9994327648c8793d47d251251634f4cf4fc24a4fc918e32c27594d2b24f42e89ea16574214928478da5341d53f30a838a312a06a5291d1ae2724950f3b4c7))))
(br 156
(k 9 39 0x4747518ec29ad0372264a88f06a668d71660b6608c28fa17431c6531a0d21f49a8651ae2ccd691f5d4ce87193f474be90734a2b49581508a46c9388d0fa4d429d5111b59429d176144d5ad05f9c61a89aada1b64d4ba8871661f4608ab1261ec9788d0ba564b69ad47c4885d53d0f45ac8b8c327e234ac96d1b411b4f49a875254651756344d59d16423e49c9785d35a0f4b28ad1655516d0ea6d4c692b1b63bc668c32141511d4b69474d4c294a26a1223a8a332e5541a92b10a6b452a5a09a8a50a49197d1655acba9596142e9a531a1b431c8d92b4f46188525e4745999e0da4d417e9e99e2cc2e953186474b513518f2c633c9b95934a4a8b51665a4ce9511a6294c6a6617511f2eab293307a194be8fb19e2cc7793531a8e92d6645cc5383a92d11f54419e3a96ac284fccf1b42545a9261f653d1b1556d461d8d1513bc618ad23a16533c47d355b42b6c396b1f6a6848cb2b0aae99d13512a3345ac7d9b522e3bc8983a98e4288b0d233a2e87d0da085544ab0aaaa20956d07563433cb315a2ca6180a475294e313513518e8f93729e40c4790722e2b433cb514a1963a98d1853bc9791351c2a29a8568ea2145aa6616a0fe24cdb23e54c24c678579c6638ad0c72662345688b146658679861b63cccd0c75b4574d30af0cf2d52b0db1e618c8995319630c998ad16e2346981b8b21acb305d0c72d424aaa12a53a7a5088e93d31a5546101946b2d45585d06a46c0681505a5a4b994737a694c68ad11a1f49689107a1d44296d0652a231c819532b64fcbe9072560749792d12acc861092294ed)
(br 180
(k 9 34 0xba2ba50c699751563bc7d91f30a1611d42e97e35991071b1e3e8d490e58c0a5370292ac7d8c716350ccd0af11f28e50c752c654463aca1371f6b08c8aca27c47c998d227e3696e03a9c6b0aaa30c59a6a5b451c7d84aa3e8e83689514e5684d56536a4eca793735a44c479d933a5b4a39512aa608574ba9a1102174499551c638a3287d19ec89510521c832b1a0578ca24c458cf1061b6aa8910db106584b336a083644870751b447c8d92f2b643c3587509f5847d0b30cf5856d0db10e18671b522ac608538830ab1f4cd0b718651a6a15e5286d87511e554a58b3226188ad1024e84acdaade47c4d46311f2dea988f38a4fc6844ea6626ad297530a23a49d651a111d594318ef16658d5b22653c575550da634568c20cd2550b1a914a22c6d91718e6644e9612ba254ed0a521413558407a2cd354ac858912745698d133594a89551da474188852ea6744082953415e4a834827eb28da5b81b4b70a41b5854d45296d0e35545384910a1515549a87d0e4c689a9655348584a9da16e1b63a83d0ba22c6690204a3b43689312e0e4b315a06d0729a94d31c14e229cd36a22cd499122e46c939992660da6453513533cce96d1265d4c3135574a11650a153559)
(br 204
(br 176
(k 8 30 0x30a5098d1d60b4d68910d21f42e865094998e31660b41a87d0ca1740c81d07a2445a82e99e544a5a4a0cf0fe32c5a85a9ae28c3ea4a44c858b31b42b49305a90aa6822c598da2bc3e8bf16a6148194d18e194ed015a328392dc6d11a6d448d4d16625a3487d1466544293a1420ca36ada18d1d44e95129419e96aea0ad1ae32c7525a24c858cf1163b4639952ea1da5a9ad29a27428c7d012244468928a199e36aba031294489952ca2d5590b519e31cba856a4a8e84cc1d437037142679b623ac18638194db30c630cf24a9f8348310ea538ba94a07a50c4fcfb07193a3585d16a0ea6b838c5593a1d47d0a712252a5e1c61f4488690725fa6a143256574312161b45091d0cf2d4428189da56495)
(k 9 35 0xa7099a5636c599170123b58d0ed6941b6a891e0a590ab2a7e166c28c2a2602cce334cd28755446b8a730a2a27680912256812b0292895092aa24dc8e95f28e1d4c0b2a34a5c53516524c2150b2fa2cab6857a5a0ef494998bf1562cc518852164b4768ba3b24959d2ea5346795d075a6a3a2c69ad11e4fcad91f0c28e30e410d7531a46c8b92f2c657ca5a3e23e6b98b2ce18c5903a9c6ae9a50593ec47c8f0f356c23a2c9dab29130978974942ba69a662c69591b3aa2cee2830b6a2baa793f097694c28af2b6254ad03aa6a49853c76aba1825d48d90312657c7695d34ab29131650445955b0ae982c694b5c467833c7d92512626c4781d15a24ab1aca0e49595b1666d47696a42c1333b4568b25743e9a527e24cc290b16a5d467935534534aeada15e96b221913055912506d0772145398b12642c14ced0b723c3cdb512544c3b48d1255756503a26c7192b15a04ae6831d3f6543e842a9a2d4d4816a3aaba07719e6d82520e2c663d2f14669431c8706d5748995b12642c718a99da1aea688d0db2b447c4f96a22c49435d4f18e30c838ad2b638c99a2eb2b2216a2e836c252c621cc28a306e204ba8e316b12b65c358e31d4ce8c88c6376da85d35a24c3e8a74d4186b28c710229c594391962cc5687d0ba574ba98d5b403d64425254594c28db16630c4a8cb56412525ccb0db34c4990b0a333c539b514712e46c3581d1964d45695e19e7788b13f40c4948111a1f419e929132cc33c5d05684ad483ab3a10a4a81c8ef05d36cb507799e4fc759272ca24ea58db22642c36ca72b238cd49860c35948fadaa89422e648cba8fb21656cb693328623e97899a563b4ae8ab15a28c898859754b436c9796a214ac93a04d83293a28d7117e614c68ef15a2ca1295909d57427475125074858ed0bac88090fa6a44285b902544184951220c4a5))
(k 8 29 0x22ac25f4468490ba2845a91f00984ada925e64450ae251cb52ae28e3bc6995720ce29a51824b46689113a2353d2ea02fc454f4819272d58513d3b40ed5358533a4f4c88b200999e3bd2b16e3cc8789f122164e292d1b42a24fcb094f28641c8f93d28e2446d1ad204aa8c2ace0ca818a516345c87aca14e2d53f1b348cbb9130f64bcb79570b547cc08d28b21f69689d0c7584635334f452833d3d19a34c658c10224bc8185933aa889690a27c5557d2ea0aab5231cb08a5322969da16a23c6d11a59475040d2b2ae53c1290703d51c798ef4f4528310b51144f4b307513e43ce286a2744888d33a1f4a88b2b0a5b4ba94d1651655d05a8148ba71438c4acbf14e2dc4accf15eca8b086208a0942eb4a2343cc598da1611746502cb2a6088faca9e8a795d2e2a390f13e0c14fd551611e6284ed095a7a15d15e604cd36230a574149a508a095713221f45913e2845756533a554b08ed1d43b57515d29495)))))
(br 82
(k 6 28 0x21cbd18d5549a95128e5e8c70765b467844c7b14633c8b06126c4188f10a02422d2108b3b422d656a4ae86291a3540e83108a18c4f851)
(br 156
(br 52
(br 164
(k 9 32 0x8b879ad6266318509c60b29961d4a10cb24c778d70ba2fc31c8d8f630c5f4b28b53b22ccb890732e668b8890b0a5f49996518635abb99e9e835d3d1f62fc779893543346a91a13d4cd5d018e14b8a744b685d35a5f4d2814aca9e8451a62fc3091718627c5988d23c3e88503ccb54f54d0838c623c7187d27645c22c8d8d32d262d5d2da214b2b1a0d5614d29d117e334d48c32ba59427a6a96a1847987d10a5353f0538db4d45596d27e634a68b313623c7195d11a6084a8b296a35461839166575550eb18e38c2e89b1b653417335d650f351c1ed5d2aa624818938c11e65546b1f65a8bd9a60652d4c30851b46583d9662ca4685ec5917e0a49e8b30da4783d8cf19623c4a8851d43e9da13d1d42e97d29a27c478cb2aa3ac9a8619553065cc4d99f17e4bc26a8baee534ae9330af46c2448f1aab28c10d52343553b2da2e2a787d1da5d81164d4338759aa4fcb529c2d49b0bb3cc3548f1a610e3681b53d2ba624aa8d51a638c3088f0ca4d4b30912fc1ec4795d2ac3e88d1da3044d05b17e2a8a14f46389f0ba134328ab1660cb2bc638f31271d48b93325427a4884a0bab68d508bad69a81487527a1e80a5755940aa2853d2ec4f58d063a7a21c6d0cb14e31c6798d33a23ccd0cd27a284778bb09aa685790a1f46089e8c71de2ec188478da3546088519a4686b8aa9e64f48189a97626a618c710333c3a866a9a1b4534c12fa634778852d45540f56d0cd614a686d0cf27ab28deae22aac68978ef2ec6a84a8cd23c2d4751821f44509a86e26a5a87d18e304c189a89a2ec4688527e23c3ed6731acc82fcbab323ec958b2b3a2caa58b2b1a4bc2693f2fa3522bd3d11f5545f4751865343e8bb3b4c5)
(br 96
(k 5 17 0x8a7692d053acac28ef16a0a408a42aaa13459b526749e88d29a4d4ae971)
(br 80
(k 9 25 0x3a94329e754e288f2b64b46d2fa534cbaca56c2bce325622c598ef29a574368db1769a9c9135174d68550c52540aa5947518a18a5a86292b5f496862aea25aad8ba8b2624aeaaa2560da5ab1a51c6785a85b83f9b62281d2b638c2ec550c73144586d8b22343e84939211e3685352b13545c638cf1b62cc4687d2ba0f65a8b2b1a23ccd04d4b529a6d46788d595ad0753541644d4c53127240a8cf05a6b46a9b52b6534c68cd11a575750ad8ba96e51ca98e311a354c50da1543157d15636ce49b50f31b638c758fb594ae8cf1664a818e488ea154c6a3ac2859c4a85d16b52c778668c71b53534a18c8982ea9a2348e82eaaa29a4b48f09536c4b4d52ea18ac680d0fa5756d058d8536cc596d16d31c8392b206166a685aa9e256aa86a89527e48c41d2b5f447d8d0978aa31c6a89796a29e4587d8c51d64dd1b14f44c8e91f0671aa9589191d1e63ec9b8af15d40c5ad532aa44c4bcc523e4ac9505d0452d4b311f03a36b420db614d695311d40c9598d13729eb6846a8e075a062a66392a6957506b23659b5216a1b4629a90b261822cc50cd14e4ac950ea196354fb0c540c1225383a12aae8458f314e228458e322646cb28db1566187997612a5982283fa06314498db1e65a8458b518e3ecd185d11e3685d8eb11b2bc60cc72dd710cb1572dcda8d518a19c959034cd3d)
(k 9 41 0x255853140ea62b625343148522e4cc0684d33a1f4e892d07d85d0fad892f07a30c22aaa30a2559935a0cd315351a523429c6d85386d94b26646c779471264acad8830932fcb51751642d4c325e6d40b51d49f16e66a6a0bb3cd2d0b51b411f0a4619334d4b309a98a5d56d047d353aa51c658ea4b4718cf1765b4af0b52ac4d81642285226c558414f48e85d1da0ed5949e82ccb518e31420631d1d29646caaa7a1da4f49105aa7ab287da263ad752b612331d471555a4be8368959173356d1692c69989e9752565a4ab98927e6784f83d93d54c4fd2315545c49c8daca27aa39890fb47453ccf614950a987b17633cda8c321e624c696a474768fa1ae14719a5cc4f8db3121ac4132c2e91d18634c3385523409531495a6a34c5d84d11a1f4da85d2da634968ed0ed2459903b4b51761491325a4746791f0b55d4c688ea7a1652d4768825a42444d2da32c46b5a35c3d8fb19a27ca395513d2ec6793316647c2fcf31866b4b50752aa3344f99d1ae8388f87a1140e87d91f1945f5350da09f2d4369ad28e1858519b1344685a8fa1642485d33232cc498d2da5a52105ad654f46292f33a1f4aa8ed31230cd699923c17eb28cd9da6342e81bb324b43a9331862343089b1560c43693708a6b44fd1d1852d42d521215a9044c4a88d5c47594f4f4aa9ad3321f48e93510a6a95d))))
(br 44
(br 96
(k 9 36 0x5eaaa7191b2664ec918932263ec7985e9a615c8e8b293e32c4b4db18e17a474af1d41e8652ea20c5b8c50ed2e24faca1d42b5ad2fa53c8b8fb36a1b6c28aa88a14e3bc698c7126718698db18e23c3f8ee29229cc322614e6285fa6614e2ea4f8c31261d462b322aa5e85ea9a179072768b6a92334be81517a10624c3d89f14eba87db0a1d4525550a719a06e478390d62295e30a45c7d8c3097b3224c8f8fb22e46d652665c4b7075b0a734ba9554b430c628ed1f41dab69512fa764a791335a2f4baa3a4282bc538871d47d8d71de22c998571862dc4f8c51065d8568ba1da4741493d0aa2ec3e8c52ba368b3062a9a1344789311f0f646c81862a0eb28768db0ba1ecad9132563bc8db5a0a43e8959864bc8e92d33a07d4743154d6145d4a69d92f4314552ba4f4ab1752b6594458570fe4ec798db1f64cc4988327a0a4bc8bf07a2dc5586d13e30ca306285f94e6d48d8c315651c9992d214d51a14d414e9a97d07d34a5d4752da0ea8e83a9262da9980d01148729c7d8d51ae31c5f8af2362dc4583aa3a24d650614551142905d48b16e0fe5382d9d6334368a326614a7a29234a3aa2e08399d544c396d0da5949f9334d46a8a8aaa45cba95927a088595515745acbb847cdb66c8193b26e44c53d1b2a62367d9230db4bc6a8538d55740eaae8fa23e5948993e0cd595335e40f431cb308a1f65789f03d45c29e6a4bc96d1f6228b622e4f4a797e18e6589ea661de28c838fa0d516ca731495)
(br 80
(k 9 30 0x3144f56b0c54cc2a86b91a1ac3f82519618a5acd688f1b64d44a86318e0fe678730d6594af05f2664985ac8513424d5d1650e41ac450c72f45b85b8ea19a2f45b9552b41b4638a791f22cc696618e11a628578c298e52475079a7a1ec4892a18c155330c72ac6a8b691d3bc36d5526a1223346388d32c2ad5d0852dc1ec9a9661b1214490a32f4a70a729a0a646c69a6627abc82ea5a2b4ae8538ea0754bd552ec19a8f8e315a1d415eba8699b617aa59130c556424aaa0b738d6715518e3184d5552262edb509aacace847cc55b45949a8c533c5944687529625489a8e2ca50c8f99d362115cd1b52aa1355d0b198a998b345c4dca492b16e41c8d82eb326749ea9a6289f8ef2348b9331266b46a8ad13d5942145514e0e43141752f554234bb0469133555d03ad072448785d2361149988f14e574698c72a25e8b288d474314678da0ba0da5e8454d4c30b70ad23e33c3907a32c5997515d254369a90ba234498550cd1346a8488cd4f42bc36cb71de2547513530c1aa9e95d0eaa481d5652ec2ec9e9a912a594a993510312ac294919a22c0dc5d92f2928b85596314e334618931769f8b6a766285984f98a3551309e98a2dc7583ad7534c6a8ad02598a618629c6206ae86a91d32c36d650c52ec254cd09e8e3254b35e4fb)
(br 58
(k 7 23 0x9510a778bf2aa38c8b86aa06146799130c623c254cb0a73ac6d824cbf08f29c6a85f96e234ad0434cc0ca5688326a235490a302d9551b64fc5692d26a5793329cae9172f42f42f4bf1b65947188710640c658c726a5d4d302d98a678a48bd11e24ced05e8bf28c6997919e3547d01995a3bc638cf02a21c5185b0ad2345b88326a314bb)
(br 154
(k 7 29 0xa317517522e4886e5e8653624b4368150ba1141098a352aa8aab42122319ad1854fc1863e8b727e122578fb13e1442e8451fc3ec57bb212ab283149135a694d09aa342544eb0d50ba6b431916342698489760c52444d0916d4ae8cd)
(k 9 33 0x8d4f41dd5516630c9694e3ecaf08d22c6144a88d27a574c70bd23e474d30a723a47c9e8ca0a71462149523e27ea89713325ec909b531a574698429863ec45aea15a47caeaca206355330b704598e43cad93b1ae12a658a323644c819aa15a998bf29a34c554c31550e40aaf21aa3681a82123a30cde8ab1263acd283909a6d42288f2ca22c1e98d25a1ec6986d08d12a20c559a523a4b4da90a2ea2a9da14638c9985523e4b46994d0ca3b47d15d146678de831cb292a45c8719e1ec998a734a134258c30a7234234898a302a4ccab14953414646b1a1461285e8aa09e1ac6508995641c618bd0ee2dc9f8da2d62f4154af09a7692d028c8b266a68bd0a34b49783291a3545d5651da1464a90a62829cd28f316e1353d35a18eb299d36a6144789325a5342a95d2aa0d46d8bf2ec4f447c852b245cd49712b653c9997a22e3ed850252cc4b5751555245241b4bd4f42bd2f0c319653c129490f4c51336d4215ad13d2545541550725643ccc97d05b18e9e96d10a7684994e1da254268bb2ac154614c688f15621cb89471765b49697a2aa9e8ed25e5685e9751443b45589f14d2156516518a668614368852ea2f4b69b533a664b289f01d524c50fa3b4d684d15a1548d0c50c54f44bc618611664b4ad17e328768ba07da063ac7791f18e9e95506345c3e95b2660fa6789e92a5d4b29aa0cd4f42a94d34a2151d2ba02517e35c1e90709a33c578ab0fa27cba8aaa9a1c829d3f1461345699a1b43288b1aa051354aaa7a1b6468578a731c3555d1552cc17e5946b8c713e1f4678a24a8b895d0aa25e629ad1b631ced00e8d511e44c3195d35a33d3d0c52541c95b23e2ec7184d24e1f4428b8a3a554ef1330723345d5e491)))))
(br 74
(k 0 0 0x0)
(br 36
(k 8 33 0x2ea2ec3683a87d1492fc599351ae31c4189f0aa07d21c9e93507b20c4f97603d8da5d91623a1f42853527a678638751662fc558c313e5343e91e5a83a851aea3f84d4a130a1d4e305a94226c698cb15e4cc8f8a717e30c5589f0fe38d6505d83a91d27a6789f2d4410aa8b519eb2835a5088a30d510fa134d48411562fc8e87506216d2846d24214e5e90a27a10e2d48b95d05a30c55935594cd07d3b41841f43d9464ac5e9172962fc9793f18e3b4855242bc6398529a2cc571765945a83108a3349693d0aa25a1423d87d1b42d47502e9422f4979214d4284b708b02d2844106d27cc509e94e0fa628ca05b5212fa684a88670623cc229592ee9e8bd10a53419b18499a9a54cde94b2fa674d48452da3b54925e18eb2848549082594c322e27cc523a3342a95d2341a62a2ae8fa30c328e308a594a688527a2347681d1440cf14e3e9492daa896511a1429e91308226c628bf242194368bb0ea144d5)
(br 79
(k 7 29 0xcb96b4d45e54d2ba684da9652da7648e92d214638b72aa32ca48ab16630c19e9a96a0252d55d13512f2d4499760ea4886595a0ea6a89a98a18a2d42a9993426747195d2daba8a68b55643547989b31a5e4498e31d61ec428cb1562445d8fa2aa1f4b688544c2aa2a95d0fa4b4ba8a89a631ce494904a176c686288a122c29ad2da5e8428af26a2d4cd2841892107d2f2368534aa98d5249a8a230476865)
(k 9 38 0x1492d4578f32a634c20cbb0a131c20c7196e26a554cb17e10e3b85a8823a8508545350a329c3d8268612ccb506196a208539a65b4da8ed1f417e5aaca16a4785086a05a8418b54f43e8cf1d42d58513d1ec5985a97615c6194216a2bc6b8c30b54f4208731462ec478ed5542e96d11433c5795922628c3e96d18e2f445614b292f186142aa8a4a3e30a8e8a4a663b4ba8bf1262aa2dc5a93323a31c5f8931da5390a05a94d524b688f1da3e8852ac29c0903a847cb531c6b89e99616a678ed17630c2e88a2aa3e8b31565d449af208a284266a48ed0c3284850ba2ccad03e8c325a5b48b83a9da29c9e97a4cc679652f21049b0b516e2ac969653325b4bc95d11e1425398505094e31c3b85d28c284cf11310404850a6a1424285095a2fc4d8bb3542f49a8ed15a35465005231c7d8ea0d42147d2662aa8faf22f4a68ed2d46984126a9082dc2d44f4450523b45d90e24c5e82a9aa266bc9211d40c2aa92d2140ee308ed04e4b49b04397a3e8498822ccc50499534d4bc8ed06a26ca685691e4b49e85e8c30ee19c5b8d318e20c0288f15aae91d1a12fa38c8e8cf1da1d4518d33b2614b694d26a6349ea4210a6a8a230a31c9584d0e61543d85d07a2b48b97527a2ec558932ba3144d4b33346084986218211e1da8396a1da5b8cf08531c9592122e3bc598569aa2f4104c50b51f42b46186538a305d925a0b51f53519a3682aa5d45e85509a9a98d36a6742b9ad1665b4bc9424f44d51d0314a128d531560aa98a4f45d9331ae2a87d1662fc3f8cf13629c558a30f66d4c68610a22d4c307527a6a812aca2140481541a8d5166534090ee17c7196d2aa16a2f4c510f2849a80f5351f44f44d10a26a3a88f93314e3158d0351074d565524314cd0628b306a41c9f89b1c6a486ba7a4744285525a3688f8a7196554718cd0e321438d4d0932ccec8369552ec634bd25a4745095a3b491))))))
(br 164
(br 52
(br 118
(k 9 29 0x1062da4a996634618652bc3687d2ba256598f31372ec638bf30a1d6818c72aa2c6ae8fb27a48ca68f651c33d2b07b35c9f83392b30c1ec8193749c1865087b1242fc3db1a0bf4accc94d2ca5d49191724e284f309d92717e5549184927a5347b2663cc4e8329864fc3f1232ecb50750da9287b5547993d1362bc0e84d0b21fc638bf15518e0c4028210b24a8450da32c5d865332176125252da1f45d05d89f274618b312a204638bf24a4784e89b0b50c65358d09796acc88f0fa1649286b92a42830c9d09d2ec4a92709d50c45d070e347cc293316631c5fad213a2144a91a15e116a38638d622e4989e8aa5cc254b31471741e8c303d284c688b8c70af254508a721626c9590e1f45d4810e311613e4a97e1b4634b497626e27a8f9552764bc9384d2562ec5958d2d4c515712713e4ecb695d24a16a5752b0fa1d4578d623c9186d22e14e5d83591a174a68b3023c8138c1e85d23e1b4598959a631c498831960e3314af1361f45d8750412348701d64298e32c7194322e1356518a3ccaa8b32762aab68428c526c5552b0872bc3a89daba2ec3e97e10a3cc10a408831f64f8b30832d43a95d2aa2ec2cc7d36c23e21e578a72141acb5166554ae8428ea2342147d1764b85387591f2561f48b8e316a438810da36c5d8b32742d45d48d4f4c109e8cf1ec4785d18e4fc1ed4d2da1243e85f90a30c468d319649521)
(br 98
(k 9 24 0x79a4e978e320658c2d6b4a963228b8c6ada17e42cb19912969d840d6960c4bc798e32da58da515725eb38b29632b647ca38d722e2ccb39f62962ee978bf3061f4a391f30a45c5aa6e186a694f079a4e2568799a28e28654c8748c3ec40d3711f49ca796d2d6654b289ba46ba86b92b46c33d3314f27640c46d3f2e251c6b92311b4ac46c9f89baeacf8e1b7a5bc40c95af619e58d4b09190b58c58d3f2de55c458e331c47c8d88d0f6778baa5e0ef0dc658e311e29c798819ae11e4592f2eec68cb93f18e3cd334f43ec8791b6642ea798c71962eca193d29615e8d8d720621e47c6b99f13a2d49ea5613a38d2f14b20647d170cd13a0f4578c71ae2d49e8210ea2064f5753046a8334bb3ec1764eaaa29651c7193d16a77a6a2f61dea592f0ef2fc595270ab30415e939c623e29a6184f9c64884887f16a5ac9f8cd33c13e618e367c1de57aae23e6587791f28e1344d95713e1fc8b92f3ec3bc4389f97e3ccd70cc8d659c29cbf2561746352f29e25666a1e25634a9f93d2ec35c7d9634cd25)
(br 78
(k 8 27 0x41c4a8af2426a8cd033a06ba88198236c4ac4796614e33c29cfb45c4f49b9212ec1ec6088f1964f833c8712e4ecb5574d28ab1821ec4f9430ca2cc5d88f0d6484ef048aea8f8a38db2864fc4dc8f9714f4b1aca16a36c61a1e49c04892a679aa654359210af41c7791721e304668651865945dada0a10b359cb55344ac8501ece32ec838b52764ac2bcd52b61c62d51f08f10e698698c31ac2bc5aaea15e2765d8579b6658978db21438c5392706b51c4fd1f3041dc4dccb1822168385aa3eb38204e319520645c4d95e2d447cc11aaa582d51f2cc04394e244af32c9555413e8783da2e40cd298309a3bc49c8f89112f43c27d3312f14ca70cd2841d471a9613e1ecaf04f99a598ab07b26e3bc538284bb16624c579c6304559b614e1d4610cd0c165455137133304b512f4f427ca38cb5d41961f4db18651c36cbb09a5d42f85503a41c508ce13d32c4cd1f2ae46c879171c62d49511f35535)
(br 178
(k 9 30 0xc310f0a747c7d90709f2ac8d84515e23621e5792a2043d83d96a2baa18579260c6a4a47a2e24a11653883214cd0a735c47cd50db42c45c2d49e8f6084ae84d20e4fc6a88f15613e5d94d13632ccf0b511f4d4469332ba5346788f94b4f47185a9766386183685313e5d86715e2345745a86d2ea59c9394b10e3a857a7a0bb2d4d706d97629d3f06d8ea6585386d23c19a5792a15d24ab197721e4fc938cb15e5b4a699e0a72664a84d2ac19e8b9aa2665d42fe97aba5349a98e5088d89e9b63cc6b94f0b526646c3cd3f2aa27e93a3e0622485799624e4bc6593331c36c4dd5521427c8f0c735421e5d94726653c8d8e311e8b89e8bb27e38c0e8590b541caa8cb11e134558d513634c811995b4bf13725e26a838e321625e9e93340c116539031d63cc638592064cc7512534c6593e1f66a86a91e30c29cab1b60a38b23a91b26620ce319a5344bd5d0a74f426a26a8f88f1f638cae85b1d4a69260ea0283a93d42c2bc8d17613e3689b09a09a194810ab0a4c1)
(br 228
(k 8 27 0x51c67a4a26a25cb325e044148958d62bc4d8409f61342424b92f2362fc5989b15e47cd71865a8ab27e23c7186d0a728e46855c7d93f28e2bce287533c6a8cd94e19a798b0a664acd692a9e88f8cf1f40ea9290a0d52549281ec838d502a1753d0ea27a3294d10a5a84d0550d635c4d8ab1660b41e86d11a1743d8cb0ea4fc0e88524c910d733a4f81ad22c6d875134cf2362bcca91f0fb1e641c4787f06a99e8194b27e9e8a686d664639690638cf4f48393f12325e818fb0fa4948b83924eba8e308199e354bb92a067a7a5d46d89f21e3bcb518e34c9f88f0aa1f4354ab0b50e43a91724ca113b1424fcc29032362044f4d513b0db23e3556313e43cb52ee2ee4ecd294d1d63552117d25ea79992d25d89e833d3d18641cce96718e1666a8a12865a8fb0a14fc31c8f1a611a29cc10b896a534be81d11a5d89f0fa2150b)
(br 166
(k 5 17 0x4f4d2a7a4fc7795d18e744609752e2664b511b4d49087d2aa1224289f)
(br 182
(k 5 24 0x32a2bc2e8250cd6a4be9bd30a1b4335a507a12a228668ca6349091f18211ab88bb4f46a53510a45c3e955)
(k 9 41 0x9b08189b1763d8819aa0f435d8d07562c2e8f316312a42c5f94725e4ec3cc531ac41d6718d1e61de6a9a95c4354fb35a9e8679561b6a196a0cf4f4638da27c0438ea354a1ac2644cc82ecd71b62665f88227a2696a12a638ab0b2ae85d91f554698c30cf2cc35417621c95a3e42cca8c328e29c9588a23e919370d74bd3d08f86e9f92721e45c7789f2d42a8d317531c4f43da961b42d49509e9aa4cc154951864fc3587b1a68385a83bccf176c68a713e25c168750491142a8d305d1b52514723e23e83aaa14e42cf3284354618bb24a27c328b32aa0c45f8cf23c0da3544945d06d254a10ca554cb16304aac68d94b4d41e61de33a7a124b385d1f61ac268b32aa3082845d83298e2c62faab80d66b94746d751e60f6538c6a6641c1e6baa9616617679a7e2fa1e6baa4212f3555d2d53d0b5554699020bf2d46a83690e0e497897aea4cc698611252049091b19623c7d13d0819472464bd3d24e5391704d1ec2e8db09730c1355d0db4cc2cc4d4b524c1949b0811f427a538932bc2d4ab04ba7a4d44f5a538a6b4c49991862cc5584d0944949f13d23c47d5513d2ec3698205789598e508bb1f630c599210ca9e89e88a0ea1c86d0974944f86138c30403a60b1213eb89c535a174be847cc11ec1c89b2664843190b1aa204498cf15630c85071a4a1d40945997627c5385902213410329e4cc3698e9e89ea4a2bce694249c4287d0c246830e42c928fb5d431a4fc83aea4ad6311b4d45d55718d614d686aa065f41aaba8e33ac42c6aa9e12f23e4aca16944d4bb0d2ac69982c2ca97d31a55d75266bb86197735a3bc85aba9e86352507b4d44d08f49caa8852440a72664a92b0f62ec2ecb51263cc1e6c8a3e9e89eafa2fa3ec4789513e6781169299530a22b5a1214943e95d20645c8789f18e0a64a84a9264cc8d0a117422c8513d304cd))))))))
(br 78
(k 0 0 0x0)
(br 44
(br 96
(br 64
(k 8 33 0x929750aa97e628baaa26b555206614be8ab92559c5456d13f18eb29631912ae31c79a961255d4eb08710a878429756349994e17e2da4f9260eb29d35042c75125214a71ac05423c852ac31d4d06536c156428bf0aa5344d08faaa34a27e8798d256538650fa2acab8a5ada4cc6dab20651ae52c338f32564cca70aa23c5d4d50b614e4b83bc552ec6d84d4f40d4498ba0fa1e89294d2a26681e89303d1144949f2da5340a8651551d4d28cd0ba2069e95a2ea0d42a88507a4a838c750ed206839552761f65d83aa5646c9284589a10e2b44a8971e646c25d031769e8ccaa22ad5d05392e23c4982892a0f45683a90a1066a85d1b6134bd03d1de3ccaa87998a2ec6345381a14e2688f0c5334ae84f4d535c19c5d87f12a334ae93e5981d47d0e33ec9192724a10e31cd50d542c24a3a91627a49575043a5e49c928bb16631c5e90f2660745d4f312642c3d82909a114958ad26a2540694e30ca3)
(k 9 38 0xb582894e0a747c9f9072364ac9325e29e6d89f1aa34a0dd1705942518a22d5502a2aa658b8a9e3546688a0935447d0af14e35425cb33ec5ac3192f1aa27cb2b3214731c5f91b42c66436a6624635c6391725664446c215749509a09538c569032ae5d4a58db1465ac254baa5ebc97d3524ec459172b66749595d554e68a3a6a1f6ca8ba955314594bb0a742c0c748ca71b64d49791b1f64ad3d0a325625c5691717636c2a8c526a998958fa32a1462295d3321ec7d8c51034d454c7d1de23e6d865a162665daa23a84bc6d9ad2ca0ea8b90e2cc47c9f09a9282698612f4f4569851aa27c958bb37a2baaa81107a0943690f23649c2ed352b24cc6159918645c2697a0cc95d5dcad08f9552b56327627c089ad27a6540684d19a0f41d46d18624c2ca0dcca8c32766b4228bd2b4652b25b48585d1aa5d462b1a53424a4bccc87330a6745e99527a569bd01a574418c71162cc1e85d2ca314ba86d3b41f44f8d52ac1ec52c7590f37a22c3587b5941ec7192b54438cdb03b81aca70e31ed65094de87d1ad6545457d07d20662aaa0c50a5aca2893b494719375d4314d50971745e8a388b256544698c723e14e4f8718c71ae928c51f6174668db11f0d64947d8531061ec4f95e2a25e8ea0ad4944a8c605b23c4d061a56b682684f87d3154d0caa3e4988f89327e6653310f42c134144a70fa20c2bc6b16524c29d75087256084ab06d89f1262ad6513f08463849c9f2aeba9432565f87198a10e36c698ea2562e8a897a24e43d4d3b485))
(br 80
(br 168
(k 8 24 0xd60ea2f56f03b36c550ba0aa1e8d326628cc68250250ef256628c326624acd8619a646c3154f0c540c8508d43c92a5e18a9e97d2ea22c3f8d313d1acc29650af21ea5892946338b78a34ec2567d93723638c4f92720e40cbe99a07a33412a6a19a19a9590304f9769a87515a2f4598ef1b428c6d93317321e928cd33a41c9597d50c13d1b4c529634c438db2ea594aa8810ed1d4930cf1ae4cc859472de50c8f96521e296959555b408a1d5250cd30c698af07b32c5e93b24e5d4b693d2aa7586790b2ca47c428429ae3b47d90727e23c4d4cb0ed5543b5431263ac5e875254166468750da5942cc9517a3bd5d)
(br 198
(k 7 23 0x28e34cb18932764ac7190f30c9e8428920f46683bc9598a5d49e923266a689e8c523430c3553d5b43680dcc51b676830c6714b4ac6993d10f22c568318ed2bc3bcb30ef5543687791e928b190f2ec5d49e8d513d3ed1b0d517a12246aba25e55443cad59446cb293d1a62f475)
(br 204
(k 8 31 0x4fd7531c8f95b07533c1dcc529e45c598ad2562ed25053af22cc5d8ad03418abab2a0ad1d52f39a2f410a9288a10a1e861d2f23652c315bd34a2ec51aca24ac28caab20eb15e429da12f1555d0752962f46d035c850f643c798a31962ec56a4a22cae8298da2344106298650c7592b2b24bc568b31262ec3a91708a0f4368ed17a2e8b191b266594a18ad0da5756d03aaba47c428ad20e61493959256174b684d2ca6a835caf14e28c4684d1652b44190f1e632c958b3176244594215791d45e9b60ea3b4950951251b535)
(k 9 32 0x6553f09da4a2f49e98a35443ceb2da24aaa85553f40c53d35133594494366858cd3064cc6797d29a6187529e2549aa4e15349c9e88d2fa24e928aca1e53cb28a7a6a5b44953329c3d8761d49989e8ce3bc6a98733a27eb88e321624c4a9592ca14eaa892a1e5b43149ea9a1864f5a926a352554ce99126a354b8a5640d6317118a55442d2726a2a6b29334bc2ca97875a4614e878cb1e638c7d86397613f2ec7515a13e35cb30c72f4254858c32664bd0312f3bc4bd5515920e15ab1a56ae82a89e92a2da4280ecc509598a4953d2ba174128853342144d0ae9251546a87b12a28c678bd1d49a86688518a5b5650cd34c2543d1140a33153d10a5942cc2992a43c33cdb17a3bcb8a362ae574b19332da20eac9a914f4d469a2e0d524a9e9231c6256a584a99e3bc4acc52aa46c8b84fd3d24a8f8254c549c3ac850c543c51cd2ada20e2e29592724656ceaa9a27ab286aa6a27ab79161790ef314c31031169e91f13d31c10a6293519e594250619de928eb0af1fcae84948d95e4f47593514638cfb0c324c33c4a8e32cc18e7197a33e55c6a87b0c623c7595d2aa8b84942990303a154aa87731452c838cf23e4d4ab92f4f424aa388d1e648c4fd1f20638c9b90a5381b62a95e55c27a36ca731c314a30a333c8d9352ba2f4498214c719e3148b8cb1464d4b29c63aaea03595e22c7590a1d66992b1665542684517a1d64a90f2661d42546d15a2eced))))
(br 72
(k 9 30 0x40c8b8930ca4ac598ef1161b4de95a5f410abe965494e895d0b2aba4a81c8955d45c4214ad27aa685993d116054858930ca5545d0852341255d4b899a5b4be99d1a6574338af38a6a4b28652aa1a8928ab27a24ab28b329a46c08619c759d133a5f4c388330c8b81501a5348d9bd06a2e88d30a1f4ae88b1345745526a0ef574094c33a235a2a8fb22e1f43688524a04ad293533a5d4d5045cc3061a4aa391f2161c6598bb30a5b40946a881acaae8bf1652546d95a33cba9356644f43555d072135591551aa0d4a793512a4cc3f8bb21e5e8e320642c8f8cb14b3ed8d21e24ea694f26629a9f842a4a1b42682cc79a4a3eca69331552f45f9460af6342066190f16631c65aaa1942a94e1254fccd1a52c652d6d0cd75456ca396f26623466b7a2544fc61c370aa2bc6a94b4f424a9f8f321e5bc5f9571aa28cbb0c69020f48789515e28c6348d22c6944a93d59428c619172ca8d86192527e5f4918cf1ae42c614fb26e0fb52d3d32a3545549eaf219642c7dab21aab68518f359427a9fa9a352594cba36ba849cf31f69a828d0f0a30654d4372064cc5ad6716360c9582cd4b4fc0a26b4a313414c9582f2ca5b43294e2ec5d4bf16b25428d59664c5)
(br 48
(k 9 33 0x3e821ea897a6589e95614e668650ad40ca6885aca1a69a8659b611a9285691e2066b85e9da45c36c519de0a73343b86d12e3b46b90f2a645c778a310e15c3e90b22c196668a32164ac6b9551a619c7698e1960a32f4971de31cb304baaa63414e2549b93d1da2cc972f436d6519a17a4384a98e18e5584f456a161ec498999a61344788b28cbf10f33c2a22a86519a6184bc154db1d62ba9085b06a09485892aca2f46195a1025f88310e0f6154568b306a1343b94d19e2fccd07511a5183d0aa95a498468c72ac2f47d0bd1b44f5352ec0fe468f309520c8d86b15a2fc3342a97624a768932aa6541daa888711a6641e94d0f6634bd0ee2ac1c83ecdb24634c6392f1d62ec7694322e21c2f55512627a495651963a8a88cd4d4678c32bc2b43354d2aa3b445cbf12617e698644bf4ac334950af19a8184690e0f61d4498ab1b6534ef0bf35c4b83a87b12642c7185b05b34c29c8711a127554a30e32ac9997a24a2da5e98e33c850958cd2ac638518ab2bc338cb08540c8b8459021de3eca71255944acb317e0c72bced093946204598cb2564bc5f8a72f45b45792a2d63d82352514e2fc619ae0814bc908e330a42c6196d15611aa687717e5d840a6a16b28c2792111631c258f62ccc29230ae42ccb88701e1943f8cd12a2acd691a0570ec6d08d204128bf06e4fd3d0a70872bc5f8c307a1f45d843946aa84a8b590a3349e87d0bf15e5193f176204750af17e47c8b8d2a1e134cc93f13535c408bb3ccc5)
(k 8 31 0x5f8339561ec3e9551e632c31c314672f42353d09f634268450ea1c625c8b15524c7591b11b2b417e5694610c5697e29c418351d64ccb289f0ca35c4b87d10e484678cb18e2349e8ab34c3153504918a6a8aa93d19e32c9a9750fa31c928d51561e8928cf11e29c499a518e25c4693518a5986283d2ec3546b83a892ae8538d515d24a3b43d064156769510ea1f456897254254254a70c51552fc9993527a46c908db10e5349284a8bd2ac970cb2ec1764b91e0ca4585f9aa1da468d31544949e88f15a41c4f4bf1461466785590a0972145f93d26a2cc5187210a2684a8ea15a27cbb0ad34ccd)))))
(br 96
(k 9 34 0x9a9c92c63aaca674be80935a564ca96d03a0a49984501a334268ba9c6534aa98907a14e3e82d53d42c5d8354aa8faae83a8c495d0ca7244d4b529642c9985aa7a5e96d2ca49471aa20a21f42686532a6f49e8a688a0f45580917e0ea9a96d2b25542a86b1aa544c501e69e8db17e20c4f96a3a87d1760eab28451c6074234c56444f42ec750929466286b09a4d44d4b51b4554ae8111c642cb686529a314b2ad208d23c6397515e30c27c550ca25c1e95516a5742d5890bd15e3589296603acb5104188ea314928c329c234ab0872fced08d09a16aaa93d1aa4d47186a97611a368ba13d26c35c5398a23cba83695636c6694d2ba1364f41b4c52aa2f43e8a70d436c5f8d52aa2a84526a2463a88b8bb15630c798db0ea4b82f4a721c5946289717e36cb508f8aaa565944d94f1f64cc3bd250cb334c50a721cae94d1b64f840c4d0bb1d47194618a18a29cb50b55444ad910a709a7985a8aa43c3a96d13e1143e96929a8581d40d5655742a8ab0525b45ab120bd08729c351564944680d35a2fc2a89283a0aa3e85f98a17511e1a87f35a034228d61340ea2aad21665a43d0b5166314638751b4554929756342ac5d05596a2fc4ad2516631ca31752864ad5d3b481)
(br 80
(k 9 30 0x19e11b5bc3385a9aa5dc6350b08f3ec6693f33c5586a94e2c6b289f97a156635254f4698052043525948117a16a538d500a5a410a6a18d1b47f0bd2162695502216a4947d0b5236614408d50fa1fc5d431a5387f554a688b26633c8daca428b297510a174c68af38c57414e9e8af2ea9291a35235c5788f2ba354928db15403d1613a29288a2f4e69a937a07a9a8ab03917652c550390d4e48411f49e8af2ca13d107554ba8af05a0fa53965744be98534a624b0867b5227a1a98d0bd0442a96a0fa14e5a8bb2ca2681f4bb18d33c1e96d2ea1346a8af1740f66785992f4f46190b1960225e84d1a90d4558552da5946d0450a74f48d097b5a4942a91b11a1ec998af0ba5b45591f19e4282bc850bd08a30c578a74d4ae88d38d510cf1ae11e6394b21e25e9589e9e661440ccd08f5944bcef12f19a4f84f4bb1025f42d97549459471a862ea8b8999035646a8778c725e4283bc818cb1c642cba8af4bc79aaa11630c7d8a716a494c69751aa594aa8af28c2564290f27a35c778bd13ea686352512b4f4d48bd18e5d48d3148520e50cc29272b242c8786d2ca5548f84f9ae3cc41ceb1c60c54bd172964942d422c8529c1b4cb1561962566793325e2ec6b94622e35c8d11f1861e66b9660cf1ec618cb11e1fc22c8536c24a6188322e35c9e9551962ec598c52bc41c41c6d082134aa8408ba5e87589f0db1ae429171c62f4b495534c2145d9551f4ed)
(br 48
(k 9 38 0x638c311a1ec79a9a6a4a59652da4bc5f93d0ef0ef35c358c328e1dd750c7334228618ca62814e6698a598538c712e8585942687f314bb0851dea883d99e18e214329da15e2342280d176e28469031de654b284d0ee31c698150ca5b4678c31b42da534ba8a7314a88fa10a3183505d95619c758d312e2cc1487d14e28c1a90212f2bc2ad3f0141e82bc4698a1b4750c3554ae9350c307d08a30cdb15613c5989b07523c428c72aa1652ad3f04329c1343a8b314e318428ab1b657825c7d19c156b188b87791746c878358cd33c7707b31c4f4bf07741c8f8118cd21e9f89e9e60867684787b0fc35c40c9731455c5182a0fa1c88189e20e0ee3d88303a3cc35836c7728c638ce12e36c5f8a321446d2b03b94640c4294e4096a07988f2d62046393f0fa334c553428da90ea32c3698517e2ec598a72aa0f49a95d5a402921e5d8559da2fc8f81f92e1466784507529c0a96a16c6988b06b19c16a4d4752bc1f4cb09a0ea2088187d0d429c678cd1da1f44590a5a48704187989288625e33897a364ac810351061ac599232361b50b02e9763348d82199e3e892936134b51510ea4ac8f92101a5385a955114458d30ca12f494618a331a22c698ed214594aa95e5b5890c50cb0c70972bc3cc3d87d26e116c392f29c3f90a2042bc35554314ab04119c1f4ed08a1345d88d0ca2cc0693d13d1463683d0a303a8871f43cc8522e48435aaa22c4dc9b27e19429d3d0f3234104630f32ac59879a9a146ae83d5d41764ad5104b8c31660fa4da162ec204ab0a761c670da0972ed1b27e0db27a4b9e61365783ab9221ea688d90a17e7696a1761ec798a8a1e45caa83d13d31c579074d4bd)
(k 9 26 0x554628358ea14e3b97a35c31c9f0e617c314975543a88b0a616c3685d0d6534b69351f45d4eb10e10e59821c2786d0ba214bd3544183d0bd1ae1d612e478774bc20cc32960eb29c23cef07a5581aca731c23c6a96613d1d45d0f34ac25c3b9b617a29c062a88fa2cc6287b13d46c358770e6214bf10b1860e8fa3197e30cb284798a0f40a853a060fc5581d29a0fa43829cf336c36ced06b2cc4291601f8ce24a3d97e3520fa3aa0e06219897812352ac879a5618ac8897a062aa4fcb992b1766d84783f21c0ea5f9033543148506b0733147727c21c1d4838ef4bcb18b315628e939252362ba0752b624b50ab34c1165d8eb18e2ea9e83123634ca68b32ca27c928629564d843c751da46c6187f02a4cc5d9352a211e40c418730ef20646c4192b50c6d8fb0ee21c598279ae30cb50750b420c7b17538c30c5e8e31363546d07216a3a21552fc67a163a94707a40c5d8770f60eae48a59961b49985b1da0ea168451f418e3a9a6214a312118e0d44949085d15636c4f2ba34c2a8a31aa4685758d2a24f44d4c516617a6a88311a2684b8f308f13ed492b0f620641c8794613f494851360c7314b291a1fc268e307a34ccd)))))))
(br 146
(k 0 0 0x0)
(br 90
(k 0 0 0x0)
(br 86
(k 0 0 0x0)
(br 196
(k 4 9 0x408aa4a86d2862346695d36a7642549d)
(br 96
(k 9 40 0x1034f5550fa0756349ea5a544a790b266194544998c715e2cc4f87d34a0fb6a4b6a5a53cc28778c75345198a30c154c69aa0bd4b45358520e47d7512d5943555d0851b4614a897d32a2aa3d92713d4bc614cd2da14e998d51512566c46a88b33a5b45e97d6f4ae863aca27c2287d2ea4a84099d45c26e534b892d17a30ab691723e4cc9790a554ed564e48215516649a89d04b5a514e6a96d2965f4a19551c6409790c5534a784a98d2f43bc4b53f13e18aa597d1d42f50710b1f641c5d87992aae89f8da2b642862a2e43c4b52703aa5a6353312b6143ec8baca35a614de98d47c1469e8651c652c8791724e4cc3698615676ab229a1d47d3920c51649f95d34a59495b325d44e9350539551b64e83296644ca795d22e35c7d9852160da1aaae87508aac8b295b2666148fb9213eba84d43aad253cba95d1f61548b8d530a42c5e93d0e46c5a931a2e29689a91f2263ec8b9850ea4b46b9a927a254c50bd3b44d4598a31aa5d4c295d12a2f4769a925a3e89a91f2fa634ba90729e45c7d8a72ba44cc28d517a42c4a8c56645d84d03220b2216b2ba5f44f4bd564575652da674ea9850c5534205511da2a2208650da684e49351241f6228ed4741488d)
(br 172
(br 80
(k 9 36 0x53caa8a333a33c5788b3145c491354e68e312d5543f8b329e17a248c32f21221e8598bd1743d8598c56346d4af0c518642cbb9cd0f62bcbc98d0bad2a7a0946957d067a7a0f56d19a18a4284f46b5071de43c968fb4ac5b45e95544c4b523020523315b51235e43bd8d24ea68408e328e3ec6791f04a5c5750da99d25629c6198d35a5f42e8453144b5751272563bc8f93736a6a4be97533ad299566420624e4fc8b3148f8d56142f51713727a22e36c6ab32b28c292b13d0814ac8192d15e28c7798a18acc9655440872142e91333a0d41e8bd49c2291f2ca4bc9992b25a5549e9da0c72564fc7d9753145d8a725e47c3353d14d1342a96d07f354878ef22e46817a5b85d18e6147798a27a25c3f88f21e3bc4f9d92faa8881af252c8b8668855942f59933a0a6b689e8aa054468da18e15e31c3f8d312e27aaa9792fa53c4f5511b61b45531a5944dd991555d42ec7192b1a61743d96545c6648506d3b47504bcaf20e40d3d1962665b89997a1e62dc0a88137a15c4690f13e1ecb69b129c25ced0c72444fcd510a27a6156513d1d4cc97522e4a814e41c9525a0c7354cf16e19e7d84898632a7186a8ea3cd3d1de43c5d4bcaa26344fd65176134254ed22e5355d)
(k 8 42 0xfb22e23c598c721633c2f5330bd6b42a85e95e2ac458a70ca0521266289f26e2ac810ba654a8a5a674228952f2234be9851a525a5787f12e5aca796d2e25e4999226142acd537a2cc5b8a30971aa28c698af2f2054de98529c2557d0970642e85e8fb1aa1286a89222c268450620952443d08119418a48b1a05529c4b8ea30a1548d0c311636862aa29e82557d14e1d45192d11a2bc2e9ad33418ac8b320a712aaa83d2fa9085e42f42bc5ea0e31c913222dc778468926292107a6642452d2a2114614aa8af18e22c2449694f2665e8b70d66444785590642a9a30a3bc968fb14e45c9785e8ea10a9091f2a22546aaea1913149e91f1b61d4a888d30ab2827a5791712e5c48992b23e43cbd1e641cbe85137a6642cd8521630c3e8a70ca6346599d2da594558852f2234ed02ca998671a624c5d8c31469e8a70fa1d434cbd22e22c8109a3b4ba94d2a24b55d))
(br 98
(k 8 24 0x334334950bf2449989d1434bd350a131c46d0311f3bc3ed370cd4ac29a3bc9b91f284188d492a2565d8bf11eb682853514d59c979a531a214c297517eaa879853a3e31c54d2b2aa38c7789aa9614e5f92f0fa4dca193349c24e20e1ed852762567996d2aa196a583296e16747d334d44ccbf09f4bc13e9a95b0ef5b49b97109a5944ac5084931a174baaaa40c5f83130c5d88d10a2084098d1222cc9b92b1ad5551315553c142b893721e46c578910fa2ccb28416752b29a20ea39a533a5f429a66a6625653895a3606eba98d2161f64bc77ab620eb685d4b393b2a65346aa6ae6866b0a50c5f94b1a908b0f46186510623c19a1e86d21c29c5d8fa196b694b17e1d4d298531a2285dcb1a5e154c68852ea52c5f90b30aaa99929eb08ed)
(k 9 34 0x5340638ea7191f14b1b65747196532c6d5330b71344594230c408ab1661f41965b8db22e13e16e3cc3f88b13e16e359c64ccc311756c1b65ba3e26622c8f8be1b634c7706b16e14c3d93310217c3b84d22e6687d0db1c624e799661de32cab27429cbf03349d0cd644b72563bc488e30e314e5791709f1f42ac931060ea5f8488cd0aa0a732c559270af5acca8932364cc9d0fa45c458ef28447cb31ae0626392a0a707745c268ab186574459422cc3e85386d9371ec6591b274114810453bc19a659f613a338718772dc594da84d19a1483a8b70db0db47c6192f2741423a85225e658fb1ac27d2b0cd25e2dc4090e2fcbb4d42e88f093a6e3cc8d99651c958910ee2e26992f0fb266b088b9371d4898b696b2544d8cd19e4e88f0fa31c5f82933a6144091d1942664e9910fa30c598bf0ba44c858bb354428ae91a6342bc2ec6548f8ea3e85b92a32a4db2273434d9d31a19ab684a84132c2685b8aa022ae82087d31a5748992b21626cb694730c082669661a94d4ab07a04132c650bb23c12ac8aea5f410760d355341861f441214678679aa4e88115d2341484ab0a4752105ba6a2bc352aa84a8668829a8ab1de2cc658cf1865345348514d1549d0af6142691d0aa92a6a8ae91a0a440891184254ed)))))))))))))))
(br 129
(br 140
(br 142
(br 121
(k 8 24 0x2c4a71122144887f12e0dc578b586ba4e6b4c09572169e84f54f18c3053313e1625d85792728c2c465a1e1312da4b4b298147c47d4529a48c4b93b2c258c87887a666d8938b117630c4b8af47c359530ba2046a8890fe25c4f92a45c9684b4a736cb094529a2ae2c44d84f11224c4b98125a27cd714623e85851a1e4ac87099a7a2668ba9615e2ae57ccb9231625c44b98115e6b8d309a5e453cbb05ca9e2ae9e953093134958a9a5a5e454c8b24e1569998128a8f8598d31fcf7)
(br 106
(k 8 22 0x5a99e21e30d0b095196a392714735c42d5b0955e40952057528e52c608ba13d42d6b09545c2cc0664392627c6788513925442c4aa9e1f424d3509912421d0f0d745c4484d1764b51f0c712a9986194725a3bc8793903087a9992715e51822cd70bb27c96a260bb4d46b8b5a8e598d703147c4d8954e445db113564458c34a7a1634d4b513d75425d0b1451ae9985c485862cc8308498fa2bc4589b1122d4152f22e24d46789a2e24cd9d0892da1ae36a5a0694d43693312a7788b8ef2f435ca3927534b1)
(k 9 33 0xbb1721ee4c8518ea9a91327e16a3485c8da3ac19e9a9221ee5d86b8ca172c28db05a9326382cabaa6a244d34e419e51cb11ee48c8596925649c99b320cf17242c598c7264b68454b42a829c9fb0a30c850c714636ccc8f72da604b587d14e2c87b899922122b297a1324485e9020264cf17a5a8751a62c53925449c9699a1392d4879571ee9885189f8b117a214858bb0fa3dcb55341020ca368bd29a1ee534852c25d44caca17aab82c8aa2cc55c3bcc30da5a89e97214d5d4cd13129ad6836ccd254ad099a7227c21435c27c872c656ca9a3e25d6b09518c3329cabe44ca78cca622245852d1762665a4cca7e0ea595a509518eab8c2a9a2d240807530ca7114419b11661f4bd09510a2a8bab5a09897a1462f539594164950f71ae31d3d06ba7a9f83ab1214e4cd612d42545944a85d1651d44c8b2534a788905d2c4224f718635c599611765788b8af2ea36cc395f1564aca789f14314e10e6da3e34c3198f06331c4c4f70eb55c618c196108736c594f735c1ae2d93f2c21dc6387d1bb47d330811125d82656932238ccc8cb88168444b4a132598d8861aae9ea6a60821e9a97529a594c12c647c9397925a3323092b27e29a4c8b127aca829cbd1650952b45da7230c308b50b14d4c6979112335450b116b51c6b8588cf264428589562042c4db13615e5688f99a19e878bb0ad25c8585d92708b1d64c4a28bb2ae8f8cf12a4f84f97a2f26384285695628c9a8569712729e8a3aca28e6084c9ae10a638bd08f92a58869d1f0e658cab8992c210e608ea10e36c668f614721c938eb2564b45997f262584a187b1ae31caf0d30ad48cbb05156c50ce3040a7a1dc5196125a23e6da1608914447c671274b43b93e2962c50f0952f26794e14e21e9a89a99e42c759860d74d44d58f10a51c989792864b4599a50c7514679274cccb)))
(br 154
(br 106
(k 9 24 0x27c348c32d4448ab18a1462d48f8af0fa1b8210c613d18733cb52b631c8f8ab15e5d85d91f3042ccbd07d29411c3e8679ae58828c1dcb161c5289d0c632c3f8890fa4c89093d6c44a8a382e8598b533ca39ae16a5d85d9861ae3e8a3a1e6742945989d0b127c2e88912a1451f0329162f44085792a20c958b323e1f4c506298322cce8ef1474f46186196690ad61dc814ec528cb2463cc4f8c1112314d72c62e23cc9f88726e64cb1b064e49586d52151c35c9f85f1e62ac6293711227c578872ec41c5aab631c5d460ccf286674c09912b217ca59211f421c17ccf2565c42d5211e627c1ed591568f879879a8e87a9e28651c339830fe1dc9b89f0b1b262c44fa3e23e759070bb166798c30b331c41d4b06324222cd705f21d170ab19e30c2ae9d9ae50c658c509d22427c590ca13a56cb316d34a9f84903e9623057d0cf4f425c5d1934b44f45f15927a2784e92a2ae25cc097d272254b487f27a9089e92131d33)
(br 121
(k 8 24 0x10227aaf9b52e62249889d0bb50c27aafaba2becf82d55f2fad385db4223ec18b190e1aeab88bb1e2ae57d8727614e99835ca707b2bcaf85a92660428c890af32c4887f0d73142d49c97a1964e8ab13908a2d44d06b98a2f44c94a0b53dc3dcc10fe0a736d172ed6512126636c36ccb43c47c1b68f9071ee538a791f34c9986093a1eeaf8eb05323e4cc519761fc2ec6da1e2be47c878409ae6285389ba3e41cbd54cc535ca312e5344c91f07b86e609ad15e5644a8bd2b62ac7583599634c4e86311f2b25d8ba8f71722cc6990e14a2e45e8894843426b90f1a64c44889514a5349d8cb36c9f04d29613752ca72b645c2e92115e2cc43883a7a2ecc3)
(br 101
(k 8 22 0x1624f90718e25c518a390f20e60427c5ad472bc4b85894623e718599561ae31843a8623e6393213e6284b44fc9d2362d65789512e4c99e1665e8af97615e3042649f08728c5e8b309909f19e3586792a20c3187b0ba23e6d8772462ccb122c5893218c8390f1ae4c4ce92303b9623d8c718a2ec33c9f08958418c9d1392f4408a592327a6084e8992ac28c448669322494e2e213d1625146735c4fc83a664e4b192b13327e4dd0f045a9a35d4706917a988a393f4b433d5b1333acc3)
(br 96
(k 9 25 0x6d86d93b22e6b89f14e3ac7186ba6622e3ac9da724ac63d0f0db27a35c8789ead228c5391627a6182d5c92664f4c7a8e1473bc8b9072864ad5b091a3e0a71532bc931b64cc8b8b30f64ece31561c67b887a560f625c878873bc23e4ccef1ee36c6293e09f02c204a70a32c4628f70b10423e8b4a2e1465787b86b13e5a858a1e10f0f53335c1eea39a61de31e878af116266a386693a21c4f96530c35c6d89f0a322c408ab0812cc2c4c520e1b68b8d30b4a3e718eb11f43c36c8f88f9c6204594eb20e43c4e4ef2d42cc54d1f0462f4698db12e3e88398616630c6b92d4cc370af18638c698eb56d6b47c6b97d2864c4578a598a23eac9751de30c998cd08b584ea851ce33dc30c698b156c438338752f41f4db1911335a4aca7a28e44899a5a9f8c187d1462ac638a72561ec778a18519ae5945585798e1acc79ee1c687895b161624f8c318f1ae998a38c327438d5b0e31ee2746187d4c451c112589ae1ed3d18c45c5b51f21e25c2e5650d74cc2661e8a61eead8ab1611d64f84f9162b635d4d0ab13e7789f8459de27c8783ea626748b9861ee22d1b0891865783dc7d1ae2cc9e91f18a50c458b08d61126694e4e4bb)
(br 131
(k 8 22 0x10f13b5d4a682294d35c5d53d14e56c998a689f51c18430cb10c629e7b8a735a38c99a7228635c5185898656c538a59a61a64a82d45898535cb4a7a266ce84f4cf47c15e87ab227235cf70d331c2d64f8e327e34c778878b562c758c707d30c51c63334594a52640fe588d314e25c25cc515e13e5186917a3bc34ca5a8e156758679ae2ca4e4c198b27e6185c8451de38ca78eb1a62bc5385d12a2f45acb14f42c44f53f4cc3142c4cf3dc27c5e8b927a3acc719d391ee2f45299b2462acd498313b3148b89ca661a67198113322e53cba95930254d1f0cf5ac6686298627223e6393e18e33c8f88b12e6bc5781626293e5289d21e19eb5867922334778d3186bf93d03b96a2044b8a50bda3e4f92318e2ba498d311f45c4f4c335c7b)
(k 9 28 0x12a14e58d6509516a589b51ee1c62e47b91f34c2c4390d48ca2cc3588319e254c292d1226d42e87d2942d48f8ea0951665a836cb535c558ef2464ec1ec6b8679622ac59859a7658c6699b1a64c847c678f617cad87f12e13235c558a1a3ebb93b28e3e833d1f1a61a6a393917657c264ef2b6a984b93b15b57469a6e8d9330b904e99e3d923156286594c717a27c6693105b29e27cb293713a628595431654e4bb0d710f0b935c7b19a31c5e9b12b62ccc589f02d8c262b7e2ae3bc9995b27a15e7b92b6b435c8799b1744e4a193b21ece850c5c8c50f74e4778cd1ec71aea28619ec194f28e2ee9ca9a3dc4c8bb0fa2d46d86309e21ccf12b27c4b87715e276276a792b24624c3f8f70b355cbe9ae07350ca71d613a3dce30e367457cad93d28e48cef0d74dc2b271a1e2760fa274ada864f49193719aba8286678e312e5645a89d3dc96a66588b28ec96151cb58932ae1ac558eb29a1fc3b8ef2964ecaf84393b12e5d43f8af27a52cab95f13948446d8329a3bcd716b38c918b294717636ca595729a8788793e2be9b86bb2a2ee99aa6518b097533a4c4c5867a7a24c57828c8da8e1d45d8db22e6b4ba9211de9c95b2664dcc309c94f28a3ac6d94d2862d4a38d7186644ac9623347b8892664f53f))))))
(br 121
(br 150
(k 8 22 0x28c186538c517c9988904e90a314d71173542cc930a72ec588628d71aa0e42e8db1621982fa162ca314f70c507224c9f05798a2eca508f976a28a9976568890d22442ecd317a1ee6285290a18a36cd70a35d46a8c28db2c450c45d3742c42c57996352102629862ea1ae1768b8f70c357c4f8a5594ad85d94747c4847595e2ba858b58c51aaa4b7e3a88b88b85898a4793d0b3264bb933034a8e2c47ba3e18245c4d889166248d50d730c28e6b8c357c35c35c41a3ea985e8870b23ac5995e1ee14e8ba16c982f8d714730c57a9a1b124454c62a3e14ea28b313a30428a48976132ac84851f27c304490619ae2d85689f1b445ceb0d713a24c4f94622e8586ba9a1b629c2a68f9432ec534b310e1662ed5f0bb18aa390b13e574958d71327b9161b62bd3b)
(br 166
(k 7 19 0xcdbae6286296a7b8608af35c2d4579aa12e6986b9961eeab82fa6e24e2d4ab8d326e308314d71a632c9d92326e8386b93e1820b30be7b89f314528d51d634c7d032cb116aa3a1e13753c5a9312422242bd232761fc2bc970f727c4dd3d1965d82fa3f89f3dc2750f1962bd5b16b07b9594dcbb1964849d92b15634d0b1471ae276b592b13d1275acbc95d41c1fca28c620ed68a3aca26ead8bb13e42cc3)
(k 9 23 0x1692f21aa6b858b2a162b8822d7151c9384aa9e654b147c2be6a8f62f4d50da694ca9570f614eba95b5f45ad0b12756442dad1592d652cab95f1aecd81b56b1a52d44e9a329e6b435d812eab284848d96347ca7959156242698eb17a57cd6aa61ae2641ac4996a9d89386aa8e6186b9471962426995927228e9b8c324e2f29d88f8d748d070a71ad17a18cc112e99855c60aca3545a9760b935c499ad2f22a6608559a62ec858b30b1aa62bc54d4f24e5386d8d3564999233dc8394e36c658b32ae4c45d89ba1646c9984dd0b26624c9f09f25ca18838db2424cc6091b116bf8a39394f442c838bb2ca4e49eabe4ac2ee66ca748c4dc9586329e5d4988812d628e36d1731218abe8a3a4628e52860a662664f9ae09b93336c5a8b3162568a7a721766289d2ea17224c5995f2726b82746929eb089e9321622e4a79a632e1346b96b05f314c10b31ae2ec9c92b22e4f9ee2162eca39390c5296658951b637a99a1eae823c5695329c62865a163dc5254f06148c971022fa5e89098652c6b8951662c4ba8c545c294308c290a4c85d84b9a6368698e61a60be5d8850c23545e89e98649c6284b9ee3f8659d603330c5d8cb2c217434cb1093a2e47cbd1324885ea660d53262c46daea624a38952ba5945e84bac62eaac86a93e5a8214d31aa2f4658c30eb3142d88faf2196438b30b13569188f97627c29c8ba161a623c598a710e11e53c54d312ec54d5913941c2cd2308f51c4f90b11f4ac50cd73dc23e18a3394e27c36cbb11725c85ac6458588999ae9d862862ac616222ccb3866045288f97621cad93343d45)))
(br 133
(br 141
(k 7 33 0x5294f19e2144a8fe33c2e8c51822143d8731262449e8b912a20c358ab29626cb52ea594968ad2b61363bccd95329620c5587f27e59ca39772b628c8b05a95a23c988cf2be4fc1dd3b0f74b45c5372cc4c89b8a391e214ba8b50d64fcdb0cf16a8f82465d9eeb189b9c634c658c3)
(k 9 29 0x1de29d472ae2ae4194330495877b5a604488a5095156294958a713a34c5f29e1fcb889599e29a33cbb1212564dc9992d2c2568ac8a3a9a4ac3bd570ef2ec3f85da8633cc0867a9e19e3bca55fc13d2b54d18a50c52a7e12d2464c49b9791b634cb286dafe3154d0ea33cb0aea0c3286262a38511a627c9f8c510aa696125ab58a689896a4ac328850c15ac305952ea1d44a86114a27e4582954d52c182a68cf10a4c845a420cf1822d55d10a52c5693f0ad5d54314d262315611792ba51cb096b19e53ca59635942b4af89f27e5b4ac8850cf13eb5a5a182584429a51564b4628cf4ccf70ad0bd14b3045c86112b634ca8771b633c639852d450c569321d4b08a694f31428c950c128652c679612b258d6516530a5393343c1767b9470aea9a9f98f2ea56c4f9571d611677937186a28538ab8ab29e36c4f8d31de60a3e11f27e28d6b30a1dc4b9450c12e25942585d3122149192b55c55d372be68c4f95d13d28a1742b5652645fc3f91f31c574a395f132b085f4c35346c46794353c9984fcc31762b44a87712e31ca79852ca28e5395918527460860932879961821826d92d1d638c698c313f21cb88770c157c4888518e43c4c87f23e25a4f95719e5b51714310f196514b18a528648c958cc9d6186639791a62864eccf5342b5750c759421ca1ad619e9f83bca3156164418d31962f4628bb18e294a1a5a1614b5330b52c63044e8d319661cb58c747c51c639572d653c3bcab0672cc4b93f1754dcc58c50eb47c698cb2862ec47ccf2669e8514c714533c950a6a562ec4b97525a47c5a93d1361f49984399658c5694726e3bc7596225a5d4a196145cd5))
(br 139
(k 9 24 0x5694909f2f459d7d0d333c615750b538cb093327e55c629952b62c659c4d88b2fa0f6ba82a84599ead8eb1ae23e59d950a5594318c31471a6438ada7e4ccd52b209bac662834c61aca9c8d72924842ca52ca7a7257ca99472ce334c095b32a5651f0d74fc5653341c1a65389197657c3f9162eca996312e5d51f1361a6598b513e17c184c719e51cad8e32ae334ca95918a7b851d6532a334ba8669573dc3dc59c8992652c4cd5f29e0db594813124dc918a191351cc10b55c42cc5d94a272272c4a8a2a650c5993f1332c427ca292327e52cc095751c5154f1474dcba8daac22244e9321313dc51d3356453cb299e19e11ea1867a7e27cca9592664c4e317d28a1a6a3a421534fca193721e5c4529472425144cab618e2ea9b8d310e33451d212b633c9189c86b982998ad41d5d1211321d5391ee33c5786792231c4489d2b653c99aca174304718cd112274619332e24285509d15e1ec6398f2c226c51c8735451cc528a1aa4845e84caca5285d84f90e408ba8a395e33d950bd5652d)
(br 157
(k 9 32 0x5a82d4ef1ae588d318e13a166244959166789f05ad651ae684599312b29e9ad36227a5e97130c429610b29454f4619761475ad3904a99e214638b517d1265945d95735a56435ca3ad62f430d2720e31c2c435cb52ca242419ad33c274678bb68c27489069a8e4aa7a6a83bcc316a3562d46993f186a28c10b127c35caf1716b45c56d13d69430d752ca31c8385c46194f342624aca426b4989612b64e4cf5e41aa6792b176236484589a113d50c5a9070da4c4d72c267442883a722366093f13e1ae878579d62b26398a1474f4d8833d3d68cb488da9e2e253cbb89f2b64fc879275ac28a5d53d2f25f495baa164ce98910a29451c4996b594ab95918241cb093909e9657549526411eb194728a5c49589f2727187d0c71b633c6993f0cf5d446ccf242a38972c652c699751d636c4ac9f0d53bc9f95b0db43c51d2720e458484d518ad684590a292b2836c638fa5e86da8a147524c692729656c31a9eb5a7145249baca27ea78518d529e2ce51d3d48435c358c11262c45ad832b627ab19ad15a4fd750488ad3422c87d0cf484c48454e431cbd28a5a828c5686aad22f54727e2c45ad2707a36c6686b2721aa33c608ad067b4a635492d42b57516b5945c5ad0a3ad69086790f18e23cbb17b24e428938d335e58d5b12312718a578bf99e19e6b8bb18e1b68793f61c35483a8a61827a909aa174328cd20e1aa56975182244448448b251431ca513e6745e8856c433c46c959ad26e43cb28632724fc6d8ad2262ca0fa188eb1b62bc6b9752c46986799a31cd18b294ab899d10a514990214c6a8e59c4f97727e2cca19571de4dd7117156cb29752d25157917111b11b20e9c94317631c609b10b15e4b528a71a9a29e304af89517a4849895928e5c4b084f13e31c8793919e99810630cd7286594ac8ef51c3bd370909863e836a4e18a5e83bc6ba424f54f0c531c7186a9474cd2d)
(k 9 26 0x584c536a5ac839792e22942ee5b54715b484bea722ae57c9b98129633c9f9ee16a315ad0c54cc52434b2a15d4e4939a320e4acbc8778b3a4ead82d58736268c5299534222442ada08b49d6b0b530a4e4ca88525619e629ee24e9b8eb0d29623554f53429655cc193f2baa68c72d641c9b93331224ebc8aeb0a5dcb68f75640d27b8b195b5746a94f2b2ba831446ccf30d310b1857a4e9c95928e14655d371375b4575311796546a93354c1fca58939570f74dd4d0fa26e618a70be1ae7793313353c7b23e0ef29cac94f23e1866982f283a7232ccf0a72ec64c679aa23e34ca987b2d655c838be19e5ac698c716b5e4ab9075f435c6792726e53c5651f31447c658a399e49cb590715d6ac6711f272ba8ca8c32ba584b59754fc11e698db09235c2f95718a2143086994e1794e4c717620e6688396a7b8c68bea7299a8a838c5122634678bb17d0a9a425257536a53851d7d2a6c286297a17a5245d0afad6a2853ae22c619e338d728e5c54f0c52ea8d8baaba15a999ad0c117a5c42a68d9453022e9072d44e418a3acd89454e4a72ba274a785d26629e5a8d22fa2fac2834d535c4ae93217a46c838c50ad18a524aeb8a15a2e862b5a228658c156441c2bc988b323e3d856a8e2a6a295f27e20e6788d98a6b4608bb2660cd9505a97941c0e84c86e144698bd2421275acbc90253c44a9a06513a5689118a2eca38bd0ad2429c95d35a2eab8893932304ac8488ad10e31c5d89c99e35c35c9887f1368d85d97a5a8244ef18e759861212745695917a58c2045d18a47c28cbb0611041765e4be9596ac5e9490e6644b10d74cc2c45aa7228e3bc5692a1332f29c94f15a274ca94d32260451831102564993553d)))))))
(br 144
(br 92
(br 86
(k 9 37 0xaf1ee1262bc8e8c211d184db0f72d41dcef11a27c4388b89213a7588e9620d350427d491047515518614124c24c474db184751431245888d07548cc08316b4049aaa2a83b1621fc5586312e46c839a60aa619122a42c4a48615145148e8751b4504698ca12f11e6987b20e1cc228870c61dc8784113e3ac518311de25c3294a0f30f71d4d318627c3dc6da722169e88d0c349c4f4ef09d1a627cd29851ee4cca1a0e2c4b68310da0daa280c63a9a65281547515530c91824cf70fe27c718af24e0ecabaea069a7abaa0e5b4a286d164548ba8459868eafa2b64cc851550bb0b13cc6189f1d4368650a1a3e528aaa6622ebf8a0aae3dc3cd3b13347491851cbb46c21c5381fc5514e498451862a43291d1621b53d03a8934f5071171e65048ea8a0c22953935c2fa3a85388538cd089e9b67b91b2ae57c7992f21e45c6189f474342578eb0d45589709334c0e81a81a27a1282d0554af13e16c618ea23c6999112e2a83d07523a2284d0d32c42829e91a139685a513948c1d4a53020c42156d03a9c63dc6988f16225d5d1521a6a281d51d3224c4c08a51943697a11f21627c538bd5d47b9c927a694a29551992952d)
(k 9 34 0x6b8d74d4439d923650cb49132d624c558c341c9894925a23c7b0b148c9d83d9354bc41c979ee25e85869b1a2ba0928da8e25a314a387f0c32744b8311523ec3486109659c2c8b55542242bc5acd31d4498ac93a5045a8c3216634a48b13cc29246a8a11609b2c4751a91ae538a92aa9e85489e9e68e83a8611733cc8d91d1352c46282fa0e38c0c85886216446b320ea13a308eb2b20f46283114a154ca8591525157903e9ee4c42948928641c50c8b0c24f48e96923620c7986a47d25a4c4a093d35c2ac310d70fa5049e97d152a483095e0f707a5e84f9ae1c69683a95e5e41d50b042c7d1d4c7083314274410622a4350418ea4d41893d07a2c83e8c52d4a305198e016d2f15e519a128220c8baaa4747516a282c288e91223aab9490a35e431d6d12d46c558c313a022821504ca91d2fa7b9330d245c3d8c323e6b88f8a516a194959592623ac6189b216614559e62aa2f4469953148386b8bc9e63bc43cc725e28e6190b1c647496a8a1ae24cb591f28e4acd095718a5f4ac9b128a41c4190f33c8511f0532ec5154725614551c7ba5e176be8ac99e0ca2944286796a2bd0701255d23cc51071e630c468b315623e5396b0f336cd689b30a33cae93b2fa48c7b0cf2fa5656d08f16d1ecb108f0b551d1b029c31d071f4528f633d3507b14e27c898db1762bcaa89b38c3cc678e34742564ec4f8f31567b92315522c2684114736c061554f735c214310bd46c7d93516a30c55417522d351f4c51351ee6145296230a3681265acaa94315e9a98a3dd6d08b0ef30c5e85e9ee55c38d0f14e2cc6d8a51350b1294d703e85b1d4c75740a505b1d46d9ee1ed5d16230c5396d3324749a976518aa8f313e2cc559072da2c4628cf11a4753305788d23a799ad0498ea918678da16a519554f539))
(br 84
(k 9 36 0x799122ea2f42e99d18e768b68ca4bc838cb2620c4897a2e5884d2825c46520e564a386d0422d4bc89508f2945e83ec6392d23c4bc4599611232cf314a0e422d7508b2d45d0c71622f42c8891e676a8a179174c689d14646d7d089059515850b50cb17451a7a0a391704a1958139243c7794f174ea84d17a4ac5e4a28ed1ee4cd9d08a4c432d6925e4b4c29a91e68e85d42494931c658455540f6d489f14a1340d4b12aa43c5d89ea6204fb526590721e554519431760944a91213a799c94d414e2accb15511d5e4968cb15e25e7698e19e4e86591611d2bc6ba3623641cb50cb514798504412f48514930a18e5289d1622cc5d85daaa3125e95927a2362c49e96a0ed2143b4b51642ecf317508b38ccb097b1a4f4658f34c44f44e92d4cc32c8392f2623b54505927a9aa9a11d11a21c22c5daf21fc8b8b5134718971154530a3dc8d941262534968134659475147790f35a5f4718f75542085904a2f24f4a6955196a49a90812142049d0d724c44c9f0cb10aba86d90f3b41b4d497a1f63b4af0ef2ccb484f91219618c5388f2f2274aa8d716a21c952b40a394f4f48e96a254129590ef134838b126e4bca083294a6742d46590a1b5790850bb204c88ad0f607a4a92b17a2c4c484911a1a58d13d2741762c45e88d4f56912b13a2162d4578ef18e33c2d52b14135d3d08b31aa182513d0e41061145a8d25885aaaaa486381a53d2ec6584585a8d74f4968cb33c9a845ab2094591671ee8f8ac85549eaf21a43986386e0a420c59156564c68bd3dc4685d93a254b4a6615927a9988223e5041c9b12265c4d091d26a6d4b499145cd5)
(br 172
(k 7 27 0x3b8f7354354a30a31745d54531a34c838cb3125b435423d452da58858b522bc5d52d0b54c49a94d0752142d6a29172aa6a49a96d25a13e58c368124bb204b68cb0595141241925a286148392aaa497916a628b69da4e43149517a2942089d)
(br 156
(k 9 32 0x21487842aaa4cc368a519e574a2af25a86a8ca0850e59d0af6a4164ed11b1aa3b49531a12a6985343952465835c4789f14a5d8c314e33c6585513b34c8389b15e38cb10cf22c2944295d0aa694c29350221b46a85912409a5258d1042ba5886190a27caa89316a254ad0328c223e2c9450625452621644934c5145897631c4a9a51aa4682c48d12a554b894d4f428c208678c71ee21c6988b1766345d549164574a511a15a248b10614f40b25a9da4d44a8ea09b2bcbd0524aa9b52b424cb51ae33c598c719618e4a86d30a5345c5451841c8309aa11a269350752945e83217a23c578d317616aaa85d4bd254d289330a6d433c5e8bb46c839491aa15e3543554d27a2468384a99645c254f30953b4b126a0f63cc8d8391ae30c6a8ed1646903e8eb6344698533a2f4d086b9622d26844a8bd0ea44c758a51daba9431aa0c229579085262255451493622956d1490b29e85d8820722157103927c49955061a62104b68d545c4c41926a628a48b523e38c5788b15a4f4468950ea064d485684bcbb91a47ca98b230c535c519e6b4368a694a14a1c9a9056a3e3a8e316b23e5a81caf228a4a86286d064072a2a8223e255350f70c551d490cf15a99845c678a3a3ed08aaa82104a693335a4d4d504a8c530a58cab9a92aa2b5a135a0e4a486d29a9e8a49623085297a475d90951da0949a85507a5141862ecf31ae33cb50bd0f315a1745191b19e0a76a4872d414630c679851d48b08d96a9885a91e05e8fa5a89a16a3280d247cb496d6a4c28fa9a94507d116628569551662ac6794529a1f462a9218a15e5e92a3081767996a2b42488215a314cb07d35429)
(br 106
(k 8 32 0x8348c9b2d4518d318e2acb58b328227c6588f0bb05d91e4e89b1262cc6591611632cad069194176478972aa2d4638b30965143289f1362b5170678ea2e8134ad0ee23c678c708a2d45990213a41c9b96b0f34f4a388f12b2b4c30f723e4bc7793a23c3f84909e1746909d724658ab18e0a44f8a318d2ba589411f40a4269690641364e87703f93a3e8348aa0ea4784e9861945185d13e3923684e902176b48512821c979049a7a4ac97945644569a533a664c29c50fa574aa89f2d41284d22e1b4a08af1562c84e90a17630c8d0b30cf2c4579550322044f8a315a5046392a176164558af1465544e89526662a922949a861)
(br 68
(br 196
(k 7 26 0x1465292f20e5888533c4689d28a28e568db0cd3ec514c29c615e558eb1e608f94a6688f15e5d44e9a60aa214578a713a65828a658f72b49505d08d5151712d14e32cd70a6830a8225ab68569160c2978a194e5286513a14c8b88f1963ccbb0b10eb2b4428a53b4254578ab14d41cc70b12163b4969671de1de3a8fb147274ce8bb19a5b48998608528a6695725e1d450d472ea31c558ed18644c6b8f719e46c7992b32a2ed1d)
(k 9 29 0x618c0a9a8d88b0da29a9798a2c610aa696b10e694cb0ab1635d54120e3cc30cad15f12f21624c1c8f7322a688755429a658d234c21ccd0c520428248c6d8d709a1f54d19e5b4ae93d2363cc24ca31da16829a55b3624ca19171d618a2adad1553341292d2822e8629410c52bc7509f06e32846ca31961946989d282154838f315a468918679da574950a318623c4a89793e43c1e9430ea504ca8d720e554c713b14d4bc8b8ad39250c9e82893a246c28cb047a9a328a69263cca08db2ec50c658c7176694aa94e5142ea5744927a3146054d1b629ae485d4c529a769a915a254268bb2c41a4a68a48ea31c5d99d0979432665254d04a6147584bc9f5d446c930cb3323aca19331da5c4d09cd36a6a49e9d530aa38b5a0e29a9a98a29a554f305b54d2aa2bc5d9463ccd49852940c542ca38e3266a695520e4747990a079aea5545d14a0bace92a25e475a115e45ca19710c255c6b8bb02a034528952baaa93b0a5504614b1196282ba89e9da524a68aa90a4ccad5a40d346c579072d242c4a835d1b654638a714aba92f1966b40a54bc85106aa830cb12aa3354119514a24ca49411564f8aaa1e2ec295710b1196ce8618853cc2949d0c5292174618caa7a2c4ed2ba14a13e47cb88a18ef266a099a1eeab869aba46c8388398614a6b85c45d94a588aeaea07999a42c588ea524a2a7a14a4a82a85792a6586b51f15e7695a2822acce832cd74f44f8619de3cc7b8ba99e44c5d8c747579))
(k 9 38 0xa68246146958e3266102a389b1f635c4fa9a6a41e87527a51428ced12b32cc520e5f47981967690a56862aaa019e3d8930ad30c2a863a163dd3d0f33b4979170ed50caa96a1248104a2aa102618d717931c9690a28a10a4089a1b43e86348134a4f4c091b30a0baca87d12a4bcce92d1d410a1d4d29851765691a25e27650c1ed3d25a1d495a3627ca29551da628102958fb30635c839335342aa204ad18a23c53b1a5144a97913e658b20859863a8bb10636c7689b0ba4b4c28871562cc328cf196654a689511a23e554499071de4cc5a90a31c3e81919aa082d4668f739234c4a92d28a32cad29a1742365a8cf16631c668451a629a329bd25e32c4a99d2ba15a534ed09a554c68bc9c950c7592d2041646d0fa0bb164c51756b42085214d16b11f2ed4519a5692d34a6558903da7a498d713e26c3689e92a5a9171d6614088252ba4b4a294325e1843e8210921344787531a32c3358938a5546905148b8c31f6469430963ac348925b41252d26609713e26ccab12368569da4f41254135a05d3b4c505203a8a3654c48ab14e20ca186513e41c798d315a3b465aeaa3828a568aa4f40498503a5b4128295f423d4d0459964a8930fa2d4b15241555d58d0524f49a9892f406b98a07bb225a4b68c27247691a1543a97d085554ce892694a28a2b1236d4913e24ccc8951551645a9a136a2eabc82915533412ec69a91e632c518652fa1d476945362474c48d311b334cc82912a19a3b4593426d4bc8bc96a4088e97a4d49ea6238a07d2154d25a46c22c75176254ae93d1622cc5a93a0ed1062c8f31262cc5195523607a9e8d70da26c5d86d93a13a3e85d03090ab49351691d4274cd14d14629cc51620a68c2654268bb13e629070224f4ae9452aa19a4091d2fa4d4799413422f4493621c8a5)))))))
(br 142
(br 156
(br 137
(k 8 20 0x5e8f7182a38b93dc4c8c11424f4c7136156658a3a662cc1846a92a2d4618b28b52c41464ab5a0c72e458858c752f4608550bd2145089b0f62ac2f4b535a254e30bd2625e4588b31562d4cc8450d22e43d8c1136284d697618e30d710c71821822f4d50c727c214518722cc8b85e4d52ec2ec3553330c2c4d70a3199304309692c25e4a88b12542b5650ef46c6a43a8ad1625e45a8c326466447d4b21e2d47d89b15630c6b8b31765c9261822c4614bb22e2f44d8e319631cdb)
(br 125
(k 8 25 0x2bc698b0a6a14e3499e35c4f94b35a1664a94717212a5a8758b50847b82c95e16a2e8164cb3b4354b10659422c45a8b94d4618254b68b212ac298212236b2e0cb26a0a146c76859246678b50f73042449a8c113634d2f65c6d8c35c448c5a85c96226c6186d1240e4a313218248c6d8a70cb33c5593d0b53bc4f4c30d729e33cb90508cf4f52f0d745c63ccc9ad4c430c5a8c28ed34c718eb0ed2e26086784e26a6b8999de08733d230c119e2e89365c36c698913dc630b116a50c7b9452f221c2896506d1844d49135214634cb92624f4348d5165304bb)
(br 143
(k 9 24 0xc2a82a586e17a6589f1562ea6082e4991d63052329e4cc5d4d49da3522e43693d19e2c49884997a2beb8985156b28758cf1825a82bd4735a284c79231562552f0eb0373b4f30371313046786d1562eb2e36c304658e30c124c35c6595a1964f80593231e4a8b112215a016659421625982f40b3425044c96a30a162284cb16abc8bc8c716a2c49e9ad0421b4b904c8429822c8910bd4c427d790c7284588b30592d448c568b2982214bc8439321ec950bd1ae3bc7187b1e62ccb90dc164da8612d2234589a50d21e6508ba996b8830414b0a4c42e579142504a88b32e226ad61965394e659821b41b66093e2cc2bce31e62c4508568c12e47b8ef0af35c2d460ae20b24c49518509532c99057a1e48c558b55e412abc9b51de2c44c86d2445fc919431b63ccd30a38cb5e4d998f22e3b4a78db2da4c45c99e9f8b881c8491e6a28310f317ab2931172304bb0590752844a8c116a2e4978911b5265350b8942162b68290ca0855e495095164304f70b11045cd2f1712a23044d0c71a63045aa7a2ecd5)
(k 9 27 0x2540af21c53a8e0c667ace4fc28cdb27645cb18b310f16c31cd30cf52c11b25eb5a9e0c64c93515a2d6a88b30ad65c53cb11161ee6b9450d72d45e4639aa1570c64bcb394335662c268a32a246d4f33c16abca7e4cc618ba95f21e584b98bc93e4cccb8679ee30c91ab677861ccf10e3cc8b8d321e3546d9352be52c99b5a21e2867792f2ecb592a24cc397927e1d4568658da0af284798a319631cb314f14e5c834c952c42f25caca06588aa28cf5c4998679da28a6181656512a2e4ba8ca1da2e4255853042844bc6d2ec33c38d7569419ea18ef14f1da31c6b8c10a130c5cbaa27e758bb34a5a8b58568b9182b385394230cad89193612f29ccb0af18ea184a9661333dc930951462d4b09453bcbd16b0b08c12e22f4691425ab5a0ef24c2f4690d6a464a979082142c28491791862d4998b20a122c4d0b119e6c4ab8c116a9f8349766aa7a28631c878db22e1b65d92f12f3dc3dd3310f5959d04689312a1a46094d51c9f8312b65449e9651230a745c51c71a5e28646cef14743c16a53a7e21e2cdc52f40aa539171e62b4428d715e5082f4c14cc38c5095b2a24cc9e965126da8cc8a333c29e4a9872f24ccf70953b43b47b8e31b41b65a94d2a2235a509a16a5d8619176b531))))
(br 92
(k 9 32 0xb5304590da15e5e82d4c12ca988a92d213355459c9f91f304594f71555a48994111218215e5eaa21aebc92321418e18e778d70752bc768bb162284448c28da10a878b350c5a8a92d25186d8b094150c9e8bd0ca2ca248a90424b4508b14d46646b8aa9ad0a34d44d4590933dc9e982216bc88d15a3125a86b8ca4c8a8a8a15243c2158516ad4997176a793d2aa2842692b15525acc81911f5a45840931a0f40e88d07d0f75acd686326648c5584398631c6d9132f45a5311350c44d5bb05e90a234e288a031932594ce91725a4fca191f4d45a5c51352f49888531a6c46d16958c2f443b122a4265790d30a714311a1fd472f44489922e6b421ca90da0872f457a5a2ec918ed2b4544548bb06aa289a96a2a21b42a5651692ea4c5351992d4c14bc25a49c33d3d08528c91b0a15ea8896b5a3bc2bc28e7193f2ae438a114135cb097913625c858ab1b62cc618cc99e17a69aea11227ab295211a2a42bcbd1651243dc6d1da3053115b09e932588939c61465d8ba9da45c5d5410a322e2a53133a2b696898b3212e609434d4282678a927a1b46b454b5234a9a8cc9820eac48679de5aa3612b4bc614d70754f429cbd0d74d430c9716626aa187ba2e25636c35d3527c3dd4512b31a42cb289aad225c5499916650cc497910a9390f0971164bc5596928a2bc2a4d31766b4368438d74d429cbd1660375d4284bd4f42a5790752c51f0a9312256cc9792d4f3)
(br 84
(br 180
(k 9 29 0x268bd1452ec3e8b323633c958af1de4c416136d3d25633c2ea24a5e161514f308b46c46d3b0ad504264265612623cc5993b21e9a8b08bd59c650ad31258415033c971b4468422562eab2a9a1ae1326789ea6a654ba8ad2623bc5d0af0cf36c2bc5d26624ca690b17a3b48501744532c598bd27a5344987d26aaa8428f326a4384982690a89842897a8a3bc98842aaa1324cc3e8ed2b621c5995521e28498a6a13257865a9a6385d8c708532ca312725e4cc5392b2ca554989351762c49e98214e23e29cd711f31c3ccaf2c24bc7787f0af18e6786784c9968d8ed0fa0c14f442ccb0ed5e4aa89ea76044c694504a2b43e9171e6598132bc9964bc7990f2765f4e696d0da104d899533a2ccec9852ca3b49a9a91261a42bcc12c49510f33cba9452a656c5694b12a4bc698bd1824ec938679623bc879f60bb22cb308720412a6788a13eaa87d9425ac4c85989942c26431d3d44c0853044a8b31f66b8c71de33d330bb45cd5)
(br 188
(k 8 23 0x5396b19e1aa5a8ed26612f354ef1431da4c858d452664fc57ace16a7d86d8a2a5eab8ce9620b5a7a6a9ee2ae5182d5553cc5551312f2264f54d0b546c48c4f4cb16a18e2ecd50cb1f6a28a1a9eb29452762d44eca30b53543ecbb13d1344294f33cad877a161662bc268853b43e87693b44c4bc355554cc44c4ed3353479833d751a62151b58448c33cb18dea369d94717559c658778f731c3ed9904299e3ed270f36a446d131274fc3dc9ea6651455d1f0a299623e9f91b16a3b489893a7a19eb18659d64586a8ef28a6749fafaa088993327e2c2a28f325e87850cd719e044a684528229c698c71963cc4f8658b521419e5393d29a4fc390ad4cc3e84289a0658ba2bd3d2ad31)
(k 9 31 0x22d4108a0a40c0aca9e885aea135a910a58c5985d194215a102212b214390c116d114c093d15a3cca19953b45044d422676a82116a593f1c960459963664be84921e6b49eb0a2cad2822432d991023bc5e90a2cc5d98127ac6842d3b1751da429a509442c9984c999195d907d26622d4d04ecfb02547c4490aaa8769551411daba9651665b4be90f0b09da5941963697525e4fd3d22643c77b5227a1da57b1a4a833c4c99958442955302534798bd2862ca1c893bb26346396a0609f6266299120cf6348b08b42c8f90f2aa5f4d5022a7a5d43e9a533a0c4208810b26840692d12d1247988509a224a1012c4fd2f0a70254ccc11333cc3051723622c29c6088b17a26849a5a27a40aca15a5ab5227a9a86096658c2e94d0220e53128a1463dd31182254368db11608496826c850ca21c6d8111164b46909206089a33c4fccb2143049507f22c411312d4c08428b55c440aca6544c8291aa09aa682692b1a6a2842d457642c26a9421eea086a82548b10a23e7d985504255450bb554a690b14e29a32842aca14e6391225e4acd491b1123cc504c13b41f6a29872e656c56d4b0893dcda99d18d5f4779a52265545149513112ab296d2ea0878ad5953124649c48945276224251455343b4b51756a48f9816858906785d2545e86909a1f42493d132594a68b889ab52328b5022514b1)))
(br 76
(br 180
(k 9 23 0x334538c1162224568253525d4a718245c678ad15e2c48d8d51d4e294d0ca584a08a289e875282a38d521629c59832d472c451d550d524c554c10a29ae79b0a25614e45c638cf6144bcef13d44c1a8c28ca22628cd51852c5b30ba98235449b322aa6645d18519e29c1a999256be8609853b419e595512364fc129952566142b4618a715e24c0e887166aa8f32825340d4678b11126a94513d19451440b2216b11a45c778a7322508c119e594450851aabeae22ea2ea498c71961a45d4812fa1426058d175664698250c221424c6d1753b42c435c8115633c899795943ac6995a19e2bc3050b1626a8a08328608da1153d61433c63a8a1823bc5799a4a818e30d3d29c31ced16224c6b89f96619a6790f22e18e3e85792f2ae2444b8d70cb31c6986599e142598c28f312e7642e87d2ae2ac2c46908a2ccc147c1a6978911944ac2ccd728e56cb098512615e768e322e8d8978cd3bc1669e86d3544ac2bd551aa196318ab3ed35)
(k 9 27 0x5688506d19622ca8881142214d50ca43c6b86599e0d54f47b8a32cc17459aaa14750c3551f11f194768ad2bc594aa856ae2354639131d419a4286535a2e2568b32c2538b88932263bc29cfb30c2d63691329a074ba9652c41434fc719575c41754f2823ec408b8a3e1ae798579d60cf25e9e98628a4bcc097531c585132d434c4986d1d66546b8d50499de638b51020ea0daa893d3343354715715747d23141514b292a50c8f951504798fb2662449792b226554554bcb7a544d51c644c9992f2566a40d59d3223b453863aaa42853889204282bc8621a41021d44d83527e53c469822864286523633c619135942863cc8d9230f495965604d2840a5a2aa5d4bc9a52b45e4a194b35248c7991b1624d4b505e54f0d5614aa88125e2c947534366aa94d0ad38c6798d2fa2263dd332460ea9585ab524b43555126a3b410a5591219d4d461967116074a892d29a34c898d53525e43a96208fa96aa863216694c697513550c50cfb0b543c2254d35a2aacb84085904aa882259d58c2d51b15111f594768b14fc16513059354c15c412aaa90b23672435d8d2f2194a684aaca2864cd350c10e43b51324e2b47792d03a9ee5543490b25a4d4d518d2ca1f45691325a2155106745d25456912b0b3232a2826a8b0b7a47c9192725e4fc508b0a5a6c4d29912ea1aa2b4aa98115e2ea5586a9664b41d4a109533c61aa2142a2849aca102768ce95534a5944297516acc94d0ef1614ac5544523e535850a108a30c408ad0951d43299d29e51c615270baa825a94d141514919655e46741862bc538750ca429415e4ba9550d24b41b4a115117415644b223b431e3693b594a6896850c7523e32c6b4a71e6354229651daaa832a8a6441debc951184515230892a235c508e35348107b8894aca189316538c768a71f633d615c589))
(br 90
(k 0 0 0x0)
(br 68
(k 9 35 0xaa15129ccd1aa5c4ad0ba3dc898ef1ae0fa678c708113d2b4ce97530c09390a354ba8d755447d4112a5847b8ef2b59909510f3344884d2ca074779710fb30c6b8cf18e284af06d07d8da6a9762e21ad246368fb30a5149793d354618cd2ca664ba9621020b2568c72c24f4669552ca19458a9a28214e23e3429e81751f14e9e88faaa3a8a0a562666b8768da1f4718d26082e9f627a6a86a83e9825589e9463bd351351de31c578a723e334aa89a6041de58b3a2aa334e686d3225b49e82d8871544d8ab204305650d533a59d4506a92e43cd68ab1863ac35ca31de29cba95515e3041d4cd1da5682e81daaabaa6941daaa9851f66a48d967226349822b4b68aab3a594c6961282cc80da6a8a715e3cc9797529e554cc95abc858a162142eca287da6a4f4619612aa31c538af0cb2b49111a13d4d48d95134a1d4ca87b1e65146188b2ca31c538af10a5d4650ad2ea0cf174b126a3ac8b96110a20436c5799a24c638b586b8958fb63c8d92621c654812c614e858979c625e6d9130af4f49a885304154ed2543554d0d50c71762bc798a732a1d45887b07528c76a6a1452059d055534068ad10a50ad203ecd52f26b48128a13e459761466d8ef1c61aa658518fb3344b5851565041165690a1944686a92231c678af0d715e51435ccb1de1de5190b1aa33c638639564a85d8d515a3bc3288515e33cc30aa982254579da024c409956b5511de2ec61961246568f32566649680d2e212412a694ba8ea0943498510a6094e15a2ec3a98528589)
(k 8 34 0xa10aa4f4a114e5e86b0bd124499131b60545842505511427a4cc679422e8310ca1424088d1451aa34cab91b15e4a83549a942555a50fa18e36989050a7a2342c49518eba84105e8952666ab1a09217a2bc58a7a28e6a8ea23665419411a5e8ea24b52216104d48c2175092659170fa694c491b32a185310ab14e4282c4c897a4c440895122b2879853892214a694126624c8b99a1e632c678c710a5d4ed165282126aa88727a2c4a68b31021f42c5350811542042909a354c1)))))))
(br 152
(br 92
(br 81
(k 8 30 0x1132f40722f479aaa24e4acc312f44d472da1ec558aab5a10f55c9310b12c6d89da3627291828861294554a9149236b28628da2463153d1992ae274a186d14a5947b91b2265a8a48a498a2f4529da4e5591b660cc697f2ee53c4992d1234ac9d89f08b43c5e87baaa1ee43c6115a182ca85d5a13325ac6093b25a5a44f955226b0819c778f713a1b52f182d6891aa650c1ee97a3610f48d7d17514f46cf311b1e6b2827c753b456435d7515a555415741d44f5232a22a4528544750d4095472ca2467689e8b213e49ce307d18535)
(k 9 29 0x2aa08f3b452a2e1e6938ad19e38c554c125618355452a1e11f2f53d0a718222e638e319e4ad5d01295a0c107535c9318a3b55d15d1142b4a506995a5e82d4ed1b418e5ea8e2a45546286198242a261de1ae45c5786d13c96a3618251c24d1b2163b49389ca3e33c3050f0d745c47cf3056a8e554628bd14730c3d861ab219923cb50fa2b28b8619453cc25c5588d2ca60825aba17a17a5694a14a2d51b11715a42c4acc122646c6787d1e676a5e3589b90f22e07d25c548a10c127416a4b8a546d2f4d49185686d14223c4e8a90fe2bc6389f1da468450b25749e8610da1a45093917a2726389f5143e88b8a51d428a5389d17a5743e93b28638d750c722e49d0b0c71ae898478c715e3cd0f1174b42923a95d0121fc2bcbd13634c3e8a518e0c435c9d1525155508789d1d44693d2ba31c3689b15625a5487d30450c1d43d9412464f44d90b13a608ab1524bc508a50fe1f4b50ab0d70fa799611c64bc7d88f94e4dca1a6a1760bb22cd717a34c3e8c312645c85a3613a2ba8d8a525a4d49390f33cdb14912f04597d2ed4548c5a9652aa1c64f8629656b41f5611474ac554a2a4e4b434c31c8f14536d170c518e34d0b0f31234bc530c527a22e2b225cc55742c8b5097554c108d28e8982195907e4f495975226314259471de2bccca8618a36c918b546c548558d32141e6ba933155292ab96128619415aa4a8a2ea858a19135940fe31d552a42ba6096a16a36d1b24c5748d88527a4b46294533c1a69c83b8c528a91829072272248e30ea4ac8992d24e47c8591b3b2724bc89d31221432861294f7))
(br 84
(k 9 27 0x504bd1ae27c658b314e56a8a2942e9590cf0cb17a564498724cc8512f44c7b8a292a28ca68428cb1f4458a696a0729a889a5a126534205350da42c9694b0ba28c4a8ab11a1f44592b24644cc112d0bd0bb36c2b4cb51445c8990a18e7b97d0fb29432d550fa11e5a9b50f714a44ca306515a2e8a292f2b252c2ed0f25a2acda913146554778b51ee16a6b8b31451666786245d32c35c5a90ac6855449b1a093554f714d36c5e9232162ac1a8692f21b45187d3049a89a1752d4bc9a912a2b4799172d24ac3ea3619625a26a4f9b6182408ef10a35c19642a261764984291a1f6558a695e10a7b84799e0ca598568cf2543cca511312d1b4d32744bc8586792a4b435d232560928d83d8ba28c1942f51b22c594cb0c14cc2ec6ba8a18e2f4ac8d715a5a8898a9a3629c5793f25a4ac9794550c2b46092b2964bc9196319646cd294113aa6860aaa0cb6a44bd754d4236609a52fa5642e84a87b4d49d8a3a5e2ec47c352aa15a1286d0ad514514a0a561829988d9f618e898455a53d)
(br 196
(k 8 32 0x8508d3b4214608bd1555a46b09d24c9184e9b60ca408558ba1b42bcb08c72361b4918932922ac6785d2544b4b694d13a5d4a1165139184678bb2a62cca090b0a11b4214ed10248ca69495141d443d5529a182a596a0bd5547694d182255130428aa83a1b4149824b4a28a112a7b82d45194516a4088d15627cad0b52cc33465236246a685aa723acd68308ed1665b49c89f146368408ce28a2885148b9da5081134a16a348409821543b45a9232d646c7594311a4e475030aaa96842c618b51663088d15746c348c12d604450aea15a214a18569da48c2048d0ad4b4678b30cf2848daa2a49691241d4408a156452979)
(br 156
(br 52
(k 8 26 0x1e618a5948f96d332524879761664a82f52f0863dcc70db1865b43d9492a651c9692311a578cc8a597a42817a8b9490dab28c317627aae99925a196958b2a4e22eaa87996618a3a87d3b42ec9e9532765548f8768851566d4d29232ea6852f0bd43dad0b9a462ec9ea9a1b643d7d0cb44c11e45c6787b17a1f4c51e6254ba83f90a8d85084faca3dca487d12a6983f8831ae47c429131763bc5e96a23e279552c230c9395d156664baa5e5344987d2da5acbe92d25652c5f45aa4646c27ca397d1ac1ad0f0c544c2f53d08d36cc1)
(k 9 34 0x650a48249429196528e44c2e8ed0ca6286312627c314550a1754aa8b28678c55348f9171a618a7b94b18e27c4990a25a0ef1765943921e45c3f81913e32c458c7574468ea14229a4296a0da45ca690f11eac81761c8b30da508b51f4284228ed18a36c6181f4ba942aeb321da1864989798a0479863a94211eac88baa615ab286293e194369452f40db2843908f2f4ba9452ca2343288515e1743cc4116a1760e94a3044a8ad9863dc9191b10622cba8cf0b531c750ba2ba3e88d12a1172664bd552f42d491af219412f23ed0aea694a99552b244d3d0bd1864288f92332c2f5471792eab685697d22e4bd450ae9595542f53d0fa234a29e621e5154905197a142569490ca1b43e9534b4554da9da16a28e718ed2662ec2f47d1eea687682b25a82e90accaaa0e414e6a4752f4ba889a5a5e4b695112a2b29e820891ab25d49eaba13e3289e96d1b4c10569da51c4981d46516a1b4db15d23e8d88fa7a17aac85d8cf18e47cf722611a1ec4f9592a64ec4982d4ad45c8d9131ee33c955945909506796a26c4586d15e3a9450ca1f41685d18611e54c3d8ab1662bc2d49f1361946847d147254a288b2665e85aa9216ab28b298212a768329552ca5154d093314208186369423b4b286513e1d4490a12942915511f5d44788b06d5242f5450750649e812aba0da5a8a491a2922281d12a28811e28c9985d2843923e2146581c65e92729aaa91f2b4bc850a7a1420c832cbd27a26c458310a4555b503148c7986d8cb18e30da50bd3b40484295d27ab281d0be9961da618f71662ec148c75242848d0bd1943dc6d182255ad))
(br 82
(k 0 0 0x0)
(br 52
(k 8 23 0x43c9f98257422eae9553b4a287690b32c5545d15d5345d42d55d48d2f12f46c0c529d2f176534598d715e798322628b54bca114d0bb2362bccc92d2866287687697d45c26d230ed724cc8af10a256a692713546cc10d715e3b45d0b309331c4f8d719e2ecb503a9823b4539330fe34c9d88b28a2bcf30b5284f70aaaea2d4958b32362843a89d2542ec9d1ee2c6b290b09a4b4768e32862bcc104216a2e87691a11a798ab14e32ca28a112a6d85144bc4ed65214a597a5f4515750ed36c9a87688546c0af19eb09da2e8d8a1e12418e6589b1862cc5595d2564d4a993b1e61e643c959432c25788797615e8d98a0ba11b4d4a105d2f42f4812ca9e855a261470d623e76a5e4acae9131135f447d410ba5d430d3523609a89e9795510a17459a2e2aa4d4268751f427cdb0452aa46caf30569)
(br 44
(k 9 31 0x428ba96a14f594cc99525669465a9a09479839061544a087525a31aaa8429da15d29c22c8125a2bc4991b0539868b89788d47c594699ae1567b83a8811b648c769572da4b42a812c810aa0954529a5d8a29660813dc6d88d98622e6b8510da5a8aa8ed22ea095a16a3b45d1654d406129c7691f1d62d4ad22e194958f715e24cca8ba99e31c0c24099a15aa09350ba4a8aa8428ed28a31d9516a29a268ba8ea0ea4992d28619e8b91b049aea5353528424eb29371b6174cc9c92da23ea886da820955453513546c45d7d16607d1354d13548c6345955d2ec594ca99142c5357925a15545c45d2f24e4ac9192d0b54d4ed3043cc16a25e859172a665499947664a108590a798eaaa9512ae0622d41284d36a9a8492fa5b41354d11750c544cd2f22aab282d49a8ea768651351b42d49a8fa1651992ec7b94908f9331d58d12616a76aaa36abe9572863323b54d16519447c87877102b69792a217a5d44bcb51465cc9192b05e8faa885a9da9a89a8da22617aaaa5a608518bd08b94e28c638ef2f244c268ed09f25e5a9822ca6583e8da43c2f54d5744685d4752ca42c599432ba2d4328409352aa608931da4aab206d92322622cde9a52d4c12ca2864a8f32ba4b45086d2162353d)
(k 9 29 0x1751952ea08a1ee768ae8eab28d716613e5a95a352469350aa26a11a25c878670bb2ad2f2da1ac598a725610a798cb31426629a4ed5d3146d836d4d594a383154d5f4b683d0855549a862a8a1ae214c692f6a4234cb0bb1456359d15d1d46a4a69da28e968628ed5a422e6183a9762cc5a8519da3dc47ccd12d2ac6b95a30830d2f2764dc778d719e55c799532ea3dc938baa8e2ba6d92d1da1752b52317546c3e93554416343d4d25a47c6599d12f5445685694d2d4a18a894d2aaba87992f45c114c68c5514314be95146c535352840751ee5d48d0752d4558cd2da1542e9c929a188ac98a2b5550755944688b96625ea892709a0ba768ab0ed42c4bc9b1555f43b54317d4ac28e978ed53442ca30b546c134c8a4615d3156d204204358ca96a134b68ad0813b41d014966334204a724618c3d8c31b62ac2e88b05592e3e8af1460f71aeae91a11a334ad1140cd27c4da2e18e9592723e3bc878629ae18e3e96d1b45944589b0d65d43a8cd0fa29c5a8ca2362aa56a5a0ea5a412e555972d62ec5186d0ca4acb498a38c5a4ed4d4c1))))))))
(br 137
(k 8 24 0xa335c7193b236af9a92b24e4598ab11e1568f9ee5fc5653f13f3ec21ceb0d7352998598bb1de4cc9f8c523e38c4f8eb196a78aca6e16127c71a4e0f72ec811530934ecc7049a765acac93724e6189c961286694ac8a098e4dca999514a534aa91b36c4f47191f13e34c658bb26e5ac4f48f89931cb28b1061ace998639b69785688f11f354599610d35ac23cc50ad38c998564810ba38cc116530c294d715f0ad47c93056aca6d8b096b56d1711f17630ca595114649c6594129a3dced)
(br 133
(k 9 21 0x8b89391f302cc96d2d6332b094d28646c778cca4619947c6789f1725b4b0a8218a47ca393704c9aa50cc708face334a71de9583b51f19129c5c88faa228222c5c94d1aa6789b12f6a4ae848a3649c504519270cf544a28f31de9587696b2823bcae94d27c31cc30a39e68b89fac2c4826499a565ac4f95535246caf88f0fa3b46653722e286a08b925e7b8b095d3025c4628f30a346d3d0830c724e5046599e69a4e20c7bad609f3dcf34ac58c8f093ad69189398251cba8b09c61610b26a95533a27c718c11e623d4d1674bc3545d5231527789e92b2ea5c84789fad614e5ad3d19e5d4779411721dc6aa3e0bb9672be64d374bc594c1166644b685916156c7b8cf10638cb5a2eac85d51f4f4718914bc3bc77136176b092b11f61451d3712f5544bd2705998633c48cef23e6a86a89e98a4dc48d610ed4acb59461950c34bcef1265ac5ad1f2b430c99856a3e36cb58e310651cad8cf45c504999173dc28a538b327e30caf84fa6e4cca58a32563dc6a9e625633c2b4ef30631cb39751b64bc938959da38ca0a9a18e1c66d94b2ce4dc7794d1aa28cae9331eea18978cf46d49)
(br 139
(k 9 28 0x594bb26c6d8bb276174438a119a654a998e1426985c9862fea384795e1820db29cc70ae1ac798cd1864c85652f1b63b879a6625e2ec458d318a1b63acc10db21c4bcf71261390ec27c3aca73042f85d98a1ac5ccbd3cc6543cc7717615e6097f2d6184a9b0a17229e5cd2f31d1f11f0cd5249c85d8f71e62246699129eb289917213e6086d9d650452447d3924e2645c84919a3dcaf26625e6189b2c25689c8c71a6418b28a90db47c4e589302504449911912c459d4928a4ccb09ae11f12226c9a9e6584528ad28a598638ad0b327c24466a6e12660836cc1584419c60bb4bccf0f7162264548d715e30ca59412c2ad84d4554a14e4998c495233c6b98113228ac895b33a312a08514891d6314c684199e5cc4dd3304556d4918622c246589332cc4d9613542bc5da3611e1654bc6d18a0da6a89c9ae13a2b51b0c30dc538cd15e2364d45285888935433c9917a132568b69612a423cb0af619e6d8cd052a72ac9220da4bc6a8a791f4d43555d2b61228d8811122f5b111b15a214b90448d5166194ca91f15a29e8d9225945c9856243dc6aaea25e0dac691b1244bc5857b18656c718af19a36c8d98210e35427d2f1c618a538cd3ac2f45c8b32ce5042ed592b651cb18d7514fb)
(br 145
(k 9 25 0x16b354ba95b1892922a2a08c51864ccd70d50cf2824fc3e8ed4acf70af1aebb8a498229a53cc72362925843dd9535a3b45e96b152265270f7075aea3cc958ed1ee5153d1752a44c867b1231ccca8e0873b4618f71329784bcc51ae56cc78cf29e614ce8a914918ab0885145264515890f36649a8a529c60c5849798a674c29411324d4548a510a6648d9896a446c655752e41363b4b588f29a7b8959751da19e28d5b29c27a678bb27e27a488ad15e1f44285932c3dc6793d2ccce8a693f27a58cbb95f186342a392735c5d44bd6b5249aa721961da9794117618225e638bb16c4e43b889176759351161994e4a393226a95831d2f53c1eebab1a25e4884e56b6144f5950579914bcc294a30a32c2e4a725e5684c84cb324e4d515951432c5685d9aa998b58f709d50458ced29e1b454853cbb18a3dc7715b16c15eac95b67c2a5450f727a36cd716b1ae999e68f89e9472c22b2628628ad0c35c4a088d9ae58c1d4629821ee3ea9226a53c2452f172294a3a661812826a8c125e2b4a88a3ab2a685d58718a14e2b53d26a5045d4994e419c604a31ee51d2b04498e3045789d116334c98a747cef0d71332a45d5471ee53435c978a79ae2ecb199e30cd514d21c30c850cb2cc354a30f649c314599dea4833c9e99d2c25dcb3927354c78ef0f6ad8478679aa8f86b94d18629e9793212256c6b93d2ea1245195e2e453c5d8b099e1225797125e3bcb186a8c5302544d09b12e22653d12f1ee3bc9e9b11b51b18d23e51d2b17523e3dc9993d2b646cad1492f65c4998a91de2e4d486b98a5645791f3045640b621c9a9454bd4923e2ec6b8ad2b64aca704f4ef28e938adada28e8f8a50cf2ec5248fb1627a9f847d674aca98a3a7627e4f46291b24e3546097558c5652f0b3a7e54ccf983146146a392711e4eceb4e4fb)
(br 143
(k 9 30 0x1592aa799332862f6798bb2862c46689d18a1b54712231c568fb2666b54914729ea28a50b31422b4608cb19e31c9e9522e28d8ac88d952b28a29490af2a67994f2b2af86085ad7151c9e94515a4c8b905b18a18a3b4eb18e27cb2a7215528a2b4a988919a35d47132a887d82cab22945c49913d2e4cc829c7d89117aac8411394f45c8ad2a2aa8ce9554cc1b58919931267434254cb3aaa6755953c6745eaee1c65445d84933a2c44e8a535a2cacc97517262434b221022a2cc912155594588aca6658c768acaea5ec9e9521595cc658f327a2245c94f15a5454504e9da306c59331122acd78610fa1dabb8a70a72b4156baa9ea4a5e1ae1f62a432c5d8cf1022c8890c252499a5e24cc49aa16b0bb9371e6b9a5e4ac3cc3597f32d593267242d632c95932cc8609c629e305751755b42654307d8a1564998613542c46a9120f36646930a0b63ac3ad2f0659d633d6b0ab106998cea8a19a284c733e2446a8ef12f3ed4919129231ca296d3024acb90bd0912c44bcc11b6294308c29321423acfb2ca3b4664ba97218a2f4f716d3553914946d350c09722b43cc8db524bc7649c81bb326044793f5d4665950a96244e45e8a502b42515e31c7ba722f4590c72a42a4c0b5a112ba856962335850b91396a48d96623625eaca7a0b5b3a449aa2d612f2b259d751d6182c2a8e196958639ae2ec50c6d92f2b45d595122354182c6a3616227c2bceb3cc3cc6a9752cc2cc4ea66a48448ed51541)
(k 8 24 0x1de5c8db25ec693d06e7245799912b50ca78a125e4d49111e1e6c28ef172314b38db2ea574b5a9231a2e49e9612644d44ca6e2c22c236b621622844dc978ed27a0942ca9e98a3bc4f4d51b61ee5684d4a10b22e87ba9231a58922342528489322ca5c8c14e40cf505472fe2bc3dd351b659c9b8ef1724ecd706b98233c5089215e1062bc59a7a1dabf87b9c60b34f4a1a960ed0c35053d14a478ce95615eb393b061a72525370cf0f749c9ba6a28e49d5f0af3ec26ea78529f64d4a09713125dd2f04c99e4dca494f27a22c408fb3bca30958d727a4bca30489622f429e6a9760a333ced3dc294ef0652bca9))))))))))
(br 125
(br 142
(br 137
(k 9 32 0x29e2624e50f1a62425996f2ca252ad88792127a59c768ab13e32c4997654435c8794f2ca5455709b90f2ae535212f259c6a92525a5445993913e56cb28995c44dd4714f4cc858a796ea986713628c3b89095627cb08b924a304bc9392fa1fc494b30b935c2e8ed21651c4c8cd1a67b8354b71768f8a38698a59a51614dc7f139124b713628e5a89105489110e1dd1f2cc2dd2d10224c2dc6a833a5a5d8bd0f729e4e42d87329642c9d8570d516e43aae27216e609e64843dc5c44a8bb16a3cc2dc594e49099a17627c699ae13e2cc27d2d31e21c9b95f2ae484eb13930c55c970b750d170355533dca7a4611f2dc989792d234c948a312e51c8d90f27a544999230fe97827865859cc14a45e8b90c13b451c6592610a33a1e1623b88790e0c132cc29652ae5bc438fe0aa398498a92ca2d4338ed055224c29ae04daf687b0e16258d390b385b43c41893156594ab8b32a65bc5e98712221c6687347c4cd212ea4b42768f85ba6e484a69632de21ca39a612554427c2289532661c3b9634e4bd9312824f4439211ae48ca192d22c25c90a2e42cdb0bb11224c5e4b7312124428812d2554348592522e4c29211522a25e85c8a91125e45d9212727b8598a31222e4218a91ec2445a8ce1763dc8b0a925230c448bb4b42f45aa360b71163ac5a8a3216284b487f334990751861fc4b8eb1b63357506911221c8592f1622a44f8ab2ea36c950ba8b528c5552d04997220c3b8b521425d3b0bb30c5d4a10852244a92935c28c9c87d0ee2b43489c9622cc3991f04108724c9e9692f23ac2285b0d22cc3989b2a44c82a5610b14e4b50fe42c488c3354ef)
(br 133
(k 8 23 0x15a4b422ca70db3043049f05d9de36c890599727b98250c43856b0230c9392d27617a4287f2fa63c8b8a74a42b4608f72a42b4608ab0c129c969a91ee1643b8b33342ae51cef1824c8304f71524a4539a60619b62ae608bd1762c453a1e2645994332c32d1f0bb33c2ec3bcc31ee1468783f9a632c8f8cf0c30922f4598bb5442c9310c3166bc8938a925691855c599331564b45e9de49843a526a8878a2a2e4ec5e96d2c2504499431174c49e887a3e27a9b94f11f4acf3)
(br 135
(k 9 24 0x928b494716133cb1897b324c4a90cb4e42a48108930c4bc9c91f16222cd509313e5c824ccf3dc2a494943093534534a1b0a5445c98926228cbd04d52f1ee244bd1462d2448991821352f48b08758cc49796444e46a8cb19e1642f56d2a2286c889aa8a1aa5a4b18f72a27541285515a51442957554988c12f24a8aa99a0ed2dc5e89c91b4a42ecb911b30c6688d981252514cf13930a55424ccd1e630c5d95e15e1162f54512a28a679962729aa4208955452caa9522545894724e4d49b9910af19ecc854a421126684f986142718bd18d18d664a28b12e42423a8268815944a9a919a9885d8609da33c4ed4711646c555210bb4c5690a1a4253ca294710e2e6d295717612ab28ab8f31864ed8f0af0c69ba72079aca5b8609395ccc797d0ba272459471022aa5e89326294a2e12a658cf186244aa84299a0ea608af024c488522cabcaaa4a9122c21884908a2f45e4799894842453526216e26c2b4851422bc6b84d9061cc2dca30ed3cc4984ecf31464849996332c4d45e5252c42dcb50932f4a929a15a494a985eaaa514c89810f74844294d2a21a45913109a494109a92765a45a54509990a1f45488929a2c5550c35e43dd2119733cb90cb05a94228c4989510e1dc5ed37122319570ad54c5c93b23e53d390509862f45b8a928a51c5cc670e353ca896313922c67857a3e112608aa8d719e1ec548cb4c4544a295511f2a4618619422044ccd71451622845687b23e33ccb494494a59732664e4a785b8ba4c49d9460b73049d8a915e1f4588a11462d4439213cd2936c58c6b8588c30c328c35cbb17aa882dd4719c4e46da662529091f08f9312bccd09290a244588a32aa2e42dcbb16a2a44c8d73dc4e48b09713b2ae2f4554a92624e49a89926e7b94723e1fc538eb12260cb38b512930cd512519a2fa7b93526e4a42f53346cef)
(br 139
(br 148
(k 7 26 0x296c8a5e322a189bad26b4549d91123042b47997d2bed48a1b6a174d29952a648410232242a5e6245ed430b51743225696210a54840982aa8978ceb1e50cd79952a6174d99a11da5f495a362966a8a1ada142142b4a8e0aaa962d4c68812fa644a1b32614ad9a53022c452d631423dca3a4a25e1e65d8508a91266994316a33c619211432f411565182a285d8cf1861b6608b11aa302968b32da2f4d4a8228a142b28b535a2146a8c12429c931)
(br 156
(k 8 21 0x50cb71662e48f98f0b21746192118f2ca50d7d0f70771d53515f3cc25450926184768b08a11622c2c68b9091514769650c13344d03d99e35461ada10e2849a89aa4a4dcb08c16a412a4845c8cd1b624c509532ae1b9692da51cb2a6219e38c7b92126a1dca094507725e505b506d8ea2d54f0b57642e45989514e2458d12d3b428492971352504979622caa184185b93e35c6187b8f62cca18ed14f4bd3b121286498584a596d4eca19376b4630ad29e13e22cb72da4dc9691f0b73cc1a4d512614266943262484bb)
(k 9 34 0xaa92d23e24a1ee33c698d52762f4488eb0d314e938b5166b08678b3286c08578bd25a8d82a6608cf2da57c2c9a930253ca3b324b4a193b12a49c225353b45b51f2a45ecbb11b2aab181527b86a90e36c619122f4668950ea5554114224a5559108517625c8d84d0fe114598664631769295508515e5a9a52c65c85d8c117a334618b30ea18557155172634cc9431ee4b52128a304c118c584370fa224a907f3547586a9662c2489570b7284618969452ec112276b08c3286a591b1da4ac229992ae4b581035541224a2b3a5d4b68b08ed1d656d550d52ca47ccc9d51ee182229ad0aa6a4d896d34a5d4618b32b43b4b51812ca354229ad0ea2249919a36a14b514a92ca674b692d0ed15756d555c418cb08896143025159d16a684a396530a33c768b32da25ed492a0b2a8a4b4928ed2da584d28452b6b8b2212727647caa9652dcc18f70b74bc174af1863045a9a90ed1a4d2975322334490bb2825e827655c49a8a5549287f1666156111b664978ed16a5c8768bb1522f45a96d4858906d02dcd323e5944c95716ad485b9760c6678bd095304968d52a45c9911425887b83aa425b44b48d881594ba8951da6a466a6216151cba897a361ec9d93124210a5fc5fd413b2296b0897a8a6788d94b2ca568b295726446ca0945276584e315723628a97a4e28a5bc909e626a4ec26a4496152ca29811764842e5313b452c698f326a5b49896347d69)))
(k 9 33 0xb483f96e3b4a918c488ab3324b44597f2be24cab89789ead22692716a3346182695e0d21b83192f4e4494b90e320427a679662f5350969992729a8bd1362b4428a31aa3046b854912166b384aaf238c5c9893dc5cc5ea9e27a0872244db52152cc8812ce28c6696f05e8a14d4225a94bc4b85e95e2e42d21fca922cc49791664e4bb05792f0fe2ccab08516a678f313230c4d4b912f2ae3dced12725e318a38cf4b41565490219e2144ab320cf54c2554719a59cb78c31e657c1792615e5ea5604ccb72ec69aa630c659250af35c2a4cf2f224a599274a40dc598969da17533c6199619e9a8678ab9629e89aa6619ed695f1390cb18d2f1c60cf4b4f705c9ee5e81b92615a4e4498d31866b49a8b30d2334c48b90f72f43cd2f1525783196a1ae4e4bb022c8533c4d0f725e35ccaa52908b98334f7162284b725e2ac3555725210210a4997a272578498bd2c21942288524a2bc3595216235422d693126a4cc92925a2a4890932d412e3197216e2f4bb0fe1621565d8459aa60c4a85d96a2e42dd2310e214d70b992e4e43387f25219aab83b8a12a44587316616648848a5a16e5c89a97632e2ecb533cef)))))
(br 148
(br 131
(br 94
(k 9 25 0x1c63a8fa65887936186478e294e3554909e9591242e8393042145a82494e088484aaa92348478cb20c2143ac5194e27e618438ce1464d8821465285251f2ac29c978c114a47d2b0972b40ce5387190e548b181c8ed4bc6284b26a294498a49464849f2923e92b10648c9e8a71551242e8d52ca2b45588d12e1b4548a4a6a588978ab2462b4f7041a922c42089b0962949f81495a3526592b34c1045750f1a64d49e88324e46c5a8ad2dc21c6192f2564fc51cab13e29ce28b70b72927b84b95a38a54829ca93542b42b4a934c25c6c4856a4590cb1a627e9e8b108746c46cb50f727c21c47d3d3ac2b441a4e1a6958a2a5e236524a30a74cc5349a9891aa3dc978cb43c53425cad16a45c5358925e28db51856a41aa878ad11b3ac6592b18625e6988f674a11890610a3106aa8c514e5647690a0ba588aa9520ba568d32ca0ea9e8429652349a8a52bc5248b93b25e13e759230d34cc34d1f030a427b83488d2bc08510290aaa1745a859276624c28d52b24f4750ad0ad4f51b1334d434c548850d21d53f0ab27e42c588f713e4cc53a562a6186bd857a5e1aa628a912f32c45861abe1629d8578ba2c65b8719460ad5ecf743d91)
(k 9 29 0x5389b0852d44484914a14e46c51ceb45c2d4ad1211862424e9a610a3144bb5a2369282425b98a2b45d02ea429a86594618a525590c51492753d0b73dc9d819e95ace4f4698cb0b734cc489321e46c9f93921621c758ab47c4d8e316a0d72dc228a724626c3488f11a2b4af14d33c29c67955214535490b115a24eaf92332d21121058a426290b2ca23ca48d328c18a58939196214468428b2ac86792b15a594518e327e35cf70cf0538d716e3496a6a81263552b26a3143988324e4fcb509e2ac5395916223c568f314625c758e319634ca122c17427a6991710a48c9d88f1562dc6b91632c7b97930451c16265956164878ad0a498220c4e89b1aa22c479e61621acae9261aa2ac879ee1a6aa8a304ba8a9087b90a28a8b8538f621c2f29096e1462b2174929552dca48a70ce3cc3ea6a11b21c7b93d28426a5b81f8b732c4987b10e34caf0af2425742bcd72942c435cb723e214498eb2d435c6a8d34ac4cc9e89aa1e15e43c9596216aa289296e45c32c42a426795213f1962a4b1ace35c2c4971731e635d9f0cb4cc85858a4e19e30c57a5616233c4bab218a2c4e313f45c564eb16730432c5cc5cced15912e51c769969f861a5613f25cd723e18a494af1592c45285799e14730ce31a145d2f04cccb23e49c9c8f34d4628e30eb30c33887aba61cb18c125e25e8bb0624a2bc43c57a5625c718524af94743c458832825546b95242c4793f24e47c538ad1827b8628658929869a9272c6196548f71c642ca30658af18a35d351525a41d442ab221eaf85910210651844986514ae8c12824bcb196e1863cc479450ea554658a314e2acce88d089314548b115a18a534c08eb2665147b96e28ac495d05695e524490af2943151f081152ac8204894d4165394849f))
(br 135
(br 121
(k 8 25 0x2a4554a2a422bc5b9350e32d45285398a11e3681c69794d1862dc813042a45b9212c413c8b9aa28c0d64084846b2dc5085b96a292768549172ec4849315e16a588a513f2966285a92114a2a5350b753c6a830d7315e47c6a8a929e294538b121c4bc5491f12648421caf14e2c4e30d52425193e2aa8996e5243393f2e625c3ea6e6149f8671162a40e49732c9d8609552bc5089322e26e4d8c28b53527686086092eb689c8a923cae88b8ca96e23d450a94d44dd250b751c5285794621cdb)
(br 141
(k 7 23 0xf72d452caf16220c759832ce2b49086a9ae51c478989352425b8c50a930435c2744485a94210a6284996e2c4cf2ce60c33c6a976292a385b9d618a2bce31824585b9351212c4cb13528c147574a94bc24c5b9352924bc2dceb18a4c4518438b725ea388b91e58c21c579c61626597a15a135484bc8b71822b48128e4c45751724a618214931252625b8530e618a9992114616e609de1333bca398514754c9c9211ae30d13)
(br 151
(k 8 23 0xf645c204bb1421526785d9aa2dc33d2118a2926185752132c898b9a8e53461a6e4acaa8b118a51c5785326244cad8572164cc398518b998223c398870c14ac4dc399ee11e8984695e5d8898f616e44ceb0a705211e2e94729a10e578c538c204cb2f41cc256514ed196256ac986674b28d50bb29454d8f0c360c45cb71450cb525331495544aca308f15e2f4e327628a2dc28cbb196304938e33145145e8aaa6654c759ab146575472264f85684297a15e4487d1424ec5345e93f182b28a485a93f2855d1312262f4cb0ed5145544e8b71962c4ae8448aa285a90af4ac2f4e30519331c6608b73dc1d4ca8550a12d4a28f707b2bcd7075057226aa86528a4785b8519ee2bca513333c32ca48c114a63cb28af494db)
(k 9 32 0x5895d16a30a554ad0a115a4f8459962ce9f857a2e17927d650af1ae6d8ae92b242518972dcf72f4399632164fc9589f1c61fc2dcdb036cb5162224ad1d625caa9861424e85e8b722c36c5b94616e16e4c49593f1d627c3e8c311e42cbd13a2248506517a628cf030cbd2b2294628d719e225730b717330c679426ac4c5653542143e89f0a26146297911a224214a113ace8478bb0b724c958d21b60a11644495a5785b8c322633c628a32aa15a57a42524242614a3af62844dd6728a574468c52923ac2053f0932425e8909761b6518629551125885b897354cb0ae8a78db28465b0a6b42d5992aa674b29214e54d05917a2bc3488919e31444c9986d26e145644bd2dc36d550614ec8f9493b424c57d4909d36c274810cb1762748919e2aa6194509d314554a52ba1425a827d4f292b38a4ada1869b82c851942614678a712630cb2a7229e8f86594f4c436d2b075ca15344f84114e1645185d0da1949888935471a6a0bc90a3bc1a5490fa0d227cb5165144518349622922088d0b51254d0c6a92768cc8b72243a8958ef3142f4d528a45cd486d3045486187b0af23e5b8530c519c478c129226651cad94623e614a490a16715a14c478b70aa4390215216e2925385b99e38cb51de18a4acb29491c6518459622926084d45b98610a678a9182578548d50b73bd1f52c51c20c4d8b11762bccf0e622c998d51de47c718d73dc2c4c194b0b12dc2a47b18a2b46185d32c54c618d7136555130d70b719e508830fa15e5499d1af524478a30a29122c4cb0cf47c204b395f18654c579650da47cc10a90fa6245294719647c678c34c42bc6bcc14ac33ca48af0b132c2d4c311720c1eca30c338c4fd7323e0caa3861ace2c659c32d4726638cc991f60c2152b60430c608b523e4c51336d25))))
(br 133
(k 8 29 0x2b4f70c12925d8a334c5e8bd2eca310a4fc3bcdb0a35fc89899ace4ad2f0f71fc1525d90e1761763bc478c12f44292b26652d4302f52f554b10a69ee558778c12cc3042ed2f2d4718a189f1766184f98a2b227ccf0cd95525e33cc78a53dc2f4a692f31e958569de30cd509726e1fc9e8ef15621caa8e347c2865d9331a665890869a5e4fd27093893aaa2d4628bb1a656ca19594bc4f51f11f30428d5d12f4cca9897a5625647d3f0ef2aa49d7f26e10234cb297f13e22c548b116a2843d8932b22145584acbd36c599ee1ee4bc549aa33ca70b796916a97856a9625e9f8b2a4e2cc6296d1552861ee4bc8f88b2ecdb8a1166315450c320c1fc8fa5613e6785d9aa8b82f423d1750c6194919e1426a86925a1526589f0119ee6092731e4ec8fac61822c45085148989b2149689798248451902182285652ba294564d5040a4e45cad0a717622e4b9262564bd3d0ba534f3)
(br 137
(k 9 28 0x1ee5e95d23619c448b31062a68f88f2dc9187f0bb3144f89b9ae3cc6192707989f2ceaa8850918c52dc509375348f96532c54c8f98215d2f44f91f3540ad18a5e48b0b290a72236535470ad0b72ca969732ce46c6188f0ad34cb794726649d2f24a1735549e834aba1aea68ae94224e35d2d1e61a68f860a7226649c3f91f4842149693929414232cb74945a88f97a27225e8f91e2422ce4b9472ba494398d358c4995336c25a176554b74bcb787f2d258ca596d1654944984b52f2844bd3726224aa38508b18589a64f84f96a13e4384f95a23c6d8c14e424c5d92725a6b81653925a9082d25bacaa18929470d34e45d92d3dc594a19632ba3cc5d91f1824949745c534a0856a362f2a388dada4c42b53d2aa47c3149995149446c46ca6ae66b8db1993561fc9298614f5349293d50c18a5d8499469c8989791394f44e8a31aa2147596918a5f4b68892ba49ca193329a6085b897a662e67592711625e3145d943166518a698212f35d1b0c51429ca5a15653cb693d312294968932fe50ca88db1665a46292f17a1cc458c34ecef)
(br 157
(k 0 0 0x0)
(br 141
(k 9 32 0xba6288524a49c45cb996524a5a850a6a1269e8929652b42b52b23e28c2dc45cbb3dc4848f94a3926084ac7d2d447a9220c4489b2461ecce9811e64b4568af0499aa23c5097615e484c51c619e5b9650cf32c4849a93d24a3cca38f715a8f86b9823ac9383f8cf25615e6b8bb16959c4e8ad0b735448462a5a1262d4959213dc6087b9c616e75a2e28e3dca322c4d4968c115a1766a8f314a10e5787b10a38c4b89323e3ac51c558979aa658928a107f32c32d3307d2d44ac850854845787b33c58c45cd72425e44d5691354f4a38cb2dca915316252c28e15d594ad2dd2f2be114bf8478998429c628d4f2867b85a4b28ab634658a326630c96ac61762dd1f0ad4842b4af0af08f2ec2a68f9331465b90629e23c3dcae96e2944bcaf14220d4d16349c6753505897f2ed3f15326a4fcaf8c328e314b39174acbd06189711e2dd1711f19c5b49295b4e4484cf0b14ac2dc57a7a18a2bcf306295e938eb266256304f70af28cb31250a12b445c5d98a3542eccf0d54e44ad351392b6274758c148c24a5d84e93917a6a85898a2ee4193126a5b85d8af1464b42ed210cf1824b4508d24bc99825e1b851ab6508a924224a4d4a99672bc9896e12f5749e8810894d56935cef)
(k 9 28 0x6997aa28d753c2f4a592123c554ef13a2bc52ca295b3562745a96318a51c852e62e69385cc5488128a2ed552242f53105d604a4852c5d9aa9a86a99e26a9f8428ad28a354614b494215e16e509692da594968934d418656a429c85095519e2749f8af27215aa28bb2b635c9ca86114d289d31e654c2aca0a4594891626a4a49672424b5890a297a2dc9a9da17317622ca1256554908f7126ae82054513f524e498314952c4dd67149564628a19aa63c8f9a91624b4ae98224236c33a509a9282634514bd2b4a486d982262768af25a2ca2ca14a56a8a52591145564594c51451692b4594aca5a428a29592e62c45787518a294428ad17428abf8d718d4b4d51691aa958369214e42dc2f48116218cad87312d35ca184f88130c7692b1892ec2a4430432d42f5590e30e32dc428579ae3bc5d0b72621d6d482da8a4b4c112b29e15aa28af26249c6b9b616e50cc515d4e427c2dcbb1361ccd55552f16509b123354594b71864d4b511f6341fd4111f1b613e5898216a3dc970cf8fe2d85897623e284a397f26a574504b75ec47c5698911f5fcbe9430ca30a305491c6292958a4b3a0b752d5314911eae95b5142d4a487f256578529651b697854c9b0b55cc9a95b2f65048f8d8aca2bd3114727e758a596512f5bc47d6314959c524db26a292588f7262575551552ca15558cc695d6a4cf8f728a9ca4a13e2c4969ad15a5ecb489732216215a2a4d32dc7183552d2eca285a8bb1529785b814962ac8554ae962524524b52d24c4a29821821744b8e316e28a699020d72dc2dcd30a1564718d615d204be93f15e51c9a8608a12726b49aab22c4c31251aa2c4b30a51432b4c485b92f47ca48c310a2cc5aa421a62cc3049b3024b44187d1ae274528a10449422b49b8e312e1ac5989b2dc2843fa3e08334c8708f9a65388f36cf3)))))))
(br 144
(br 131
(k 9 32 0xb519e47c8592f2821444288d162d4817a48c752c442c918751a442a922722c8524658f325e4cca691f162644692166682f5490ba4e4390b127c2dc5a8c30726643689f17a1d434d3928a234ec991312214930c3196104ad07191f2dc3687722e5749e8b531248c9d0595e412517a9e8668bd1a54910b5e45b8ad3524082d4691629a853ca086d24e57c9193d2ba514b71965344695713e4fc49935314124a50cd29a038d751d61fc698833921942c9851d42686d0fa32c4919e3344694d10a5144aa921049a8a5272ac88783693ea0af242cb696924608a9a9590221a40d485322216a49452ba1ee33d3d08210a554ac88d0fa2549a9a91644185b85b9ae6986a4b13cc1029289a4ac25e6b9252d44d49e97a10f5e4d48951ae2d45b95a2f22c42f4a50d2255890ad19e1964293a548b98cf19a1b4ae9452be1e68f949216234ab92f13e30c19a8f95d45c2149d0a992f5549e94d09a204328cf5a42b42e8b121655c9195d1566649f94927a2946792a0f321e27cb709a214ab9692924f4ae90b10248c34cd72a430c26933102534679370813429782a45d21427a4aa46658504499175549f99d1966642054d23e2948592331405d495811461d4e489533a274668c51863cc3494d09a6653522423c4d89708b24c5b89aa1e2b4558499ae04d33c225351d638c798ad27e23c5489d162578b991f16e4f84ac9195e47c3a89721e4fc9289f2ba2943698a24aab8499860f34d4a68c516e18a428ad28a2a4bd09326a1e6a68730c64cc4b85911242cab94916a2b4428d71861b45492528cb9)
(br 133
(k 8 26 0x3bc918a190f0b91767b946186ba87b8f61de6688324e186c49de2d44b98f30249c2c8f717a19a5749e8f75e4214a90db25a1fc3b89530a2d4408ed2825e42cb325684e8bb3143144bcf724e55862847a5e718b314907b4b4d310f1de186518548b914624cbd27c28c7ba763120ad2f42b4c32b211e5ca5e334628b345c2eccf0bb47c56419443c852a4274cf27a53429ccd14610c968d310f2ec2ec87a3e65869851495a4e53829cbd45c4289d1462d47184e856a2e6182f4ad2ec5d4698ba17a23eaa8b5146274a59432564ccab93b18532d6d0d315aae85385e9a69693d29a1c60932f476a7e2544fccb14616a4e98514a87834c89334f3)
(br 135
(k 9 23 0x16313b0589525642c53918a5a53547c55d1711e24a45c8511730a4aca79436342768f91b18a32caeaf228c4e83cd3b2b49794d11709d16e4fc539274bc554b897d29a4e5250f324c494798bd2925f4b10928f346c4e963574224cf0b9976ac8524c54ec5cd450ab9e652465939126c28514f317a5685da3e22e47d4f56c1b6bc9592ba54ca68932c656c9b9b62b4408bd1522e453897ab615e5d8b695b4fcf309799a2aa5e945186c682745eb0626c9c89f9768b84e9575bc2249c89f1764d45c94613528636cf322c3cca48bd46c4bc26c5ca366785ea3e10228cc538c28c28cb116e2766289f2722b29a9250979465d8ad0a310e4d4d713524c5247b12f27667897a3615e2ba498832a65cca785d9c61c66d89d08331456a2e7b8618a2a764bcd49990694e445c97867a4a2749da9261415e4498a24ab88c28b6a92b48929394d4332448cf0c5524a28c29252945249d1022d42c8bb2722f54d0a290a5349c859564ed)
(br 137
(k 8 25 0x2ae13f5046987b57ca68f735c4ed4f0fe15a2762ec7ba8221cef0b90f72dc7695517624c5e94f27c20460cef30c4fc9d8b71575344ecef36c3dc77a7227a3b43d9630873dc35d1b25a2f42f49293e26ca7aa62be30c9d89f14150c9c8f74dc1a64dc618811de5b93b56410ec487719a25c2b53b5042a65daf255c40a4a664b18afaaa36c2d5391415a4988a0ada1de56d2d2b28f88d88b11e5b44f98714658cb793129650c35d3f11f17635d372d2574554baa7a4e42dcabab614aa68b93cc32c4f4a6a8210a6d89f2de564224ed19927236c768d313e8f847cb73065cc528af9a6334aa8b51863145c96f266928ef2b62f47ba4e1de176314f717a1529f9372de49c658549da17679a4616e2d44e9991722d2624b695a19a2ec47cb9494768a09375743b5431552144eca19573dc2e5591592ea6288f8c50b22d45c93b4e517)
(br 141
(k 9 27 0x4f4a68f748c9b93f2fe57cd991f25e33c4f4254b135c2c57d13a4ac4ac8b926a4840a4a0813144ab320918b22dc4ea9a5d8a4a625e4528ad1250a513a5742952522c468590da1166285290219d53476ad22b42a68f8931d658ca19672ae35ca793326e5a4a492f5e4314a6840a4a9e817692a82574a492d0d748c56d8922e16e6785b8cd2b4959de1623cc2dc6595a57c5291725e624952242145a95d1da1a4234b30fa0d24a8cd05ab1e5cc93049294315490bea92534b114147d390b69390822eca993d25ad494d3026c4ce925072664989910b29a8578892ba4f422c8b96e3ac718a31662c449433d1716a54c5697657c8f89311a1ec2b4d311f3cc2949e97a1ae12a9199619e958c89492625e4958ba95a97827a27e294bb6049689317a3b4504f313ad48eb2da2be5183e88a1da34841181644979772621ed3504596e2ec5a8bd12d1da3dca491f4944986995a2146590654848c368c318a428751c66b415e6b9162cc5e8831764e4294ad0871393dc93091a9a5a85798f1522945eb423cc214d096d45c45c96a4a27224d1f0af0a958c778cf0af35c28cbb4d4b9)
(k 9 27 0x2e430c8f19a2f45485a8b920c2bcd7054a4a5d8928f723e2545e89f126588ba93a3143145e8929767689c8cd15e27c5a85c976102618d495235c5e95a2ba0bb294a488517a624a08b915536d2f30a654679355a425c2c89f176ac8ba8a90ae9a61c647d6918ace9c9093624574ed0622f41c82e8d225e42827c568852a52d11f19e112c0a825d9d93224d4368850d3554408d70891a4308ed18a0e4aba4a2aa4b5991253025f44989290a23e9a95d25e724b497219f224ce86119e26cc28cd16a2f434a8a2ba26a1d5a931251476a620c22c4428cf16a1942146d0b92941d5351315140a4c50a53b44c4950729c84953925a6a41898117627c768811121da33c7b95b1c60e44b85d10222469044a4a548b210a0ea408528b12e4baab25b8c495912a29c9c8a50b72a45a87b08b2e4428528a91725686188d1731124b8a515227c538b956c0525898d15a234a28a917229ca493736c1763b856972524bd0d30d25d49d0308b125c4e8b91264b41ccbd13e2dc23cdb38c2dc36d3f26c17a2e844a4a4e44c485176614718ad3b46042a52d35cf3))))))
(br 146
(br 131
(k 8 25 0xa719e3b49d8579e63ac4bc9d8eb0588c62bc525550cf4e4574c51d60c635cb94d4574a4b12196408678d518a529790ed0c51ac1cc359ae1e65882bcf32a63f8618ae196998810c31da538a50c33ac32d1f0c338c2acf74fc35c1acc31c64793e28e918b093533c4297254c4793f0721346a95d12332caa865af22b43dc7191f1da6089a9462f2588608a999ec689a96a2a610e9fa7a06596254cd715e07b22c7b89191e43ca98af33c4d465902302768a30cf35a28c1da67b025c848cd7304304eb11f3cc304c08b517228c7995527e718a38cf34d490a1133724588ed23e5b9520c5296438d52923043152f14e47c47cd308b0a125e5791b2ae678699c63124e446c1eccf27e52c76a92272d297726e5889a9491623144d4f308b33cc492316e0855949914728a568a2912644cd0a720517)
(br 135
(k 9 28 0x318c30b136ccb13e608e310e13e5d8cf0cf30c668c528aa48a486da62514678bb2e2264f70548db32d5d0429b62e8718bc9475cc89983186ab81869fa8e1623dcdb1312b42ecad98330e63c518f7226315610c319ca104fa7e36cc7aa614230c588870d21424f9721b65dd2b0db17955c988cb6842c46796e0e34fc52d492ce5ec959832b6544759432a65782a4af2ae15ecc94a14b12f32ca991f05b9966d8eb14616e6b8978349426a8b92a46c5270cb4c427d5106d9622a46b8c319a31432cbb5242bc669c61b633c54a5617236c6651f14338c538a907d2c4669329a836c56945284c2828d3519936cb931215e4d4a90549b6ab84fb5218928a4fc45ac251c2c8c318a428549354ac186608f714635c49c9994736c51c8b0af33c628c6a56312a28a39571426b5530a14d54909f10a534459790ba51c6d8a515a264810af1994d42bd3f1826a495ae219e44c9a8c547ced09f186354ef0a31d62be958f719a4fc4ccef07b54cbc93719e44c989454e42ec6195f2a629a9b88b24e29c5b9831462924bca88a34d48f8b122633432cc193336c0b12a45b8a72a2658e3172314618cd51c4d5393ccc0a86286318a3a962ec978b1a7e554a98678e651427e57972302d48a5b761ee9c8b19e615b2bca3b4a15e4e59d16534a988c6843a72ab854c731e6674aa8c515320ca2843aae2ca988ee0978f318a2e4a10e6cc9394dc2aa5792f16e60ca38b09062964fc4daae3cd8f03995733c5d83b9aa102668579821ee628a38cf4c45b0cf08951c958ad2366a4ab8c11725bcc30cf11e7187698d27238cc88a3a6230c4485915751462955102428314c30db33c538d7071982768c695e2ca9a85a94b25e2e4304b10c13b423cdb15e4d430cf30bc5d830cc11e631a5789f1761da51c8f0f34d436d2b11458c538609da51c5d8c519e0c8618a715e2fa50c4f97628e36c8f19e2d8214c31e62c47687b15235c8752517)
(br 137
(k 9 27 0x588658db12d1964f8659714bd3f13628c7584f9a61969c86d87b93e6645c88524628c4d88b1023b45592d3046686d9862244b46b97631436c1569fa8e1ec7986592e2ec9795327a48d1f15327659859ca8a3e32c969732e24bc5ecd327aa09431995344b53b1e62d4b192328e54cdb0a95746b8bb18a3dcb70891325544282ed3f3dc51c5b8f747c2247b8c10f62dcb9aba4bca187b8a3a3e54ca18f318635d4b19925a9386b88f9822e44d88516e50ca59da0971b45aa760d21dd570f71760bb4b58d3423b4aba6216e16a4580ccf72ec3dcb313f48c7985d9d630c2c4db1ae9c844859a7262a2e1760c12dc5a8b310229497a3e23e349810c14b4c488f9413342c46a932176508558a125a45cd70b72144fd230974ec0c155c4c97b2e62945689b1162849683699a28cb71ae24427c5896a19a4b4bb3dc0ce4e4759992dc5189b1769982ad2727e1524b8d725a6d85444291755c33975102664a592725a24e509862726644bca10d22cc5292d314ef)
(br 139
(br 156
(k 8 27 0x35c3bac61b4ab92b1a4d6891072306cf8991722deb398d1de13634c584cf52c4ecb30678b72962cc568c11a62ecb147c2c2489573b43f89d91f51459cbf9b33525bc4793b1de27c8f9d61a62ece30c30d359cc28b31c63bd270c51475945882c93533c4d53b0cf2bc264a506d15a3145289b2dccd14718b52c6087323e67c57869a8a15eab8c2a4e27e719b61da11a5c8a13aa6b4429a10fa5844f8a515a57436a621713064d4a095523e5bcaeaae67cd086daca27cc68b190a0a5314428ed23e615450599de36c718871fc292a29161b6595270910ed514d31274b43344f8d34ec554154778b295a5cd5713e4c43f9272bcf7)
(br 102
(k 6 21 0x488588892145d89715e26cef0bb1dc958db0a391a7984298a2045c45898215eb28488f6a48990992dcd08a50f34d4504ad)
(br 164
(k 8 25 0x2b648c9a8798ab9825f491860a8e2d9671722d430c46c9f94717549caa8d71364aca58f31da58858ace1369787186b2058f058b1a2d452d851ae5849589b1a628e7193f1473cc9198d182b98ef112214338d72c26144d8d35d451d670b13b43b591102b18478d51da27c958f32de634b312f51428a6187f1ae1c631a4296a2cc9591f0d73ccdb0631430a958c1a46313e284b291f25a5d85a91614e7187795e13623c8f88b14e284db0b11b633c308b51222849a867102598b188f2e62ccb08ed1c62bc6d8ba14755c6d8608fe5145088a1da13e608a29b65c86a94534c1432ecc11c633cc50598bb2c423cb51828d85089f16a314458beb4a51caa8a70cf3bc718d30b6428b88b308a554635631da29c918db18238c4d4d31ecf70719022ec599d612b3143b462a8e38c18a429ee2c44785897647c51c2fa5d9473dc8f8b335487)
(k 9 29 0x25a1270945786d9da1dc0951f0d321c5d95268414b634aa9bd25a5488d2462ec978b21b6c28349851d46146113f14b58c36c2c2b2a9650d8117638c52c6da3e2c26048faaa4bc11f504db5dc3b495b220e3296b099125a93b3223e55c4fd3b0f62ec8d96729635450a6a1631661276356126a25a5d8da5d4c08b09a91fc224569221652845796a25611a5956355c2cc114b916a244569752c64d4c88bb614122cc8b30a918d112cc92f584c2848a4ee48604a908fa82cc86176436c69aaa14247cd53dc4089a89ab324b55d28a17228410a27eb285b8bb1ee579412ba51411476a5a09a9dac20c6092469121723ac5a8f60a12d4d52a40fab08d526417222b0a2058912326a51ca123e67c2d9a515e304599ee23e439a90b56041821825aa7e5dcdb0a0a5a2d58d0a94ec2847f0d33ac25eb2aae1523554515368419e4897b1d61eeab9453b41145dd9926e2464396318250cab89aa36b3ae215d3dcb392f0b2628282549123b416e234a90b72ec43854966295610a911238cab88328e6d84bca935c10e449aa28a4ecca8129425f46a9711a4188678b215240897a6a112618b50721843a9a118a2e84486782ed5715e674c49bd0af46ca59950af246c6b52644504609575d455d5d0895dc2452d2a452c8d92d3625c857a4e284b10c687b90a4ec8f8b934a5485c91f664ae8c4a5a1b6ab91b28a68531))))
(k 8 27 0x24627e5d8e31a657c609332962d43d8a48448e351c9aa921ec4797924654cb7a7a2e2ae8a49414fc7694b33c5049a94b2461ed770c899e3b52b1d65493124e18a798c30870b147c5795f2962e4798a12625b823ca924625c9b9352fe2bca319a0918bb52435c48ccf51c4c85d8a34d45688f8cf2d44d47b123304b38ed2a4a68e316e7b83dc132b1a6a4ac34ced33c0b2524910ce59c668a32bc33cb91d63aaa993109a99e9c89a84b4f748c579672a65d88315a19a2c44d4bb0fe23c7694b2ce20c568f747c4b927075a6a5b8a49352a63545d8b119a7996616e15e4e43f8911aa27e628ad48c2b5572563021625b9ae18a48d5307310a2cc9c86915f48ccf0b31393146789115222448d5f0f72b460d5325655ca10cf4b426c33cb31812dc4b9531d64c4969574cc1664888f1822dc56a3e14a2ae28cb72ecef)))))
(br 131
(k 0 0 0x0)
(br 152
(br 133
(k 9 28 0x4a93d09797ab28595693543049d9551ee4ac87aba2462492d14625e5d8db0d64ac4aca7304418771662546784b8b296a3089793604930c598bd12a1d49694222e4ad430850e44ac4d92f3544e83050f1da51cb195525a3dc3552b12d2aaba85d12a1c634cf31a5490959aa19a4290f2ea555ad08786a9514ad490c13b496b321b61e6a4af21a64b45996513e5e48989724e33c5243ba5e2269d88797a3cd4d079a3e14e9e90f32c2849d8ed58456852834cc15941ee5d9aa5249d8ab1c62d4584b323e13e47ccb0d533c28cb2a1e07d5843dcbb16aaa8878bcb0e14e5197519644c918bca3e10c7792b18712b34d8d0d368443c938d32767b88793a52c514b290f30449d3d4bc32c594bd28a4b4608a322652c514e31562ccf32a42b452c878db4bc4bd2723e12f30c971ee1b62f4d314923e43c5692b16a514274b2952152b08a6b32608359591422944993b1162aca991f2562cc1acd322628ca69e633cb9)
(br 135
(k 8 33 0x6a8bd15e544758c311e719372a251c5e89f1861c65796512e56c758519ae3546586194e2e611e618e32ec3053b09f28ebd82a55b27652ca88f660c30d430db33d2f0af3bc5b86b8ef1b62ba7b94744c2f45ba361b69384aa3e25e63c668a695e57c4e97b18632c89897a8e47c51d3f0691525d838d2f27e36c498b724e4cc9f0aaa8e3044594b27229ca69aa14e4a89fa767987b93923650cb68a513e574ad85d1aa2dc6852f09730c6b8b90d657c25ec79491266843596d2fa5d86d92a2722d4579b535a29c528b712a6844e8ad8b26689c8db4ec19a625651aa678b092f0c11b67186099a33cb689556429e7b8cd2da4dc6a9392c650d4745c5942dc6a93b18636c798cb14624c66ac21aaac8549c62545647514708451c6d8f71a433c5905caa22054d23e1745446114d52535)
(br 137
(k 8 21 0xef1334e44b5171da1667b87792e2ba6689c9a609f574cc92d1da4f45a51f2f22b4528f74fcc48cb17a1422e64f45cd330fa34c618cb15545c592c21424d849156408f713e0a41c8cb2e645cb089b2ca284bb0f72944f4ed5645d4554bd16a2ea6196514a22e698369665c84cc9393e34c4b9170b53bcba8a50934e4db3045c8a51a628ca38f73b2724d48450da2d4575793121ee9c8bb0ed45c5748135c2728f9790d20db2dc7ba7a272778bd3123b4b489d25432a6087b897845a2e5d9aa25e45cd708f93a7787787b96e182d48d34f435ccb05b9761767797a27e04d4f4ef5e430447c9536c354778cb0c13dc8f8a396e50c8d97b4cca9)
(k 9 24 0x2886693528a2c8669424b4254610d22a45c8254b733c3ac2dc624a4a8a2d829d654fc16d5b15b1ae6349a8af05ec784e5454dd2f12f0bd23c5093525a2cd270718d62549d0bd292274c198d3426a4515571c62eccc92d2c250c5c9392b2a381ac284e329e4ac4d95d14a584568b28c12aa9c8d2a8a2929a8b90692742f69c94332a4d4aca6e9792d3b40fe8f9612de1d45a8970af4e4184cd07f38c61871a861c63cd2f1ae1361669f95d1de254e498d25a34c579821422d43ccb316e1649c85a9724ac15e5b95d1265249589b28a6b86b95a7685b85ba72679b615d3045c8a514250c215651992dc5948112a08530413eaa8fe50c529522ba5a8329391522945a9765b42e545040aba66869a5a13e9a86d85489b2ea2544e8a18f65945792714527c29c46a720e34e4ab92660a921522ae9c9470824d4a487713e4accf0cf0cf55c3d8aa8752dc275351a62c6a2861354f71752ca21430418cd5163594ba87791e4fc24d4b1e61ee59a9226a9e834c691da1664e8351822149505f551525991415e4568a512325a25e3dd172964f49f8f31173b45f52b14a2ca684a68929c8b28758d228c7689592ac482dc6d27a1174bc4a92b33252c3714a2d47793312628cc48ad2f42ba7b93513a47c7189316a9e8ef2d25a99926e5253513a4cc3e97616e4bca50cd9768b8850ad26a4a84d52f5fc4d4718eb07224c8f8f75d41a66ba9613a7987ba5a1765e49a8f315a518d48bba7a4b4ae9791de16a8b9061352546aa565485952f0ef28c9986d10a2d44d4a91234b428c35a5625635c549ee16a3dcb32e448c092a496a254498a53125e45b9353351b))))
(br 133
(k 8 29 0x479a6294448b9156214718c3047a2e5d8618921664c85c9161ac16cb10932b447c2f461a5e24d4513f32ca38db29a14506093e979a6274798771223146686a91f22c22cbd0f32cc2b4db09f92734c438cd2465745e8db32c1868b88fa5e54c5e84fa564fc918e61e619a979761592ec0a945cbb4bc224cb0ce3347194b16236d572865381662c4c49766a88b30a5d45c8c52ca25e5287b10a52c3a88313e36c8b8b29966786d899182354b09631e65fc458a915a4ac599460e64dd3315919e22cbb1a62844188711e51c33d711326a8a498a334aa8b90f62144bca30cf36c5c4ad0bd1b69382b25d9528985eb5225e5251712f27c599ee146246618c10ca5144bc515592ec50d3314d22c564cd089294304ab03b9766285696614651c5694325e2f4cc9570a552c998f71526a86a93333cef)
(br 137
(k 8 23 0x34d171d623e9c96108156c56d5d0b7a5e3cced12622c47d4b0c51da2946a961196b39512661a66d861a4e28ca693b04e8bb3b4b28b126e314548a32a218a5985ea7a18955d1f14149c2ae8f9512b64f4519274e41651b497a4e6d86d9374ccb70608d50ce5d88f9a667ca68ab1964ec6d96726649d3f0c11a652cab95322e22c9391b1171da5d8c515b4e42a53d093544519ae1aa0b7354369590b624c62a2e1169c94d0b72e455ccd0bb2ac2dc9f117272698549662642b51b26628c6b9ee0ee4f445d1f0a14e45493313217244899ac262454c5d9265bc214499855442dd231b618a9d85b8d71765546685ea767b8544b915235462923274ef)
(br 141
(k 9 28 0x48c6292b584a386d55d77574a3867a562642499513a724b1a82354b285e9572eea98ba9711612f5910b092b28c77a6a1775849b94329a51ca0a6612f1aa548549334d44088b29a6359d0850f755cc0a2e19d354428990a94ac5e8ef18a274a692211f2e48b92b3ac17116ecc9753b41ecc50b9274b38c319a2c46a96610a2a4ca9810ba644ba9a126e5c4274993327246a8a587ba2eb28ccace334264b15b49e85c9712ea55c4d4da8d52a4a198d32a2c2a691f28e3325bd8533a10a5846a8cd0992c56d27aec8315410c5534758893425c4ca8f325e35226475a6a55c3b8629662ec4789aaca29a408d55441714ac122cfa82282e1b0a29ed88c2b066345c5a5147654504d52ca2828f8518b297aa88779d6c488b8c110a0bb1526a9222bc518f325e18a534919de2e23a8578cf2de4dc8f8932563cc97b5a1aa48dd51811469a8b18d725e18535d4f0a32465787793d1aa47c5c4f70da4bdad70c45c28c4890a4782c4d715e146778cf1242ce5494f17a2c67186bb1e152408b30af11c47d8b1365bc9e847aa250c4bcef057ac64acb793d23e35ca3a4e24cb68a79eeab833d3528e48ca792f1e6998779173ad4908b0ab0ab65c9108a2cca68490b328c3545b4b32ec3b52b16d12b28ca3a6a10a4784894a22e51c958b33ac2ce4f5b130651c8bac659539)
(k 9 27 0x1a4c113231244859142174b089115aab94510e1912a41766781065d87b33e678b31a65894b5245245cd575542927b8abb123ac2eac228e21c993543dda90589524dcad9472da55448949132ac85887b9521b49f87311634c5d9993023aca49720ed304678aaa3e3dca38ad1226d86b049a921d4228870f65945298915a264409351421644899a15316138d572f634c554eb0f776453dc90a94d45549a922054b42a79351614fcbbb322c22e6ada821521dabda6e2e2a28698e347c34c1f4bb11e2a638c4c87d102aa84fae617a2ec910bb30d590c11da1eeb986191e2ea3ac6293538d494bc15e6d92f26e2445395b23e152a085d9c6314142c49621762c4b895b55c4bca3a4e33414e34cdb1c61344394718a56c36cc118633458860832ac25dab25149f9551661f43688f3b45088912f2ec5885526a3546285d9025cc23ce32ba30c2bd5b09151c51cd719aa49e61421821f45b09224c9f89910a36c0251764f8c116c30a429b60b63094b5ec3dc670f70fa52c4c87318277839b3e142598aba4e0930c234c41b522947b9711621a63dca12c20ee2c4c519e2cc2c4ed0c1524164a490a27caf1710cf0db16d851623dc5d9496341826d9721423dc4387b0fa1cc6d94b24e354428991b41b46699d2aa18a24867ac234c5d8f717219a438b32924586a87b98a0d2588618f6334428ed15e1da598ad0cd264910d316e3144bced16523e608a78ad182a388f94f1762843b99a166a58599de1de595373ad39))))))))))
(br 131
(br 140
(br 119
(k 9 26 0x2d46b29a354ba92508555cb988784f8934d46094710f16c2c4950b528e5e83055d1d4264910b52145a4a693f09a2143094922e575390c2a725258d19d2aeba8a692f58c53430d49252928908a3926bc8fa2ae1dcad09a90f674c694917a58c5690b2b651c5b8cf12a9d8a489cb1a1266794712362cad85255d2f4c09572f228e9d88da522ba8791e2361eeb193f29627c9a9572a653c8b8479d64ec535790bd12a524a78a722ead95e16a27438c674bd2b25fc998eb29e604919614d431c5e94a26a31cad8cf252204ac92328ea485255d272ba8a49aa2142d44598f19a2c60fa9a986272638b719ea682d4e32bc4a4998af27e2b4ba96331a56c679472169d8a693b5e455c9494d08f5242fcf72f22921acaf07d11e4a4bc8d560467a4a23851c6791e3acbc90b05897a5252906b22e9993509522e4d42f59d4ed45048c5b95a55c4bca4a8e4a48f07720c51c6909c9472ae565af1d654caf1792929d82b48f2166b4e297f1324e449957276489354f4a497f534c48a6afa2549484d16e294ac84292f484d69851394d427c9aa8e26a274911491d458c9ca7a1ee4a43a89d2b44d475a1e0b54cc4cd292421ac638cf12127c4cd472e618e4787d21e4e427ab19610fa5cc9496f14d4e52313d26446c4f9392469a875a2e49827a49849a8aa49592522944a9351824bd5d15d09f17e5a8859864ec4292921e2764b87190b31ca78b722e5e8524851ee16e588cf1d6928718be9594f4ca9251ee27a2d65894f2469a86193a1866a92915a236878618b527c8b8eb2bd67)
(br 99
(k 9 29 0x2b218f4dcb9957292a689fa52252b391712947c9d8d52ca49c998629171863dd45145252665790c55e4ac93e30c978488e30e4268611125b44fd4914962430d3b3420d22164ec8998294894afa2f291827d5d2da5d49d92325276861a7a0bd27c14b574bd4bd4d16530a4f448d4949c1ee32c8f89117e44d3f12a5d4b292309f12a939432663046ab3212a27c38cb711623e499652ba2524d9170c6354898d328632c4f4c320d6309f0af13eb295735a24632d4909f15e1f5171634ed2514d25e574658951262f45a8d50ba0c555c6591f2926d45e9022babc8628960842e469352094268612464f521059476842204e31122a69f85b1561ee948519869a8be8613424ec928575175942453529a1562685d0ca0611a4453123041a4991351265c848c4189f11e4a8ae9d64cc8984984a9c644c2e9225a8bc86292a2bc9d8a1acea98629231796248f8fa2be1a4b28eb2264281444f87e3142e83d95d184215532941c658ca9a7627caf93707b45ca68cb13b44c1ec5d18348c16a16c9513f4d4315450956d4c4876b422ca9b94d1a4315210a3276bc89d92326a668a99eeb98b9855ace5744d8cb12a24427c7693f23e2ba5296306733ce319a2ca32ca4a7612a23c3b96e276898ae9234f52f024c558f64884284196e34c4d8ab1a4244630ab33408a1094a08a60838caf33c1269f91316e3ac5293e35823cb50ed4f4898ab24a29c609451264d4908b913228c4bd3319e334c34e44fc48d331224f4a48458cb57432cc113247c264af0fe23e2bcf709324a48cd307b45c34c27c932e423e4fcab2761fc4596a15e2ac659da09b3b4c335c27c52c9996f4d42b2a489912a28c5293314d18a5e861aba4d42bd7b4bc2f47708b47c3353b071a6a49838c9f32c22c9996e1964ec5ea2616517a2bc9f19e5246a8668bd30c8f8b71354ec4ec5b9969489793557d0f)
(br 139
(k 9 30 0x4cc9314e5244f9635949188f23e3145b88f96752c524cf0d31dc5248b1234844cceb17d32ac282dc588cd34d2914712227c628eb4fc25d570e34ec524908b135c4e44f9652be48c9493f2862926b94718a55cc30bf16230c9c89f26e48c538b712138cab869a7e23c6293b2f43ac59ca497519a698c509338c5655709344c51d4b17348433d2309328655c9095f29e23c919e62869b8aca5e1133049fa5207f34c478c11c622c9f85fa521e66297a186314678b535d5d15e16e5aca58eb2b64ec4ec759c627222c6998625228e55c6195b12e57ca795932a5896515e2fcc113b5fc30ca59ae1d6978618d33543ac6a8c309352c2bc8b14b51c2426a94b5ac4cc6325238cf314309713abd92314e3345893b18652c1e67598a33c3196b2b64a434ce31ec38c9f88f9d652c578bf19e51c47cd727d3514b07995ea38972ba5148993f2ae56c0ee58cb096555c9d9c62b6a48cf0851c6698615454a52516515e1269984e92a47ca48b69332f4ab8972764fc2bceb0eb13e7192321633ced)
(br 144
(k 9 29 0x12a27248c932ea58ca699d29e1231aa2fc4d945286ab94b22634c939ae0e324c9f17914d274cb18ab98c316a29cd78cf2da53cb388f24e50cce98d2f23dc8b08328a4285393929e1d64fa5e27235c29abaa5e515490a6a8e254479631ae29c1d4cb9473125f461a72564a498d2f25787191b1435d4b68d3312634b189aa7251c429492f28f871871aba2d4314cb13934c8f84aada514bd0b51355744d88912e2744f93f1ae634bc949102564b18854cc1d44e5490da2464a91f15f58c2054d044c8135ccb06290253471aae1aa5ea7a1794f4459ad15d3dca789ea6614aa686ab125b442869a8a47c3dcb52b453429e6986a97a14e8f9ad29a3153d10a1f45fceb16a5643dd4314d38cab83ad4d27c4f55d0a4a9a978cf13f32c27a56a668585789f29e34c368eb1575749797928a28ea483e8ba29416a9a8a511658c8114d215250a30971546349e90f57425c5a9ee2fa428539d632c30c9d0b517aa689788f34c3dcd70e30752f47d15932a9986a8bd18613aa68b909d27c7b8618ba13a4a9394d42549a96d2b25344f95e4f8a315642c918632e65a4758e30ee4cc568d31452dc4e95d2fa32c6192f2b22c43e93915ebc857a4a0be47c4f4cb26a42c758d516a13d2f4e30b535c50cc30c329a878658d749442c9f0e30b130c658d716d47caf05a91e5bc7b8d723e5e53922cf3)
(br 94
(k 9 27 0x52c7b8c510624c45813e79aba9c8879865348f9270f34cc3b53b0a30fa31422cc30f350c2fd1f1434ec30d4d13624d531534a45241d4f718a47cab94d2528585ba4616e2d410a314619464ecbf2ac2fc2dd2946c594619822c63dc4cd5327647c3ccc51635ec3cc8b05f9e685929182a289d8c318248c8f8b114e2acbb94f10e46d3509109d98a358830ea26a20c22c952c427c9b1022ac5b8ae95a145524a710a658858ed0452dc9185a956b3847c4ccc109f29c5692f32ca98630cb44c8789b18610f11624c9e8a52445b98a0ed244a693d30a9c8b50851f442c8f10b59c42d434fc27e459272fe52c7991b26e4e44e4f707548c4e42fcc34d40a63a83aafa5bd331674bc11c47a9e08e23c4387b12620cce89aa724bc2c8f31fc4d4ae8fa0ea1e6858590fa1ac619351243dc2296e0b763c4990b47cd30c788728634893136246314a193b3024a55326e534518c11722b4488a52ce4fc8d8d32bc5642e89d9290874bc9a8c30fe2de4189ea3e43c16a3a962102369822ba2c47690f1f4628ac94a3124d460b3a10b30458a8a0d22041a4a2aca428b293d2441fc978c6aba2667683aa7e314214b914710e49c835841eca195310e51430d3f126294408a39564d4ae84089116a518cb09134c1a43cd6b2164fc768fe2dd4d012c852d44a98914a24cac8511455844dc2bced2764883f89223e4583aa6a28c28d5d0910d45c93e0a496a2c59709f5742c48f0a4a9ac38318b291e4ed2f0beacad68428b5294244c50d2b5a7649a94527a2c462aa627a898c396d2ba9f8ae92329ac289d92f15d10a2e45387d292769452464d4c34e4e3)
(br 154
(k 9 27 0x718a58c510654ca78d517ea38719860e34fc75a7628e24c67a6607b24c7d06952461c99a3e1124fc418a713247c3485b186354609292662dc2da30c9293718ac594f15e3accb09d19a9d85794a1d64ecbf1671f50f15d27227271851a9625e76852a660fa55b3a09117e21cc50eb2668f84e9961263e92f0cb18cf31531460fa4e4e31267b8a595d0e35ac998c1021252264ac9964e466ca992f4fc3ccd518b2fc47c678fa09d4cc9c8af1331c69f9861c647ca55fc4cc6286763c9d8a526648c71a720c14e5a50a4a727b854ceb1965f81fcaf0f624c5a99e10e4ccd314603713e6292f12e28c6983153962c528b618f18c4397f3025ac831390a72c4768b509f3142e87d146488d506795608a6094b0b653c998a294f23e24c419961965f8579ee28c332b594f34c4e4a504c93e59c6295316a16a2eb021bd34cd551c3ac3ac8750c38c315472869b8348b119a304538bf2be4bc5b86291b32c21d1f08b19e9d84f92f1c660c9d91f3ac22cd543c2dc52831469272264698d521c3545b0933049781088727c2946b0d518a228c78c132c32d370691f43046a8c61691aa18cae8423b49c93314ad29e614629c5a8ab15e24c589810f622cd49b11aa5d4798692749504fce363ca496519e28c63d810f73cc6951f10e2667581a4c511247c314458932363ad3f162132698cf16529434c5d0b628e6a871aea0b7084f30d31266092a28e47c998f31ee38c618611a633cd09654e43dc3d85b1aa34c338f319624c4fd8510233c538c60498e327c559754fc62c631aa2947988b2741ee38c5896935e5bcad93d28e1087194a0dc319494dc4fc9d95b53438c7b8cb674268ee17e12652c6594f3cc97894a7622c57947272146588630bf4fcd7)
(k 7 18 0xae98542c615293324a9132ea3545c94d24c2fcf724e4942fe858e352452d3911335c334718ee266564a48c512a6ac5a8d514a6552f14b1594bc9495e14532d1f0eb1ae38ca69b513a1d4bc8b714a3153b10f2da62cac897a9a3148f90b1394edad)))))))
(br 148
(br 68
(br 119
(k 8 24 0x4946188117e5b54918a484ae89d15228d7f13b174918c717f2dc2145692609f24c4094a1d63042c8c729a13e549aa24e9a8a28d54f43ac6195e15d54491921286146998d52b65143345f8852da5149e913242758718509d69fa8e1862c45789d0c33345285795216231ccf15a0fa60849885276514579130b22b4bf050899a92a28eb282a18aba7a2ae2bca282fc934d44fd3b22e204cc8ceaba11615e44cc3284c54ac22c24cc713616e6182e94629c2946a8920b124cbf15a3045145290a1862fc9a94d52451c4d48b0b22a4af0c31512bc518eb0c32fc3ad472ce10a9985796e46c285134950f)
(br 99
(k 8 25 0x4f44989088114e38c6585327c6186289f2bc5542baaa94a9a8358cb0b624c4b8ea0d2999175541299928a214c10c12ca1869294519a4d46d0aa8eaa484286d0c11d4d50a706d3b48d0b717e28c578609ee534909061132042a95607696e4f90b17e354204ab1ee17e338d324620c618a7164314498559ee1f45285d1250b23547514921435492a7a0ea518cd0da1aa27d3528403f2c6428721f427c5127a48c2695d1564d41282d14a2044685d2a42ac538a29a620c9a82c8673322d87510b2fc4cd3704f9562a854ac6266b48429162bc2952108b196146338af31434c27a54a169f85189993e57c978af0fe4d45593f26e6089f98618a32ccd4ac3346289795e18a51866a460b7334b387b4d4524850c54842142152f2a428c19c5d2941ec28d233dc6a8bf16d29a1524996519625eb392144d0f13f13f1aa5583e97e2bc2a4c10c115e5dcaf893956458919a61aa308628f615e1ed170a130cd7)
(k 9 26 0x6694222e5289098a2ca9a8ab0ce27416cc11464ec23e5f87f09d33c6591b0853345185894a14a878878cd3142c45597f23643c6193b304798eb0bf186164758a50b6578658a69862fca28c115a354d70668ba1f43696eaa9862140f8050da48cad16b42c535a51456544093513633c2dc43caf21633c2d8d71462fc5598a16e32867857a9a5282e8cd1a42dc24ca52d2194578752da5758908518a4e865861aaa51c678cd34aa4a420d32aa8f93f13a3b48d97324a3044953506d15aa48a285ba3eb388fa461d61e69095e2aad6834aba19a514a10214bf524d52268b9160eb5442669299626685897a8a35c8f8658c50ea54c9d88528a3b467a1e24a7b8335492bcab15e2dcbe8851da534ca8bf0b72b4b68930ad0813354513a2ce5745b98a1567185354928a5883e9ae17e7ba7e2262c4334e317e35c678af45c2046694a196186759171e633c7b8a535417e658619e61963045f8f314e47c7b8ce2946b84ec6738c29c2ac8b1445086092616229a274a314a2847d05f982274768929462c42c87d3ac3ad1700513a3ac509aa9a81686182896e24c7b8a35543147d1021b43291f0ab5142146917e0af2b4751452349a8ce9452c4534a505299a5381555526a31452aba3ac15452b129093e17e08d93f32d2509a0ba428fa5742fd451ae34c6a8a10f32dc498af27a0b11aa25cae9963dc4bcb715e21c5193d0cf0b132caa8a32a63ac4084396e3cd250d524a8985ba422982fc43c8527e2747d1c6354698af16e5344994a13e5142e86a8811ec174570b71345083282a5544e81ec3596e2bc5f90a1aa8582f9621622bca52ba45820d4714621c49846a8a2dc3dc9d17e4d40b43d08f2044b95d29c46c13c8985d32c128c117e204ad0eb1253cc9191b145304438a32262349e9550c894a959353b4a9)))
(br 80
(br 28
(k 9 35 0xfe2265a8ad13f0cf2d4659132a42a4658c628c0c32146294d664ef05490a16ea28a314a24cc70c71527b8aa8fa14a1c63146787b98e4287b0d216727cac9691ae674569531461a4ed0b5554494679de45d8506590e3a8a6a7a3342a42a54515a24ca68758c32d40b293eac9230ea428d737a664418cf0fa2d4c2849126638aa9451742d4690c719e1f4f708519a2b4c28af23666467a2e1522b4658a33b49e829c918b50d25f44b27a16aa38a915a3dc2ac5d1da92a9224a9797f27e21c2296a25c8d8929ee34c318a932a5342a4cf0c56143dd9d0c728c30d490120d45e53d0a91242084f99a18a30c668a93bc30c9c8d3146a883aab20eab486195aae832c4993e3cc7699d0ba18e5494d15e2d4778a308310e6189293945c9ea6a16a46c5349711734c548a689758c2d4f71861f421c5493d24e10e5a89719c2d4b28451ee0d4da98518a3b42494d26a15ca315a5e84fc4392e14d1544307a19e21cb513f61c1cc2145aa7e21c6b0bd16a3f8428c73ac24a9f8852a410a51c99935664ae96946c0f44912723644cb48754f42f4ad0c708616a2ac5515a1ec8d99a15a2d4768a72b22f4498e33dc21442cc719ace8618a71e624c718979561569e8ef0852a42a48723625c6b8549960fa5e8c88758b25545387d0fe2ac3a86a674214559ee24a5144915a3383352533a32c27cb71562b5510bd24a2dc49439a5e30c2d8631ee6743a8ad0a92143d8ef2a21de6694628a22e568c729a4d4669a640815a429170d23b43e8cb554b293527a2d49d09f226594a68f70a92d4214175451863dcc70f72742a5250f71d4494aa8fa05a952cc867b4234c5245498e25e095792d22d25e55957444c13d6545c3cc3e9556144bc26c7f0d33dc549450ba20cbd10b0ba16a46cf712744c5e5250f69e83dcc74d4d5)
(br 84
(k 7 18 0xab0ba65827cf72146784548c758631f48108542c348a28592342151731c11a9282e90254c8589d0f65553d13521c4981746b91b494a68f313e3b44e96e116114ad06927a674408ad0872343e97a1ee31c33d2f09f14e5e84396e2b42dc9d2ce12665853a2e6a8928d52ba46c45cbd13a2dc769270c74f51308798e33c769170495745353f14d46c4bd4526a4f42dc679aa2369285b9d619e6b86a9e62b4b5)
(br 52
(k 9 34 0x15512f292a29ad31a27cb482eace57466aaa216ca832d452ba959b505d45c8d86f5454fce685555d6a42aa5aaca06b1759d0679bd1744699d1456546b8f313e22ebe8a2aca3b59105d3bd890f74d49b858b0a27412817a758d71e613e2f429a7e574b519634c0e82d02f48711e1cc3f9552c42f5911540a83cc498732d42508b0bd2d45d0fa0d713e58a6a15e7788d13a10e2d49987d1da33c4e95d2926042109f2566689a8b731c664ae8cb302595135342f42f51b4f429a26a5a8ba5944f4bd0216144e95d352664c505a4c52bc574cd1854d451cbd13524624c5b98e1621293305524e2341289b26e33c5796534c3e8638b113e18e8988713d3cc978cd0c735c4f5c90c76244f4cf2d5390999ae3344accf0b146c558669d611a89830ccd12e33cef0b73dc2344599622e4e4d30eb4f52505896e16a6399d0a3a72578ef292082368ae9256248d8639a618e7b89713a3a867843a563ac3acbd0249163f8b730612629c9704a0eb22c618d72d44f45913d57420893a261167b88592b27e2aa9992726e2aa8794d31c5743e94724a4f4a499134212d2f07f0b12bc978973bc2bc13cc71964bc1f44122621c8b8c307f17a5b8c605a9164d52b2264bc258b7274d5)
(br 78
(k 4 7 0x10e958d706a45c7d04515a40875)
(br 44
(k 9 24 0x18a0c53bc5798516a3a82d5251b49e8228698ea272498c307f12c4ccaa946638ed04521614c5d09f16a9a831c8da721fcce93f1a63dc1546708225c7697a16a3bcad0750fe16e89a2e226a68518b529a32c6a86315e1ee3f8a709e45846cef11633c798cb1ae2264f93d0413dc2ac5f0a334c27caf1ec1d45e82583a9266744198e1ec18a929de18e3f82f53934c5787b92e12e7685a8bd1741743d0b51242bc4b95a18a45862a9a3585fca287998a4687b22e2bcaa8b51254d42e8ad3343540ea25aaa25e335251491b456467a2e0ba15ea38e318e314369de19a5356505e44b5549f8ef15a2ac368b524ad683d8cd48c2565587b1963544b8b50cd27c8585a8d6a28cc96e0f6c28614c715a3345a95513e594539ee14d4bc8b9da0d516acc87b12e5945b8cca2e3bd1321423429c8b15e48c7790b1ee38c6a8d712334c2bccf08d08d3bc66897314256458ba13e3a8698919868b8668249463546982507a1cc768975744984296e4d40f4bd21c16a14e42cc331c6198e33c2398527c4399d0a73bc44cf70c324c2d4428630ea4f47688b14e7184f9e61866b85bc35c6731c19ca32ac23e959a61ec4ac2acc732c30c24c9f1ee5b83a827aa69165aa6a10a24aa299d45c2dc8593525633c658d3146256558559de21c5d0550d612c4397a1961868b83393e2f4498ef2b481)
(br 20
(k 9 23 0x7f05b9861f4751da2942721f4c71462c43f9260a34e5350c71243bd4d06d2b43bc478a315e494698ed08a2e85384f0b518e2f95626c698cb0a32c43dca715a35c3186185a0fa24c5888e2bd2b14a458618b708a42ca38f315a4b8878678fa3d86394915a1ec9a8b115e6142c48b2368b8588619de174568c516e2d4a295d2ae2bc6980921c554174d30a73ac6585196e2723123694525e4f4c715526a1542e88b16e2943d0a326a314458c714a5141e89618ea685190e07531cd50879c6272638eb14e21c624c3139714614d51854dc5252329a5a83547509219c3f94d10f32cbe92e0ea5697a24a30c24a6194d1244bc5d1253bc0d699e929860fe2f46396a29c2f4b714a1e819d2f67421d170b71552f47189314e4f4618ea25e2d44f4c335c1862599a22e7996512f1163bcad0c512b18e5a85a8ea294555590a33349e8a71e68582dcb526a3cc6b9250eb45c7b2040e32d4ac9022b431c750b71043d83a97a4d4438209d602424c2d84f26a21c2580914a2ac21cbd0940ea0866796a5882487d07d1fc3199a19a1f43382518e6b4495131ee564498bd30a19a9a8ed1b40da5b84b26a24c6b4812b2334588ad1ee354971492bc9f)
(k 9 35 0xe615c4b8678c305a5a8d70ba0bd12cc714d12530c5e956146768178972c60ab63cb192f28c6b8730cf1ec22c3d8cd0e60c322c638064f834cb118627c8310f26c34c1152b3cc0bcb704511631c518630ba478a2a16272ce84f8bd24a5682e87b17a9b828d3922e1f49298d07a6746989ca6e2b46b82f16e3f8da08a2f4a50114f731c5a8c33545543694d0455140845f448c451ee19e768a3494494f315a2d431cacaaa0ab21cd552413e9faca0da29c5684d18a15c5586b28aa38578ef18e3145d02f2dc31c5694a428ae8278b102a5442bcaea8e34251d390355f5250ae842a69590759160968b8ef514534a49691495148506d28a6243e8d32f42467b9aa1251b4a28ba15928a2c4450b11749e95d1c624aca8d563446c61aca1171fcad051a562b4579173b42ba27cd698d2ca9c9331861f47698915a1548bb521ee2c46694a468c71ac8b8a51361b4458970aa5149a85a94635c698cb1472f407a5a90a4947687f14516a22c6988526a5385e8ae98e7b85eb0a29a5b8ca9ad0c34959d0a572403d19cb50f63bc4789b1e63b4758e312e10c3f84d19619e538aa90a674468d30b52f46b4b73922ce38c7784309a34c5e87f16e42c468ed53409061a9a2f5591254f43dc3f99a19a34a2f46b55d554ac93d26a295a90bd11e25c4d8d3196674268b717424a638a517a614d296528a154ce88513527c5b8269ae334758f32ac26a9294d30a3acc50670b745c698bd2b481)))))))
(br 188
(br 84
(k 9 33 0x3044d9891a635cce85553330a17c4597e4290b24649c698ab1622346b8cf0ca21e25e718369d635c678d30bf19446923162a2a9210e34c6b8b124631c5a8cf1562dc4689a081514569830fa13a9799616a3dd7d2361533dc4388d1ae08f214cf13a2c45b945534136638ad0fa2fc659852364cca38d31aeb384ec5a99534a51c8da925353d0cb57448c759332ae3064bc48cf728a21c798998cf2fc644979d634c54c7b8ab46d4908127a1ae46aba44c07b33d332a655c76a7611a18222c8d9961b4b1494514aa8b10c72d49305d0d33dc4389d1362dc568cb1626a87b8932940fe31c31947214a28cb0ba0b26a84311a1b44e8409a646c2346a9550d71753d022996ae8214b50e4246658b51aac485b8a72ae654638f72362c4be8bf67417e428d50ca1b4468a52da38cb3a661f52111b1251da879272aa11a658d50b634c7584950f31c0fe42a4219e354a08722745295e28a28a2b4514bf47c5b8a3a7a28a42ccb07329c4d8229250f416d7d13b5b411a65aba18e32c7d08f90b2b458b0228aa685392665423c569aa2740f44094a24a1366a96a12521e1fcbf93313629c9397e34c858a29c653429cd50f731c4bc6a99614e38d2121411a928871622fc5396d27a274af02516e32c5390b1562c447cb51265b44692713a564b495d14725e38c4bd2516224d4514d2944953d0c53f0bf0bf2164289d0a52dc17e51c8529c5889310f13324cc709f14a48c4095d29a2c4638fa33cef)
(k 9 33 0x6d0cd1a62fc3bc750ba1b45144e9aa19a9d95a19a928a2a3e31c214214591565a82c8ab086b282c8aa8d54843185b1de3e87798215a4f86391a09191a2746132c2d4c50392943bc3111e4943d87312621c358ab2d4678d31ae0643e8c119620c22c3153f27a34ca713628c4e85191a2ba19a14ea29ad13a2dc618498e31865a815066a8a429b548446866aca1e6ca8ed059494ad0ad67415a28a6095316e0d4268d313a3b53f624214568ed1ee1cc6b89d0d624d4d14a0cb5547b91b0494cb0f32dc768e32421f49f27a13e5f8930bf19a7b8928a713a574ac93d18224cc312135c268d34fcce8720c52141e8214cd0bf13c698f709a16c6586b1644d87d0320a409ad69452ca524aa93d3043159d31213ea68609060ea518d70852765286691a638514ad11a16a498c529a4942ac851740bf2144baaa49425e5699a2342b49d1824f45542c8c54ec36262a8a10ac284e8c129a148ab893064529de4084949e84d2aa514ce85d0c4528a487d484b114919a494459651392d405516a3a85a90a30a421decc8ed0a3274288c5062194d689f14a304af))
(br 164
(br 84
(k 9 34 0xbf1153322e4cd99304c699d3a2644638a9926aa88313332c29c5197a32ac08aaafa53c2fced2141146528217a3e8d705b50f26624c4f91b2ae5f4a29829a8be86ba8a4d449065a6a0d66995330e26c214c707d6544794f1daa688d06587d534349210f7156638b117e2a6b688113a35c554c10da0a31153511a182a2b0a31a9e95d1850a194e1ee5f88d14645c778d329a4f4452821daca8b69822743695d1ae5682045552f33e484a188f06a234a78e315635c699231912c435d5d32a6754514631c4e87d2fa51ca689362420c959351260d4a388708b3ac91827d0b59c8d93d09a97a5188db5e18e5591f1e61e6568799ae5a823d4d2ce1a6a28b3a1e1566b95d27a0fa9a99e19647c35cab0ab3b447ce31236ecaa865ace18e7b891828c9f32d630ab3bc32ceb0cb2c63d86392315a4f46b98d2ce57427cb15344bd1713f2c6438409e62a62bc5388b2663acce86515a28c51c7690a33a478408b62a69e9670eb47c1eccb2fc47c5fcf3146534b50b510a17e6585b15e27c3d8a70cb47c7199e2661626b95528a4d4d3494104b389b08316a6b841a860cf3dca391623c1285a8f719e4cc5389e28a9d8429412ba23c5683528eaa8a38a74bc33ca2a2e14747c20cd711e555250a722e2d45e88b21c1b42acb513a9a84786591b35c56935174d5)
(br 52
(k 9 25 0xa296321e17a918f310e13327e53a8e1551823e9360c148c8d8eb1363cc8f1471ee17e6092f27c18230c9f59c304b69673221d4be95d1ee4f4a69553b42e93503283e91f28a53982624515c9322484a689b0ba234810eb1822c693a8614e59c3a9a633c2d61154524a624909812ba2864b8958ba5343e9350ea554cd04b1022349308724259c338cf312574b286527a1823a93529a3547b93a35c4f4850ea1242155517a0c2e285d1174946a87f2fc27cc310b59c27c17e4f98e1ec3385d10e3ac930bf15327c2f94f24e21cf724646c30c539c629a4948b99e0f727cd711f08151c758d71261829598d1e6558758d71024e830c5f89638c31c5d1e648c5593d1ae1264f8ed0d72749b2d422e3bd251a64f424ac0a566644b88b93a196908c297a01e8fa5aada19951d552ca13a22c938f71a614e3a91b12e9a8658f31824f4418d70ce23c8b86093e4985f8cd174a296205e94e23d5532a14e4589d8ea49c918cb19e1de929650b54f42fc9312533419a4293e24a468214b53b427c5e94323e45c9393f26e22e7698205e8ab48485302638468c735c2d53509f274af)
(br 44
(k 8 29 0x1162d4698bf19e23c438f31ae17aaa842a5616a34c6788719a23c908ca10a4f8bf2d427c7f10e1342d8429a633c6385517a18e2fc970bd20c514d706995ace85699615a2f48d2042d45f8871d63cc1acc30bd34c2d4cd19e2aa6585e98e27cae93d1ae5185aa6a02ac932aa3cc7584d10a5a8d719aa688d1da3e89584098e33c619351da928ce84088b2b4679251a63340c25e9c51252d4c70c715a4f93529c116668bf26a24c15a6689792515a334b38cf1ae5a959246408638ba1a643a2e17a51c4686329e3b4ca92111648c8b93d26a2d42b5252bc2b430c8117e42c8d8ab12e20c7586195e31c3e84096d31a2bcd293d2ba1f424e42a9a1743291b13e5e8cf26a7785e8418bd214698cf1ae28cae8870fa4949a85591a3684981c8ef1ee4bc9099530a35c9186d2b4768cd12134a154ae90231c4689f3924f4929810fa1741c617e7b8eb18e35c669025a95926a3a8d5)
(br 36
(k 9 28 0x3125885e8a28c322e6995a08a408569de3ac518af0c31022fc0686107a634a29912b20d469aaa1625e95d0bd2fca2b120741a8651063cc2046d23e0c42696a4d42fc9585898632d2508d16a23c4d8af26a45c369ae11a1625a8c30ca5642f46d27c3b41c65a90216a7b8410a34843b4af0ba04b1026f4998d308aaa9a52ca2ac479c93020c2a289f16a5e9592142fc6185a9023e8588518a290a484494af08b34c5895a1f4511171a62bc468ef33c5641548d8b29ee1f44690234c2c4af26a6688f94326a484aa8575550a31566148516a5e89f11f6046b85131c484334c69673aa6241a8cf15619a9296534a0f4612b21442a8929622d450d8126a10a3e95d1aea68ae8ab08122c7785942e96a554bd0b2902ac89b12b5441025a93e09a5882695e3123285387d0ca5958d0451022ca27d5d22e48ce485d0ca568d298d2ca24aae8bd1023b4b69590ba50cc48cd23413e2ac5e91a4949a8b551431c6981f8ad2ac2b4bd0fa28ca18d711a26c6d30416c31a608d32f45549b03a9822fcaf15a0e49a8cb19e214d5)
(k 9 29 0x9e82905690a4f4215451550d4a697a2ca4e8cf0ef3346392526a18e5a85e8732ca1da42842aaa27c2a9350259ee2140a4e32d432c61a4a23e0ca4299e17e10a5e9d610a2d4328d31564b8a68b531c11645c2acb512e674418530ae8f8851de28c638c319e534cd12116a6b8484cb26a25c11cef156614758d319e154418f70d62d49d20445c5345e8c21942bcef2b224cb10bd13a658f310e23c6b8ab24630c5e9624848b88b0ea29c5f8c71251025a89290a0c276840b12574288fa0722f4554812da514204450aa534205350811946b83118e2420aa5e8fa33c1f41f54d10e0643286d07e2fc31c7510647c568f319a494678311ae1345785e9625a85e90a1445d0bf1963bc678d30cb2743194535427a1143e84d24a334328b2b924d48131a608aa87d0c14d44e9651e6534928831ae19a2744183d2da5942a84e8ca16c5e9552425747693e1823680906a5140ca1494524a1ac1a8d51da5681910a2aa155214a68aa8fa2ac0e4e30da064bd0855149a88b1620529280e4bd34c6783e99a0524e8d7184354c70a22088d)))))
(br 200
(br 44
(k 9 29 0xb58ed39a1749e8928ac90a495b112e48ce694e5b44954d12517429c6593d08533c8b0bd0cf1ae564b70a73541a53d2da3283497e17e368d899d2aa106a69da5484bca7154354c3043c2f29c4190228a4cc678ed0af2fd95030c9727633c238e32142044b93e2ac43caf1e635c368a331448417e4f8a3204cd0a299d2a42a96d1ae34c458a2a4a614b28cf18648427cc523613e4948119a2bd170409161525b81527a35c2e8ef17e334494652ca19a8b8af0a71025e866b9a42c614329da1da128d50aa1b4ad0a911e28cca88d1163b432c4bcc71e635c6984b514a8840a7a0391da2048d90a354bf0bd30c354650ad594614aa88727a544b28c31aa47d2519e2ca234cd18a22806414ed888b15a54451913214ca8ed5542e8d527e1029288d0da4f4128ea10f0854cc8d97a45c9f865085354b688b24248c7686aa7a0f42b44bc8d242a28518aa84b28a5e85511a40829ca290a1944194d27ad281faa2654286554b39172f4c688b27a0f56505548b9a54cc778d530a5e90f27e54445b3228a2f4679992a23b4518da2464f4cd0cd4946106d0bf17492a6a0c315e5ecc708f8851ece314614630c8b13333c9d861a561068d859d2b26646c3682f1c662c3595629a7586691f3cc46c2785d35447cd714d0811ac368a324262843c909c61ac798eb29c31c6193d14e35438c972361c6898250ab17429ccf1523cc518d718a4d4450ab1e64ac6793b14e1d50b07690224cad08990a10a47c578930964f4b28d53cc2b50b23628c759352fcb5)
(k 9 34 0x47c4f88f28612d8d146554bd07a4f49f8ef32a15e9a8cd2420746386d24a35c0c82d44594d17a0944391732a6a8ed14a0c74ed250652bc3549b05287a3b4498c719e29c1d0ed2fc494cb024b02194c2838cb524ac6826afa17e7791b1da30ab481cada4288f81469289a3584332a3bca69571963b44b82697aaa95215424a124b103589b1a44795110a5a8ea1521b4092aa9252da194de8550da594a69691a5890529622e85486917a4682c46929a23c3283d18e28a5e92111a62813b5547690a534c48d50ca548cb18a2f42a85d11a1d4350390518a9114bd1da064528932b41a45686511a48c11a5688f19e064418cb53420cc70493349e82955503a594694bd2a248c2e8ea0ad5146d0ad494498ed18d14a5a852a6a664610a290a0718932f4851162348f93d0b71a4534a288a14a318f30ea34acc8c228a6684593a03d5149098e0d26b85e98a08d2146a8ad1b431c66a4a16e4843a92506d3344e93e06d2346a94d13e274228a89651d4529992c431c51454cc53126748b9950ea4946935a564a881d27a234ed0a518f2ce5cc65a8a32a5393b15947cc48a2ada22e6a85f8cf1ee2bc55d4d13a2346399d23676836a7a2ae2aec6a4a29a28a659ae08524ac68ad0254f57d02fd4529e4286d0ba5b47685688a35cd296b13a6349ead2548a68a906d3542a84500a184928390612ca3aa6a0490bf2a4538971330e345c4f8309265e90a35c2a421444cf72f4579510a934cb70b731420c551860ba05d2f4752c466858a6a0d22145493a08a2a4618cd16256aaa20881))
(br 212
(br 44
(k 8 27 0xae9022156504ec2a8512b44b8af2ca0c4128cb1d4958c705b97a59ca39572821f49c9512666b445840a421de6692b2144f8258d2aa8428da0ad574518ab15e544ac9232da0d42a8812343bc62caa8853352515517412e569da29ed894113e6ac999212141287d0ce124a885d12e102769a519a1b446846aba2ba5593d07d14e928a33144940d25791f0bc9b96708a42cb68932422422dc619573321eebe83493922623c8589731c229471020d4248578ba2569293b5547684993d2ae19c6688f15628c92aba0cd17e30cb692b0ba46c47a724dc7590b2268b8ae840a2e484ad0a30d21ee4297a5a86683aa425645f8cb1264f4438a30c267535)
(k 9 28 0xea0a7314690c22dc2e8ed23e554304468a31b4214ad08d0d23144dc5545554126e5b4691de4ac555a5141614554c515a2aa609472364fcac90a5e85b8a710a4e829c5faaa624558cd27248c2e96d2ca4f46b8c511423455024aaa45c9c9ad16e48c0489d24a09b5946d2a2564b68933325883562ba518c2aa8671e635c568aab3a2aa47ca9b0a0fa7686327633cca8c52ca0244189f11a074189252942f44e825c4f84532a1f4751562945187f06a0d21f48701224c5e85d13a4dcb14d409a8fa9c8485552d4c285aa7a5e85aaca3bc594554bd0aa97a5a91f0b5544ac856ada32c9a90216d2d4aa8ef0942d44504096a9280f61285d0ea22c5388f184ac94a0fa23e5695d33408e5e95e24a1883a8539670eb1e6334618cf1f4368d715625c409250930fa4d96a32cce88f0aa34817c812ca2bc7698109a0944384516a4e823e9c90b13a5a8af2420d25e98a0ab17e1fc1292f24a528932420f4368cf18632c2a8cd1f422cad1ae1a46113e1146289d1045546155d09f3b45545507d4942babea7624ab28ad09345c13a8b92b196208409de2bc5945547d15a5e82d4bd174c1077a764ac2f5472a2654d69372664d42b585302594658690c0a6a5549da4a256918aa92624a2422e8ad0d22dcb29231263154114a32a5f5591555b42f4c11254f44d49d2c429))
(k 9 27 0x82beaaa28ce688d0a784a53459ca28558c244d411452b41eea291ac28568da2722aa34a7a28a6a85ab4a16e928a695528aca8c285a90a654d286d2ae9085aa6a334408a909c96a14354cd7947214205450349029e8a691a17a484d69aa17a7789e842a425144f9ad6342aa634b6a428b83e856a9a2e8429450face85b46591b15e9099a12119a46d6b22e61c579390694f45199d3142aa908af3aa174c68ad6544ac8993d11a2b4628cd5f4615250bd2aa5b4ce8d34d41742142e94d54c9991b14649c3288f97f1262f4a9b0a242ce9cd0af17e55d9508f33c29c8d0d511a9e8428a3aaa3e83ea6a256be952d08d688b4854d30644ca38bd14e45c9bb0a29e9a93b2ae174be86a94525628a9aada25e185396844d46a8a718a9e8c2ace18a184be99a28a28a429952fa11a9e8b50da4fc3a95a2729285ea82e48a78b512722e2bc2dd392160fa878c30bd18459ccb28e4855503e96a9a8b692730a6551f0851541a49993510a1842f54d1555046599d3542a49f9352264e4a08d50d29285e8da2e65b481040aaa6b4929950ba133214a916a35c6a95a17d30aa691a226204578a71392fc369350812f4468a33159905fae62bc58cbe98d27ed88251861546c4ce84d17a628aa93b29a22c269170aa30c328c5114148a6b9a121214c293f2ae3156d05eaaa354628fa1d43686aa6a32a234cd11f4f49cab21021de27d5523e1b43352528a4d551)))))))
(br 146
(br 156
(br 119
(k 7 20 0x334608bf2263ac61953048a76718c513b4cc48ca9b425bc524a895e2929ea7643c3f94f28a6143595326644cc587b95652c75a8e2921569d89b27e54c9596f27a5555f0c306b314898bf2c233c5886d5044ec174e355c23657a421ee29646cceaa255c9994f27651c7595507d38c2dc618c10fa2289da7e18648c678f726638c5587d2ae27c2298a485350cf18a38d17)
(k 9 30 0x4d49f98a1e6a391f1c65140b13cc7b8e31173acaf0af294af858d212ce56c34cafa9646d1f1652845e4b28da19aae8a099623e46cb28a119619675a6a458759da2c65f4a2a461d634c718cf296b08be8a38a391f45c3aced2b61dab18290b24fc8b0ed5941c93524ea4854c5dca08cb2ba6785fabe3ac52cf327a2927694514b48c48c5295d1a6b183354945c8b27e14a90a5618a0775951744c33d570eb0f717e1b45b94b15e58c9a96522653c479471d647c8b0959169f85f8c65e471a762ca594ad8eb1722fccf93b3cc285331ee38c678b14d424e9a8eb276a09470b558c9b8a38e30eb4d5170b126a2e4519da26a1627993b26633c7b89d88738c630ed2662c4369972766144d4f731a6248b93f4ac3cc9d91e2a60eb6146588d14643c50a8e4cc95a2617e28c7194a16a4d4468ad14a31458a4224e19a2d4b711351c505631721eeab91f142484a28cf2ee1e6af89094a4cc9daf22762769987f1473dc1dce319e2ca8b9215744d47994719e26a9989a9ee38c58d7923e16aaa86791e4854927c2922e45a8c54ec9b8a98cf66444d17342614ae8b183a9ee1846093318a156898e323e23e9e8264a33b45a833ccc9423145d19a9184891727c4eca98608b5226a08c30e34fc3dced0a12268b8cd27a5b88b95d312244be8751da5045741d29422c0fa5087b05b55c65aba1943682d97e19ea98b2832146a0862ace1ee6644505b174a583d8f70fc2846b0c524429cc316a0fa66a6a22e15e5b8f72be2ac998cf19a15e47cb511a1ac9e95d31230c65949484c7))
(br 164
(br 84
(k 9 23 0xbf0658babc83dc69a8e32cf30d323e1382e8d219e2d4f7134798d319647c63a461421562686935447c7b0cf14631c8d13e18e1d62690205d5e42d52318ec483f8bf12334d9522e2461345e54723e45cc488d29c1ec194811560a66584515a1a4438b915e34c468c138c9a80ba51c51cf3214ab22e29c4ac128831e632c8d0bf27c195350ad12b31cd50468a629c3e8a121c31c812241472e4cf12331c5f86783f9c62fc8716a15e122504ab8d3256678831231fc719561ee2ac3599b2a638c979750d551d3512b0cb3548914115a2ac758d32463d82c86b28e4d4a71331a658ca392347d3d0488da04532c7188b29a555350f35d42fcb50cb1dc21d7d05d3543cd211536342d4a9867a662fe8d92b0ab38c27c6794645d470cb012ad619c5d05333c878a711631a2287989a57858c3906d4d4a593f11a49cd30cb2faa28139632664ac9d94530428c99899a3622c6a8f31563dc718d30da1ec22c6910e2ae478ef1412fa609450cf2d458d1f48cb111f5e463a1e23c4bcad0fa284aa96727613e5f88315651c48d3327a28eb18b11ee1026b8558a12769582e43d93b09a2049a9952fca983513629c338a111a21e5793311649c719e606731c798b92ce3acaa8a128ced)
(br 92
(k 7 17 0x25645c9d9331d628c2ad1f1172c446cf712123e7182591f1471428b94d2f628c9992728a69834d21256258959ae458390ab3ac998e317e27cf30b594512d2f0c314545d2307bad630cc703ac8b4fc9d89b1c63046793d11721c638f725613e519da0d231c4bca109f28c25cb10b153427cb516722431c3711b45d35)
(br 36
(k 8 22 0x1563e8b51a623c4d99e3ac8f826ccb3cc32ce30cf1c6618518b13b4328c114729c3d916057d1b51c33d6b2764aca29624bcbe8810cf52c2c4ed09b1a65fa2e10229c998e31ee2c4b593d29a6684fce311747ca08a329a5f43ccf715133c081554b54d44d46913314547cc112b0c1504979332be5144b9531464d48b94d19e7688b94b1e62d4478e3276c687199b17e1ae9588f22e3ccb119b22e0e4a592b1d6214798690fa2046a8754849f18d2a25045393527a3dc998c10b135c9794d08b1eece91f19a59d230b29422569e8b50c23043a867ace23c7191f0f71124f8b2a1e24676840aaa1826b92131c54433c2c55125e4fc4d8c14acaa89aa661569d8959ee15e2ad1b12b2365f8b798e2c6554c69c616323d3d1553acef)
(br 44
(k 8 23 0x17d1aa52cb28f727659c6b91f1a63cc5387b19c34cd50f72ac4385393e46c4fccb057986778ad23e5bc758459e6509410af2829085586393e2843e93f15a1ec38c4596712e1f44f9864ac30cd70c31ee6a877a3625e758544810f6594a086128c505210a72427996a0b51ac34cad45c0459429593333c7787d33a59caa85a94e25c6591f1d638c699174d430aa69550f35e433d8d14d28453850aa20fa38c8d8d31e62bc9e98526a2859513532a758658c747c4d44bcc7594634c084d16a2764d56545c5947183ea6a7b99a12f0eb32d3f0fa29c3685d27a3dc639352567684391f1532c646c918d352c34d171ae1553b52b12f26a35d331333bc4d4918c733a47c358af156718358c32d414eb18ad25635c5aa7a14e4bc959462aa1566389f3dcc1)
(k 9 22 0x458cc8429da4f8b109f1da334cc8cb175305352ba33e27e4f9652ba33c23d1b12f43c7ba8e0e358c5d15b28e918b2a9a2aa3b43cc698cd196c08589ae354609992ba21446a5619e3b48b8e326647cb392f17e32a668ba96751d8d0a714238c6792b1222aca686196a1848103ccb151c2e8cb0b113e668391022352106a88f12b35c8b16259c769351829e8aa8918c130c30ca12361626687d0ab2fc3093d10216215691ace2c6678554e33acef0e30af30c5048b27a3cc3cca719b48c545350f74ac18e539551163cc4289f1223e8539aa14e27c29caf1a61ee558d515a3ac3694d28427d670cb1e64d51f09f14122c4687d1a626c1c88118e9087253f2a64ac9195d31a242b19452964d48d89b45c2043a8771de34c45d2b1c62fc6589f156354cf15e9589a90e10e8b88b89f4fc196438964cc21d2711b4ec504a3ac61a621d7d08f2cec6879a8a05ed286988f04a33c658cd25e09657917146908a382a9174845d047d1733c7b8f319a38c659a52fa9183345513e304b28a1276141484618d31824cc97923276a3af227e43c6752b12e46c11caf2424cc1d4e3066a42478d505d2fcef09a9965bc7b8d51e634c619230cd3bc67a9a5884f86090e1743693d13d31c7b8a3051933304bf26a534c084f8c12c4c68aaa5633c45ca13b489)))))
(br 188
(k 9 27 0x2e5a12b6634b18d70b94bc31d2327e0254ed893025343bd8515e654b2832d3f29a768f30bea7630655cef07b2a6b989d9aa1deea9812ea246ca8a993f0a73bcaf0eb29a978719e60ef2ba54d2314e3b4a10918af2361ed7313f4ecae8e362427e7198919e659521324bcab9950bf2e55105493b156264c729a276574559de246ab8ab876a7663caf93f1b44eccb2a25943cd8515a0c39533cd3f1de4f9672a644c9399b19558ca88670ea3bd611731b49e8768a94ec5cca98a515e2a49d932634568549e6674b2a5ed68b29951521654fca98a531c4fcaf1163cc51d8526e2a6919a10a9842a7e54a9a0da77865aba0b54fc698cb356674a98af545990ab8af4fcd599d302574b787d0ba142918a69962c91f02bc9f9ee276798eb1a632c604e319e54871827c18a38c9f32c54a7e449b324656c34ccf13f2644fcf70ee46d990ed0daa88719271e62fc5195127a28e2a4f716210a2bcb919ec2810e54aaa15aa595f2ae46ca39510f327c91a3e15715e4f4a597331c47db33122aea889f8daa988f93b18648c4fd530ed52c32ce319e314114f718527e2b4628b24bd4531a0f71aa5492322646c38d3b2a24f46184f98a1142a45b0e327a2c67bb5a15ec28b199e1c6569dea08a692f23e48c811891452242248f8b1889514624cb1de97856a7a152af8aa8cb5f4189810c223e5c95708519e3cc8b10e4bc4f91b14633ccb09f12c618c50b72fa3a8d516a152528448c314a2c4ad0a518434c5acf318a5c852852a3e6b8718a955c2243a8c50a97546a84594a1c6568b50fa2341c8628799ee33c6590a0cf2243e88d18607d27cc505d2d46a87195a2c833cb918423e298a51161e614c550fa15e5c8c311a2d4308392c418a8e14a2e46b8a910a32cc71630c344c7591b3bd41032cf351425da116a314d693d0b246c188852fa4085152f57521)
(br 196
(k 9 28 0x9d912958b71c65493f22e2d4354990a92e432c4514e6842a4ed0691d4c28c2aa213e0d727c4accb2fa368d29522968b844951514ba854a9a31aaa83698e508a5b3a0509171126347193233c9d89f98e36aca0cb52c9d89da7e1528d8a712b1961ec8d95529e5345289118622c579da28ea88c72ea142b28a5a8ac08a38638c34ac9393f33a2c44ed2f2ea112a289d9c6226aa9de1de4acc196f0bf3dc284b92a24fc2856518eae8a88ae9123b4588b793f06d604ba9452aa0892a2b0abac79173a26ec32c768d52a62e4478af15d35c8b8ef0a962cc2ac62a2b283a2961120f45a8c0aea549550b39129f8448eb51c5f4aa9750c73dc2911721c1ae548d2152769d908b952b082bc7699d2a4718ef2aa1529f8f73b2185990cb16aa68588ed114a2831a7ba7635cb90c08cf2aa29457b5a664992a2196c2a820b51233bca11d6124d48a394e38ca290213f14b0894fc6391b0c72e4a92a2a097b30a644509a52c659440a3e05f44b0531de27c678cb18e1f4368a9604184a529aa0857a5618114a8fa8a33a45ccd19d4bc89047c3592b1062fc65a821947787d0b13344d8a72244088fa8a35c6a8b51a423e44b2257521)
(k 9 29 0x15e47c6cc1474842a8ea234b295e57c15ec0a6a15ea88d688da6a2427592732a5451f18515f4858d09f2422fc9e91318ea9a822be4843ad651866b48d953226654be93d0d24bc919635d427a54cb291323652c919375d43ad5722ed08798c72a648c851272a23acab8ed14a9589a8af34a2149bac2246ae8ad89fac24d4ba87bb4a4dccea762664fca39c522e604779b52761dc1ae9ea82134c882dcd719e34c578a098e316779175f43b43b4d74d44fcbd8a09ae6586bb0a1da5047793516a694a9aaa1aeae835ccf22e2562bcf711729c504ed2ba32d8d0469962dc5c88f0af2fc32ccf0cf35c53a421211216042fc6098563465a82ce831a4f49a88d4849f9272a6a0841aea6949d96347c2fa2fa1042530a5548fa820ee5a93534a26aba8ed32a644b12a4408368549350af08d32c9f1867684f8959da5c87689a172308658af224604770ed2041aa27d5112f2e44898d12b3b4cf0f726a1967698e0769324fb3a2a6758f322659cb90b259c9b8c34fca699110226a34889236634ba9da58cae89a91328e7b95559416e30c63942778a392f26e1e69f9a126a1dcaea2e08f2a42284c99626a3b55531a15aa89651722a2ae8ef22e674e30a91ee2142bc4d057912678578c21ae5c8b798e17231c8991b2c6b28c6aa62968b827cd72aa45c7787b95259d3f09f9b11d64d45195e634a89daa082a43e8a10ab3dc892a22c22a4ed33a5f41ae58cb3a7e4d56507593e2c831c5494254c5f97d2464d4b94cc10e0fa5ca9613e7b8410ed2a41329ab22165285750ed26a264ae8850b220477a5e2fc3bd9d0c715222cba97d33a6594e2263dc22e2c90a1f45298a30224e2e454a7e22ca587725e25ea99232ce45c2248134a31cb1a3e0c55342248f97d26a18a46a820e4c28a548599)))))
(br 154
(k 8 26 0x181224042a6972b486289235c892d63cc3089d3320842f59116a25441b520fa084248d20a91694f4b78f709638ccc8835d4628ba282605471913023a8b49332865ac3e94f16ae485c94d28247cbb893392714ccb0a04e912b4aaa2ce5aca78f719e878d48cb8925f4a295d0353dc2096f26650487955133174e49916742d42f4c28ad8ae97a59d9736a1c6b69ad0a547c9f8c296e55cb90b5554334950b9104658394e4604588831123cc9cb620628b12d6ba88f94a1a64e8a918533c9986d2e44a8812aa175590b924c438b72da0844a8ab0da27c3193f09355434a722241465c8920d42e89c99a32cc88ce9521529e881164644d5)
(br 158
(k 9 30 0x1522e8b510212a2d4ad35a714504d50ad054188bd0930cf0d72d4409521029994516329c2b4c30cd1d4204668b51845d4b10b11412b4890d56b5491330a92b4308cf5a41526a8720951951ae1d4d52d21aec891f524bf9b530a6a44494535a684690635870b116a3f8ef14e6857535a0f42d4c31ae2ac549452e45246a88b292b48eb2a644c6a97d39a654368892462ac549c9352a084514929cd69a118a248618a91aa255551691693552b0a298148c24856b5a55cbf85d5a92aea991f2aa1a4959a132ad882d4af9b12debe94b28a58cad8cb2a644c5f5ad2ba4cd3902c86b902918650c24ac5b8b115a302504c5943162498af2ae5a46448d1125545ca9a05899630cae91620447ccd07b2745a830d691a45f4bd06a6b4524d5040a922f46689d12a714d0834b92292d48a4a4662caab2a0ead88448815341d41a4952f29c8a28bd32a274c28ad95e2d4a69727986848f9c55d42e5950a95f4c78810b2134349230bd1740892e43485d2d2315a96046585687997e654be87798633c638c506a32d79179724958a1a9a2f222cd51572be1aabc8ad3a23ace28bf8adb1e3bc6786917e57c65ace15ab6879a4e1e68f94f18538a49cc685d12aa08504798ea17abe8811562a4678cb18e24879995514354548350cf47c568c71961415d4e309256d631a5092d686a85a91ea692b5250b)
(br 162
(k 9 24 0x14b31c5c85c95a5645654721eab94d2562464592f0abaf2798a09d612631d890593342e4d308912410c7190b19e22ca91571d634c678458d311e71a7205d1525f579216534408d3062912588c48e312a57c6294e1ae678116548b15e4368412ba254618c55649c9961124e517031d41624da985102684979472aa2d4628b90698cb17e33c36a823544f8a73421529782ca72126638458892057918957c334678c516a1146a9cd32251c529b530a554ca8b945c314958f309f2e4879395651f030869b1a5c98112e2d4149b52aa2a4c482359d0c26d4b12f40652258910a348ce96b16a2165ac18ea1a462d458ccf1aec48aeb2227e8b842c8908948c4acb17240c258c658b148c9b93f13f5ac5ac215232257918d1ee1524487210b34c7ba5e1864fc959552be33c38d2f09fad64bc91a16162c68959261268b8d765454d1f05fa1616b42c9191f3cc5e52f2be2545e91720421e14e249622145c842872574214c30d33dc2a48156549)
(br 166
(k 8 24 0xcf11a28242c268611124f90b1460a43e93a2c44596f0af51c2dcc71552b49cad235431cb514a564314a09470855049f9530d251c5696b1622248b2bc35c9194715eab862ad22d25649f0590f3184b50b518ac08448b698acc857b225c835cc52464085b8d71a633cc28d52ba504588af1592e45a9912a45a42149cb3a272b685119d2c45b5591911a4548291aa554408b52f451ca08696242e4678ad1a631c468bd2663544096b19a13632c758ef0724bc408d526606b1a4878450524ccc30ad5546686515e4e838caa8af214a79a530a3346984599e3dc9988139231c6102256b04a35c4d98509a564778455545c8351522f42e47d29e184468652c4ae86a85910a2f4638cd1e62a4718612d549)
(br 156
(k 7 26 0x2f2141059554135531415dc675591e6b992633ca38bc8b914aab83090a2ea5e8575751241d9164e318a27c798cd35a2f4538a52b245caf1a12f227c5e9ad14a5651f1c64bcdab42714998cb24629457491af233ca39592ae25e8f8410af15524c6588d17a48ca39992b25a4be8cf504d685108b941554428cf25e48ca388d1723489195928ec2b522fa28262ada16a5e43916d5245d5890bc8721a4b1)
(k 9 31 0x124674bd091af22f4959261b42fa38aca8b269454d270d51743286d0fa4bcba8cd33a48c468aa947634a7a9216acc9c91555a46842c98d19a1744aab203e8719ee42c6b90aaa8a50ca1b40eb1e6428cb34238c218d333a2bd5517a2ac6786d0ca2344d02caaaba86aa462aa569172a457417d32a2c8cd246a495914a23454af2b680c61dc3e972114469952d225452959072ae8d50a21c68f83e9960d529c3e96d2045793a1aa216538f72ae5b46692315625e5c94121e724cc85d2d262833a618a714634c5e92e22c6988308f09d751de3525f8d71593343084501f654174d513e13454a920ba4a8b7012064cc8392f22944e96213ac484e8b111f26624cab91719e42caf93f28e13aa498d30a684e49996545d4e29a13226d4c2afa0cb274a936248cc485549d15512cc88951915d441858b5a48c8788d1e62f42686104ea92c6841085a56c49c936a68435c589526a84285a8c30aa2742287516e589c936a6c4c4a820c79e60e4e29773321628585aa2e114afaaa204d09b13222a4919895b4554591a12e46902545d28e16e14e2bcc31964e842a8212a5e4750b70eb14e4f8a09162045046592a5685688117e32cca85693e0a6458c712431c4594a1e67b8498c719655ce28b16c418634cad12a1dc4084289231c52a1612631c45c1c8a72dc438d317e2c44087d08b294a95543282945490b2d222d5533a644a796d2361369f8568926a4919492fad2814abc92f14e14a21663917214b48e35545a4b10a08af1c648c698f35e4b48b16b45e4c30d20aace8cb1436443280a5692544689d047d790c245c658abad2aa95a1962fcd48e333219461ada2aabe8b58812466a45ad631554dc5549792367c6b8569a631c9394f2da1954919e6557505f9a1554b985899628257821449a8233c4096b35ac08aaada05d50440b322345292322e6284994918a5c86594962489)))))))))
(br 133
(br 140
(br 150
(br 139
(k 8 24 0x4bcd317a6093109b93e17cf331614e1dc498bb47c29d570669a6294ab8bb2be9588993723c3ad5b0c131c3045d9de1ab3ac5c8d31de1de5e96610e1d65d8d3121294978b1226174639aa2261f47517f6a4458cd2762ccb39a61aa3cc1b8b9122c98428f32c222d7515930c2e4c70b39a6a588f0c74bcc3815a7e28eaf8ef2fc2fc6091d28e182ab8f338c474959470ee31c4bcad1de6d817c4389b14e23cce8c5176274f32b655c5984911644c5c8ef2ce36c668c73dc1aa47cbb95b1c69793128a1744191d14a4accf)
(br 118
(k 7 23 0xe326634c6390a1566294314a20c3a97a30c32c2f4625474bcbf0a305198e65875106474618e619659828ca536c75831d2f2ec27cb91162745885d0cb25e4ca564bc6299529a4c4ac91314e1ec418479764fcab8ab1665d44f91d13a34cf708113e0852fcbd14d2ec4e85ea3e122b29e608f2f51b)
(k 9 28 0xb318a28ea198e5843bcdb1652ec5287795a18245828cdb2ca63cac89313e3bcab9d61962cc5d9aa23a678959e628a1667992f1de7b8778bb1b62fc798cf1ee4185285184597e2ea9089f2562ccad18a55c2954d0db1f4294c72c212231c7993f25614d31cc50da2cc4f83107e6543486297a14a22961034594488a50845d43508b18e608cb0528cb1826d87d08a2745195716631c959320c55c4958bb33c304da92917a51c599deae82b4958c523a4fc8b1662ecbf10e116798db3dc6085f93e1373047991b34c2869f9d61326a85f8b94bc718cb0d32362eccf15f11e2ccba8b09751722c45d89110e4bc1a9472fc3d82d99e1e64f8930ba4fc27c9918217e3049790a3e879867932ab822cb189323a5bc9589f19e5dc7992f1aa5f93f17632c9ba3e1d624c64d1f1e61a6334599ee23e658a19461d6ab8e319e27e9b83ccf72f43148fa8e23e2ec2492b2c226c4c8d319e28c7b9b617a2ee6d89f4bc2fc658d3146b194eb5826cdb1aa0ea3549594919c9f95719e1b67b8204ef2425844f8bd294304668cb2622ec5c8bd1221ac5298e27e1aa9b96623631c658cf1aa1149b8a53141aa50d4951459c97869a4227c5e8db15a18e6095736a3146599319a18e7582ccd526277842b2a143525450ef2c6d48a18bf3dca71612da304b88a3a363e8a28528a72f49095727679a6615a24205b5d4ef1163a86798a0ef3549ba561aa598608ba2b2a28608d50eb1163546997ec783bcd551c0ea408bb18a244315452f4262a398e31a1d4628d513a28e23cef2144bc5142f4d511e654ef0c71de27d4708b315a107713e29c519472ba5ac7194318a34c8d8c119649831cbd5940ea60824c8528a38cb091e1f4598b294e4ac2156b13d50c2fd3f08b46c588cb36cc3)))
(br 118
(k 8 31 0xb2843d4d2ca4f4568c31b65d49ba862744dceb1a60b55353f2760671761f50f534bd92b14e2fc909491a65845c97a27411e42a7e0bd29253c89a9a2ecb28eb172ab85693f1ee43d8f09f17eba95909d1d69d89da7a978638851264c863cbd2261d45f8a72ba2546d89d16a4f49d9312424ac690b2a9624c5589f2ce25cb495914a4c4b18e32a64ac6389d27e55c629852da8f87b92f27a2ac4a93f16531e4cc2f9811861a44993f0d620c909b64c49d8d323e29a25ce346c5342549b9232765b49884b1322749e84297547c56a7e23e978bb1464cc31d650ea46ccb149133262a1842ab22ea9097d30a5b51713b23e32d1d12b0f745ca5875172242598911332ec23cd32ae14a8f97d1c62744591b0b188b5250f034aba584598c50b313ea688b1a64c48f8b927a0951a471aca0e3534912f421eae9490b54845998624222c43d1f25634d3b11f32cf3)
(br 142
(k 8 31 0x4fc9194731a6a8608cb3021d4d69672764ccbc953166758661243a8c331e5a53f14b31c998205d555c9d98d1166a8b89b62e252cab97a18ea6a7a2866350f17121455c9d93d137674c798123e5e43ab4a13f5d4c69a111633cad97d28e5e4a6b2a66421e59d4d5942f42f2a6aae7b84cca1a7a7986a8eb1463bcc694b1333cc7b90f28627e4f57519a2e450ccc96a2caa6a622f24c44aac20a5a3e1b4d533a14e5e5570cb50c518f31ee4acb090f22e1f44296561466452d4327a1a4668b127e6b4304bd23e17a50c7992b22e214778cf2fa5a5571960cb6642d4bd1626aa5223e614b48c5ad662419581252534b08f32665949d88f8c8b0a3dcc093b4ac29cdb04285d1aa8f8db2c25949d9471221ad1717230c5a88f86da864f450cd51662e4304b11ee5e8588cd5e4254ab8bd2c2b385e9531964ac9f97d15350c949891436048f9792b415a5e88f9572544593b2c25e47b86b3bd45)
(br 162
(k 9 26 0xb31765e4758b111250c6d84ad532864a84f98e2868f82c97e2562f55d0e3256ad8ad885534b59ee14e6089f0fe3347785e9762a69f85eaba09510a60aae1ee3b93b1d61828f95a0b297e608bd4cc69847c36cad1eea198f3020a718634cad2f43044891e2629e87b94948c3487714927e47c7790a51c9d91623e1b65e93b2ae34c77a421652e43b9950c1214ac94d19a294ae86918a2244aac20ad5745756526417eb4861162334568c88ee356ab85acac9232ba51dab48443c9994753c4fd37133081112b498208a246ae93216b4fcd30bf4f412129d432b2594a48c11a68f94d04ca7e6799624232c6092314347cea8995d45342057d11618d305290c217a8b9892ea5845c8b11122642f44532a295850672ae17a2766796625c45d472f24c46288f09930cb18591472ae77845cd30ef58ca39062aeba88b8ef2d62f44394d2ae2d4ad16317651d1f09750c4845d93f26e254608c73ac13d4fcb1b26534ab9751a6524b58cf29e4ec618569326586ac970cb31c6789915a294588999761de458eb182879aa11f2425988f97a4ac47cd32963ac4aca58b527c3dd3719623e2f4758b32fc2fd3b0bf4cc718988670bd3dc609291168786993221e3ac998bb2f6304b188b2ae484c306905fa92428a192626e5e85f8c34ac4acd312923c24c5ea6217a4a45da3e26e7186a92b55c5f52145cf3)
(br 158
(k 9 32 0xad024d1b22cae8c32b4249b117a25c4d8a726e5f9b658c9d82ea5697e698e309494e2d28f9961963553314608d96ab88c319a2e4d09592ca58c918971464dc9905d8cb2865f93326e1946293b1aa60854cc08771064a49d8eb46c5d8d317a304518cb0ad354b311f29e52c698cb2b251c34ca72ca22c4dcbd2667994d0db0bd4fc3cd4918a2ec9d91f4bc52d57079a9250c978bf05d8f3534bd14b2aeb285985a97a608d312f1e60f32b462aca55d331327b817147c9d97d35a56cb492216a4a9812ca28c6187530a8d95d1964cc419572420a3204274b3354cf09129a182354b293b30228d472ea176999572426382cc534c317e4a4ad26229a418b89222d6a488da3e3044bc5b08da3e2b5950c11342d4488d219ac08ca94d17e5e86189d8a3aae5689518217e5e875a9633c9984e96631c15a9d8b319c30c638b5a921a45eafe16a8f84785e95a09abc89723eb18a3a626a83554714747d850670695249d91f2b22f4489312ecef)
(br 143
(k 0 0 0x0)
(br 174
(k 8 31 0x16d26244c654b298228cc49852561b6a68eb0c355c668c50bf38c698b28950c1314c70a4a36778a699d29428c568a529a46d6124c5257526e11e9780d0db1241a82929ba3629a294bb9751a353c48d9517944cb1a5e10f1a6a49632265f44e8a5092565650b34cc48c4aac215a4ccb292b24c46d311dc59446d496045645fca18c311e53c7185fa5622c8d8b30ee4dc595750774bd490c15345355326217e909e6040a9ac883107d1049881c83e88f176248450aa27c1f42930404862a4209425227cc1242368510988ef304590f30345943505196a126798d318258843d2f2564fc918d31b6488978f35841491d4c10b21a4950bb860a624a4a3957594da94d24209477891162154ad08129a6246294a5e81dc1dc678952ca5a8c72661a55726443c6297518e2cc3149518214e6794f0bf28e33c309492b29984acbf13a2cc6390f2642cd4d14d484cb)
(k 9 26 0x19e18a484f71de214758d313e36cba8524f716b33cba8db1de2763bca513b61c8b2961761763bcd521e2144faae1de498598cf10e24c7bb6a29ebc86793210a2f4628cf14a6c4d19872964dcabb0a0852f5650c517a51c718d31b6524a593f21e5946aa5e32c5d4c719d1aa3341e95b2965d4529872ca4c46787725e4dc63b2a102292c69b5342244718db2f46097527e5886113a3144c85e8d2214758d50a49ee5580ccf70ee598a498e14943cb39312ea5eca9aca0bd38c594c752c668a78b325e9d8b59751594ec4f94b1464bccf16521e634d89855e4062679492d651c1dc479763bcb284d18215b13e719651660f4bd0991a461cc715a10f2ecd50a31824284f92f18e758719e6ab96a1b616a4fcab93b43c518ef2d20a3172638b31de4fcaba9648407a2f43b9872c6224ef1161a6638831761de5589b1666a84f8915d4354a49751326789798a08f5249092921e44c9d8912561ac989431a62cc5e9652b407a879962764bd5b05e8db43c4ba3625e4c49b8d53ccc3))))))))
(br 142
(br 148
(k 9 24 0xa1a1e5188b16634c9e94b07d2fc8b8eb0c7534484ef0a68aa47cb10bd18e17a308a595210a698690971de58834a4217e969aa25a6685891710a28c17a6a9de4849694b19aab86a96a1911126a92d3dc1a6538f721e2fcf30549aa33c5586d11a4ec8f94514219a354850bf09747cb50b56b45d069085224a69310522d412cd53044c41625f8b32ae21496ad632c2f4ef46c142798bf22e2a48f8d30a9534cc8c70c74b42d4bd1a132c4ec508cb1d43cc6596d2d2535850cd5942d4b2a362626088f90f22e19a5f8c11553125a85daca1854f51b18e3bd8f065a424c4a88c2a9a286b285eb220cb0251f04495a2a52d0552842d53d12169416a548ba0526089699a27a2f44f4a11dea284f56546d6b2044ec504f31d625cad89f9aa32c2de7997e29a9884b8c738c4fd0f065aae5042fcf347c3dc608bf12b3cc4395f1c632d1313d1ee8d84b48f8cb4fc5197d282a186a93b1d61fca691310e27c598ab24246ca0859cd52a45f8549162c4514bb0a1334ef0ad14643c8d8d319627e50cc130c21425a6695a2f4638c3085304698339de4c44c51b45c930ad25a1de2864b4ad14c3bc3d18205350cb50536046785188795ac2856b5663c5551f0644b3a7e4cc759632dea18c721e27c678ef5143bca18c714e33cd4aae0ea3487f1a96940d29f91f2c65149e88795a26e958b298248430453ca72aac28cf133146a19961822a5950cb1ee2968b90f2ae2147792d46cdb)
(br 92
(k 8 25 0x1521a6568b2a6251cb2a362845452d0ad4ec46c9311b55c9591323e2a24dc9593f26631c8b91f21e33d432141844cca088d9a64ac8b8c7214bc91f0fa134588a10d428c30cad48c2ea685992f231d211da18e43c9391723e0ee214538c727647c509de4fc1165e9310ee7b86d97627c678d31d42a4c49ad3322cc1a853a3e4ec189820da1612152d2a2332ba8a0a9a2a2188ed26428629c878cf18e45cc792b1de6b48527a504908368ca2ae8f9231da228ab8baa9a4f434842a862848f9511323042a58906d55147ca6b325a84284b4ef26e45c8f90f27e5445449096aa18ed1ee6a4b48d35544ec5e9212ae47c6988f98229ab48a1132a28618d327629c5051f029c851525e8ed1462ec5a86d0a9514bf03e97a3b85f85e8c110e5e4a2ad6284be8851a61dd530bf27630c908bd27cf3)
(br 84
(k 9 32 0x6b6a48527655c4b9951626d45689919e32d410cc92aaa896842996304c0aca1434b46789539a2c2c29b534a4acca8f304a4fdc90c73bc2c2baa7a2aa2c25c44b4ed15547d8504d50c77829022694595c91662641c99527a228d484caea45c3cc8b34a6543e90f1941942155576432cbaa4227a214b28b0a5a50d1b089116a685d4ca98d2fa214b28cf2ae48463b525a8968f3284166b089929e2d48b82507249c9f97d2ea554589aa13f13f5d49094b25a0cad28a99e661da91751e6aa94116545c594b511b6543e81107250ca68d54c4a28ab829d6519d514448aa8fa14eba9411626588b22e17e8d832c3e91b214baa9a14e1f48b88b2623285f90f28c214638953b42c48f96526417e4a8a711f5149091b29a282224851654c4509e613331c5893135455c4a93b13247c3296510a6786a89d98e77ad21824ac5156108932c515691aa46c16b47d3f13259c5d51712a28d4312b5344ec2251f19e5348d8cb08944c32a8230a55c5e8cb08a46c6a8b34842ecef036c5fa8ab096924247cca8953525d4b2b1a05f90a28c67aca254149950fa5046aa62262534638cf2ae48c938ef256674a2921142504b562450c2364297e29a28c4299e17e4c8518b61a64991305f9b68f8428970ce28c418f71361dc938ab1165f4ab89314229c599e62426388f84c87b94e2d4c723618e6985a92333c0e53113b1762d48b35451cb384dd3336c6a84c92a1aa908b10d56ec4ec33cd508a9e89fa2624243da110f20c59c589132ea4f4a794124e8f8539131b61f4a132d79)
(br 76
(k 9 29 0x2242ca6393b19e43ca79175c4d69b52aa51c5c495955254a6856a821145a8d9893a2e2aa959472462c2a08ea12b5858d16527c2d460842a5a49ced0a112a5987b89f8b5a4e5f8b896b47c6790f5441263e91f31c952ca55ca7829c6094131d3f1162c2718eb18617e5884092e0816b49f29a17e29cf30c743c678a2a2e46c2546591b2ea3546796612a76811f4f53f2aa1aaa28eb296b59672a645c5949e953256ab844ac23b423ea29552ca4f4f323633d850aaad62cc9d863aae35432ca12a216b4f4698ed28a52d1f1655345550f23633d715a40ba58496ae22fc9d98f0724f45a4811892242a26a8da0c4354a08812543349e8cf46cd49de1641de35ac793d1a66a8598c346c205810b317e49c8db0a1c64ec9ba8617e31c31cef47c31ced2ca33c4f8b58ed0a993e5f8933cc31c879330c7354a2827d3f1da28c8798d0862cd7129a2d6a096109f5446791b366658899372a6594ab8d52c246d471710c732d235e45045552d0895442fd9d0cf6044ad532d224c878f705faaa17ea095115521e614cb19e3551f06a8a3224598b531c18e448b14dc5445ab520952aa9f87710a46ca694312635432cc75e431c968ad58431ca8aca2ca1aa3cca38c147c50d4119e8b86d451d514b44a8cf16a5acc791b3bd99)
(k 9 32 0x2544f49f9310a12c4d510a0ea4f9650d555c4c435499a7a24eb08ed04aac2a28584c7284284b089387f4f55709897ea091b32c5845953124255d0f04293121e5143e94132c558a147c53c9ea9a17a23e598879174fc634812424f44845f8934ac254b293e24245c509da7988d84a9aa2c4cf025cb3354214cf18e47c5d8cd3bd571aa30c678db1c63cc8d95b29e694c094d2ea4eca28cb2ca3344fc878bb14ea18b686528a408b393b2865959d0cd1432555509393e2e25387718e2ac678b69513551f0d51f461465455171354a10cb04a9e632c3048101a1942487690a8f88face12ab089594655431cd50c11f4a68538d530a5089ea36b4845d4321e5347b8cf18e2ac5d87d2aa286958b127a9081225d46d99528a29c3286b23633c638ab11d890b59aa4a99911a27c5887d1692848f9a91767785912109f1160eb2fc459b61d68f91b2b41965f8ba28c29c5f93310e2668d8ab23e778669ee162678aa941102a686d9211de5d8a287b90a6385889519431c3e93b06d244204a135423e568a72c21746a94327a79af2448b5)))))
(br 144
(br 106
(k 9 31 0x13a51c599431e62d412c91a562143e8a39de27a8f8b5aaa23e51d9908d5145a4930208b52754d0ba5c42925e8b33325ac7789323ec689e8b26d4d08d20b51a4a284689e8d25e8591552b44f5852764b42aab58ad16a8f84eb020d22e8349de5a4ae8c54a422c674ef5e417e4f45f8cb35a2ccaa8d329a1fc492b42283911a2143e97903dc9319e2c8a317a214438bf12e624b50f72748b8955246291f2e26848105f8bd3dc1a4c728e8980ea1ee104bb28e53c558f321e4e8c73923494517e1844a8bd27a6b4568c53425e42ca6210a528bc95523e0c42d8cb28a5344b89b25a134362629792144a8a513aac8d887b93a23c5e8c716a2560a75256715a53cd89432aa5c53d1492b28f84e971392574b4a2e022898b4b6a2d2d084192b23e4b4aa8ad2262b2ae86d26621e778aaa2e1de4e8a54a445c5ac2c93b21e294645554a4ba894ab22fa6c53329a5743cc14ea491a0d4878ad2b21144a86d2662149d16a5c44109689d12e44c77b1a1ec5f53d08228a3689516a43cda9a10a45a4a392f1de43ca691736a4eca791f362684e495908b624228c717a2d53108b0bb34c6385d86d2d47789e99e32c33c638cb4cd792a429c174cf2661dcba8ad29e116a68918fa25cbe9270958d25a83e8cf1664acef2f21e68b88f8679de48ca692d14a948368952f21848b8a55142d23a92b15a2cc1c91f28e5e4274a926624c2e89524e1853d15744cb1)
(br 86
(br 92
(k 7 20 0x33a6044fa824f51f0da1945a87f1564bcc2897a8a17936d5705fa824fc779791564bc9589d2145e45ea6227ae4849d7d2f22aa4fc7ba861fc5591f11f4bc9ea9226250c97a763422fd1b0529de45ca293f35255c9e89f4b425a1dcc31a62d54d)
(k 9 35 0x50c618924bc7b8d313e24c4b8ba97e5ac28d57155204d2858b0a3a88d0da25a429c91555e4286ba92f3b4598a192f2ec3b4cb1751949e8176768b110a26c3b49709a764e8892234c89c92f24f432a8a0bf34c9513a01247528245c309a135aba92f2565b43f8cd0ed2944b5452fc22cab2ae14950cdb13a0491d42a986282cc8bc943145614d49990b223c9e9492ec28628d7913a2ec4088799a6845292d5544ec6688b16255c4e92a28a4f4aa8bb0f32941da5f8c32d63dc71af244cd31430ed47ca087722623e9e8bf10a4b4cb2242ac50c5f4ed2043b96a28217e17ec28cb27e4cc5e8c325e59c8b9a51eea499936a294d09711da8d847c7993311e5255517643c7b87b89f18536c558870590f71a64f4ae8db25e1b4148b51d48105a5f89798616a50d810a712e6593b03345391724e0d45a89371434c5d2046ac8508154c2fc2d0821444682a912a28625432f42ec4b48f97e5284085d2761e6698cb0cb5f4938bd246295b50db24e1e68b895a1e3dc5e8c8a5e295570611161ac4f98512e2143295d2fa28a528550cb34c5752f0ea143514bf95725e5752d12d10a22c2ed490ba43c7b8b31a92f43dc5eb22aa8aa891a8a2cc5e8a56d44906d112294225551435e489889b521e6ae85ea7a32cb112d04290223e52461aaa274448b114a4ed4311a7782fd851de2151b4a44b45d8f729243c214b5094986cc89ea76292698aa97a16a98927196a6832c96aaa4cc8b92304a504988932fa1747695d1a65345e8bb27a2340e66980a54322cae93b0db17e8b82e97a5f4a69410d33b44bc659312864295705d8cb114b89570ee504a6a5a11621a8a28a368aa93a28a5e57507b2242f2428aa93a4f5a90a717e4a85d8bf2cc36c428932d4a9))
(br 121
(k 8 22 0x17a2242a97e4c4718651272cc5d85f8bd2b2ca8cb1490a50ee4496230c6687505e8d313630cb48891c624a8a2d49695723649c558891665484f91627427c6197228c2e45e9ee092658196248bd47ca71b52f2275315d443c8f91319a34c9592d1962e830c878a717e5a8b91463dc6591b13a4b4514878f723624c2e88d2fa3ac4589d2a423e4ac71aaa28c4b47536a2d4549452f42f4a292d2ea5a4bc9311122344a8a513a32ced214292988a52b63b45a91b27e2922d4f75342fc5c93f15632c598c32f22244e8b51165349494512a1753d)
(k 9 34 0x50c5153f15636c2c46919e32e38cef24629e6a4538bf2ba5d84c5433dcb18988752522ec5c97a0d2698a18e34b41c6878a38aaa1e20cae86296a2c431cbd2662cc5d8c316f36c4b9672be21e7582c88112a18a924bc9d84299e1dc9384bc286aa96334649c5397b26653d494ac9d8c8aba34ac499516d6142d4539265d44ccac8a92aa5e5311892ea28636d4d3b45258f3dc4bc629271ee2ec7187727633c9d0bd34c17e7b8ef44c2aa7b8a3a5e04292b176a0895a9aa49a91434a4ac8a1b12778718ba2aa2ed1318925eb5854a6227d2d28c30c29aae9470fe5acb39852fa4cc53842aaa959ee1764e96d2ea2cc6184e9c61ee9d82e92649c6784bd2b3b430a77a5a5185d8ef44ca285527eab85a5754f44f42922c82e4c524c948cd11234c5485d99e1ee5e8ab9312943497153445d750ef2ea43cce8a93122481249e8d313a2d5491d42fc314bb19e9683b4e31493bc8b97f19e2ac5f9710ea4288b82fcf728638d3d51d1b05a8ba83527c538ab1762c6a189d23625e3b84bcd327e274459131663b54f039a5e4288daae479852da28e4190f1474f495a3e15255412f4acaa98e6295d1862cca784fd551a625cbd0c32740aaaa84298a124768d349c21454a6210a5646194724e53c3f97912e2cca18a91a6a284f96218a504768c319a21ca78b126225c5d09f98a46c4e94f26229cbb0c520c4b43b53f2fc43c2c89f13a46c7692a12b214a28619c667841a7a0bd0ed12e6285eaaa504850a750c2f52f19a2cc5889d1a646c5d93d47c0a921430a8a34c2f4ed1763344e895061174ae8c362414629c9f1662a45f84f97a13e5891b0ba226a68612864f4618cf5d4cb))))
(br 148
(br 166
(k 9 32 0x1aa958a510a2d46194b30e4b46988b0c70a29965d99e1ec2c64bccf28c358a891e11e07d31ccb30a2d44593e2664b55512b14b31ce30629c54acc109f176c68a28cb29e26e999514c44bc5fc9f44c4bc9b92e46c61460a4e256418f315a2ba29258d672f616c348930bd32c146658db19a61ca89972f63e852b3a52c27d330cb5fc152bc99d18a354aa86930a66430cc71572f452842a6257413e9f98713a2a46787990e1e6a988f18e508568519823cca998116521c1f5671624bc62a929b88d833d312d44eab62aa25e6295b17a29427cb509d2a46389898218432c514db4cc31cd54ac354b298119e13e5691b1e645a1e18e2d43548b106554938f315a9e8418aba6e26e304568f311e1e63489311b2aaa082f9aa27ea196752429e504caa929e89791b0bb2b4798958d223cb3b22082165130931aa43c99aba28a214678c71aa50c8991617a13759d4959443c569431e62ecc69452a65744588316616a524a0a7abc8a49330fa15a9b913224256998a4aba50ca091314953c9ea622265752d3dc30c18650829a921e98518a3022b8958ad5744cd4f10f56c574a50c323c2b541061b0233c628c709fa929589f1765548b13110a176628d546c3dca4a5e10f266575491aa60830cae9332b4a48a593e4dcad9554b42924c4bd2aa3dc9f88b13a36ca288f19a0a523d2d19e21e638c21821266a93d2ee44c5254f0c150428c8106125e3045d0c1564214db0452942aa3e8ad2a44ad4555cef)
(br 150
(k 8 25 0x5fd2f26e08556c8b8691ee61c779450bd14b11f5258908522436dd90856c43bd5d2661de6a85d4bd550a35b432a315552825b4a28b114a1b4ae8a91136242eb3a33a608644756149e832d570ef304832360932c6a484dc7554cb393f182505430539374bcbf9571421cc5991f1de3dc6088b0bd0619462a4a28cd1822cc529b13bca48e325e58c9f91f50c524ae8d332c5249388b5041672fca31de2948b95746c524af85f8ef4dc97a662aa36c9b8930a732c2951f1164f95a25e6194126617a538c12fe44c9b95a2743e83291226cd4855c6d95a3a8d4b4a18e658c50a192f36c508cb1452a44f8cf22e31cacaca053aaa779411122cc5489f19633cb28c728c2045e94a18e3dc31c5491f4f45f88b35461c50cc122e50462b0a1de2828fa365d89b84dd4929c9f8599861eea0854a5e17e998d591332e654418c32b629c56cb32fe26c71827cbb1521b44388f1669b92745cf3)
(br 158
(k 8 25 0xdb1de58c5e92b4fc5941425ea8a7b829cbb1de1845e8cd55c3bd5d157554304182569ee3343fa9617e758d30ad30c3dd3718e33c9384582fcad19a30c5e8cf2d51b0a70ad594ca854aaa1b65a85d18e978778c11272aa20c5d8c71de5e92b28c20c594bb31424c9593b14214eab89199e27e598539a619e8f87baaa2ae41898a9627e21cc30f746c9385a91b166174bf1553ac2249f8ab9ee46cef0bf0f72f42fcef14230cad35425e31c598c10ea24cbf89d0a908a3545e8b32ae9f9430a33146d869aaa2aca7236174cb16315a5545da821020a12ccf725e49c6186092b29cf3)
(br 162
(k 9 30 0x2aa30c67c5e867aae2a46d8c30d618e778778c22b2c2a561de1665f8d314a36c9395a21e3d97911e1593545a94147c4ac9988d24e4084ac32cad85aaf2a494129e49d5730419647c458b55241e8a10b2644aa98538c2fc5e8d50ba54c43d4922e33477a6208b3546084684592e33c5251730256856a562e8c706d3544508d182d88d5860976bc8638cf4cc0966a89f95a31c8f96a18215a3bc6d8c71748f14e30c47c669652ae4ec5e82b45d2ec678c22140780c256a9236cac8cd16229c528569421422c8d586a1489985da921de609631523ac538c31b6418609635a417a3bcf723e256ab88535e29c718c71d64fd5314929e3562765f9de15a8f8eb11e38d550e31de2342ae6aa564ec42969724354a498a15a31c8f996a185f8c1028559354408cd1556246d844982959792c64c55d11f05ea6223cab95945c878cb0b390a26cc71ee17a6253f065976a18234bd1952152b054a626a8aa9692b238c479de2b2256568b4a62ae89d8aeaae47cda9512ca644890989421c68f93b286bc832d3117a564c10bf29e4ac34cad10232c678699172de8f89f9de60c1828ba861aa2b460860a2e1748d0e349c50c779ee4cd494bc2b25488911f164564810bf53c47d2f1964c46694b13f4ec45d5709714e8785f92f0e3564b597d18223e87898a96a48be9572b23346a8a52ca2149d88b3dc4c4625495745ac9f88149cf3)
(k 9 26 0x18a95b522242c97908b982898a10f35945e81429baca9782d8a133a2a4da8bd0aa1e662a6225e16695b1219d2f4234a1126528568639824ac3085519e1f4cb13f1e616a95b0a18a77817a2a4ad2b63ac7190f0921a477a623cc6598518a33cc4a362fe2849d8932b665c778b68aca9254c988b11a64ec0f4cb166112e1897ab622d2b2962622cc4ed2b2fc014bc9312945445ad0f20c4cca4b1a2568982fc9593b2f23dd3158c166508cb53c284449310b52a46592f16645c5295a13622c8b8539667985f8cb16619ea7a366a829c4dcbf6748f9172a610a6d926568a92741891308619c43c971272fc628958ba50ccb0bd1b63bc5691e31c17e6595d58c124690abaa231c7593b2a645d8711634c1932d6614b2863b7a5dca313a334a585522e54d9d0d27b8545432c645cae9270a743cabab631217a1b65fa922926387b89d2a42a46391229269493b8a4cc4ec99b62146a787b8e317e2751704d8c73dc538a4b2a14e69a56226ae87191f1961fc7b92b1a61b65185897a2ba528408c221e524aba4e00f2f4699524ccad0f70eb262b59772b659cb49af0624ccae8aba261ee2b44389f142218668aa1d6478c514927434856a765648f9de9782fcaca921eeab86915b52c9385096618a2e85fa7626645cbe88b1262845995724e548939962a68f85a917186879e618e2921d92f4a18a129255c54ad64ec419591492ec979ee29e758f313332c15a9999327647c7994f1526985e8c722e938308a92943cc6996616635e5e85d15a15d1f49314a34c5a83090a225510f71121867793a22e1dea192721e2948b35555)))))
(br 152
(br 92
(k 8 25 0x143096aca2b45083510a36879aaa10aa68a528a10a22e56449856a5a44d650f347c3e95505f9e65283e96a1b63bc8b90f24629496a3631a594a32a4528d33cc598eb0ad12c4997529628e899230a13b42b4e305322c54c97946146638479de28a6d85552f0d4106b293b50c31d4d1434b425a568ed46c1d53d2f44bc4bd470ad3b409d3b5653045ac931450ed625430931dabe8aa9895645654b1475d44bc4994547c296594769e647cba89d5b450d230c531a754d69652ea694938cf5341952354529a184508b50fa1d45155536c2cc228752ca2a424c8518e3bc2b5230da304a19462569686d8cf1e616a878ef46d49)
(br 84
(k 9 30 0x32cbe80da22c5d205451262ad890cf504ae9ad2fa564da9131461f47b8599432942f4b514531c8d86958d18210a65877a5a664a4a9a26852465a9a574368a50ba2d4d532a0faba8bf12a0114bf095451962ec678d51553dc498a314936c24c6d92a08a28e1ac3d8aa90233c8511a5744a89315528c7b8db29c10a8ba261963547994f1492fc558811821b55905346c32c799b74b417e1c8d519e46c5e8ad2d2624650851b634c678bb236354a5069236254b50b525e44caea9a28a08d1ee2fc4aa5e36c678a290224ca722646ca08b514abc82fc9790a2ec608bd1b62943288d6a44582f5452824cc4188b1b625e5e48d0da196428b50bd29436c930f756432c528b528c55887a9a33c5655d1174b451c6d8f347c5751b13f2aa4b513135650a68a6982b28cb2aa5745988d94a03d3dcd50851824a93a2c62765d94708347c4ecad097a3e5392b127056a7e53ca194d31a9999614e2d4bd0652825d52d0cb0db2ce3bd2f2ba584a199525a22c9992b5153d)
(br 52
(k 8 26 0x19651ca591724e43c4299d5f4a295525e6647691b1e65045f9950254d527a5548d8db13aeaaca0db17eae85d2ec5749d9653046251f0254973cc638c50a290a658bb11604a174d509609a3b46590231a096b2aea1aaa583ea82102ae93d08b92a27c768bb21e3bca5afa2aa174db08baca6749585d2fa5b46a97521e6343a95d0a74f46d9821aa4f51b2f46342282516a0e5951aa53c6d99d2ea27cb183dc5fd7d45c304db1e6b290f256ae86292a175315c91472845956d095624254b298d5545d429cc539a1f43158d16a04a6086295646c9190a0c525630c8b98931c4b88b32a5745d8b32360812f45d8b33cc5a8c20b355453cc1274314355551762e85ac851e63054114b18246c6a8c74b449c635331e632c8d8a7a1e594b58e353423ea299518a2745a8b793f4bcc693312a3dca099d2961a63cd2714548c1e6a2a566643cd2d0815743cd550cb5f431d4d3b549)
(k 9 35 0x17527e11e7796a5352f040a9a8d92b0a33cc2d4d51172b418a7b96608a184d308108f2d4c70619021fcb58d318e3b4a187d36c2b47587d1da31c6a9514b414e569961de1e65985aa5645c7b8bb14d25e3547b98a0da214c70cb2ca154db2843146594b2da28c9d835aba46ca68a2a5a23e6a8879ee2d4c111f0753043045b25a3545185691618aa189b0b518a428568ca1da3147d15d46c4aca280d8a34bc6d856a5a22e7984295647c3e87b18410a568a31aa31ccb2fc0b6166508950da214d50ae98251c87aca1aacc86192b1e653c5f8bb1664f4c6aaa32a3e85091a13d594cd0a13b42f26aa9a0950fa154ca85d31a0948f9991c66086510a5346a9472aa2357509d8c10d528491aba5a83087523c8f8f314e3b469a5e0ee4f8b31162ac4189316550cb683d052c978c2a89c92b25e4ba8aab1a50c8507710a16a5ea9a10a10a204bd29a6581a87790a1263a8b346c10a3bc958c22362f4a194636c2f4d316633c6588a0ad554598ab0bd5344f8aa1021991854d2a21daca8f30ad5d4598ca2a25d48b89f18e3b52d1651b417d6ac8134a1b42b5272a615aca8ca8ab24e5f49794b2f24ac4f9e6a28a28b51742aa2d48513e114ae8751da174248fa12f1864ac7197d16650c69a8a1dc4591b11e3bca68a313e33c639592963dc2686d2ba1d42e91a2ca2d4d502fcad0a332c4bcab28615a6d88b16646c4785f9ee308b298e33c6a85d25428aa18778554ad36c5e8569a633c638cb0855652f051aca798b192d5344bc5512b2545951b07baca31cd5284176978a18835948796d19632a8d9271450ea79842aa628cba8b2a9a16a958958fa4b453cb29aa28a4acbf927254c152459))))
(br 164
(br 106
(k 7 22 0xa319e1ee6295f16651c79a5619e658c6ace23c27aa395f2a65c458d612b27789e8f752c0b697eb595f1864fd2b50c50cba971166d182f46387798a9589eace554598f328699863a5e28e4bd1b1610a727eb589597e3bcba9810ee23c3d95d4dc654aca4e10e2fd1f1370d323e5f85899e31c51cf71473bc5ad2f45c19e3bc449374ac22cf728659c4792f23649d4d)
(k 9 33 0xc328c3dc77a3632c9b8f32ae14693877a3e12728c9f88b3b4678938c31de1ccb593e0eb26e60a2e28e4f428c459372865844d8733b4c712217230c1483919645c2e4c11de14e1893a2561b6bf961156ba8831361b45f9da284798ad0c233c7b875b1a49c4ad1704487693e638611722b53711f2565ac3b99519e1845c92f15a22d7b0eb25650c9d13730c1d6568ba917304bd9de1da36c8b94b1e618444838cc71965486d93a33c978ef0ba3dd5718d175275a509d1273ad1b067a563bc5051b0ab30c509a528c30450aa222e4890a4cc6243ac458759a68f8c31461da22d272ba1d636c718c30854dd1705189f17222c5d89315226cbd31c5ecb595b2da5dc938b312255cba8db17257c478c725e7b8ae8a315a4ccef0ed1dea6aaa1da1613b43cc5d05d194638d59de5485e8c69824bcaa90a32c304590ed09412f624ed284634390ee33c308b91220458349821dcd2b12229330c2094ce975122588588f704a2e4ad08572468cb5aa20b11527691206d10a768650d412b1e632cb162448876912112a893326e3bc550ed1429e845c650bd29c5ac851de2b49987996127c2b45e9ee22e4cd2f13d31c2b4550ed27a5ac8f0449da4cccb1911332a43508910a2f4610a99e63b8959b715a32cb795f2ce55cd18ed26e45cc309999667ae2089162c498d16656cb395127a63c5d8c333e4acce891142256b5893044ad65689791f36c2d695a6623e7787791f48d9551423c3ac5d9822cc5c45f8ef2460e4a088f13a228349860345e8350731243bc8508b9d6768779c60a73044f98e17e27c7584798e25e778f62fe6784bc9f14e30c679330494f4cb0c1166244b104f8ef19e95a9a2564f4f7047a863ac6785fa5e18e6589392f38c5ad371273cca30bf1373dc8b8cf46cc5))
(br 172
(k 9 41 0x28e4acc70938519b50f626d554bc4798e2ee7b91719e3a89f2a23b414e27ca3902b28832ea1863e94d0a12ac2e8a899a514214652640cd2261ac3b92f1c621cc7284c50a71867982d66a8b2146619160cd0519aa194429515c476999264bf09e8992a26a96627a08ab093a2ec288315331de61c718810ba594ca93d22e5044c862b5206476875059334764292c2274911331425282296205388f1b631c4f917113314718b23b4cab220a3165d91452143153704f8b2188408fa5d40c5204a39515c4c683136a6549b96d27ad485102213e20965162274c112b1e632ca888b1823526441562cc5d8f3284551648b8cd09a594b68b11912743e86a94a0b2baaba0811aa13e628ed28e18a7994d1643e83aaea554594110d52842e85528a194314850ed294ec8412c22c44905190a5c8664d69322144ad61176244ce8c50592c22cc8f9aa1f423c9d1452c42848109912f3555d0c51994bcb91b41a61ac1acc727e22c5da3e27aab8292c25343cc1946b2aa2c49e8bb4dc67d231a910aa38608850a72c4769951461f44ea560d68985090257419e244293222c44988509f07b97e798d6204a38b929a22ca506514a7789f9910c729c7785db0e44cae889aca1de8f8b1354a9)
(br 158
(k 4 9 0xb097124e6d8f72363b45ea82314ae8f3)
(br 196
(k 9 33 0x2567794725e6649391f0bf12b644cc92723e448ed199214b294503d25e1a55d19aaa96b28e0b52b23e31cd50ba099554ba84a102b685086a142b288f8ca48c2da134b591255476a8a0914ac5510a23e0a3896958c713e44849b5a2bae68a10d5214c69510ea182b287d0993b46d01632862591644840a3e31c599aa3b44ac551de734ba8350ca1aab28120a1ad655cc691b0fa30c6dadaec8918c71023341aab5881644451750d51b441055445264224751de30450cbf29a594ba844bb22da2083523648c328550a4644b692b10ad4ae22d60a19ee959023b48d8db2964bc2051f24e5b4a699528a1a48b8c76741822c4d68cd08259c8d8252d6284a69a910a1a4594751a9114ba9555c42495d0a53bd8506d28a2cca1975504214b904490a1d4ba832aca554ae8a508a718555431a627c3d88f25e25e8f97a0d5644a695d2ea46c918aaa3e3bcd098d1da734b284e90a23ece9a924e6d43b4d49416142e244b0210a5c8a52a415d0a9294f72be36c93a562eeb58ed0aa8c74acd28ed19a65d3f2964bca09170bb1da1523b4891863dc4c91719a54545051a5632c33493a7e534a587b8ed504505176144ac529721521dea197a46cb2ac216545c286b293217e7685698627eaa869276534594769231522955d0a50db5947688a17e3dd510a53bc584a692f2e40da45c638b90a52a5855041d42b4a95d4092528c714632c608691665e8638f731a684599272d63bc268610ba2ca2a6b08770c249c8908a47c528bd22e6a844865aaa59c518aab022e2d485fa5e17e8f92729a3bc112b298e2cab686920513)
(k 9 29 0x5945284e9165756132a7643e8b0b0a29c5ac4cca54dc44c2e87d554584ed022aca174d08ed0dac88b28b215a508d528a2c4226504ca94518a674aaa5e1f44194711316528d431431b448d570cf1de8d89b9825c8b282e8db44c44c8b1de33cae8cc94e6143e8b2a3648c588ed28ab883bc44c6b246615610f35346a5a11456442a8c328e204ae84eae26042c4d51172663ad1b1a40d489aca184b68ef3521d42149d1621de509950f349c10ab0b020ef284918651dc2a4a530a2263cd511612262cc5893e51d990fa14a1482143aa262c854a8228246c369632e411330c354bf23616544d4366454858a82284658cd2b499033cd4941664ca8b10ea294990798c725e8b8a72ae5dd5516514a315c92a2332504629753922a4a19722822e24c96b6141f4504a938c5c4ed28a8f84cc34cd51721324ccae8da0cf2645924e1aa32c4f8ad1622cca30b93221b45896b2c2c086a9221aa348bb18ecc85543bcd50fa45d613923ccae9951622e4a90a95042a850cd4977264b58490d24eca39951e6504ab8ea08a2a4a188132a124ab8bd282528c118a5152b0b28a51424ac5755515d3545746592332a304778fa1aaa18b92a48f9450665131da1645d51f32a1f4a9504b683cc658ef15a1f4ae95246cab8c10923aca29176142565c92f32a32c799710ca574b68d50ba3686a9020b28da1162aa63ae21561685d1550f41b41b4b08eaae85693e274328aa8d52059928a294990c29721546a8a554489))))))))))
(br 135
(br 140
(br 118
(k 9 31 0x692860c51a4f30c54fc2569d93a1724c89094a6142944eada0992fc958a72263ac718c32ca55cb693f13a59c678d710231cb51a52b4043a92b289f2b24a4c28d72d4488a3256484be94d0a691616a909861866385527e17e5289d2142544292b06190a90a361395c4851722749f8a526a0d66b84a98a56c9998d22e2ec67a7610a6382553b5f42b44d0349654ed8114e664c295713f27cae96e2e21e63492913b27e654c289b14e5849489119e2ec4f8b918e2da3a0b54ac5352122e3ac6d89c98e3cc588bb1725246b8ae91713e12a5b8f331431c50c6194646c5b8d726636ca484e9ee286798a6a529a89c84c83a5286d8ae97e5246b95a14a33c4acc516e2646397923a35c99b2a11726a2b4c3916564ab88f13558c7994d1ee44c50d330b746c4eaca4983cc2e5350db13b3ac798f714a9c97e24436cc713a35c2724fcdb28624cb70d746c3ccc547c27c186428f31ee35d4916e5946d8c71222949a8cf17611e5c8b1132928458990b50d66d88f14617e9283d8b1484a686d8f724a474c70952dc3145193e18e36c9287b14e26c9d88933c3151b12129a5284bc7b14e55c8b91d10650c518f71d6568a68a71355b4be91d3322b418832899494c297227424a4d4719b628c798cf1063144e8b50f327ca18c714e61826c399b61b651963122314588f714e136678a50a518c9d8569261268b94313a20cd7075122274bb2bc14a30c4fa5e0923d8bf0a220c538650b54e43a89501c9024286d8bb2b422e4795d32a2ec6184e48f2d45f8a7143484a48952a679824b0a1f42523da3e12a20c3287d2ba2fc638bb0f712e2545f96a1d4538b20ea1643388513e5949485d314245350db1e623c29a4898a574369350ea2043e82bc7b9e61f49f0852543cc5b53929c44c97a4e34815aae98616a5d8bf1b629c328578bf0fa5642e935254b1139162146a68af15a5c85a87992a534528c715a24c518db2dcbd)
(br 142
(k 9 29 0x3ac2765f8bb24a4bcb394b28623e9985f9d69a94713f12ab29732524c4c397924c4d94d24a4bc5d9c62142d44f89b2e22ec9d8609e6578719722b423e7984389a96328aa192929a27c2d47d23e7193f15a2dc595310b14ecbd0bf07b97e38c9f2763cd130f713123e38c9f15e53c9993b33423e9f85fa6a6a89f93333c17938c9f16e17a7985399e0b74fd330c21623352515a17a1d64f92929a494c10a74c4a799610a33c2b4af0bd32c948719290fa55c9d9131964fc2e86b132224c10e33acc31ae0bd23e32e4a56526a15e928a313f604e30e344c6b8bb1aa2864bc5e9962529d8b731c3342d4588339310da25cbd12a27cc124a604568d52962dcab85f8e31621f45b84d9763dc3588b252798a195e116126719d616550cc709333c53c719452ce51c578b719e15e758ee2869d8948cf35d1714d0994e44a4d530a2b47591f28a4d44fd331574942f4c79332c656ca298123e719de2ca2f23594d18253ca596128a4d45e89a8c10a594d1229c8591990832f493ad665c8994f26ab285689510aca8a6a5226a2d25ea8ab383596e6045c53b14526a6586089caca296978d2a9a32d310b107b96a4d52f1f41829989c9ee4a4429ae16b53ca59450fa54d1f16309cace47c6b9290855348b2f21f58506b13547c4d54529a1f41f52930a4c48b85ea96798618af12935c6585d95a5145c87d494db)
(br 154
(br 143
(k 8 25 0x27ceb04b89f1765f91b1433ac5b89ca42594f30eb4ac6b8c71de33c53c5949913e3422549fa72126588798b62243e93736c46ce3079abe51c1a97719e3347191b2762dcd88db32c9d51cc11de2767584f9e653c3cd9f0992dc50d992ce1767b8799b66049085946d1d653cb68a70fa9c8172ac94e38c678db302184458aa09d304594af932182d29570a68d87988b1b62dc6591b242ce82c49913a694799390d425c1b4c11242dc2dc4c98114a2bc8b06d1ec3e96d17429c4a55916e2f4b286d29e35c779aa27236c3053b2a61aa2dcbb0db12a7986d8f34a435c4994e252ca87998a17e758b92d43ac8d8c089d32a2249928666ad614f3dc6a8b919a2c44e8659c633c538a196e59c958659262ec50cc71ae3bc16c16cf736d33)
(br 123
(k 8 21 0xbb1ae2fc6785d9261612d4db15e2c2c089b93330252ca29572bab2899a7207736d4f14915e14695a4a1b634836c7d0ef2ec5f8c513e5e863a2e29c1ae6d92b29e458604db2564c88d96e23623649a8609592652cb109351cc585907d36c3046b0d249455ca1a362ae22845c931b63d857a620fa4f85e85e8fa2544c9314bc51c5d8691022fc4b8b522e1165798a7182d45d98a17aa185e8f621c4e8990bd3042867195e1763585da9e17697840a622dc2f4db07b2ca2f44e88724cf3)
(k 9 31 0x2863ccaf27c4b93b10e274c517e2945aaca19e8d853a424ac5dc4f92b16a54c9d96219e5d8185654c44845186299640850cbb45c50c659862363e8578cb36c5946dace25629cc70870772dc498cb186758b594331e1ac639a313258cb98f30c549450ccb2ce36cca879a2e1571dc5accb286c58144c10a732c55d2518e36c30497a2e25e3b8b1aba16752c628b52ae574a192f4e426ea495d28652d1b59422e499252865ac7d16525e1828b8af186988658a1a361329f865982162459950931655cd17077182a986591730c54cdb0cb31d8338c0ea2c45291b15e68c5187732a4c44f87d0ba31430ccb2ba0faa69c62dc488d52f433c316186b998a50cb19961a433c7718e19eb38928a319622cb696709e392ca851aba10ec18b68c20c124cc30b3ada654928772ba5bc498c726422ca70c155c5acab8fa2c2988b18b0b022a692a861828b9c6162294ae87d17e2dc628718c5352684a1a725e88d8719b63049c8b128a354bb14306199e658bf2da9d8b3a9e0cb484a48992ba4eca78c10af67c6185a97a5942fd170c519614e5e93152c2f44aa5e0d66d9e6a385843e8a393959ce31762ae9589d0b260c758930f61628d9b534228e988b71aa1869d9de09d1264ec36d2b22e1b65793f33cb188b98631c779ae09f27446d490f330430c9311b3bc30449a2e0b732c3b86b1de9f8778cf4ec2369d9ae27e63846cd736c1822d91b2f43067786588d962182a49b6494ac8f31c65943cd8b07d2f436ccd15f50c6289f8db4bd634cc0a32054d0779861ec2286288927c664b5042608798d21821822fcae9126584b8cb0a33052503e9262f4798590c22943494e1122f44f8a53544945294d2360aa28c8b14e654308750c12d427cf31962f46a95e1122d22e8614890ea608ac8da33a528368d7354304350d5084645251596a4b10d529a35c8d9bd34a29ad88c51e613e1a99d2ba45c2d47527529)))
(br 146
(k 8 24 0x32c589624acbb8a706927c628d715f14629ccb0c531c62458aa623652c9996f2b63da9229428d5714f2ce54c9b8cb5942bd790a495e14abb9811025e4349de0855246d8a491251c52a8a15e32cb704fa9236836c6918e54c95aba2523acae9332c255ca18a72de56c90831d611b62de5254d14a1f4a185c521204ce8a4a52196ae9c61966b8909430a3524f70cb1c650c578512de3545d8eb22655d654bc2645793928a15eb89570a30af32cb38b95245dd530af49ca192133c10a13e2ecc519a14e1dcc10ce10a594c31327194b09083b976408d51322b45c8cd3ac524a398e08530c5d07190a4ac9094a10a5b8cf1ae2923acc18bb25635c4c8cf36c0f723d4926e5c45b8a527e51c909532b635c20ceb28657a2e1161471dc4084298615e5b8b58b72ed171212ca4f85f8e30479762959d30644c9b9b61326a890af215a31436c8b32cf3)
(br 162
(k 8 22 0x4fcef19e56c6ba7659c988ada5658c35cb08cb4cc33cd513329c2765d8c3266a18908cf3142428b93f3ac4cd1f0bd0a72543489f116182174a49626045d84d0c20ba4493f122294e30bd6541825f8cd16e36cae9790c121c5886d14a614294d54a42a69ca722645d96118a6545c95b0ee608a1ab222e4f95f0e351c6b8a192923c348cf16e47cf70449962b45ad211212d42dc8508b4e42b4f705d1622242c98217aa78d51222654d0e30a397a2ba6591629e8f890ab617a3385f9ee31438d491490c52f5330cb4a47586d8a3a4254c449592764dc9997607b17a6d86dad630c319822ba4c836cac89313e30cc3a921b62ece32b63043049509550c525571396143052714f28658c3b98122c2553114918a9b85da421764cc71833a6e14e6099d0b21c6988a50b1314bd45cf3)
(k 9 31 0xb50d74ecd195b1132c660ca996f2b63ad6736250cb593113b5e44ec4e96b2ae2647d0db22c2ed4f13b314da87193926e2953f13b1862052b0b51c627495b322566a83dd2f07196a478ad10a2dc9894312f68c6389319653c30cc5116294b58d52f43046a8d7236779850db16717a5a99d0815e42d5850b653c6b84515e1a4658568b507f1822dc658ad11654cbd29e5e48512b2c43044eb6217a1264095713e1a4978fa0b5614ac9793622c4a78cb19e4bc568aa2ca4485e9aa10ab481f4bd29419e958cb17a34a204e329e3acc54a409b1f44288113a50c629b11265b45696a19ed1871b1a22c6a8daade28eb5875ab653cc2a4203e89f2d438c8b28616a294af2f44489d1d62e42f4b718232c949790a52ca17a5a9b62ca2d4408c228e484449792522caa989d30c2ec409aa2d6989e605ea5e55cad1591ae534308b72f22ae568b11222742c4931721aeda96a0a34bc5b98a0c32f5430b118a65832cc30349f9312b20f4958c729236d4d2f25942886d0b21d4948ad0b60ee308b92661a83b91b1312f4a48f714e9c85e97114e5644e5331964a85c5575842625681d62b48da922c52f1265a8a492a12a5b84998a604b0b2a33a2f4308892662b4249292c253c3aca71165286592b26469430d650ad36c30c8f15b3ac58ce30e313924c990eb314292478d7252294b38c5262caa2e14d18a9496526e2549094327255d850b294929e11e6d9574e445c872861c62d89cab658c4e45285198a7b8628db4cc2f44f95f2c6499791574c428e5e9962642655907d13e4e45689314a25c30862a922dcb28cb0db22ca18c32625e54d08b172654c48ad14a908518568ea9489d3cd5d))))))
(br 142
(br 119
(k 9 23 0x1622f4853dd1b16a2e4a39430af11651ce30bf22e4c84c8db27c6b82bc9931c1429c8c09626184c91b4cc494484c30c3142718b917a5389b97331e484bb0b513255c9a854d1b50cc2945252498719d638d431392c45d8f70951354e45fa3631a6244a9712f4694c397926ec78ab935604b485fb2a0b146ca91432249486d8a391648d850b118e2ec668c2a52664548bf4942c4618bb19a2149f28c46c758db17650d3b0d724a8f8b694d2d22a428456d4526e1d450c9b8f73325344096abc85e9622724c8a194d2244e4951ad12aa88cc8952762f41852110a2a4448b12d2898a68a165426ec2a5217a4a45f8f719a2ec2e5612ae17448899162254a29510aa1d55505a9b66151f0db1ee4cc7189b0a12ec9185495e30c2d5990bb47d252b49d97e28c6b89b2ae3349089d8a951c4c5291550ad4a4850cd1dc3aca70a191312a58942152224285472664c4429b61294ec8b0952426445c8a399a578cc98e27255d1f0a72265e8928c308a0d42c44b30a2b4309950695a49c88d9463342a54514e28a908bd0a10ea1a44b8812d44e5352ec334928c714e2d445cbd13b18e5489ca6214e4c8a29722aa2aa2c97e7b96e14607b27e89899aaa22cc89512ce4c4ab92621c5792305b946538519293ac1265b8bf14217a578eb2c45a46188114f2a521024cbf44c44cb715a2c49289295e3b25e91714e262a78d711b2625a9373dc35c6385b47cd5)
(br 137
(k 9 25 0x4fcc11aa2f422d2531c4fcad2ae50c8d838c24cc72f4a195728c22ca90c10a918ea9898a4650cbb12927e6b88da6616a18e9fa761254fc94abe1c61764fa5e17e38c7b1250bf264a796b2f657c3d854a76658a986a8bd12532c3189751c17e21c9f38cd097d0ba57c519870f64a491891ad6758be86098e17a5d9232ae4ec659471624a4c317d2f22a45892929e684b59230b524cf30f311f22c5a8bf1423ac4e49897a27e4945198555c24d3311f32c618d711f24a332998f728e2ca988c731a2d4b095223e3d8758a14a4b71791aa2aa9487b9472dc1856d29a25266969286116988bc93931c31cc31d60d21dcd70bd15a2c44a96306a234d18a30ee31c6b91b17661ca79969085a8498ad5949793b1725b44a951252584ed0aa90a2249c88d04b95a2dc44aca35230cb10b11f44a4ed1ad0b7214a10c3252284cd05e8c11224fcc08b11da2d2b88b1a42aa894aa22529893915430c58af21da2c4c2830476aaa4497925429ab291f08b4a4c28c12aa3b44a4998ed11a4295218e5c87184593954ca38ed26647c9884a86a5844e455d955442f2a992933263cca94729e4cc9b93109358d6509f59c5949889b2fe654610ce15a4c4ca9331e63b53f13917a6085488fb32484b90338c14e4bc89ca362c4772d42a4234719530c12a65449ca3eb894726229a2a5291892e2ca8350851843b49c854a3e5f4a68b10d25c82153f11f4e58513914251cd693118e4bc4b8891023b8468e30b11dccb1512aa614a69812c25c4b29952fe54d99494db)
(br 143
(k 9 35 0x3ac54c5b8811da55ca88550ea354428b510e2ec730811da2249f0773ac488a713225427c930f65f9e61d6b38830a3a7e1ecb38c117671854a4628e6381dcf31061e67187b0f321caf89fa462dca29334e41474fd6b15220c538f72e257c9993b0f6354ab8b72ce48d4b0f318518e9c92913f54c9199a0c72644a95733c0f33aca88b7322b88e318e4e5431ae04f8b73222f4f319e50cb38cd28e2d2254a28930c25fca194f19e7192309f31d3f32c2d2334f304c9e64a8d719e2ec264c72ce2f43ac2f4f328e514a926216a494b90d49962dc6696319e2f4a99511721e62e4c155c2a4d50b150c284718f30bf6a47b8bb18533438cc716d2e5394d44dca394b0b2a664dc4cda50e36145b9872f25153909f3ac2b55713916e9186089990a17e568a13b415a9493554c5ac4a8ab9523e8284458ad0ee1ec2a4c695e3044f83354c4a48330215ea898926a28a5c8b893548c5c48d1234c44d4b3a721122a4308cf32c5c4449392a22fd3309f0e67584284695a71a4a16e49c2dd7b12954cc392305796e9d89314519c2dd330a91962f44889330e9f827d3f1c62443b93930e9b82a6439b32ecc584faee2549d8910b951454ccd29e24a4184f8ee2bc5e9ee2e632d5708925213e34aa99353b49c85c9262449893b0b74cc1f4770b5494bf3ccdb)
(br 155
(br 148
(k 7 20 0x38ca327e15a618c11aa55c614cb1520cd5acf30cb35c2f4eb1ad6846789f8f31623345f96e29a31cce9392da51c519552ce38c5d0a13b49d8ab8429962f26a93917a4ed210a1085614204bd2625b45f8af1ae8b82ecd495a6043e8670bd2dc7985797e16a9f856ada0ea6085e93b4c45546096727e658b69654e445c32cf31dac28d28bc84dae6112b29526a415244b3230a368668a12045e4c0b5a1422c539494db)
(k 9 25 0x14716a1b47240aa90a32cdb6a4494bb34ab296d0af2c4769522a69d89f9420f309440a62162a68cc9721529094506daa60bf1da9f8cca4a724b083b5b136c1b6555b13dc2a8cd0af6f5710266bdb02154b8ac21b4a38ed1025b489099aaa4eda5161302b38a1858cdb1434fc3b55731e3dd71276a285793b28a5c8758cb186154b98310579123b4ad05d4fc555712765b48da420b74fc4ccdb1c666490a62bc8cc8508e63ac988b91864cc798e310a515171992f429615e2c6b09ee548549da2f4508b90af2c26045887d2ce3dc5e86d14271854a4251c9885519a514b7a6a1622ca30ab18769e6aa8509aa2c6cc93f0db27ebc8c79352b6b382a93f1f43cd8b13555c3b59d0db19a59c578cf5342bc659ae1c636c768bb22e4fc32cf317a55c1a87d089534684769726082a5611820fa3b4890a9124305852da5946a4b090a2b4584d517a0fa5c83b5554fc554adaae342a6855d3f29abc82a28a614cc9712a64bc6a9573525b4b093533a16d3045d8a733226a6591714d4fcabaaa59c304d70c12f416536d2f1965e4ab8549ae33c6a94d2bc330b0a6a614bca3613f29a46c5caf245cc29613525b43e91a28e1c6578d52e635c9d95719e3b48da4222e2a45d93319e98ad21322bd653565ec6b8eb5ac38d4713670c6b8cf182c2aa625454d7132e30e5b9ad11763c7999d19655c5e4b6a4216e1c6a394d2f232d1b07baa62dc7988722e1dc4a8cf4fc1c65791b1823dc798eb1762e4a29253b42542bd1729a2e85b4af0b53b42bd4712251438ccb2de1969985792a2625e8678cb15e30c38c4a942184494b109b304665330bd3dc0d2429da17e5d85a8ee30a2847b9311256536d39))
(br 146
(k 9 29 0x27e5d86da4646c3cc4d8bc9b6136b383b4eb24646d5712930c3b8a30a913625c6189922e6b89893323648d4f07b266638b28eb50c26c8b8f318e538a38c138c1643dd792048504d89911222c4f90a252758a9ac61b6998a728648c29cf31232ec718d21632fd350db0a927e1765688b0ee45c4d87b16214b595391322e4d71225ccd6826d1756c4f86d98e30c9a84d4c729c30ceb0c33cc26a6b86798ea194266436cb087b54c9896328e14ca90db53c35d230ee3dc2a4eb2b628c36c669e62e2a18c31062722fc989431ae3ac61a2e27e4886d8cf16445c5acf329c26c538a91866385493e2f2614b889917e3ac595430c74c4489c616229ca186d98e2a47196311227c988b92a2335352bc0a596e9f89f2a42bd232a220c9c86793230c2fd330a92042fcd51821525684e5352c456c949ae184938588a92527984f9462e27189a8b71e659c5188933428e7198e09715a18579142624679290cf356162b39270f62344cd712625482a5292042849f88a1122853536ccb)
(k 9 32 0x16f4d46ac938ed24651c518bb0b62ca638cf3a232d391455546658127e58ca689f972544065af628cb394b19a2d432cc7276aa93f0bd35463c6d1556d44ec6ab4a9496115117a9c89c92a17a234509b527655cb09ad0da634b4972075aaa1e66a8cb4a4b08952a4684a8a6a236236549291863acb587597a5ec24c45d8f3cc51ce318f31c5a53502d8f72a53b286b2828cbd071aca51d691521172a4f712959c4a5990f3354a186d91733cb08b2aa22a22f4b90a92542e53558c0b52a49c861191594d69b6334429431aaa6a623120bd2ca5aca3a526344bc6584597624c134f71aa52c518c72a45a4c692a5846b55114716a5c93929a9884cae26155b1392c24bcb699128a2ecaa98124e4fca889c8b6a985c830a621d4b48a92529084a83d0aa634c28b910a5149091218e116354811ee2853f1861f45a88d25e28c6396129a0812d4db2a21845c87519a16a2a59912a1b65944a8cd11a284674854e41ee5486a98ed6a6222448585173514485531320cb31d7112155579))))))
(br 148
(br 146
(br 101
(k 8 29 0x29c4fcf32be4bcbb89726e4d43a95705189726a2a4e307227e7995f27c4acc72ce1626b8610b10ea2843f95f2ca5749793723c3988312c4584793e214568c712e0a62fc6384d8a330c8926230aa28548a32041f4610b147c8997b36c2a44682926a44c7989f1ec25c3088b10231c6196e1b62dc1624f8a70ca578bb058a7e14e4592f12e21404a0f4be9652560d6428d25788113528a574b707d1362352308b28ca90cd9b60ca4f85212e19c9b8b730a29c4f965272544ae82928e0fe9a88318628c6a92b2fc27c27ca3314cf)
(br 143
(k 7 21 0xc517e306a98cd3cc60d4704f9c64595f24617e6387b8bf2dc4fd5b1533bc51ceb0e329231cb28f72be2dd4b13944c3cd7f14f35c1eccf2ce1520fa679832263347b96714a35c5b9392a28d82842ed7f594aa85dabe30ab589f84b3cc2fcb286a184678a8a460f6a283088917e33c608d72c457d1304b53c1841847b14a56862d9538e53c7591327c4fca496b2ce664ab91b1822bc4f95117951cca97b060aa28993754cdb)
(br 87
(k 8 31 0x428c116e2b49f19a35413e7193127e2dccf22e1ec4d91b1ee48c478bf11b35c7989c85fb560ecca98b25e30c8f2aa2d44d89f14638c958cf18b54d4919a19e19ec2942292224eb050a923045a93729a4e4a8955062cc8694bf4d41d4b19ae1ae0d69594f1c619c758cd1642ec56a621424d4a536c35c718f329c03a2ce569121141e88b8624c430ca101e9829a8a30752dc2ec5d1312fc6a89a98a123524d291a089142618bb1ee2c824889294524234439822fc2e8611424e45b8a521436c9a8bf334ef14d0cf30c4d97917e61436c7b0db184314609c61c6b293931c23c58d5327e4d4a384b18259c2257926216448c650eb27c69436d8d2ec03288a478870f622c5d92b26a5f8419793049f91b2c454c664c12dc1a4a105896e6b8174693543040aeab94b6342c91a2c638cc711b14a2346b8bb0a72846a8b733ca9)
(br 80
(k 9 26 0x4fa564dc778d72b6294768ad11614648c9f8f718e27cbb18a3542ec28d2b33c6149996e266c18c19d6076916518b708b2b43bc7b3064dc7583d30c1ae6d8c71d66bc779831aa2b58f02d6a4a9a6954f2c663c6a89599e2dc619771d651cc1a3614953c7594e14712e5d8a72b630c5b98f3cc53d131630bb48c6a83d99a27c6399319e13e31d5b11b59c9b82dcd707b36c67a660b148ca70ef1ae29c22cad2366186184d99a7586d86da8e89833cb394627c898ef0a336c2ecad0619463143f88b0f733c28cdb22e6b8668cf5745ad450a73ad2b0a90bb1ec6d9e60cd53c618eb32e0589b6a385d2b65191332ac1b021864ac1f46454f36c555171234fc30c5a85b97625c2566d94611aa7b020ef28e48cb389f29656c8da9253dc92ca0a34acb288919a25c3da6a1b616a678b29862344ac9f1d6294ad9131a1575970bb29e3bc4695b31e21c9b8672c629c33cd71d6354a90db197186778cf14e4dcadaf2ab8619de66c5486710e58c4f8ed55c36cf718a6646a8c70db1de45ca791b0a533444ced25e27c428778f61126a8c50e428ca597730a6043d9534dcad81fcdb1aa28c6654b19a56ceb03da6e48c48d5733c22c8994f1da3549796718e28cadabe16e2c6618c71764bc7b94e1d633c548c729e46833ca30fe55c9795322e46c778c09b644c6a9390bb1eeaa848ca357433ca70db5142eceb13e9582dc669b619c468d52b41b644c5888d1164d4bb1aa3342ec7b13730cf30eb09f3cc45ccd23622c299131523dc2245b85505330c5488b1ee112588a995a22e3592316a20cdb60d73)
(br 88
(k 6 28 0x1575f4a391b26638c7786d11222cb595f25e3346b8719862593524645c048872a61862d44591710e3cc918891ec958c508f29c23c798c20964f8cf)
(k 9 30 0x4f82fc23d451941e8872ba1b421c4b84a1826b86095325621c3393e5485503e9825a8258ea0c49ee46c338b510e5f87513e65ca799d08f62c2055b116798718811e661826cc13142d4cd07996a0483149f2241ee5f83e9823ac2d4c519a2246194e036ca913ea99673045384c4655ab3045fa7e17e2aa718ef2b4204cd1653142a4aa98545c2052b0e32a62248998e32ac08aa836c63ac65dca795b3164c48d8eb22659c2a4811793056512e334628c35fc3dcb294608930c11e549b62d42e8f30f72a62a65388f1865f85686094e66838cb525c26c4598a0ad91630c608eb54c668f727c549c656ca79232ce4c42c8ed28e6bc4188f11225c538538b527c618ef19a314c70a90ba22425c7b95a314a35248507d165182a48bc97e1643cd9106b28c4b87b89f1465a82c8da2aa248898db2363cc75902292644ed1861d4668c50d41b631cc290a55c8d9532260fc26c639c63b43a8eb11e16c518d71764d47788b1aa1023e8891842fc5f46383d898b5e29c4b9172fc918919364ac4ad8b0a903d2fc5d21428ccd18635c4182d4a39792fa5449191b18e25c5190a29cc50c722422c4f8a313648c5395d26a664188552a23dc6189719a2d86d96e2ec6a99e16a204a387514e22c7786d982314a68cd112076aa62a6718091ee5493104112c29cc70f61d454c890b214e3ccc5071aa62243a87b2b4524cd07b2d485079952518d688998228cae93518a2d4c30871b620c7986309628c5a8c318a1d43d8cd0d46a821cb518422c518cd2ca0a4618d5112314cf13409798e539670fa2248d866976a49131d6081214c305390a268d701947b976549790f644c758c31466085d8d71de3ac3d8cf29631c518cd2264d8d515a468c893f12e28c458ef2565f4a68aa98e2aa2e833a8a29ca88752722b4189a90c2334a5))))))
(br 119
(k 9 31 0x262619370fa54c305172b2186b693f0aba56484bc9672b618657450993312276638b5b562f424d87182898b59d62769b9aa2aa13b44cd522e54c9f92b5fc44d850d514214a4486a97e214408c113b48c4dd8517638cc5057a561d65e98f34e64c3d97f17636cc08b70d54ec2e92326638d35028cb73acad92b1b654c918aa9c61d6c095d15a4cd4f0c126a4857d0bd2a624c6a93b116484478ad26621d450899420b718528c2286928453c55242aa97d06b4a15756d0a308b53c9f85096e9a89fa763340a4af09b23c31c618530f623c4d8bb2764685b90a1c62c5790bb5142ec898508855545395a0bc95a10a5e8695542088d0595149a8c2305390c127659cab9792b653cca98508f3148b82dc9314235cd516b25657856afa2151b4ac9a91b2f6174ac94f18a23cad8ad189514bb92711a57c3187311b312555530c128ca393b12648c3098526622caea9219a07d2924e4bb36c5182bd1b31427cd509195e2ecc70c6a9235c6d9333043041f4d51422c47591b14a25c5d8528bb36c5688f0a327c5797a2fe28cca9532aa63c9b9131425745e96e1aa26a8daae17a4d44e89a98213a44cd50ca26c4482bc573145ccb7043a565246b8c122c26e5bb0215aa2986a68538db0fa4ec918e31aa08b1b6b5a6a54d1f)
(br 137
(k 9 26 0x3222626d995256304668d70bd332618c8b020b5215790eb2566285b8c33546449888f33a22c308a997a224bc8f730a53c9c87190ab284297916e68c46d6532c30432c8b0e32d42d4959ee1c6618659ae334c70cb14b2722c96d3229085b97918224ca38cb1aa314638f71ae9989589798618e3044b87b16e3549b91f2764bc4096354c4e89b8c32ca22c2d69ba4e51cca8b9a5e6b44bc4bcc154c2f42f48b4e454c60a561d733261ad208a28e65b0a6d86d96514624ca38c70531861845192b2fe658b1a5e4ec6aa660a52045a93b0b7284d70a390a2945b8d516b54c6386d8b54cc2d52f2a45ac6d99d25635c2c5392fe55c2a6458eb61c4dd631a92f52114719d31caf93929e28e5b93b3dc22c8f86aa4224c9d8a799629eb48a30c213a619e6aa85e833856a5e6d8b71461b66591665a626049d95339a6d4b699d0d21645e9a930c36ca6a562de594c28bf12628c9587d10223424ca51622a4d70959ae628b198e14238ca394f30a2ec659d61952b4348cd2ca27c638a116e7b8958a398e4bc3d89896a2dc4f8c31963ac909aa15536c988cb19a2fc548c51867982b4a9aaa6148d9650a1354694c2a560c7554ca9652c65fcb3a5e16aa6b121523cca6af20bd18e5545652b2f218e338459ee5083a8c229435caa8a50f63cc5f88f0c21647d0694842dc758f324236c9796927d3957435c71823d2f36c35d951d62362da554ad30c448bf18929a5b85545513a1b454b3a256628cea420b397aa68be98a42814889304575851372aa294da97b116604c893b152224c291f10a2fc224c118a7982a4c133a46cbe96729a6146295d5e4ed)
(br 149
(k 9 28 0x5a9822941c6608c318e18653d17186485572b24cc6bd393260ba9d8a518ab4829675aae6a865abe1860ba6b9460d76bc9c8c20591746a8a9102484b689d2de4cc174ad2c652c8f949276a982ec54cdb2d62d4308ba2a66a89f3dc3ad950a322e1c66189b9764e428cd718e0ba608b18f73b436d591691827587b94e1d66a82ea7632c3acc54bc1c69caf6aa91b15133c1124bc32c284a3242b597f0cb46c759aa1ee30c4bcdb23638c55c2a531654ad12f0a1354bd3521622d43dcd50a128cb685e8da09332c690ad36c30a7215ac08554ad5255d02b4291121a4bb1c615a5e8cd13f20435ca90c319c538c70e32141861493332c354149d615703c235491964e4524bd30432cdb0d70bd2fc4988516a354458eb266116658c72722e85a8eb1c6304c51210a932c3545d33c38c5d8db18e22c678eb655450cb0db2360c35a4a8aae2eeb68be8f719a2fcd797728aa48b596954c1755911b614c119e11b35c6388d9ee64c8b89f2ae2a432daf09f3acd50cf5ec32cd491b1ee2fc618cf0ca21c3685d2a633436c590508da3346d8ed39227ca30509465f4b507d184528c14e4caa6a25e2f44285d9ee186224e324627c14227430c8927c6b88d16256c458a530a2a42d4458e32aa5d85d9ee15e3dcbd2b40871622346186b284a326e1a44f8930a526cb394533c30d7b0d711b2bcc50c331c2bc2b4f720c284638cf1ee36c528308c7215390f70db18ea496911a16a5184197617a7181e9ae26a5795b18a10e458b4af660851887182758618c72b24bc4f8bd0af2622f46792f13e5d9570c348c759aa1861350a4db0db48c30ccf1521b62e866af614f1f44495d1aa3144694517a588638629af32253c4685d35c8b0a2aba978638c20db30caf32d4d)
(br 143
(k 9 25 0x32c32c608b11ae2eca90a59166d8a508d0c222ca38c52fea286d9452dc35a6d96b11635c29ceb31e1b6c285aada33cad9236542d4d50a92ae36c4598919648d3f0f32421493cd4553c36cd48a127e1f4369234e452d670bd9e62f6173554b53926d88d32a4fc6a8c50c2b286d9210c235ca59b133a29c1522b4b52b6354a896351429d6511629e29c7b8d719e485890a29e6314678d71821f57f04596a9d92354c2d4285390a7524b19231ee4fc5b9531aa5e91b0a70fa22ca39e63142a44b04b24e5881b5532fc6686aa42b58304f32d454c5a891a9eab893b0e1963cd690989820d4659ab1aa8d86a8c233c0f717436cd716ab58a719e1761f4d55fc2d2798cf2a6d180932d49f304b18cf2462843eb2a1aa674a78609e6284b70690af16a5085aa3648c2d49314e1426787996516230845ad229ece8c14e53503386b0f61266085b89f5642fcaf1422741ecf73cc458bd09f07d1ac478830f30f613e1e6a288f304ce860a6a0f63388b2fc3cd7f1422f4db16752c2fd3b11a3143526d9354e4305230db0bd3051b14535c3145b99e768d593924e58cad92319e654468d49da07b32c9cafe54cc7)
(br 152
(k 9 26 0xa90db276608a496a13a38c548bd2c6978668854cc5248b12f12f38cc71572dc0926d9873cc2d45e85d10a5dd4f2baaa93f03a94736c5485d0ca2d4525950aa8b55ecb70cd16a214c10b55b46553f11a294ad0c73145743dca90bf31cd51951aa8d817eaa9e624cb78e324e1732fc668bd2fe59cae95b55c5557d11628e7b8d51862ae594468c71262f4ac8c30e35246a8cf1ae4bca3ac614a35475a7e1aa5256d1494cc9186aa368b8266c18b514a35d3f16e33c4fc524f30b555cdb0a717a5259f15768c63860c458a515a67cbf16e8b82fccb59c17ab59d51ae2b43aca919e2dc6d8811173cd2f05f9e653c4d8a514235c6d8cf3462d45b92f2aea58caaba08d524608a519e2dc6399a17e6a8b192329631c6d92f3dd450bb063a5ea48cd0c73dc3dc8b2960c32927197a17a3285e8a32b48d9ae30c7b8c72ba2744f93716e3cc2a44d2f623c4d85b0a11c62b43f94a304308af0af1941825192629e658b3a8a6da9a15216a24636d6b19e3d9ad0d707b38c408cf17e6186098e17d3051719913b2ee65a9e1865386d8d729e5b8d297327646d650938fa29c5f93b27c29c2a4e317e184668608fa28432cc314a174f30bd15227446cf735535)
(br 166
(k 7 21 0x4f8c325e2a6a58b705a9526795b0c32a64ccc71333dc478334628c310a9f95b2aa152659e618614b32c4e8b72845e8c74d44ccd70999515ecc293f09d2a4308c3214658769021da508b119e2ca448bd0af2ca2f46526c26c2149f0c72d43049719e2a65784487d102329c617aae8508ed29429665a6a24e52cae97b2e61f4978a5982b38408c10fa32cd70f323cdb)
(k 9 32 0x38c5a96336227440aba2c4248a91812b4c996d6bce49471121a4604b29212f2b586ba7616e3545297a09f1b62f5af1022dc519211967255709f89d574408893142e85a90a2bc60845ce30cb3cc224c50d53ac3546d8d22bc608856142bac2a922e6594a48f7352564c59c92c651c5785d182214574c51d697816aae9810b62a45f99d2b42e92f19e35c5b9652425e4348c5121714595853b26c4524c11aa31c57b2a0fa2ba524ce9b65644ecbf12f2f432aae96e3142d45d1492ba5482b5210bad8879b0a056ad66198f1c651cbb8f72a2bd832d6b59c26630d6b2762d4bb8b70e34bc7998230a4846285d29e4ccae8ad28e5ed5317f1b68b89d8c3266638578c71b61c67b8c11ae29e478bf4e42b4449aa13a196569771621625e8b71493042bc664b1a928b86d8bd54c484a512132a2945399a0b11d4448c357415736c4d8e318261af60a72145e8d7176304cc8b12ba5485e98a17a6a8978e331c36c518bd91e26c62a720a8484850db5ec3045d32615a5786552155c304b114a4ec4bcc71491961965253315e51c9d95d1da548c50a918e6a8524c145c4bc429572f45e4348594e4330f3052579224db22e5946395d0b14e43086592f2725941c95730410a524db2ee54c6296522e31c2e9a90851645288918240836d492a69d855c758a327636c852663cc5794729e1748b9992ba3b4529521523dc639aa28aaa1e60893044f9b648429c4e952164528548593548b86a98e1965e838c6b8a318629c27ccb22e608d518e2f42c8eb25c1966a8a72843342e95920421c3559d182204b70cb6a535))))))))
(br 144
(br 118
(k 8 34 0x8f15a2dc5194f0922747991b05b86daf254aae2f42f52f0890892944e95e1521c8bcaba15751c7992f06246ca799d15e5b45911f256494690f34ec4fc7b96d13a46cd69952a62bc92a6e6a4575690831125a4538c512a2d44ea6a29acc85f5a926a4953912f2f651cb389f0a954c3097e2240f6348552c4be94d1ae15e618618f723426ccf0af31d2527624c6b4750be90a24a2e8c49c64ed4503dc8525633caf8eb494c694d2ce35c618bb0ca24c3a8b565450cbd0798db2ae57ca9a8e5146393b47c47c48d2b276b689d1955744a838c224af494c5036c854949583188718e1f41e87b1023083132a3dc3dca91626f44a89596a1b42bc932ba38a5e845a76274a316d4dd491a532a246c28c544c2925e4f30ba294c294716e4bc47d352565744e8a1a9a4e559)
(br 123
(k 9 32 0x1520c718c95a5e2566a9490a750c4398511222c5687b2ec4accf574654ac949514354bf13b1aab581dc2d44385311657c4f976ae89326c48cb70bf16a4ac448a6a922f51b15d10eaa82b4b503eaba9888f16e4e4db1311491ec3e95f2da54d4f0aea562ec5b89d96b50c3557927e6541ed4f0db51453955136778778779b6a3854a6a0ad2d42a4d50e62149c8a70a4aba8da6e25646d250db05da92a19732b231c4bc6da763142b5230db5145e8989aa54caaa2e0a94d49c95524a2b51f09c8ee18a18a639430b910a5148b97a1b68d8a74bc28d3505398e2d4af14d26aa98978c717a9189192628a494ad1250f6214568bd1462bcac9532fc8f9c60b12ae9b8caa9224c9d98d0e35143549d9794c4286a48b91844dd851435f45e56d1312bc9a94d16e2a629c9aa3e1c648caf96d2764d4d48592f24c48b13522415b51d492e24d49794d16e9288b93a24a2768f93529a26eae8928ee15e9883596e45c4189b36cf309d85b98126e5caba654b68690a52a4a797912a139574d50d518a625310bf2f22f42cab23065345e93151c575550b5272624a790a4945649893947d13)
(br 113
(k 9 31 0x13f0a919527c468b915a1dc9aa7e2ec4d8310f69789749451833d351b68d85a93a10a254ad9430db1d4524cf11a08927d4d09f2b41c92b2da57865935102274188a312f2bc4d53915a5386da9e1724948b12f11e36ca18ad1165e827c959492bc679890f62b4b694d28a204494568aa1f48d8db2ba14e5e94f1164386584dd6929a5249384f9d62aaa185798e2f44fd4525646cae9354bcc31251270f65752f26e2f4b694d29e4ac8996f30229aa495b116a982a52f0ea4e44089d0af2e454c8b5645a4ce99514e1729c9a324c2b4d58b115e1d4cc9952ae4bc2d51b0a79166286591b18eae86293a1169f854cad25416a569de18a898b78a74d45349f9434ad2305505497a5693728e2ae92858862092962725492622e49c97d2d25c4b69573423489caba0db13955d252464dc771953325a4b893946c4fc6d4a2a863149312f2749aa2e33a13a3da3e28e2d249c30d4d0c356449d9d1434e430d13098a8eca9b11475ac50d6f1535e55513f6144e498aba28e174919392542bab184293a6148b9394dc262548bb12e2f29f93751422c4dd9d2728f89fa36087274185394d45e49c832c892722c4af22e4d44083113629a5c81ca9215e524b514609f32c8b1491ec26a5fa361962bcc306595e22ca714725e1ecae91726a524cd494f3)
(k 9 32 0xd585b8ae89d17e5153b26e1862a99e051ab6a694517a55c2a88f15b2dc6a92f32a2d4c5062916614a296353c35c778d51f430267845a8a5384e833d3b22c6196225653d9916314948c65898a7630cca98529e2f51b09d16a7993f056a624fc9c89fa6e8b862891a9a5645e4c299529e5d9451d636c619530ef45c32cf315b4bc9f8ada6ec18614cf29e2ecaf045d4956c2bca4a5e2929f8ada8a4e52513124a9a89f9372862549897d1021f4428a313a24cab9490eb32cac879a9a5745a94b0aa22cc396318e44c778d7256aa8354eb29a53c568b70af36c30c5242a52533c3ac9793e53c3e8589b622ccb0979d63b8618eb45c3aca689aa8652581125286ab8ae94925e5e4a794d1068d87594d0eb4bcbd0eb24c33d230a5a4a5349894523c29c9198e0cf534478bf2ba514a49a94ec48c75a2614a0bf2bc0ca5899612e6d8b7494ab8cd2762f458d131af28a2f53f1254d49b85ea361aa4e8a4a9a13a4c42f4af30c4ec8d892a262749b89f97a29c32c2a4a717a30caf15d50c32c4c53b15e5248b125514bb173226164c28b91555e42e543112524bb926798a1853a6a30cd49892f2524ae9570d54ec3548b95a2aea289a9494944ed133bd471bf2a6514cd88d3925dccc95f494b58a9ad265c9d9e66143ccd52621e69c94917327655cb598d30a4e55905784f96a7995933629c3d99d1aac38286ac94954dad13a46c5ac53ada27224a448929722d6ac858ad29a92b1452aa1e6a995a054c539525ecc096f2be334b58af4949394305dd5b2be5144fa4a11ac38935249c93b2ae5a4ac8bd13a5b4f362428a2bd252b228e494853122d6a494b16944c4e892a3635495b2a19636ca98d513527420d2527e634b692b15a55cc488723658ca291353d1f))))
(br 152
(br 92
(k 9 25 0x6daf2524628bd2a22462b4798a92562945eb2a28ac48b0a2e29a2f56d19515d314a48628e3554535790638b75755b09f0e31e66d97d49456c958ef1b6af86d8ab9c6918798db45c24a9189293e2dc0f4af12521445c9315d294f712f24638ca7097a4a2dccf1790c7654428cf12638c8d8f309e1ac4e8c52d2634b692b47dad06d87197a524bc8a90b21b4428639494944bca76b45a84bcdb59c3149298627699842a8e3bca318d15d25e3a8cf24a5bc9991f093524b096d1ad5e41f41f53b10a3bc3286d2daa88b528a51cbf054438d6b22e4dcdb29631c5f8cf16e28cda8c53422d2aeb5a292a696f28e9a85548f98f6847782ed5d48c332d093e24a63897a5659c9f8ae85908a2145788d45c1b5472d25b4235452aa5088d16a5bcbc96b09a544274468a20f630897a8a24c6952307525ebd830ada31d4904511a4ecae8b52a41f43094a09f5749188524a2466d9471521ee8b96312522e5786293a186a1854ada292a2afa10a1c69797a12614a5249713a0971a4a893b18a6089299e1828fa6a128534c493a1b65745e86d544695a138a6d4d898d13b5f4ec8a4b925b43157912f51430c6da4628a2f4ae96e0f7555170bd2942a4bc9172ba4ecc68c55a429497b3207d11f34a4e83498a0e447ca9304e28a519e9ab2204f84eb329794d2c217a164f30852dc274a955428d5d05ea5e574a502c96aa882fd170e336cda91f18e2a47783aaba17aa88cf1ec2aa6095d5b43cc650da23e5442d4752c22f4a18b719e9a854af223559)
(br 84
(k 9 33 0xa6b4a269a92926545e4578c70db2c65752f0af25e2466d99d2ae46c899ee29a585950236a4246a4b120cb13455d2f29c9f836c4d196798a49de9296909189a126ca95b17ea2832c4d6d43556d0bb28eaa82dcdb1e64bca2a2e468bb0ee44c638bf14633cda95725e5a44095516a294514bd3a22464bcb09b526e4fcab969126295ad2da57432ca292b1422f4348cf18e31a428930bd294aa8b5534ca81e89315a3d8a68f727ce31232265a4da8d514e3dcafa3e05e91f2aa459331344bc6591f1e65b45e55d19c8d85784a3dcd4b422544bcbc8f322e32c6a95d23e254b699556410a1f43dd5512f294468d51344a96d4ec9a84dc799ee0f345c3286d08a14c6596b16a978cf2661826d88d0e32664d5452ba1b136ce4943266584a498d1e622e9ba4a1e68989d91336260cc7867ace574ab9455343dc5389f9e647cac8b5276bc8724cfb1a24a978a709328c515672763529a97912f26ab48b4a26a386b8bf19e14cbc95d1aa49ca78db26a1b610a2fcaf26a1ed2512614e4a89aa3e28c89879a6627e9d94d09f06536c5b9331aa2b42145313347c0fe6d91a24c51829d1f254149822aa19e97925069574b511709314e718b70e349458cdb15d4cc2ed3527647c899ee1ee2843dc5309a2f48f8931362ec6d03baba2ba9a8a510a5a51b0940bf29c7b90a2dc8f96712628c6b8bb19644c9d96115a0a4298db26a72445cd50ca25e4d46a9435144fd790ad574554568931b65e46b94f2664ec638bb1ee50cae91b26aa48428da5343dcaea4a1caca08f1e66a89a9ae32c2ed130f74cc3047d05b8d71969a9131762083e9b60fa528758c1254368608ca0f6305a911a14ac68658b711a2943e89f0a738c898ef2144bc36cf32462548b8499ae1b4ad0cb33c2dc2ed552bc9d)
(br 156
(k 9 35 0x1145eaaa354928acaba719550aa3bc8b93f1ee33c5f85095e17a6a88b9474942097d0a211715e2fc9397d0e4354a3246494a389f2b43547d0a131c7507522c1f4b298a1942846291a1492341d0ae8920480a70ea1f4bb28427cbd574048a315e214a515524a574cd0852d41d45e80ce518bb2f45788b3125340e8b5284668320cb142ae9990568c2664db17a24c4f9592da368468cb0b28920727ba9251c5ea8a35a608950ae8bd1de0ea8b86d2844587d12f22e4a845cb763445c5e9e61debc84788517a28c4b11a0a122eb29591e61425e92612ab68aaafa0612f54d0aa96a254bc97d11a6d8d2a4625e2e8d09170a136d250cc96a1543286d10a2b4a49371e6744b6826b52724535512466d448d252f26085a8c11ee3cc5b8cf19a2b4468db0e3284ac9b527e2548ba8e1422f4d08ef0ba51cbd8af12359c9f91704aacaaa850a4a2baac8cc98228e284ad15d4acd505d0c230c7989f08d1dc5e9475145903d06789f18e36c5f8951862bca48ea1745e8b21942ed4513622c2f47d08f114a68cd095304208c50b71240ca5e94a1486a88515d15d2d44ccbd165304be84990a2ca468ea5b45bc1d56549426e3a88b97a4bcf30ba37608a5aa4627e59460a8e17aa28428bd24a088ae8bb24a5f4608720722dd4d0bd1f41365a88b14e0da478c79261545788d0b53041b4f713416a33d651aa4a84bcbd15e26c7187d2aa1365a92529a23c7b89318444c5753b17e2668b8b29494bc48c5d24a17aa3831d5d1132f54d16525638c6a8a393e33cf731469)
(br 188
(k 6 14 0x1590c724abb8ad0d730cd68cf36c89a464fc4f8a4a8a4945256527e6bc5f9b660c538a69952c63045794531c38caeb329782d55d3545749514f29a3bc328ad1b647d3b)
(br 196
(k 7 25 0x5e8a2a5e694be96d19e51c11a214638a319e27c490ea46c3e82d4db1762b4638c313e9284297a2b58d28a2ec2d91b09a544518cb2b209291856a7627e7985691a2f4810a39176348f8a327648cb68090322ec468a395a0b519aaa902608408610d22f4291450d26b42a8452ae6543a87991b2b24ed8d2562f4b694218d2562489f2de2de6d8f717aa6a926d4d083594d0ca584428d527406d9823549d5549286d39268599)
(br 164
(k 9 29 0x9f8aaac6b29772be174a39573aa4dc4eda529a16b5949285d1655352f1913cc5f44bc6148c494b29a56f455429a26a4acc96d0f35142ca4cc49a9a3cc918919de4fc958a797a29cb696b28a24a4bd1704d6f459495061665c91951552ca979d933a55c1a9c91b625e928852d63cc918c68469431e62d88533a744d2afa1749b8ea0c30db38c9195d07d49467b2a594574aaa6e0f3555470a13bc2caaaa761b6b1aa225e1825358d2baac85f5772d608a5ec9f2faca87b2e6234545a91e65bc7257763cb686191718f16d690be8cb0f66742f0b6ae8778c715a14b2ce5ecbeb2a6d89f9e62ba8bba20c54955f02d98a2845f8db1c647c27d5169422eaaa8e0ba36d371554ecb18918db18d1344cd2b2fa5b4ae8f313e31ce8a9a06dac65452512546c29cad13e1b67983ccad38a3053b0851860ea608ca25e3cd4d2dab2825e608cd19e5f4b688d2ae50d8d29aac8920c10c127c618db5446794533a2bc1284086d8a39463dc918c31c612e9784b88a064148bb1d4509432d4544930a30ba4bc6586114233c95151134304cd0a896322e53cc126e16ca28a109a184bd1510e41d4c5165714a6a6a27427c09f304978815545952513a46d1727648c6556d0bb2464ec8dafa276a585faba1829583dc9d2365a4978491e65153512f0f74ad4d14d0e33045a98e17e3045a8af2f41c624c9d9352d623cb484091b2ec2749b09a2bcc128a2f44948d1e6574db19129a2d445ca6aca274a10c528a4a82fc978bd3144bd4d0c52849a96917469)
(k 8 28 0x9d09d4d4468978348250da4a8b50c727e4acb684d26a314a11352745a4491de544d509526a33c468bf1aa8b810b9211a204350a881289f1351c65a88b2863a8409e616a368538b528645c9791314651c955644bc675652ae26ca889a0e336ca593a35a4d4c512f2ce45d8d06b5840d6b49b531a544628b55f426a4eada234c11352d49789b35a608a11d4618e319e36c4d86d4dc4a8d5102114182ac89a2345285b2c2314be96d1742344bcd5514274274950ef314254af1654d44d98d092308b4830e2855938ceaa5e46c17aa388131a7988bb42584a88ea8a34ec5657d079aaab68aa9de1162486d2143ccb291704a584ae99b2be134555592fa18acc84ea6a46da90c10a15746ed5148c2f426a1345d8cf25e654ae8812d55153456925)))))))
(br 156
(k 9 27 0x38cf31770da1762844d8bc97e5f4f333a2eec78579961ecaa87b8a38653b5492ae6d8a498e0f336d2735a196ae879abe4ada510e4f9733cc29d5318633c7b857a961ee998d717746c6394305da3e106578c738c264b8a3e2bc669b6354619a518518e5087d16528c588a712217821d5719e24e6da5623e2e5d10870871ee958f304f8a31d63a9b646d490cf1ae46c6687b2ae60cb293323e1dca38b70af27c798f763c2ee31ea592719a2d96732c1622944c9b6334584c715757431d710a15941eebbb1e256538eb067a5638c628ed1821825891f0db4cc53d4b07d2947b93e22a6a14236c22cbb2c238c2c5a92de2867b9330c10872d4a18eb0f71f44891b5245dd1f3bc2aea3a8a30a32c5f8f710a898518479b622c1ae51ab61c69f8a728618f19e6d9960ee31c634db196958c7a6a1c61c6bb95b26a3cc6786d9962b695b762b638c32d2b18a66c6a8a71772c49a87d12b28da508f0cb5ccc7967256ab8a88f70c326c638b70b111acf96f1c61dc998a73bc0cb23cb595b5dc5b8a519a244798a719e2ec63a3e0ef54c9f87b98e2a26587ba56584aba260bb36c8fb5210a51c899832de2dc3b91f1b62ecab845a8a32c769d6918284669b62bc659ad24e31c958ef4dc25614291aae30c49d652363cc256bb95e15ed48b385395e4fc959d60db59537041aae51d4f19f30a0c35c54728a28a55ccf2aa2c25c57d07995ed68b08f738c595891572e485054c6788d122b8ac21b45c9da0e31e633c5b2ce30c3dd6f1da52cc79272ca186758d2850b1e11ea392736c1e63dd4716536ce49270e36b45dd2328a28e588718db17e2c46b8c73b42c453cc14d48752517)
(br 164
(br 139
(k 9 28 0xc513630c9585490254c3d87993e56c5396f18e2d629c7684098231c458c898609b3dca39b61da36d9b38c6b83d8d71423b44f99e2ae7697e54c918cd1421dc4694f1973bc2aa6d8ad11a4ac429c617e6287994e17e48d5b0c15bc638d707190a67838d6331a6188d8c31c61633dd8d69467c6da8e1786d9d62ec1b65f86d9de4ac758349c61825386d87720438c9f0af13e2b4469672ca61861a860db6346689f186428619422c62c6aa9433b46b8428d708538ccf0e329e4ac5f8af1826288a0469e617e618c723635d6307194e30cc10772b451c7b95e14223c314f33b45d8a392f12f18a7b97d1424d5a519e0c82a4e31de594b594325613f2eca396f24e2b4a99632ca1ec4f9e619a61879a961c66385f9ae3ac3b52f0bf0bf30c6bb1e33c31c49cbf0ea256568d718633cdb0ed1e630c6252319e1e66d84794224eb285f8bb2b49a96214b36c56d230f74ac758c319e578b625650c3b91b31e5f446d6f2a659ca581dcbb3dc7987b95e1ee2e8cd16f2a63cc4294b2ce3aca1ad60bb3dcc0a462de778c716535c5bc4088530c2561f454b1a31c6b87690a30cdb0c52843b53f19f1e65bc9393f51c87)
(br 121
(k 7 18 0xb185f97d28e9f94b1433dc918cd0caa38a3a6653ca289190e49c1eccd0e315e7b8a3a3e6d828e5f89f10628cb19271362bcdb2e451ca717729e62c939452863348daa627e14e658a1a8e4584f8919472c47b8269022842c88b19a1d4910773142fc6d9471ee49c5185d9161024885d94229a49cc518133449d2f4d438cc3)
(br 145
(k 8 25 0x579ee5143a8a131c3dcd707198223c5197610e1d4b507b13f31cb90d71da9595118a1ee31c8b0549466794f12b2a659d630e30a133d3517946c2a4578a8946658658468830ee1f45d8a39820fa8d8609162d4a90e354c5084accf1ee518458d74d4568718f63145c96218a33ccd0c705a98ebc8caaa24cc3051b0f7314a391f3bc4cc4cca11c655c348ed0ef51c2c5450c735c4cc6399a28e978cb30c55ca89470a7186b38cd1727586089b172266568b50851725182a942334544cb0b90ce678519761422bd1f09b0b204656815c250f6508c6947334284b50f728c4fd1f05922c28535614176608c71da1ae8d88509b33c6591f11e3e83f85688b23c18222c4d14231caf08726c3b48f8f61da5c8408bb2241ec5d9461726782696a19e234cb07d08a63c4d88b16a54c519625488f8ed3acdb)
(k 9 32 0x1775441a467a9624e718c517629c27ecc98e2d633c544719b621cb798951436caf30e1c6544628cf15ea995b16f0c15452b16f0e32a4478cf0f61f44aca31ae29cad9ee312a18bb8e30a918e29ccf11e21c36d53286a3838d6b24e68ca887b2f652c958c528624ea98c31b67582c4a90b91523bc4ada50af38c1d5330892043b94647c32d650cf3dc29659ccb0cb3ac7b93e33432cd28519d630d2f08708930c4f98e0fa1845c8890aa11b28ccd1d62fc328659526d83e8589522442a46d07a2041b5651335342e4450369622241e8ea15236ca10f73342c4550af0d736c6396a3d81a41061f5631c615c3f94d2d44f84b9126d84f98e22c27cc31d61ae6584cc8929e5d8519720ef2ec810db10e3ad1f075a9659c5f8f725e334a715128e628d28e31b6554a9305350972a4c593f4bc4f9672c617e408349622345185f9861c65d8b991620ca687191e24e58cc09451464cd5b14d53c628c0846b3263871847a5e538a11332c652cd72be47c51c55ce350c18e978a698228c45a56266266979ee057a4e50ca927e27e62845a562f2a287b9762e4cf0b299504a544c28b90da5559929a2c4c08a14d4ed))))
(br 184
(br 84
(k 9 26 0x17e4bc6d91728e1ae228fa174328ab8da224348b508923c32c32d4722eb2953091ac657c595472fe3ccd691311a56ca9a3e0659176fca79626b4ca95325e44d550638c1094448b21551344d46d3b447caa92f2bc1ae54c4bc59594850c5b6269476ac20bb5949580bb4bc6d1b659d6532caa8719d61968989a90e16aa695331a2de5cc9f95316a3dd230a697631a659e61474d4ce95316553caaa3e09a942b289a9b64ac639132b659c5f8cb29a17491b021de5786d8eb1e615e5d9d52ce1ee368bf1c628ec6a2e081594c098f2c64ac4d45092347caa94d15e224ed046b024bc59c4c8452bc348771aa5541da9a9232a68f99d1965741a86516ad2b3251459444c10a209da10a448428da113594cb16554c62d231471ae4bd4d0a11767b86d96a9f89f9620cb4bd5d1616341969fa565bc25e54c8d8bf1aa4495d076a9a575650e345c4bcc690e64458a8627e38cb78919621962d48517ea28918db2c65acad97b2265547b91b2de6a51f0b11532fc19c58a8e5848b8d506aa7e578a704596256ca396131a224b297617e7b8a6a362d4b795d0db284f362432c0ee58cbe94d0e35148988d32c7b99507996eb2850aa622656c8d8b755c55c48ccb1822dc429d61b14bd7f085362578a29232ca8fa7e14d48cb2ace34a514ab95f246534508b11ee26c5196731a768182999963b42dd530a9aaa8f89fb320dab288f9d610a7b8abb2a62cae91b04495732a1f4a28854fc418f71ae26c6589799e508798a1196458329573321ecbd95e2ca1c6ab94533a116508d6abe575630cb14258c32cd714d44c5f55d23e9185f8a117620c588aba461e68f96a6d85791f3bd79)
(k 9 24 0x55c6395d09a6acce981063a5e5448daca1571f4309b622c10a6da4629407d36c550a73dc7587b2362f21b47b8cb162314b28a73cc31c6709f22ca10eb0bb13e79a3e0a3284534c12462c4529da0cd4bc2c4db18a1967992329e29454d1f302d493725e31c3d8a32ec7b88b14f29c628aeb0218a8f8509da25e6a8bf03a2e652865982cc836c639969583dc769422c5170758ed5dcc69b12c6594a68c50ce50caf11f18a38ca385b33a63c999c9352664a689f0c3214959372c255c579de4d428c634b28c72244bc9ab221b63695d2c21862dc979421c64f85193532c2bc3dc578bf3bc8f94e10626c3b91f14a63c48cf72b62fc8d8e30db32ccf0b12862467b8758ce1ee778e312f2bc8fb1216a28446c358d717e594cf0cf47c6589f0bf36c36d5322c38c284b10db47c458a73cc33c4d84aca136c3dcf31d663433d451c68b8408224cf08a47c089426448502c8d72bcb787d2ba4cc5882dd3547c65b52191664c69812a26a4a28679427682bcc70cf32c3dca11ae3ac8d8579de22c898f30c747c594509da13f3524dc5452f11657d9b2a651c1b4618fa23e5f8a3aca2bc3048f9d66daf21d644c3b444c0911305e4dc298cf1da20c8d97e3dcdb2de354a18ef55c99))
(br 168
(k 9 22 0x14d0779122ec6093348ca38af2ae07b23e5d95710a28c4b8b51822bcdb062114ca8ed2ca4d44ac9f9852aa56c4b96534a1b63689f0811863046586d23e1ae15e284db1aa142658b70af30c2848f8611965382849715e47ccf4d432c6d8b53cc990918ef534b9927286bc8c69dacc8959430b61dcbb885081514af89729a51c5a8af08a27cb28ed1241422c89584f9426547515a0f4c698928a2e6614d68da30a588a385a95e534a2b921da4d5a90eb2d45286d1823b45689b11a23c6b9b630cc691355c654d6af20b50592bcdb1824d41b52b0ee9f833c369b64282843b8bf31250c429554fc9a9e60da336cc87993e35abc95331a6251f2e436c9fb121ecbb96b14d1234fd992b66742e54331e2566594227c4b9370b516e30c5ca6a113664a1aa626a3cc65877b120e5470a731257c2094d5944d5a904c89f284d49651655d1570ed1ee33cdb16a2ecae9890a15945392b1724d45787b8579c633c63d771656243042fcaf36c2bd950cb5e41329aa4e17289b325152f)
(br 84
(k 9 24 0x11708915f5953f1de35cd28cb246574594a5a5e31a959330af15d5545a8b29ae9a88ba6e157214c69332aa45c9a92b2caca8368af31a2ca4697f0638dad5863b1e2ca678ef1bd0af6352709395ea6a7e5ecb38a717646cde92b2666ecb1923147534cb18d14245c2e8a52462ca578ee0b28a2c6877302284de8ed26a37a2e84794a3548913f0ed534cd94f2a648c605470ee15e9a86506a354534cb1556d5a509ab6aae83544d26a5a99566421d8b36a29438ced16a9f94b2f618f62d5b306226b28b2a9e2c6c696f0f31c6938d728a57444cb18e3076a7e3ac8524628eb38a30ee1aa27e91965224798ef35a5742c69f996635810c71962bc3b55b22e95b1216e0f60da9a8b2a7e6599516a574390624a11ae554449453b45b8c487d256c08ad0ee2d4528850ca55c0d6578691ae4cccab520e4b902bc9190a1f5ad28e1dc9389fb1251431ccb26606b9da3dd3f24ebe831e979965ec5a9535340db49c898671ee9795759412333c6387b2143b93726632d810a68ed4fcc096516a54cf304d2aeae8ed10e2d4d69652666d92f13e1f4428a71ee1b66784f93626e518d51d617633ccb11b1ec62497aba13f2ec6a8b73cca10af3bd79)
(k 8 23 0x30cb198d28a5748d81d1ee5f45394d1e62ae46cb393f2fa534c096514e0a33dc1d4cf1c646cc68509b6cc8669e64c8629da1b653c4f95d28a29c264678339b646ccb0c7a5e54d651dac48508c10e31da4c91617e224094eb1aa5782695d1240cb1b43eb12c289195726e2e6a38ab876a7e978aea9a2466388b2fa26e5786d8a395e38d3512f0af4d52b0315355cc4103d9da2bc639853aa515892e40da9a8c32fa5347184d17662407748cf7574629573bc684578f31d65f4718769730a78da4d4b79472a618a798c31c6cc97213433c7192759415e176368c166462912634a295745c03399e3dc719236b4628568724dc2494f2ca51c5c9451de45c348da5348517d11e304658b514a0d43599531221432c1d1355945e5550ad664264af1650c4594451ae03baae5c98a3b5a9)))))))))))
(br 123
(br 139
(br 140
(br 121
(k 9 28 0xa294536c1154314e44c3b8369765843e83b966326ac9825c49088f8a2976a496d1da29227c59869574928a19160b33044985da5e2944789f11648ce31491c656cb98af2424b85692232a9683b49106a1d46d83708a1f49a83d94a135174b50b223e38c5696527c2d44b91f0822943f8510b22b4a710209c94e2cc3f88f28a348ad14a164490b51224284791f1764e45996e16e1025d87d166134c10a19b6294489351662dc6091d2bc594b92f41768f88f08a2e44b45d93e2545a8a98bb1a427c9b0b314a26ce30e325a5885292d2dc3048516107b2ecbd07696632a9a95e0a5102564ab9453264acb30af29e47c3f83717227c8b0922d42e9312ba30442aee4bc38c8982dcb522c358bd14a1dc3d8bb0bb245653142fe3d8b188f88a5a84b11e08a4b84b8d6134114770228eeae8bd92b08f38cbd12b1820c8c99262c617aa293628651455cc12ec4cc9102f2bc205250304bb58c4da7208a968488528ee1221b49f0a5214928b711f25c5149a89b11e494bb09f4e427c2ec334b44b4af0972f45b08f18a2c6a18b929e0f62288352c2f4b6842a664e49a9254842543488f1252d4498498fe4b45e8af132176294b10a518a5c4ac91d26a17c9115325c24cb72ccbf13514e4b45d89f0d2214579211da5b49d03ea9e4ac594d48b724a4b41797e2c6215310932744b5210bf27c50c36cb70ad25a5d89d26630475d391728f8179432425f4a28b718f22c22c452e617e27d2b2f41f45154321cd3)
(br 146
(k 8 22 0x1022145d8c717e2b46089c8949661765895e5741a4451491dc5155b05995e9582ed2316e215570b366c978b1a3a15a4f8678a1a962b45d95d0ee1ccb3aca24e27cad92933a6bc56d450bf0812ae31c598b9525430774d450d2f025c9f5246d9434fc4bd5d04293e958a493f48ce30ad1391391ed5716689852c4590a0fa639b12f64fca29352ba2cc4fcb38ee604909a613f44c3d9a12ca62444d4b32a16693895a8e2bc4ad4929e06b594a49132e2484d314f36c614a4a8a16eaf8488c72ca1ecc1aee4bd2d)
(k 9 38 0x16625a4bca18589261b4d3090a864ac930bf47c5999534c3b8db13629c2c49f10e28a126ae99a4b426d2f2b423e36c5e95a4b89d0db2bc50c50cd348c0a2a86224d32b426d2f1061dc1785693929c3185693e17ad292310e4844e8af2140268ee5689710e50cd319c2cc2ccbd0d225c9889d286b085f96a0ed4e4c70db06d264c292315e2f45a8b313e5c95b0514ad36cef09394b2865945ca722bc6392f0614b45a89710627cad8bf23c29450cad55c1a631c669672e66949389d2b2474c79812642645ca3e2cc5a94917a4b4e312d13934c3388f32a2d44b89d17218c438ef1c631d130c497d0ee1d450c5eaca5c4b68ed1291941ed6115e0cc5952d1654bc126ae96d2d4ad32a4743189f30a4d4bb18a0af11e55c91893264a199e1454e45cc89893376564a996109ca96b188713a16c6d9a618b4e4e311f1ec47d4f06b26c26c29ce32ec47cb396b16a38cd289d242d792314b12d36c7191e22638cc506990a47c5ca6256c0bf34cbd0d347ca586990e31cad88fa4624238d730bb2d42f53313610247c939b61364e821cb89635946292f28e428a986912689a8619a1ab4e51f25a274b30e32621125d91f0e354c2eca9a4624c3f84d99a18a4e889a6619a44d6b09b52c1534cccd2cc44c7197212667aae1de1b69195e5b84981dd2b35a4a4be84fa7e52c99aae5cc07755c94a56c291f15321427c5697d0b12544297a0520c55757d3429c8115452c251cac94f098976ab92959417634c59a8a28ad58ae8598ba51c3a97e2a61e8198630ea1a89d172a185a8bb4bc4c4515390774fc97aea0bb50c27236c7758c4e53316b2b6d5858a460eea397715b27ca585fd4904b55c97a560bb1dc5fc3709f12cbd4d42c2a49356545ac8984d0db594718bb27e2c2a289c96612e94a3a1a636c514b349c4e44752b2bcc1)))
(br 146
(br 148
(k 9 24 0x4fc38c5055555c595812a48d99930a4e4a28718ca8c712c304bf0bf1825d853a9632a918719620b52ec6da361766a8a28214b512c449e61c612c4d8b617e36cad08534c50c5f8d31064ac2d84293e6786388332a30435524c12361ac4d9131de38c4585d0f6354bd87f18e63c678a51622b48d11b1452f651caa88f50c50cc732a29c26d2303517689863a5614a2dcd305391a5fc479a510e55c3d8972362d45b9aa2f64ac4fcb53cc2345b95a508668cf04d8f65085b1c619a568b71a62fc5144f9820cd182a48bf256474338a51a64e45b8ad5cc63966176312668b716555c678c71122cc528d50d32c4610918db2362363fa9218ec29351491849888daca4e42566daaa16e798b388d5ec6ac599572d4af14b14b1492ecc0ac62c6a18db14959c978a5a822863cc8e9414fc719731635ac524351234c450ca2aaa4d436c26ab19c6ab8718db14266479aca2ae898529354e42ae719450e34fc898f35fd1f)
(br 156
(k 9 33 0x1a626c958af1d4569271e61dc668668d32c4458b8976508668da1a62c5d90af6342c5490a13143145689aa922c63e88b14929cec8af0a72840e87f2441765085b98ece84c81c942a284d4b11325846296630e1fc8fb521327683ea620aa2c4410cd0912c4510b115a36c0c8110820a4638b71aa22c2688d10a294579a91842ba22885058945624508c510a724ab8c6acaa484d89f09f2846d0d30ad2bced0f34d45745098e1421e8ae8b126421c4c8ed17e14456ac2248c48d30fa1d42c4528bea622b4610529081493b13e2cc8f8af099114208ad26a6ac3e8b1292234c108d034cd552434d8f244122a49661f4074368d32145b8a498218a52458aae0b10abaee4ec2f524699a90b122c6687d26a188a3ac613e14812234c75584669322c2d88488d316655ca10509661826d8cf17634c1f4e301d2144501d13e2c4768b728e1144d8993120ba1b462942a283cca11a92ec6a48d182142b0aba2e2524608a488529c1748d06d28455d3510455c3691b0fe34c7187b08a33c798b717e22c1e6468451661f4c510a9885da423482644f85714e608669421dc6786795e1f41826d9da22c2bcf30c72ec2ca5091a292a287685d95a4885682e9423044d0ad2cc9085d8e316634c428cf18e308798a71de44c5b8539665946785993e5cc428e3242304c516431c26c214c70ee6d9550fa29c29cd301d4d336c5fb1a1825689f14a1a647cb301ac9b31c5387d13e294478ad1da6348b16218aa28a28c735aae861c7512b1b44f86911e5145991b1163143b94229236d211e60db2b421cb117e1f44f83b94a28413ea4965142798c708f484bb0c10fe2426389f2362cc768ad17e1365b8f32bcb9)
(br 164
(br 118
(k 7 20 0x28a2ccd315255c968af11610a27ca28b91161b65398e56c2344d92d13e174458c70f65d89705d89fa866092d2d656ca394f12e27c9391e0b134cbf24215a2145f4b292723d3b1421764ac9d98a2fd2111a584a792b2965144484b0c222c6d85f97249c628ad15e284f308f1362fc9588313e34ccf)
(k 9 27 0x9f9712aa27eb18ad26a49c31c9687192d55c2b52109f2144ed2f2cae48b196a13633c484bb46c5946a9e61712ec2cab19061c6a387f2aa4ac34cf336c5ac6d8cd17237a97a8a07513e6097633c6a8bf24623c1d48115a28e4f96a19a2d4910752343045d89f25a234a292717e334a70db0db55c38cb52e433c4689115a36c8b05d9b654833c5f8d30bc7d0ad14e2d851cb948414746ca297623e6988b10a4846782a46694e6d83047735427cbf02b8ea35481224224579a531e33c5f97d2423545a84495a2e836c36cc10fa5d8e3059214304d30ba15e354439651a654847916244594cd24e15267836c591525a82a4968ad2be5d8cd1c634d470a71525f89ac681824087d28234cca8cd2ca1a6428548a72fc4b92717233c1b65d8d319e3342d8810da4689f634a28a11141e6204a91672b42a4b52cc2ec29c8f122554959231c63345688d1e62cc610a395e1c32ece318e0d22bd2327612e5f84791214f23c6394229c4ec9f0874ac4ac4389f142122579aa2d648c2b8e32e448c5f90a0a72ec4591f17e21429c9117d2d44f96526a51c2fcaf1427989199e6288d8b19762fc4b8a708a2cc7188d8e314351c8f25e246608b1b2a1aa23cca8a12aa4bc608c60b6568918918b67989198d1fc33c46c5d15a3cc77ad606911a2b5890720bab88b91820da44a8a1e6b28b893e2aa29e5d88b19a2844b846a8a4ac634f311229c514d31720890b6a2965142569b61233346089b14225c4f8b91aa28e6985d95e438cf8aba369a83b8cf15e36c4d833d1b0c524436cf313e3d85f98223cb50aa9b62bc548d50fa314698bf11b26c5384395a2e41c89f484b1))
(br 152
(k 6 22 0x1572dc50aca584aa95d1360bb1c62ae2d4db5944d84a0e42e92314a2cca91894b455da50b30ed23650ca131a114b18b523e5d5991652362d4ab91d2ea4085ca424d42d945)
(br 196
(k 8 32 0xa78e314b2148995b594ca9ad09f1d451da50f32bc4b48928208a9d8c7947635611a558c25a6956117646cb295b59c2d8c695b15e5985a9675740b717362c568bf16a368b3584588ed076ac25484295e4c94333a31a0b2b5e549b50fe1d476977584589a12b6aa843aea2822ca9fb0a47c585450448ed2145c8690ed2840fe768fa2343b4992ea684668b50d52c43a896aca16ca2b0215529e428772d656cc69a5256674a095d28e112554ce85b2ca9d8b2ac62aa5056715d50c2c4b31132465acb39432b627e4495f2c66351f09127650c2d96316a31c6d95e0698cf17626c3b46d0ee51d3f236b292b0968da588638ea10e44818eb29752ba54aaa50847c958da58c5853b191574c086a8ad074aaa8ab8804a449a608a5f8cf15e16e2bc75089764429910d33b4308574b70f62cc468853223cc6914131c6a8b548431aae85d829594a5844a8a33481)
(br 162
(k 0 0 0x0)
(br 228
(k 8 19 0x939412caa18c5356b185092716c5959d1412cc265354d4a09bd32a6743694b2bc8d8b51722c4a9089a4eb298563c52d3b16169450c53ca10fe62c599354fc235656644499d34a684af99516a634c28b947c152c696528e4fc9a93b18a6742d9851615d55702ccb52a41b5652ea184c887518a2242d9856c444c9f94f342654a388986d504665a527616d2d1570a904ca82cc95e05e9d85b142be86643b4855841654118a08d66421d2d2ae4485b143284664a592d1123487688a13e5c8d88cd1424b4c6a366158118d14122521)
(k 9 32 0x3da4212d0cf1dd212c25944c83b90e51c77896b6649c8f1416ec2f65495b25e5ac16ea09e64d4918b8a76654c889aaea52cc2a3e1e62ecb889b30a4d43592b2bc6745897169461cb982e4bfb023b4b292725648ca5b3a614c896158c10e5493f2ba15231d2d2424d44d51f62c1749683b8b90b936c7791e52c309952561728986d8ce15d2e45a96e49c2dcd3163242644308b1102568cd054ac25c4c155463427d5d2426284d4292aa6543488d2562e46154105bb0244c959632fa46cc289963447d4b3426449382dca93422b4ae9351321ed6114118414aa09352bcb30b614725a63cb90bb2bc14321d656bcb79952ce31a6285b3b2132448b344d4b53c21d4734264c62d5b2ee60491896a561528d85498b4fc21d4114128e4ad670cf3142bc63ac628ed285b079a9648cbb847a8247459547093b5e9f9812c62bc990ed0da264d2966b08b292714b15e4fc59972be804a368a121c2d8890fe56ce99ab2fa2caa196733a604d296361452c9f96323a5fc448c564458453ca198e2c26789697e15221cceb026942d95b166644c28c55d4408579812829a8798a7a962bcb592b16144c2c94308549cd095b102aa8c0aba02ca82c69811915943b5351415ec9782a5432de5ac5987516156c448772fa48ca398128262c9aa7e29ed08c50f32864ac5795b34aaa83f92d12d2643099d166554d08c52366355d5c456c44c2ed5b4fcb38e32c65ac9a94324652d1f0f30c5554d092d48599))))))))
(br 152
(br 92
(k 7 24 0x154508851a631ca38594428551524995a4bc664650da1f56315d0db2d45793a1144e4a491a48c23ccf1991e646c9c8ad136184ca86d0ca474b705f8c72dd2d05d9b625c578a10ad2fc678c711a16e369da055554b3018e4f98225d5d14251c51d5519e5849684196e214c5036d8f18e34d492c62144b89f28e754498b325a33c5b8a15142ae274cc9e623c5486115a47c4294a12610a9789f29233c2157d11a16e6294523a5b44e94325a46d21)
(br 84
(k 8 28 0x6093a5faea3042749555c368c708a5241958d16a1744fc850b702293a55c468f3305330b52ba5686d8699c697815a2755d6a41c84509217442b420b55952706d8bf55d2d15926aa185d8b546c4d44b4b72c23042e89515a2d5c909d2c66a8554294f3274b68bb17e46c6393525a2d59903cc094b721440aca2aaca82d0ba5f4ba96d24e33ca184e9631e66a91b11ac483cc2d442aaeb2933236354cca3a1352744a8b52cc2aa4289314146cbe95926a5241a55d04287194eab91b0fa574525350ca6088d871aae9782755712b554af15717f5551f1652e66345fa4e50d2917518935521)
(k 9 27 0x13558ca392b2aa6847984d0ca2bc2e86d050b324288b0fa634176ab96a276a186d9da2cc9088d08d0c12044189b304918e325e6283cc8115e234ad0f3214288799421453cc9d93317e2d5650c10ad28497a864b4678a292b24633c638af15a2846993316a114969c93540e69784b9c61475949a99950c55c8519e0b6698b29333cc57455c75276ba8be98f354590f31761025a8b2879aea248cf0f324c4eda50ba624610b1856b1a5d87189b2fc57824a5a8d847c2c9da0f3204a98cf314968a12360e4b30ad32a3544a8b53129089d08513e06511a24c9b0c50652cc9d10a25cba87508d2bc22823c3d90253855d2b27cc109f51c4a89b2049a94709b3b4b29c31b624c4789706092b6fd450c14cc578608ea484458953cc174a119e31e58cab890a3651c594f3354695240b518d724d48f30ba254508c718a27c692b2a485086a124164390c208f17e2542e8c531a164498b3524cf02ccc513e7443a82e96a28459460b921e6aca923542ec9d0724083296e294292c214212d2841d55d2ca514308b228a3681d44ad7d0ba214590fa114cc9891aaa48b305d8b2768638d5234628142369653141fcab95e1e64a8450a734c3b4578a7304304b31a4528292be98a2b45b85094a1422c8920af1844d95523e55cc49492da2ea6289313e234ac98d4853905146d93330495a922b42c847942564be8a1aca2946a86aa6a2dc594d689b31a23cc48d525e5cdb123a66405b0aa294d09263546d94955d5d1570e358cbd96510a654478a0a2648c274568a71422948d24e33c6a97363c48c9595e2923545a8af1da2929aa362464ac9f8918e31a6564b696527ea4a3e145234335552b25ecbe856ada2bc2c8b71426c44e8ab96528a5644eaba2942959923a13e9a8d53cd29)))
(br 142
(k 8 24 0x2c25043b4a11854e4285952ea2cc5a853c991aa1ec5b8c14d414295a8a28a30a9597259428a95a5223625a51c97859a6a95ab632aa59bd34a51c3b9532d62e49393319958455d451535c455d3b15b4b52b2ca6045baaa2565ccb89352664fcad94111229e5d49793328e56c9aa363ccc0895932304b29c63120f336c59869a964ccbf8e333a9c89c98d312a08798a5b124489c97625ac88798bb272a28d48a1134625811411e654c46963166548c49410b36a55514b0db5149f9390f35b4a08b50a917aab897a562aa608959aa948b699916a554b947c296548ab9414a455cb511a2542a5330a95d44b4990d51529d82ea44aaa3b53f079ad651cb0ada18955cb909faae16cb193328e4ed6504c88b1c62ce4d96e51cb68ad1e62fc61c3497628e6a8ba8c717459a728988d889aaa5b42fcf30bd4e46a88db224bd21)
(br 144
(k 8 26 0xbd3cc9c811cbd23c2ed5724624c6983a8554b71023d8bb1165f83225b8812e64e4a09472b25d4bd53c2f49c8b9574514a3a762769a858cb716e254d34bc4bd572e65d4554db1894fc2bc5b90a25e55d6b1434e42a6564a49a932a514bbaaaa08aa8bb2cc38c9ca663122e452939266b6834d5f2ae2144197316e58cc896b13e4cced0699334bcb988b4b42ecd52b63125646d94f3525ac675412e69d8175a919d4a49ca6a2b2524948529766242945fa8a15a2e8234bb282564ba9332e62d4db0ba8ad1daa497a312c885b85f9c64b44e8db2142b4b90bf1769c894844a5e2544e89f4d456c4d4bb354f347c15a2e4bf18a5c42fca913f2ec6a57d0f35b4c48aaaea34c5545da723126149c96b31c66455d29644564ed0c896e9d85f8ad8bb2d65ba5a1914a4d544c2ed1b0a917617e23e5ba5217ea495905da869786797248c2dcc50bb46c565350b118a2e442a72354ef)
(br 150
(k 9 26 0xcf2464cc2466a9765541aa489331323b4d30bf38c46cc509f026d330da2d8af1525042bd8b05e5f8c51162444e8873cc274504f32922b43cd392aa314c48b92cc1642e94115a284d48b9176bd8a48f3282162508b32b22e4314cd5142ec524ad14f13355d55132176488a59aa23cad8ab88748c2ed2b0a90a919d2caacb52332448b5b121a554c5d8af2eac898b18961455d551592562b5451532e65fd291531734fc4492930a2bca109f14229cc69570d52a4578911452cc48c871061aa628399a6a48a292f1d7504a496b53cf30a49220b31e6bb9a915eab8354910fa2943cc34b5226415a589652d650ada1a62e679a9e2da34c2446152c524369729ca3e1aa2a63549d9752da594aa8c54e44acbb14f4bc54ce311f56c4ad4915b584224cf31c1b88726c5c8a514222c2e46d02f2444f8bf0fa0ee4c84c89f16c10e2723d9765682dd3938c0b65d8549aa2944f96b17e264450b717e4984a4d50d531c368c29326986a93a2ae314294ad2cc1526aab605b4fc5c5570934e42049113e5045989d10e2b22ecc53cc17a5b8d31572fced0c71aa56469a668984d4a386da964ecacaae10a4d4548a52b25549111b23c2a6b98734bc4bd452f625e38d1f0569229193314f2642fc718bb0d254d2b06d139334488c52c28985b913354ef)
(k 9 29 0xa9823ea2a5655c578cf1de1de6d9334bc918959330ad15730446a8a1a6c893f24e7184d92f14938cb505e95a5298130a2aa48c2ed4530222c779aa1631c648d1f24e4fca39332dc28a5552b2462a49f8650b2294509331de604c89662aa1554ccd52822148f95944c4cc4cd49226b685757f1de1843059519e5b57d09796347c6d9852e626c5f88324e5049f95d2663556515d2921766a88f96e49cb2a6a17b2c61b69389d16634ca591f12f4aca9aaa08f08f24c22c9716a21c6695a20cac8ab8b5b3a2c4b7038dbd39a49cb3963524c151421c564ab9de6ec5a89d2c657cb693f15e3b4958a50e315c6786091abe86bc10d4538c6097b59451581060afe9a86994524622c2d9aa1272b2304af963554b28aaaae6051350c26619a46aee5acbe94725e5cc9996d6542b45d17d11ace8a118952d4917f66434ca90ad12e2bc4689d14234ced28a38c959412fa5bc5a94729e5cc999a93922a6a5a92292cc8a4952608c88ad2942926094b3025cc38d630ad5b4468af142c2858cac99147ca58a12e69f82fd435941753508d1766a85546aaae898a494b28e53c469531c64fc51c53c568674ad570b2294c798126a354b2aba14e939e616d19e9592f0fe53cd898d12b5f4525413522bcc884ad353bc768852ca8d85e82b56d2b2214cc9426a4176ababa17657ca098d2fa11a5e91b10a5758f1353344acaf0d318eb99470a544c2e6ce9435942dc2ecad15e44c978d53bc7682f4752fe16e54c219421422e9350fa1426a8a99e615e9382286d97a42aaa30539)))))))
(br 119
(br 145
(k 7 24 0x50451a725344188d5d46b8a90f624431cab13a3345d4b316213d4e4c512d65435ca51732d41666282ad1f2e6584a395d25628c2dd3b1674b48e98e1ec2cccd12b26d250cd0b52ccad07d1392c2558890ee284a585b2562c42d4d70a116e5185094b16257c5193649c5752d0f62b4284408890fe294588912f2629aa08331c18e9c9c64ac5689523235c5989b1466083a86a87d25aa096115a2d4bd)
(k 9 34 0x2d614219a49a8e304a788728606155ca19852dc53581063850aae558b70d2184a6a4a28e9e838d2527a8f86a95554c19aa799b11e21c638d70bb2ac9ca5a2d61aa4c48d9262aa8f8498b62623482dc58d6b2a447c6d3324fc2da4a2521aa49b0224a3b8134a91aa31c348c50bb4a52d11b06d2dcb9055ad627c9915b2665e4aa858a5247d391575f44c4aa860a7aac847c4996e31c6a8a7a7218e2fcab25a4ac418929ae9084c4dd96b55ca592726656c958872ba4a44596d157555475042661f4529a911b61529153644b08c29724649e8b52f428217a2be6aa665b92504c51b27e554b709319c2d88316635c6394f0feab849b421dc5aca10b733a4392b15f0bb55d1f0bd24222c5d95b2564e4a685b9aa2ac9f03986711f1ec4586b14229e3196e66c438830b64ad8f08127e5f4d098f1324942fd3360c5cca686123259ccc87d14d0ab55d392524c455c5d8b74fc3d88706696e8f8a106116a5e85b93e2e2464948b72042f54f2aaa98142355393022ae5a8ad2ac5e94f31e2a22fd2b0b52ec156c299b2d62c2958e30c659ca888733263d250d54cc4949c8d60b517238d7319a2ec5b95b18e494a8916a3857d412aa53c354aa88b19a2ecb72a26852d4742dca3aae5ac5f95622c4882f2aa27a5649092d5343a849a563569c863a862742acb589d1622d85b84c95650c298e612631c6b0a5122315250bf17c0ec31cab1dc2ac2a4b746c2be6a8ce13a608a68ab2b431c5591e1262744e4c72e42dc548179223d82acc71722b4244b10ab4a46087b35c4c4668c51822aa5f92e0e62dc3d8990b94cc4593e0c72ac8d07b0ad2944088f0ca5645b83098a11a3a8495792529e85b9255542349f15554c5e45596a14a5c8d285a96e4997618a11e608bf19a5544a82494a2844b89d047a4a549591532d45c8559261564f86095a0bf4f45ca661252fc99093142264c738d3b))
(br 144
(br 94
(k 7 29 0x14350ca986512a14c9f9892ae5b96d2662d44687b27a3b45893b29a08b2e45a8853cc2d45b8d213d6a45895211918aa69760a52a45a8c5176958348a91742e442a3a1721722fc4f8bb0a20e4a393329e4eca691d2da519194e45d47688d336474c48511622044a9192665682b4610652a4408a50fa23c2d51b1624e52901115248cd5)
(k 9 29 0x5aa826649e96d2565bc9891d2be35c3e898845a722349e93f26613623d411332825ac4d95d5fc2a5911314acd50a911d4e45d8a0aba534ce8cc96a5b4a30b5a561c6bc93115d35cf314146cbf1364f45d91b27228c8c8891190a331ca511a1292d4ad0a32c427cb913a2f231c294bf0c71a49e9521022142dc4a8a931c530aa97e7185f8bb2661aa638b535c3542fc9516227c5b0bb18e598a984992313e23caca821e6505390593543546b88f2465a89195a3b851d413155708da82a785f85491d0852dc2d8691762748daae314a69da0a397631cad97b504b58e31662048c8b729a928bc9aa5d8b72fa3b48e92527e53cb69a91c615d5e4188b71aa6bcce9432fc494d30921aa6386a4639431aa234a91a42ba5e4d514a948574c725254cce8691aa1649e89d0b15e45b0b715a24cbe93d2825c8494b93129882fd2534a3545a8a09261d4b68549da4a44e8ad1c64285f8b90ee21559092846b22565892a63b43089d33a2d46a86927a2e4565315345642dcb931431c134a323a156698bc9aa162998588c504f88b294b90721465ba4a172348428c51464aa729d8698c70d317635caea860faab8535294cc2a4ed0af95d176c48ad4943b44ec988611da5552513a48c6bb5211d2a4348931da21ca689d2522ed1b03097e4942fced3cc2a4165d93543cc2a4d55646245b9550b74944e8b31aa564295292c427ca695931416e6293d0ee24c568b918e2fd194b45044289e96e1524a55512515f46d3b11b2b418eb58852e41272dc55943236a08bb27a4782d5290ee2544087d3126a93119f2d6555391431da355591551aa5c4448ab2be2dc968588d51daa093b24a2826b93127a4e413e5f9722b24e88b3cd1f))
(br 149
(k 9 24 0x14d4649293125213c499593cc638d5129504b98d30928a11e6bf8e30ad2f54717635c9188c8c8aa22a2535252aa3541a56127a24a545390ab4c4ac85ea829f84e5250f3474ac9312d64a4abade17a31ca09550bd4e4498c5129464919732622ecb78d51aea982acc71363cc5686a9763345e8d30f335c5196b4b42ec639af33a2b4b78c51574c4418d325235c798a34ec12a464930c10a94c4475192522a28d854a7aab88b0c51e6564bd09f9e62cc9b8ad1554749da5a25a2ac5e9192c64a45988b18c32294816c932246293126e2d44c8f335431c4589694124c6289508b5549e931266465390ae9612e2314408690ee3ccab2aa58c59a4a5f876a9a58cb5aa65745753b17a52c3e88b1515049f933132276929270ab2845ad1909fae6494508bb1562fc2fced1c64ec3189d9a649c474bd0bd505470d526655c9286aa766a48c87d1da968aa8c512a3544b55d15d4ec474b515d14294852cd722c474a697f24c4753f0d5116284cc89509330454a621c617e49a82276928b9a4e7982146a9164646293313249539094a322a44a8930a92c45e8911422626a83291215a5c8428911729c89d97112a464768f31362cc672949f)
(br 159
(k 9 27 0x2722724c8d7176282a997f0b7654409311411843e85e88b18a35cca8cd16e204599e650c56a5a5442a49c8b12a22244389129aaa85c8ac89d916505393323044492315a1652865c4c726422ca9157624505372a2ae8ab896a76998504b92d431ca19612ae56499af20f32a4182ae8a917a5c93b246264569da1e6a382f5534f42ec3064fa8214a664be85d1163b896a9a1ae9182ed1f14251c919e6246ae8574b94ec27c9d9021ae1472fc850d62b44ecf313b2ec4d8a39a621c5985b9894b44eca10d353415a69a46172504c11411792969d92d3545049d95547c51c5954132a988918cfa8e4c4a6933664a919f2ae5f4b996515751c9da7207735c224730b623c6ec5b8c65544ec5f93d4e44e4b90ea1563585593611a718b31762ae51c969552c2574b28811aa2848705ca762044d93e63a4a0bd2b4265390c5304a789f26649496a3215a47c08751cc717e534671232f434c5d88527c53448ca68ce17ea891929e4083394d28e6644a9190fe2fc96833a722e95314d12529a66c5498331e5ed6523e26c96afe2f251cbd89b266498175411024c431d3925a23ecc8639262f4d50935e4d48c1172334ab13b2fca89190a39564f85497630a2ed3915a1822b4bd0c717a504871231fc2be4c92526263c54b16126bd84c8ad1ae2ed5b05da465985695f26ca7aae26230422c4297e4645a8951267682844f27209e5c86a93927c4a9572a6152a784f97e26c2464a9252cc2cca09332f41a652d391795349287333663c2f29c8b2a4a359570bd2fc5989b5fcb70d716a17e3055727652c2cc6baf62f64585f976284504cd0a92442a4d50b924a988494b34e44e4bd3cd1d)
(br 99
(k 9 25 0x2aeb59832e65bcb096327228cad94326e1565f9aa2cc24cc10bf2d43054d28621c2ed1f0be0fe50ca596e4dd5308e96a8c80509aa47b1e15c2f8ab5748f88b16e475230bb23e58c47d1d116bd822d5d2829685954b51c529892e6204d095b2b22dca685f2ba50c9baa60d55749ba464c8a38a397e9981412651d352624ac95d26e1848caa6132918c1266b881fca149417e5bc5a9262ac1f45736e306a38cd1432642ad2514b2dc2ad5323e1569991d0be4dd3b15308f4ec2ec47a5a58cab8c4ae2244252a990e4748f94b232a785042ad1d4e42d48e8991366a851a4a23a4488e96e2769991907d1364b44b53330a4942aea9a762d6bd83ea6e16e1f54d4a45551f27c27622c1ace327226cd296323a11e598bb0b948cb70ee2345048f8bd29a564ae9632624b4ab89ca9e4ec9195609b48d6f08928c5fcb783087d2764cc45a5226452d1d15547c8c92d24c116264a395b3025d49b9412463f94327653c5181f976a98bc92327652c1f88d2de1dc3f8d31664dc458be16a116698459aa55c609251532ec4d8408d528222cab08f96e2ac9927d67)
(k 9 29 0x7b13e0ca564bf2722a48c8122518931162b4bf4b44383cca30ca17e5a9ae14aba86ba4619a5b83f97216a4c4b897d1462dcae94d1262345497527248c8c98217e1fc4b89f1822d476836946628a695313e2fd192b2122a5a5a27a59c6a95551c53457423d2d3cc6a91b2f659d3717b30aa188c92d49c4b51f27613e1465d8ad12251cc08969e6ec88c8948f34b44789f11f57c2444f8fa252a585aa76c8811656b226a4ae9522329982dc9f11b28628d530b751c9e8910d52b446c5993759cba8f32843cc1da54a5ab083b4a689f2ba34a5095518294aa205b9da8c95523e116549510c2b887982c51923c308a92e225276a462a613e9693d13325cb9030a5212d575a912d2a45ca820fe282185504a32ae968c12ca4f48c9231191a60752e42c4948bb2322485c8b2284a311a35460aba27699a725e8348a91290d25b86113938c6685997617a2a4bd91f16e2d54f0bd15255c3e8bb1822d4b9112166595190b55e4768ab9ae8e88c8919824c85089b86091d4e4a897a2a4aa92726247c9d9331124a925)))))))
(br 107
(k 9 26 0x4088f8ab962594adaa64bc2cc8f92525e32c47c8b4a4448a58a32b64aca9246252a387512b2542049709758c32c32d2717228c5a97f16e4dcb895d2c623c264bf1524bc8f85ba3625ced02aaae1ec959372760692d455d5d1da23e4e91d11f4dc4294d46ca588f14732c504a692b2de4e49d94b0974a49f15713a27c8f92b2962564295b57c1fc5cd1b22c1fc4945b9da2d4518d517219661861a52938464ed0a34a48fa5a90830865a4e28223e5a9292aa5f8891213b45749693223e49d2504c89f47c478771962849d94325a2241128f9522be4e93717119c279632dc2425489116a5ecc094d12d5942d9732de25c2b4cb2ba24eb19391424eca191623e2364e8b12e4db07691f0fe2ac2f8cb4844a8b329619c9c8912564b4548a59163045b89924c24c9485ba5a4bc5f8772b616e5091f45c4ad6f26261c1b84f29a4f43f94322c3388117e5449b92f12d142938cb27647c39898aae46c4a98a2a25c4548b7182152988c32c21da12e5889904293147c4a95b246654a92a2354a39655044c4548da2d24e834aba17212e8ea7a53416c8f8972a22ac598d525608f1fc8d97e30c9e8b949447c6592224a2363b48529a284504b127a584ae96a1513328e95529a4c4ae8914e4214209a50b2644ca9692765d4c491d065aaa474890ed1a46a88f972534619310b92f29e8ab8692d49ca420459822945fa622d4c50a912255c908c54b53f)
(br 95
(k 9 26 0x10a4749892546c2d97b17b0ae3ac3ba422366688d8b53044f8252ab92e57466aa21212a29296316a3b4ae8c10ae32cbb14125e548908db2cc24abd9212a6214b28a895346c6582cd1f25cae90e07f46d2b0bca36276ae8eb0c61b64f88c92a24ac296316632c670772ba2a2a39461411da2cc90aae4ec5e8a32569687588fa4a2ccbd91d2de25eab8949252a258c43aba19c5552b146a78b191f0a52ec8d89129e0aa5a9190a50db2ed390ed4c42ed290b519c608b78ed28657cb594f0ee60c8f96533e4f52d12d121504a30b917a618aeaa22642624842a98730aab9751575748e9190ed4b4a3aa623651ca8851a5a958a88598db4b4908cb1211dc214b51322428f9d69b89091b1861fc8f826aa624c3187713e2cc484eb0ab08336c6189351c3ad2d0e328c2a4464b52f4bd96e2aa2f64e4608a513622455c811571a41729c9265a45a84492d484768b2a8e67c4b976262ba8ab8fe2145e92b45c4ac8b92117a25a7688d96219c4ad4f12132cad95f126a58ac9525743097519a30440a621d4554891621f4304c50c11629c8acaa2272224b28370a618a3096f16e3b52d141262225790c11551d436865112214b907f1762b49c8b92d41764486718a4e54f0952429e87189125a172769862e25051b12f2642762ace31663b4448b11764f42d88b9222f62824886d8309764493d16a4e446c991568f85d86d2e42a4c48b30ee50c5291728e7142e5992565bc9c94b13958caf93127a3b52111f0a3a3e548b313e54c978c53ac1763b93d32c0525494319a214e19b1112204cf92118a4f4989394b5250a09262c424ce311b2dca189085ba7a2367192e0cd24c5b9217142cd511d617a2d4548b91126d85682c9820fe548659d64b4a89212862d45d8499724c4ed4753f)
(br 149
(k 3 3 0x9d3ac458e3)
(br 151
(k 6 23 0x9ba5a25a5289b0eb4a453d5b0ba29e7687f1c663cb98db45c5588baae61c938768e312e9f92328e46c518cb)
(br 91
(k 9 28 0x2b23046294d1315053f2965449c83aced4b42ec5c97a166518a909fa3a5a85da5227e32c8d98612a3345e83a8a330c5d8b511d21494894a5a908584a94949e93909f4643344f09f4c45552929e264cb25a60c5a8a32ae0592624a49c9436fcb18a311648cb992d13f60d7b04e93e2d49496530c4947692154c5c86d98224a30ca98a32843aca387f09f484bd13f1c64944a4b33152712615262422c9f89299a5a5412ae12e769650cb4c4a89591313145c8769820b9564bd1252ae315710a953c1fc991374e44e4b50a92722ccac89923613f4848b0ce968aba460cb1764f52118a9487685da824a4b59791661849c8498b32d666832d7b49422d2d16a8e85548b0b1152152568a1494294491692f6c196b2ae081284b511b16b4e4bd04a99a2c45aa4e3b44c85d83fa4e46c5a98223a5c8938bd8fe6581fd3f2d23b45a91b19cdb47c136ab88f86691d0b2305552ca1529888e97a3b4b095d0c12e44c8c51212caaca7e48c8c89ba96296948aa98723a264bd8b91060feb988ca969c84a48caca9388f8c51862ec90a4a0492ec949270da176ab89fa3a52ca1047d5f2ae27ec38da66c0ee5da461252ed211064dc2494b4b44b4a794b27e3345e8a0a4218a242239762e69c8972462ca19a3f8bb4dc2ec508bd18aa38773ad17)
(k 8 38 0x5042ec9293123a484bb31e66c2eced2ca172628e30b29c661a7e162b988345c2e69f8c321c66d4f25248ca681fd174e40bd2c20729ca2e13f45ca12ecb58850bb55d372760aba825eca7a7e4949499612e22e474a193b2b63049189d29a3b42f9764a44855765c2945987b1da4a492b0e23e4dc4d94d2ba4a4419231da31445ce310e4ec38d5730e3981aa909392e68b92529e5349194326e61c948c5196758475572ac56498aa21821d61c64ba7e264ae92311e4949c8bd29a50c9d8cb36c57c1b6b291f16630d171062ac9194d272544a79164f44e5191571da4eca99632ca5bcad8870ce544628731c630c9b89b89c93754c1a97b08ba7e3b86711f55c499732ec3acab15736d2d0eb27ea582044593f2e64dc4b8949da52c9885cd1f3048c92d0db19c4942d5292423b4659d625aa88b911f2f4494c51864f8e32465349ea4e15d484b59372c23b47591924e38c5e92551c8d8a3))))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000002005004400000000000000000000000001, 0x100c0018000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000000001014000000000000000000000000001, 0x440d4008000000000000000000000000000) := closedAll.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, true), (112, false), (106, true), (136, false), (133, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, true), (134, false), (138, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1.result
