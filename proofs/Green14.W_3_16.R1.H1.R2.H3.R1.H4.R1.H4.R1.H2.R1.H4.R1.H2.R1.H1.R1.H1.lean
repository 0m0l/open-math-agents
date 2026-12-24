import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 2 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1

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
    ClosedState 0 238 (0x200000000000000000000000000100085008000000000000000000000001, 0x10d5048000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000100004000000000000000000000000001, 0x412dd249000000000000000000000000000) :=
  ⟨(br 97
(br 116
(k 7 22 0x4c942264950632ec558a312d2dc2684c94525a484608bb1f49882652b21a484aa9354742542f10510424e9589911e0bc3b92201d2645108b5040b65b88f19423ab287f2aa4d46085522411e1f45593222c9c9210fe4d84c91525a12aa08891564845d85526a3481c82bd351561469192a12c458318ba0ba4c97a08a49c2a9351422cc4794d2821641fd492422f53d10d06925511)
(br 136
(k 8 23 0x4a87107f26c5188f1064e91d30212eba84a9270cac890d09392a4d42796d0aa4c48e8a31769684aa061cc1c8558ba0ba304d10955941c4ba95508a1343385d2da18c6085515e474b28b70bb26c5199259d2d06a47c478b316e1a4c097108a40c9e94d2aa4cc136879272548e97513a4c8ae832a0a4d53907b12f1dc999030e60744883591e1742862a92a12a9385b89516411e5b91611e33c5789312250c2b09b0b749c7f04a8d62dc3fa6a1a29c94a0912545d8b711d4d515)
(br 96
(k 8 25 0xa132a4c42aa6a48c7517a0421a4269712b21943f88f0aa5ac890f21f44d44d4bd2544d49d11322e4c8a287f1351c4c907d20a27464a324744d4175051924742a8650f61124e96e13226a87a061351134142652328e5787b113192478508af45c45c5f13357c23d0355c2aa0a19c688ab112474225190c620a488af0fa1fc3289d0890fa2bc958e32f4324598a226a34816c1dc7b1462ac4aa6a2263592b0e30fe9887d1d4478258e31121662e8ab13551c9196511e5646486917a28d271271664c82246b0f213c4545b0e65bc9389711e12c4e8518f65ba5e15e0bd5641fcc924647c9b85d49cfb03592728424c892b20eca28498ba114324950fe23c1d4a3091194288479232f415e5e82e9125145b0a125c32469034a6a4e89392b0fe23c4b8938f61143285d0b64e42896e0ea4b4a58972ca5149c97f28e1fc509f61f613a319390ca2265b8bd26543)
(k 9 34 0x4da0a28c41457a264c4a287b0af14615e478518f62ba0f8311365152710f24e1325ea5a132164908d11c4225351230a349c1d53528428d5325a8996313a5143f8e309ca265291d15e24ea498b0672ac23c1f9492461643986b0b65988aae217b26c5ea1e02d9c6939712f62acb9a9611e908b998724e4b46897b12e9a89cace1354549c927292484b190f1662b671a32035a6a59c5989925a1e49389d12e898e34cc38d1708f23a4cca396b29a554a498b2c652cb3855a6a8187192712c136899312b258ca292115652c28c3f2061fc2c8e322e2653707184c966938a315640c9a9671ec3244cd192de25c3a8a10562cc4e94b0fe2651f1231364ccbb0bd8ce95826d2b22e12c359371761ec9a9192ce47d5f4bc4844791f1321fc8c95b22e12a93847ac65942f52d21e4e416c6709b12a59897a8a2ec4644d92709b2644bc7f06b2eca50c92427d852d2f11d28c3393513518caf02d92d0c6518930a31742649d16f2fe17c988cf2be45cfb0bd2ec599451c44b52b07912f24e45ca523a19c4bc8f94611e579351063ec2f8bb1ed4304e9924642e96527a454a0825ea0b2a6a44590f2664f4a1981264415390d120aa68175051a23255910513a4849394d2a651ca1869192a293110d2664b43c8592ce5c490a3a0732642793d2b61dc3f8832421e42586b1761ec4e48b11d22a4b88a0ea414550974d426c2bc990d64e4aa9451762725749096317626a9390f13d534aba0a20a4e82e8878d64d48a8bb324a1089882a1e2565791f11e1054e48b2641e4690a32249a8ca13347c4788b25626c4e82ea1e51422c4d92b27a968af9234e41dc9c94660c28c9c9330211e49909992f47d052ae38c4e49a88f2e264c3f92144c0f28289913a57d27294b7))))
(br 137
(br 116
(k 8 19 0x439230872662ba8b95a3044e8a911724c878a11460ba4448b0a118aac8cf0ab1222144d85598224c24d411162744cd0f22249c288a3414284299112dc414578c10d23e8f75043dd4516ea29334ac8698928654c8b8a2a4e4bc2a4558c522e819552462ba5151521e07d2a4a596f24e3129595d11255486a5a12d504b690515940c869713326044891d444991127d8a313651c428224fb1243ed231232649685196e4e44d4578a34cc21c25cb71f42ac2ae418549467d8b725e1fc4793925640d6714127223c5b8850fa2e857a1e1568b84c49b23a48c439172964dc8f87f2da4d47d8ab22cbd)
(br 136
(k 8 26 0x1228694112a6284519e1e4308d11922942725590a2724c88c8c91f61fc578a555c3ed430b30852ac4787915e22cb70d1060d4f2fa4c8fb2b251caa88b26250d0d26c4cc594a523a568318ab25c4e8685391a2274b29232aa3429aa960614748c882a724356908508fb2e4c8ad0f2272a1887056a729a89513a52d5d0730629355c42f82f956a59410aa29e2acfb14b23c6784d8c61366888694309931453d354e44e51903a93618d5d091ade9783483294a5c43c99523a1549989d2dd2d0c2aba5bc9991923a3449192b26a2965f86110a51c4b87f23e8582825787a554ae8439822724c82655d26c3048516d2aa2a84c93a2ba2552d02295e18cca95919e2dc3c8c912a4c44b9350aa2750d14113a2da9a92d0aa53ca191f09d434d149c11e4c8bf232344a584c9922742cca50c629e26cc511930460c4d9f61a21f629e8c8c522e564671325587d8910ad26c5512729625e4d9350534cc478fb28d03)
(br 151
(k 8 30 0x4e4932c625c878ab8654b75048697b16625c688518c14143459b15760c4155319e3583087d16c4554f0d121c4cc8f0e345c4e424cb31c643c990c6152454a08a9a4e43c9c8a192d27a21ccf9571354e428d6f21e17a93849aa63584ca1a092a786894f2d6958b792723228ce305b45d5b2a52b2dcaa8c52864d4a9849ac6514d598323e5bcbd90f17e33c256718551fc4b8872f24cc5188f1661c68b92d1cc28c6094f10e3445e91711e38c3f84718a18c4c8599528189c8851453121529c8c514a2f2828aca3a4f4939432640664c91e175265530621543c89d0bc9392652d12d15e19d0f0933364ad0312d2b44ac8a92d1c62dd410a30862e25b8ad11d1e443d2d13a1271f45686b28657882a1a1d4d126c5143441ac913044e4a50e626c19c548c52641ccb704d9322dcaf0ad1821888289912226c9d0a5044ace4c90d4b426cbd0939321425b88518a17421cad1332f4a989714cab)
(br 156
(k 9 28 0x1830a292d294188590991143395d19e2aa5945f89323257467946a08328c63460a9514a515e435170a29a2574d08630ba2448c8ad21a288bda2a25a2aca387f1a24f499242528a08ca22c8c8630a245c56b122842ba688451461649090d1423a8448870e64cc418b31261568c8518c62a462a6a1c448c5754116d19c3a87b9222828b8c51422b48515505919e4849e92d22e5291e2da2948b84c9635144597d0455743a8211120c42c871a6a3483143587714228cd088b2445684530415e2cca28ab09b57445d0d09b15e50932132454a311e4849aab216725a14a9a95654c3f90f28e15e4d965262116e587d13523e918d3a565b828e2a47d15b3155d09b38cb696715d40c22d7b15b434a58aea56116aa9150b74b4359350ad2ac5ac22d232bc2148a845932608a19a72fa6ecc490d29615c5796720654c358ab2f6d185597d27a2144787d0e6998ad8ba93558c4383087a37a294992964ac1f44c8b74b454c850f74dc2bd1550422c55a2e5e851499aba59ca395310e45c938912ea2bc4783114a12b26c5995311e5482943e9365e819d2b38c2a4264b33ec15e93862a2e8685295d17a458548c12568c85e8a51529a8ae8a915d15238c459222948688528d05)
(k 8 31 0x3dc93afe40c418fb13610b28e49c9e96e16e3dc81915264828832663ec1996f07345c8f12248c3449893d28223cb786b1414cc5991729621a938fb2bc2dc528af2b41594149e91d1165b89316523a5794126652c5684f2063ed4f04586b2de49c9e94b1f62b4af11923ca31192164384597e48c3f8af2e2434988a7aae51cba84c8ad3dc4c50f2424d9330f70c62b4969f60bd262504ac936b585bd2329e33c8f96b21e4cc548e616526c4785d1f6146baa9608fa824c8d12cc264c515d1aca282f52d0fb484a290f06b4cd3504b9928b8918fb1a22968b88c90e51c878b730416e2a4a7890936314af10a5144b4cf0fe47d1d08f1452fe2e85f26a26c26cc90fe28e87a060d120611e5190f26cb38a5a6a11e43cc187d0662d851a660fe7d835a2e52859d2d14a2842f8fb28a26c0acad16e1fc99a1623a0b66488794f304a08a52161fc67926a18ab)))))
(br 147
(br 87
(k 7 21 0x286504fb25e4749693528e5ac4d9923049789f17e17c3f86097a26c50c7b12f1464c8a51492b5232fe11748c7d90d2fa9c850cbd3a44fc9aa220e9132294cf07e1fd2b0632dc2dc2645b87510e5052f2421c49a93314b1ac50d7b1823ec2f53914a44420d2b38c444ab)
(k 9 28 0x7f0b7132978cf0833a48f89f3a4b592f2161ac5d87b0960c49a85053f4445accf2ae23c5189f08894643c9aa5a139264a0a86326214508e32ae4bd1d09f15428c28ce32f4132219111464bc429230bd15448c9d25a0ba7184aa8642c414fb11d3a56308c91523a5ac3f93114245cab11142c0a68894f21e2854b13748c3e8a597a17a7d8a5a860ea7185e92a156978e93049112f32442c2d87f17e23c978a10961ac5d8ad0f62744a85ba0a1d44151126a3244f8fb1e4679329795f2064ac568e93121d41e51113e2ec85b321922a8692822ac4ad0517a4e4274fb12320a2f45f92b0c92ec27cb71732ac5050b0bb216bf88e9c60bd38c5b945272484888cf20a5ac5f8e917697a7e55c624ce8ad2223a416e5193921e2449913e3242cd2b156146858a09f6968a0881a3a272bc8918bd5745655f2d623a9589796533c2cd052162467d85ba8617e254bf96b2ae654318691212dcc910b1325682543c93f26482a222224144a87f10b33cd10cf2163ec90956b193613a4f4519051054ac554c2a2220a8b842a4228256866471ac62742b5174d425e428cf156265450e322e242919112165153f0859320a34bc7d4b44d49f85187b4b4999a52562c690899a0a5f4429454e44f4829210f26acd289d3324b4fb2941462856318a14c2f8a917e07940c831232ba4449c8431a245c2b9660aa0be3e8bf15a1068b90f2ec1d459a5a2061fc3e98226a28c9d0d11ac0f659a9622226c304b32b6858978a317953ca595647c10c58cb31631f42cc790ad2741a2a598215a358bf0991825e8548bd166308a0976182176568a10b61ac9c91145c4450b38c216c98a12ba1f48b97329e20c5d8919535ac2ed3925e50cada7e14618a4c88fa0a454a58ad28a32448d430f24b44e90b3ec87))
(br 162
(k 8 28 0x569568f9434ac23e998bb10e40c9e9663443b86527a10c1989f29e40d331ec2cd6b11f23c1031fcad38c2ed2d14122e4cc3988511e51c9687d20a38c9ea3224c47c8b10326c1549b8c51521cc4994f27e1767189b28e4145baae14d45c969190b22a44391f20a85897a425291518227a1c6978b70ee47c5f8a589a8b74bc1ecbb12b67c719772825988b0ad0e620c458bb18a4641667b95f232434a193712b4fcb725a4854d09f30613e818bf1a24845d88b26c17e5689f15624ca088b0e626c9090542c3dc22e56a0661c459212864b49f9412164dc5faae0b345c38d2f1a22fc5689f15653cc110b1c62fc29e81a5e17e968ab176454a093f23e43a3a08194a264969413061c4318a92ce51c998aba164f4609152b4fb09993522e40c7189b1412568c90512f484a511923e574a488f21a4848b04c93d10e26c9094a7d8c14e43dc5b90d0ba4cc9c9212061f4e9)
(br 142
(k 9 25 0x14f2d621a499b734a1ccf712e52c5ad2f2d222eab8d108c9820ab47cb711717e47d2f0489667494f4cc1927b94d22c47ca30a5a5e29a9996925a25c8c9c60af45c2cd2b0b653c4da8607d38c4f8a51362ac4589728652c748d14841331c68b8732cd150a544416e4bc1f4e913e50c888b34cc458bf2ae5dc7189b2425d88b90e25e15a0e65b9352cc3455711f65c9b856cd11ee4d87f0773144b48a9214ac4d459a821334bc5e89f28212cbf1212ca1069aa9e0b73dc5f94b0c14848b0b30a92444fc9b16e1f49994f17a74822cb319233c3188a90e53c8689f15a1fc4da222668c826d2103aace55c8f8ad2325988530264c9f9112564f450a861323a462862a224ac4d8b710651cab8a5a865348694f24c2dc8a84da4214a29e3e93d2325dc4995713e9983096625a13e5b91614a568a78b750c888bf2ec50c34453d3325a0c2a19112dc4bd350874545f91938d23068850c870e68f9334b44b5112ee58c719172462a4ad88928662cb19330fa27c498b71c62ed2d4fcab92b2b24142dc60a421213449b0e31fc2649995910a5fa161661dc314f714f21c4ad5f07733c10ea58731acc089f14329e52c5990d12246462a9a5a44d49994629e28c628a5484304569062560faba8a513231450cb32c64343f859a5eab8af8a78d10aa5a462a5e3dc9b1571364cc71848a6a4f4a097e25e26c5f8d12822643186098a33c3fa2a17526c164870b352c9a8ad122154b49150794cc4d4c144503)
(k 9 28 0x28d211c44d94728241448c992d656c43d6d0999f68a87daf657c254a903c9c65b8919160fb4cc8f12d24223c4da6e17a74852d434bc26c7d93314d4b4a09ee2722468a92126e8b8458b724220c38cc115a26c74a561394ac87911106454459172664985e9730549f6998a3182294a58b72ac4447197e17e8c87487da222443e8bf17a294978b711e24cc506b1824bc5988b03928c4784b08b4e47487d855a168884a9350c12f49f0fa17a1164fab20ea2229a92628426a8898a1761acb295f2da2ac7189198a29a9a90325e23c6654102b4e31fd170ad14d4cd0b0859212dd2d0a30f655c818a92722869a88511e554909f621e20662885a5a28c9f885a662665b8850a796e2c939444a509b9232ea459592ae40ca190d08595a254fb17e28c43c8596d2be2a4628954843ed151413dc22c5ea7214a43c818fb332574a490d22a1243889115225450cbd1f421e3e9111035048a9d20a521e2f47d4bc9b051a862b44588f2da57c9f8e911544448c74a2e4e4528a914f4bca08648ad1524e496941121294f709a9c6878548bd4cc62c9590d21e5b874899939444c52bd31)))))),
(br 135
(br 118
(br 105
(br 112
(br 156
(k 9 27 0x135194994eca984d2ce24c4d91b5144683d2ba28a568c68b12544dc948c72ba51448aaa2ca888488b252427c2a97a17a2dc568c20d110e5b87b1145552d1111372f4568ea0e359c651d146ca9832b02122938a314d6d446c49137584a286da7617aa3aca1a22085d0124995947915d724345bb12b1c65149494d26eac85ea5a48c8504f8bf28a2dc8518e5742b53541445c2289510e4b42c8b718e554e9038c992fc33d6708723c31ca305325649caa9d212b594aa9351142b52307d08a588428e92ec27638c9589b05251d6514511458a3629a08a9a8a7a3649c9492b2dc0494ac8523624ca284296e50c21c5d11a23c2dcad14953c5884295e1769d8234872fc31d27414126429672f417a9a84511e46c5f89d9d22c52d2a418e9a84a8fb236579451374b447ca912d4aca995d05792a4b4a994526a28c26a9231210e28e9b91b0393a4bcaca28c949232149d8bc94944421c21ca905763c6184398f08f30c5f98e16e3d89f24c45c4ac1faca6248f9292464ec678c326a1d4215591621362551b0438f28888a08f46c254a32f4b5)
(br 116
(k 8 28 0x16e3c9171061f45f98111216a308a111712b27e4dcbe8b72da5848993e5542365a98e16a308a29b603a44a522bc468948890c245cad1112aaa68a284ea56a88a28b52442745d8a11122fc8bad215e2c81f4b709127c4492914631c468cf17e8682d5452c41531815352b2da5a4af933514bc96112b52447d3b28e42cc29132aa45c9184d1422bc4152716a2769b95254947147614ca94916e184448a10c70f62765491610a4f854ad21f42d49d04a3323295128a18e2fc9b8990ca6d8428d228a5885529a0c22455504c90a194b09513326148894d122b28544991644fc2bcdb29e10a6381a97e1b4514412562c427c21ca92d42c8510851845b8692aa1622a8650a91f4454b42dc95)
(k 9 34 0x2f226a2565648508544c1b69495aa291f25a2bc718d72ce50cb8b1a1f436cac87d06d8ad214718d7136a2b0228a2b48f0791945e49510d594aa8a2a0aa68d496520a50c579592f2b084ed0518e51ca98bd12a2c4ce86895a29e4dc86886a264b4aaa9ab4825a4496931a604919672b22c4aa9055358914509a952a695931226c678c715e2fc9905693a2145e8aa6642d2264534a9332414b7184574a2a921b44b46a5352aa524ac99931a10a948b2ad248c31d051692541245514749c4b47515a5184154326a2fc5e8429495155104e8494d44a98d11e49ccc9812d2654b28bd0da8c85944c8a92a245c8290d2b2a1882a8a4887193708f2469684f8c723e4e88caf2292c685ba8a25a899512d41a24ec5d93724645c6b8cf2ce26c508af18521c224bd1451ec8988d2164284e8ca15228cb52ca264488b10651530410ca6d8991671f44d8a10cf4ac6158917144c850652c44acb504297a4eca98db19e30c5b8830c2464348639324ac2f4891362c55d0c296e31c588993452d0db1542d2514348c3162a686515e2f50d0578b51323448690a3a84284e96e2ec5187d1a21525689910e2bd050a68f2a881525b8cf23e2bc918871422b44c8bd31a6154d2551b0a10b710e9585797a60c614a309b554565490b51ac46ca9a2e08f0ca2dc3589b21c1ad592da534c712d5a42ca969b62345686389f8a10a260c308c72d4a48db0ca1b44293a2324b49d92b2925445e8db23e5b42c8692d2234bf13309d5450518534511)))
(br 107
(k 9 31 0xb3132124398670fa5944a8b126e549891121c415c850ca1ec514b50654ec4ed0d13b17a1ec8698923c2c52120a9c84e98642c27432a4e8fa5f4b796914613aa187515d6f44b555099184484790bf214a885fb021215348f09d4149e808a54a9a264cc96910a4f482a8a13a9489a85190a15258a7228a4e4b50b104292a5495113b2d494a1a5b8224b70b722c550af11e24c468bb0da2cc858c30ca2744a90d2444e46285e89528a4d45391f08750caf93312612c5748b29a4147d93242cc70514b72264845891913610a439290852d4859522a24e85aa5a21a3d8485451225085da460851325492d1463683d89e8c61625092d06913a5b85323e15e8c9660992a4c504a8d26189e95308715226d5d0bb23c9d8244b50da2a4389622bc0e218c9130c30d9f0854fc30c4a83d962c1861a260aa5b89ca1a15e13259a0a16218a54a425e8548bba16274598a715e1ac4a9690bd30c82896a8a13251862a4247ca798e8d84c8664992f45185e9621623e88d2d216a4284506220a36882892162c29710c5164348a125217aa48638f2888555170b72cc9e85ba422249c96514529a276525710725b45792322e684c49952a42cc9109527a26c459172842548d0a92145149903e9452a4c7057a425144c9112524f49c9651942844ec8b91f2649c8af0b344447cb10b743422d291295b44a89998e07e4e443a4615e2c4552d447c9392918e48c8b939414e9)
(br 137
(br 91
(k 9 32 0x1764d4274691166dc318a313223e4f8b31a21424a9550950ac1429d89e4f43a52d0bb0f427d511211552ec612ca1342ecb507d2f412a2d48696964c5148936e3448509f2762d43c84f14647c4483493513e5089917a6084e887332184a893326a30cdb8bd4142ec2744b52126a4f486b2a242d49290bb2aa2a8275215645a8968c6414af14551c1374d5430d4a6a62442a9a10426e4aa426645a50d0955549e84fd1b12b5349097928e2c453535332a282693510a608229d21325a834a5228a28a8fa0a54811b2149a9292a4348b1266a29190a1484a889d8a12d44fd4712163c16a9d98632a3081ed3b186142308991522144d482899152214192664344f8b32324e8c793f0690534ecc18b52aa5449f933236b986a95a51cb289490a2fc68919674254458992522342b8c326628c4109490d4ec679c737e4dc4dd8f36657ca38a293746d1f09a9522d499929146464a88c30c22681a4c303491f274518c33544f84d16a66cc48aa16a5e81a49ba9a554da9993162aa9494316a2aa749bd2c296aba2ca6549a827c79514b08448aa25a4c8569d228a589550b314f15a5088b1624cc8c8893548281848715e4cd4706890aa884f8c312a2bc5e96a23612b46d4d23e464c394713d414748b4a1a28a908a196a29a2f4508af4d4625292a58109f252544af89918247c968a91a22f4828ae9d24ad27)
(k 8 26 0xc10872ec1d485119254518670db2cc4c859d3728e28cbf96b246242a18c12f40b336c4cace5ac4dcc31461829da5a2762f491af61662d4568a123e4ec6aa7e26e8683548b49c5ac4fca1937534ac935246234284a18851a24ad2712d594828748909aaa3861946166112a18d147c5347306724e1ccad0519451f6968d558411c484c12f49f2ca4ed37252564869432be51c6889b98612a28e74a4221a3390516a1d2a8890b0e10e51c54932242434a324628e939350a6a4224e5d8850e66a8544672b4af13b14247ca68c51361cc5d89095e15c5e851ca19452c2ae8db26e354b293f20a28a2cc90a9a28a8692b0ce8d8518855442645a86923e484429052ce48cc4861a6a0e66a9292b450d270db242584c18b51666244f93f2be4d491927276968b086514648c6a9591762469092930e2244d9270a94144dcad28e7499e1aa21cc99892fe48c8c9812a24845496524e2ba2b48523e4b4bf))
(br 97
(k 9 26 0x2a2524224b5326256a69691f62666085d14d47cc083549a8ba2bc4789521a534ae9294e416a6389596e3ec478a72a6bd85a8c142c4a49ca8e222176608da1814a56104444eaba9593712b4e4a899328e5a5430c113a26c5f87321a4a450d2b29223c2dd3712b1826a9472169084486aa9a44519049a7220a8889d17615e5a84f99313a6088c91e5a49105a83d14d2255d12226a4ac4f99926e13e948e613ab490d0a13044dc9597623e29c6d8c526e51d3909f1f62ec632922be2241a54958452494a5a161304a392d1622846d0478a136d1b0db2b24149e88713616c27894a9214e4989d31c4d4949a2a29230c21372bc444bf1462b447c4708f19c4dc730db5fc21c8b182242a18399430bf0f49c8b12e624c51caf2fe3057b0bf33c2bc5e8c11222d49a8b112a4346792123e7d8aeaa611e28e509bb1f65fcb989316233c4f1434ac46415a6d8c222c5884f1213445f829a72116868184891625a8689825b8868d11432b4958b50c12c4b992312b5dc578910be33cbb0d50a11b4338c51622dc5687918216e304d114346c8894e9d83983992b2dc051a6a4f49d94d18aa1a42284538b121ac089092b2326a8cc9222c24a4c1181444274609452663444892d232a885b94315a4cc6a92921a5444e94518229c9b8bf5a41b64e89b14329a31c9e95a4b431d110d5244368cf14e2fc2245897a27652488ac2232524950b54342542256d17a56423c9114e31c46511162518254791aa184c497f18e5849491113c4442d9a2aeac617a2b29b9292665244ad3528a26a6a8af28e1164ad3b09aa564184e5110bd16e20c538cf10e9d85ea8e14e5885ba5a2769e8af0af59c574959672a66385388f39631cb383d976c1a8626a11e14c6797f25263c2f51115e3453b1aa8f85884a8b116a31496a725f86891117a4d4538b598e434948d548c4445f93d28a4dc96a162e621a9d9632164ac4e5473ed27)
(br 147
(k 9 33 0xe9048d431234e4a298e2745081f91e3a47b1232c42f86709929c1ec752be0bd0794449091e2b2b78e91f65cc9591714510a464a48389792fc7492131c4cc3a5114a43a4629394343a52d07b222c78b2a6e4f88b88b0c11d24449f12a46818a514b2a8663890a5628a968518ae284268bb0ca1d294890959142718bf26e1428899e10a1a45e89d0d190a608639451c690890a464b4515670d63445f8fb2aa28cc72462ecd585e9c629c4689599e1676748f0c711e3ecb72424d458847a76256c785f8aaa769484d5674b49ba722464f49a97f17e4ac9b93b33e42c4e9292b20b690a920a928c8586911a3145889a28a4f45194213b242b588913e12a9c9292163ec478c7354344344a499933a4a4ca9851655a4be9820f25889c8aa554304c50851845086d1492a24e8508bd2725a83ea5a10527c5753925a34a222564e416aa498e29e91863ace42c8289ea2e13e94834a4226e29c5b8cf2842fc4f4a718e23c54511354e921c5e4c195913d4642f53b11a2c4a289e95a4ac8b8a9a0a354868aca6a16721c8b9b512a1368288299e29c1c44790a13e2d8215675e429d8f26a2345884ca8a31e31cad08f4ec29d0d0e30951629d9aa14e27d1f26e9c85a951176304188c51192f46a8ae8a34e4b6823c9f1162f4590a72c459d550ad4151104ca5a4eca88b12ce284859230c74448b90d3a4911210b995b16e7d9474e431d231650c75645d96720a5ac91a862424e831d39444136638fb4b40f6918fb17615c4696b23c31d3714716e27cb49aa24651c5baa2079524ad9511763545390d26e4d4cf0c738c33c8b8718bf1769189f18c2428b9394ecaf)
(k 8 25 0x829524f42dc9aa422340d2478da244244550f62142c54311b0f448d0d0469524849485512d1a4589d2292484a31052425688293325229a9a9551694b49d090a0a28c489992aa594c68c55b42ed5906d31a4dc9a91f3542f45daa21d25f8748611aa5fc8d96a22e2aa5b94713d46c2a43d1a22aa6d87d87d96a9a88d9172f43556b05e9216042f8c516245c5393513e828439c626a10e8b94711a27c90a8628646d2d0e352427d5b1472fd3907491b4b4236bb8ada9a9095917b50c5a43ed2d2c420a90afa242152b091a15546c46cb34a44848c9351474b55109fa5a18cd696922e34458858af68884e890ac28686341e8856045889093a64c4c9aa0872cc5e93723645cb508f0f64348b8bbafe50c51d1f2b63ec538aa91a2ee11a7498a1f629cb109fa36b28594850996342a8b5355394ecaf))))))
(br 99
(br 107
(br 150
(k 9 26 0x26c24e2a52325e5196f0630f6274908a32ce122529760a32ec5387907b65c9c8833842ecbf046d2f2be4fcbb12f50c1a4bba9e6fcb190e47c21c6b1231774bd3312f09b17a4893f15e4f451a222be2a44d4c92cc50c16a4bcbb384bd84bc8757c2f527166514e90539462cc15c7b2662f49f9352f65748f96f2be4c8534a494f2425c49e96506329e9394312f315232662c659870abe5155b13d2424582a4e91922245f91112a294538af13258c3848893926a2a48c92f18a518748a930a1d4648c514a5244a90705353ccf8bf2c65c44c92126c6046b0e915228a4c8a726a59851916498832465acca96f5341ac45aa624c2652927e5ecaf9451774bc579630aaa5e9984c8f60e12ec9d0b290a1c2a28953a44bcbb89312f4cc9b1452c648d351231362465496341c28d1136c28c444db3ec38a2ca889632469e8bf1c25acb094d12326657c498bf1362365e9b63162cd2123e13359d2f09ea36152a6ab6132555490a94d429a12670ace4845d8b32a64d4a4a8616954c5d89326a5246d8bf1661cc9996f186a286193d49d0b)
(k 9 27 0x58c4f55d15e24ca496d18660436c8594d18667442d494cc2368ba1a10a1546a86929a24523119292888c295d274828b98bd4d450c6d9052324448593747c46c8c91123e4bce10db24646c7d8b30db3a43e85493217a2d58110730c518a50b51466444390526e52cb18e947c47cd525e2bc88a520bb15d26a214db10728c4dd652a42a691a8620e5a86d9d21768884f4bb1363d85e8b50a924cb59232c22bc48d1166445cfb0933554f16329628c7d90b25e9386d90b1d223c47d1b1aa16c2ec8d9812a69e84cce90e2354448c90c621c3d91b14e94842a4e126132a4a2e22e5a8fb11b30d4508dada8b935292548af2be29c9b95b25e2d45b49b12f13d2228d8db2ba176af95313d4fc6a85b5812d656d1f48c22e594afa4654d4305f51b5b53346c5194d2964dc1465d9b62964d8ada924d48c92f15b07b2ec2ec7966456caf0a51acb785ccaf0bd46d3303994917a5da7ebb85351b1355b48b16d2322a45d9332cc29413336cbd2a48f85195e414538b50af26cad94353c2e647c97aca22cbe9050b64a49a8b3292665451330369b65786d9360da518ccaa6414ae89990a14b28d230a918a294bb0bd09529e548a74fc384af8bd21a534355292a6414a794527ead8b295350c52c8b24c3145a8a51464cc6a9f633216a294bd1aa6185291f49d39097935286578a512f0ae5bcbd0db20c4586496647c23e8d98605a8e28d87924e0c4a299914630c4589d2ec27a54851a862ec5793f1664988b9f629227a48d1b42c48c5188b05e95228c3c8c523e8d8e91f69c842cc935521))
(br 112
(br 113
(k 8 32 0x8d852a52564aaada4dcc28d12ba54c4497139245ccc92b2b2274c092920e524aa93324ea2897a8610d514a689512230c414bb1a44fd351292bc594a490b2aa2fc5794612a8891910728a5a8948a516a254ac85d232444bd041b2a554b1842caab0253c949912564cc59d4d29251823c8513a554c594726629a5293f2926d8a1a4e0a959c50d273161b69f999292978a68a929e9a8cc8891614bd450a92d42a451847ac6514c094f0f224cbf4b425409929c5d90a2f2488d792d28e54c5186d2f5650ea0f2aa853aba17a3094526a0b28285944897aa68c58cf11e19c36caf1775a42fcbd29e49c3d8c394624e09b28c8714753c2292326e6952d28a25651c919171b63449f8af1261e4ae9050a323c4189528a8d95212f22eb28a7aa65545782bc855244dcbd3021849392d2d539)
(k 9 26 0x4d95e22c2a91141c439ab2c607d0a9aca4dca78b717a2949b1a223c41a724348891f46c1368da5a087286ad93514a524b39372ec1522ee1d4571163148f82b94a6786794e11446d1717e2f45b88da5e0bb25e3145b8892922fc538bd26c694ac20a52cb389728e3244c88b14a2245b92f1a223c9988323e8da8a1464e89f1332b2224b38489a24bc3692323652c9c89695e2ec5e98642c2244d8a312a2fc9c9490d227e514e94ac5b842a5e46c4ac8311223c918525454a424d550fa14624ca50671269a8838499532728d92b2662727490b2468f95211b2149104930c46cc29992fa564ae8971162543287532a5548c9350a5244868552f412a5ba220b717a4285192242c5f84fc959332149f12e1f44e4a52c66284e4a9236294478792465544d49104a1544e95e2660b72a52b13a55426d4526a1361e4c50514b726d3709b18a4c84189b0ea5146191117c26ca50c315d1a92f4a4a9e5142c826c35aa659c4190b2a44591e10e24c4896f3163a41cd45266294579231862f49ca3e136978b384bc9f17a2bce90ea18a4c8a52225fa5a6d812ab398129e5145489927e2fc9594b41cb5))
(br 147
(k 9 29 0xf28892f26a4a49e9552b65242d8a51922f441d2d35648439c9d13914e44426c9b1922a4479892ecc29350bb31433ca74b44456d09b58c56826d5d2743122ed2d22e4345394a20e33cb50a19ce90883b562222b659d3921a50caf15315d26cbf48c39c4392d28645c67a8a136608b390752c41d69088aba4e41366096b34a4d441d5d16a514869ab1074ac8fa6616c514889390b558d4304393a5d8a395326a292b3a5a09141c21c8914e41460a462564bc5d93948439cb595e12d59cb591f16b564b18d526e54c2f54328a5a49098328e4584451f52c17a1a468a5a2d4d594b28a4844ac2d5432b4286a595e354cf11f1822bc4594b0fa5944d52d28a484c930c28a2bcd59490c14e490a8617a2bc4897f1924e44c94516e7489cabe4cc518a39862f69a89c9aa05190e30c57a7218660a3e0bca864e54726a96821d4715e27ca2aee7d873a1613926c4b8a71862725489112a1545a8cf1352ce28ca595e6ac3056313a136286518bf1232452d1432944a57f0c145c182524b530a45c4397f2a61f49aa422ca648648e719e4b54521610a4b4949950a939c3a89514b216a289d26a15a2ec4798619223c2693526630c7d12d2d44b49c8ad10a21ca589d28a1467390d14e4885193321a528738c110b2f4ada4213652caf0ad24215e9c92d28a67a5e06615e4d8a1873a726090b14333c9b84289126a2545f85b17a2959f15a182d589d2c625c99051a7242c61851b2a5144eaba10e4e49687525215e4c8b299e2f41475952d29426d854441364dd3913a2d4678a49631a253d2d09d5742d52912361430d450c34d464853d2d28a52ca541ce3)
(br 97
(k 9 21 0x2428f86d12620e5249d1ce122528af12f16e484b094929642c7d8cf2d428c8397a13a2448c84d96a88883933256664b292f1aa6485d8d13024f43689726644448b560914e439c7196a414a4836c914d428c1e8af0aa29c4d91226a4e89703caaa2449b9672ca50c908d55a45250b30471244ad1361644d5290ad2743e83889f136448738c623e1266091e23e2ccb288f8e26a83c9a20d2244a70ad13a47d0b11f46c1cd2d12d1ce5d8448931f64e42d4ad1ce5b84992d23e15a304a589710e1cc3685d0e22cce732427250d1f25a39c279050d1244a5514ad39cb514a1b4838a70e723248890ad229a12e2864655d39c39d8f0625a49d0e72baa58bd8a291214a464912d242c9305aa8a1856515d13d2d49089e1051849a86d16629c4b8b55242d4488ad12a122b48c91211a4a48e606053512a294828d5185212bc2448397a16a8885e8388e628c484a50910f49a85296e1124ea5a1ce2869090b2ca5246791b1f62bc9685d2c20b2888d509d41c489a20b497a4a54b26657c52cfb3265bc4f56529209310e5bce32be2b46da8a1228891f15e12e146279ce1229684b9a541c47c7391115e4b4b730563)
(k 9 30 0x23c9a856d4726c8c86d96e10e8d86d89aaca28c630a918948451a461466a827c548e936c918c516e3985485b8553ec830832368b87192912d48c26ce90c14d48886718950c8c8d514645c628b724c52c28e949353163542a94b18347d3322e46426c932d656c36d1b09b0be46c631632fc4852304da6660cb192d11ebd88314e50c7b054a3650c2364e4b193f29a71824ca92864c827ab39526daca5642a486b325c450d370a94a4c29332422161b68da5a2b650c85abe21a2a44798a12d36c5d8c51665b8598e334457c9995911750cb992125242c628b30e67d8498d1354568388b72861f65990b28e8fa8a4bc9c895a9e354c4969294ad8b52924445152d2524649a86aa3e42c10e59a86304318968a6216358a3106096a52a78949452a49a90b23271888a460a31b65b4af91916a3148f95316e3a495a9e42d211767386d8a68e633caf90525e564ad94b30654c9985310638ca19112924649a92318226cb489a9468395d)))))
(br 93
(br 107
(br 84
(k 9 30 0x11754c4b425e2d452b1274847a42332a28fb2664ec3f2324d42c2c4a0e0a991e2a63c8fb06249c8b9352764b43f4e454c4eade28a19f4bc8f4a48684d58912d42c9392f2661b69490727644c8c90d2dc9b88b1391d22349799f2ae41c8994912f0e144ca99b613f4ec44cdb26a4a4cf9392d65248b86321c36c4e4e10c645c86b120e621c4d90733c294b308f0b74f4fb1ac4a436d892760fa908a516616a9a84921a5184e8cc8bd11355ca18b124e17a9e82920e4649788708b2745143f14e5b8b88b893a272d093d26e2144b4a6839a5e29c4d9c22765a89da8625ec4886a4e748869f60ae2cc3f96127e17c538872fa1245789693a9182263984a9262944684954c4393b28c31454ca513a1e47388d29225a90862a5e2cc2dd3f21a1244589c8d61422285ba8a1ce5a8af4a5732e24293913641c5189321a23ccc92d0c2624434214e93849495505a2425085b9620bd1047108f25a3682293a0e29a82d4e90b228c4291728622c029535b40792dd452342149102c9072146917713314e5b88d17e26c208cf0c60c621c859171b633c498ae1cccc90d1625c4518e92544b45e98aae85286d88594a968da8968fa04115c838630be2cc8c89ca46528538872d245c9c8e93a2a282b9224285281c90a1e4a2a5e2ca14a14d2d12f26c2f50d2167085e92128428a2953d21a5548d0bd4a40e2528b513a234b10cf14e4641248d1364bc529390b290a8b8b118541caa8918332f4508d227a27a52842a4214a9c9070853a4948b12aa5780d29c9b642ca29290bd4bc9090d10b174529171466285a44188d3322ca9c96e10a4390713611a5889114a2846290d2551b)
(br 116
(k 8 29 0x214bd2da4e4329052525543c9450c68f252829e28ca28f257521354294154194a527a5e8590a11846a8858f2524b50458d22bc3e86128a4b42a96e14253c24c853841ec438492d24e44995f2165349e8e1166588589220931161142b94f16a4dc9686d4843d88716e554a494527e49c484a78b52a26f4aa93f1aa524438551224a8458b74a4589051c24e89d873aa212a6789b1271365e81e52112291867a92162578931234cc2945a96e1535441e4b72ca4cc97945162385134341949d285450d64a4478910ca294e10561421c84e8aa1423187f21648c42d210a10743889527228a254d507d12d3844293912a21c8d95109692a8888d8fe2a2524b282335623cd195f2a69190b53c2dc44c9d2461aaa8a0e20e194384910fe444b104294a1a4ae92d30a5946a9552720d2b08b3162106838910b30f23f88210a4b41b4914f4294428d513a5f8869212f4db)
(k 9 24 0x790d250c8391b28a4f4968145390d242c9a94513a6d9212920db46d710850ba5b8a489210528589139139294d487b3325c4c489d16a24c5b94917e29290a2e1b68c84bd2118a1b63691711a53c4d8b514a9484e46d93f4bc308a11a4528870ba2725a89cb421844e56946c3290d26a5c42492911b484184b72925e81e45a86d122514a110a4644a8510d235486834a723885185e8a12322d4a28a52523551b2cc11e5e84a9422725284896a107284790921b66a9292928886a85e93f2545e95d25a46c1cc1fc9523d3907b4649106aa364fcb312d0644649d09d0a44844928a28aa48464bd2d44e4710a7a3251893a1a16513a5143f93936c53c8d27a232838a320a26c4e5272862d4790469b64e43189d2dcb105ea722bc3689b06d28c2951128a2721365e98545c28d791394a425a3c9991465748294230a5886d842a5a4e8314528a129e584bc94536c5eae20bd4bd4912d1229a8968d2a7222cc1927226194c890528a4d4978bf136a888d8af1262f4458b72528688986110e2c4a293513a1e4518bf2d4e1)))
(br 115
(k 9 35 0xa906b21a41a7674a564b4c496915e1eca526a45c9191925e0e65450713b20eb68a994621c888ad1072742986789f12e2c42983b0922b48890d2cc17a4192b15a2748885353c194a71923044ec578958951e4328959221f450d4f05225c5695d16a25eb6848b325e42989e92129c36cc1312464648a28af41cd512b12b36c5a8cf12a54c828a7095aa25a49c9332ba52450c51a429d84aa164d41228697a15e8c8c922245c60ab229e2a445893106524869172ce27cad8db4a42465443989f26a14c2e90725a2448887b146a7871192464e30cf2464d82a626aa28a55649e92d2322d42451129228a5693918a9589aa5e13aa18a306b48451412e6087f10e959b648c3046d8a116a33c90a520952749b0c12f4142324a289d122ac831a765389589b434c31210ab9864cca1a563243051729e3146781f4529c65489593e19e48c628c3434244438b709126cbd0b725e948718a989d50c4398f13e5184f89d4441f4868a335527)
(br 113
(br 97
(k 7 20 0xae9515645e8c92260f69688689f28420e4f8ba29c2f51b048a227086891b5144447f1072d429d2105897a27c6488d96a414a489793a25e9089ca8a25a274d111b4348f0db10e578b28438f24a4909051c25145a95a0aaa4e2aa9491321a4ac551424b44bd6511621a2925e8971b64a46509704528421d0714e344284bd1924e5353045b4289110b23043895d272294a686d92b0d2488b5192514d5)
(k 9 31 0x57923344609161166498108b534278d51222cc9590e05744c8f0c125e5f893a9e13515e2ba5ea0e3549c93e10715e4e46aa4633e6151316a4fc2bd7b2324dd2909f5c410ea885687b2a209a8386091a4a4648579aa9189797e27cb894d16a4dc6314f21a52821c9cace4ac9f8b313eac84392f10744c948b514a5649b9360ae0f6938bf54c0a90ed275dc3449491b11e3245093518253441c4792111665c9390d26a8989b2e2a28609455ac4b8ae96d2d2484a48c12d64a4518a51574bc9c9550a90a94a5071aa54cbb889aa22a22bd590d512a284aba6a1524b4959332922a2509391464bc9f15715e4b83185790e4684293526e65cb49391225645885112e2344bd510c65254536c10a3189d32a6146a86931e13c458b3122294a995d0f64ac4f95944412f44c959772a656cbd95d2d64cc9b9522c46489b26a1132a4a12462f4a49592864449093941408890ec282b4c131e444688711622543588307ecf84d16a939871421cc18221c3f87914e4445a89515a242918a549c4e96b0c63249b0a117a274a69191362a49127e152324cc8c127e1ccbf23636c4fa2e15a2f4898b12aa0c45286d16a1525f87921a4649a94d0bd11650c8c9351a4508970bf17a4bd1113a0ad4bc469590f22c45f9112bc5148989f97e96845cbd08f21d1b0479175149685526a6485f89b24e25c4b48709129c4e8a12365184b9191064b4bb84387b12d2aa5eca99492262b93f11a4793513928c4f92b1392fc4e4b9a5e2362bc275112aa9b846c8f2662f49b91117e4ad1736ce1))
(br 125
(k 9 24 0x932dd212549e9611aa2b45893908f244244c10c14446886097a26a5784f93a2b28691b30c3443492b2ae2148d93d1162cc548e94b412657c4793727c2752d2362444396727e4ac3995321628c31a9e09a92925627c9321612155d83222594d995353c4d9490c68b8748c30c30a4a52999652be60c30d4310e1a255486ace2b656831a7a97861a6a28aab89ca5622c0c6a1a2e1166aa4e10a2849695126a2b45b86d17a524488a8a222bccf0b0aa62bc618972fe5ec868b313e4d4b3896a8631e9b85b9d2594ab85b9372c257c5694527a29e57c9f0bd26a948d50bd30459d3f21a0a528a4352146c27a434749352dc8b0872cc4843052925d4d0bd4cc29e94a4e27e5a421c629523247495918254421d5717357c4352912d2cc4a46097a97a2618a23c23d1326620cb38479262943193516514a234ad08532423c444d130c4b4b105ea5e46c4bc8f126434a31591468584a4ad22e524a690d116444ac99e14d54c979392e24d427c791a228a15e2495225e21c8f0854341169a93a28a8b89a9625b8958a714a0d227cbd16e1e4294cf192274858a93a4e1)
(br 83
(k 0 0 0x0)
(br 103
(k 9 32 0x48c56ca493522e54c5692f29a2d5292a25844884b52b13e0ca838c91a22b5451292bc45c4a8d1354514731592845e9432d259ca29491a2484c32a6434578731aa1ec5492d10a2dc749832b69b82c8a89d21ccbf0834fc252418731861522550730e1869a88397a10e68883af20a54ad0d0d526e434af18708e8b84397e4fd3b06a8578e62453b0760a34ed0d2465984352b06e5b4ac97f31612c2f88722e59c4887317e41c41c318534dc919b609fa76549530aa28c828e91aa56c9583a45093625c8c8ad0ca28c514d50c241c284af29421c8392b1b4618b513b24430cd146c2dc2a2528611262344f8730ca4291926a1a4214911461ec9c88d9a21b65689690d0b21843d88d26a22c6897e1426485184351b256428ad0a6234b384d8d649c4989c90d27e8b851a6a1ec5b85f91b124a90ad11620cb538415210a12e28a74a6e3c8ae2b4544910e9194498b524625e4349f8e615143491b0226e8c836a521223a4d513d0851362cc9da8a142ae95112224c4b8415713a425d190a14a44ac68a0e8d8748599223248c8b515408a214ad13632452865143254255190872cc4f8551aa3484dcad8911714f5691aa4d4af054a0e4dc8697a2f650c7492b0ca56c9f95f14a11b4dc8d31227c948344b754c294bd1292d49193505b9d26a8c0ace49d210d127e2949085089b2f454cdb1453a450c508e920e4a8ae93e07087d1ec6185514a2b83995e2d41527493e4a43a43b1362fd370a9a36598838a359c4d5270d11d22fc654b513)
(br 112
(k 7 26 0x9f13a2a45e95d10613a508a692259c4983590e26a3f8ad15125e4b84b8be46446a2628c8889689f0852844683c96222c4b8ad0652742750d0e925e24c918ad2a48291e25a252a9a8a1372ae60c5693553cb993324663c458a54e455c10a549450fe4e43293710e27c8683593a5b85f2ce9584e92b45c24c8295e04fa7e9c88b2664ec8c9512aa1e4968aba8a344418550ca24c0793a53929458849a2e25c9a90d18a444bf)
(br 139
(k 3 5 0x8342cbf256574ac923)
(br 137
(k 9 23 0xc53a49793d1214a4414328c53049725a13e4e8a90e61ec2a4979610f624c398c32be5448f05718246987097097484c396725a4cc9495f2bc20a578732fc5685f9aa11e48ca289d2422ca61d3b11b256828909aa27aac8c489e9aa9490e2c22b459d4d25a2a4c3a6a24225c968b14642a4579050653143a49712f2fc27c8708f2342a56115a0f64bc968874d42449a9aa12d2a25652f1aa8c8464870ae25c349051d28da6e1aa30a4f44196211b23ca926a414a289689a11e4683494a31415e4795a14a184bd1a217a3544f89d12a314ab92f20a2b41f8870e612e6890a0852b4a1304958a12b2544bf8a6a422b42b5051a25549e890ac20f28d8af8692a415482b1211b624a98a28f22565097d15a94854a3228a4b434a6a1821424e93d11a2a442a5e3581a4274578732842d07e0123c88d0360d228850a0a1d2575590ad3441f45789a1525e85502ab123544f88291a608508691a2618a65b85749e942336a2985126344ab84d2b227a58857d452444a4e909f54433e94a460d5162bf88d10a4f4918bdad2608bd9354bc575190469224f56515d2f416e618b493e23c9e96525e232269232be14ac485e8a13a4288b488d96e588c497e2ca4a49a8bd12a74452851342629514b507)
(k 8 31 0x12b20e21c5eae625c5cc5f92620e4a48312b564c193329451495a6e28c5544392925e22c4a85ba36236628ad1422bc20c438be4342955708311c2dd530a928c4ac910a32a641c9712f4cc54c57a6e9d853029899a36464b2a9e5acb686b31659cab88723c25a9595f25e60cbd85293560c568830ca4acb093d0c228cb729216e9ca762764682dc8f48441d1b0973145649113b12b2c51904f0b70ad14a2448689d4ec835cc23c28a4ba0eb38508c117c2b43049d23615a9b84e96e3148704ba5628c8d88f232484978c514a54c50ada16e3f8958959223441688727c2765b90d272244af1192569998611b25e5b44b9864650b09a91b08323d0708d9732bcaea9e20e9583b0fe27d2305791a23c5195f08725c8c92f17a4aca98b128a27cb3))))))))))
(br 96
(br 115
(k 9 29 0x18a4d49388516a2b4a58b31a24ac5a4e32fa1a228cd50e34f44846509317c4b49091e26a4f95144c538688bd20e524a189a8588d548449c2597a234e308b4ec4a49f27e45c1aa89966166214930d520a38c8b93f266444b29672aa5249a8534e310aa79b61461c66db261134a46da5a08544c719170da48ca492726a4b4d48908fa5f4a92bc38c9106dd2924250c4f8d524e4f4a88e344d530a794b38c9195b18a1c6a191f0d52cc4f8b725654d3903b13d09a2b46296627c2cc9124e4e45b8a75bc06b25ca592710638d1310a21c3446d94617c598a727426a544629430a64f43f94f44c49cb720e13c5a8599aa10e4784e92215c1325b9521949c8e314ea290b0b193b5bc899431711a21f49a8571261b45092d22650c458a75144b43d0d12cc9089a9452742747513915313ca29355544ac59497694194538d152c274959352ca1a2a2a4e0d62cc8f9430ae1e49c9070b323cb51670f648447cdb20e5e819c96a6a514958a715a24c5148d0db23c124b312b2425b89d0b51212244853517a1949717b49d290898bd1225dcb29551162b29593d52c918892d24449992925a2ee1269aa722424d43186b26654ca18898fe15ea592b49c55c5a5292ca4cc93890a9a4449738cc3)
(br 113
(k 9 23 0x1b61b65454b28e1b496a6a11a226a39525784a4db26c978852725bcdb12e4ac4587125e6a8b513f59436d7714f16d484489071364b4889952ee5bc9ca4625a5a4ac93926a5ed4304295205a9169186b25e26c1d8fb2bc2797721a2ce5192b49c2fc518f617e4bd450b792326a4b4a592744c5faa610e34488a161528b8a3821c564b526a55451c7515a154bd28a242264850bd444564d112d2446a86a89a97a508a586a8690ea25c9493716a26c8b25e0ac1d8fb2bc1545e9929389329c598a285149b2c6b78aa94521a53850ca73542f4711391d42dea287526e4ac9e87f2c68588891a0fe296a195e04b29c9e93728e54c3888b11a6544e87f4d44e4ac8af41c11a4e4af28a54c959075dc23ca5a26162434b293d1aa274509111554b4a2850a420bd42d3520e4ad270bd0af48423c67226116b794525a2725986d2e24d4a589320e4acb51372525a47d93d2c25544856d13642c28aa4a5631e999071572528d8a8aca2a28889092949c36c911294344d4d125cc3)
(k 9 22 0x16a2844bca6885a92242969110692b2b293e0ca2d459097a4eca84f83491e4a4bd05693e5788687a16a2f4971111494a45146d2b24b49eaaa27a4844e9972c22b49c92b1d44a4959453542dc2e94521a44c8f90b10d52429c1f4974844e4b12cc23e9c82d92e0ae888aa97a4b40ecaf34413511e4988ba664b45b8499361ac26c998973ec25c478661263ec96a3e09b52c5b94609b52c969391aa918428872cc59413e1f54f4a4468352a416e9d93926a9b8479573065445b96318b18c2f89729628c919730634dc6a9951668d95e02ba6e47c2bc4713a59c4193b52c19d5713b10e47847b2628a4ecb703489e1e8579452246650708d28c9da0e4b47d97b08e2222a86309326c9b89d97a2cc154af11f27628cb70af23e544958fe2b2514b14e45cc8388b28e3ecbd90d2421fcb48892ae4d4b393734a2bd6326c1793d25623c51d491072f4b08978b325641d3b15e0894bc8392924c24c9590755c2dc4ecfb60c20c2686511e5447d8fe1534dc7d8ae25658c90a161514bc4d834a5699897a2227a4ac42c892528d92e6181ec9f11e093252a289b9514d446895a0a2ae5788287f30a47a42694b489123623c5cdab2de664751216744d4650a10fa6292e26e8f88f90763c4149a97a10e24216e6192b2de264a895325e2a65a4a796f4a49705a354628e94ec1ec4f8bf23e968d58ab89b1fc55d471851a49989303547c3553b1850b4a9ab68bda7a2e24858d12965421a5b92e5783dade13e27a579222f44cca693b0f62b29e92f5446141ed454b406a54c6a96e24c438bd15e3e84f8acb124bc828c506a54c5e84fa3e10e6a88e4284cc9796123eb693b11a54c5897126e20ad48b68c528e9092d0fa18a4b53507d13e25c0d44696d26e4acbf93d1264ec3d90e46c5b8838b14d426d2f514a944cdb)))
(br 90
(br 107
(k 9 36 0x9b96d1c258d1713d1572ee3849b4b4a797a47c9393742c27a58d1723e49c83a9622ea295f13a28a9482aa54cbd1cd2f11731425a399ce2b69d85e88d863116384b092726e274a29392522dcb997b20e4d8a635eb38544749362244c89d28a4a4971111d2a483d95e11e4bca297e0c645d0d09e8a732e4b4bd2b642c5799f25e0765b5212f61d2279612922fc4e90d48c14a90946085a364594535442c54a6a2de17aa99450d656ca593b22e2bcb093925227486842cbd2a2554b992d23e2bc3a89714a4349d94516e8d97b2ce4d4738d54cc5b47084b51b2a4cf08b21a12a4b44593d46cbc9490488728882918112412e5e8b21222555113d0c423c869ce5846a89d0e709a2f53528a17a4346d08b17a2541c9490ba1646a961484514a10389125246299528a444709614a422c7930c4a4748575294344c9190e72a44b52f1890fe544bd28a8993f03da5e5748689c89945c4a5212be4d420c8f2762522a44e8a112a4d4ca8991173842a450a8a0a92150d1625b8a192f42c46c8694611b2f4c309922e252968a32c24dc3851b44422ca29aa7d82f4a984c8e6488a12924a40c98109951499848a160e620867892434548679ce2225f8a30aa29446c2f4992265849b85514a514e90b99d24d42c85d0ea13d42c991451c4b0939232154d507b2742442451130cb3)
(br 115
(k 8 24 0x4d85e874a426a9131d24449d91641c9992d2bc5484f5132cc1325e8711522742f8ad14a2cc410599aa4385e9221ac4cd2b08f24c1225794e14344cc5045ab28586290b12f44c938e35140b35749ea2656421d5125a12c2a9450af49c41ca512722c4ed391294ac4883d83d95e14a9586318a4e45188b24c8899e06744c5785514526a3987b0a128c9f9332762545485e94a4e4b704d88b23e38c892561362f50706d164308c50b72842e8958f220e48822458907292ce8912542445095a252888a29592ccc3)
(k 9 27 0x16e8685b8651465845693921a2449f11125c4789c9662b29082c97a14a354385114a42f46a89515a4484a441cbd256898d526e25c22620d0d18a52c4a87b0e21e4888ad30c2251b0a121a529451132864fc96850a0e12c889230821544aca52721cc9f0c31594d45e91b1324889a85693e10e519c229c27c888bd1864344a51b0c34ac2dd2108693ea289783c9866a85e94a7d8489530c3a269f92b2424d4a48af25259ca28a10529326a861a1a29cb333c18686913099384a293f0d62cc4f97e0953845f87da4253c9393324642d17094856c7d8e61245184126e3851311b4ac28d230a34e428ca50731461ed0d11b073294489661c22b889a4e6788f10642c4d9524a48f91728623e8d8a712e1cc9b85928a244224d516626454c5791b27a294969672427d8709521aa284710868a528c9588349c2fc27ca310a1cc4a8bd15252c8da0e678114fb0f627c6a8bd0e6314548470a62b4384a711e3a45f9072dc5889b22642c8b09b15e1845087111224423c3387f05795a9390d0ae6184f893a1630c568af1265f82f87312226c5189792627c568a12864c8b312707f116574569431424ca6e096a16518a51365385985fa728b823cae86330ca792b22e8d89492e1861475748f13954c3f89714e14e548a527e292a795128a8383f9131272bc4b84516625a4e4838fb28622c3a8bd0ae3983993e1ec4a44491924e4e4c30af1662a43994614a44d5911b26a1794fc498451464d53902f4640454d5392464a44895e13e5084aca331e969c26785289f04e8932162244790d284c32324e44c89395e15e24c4c962216488618da14a8b8b3354e3)))
(br 144
(k 9 26 0x1a244ca794a0d2434e90d13544d83591314626cb70c3534225350a91d296844ab218d354b10d11b42b40a65b9aa5083448f0da26c588ad1d25e84a8a30a321c5485f2ae45c5388b0bb92f11a9d9664d423642a6e0e64b8b0a7216646d2308914a2846298614328c28d0d11f4ed27051c9525248c93a263149b04485295a2851326e45cac95712e4e4a589b25e4d4919b6678ac85e86d8a32dca519230c6283153b12e27c368a933262cbe94f25a4dce909b21a4a889a3649c2722a92d2ae50c5495925e1b5353ec10aa58c314b4d45b92d0bf2a42b52712a3249d0aca3e26ca78a717e50c93a0a1aa49c0db4d5811a22944e8852fa4344d46aa52286ab9270e95b4435510d514a9e92d15289847a722262266a94f27630c6d89b152918a1a5e0c34eca794e739351e4a49610ea1643092d19e2b49488d0d25342b44a87d2844284a95229ac288dada1625f89c94d0fa4349694323644821cbf0ea234b689f2e2a786896615a5e8619471662fc978cf0b13450538c26c628a312a1425289d12349c4b9390cf24639cbb92f26a4fc890c92a426c919620b728614a6a86b44c9784e9622a49c89713649833c831262c43993b0a622e3d9670b74bc9f8a33ec224294a91aa2c44e96d26a26c4987497e3ec2954b2461d2598348852f42943c8ea16e4e50536cd7)
(br 156
(k 9 26 0x27d0d083166464939230ca4cd1708f4fc839222ca1372f48289b91b30c07a5ea1a23446ccf244db1371cc5b8bf1ce4a459407ab291127a186aa870a5a1169392224e8690513f5645f8b338ca484c8914d4fb1061ecb69230fb24c4d8b30479b65f88d92217e7085b8cf3443447d1ce4d40f4a78b3236718c695a14a46838c9526e4f4aa8b31a22364784112241c748da11e35c9d91b1d2114538ad0fa2c44d86d2f417a8d9172464ec5b8b341441cc508b1f645c829371369395213f07a678b122e6a89d83548daca6d45290509520a6db1a19e9f80351b26627c6893d27e5b86a8aa0b736c718d55541c2252aa8d1634969271364f4869b520e5f82a4fb3144342b45b9a2314a30e10d119e534a38e159c9491b18a4149d9860d51545692916e4344c8c54d425414949c6d94f2a4869c65548285198a3ec618aa85f92a68830c5552717e35c1911a6a86d9350d530c949055646d1e422e31e4da364a49d9332b208f594db29218a868b29594dc106528a353c938949372665f8e713f1672f49682f56549c26c969192524f8daa9a4f436cbf1ce13ea790d38c48cb68cf18a24e719aa35a3141a4949b53a4488d12b25247189d92a59848c8d9c253c53c4397a4ec36cb71462765992741485)
(k 9 33 0x429290534db2944197a0894a4cf08da529f87b14e47ca19172e2d296724e124899611144d85e95a2c459827a529b626c5997e3240b34a48513a49c9d99533a1b4c697d2860d4248ad34417eb29271c26344e89e95a4a81c2948c92d657c4a96519e4ec8c96146d8503252929a8d93b24e27697a0a1368386d8fb29a6154906d20aaa88d98a0b099ea694917e1ec6b8a49f639c4f86796e868b688dae26243e92f1222547091f24e44c629d22b212213a38c993028c86b8a5a269a88c8c226ac4868ae21a239819e4ca961ccb8a4612f26a68a4e1894f48d9712f25a424a0a29a8688ca9209d4d4e10b30ad232264428bf36cb892729288849c8891b1162cc1e45191b27aa590d30c9f98110a35c678c513250833c89922748c95443245249d13534438cb092a3523444a8da0d25984ab0a2f438c6daca26e62868a361c636ca511120e50c4a818511344a48a526a0f44d529129534445611d2252584c50e72dd8113f1c6488594b08e61d4ca8b08d15542f43d0733145545506329409d584734d430d4d0e159ca88508248e67182b0d127e48b4a24646c3444d8fb1c247c44d812c26d8384db59c838708b19a24fce308d8e32ce344bd53c4e8949191c6598949ce19e648888d11d228c8397e1514dcb09ae1076154909fa526290a0db1ec2145293d1122543ec8f13a5b89492620c918c913613733cb30b750ca38bf1ce1c27184d89da7e8381ae5b82397a33c509b63251b18a2c22548d89118a7486b8db1d2a495213218656d490e350c2ce719a236a888e949d2d))))))))
(br 116
(br 105
(br 112
(br 134
(k 7 22 0x14e1944e9950a74a44a5891454ccbb8aa91a10a36c6113b19a2bc95153594194b109510a3e93a4ea56152589b1332544de98d0da564488a6ace2146b8a72aa49c4ec5351f25624e99a8a2768d92341412c549231b62c4c28b731a8b8d5)
(br 109
(k 7 13 0x12d2aa4ec952dc639331550af31d1711a264254ad11b0e64a4b11551622642a5852fc6142a44aaca3282c44ea524cc4cd0b23631c4ca8a08531c46c9587f13631d451132462149993a16ea889c94533c2bd1115d2365d8348a91f505)
(k 9 29 0x94a2251ca7aba1eca184fa3e24c3b8610fa2728d89904e51b2a5050fb2ba4c54d04894e2a49d91617e998438ba44c27c53d1f2d620a9996e12928e57c4c90726e5442e8772e25653f2220f499882a3635d5313f5549382ee4ed111494a4e48d74fca685513b152a28a28ba1ecca8934b44fc9882ea364149392a09d3ec6a8652725349485509f51424c94a9e2fc2a4990c216e15a9491112226c5f8932a2264a9894a722ca13a88a5a41c5796a13731232ca189927c8885d15e222969071b42748590710e2bc4c937236354950b729e57cb49392362bca98bb19e18498a0a0850932d55d0da2c24e8592e2524be84ea16254489692a25345485a99528a33c428a92169884ea4e0a127448929216604568852d22fc67a2213e13b514b72be28a8594914933c88a0a07d96e9d94f32a33d2d22c152a2a669584b5531ae2a6c48cd26616a8d98712a4acbc88d2fa414b79712b2272a688da6220a6a845aa244494a461aa2742745a83fa722629b94910a51cca857126ae9890570b54c55915d5b4555850d516a4dcb4a2222217e48a0a2723284393116a35c88a361054e4939232b22dc6aac210e5549b88daca42cb189d20a5b5531372ba46c6ab0230a09b27c6b91b19633c4686d17e2c55d15a33457a528b82553915e10e20a3d86d1122742b9b52da1741755506124c4f99530a2baa695216e9492325a13124c9694e25a4e42e91f2922848b0a71aa594c28910b2524369810f22bd110a4a224c89984c88925a23cb7142a289697e13a1421b49689d3565fc3b92622e3082296e1f448857565254b88b295216545c96a9215d45d311322e24b4948b72aa674498d7444275232d4c7)))
(br 106
(k 8 35 0x9d8b513e2349395b4c511091214509650db05327c5089912c1c8930db53c5987919e54c948b711151ca6aba10e54cbe8cb23e1f4565314e44ac98a0a6344e488b0215a2745194d27a33c9c8a114e3145b9531322d459aa25c49082525a8db0b29c80d28bb0225436a424c45889d09d1f46f505122266a88998b54444c95e24e53c4894d0db45c82a1a22e44459867a622226d92142c1534a44ad0523e0e465a4e36d4510529a445230b70b3162254870fa43413a3e90d2aa254518b3484838c70a12d46582725ba52578514938792524cc598851322346386928e1ec4393a1841c90d0954e50503d8c7414910af33c484598b123e274428b548d13)
(k 9 27 0x8896a4b5312364a45994f20a2625384d90549c20a51c9151422e9392d26e46c3993f166439392e213e4a90711722248cd713b2468684149113635c3e92325a608988b59ae48c9690d10d26ca909ca362d49495e44c54c3e882898962264a88a8a224a4969212bc918484af1a44a50b15d24e0652346085893a415171321169484c5172ca5a91125a484d709396a4144c539182ac80eea6952304989291328984e849cb144cb289390d2e227c9e95f26220a9f97d2a4a38ad18224c5086925231ca98b525a485452dc2224c54d0ba154599211175549c9852465649688f21a5141ccb50b34a4cd1110caae9511462ec4a52d15e3ec9f0c50c5444b311131c4a48b242434444a115215d2445796210aac8428aa0968d2444850fa4f5270a6a621b4429212a25642888b0ba21c8589125a49c951172642cc9d8cd26259449866a8e3ec869590fa2454504c9214a51313121a22c49d45226444aca0a6782e24e4b106913a829511514442c5592bc6095d24231422e8286907d29a594b108d0d212258ade2ca8d8aea229882749095e304628b12769484dcbf19e1fc478c72c24348392916e54c8b13907d2a45d9212ba3046288b21c25a2a4af26423e9887d5144a44a44ecb1594514b393f29a7d84ca8e15213a469c5129264609850da51c909556b422c551556242649cb3626e53cac85731251c4a90d0fa5c44690a252308468b14cc11a4c87b08d4cc459891334c50509921a4852344cdb)))
(br 99
(br 115
(k 9 28 0x10524e16e2f45d8949b629ec989d1661745a865a860b54c51126c36cd51171b6648a2865a864c85daa62222226aa6612d2224d91721a6049e8a7a9a4fc4ea460a98aea521929991117a2d52b0f650c978a312d08b5545aa465d820aa69394cca392f12e29e4d8ad92f50c2f48b13344424ca313117a2a52314327ccb1450ca4148f8831aa254678c51122845a9322728b85491e0a95a44c9450aa2743588b18a2d54b38445c5a8c92a624c2e97d1234a5211821c2246958612b25a49095d12628c358831325145991711e36c870549b64bcad92716a4845b9430a1a7299947222264968e12bc534a389389f5143485a9aa33c5e8595052562cc4585b9c2535390db0fa43845859a72a98a290d4bc20a49d453022bca1932182918a29921162d44c9452d25e49886b2ba4cd2d2baad99b1960faa38af21a284999632e259c6d89ca564c426d4b0b55144cc434af20a16a629651394b4b894553c5758919216e608308b52b428a1e55d1462bc9993221aa68a98e116a28c939331824b43093a28a4cc70a5e9482866a8fa2246289d12a2141e4b51663042dcc912b25a578a948513)
(br 109
(k 9 26 0x2624cc932bd1723e46d051394a45dcc513e136459231922aa3152109b4b445d5d0a921ca295305b4a109d2ec958af0c2948b296e2ca414bd28e262c486290548c99899952898324a39331462a49b0612f423d530ca2542a55f29a2525b8c53ec2263496515225a5ea5e16e16e9688910e24c369892da10a5749b082a8a5495924657c8b94927a4c8968af2621825149692f1763492219211b594c297113a10a64a2e44ca9899a525148284d87b272918a99166b8bd8c512e28c4c9172be07d0ee20c318711164bc909692eca392322e28c5f8ad27a57c9d15e35cd5098aca6146b95520a5646a84598a8888d89ca664fc5b8bba5647cac882a621429498912923647c5faa613a4f85d8a1112254c916315e4a4988895344e4a9a8e13722e2750529a27c9109ca669783d8b7434434628fa1525e89787d0c922620c4d8a316e1f48b17a2fc4a44f98a0faa6894a8e28a548910ca4ad2d0bf23e5346788918a284978b709d4b45193204e9764bc9b92b146968b72e24c4a489510525a998af17a45ca5a2226625a628612fa654bc89529a2648b90548ce1)
(k 9 29 0xf602662ba364d89194e49d171aa5e89193a2cc3581ecb332411b3249b1aa4388891b22c4cca31232ec2144a94514614e6a8bb1164989c8bb2363550512344c15c499521331494b4b39764fcb548c555292d25c4458952fa5948695d16925a4994d0cb44c32c4e4bb12a5352f20a17a2465aa2206532c9912325a518c9153514e10a10bd24e2848525a534bc94b04d926898c50a12dca18988e148c5749115e2b449ca9094a26a38548bd15a2bc9910d2525649b93d2922143d8bd15e9782ec9391628d11057a264f4b493920a4c4919662561c2434919372524f51b45c22e4f52348421a314708ae8f68b93d0a65e4969451766685485e936354488992b254c938e123e27cb394e678bb89928a1134a4a28ad1521ec668e112329ccf113246a78b51452265553305399e24e918b74142a6828a7a46514908b514e4f84588da0a35ca78b528629cbb0991264fc9e9432b22dca68bd1aeaf84a8ae895594829920bb19e4fc9b93d2ee1ecaf92715e948d70bb48cd5051a464ad110bb222324708b513297a0e16e1364c43489f29a484cd97330653c20caf0a64cc518632f4594c92a619ea28a3a2618a9c821c319595745a95f0f65ecb893f2564c46795322e6a92d1223342f433d2d33650cc196d28e1cc8b89d142314ac8871225a42e9531920f22c66486d14227448813aa78b3254690c645cb496110a2d412a5ec9f94722e5c5654c421d590ba262a496d0873149e99a355110cf264fb)))
(br 93
(br 125
(k 8 27 0x2224b55305a9c2498cf04dd5319e8889714a9593d12a13e9891319a13ea29270c928a354629662624f4a894919221c9485999a27e898c525a4445e80ee54d3f27c2f49b352584a68891434b45689ca5660c999c249d2f0e154caf9592e25949397a4bcaa93d14a534a28af1962a6628c109f1e427d390c53242bc9519a33cb70978cf16e948cd26249cae93d16a555210e10e1514a90d513d2625292124e24ea485295210e5e833c9b544a982744894a5c4a49112d2574a88bd162a685e8aca562a44c5452da244a69c21651532dc9b30432433cb33350b)
(br 115
(k 9 29 0x31420a86864a5213e4e89d92a444414db0db42d5d1111ae6a84b8354d75752126229460854d5d0d74ec948859b63045749114a4b5451072bca890d0d290a465292729226c60853ce11369693d12116e594ac95f2aa524ad92751413693a5212b4ec5305328a82895a222aa4f4a2a1614a515310aa93642c6315e24653d8314f35c42c4ec648851524b4e113b35c828398961ec4389112b44435d1f57455c3d86bad648cc1894a622bcdb070a464842988fa1636c4395b0a935c579262764ad070a9a564ecb322c0fe1844a87735c5486a95e15e82859a4e24e3d8599920e64a4bd14512e274e10db27252a660853549090510d121354bd0a92441cc9b1455640d26aa622a69689d99244435c5e8d52629486490d246246548c51aa2b44e454959262324529492165e882a667086a90d2bca70d527e1ec4341c45889f354a51452424e82c4a521c27e8697a4a424e5e92b13a4d8116b889f2460e43e8ad2ca5749c9aa4a4790bd2562b4549c217a48d2d0d51c254d1112f0e125a354a892131e5f5532ba1ec3550b27621648d2912a266a289187b2cc4a5110d52944e8a48b11aa4b4a2a1a6b84449f314b5)
(br 109
(k 9 29 0x13a4a43f97112e35c5e8a11625352d21620c519072ca1fc4b8d71422545e8b11224455d0898d7162968ca0bd5950d1592524ad0515d10a1ec44905246584a488713a2546295213a29e989aa1ae434c106a8695748d93b2523046492d18aa28549512945b4ae94d2622521a49d2a22a4858bd1824b49196b48427647c60a2620c9c87f236192a88a909f89716e8984e9ae10aac89ca9a2fc4a51f14f2a4e10a94f4354568a929a2845e8c51925e5210e124425a6ba2206913e9d94f4c42be2265ba5a13e439072421fc6093d48c142548851223850513d0fa21c4894927e4dc988232468588981dcb74ec428e112e1fcc590b1ae5284144190b0e657c549ae48498885b0606e0fc2385f2fe23c5889f29e9d86b90e08713e324588e65f8b9a6e14a83ad611e03496eaea261132dca78d50e65e55714f44455d1b2ce1fc4186a9ae2942dc6b88f0fe46d6b08342c9186b99e2fc44c970cc17335c7090657cbf8470be59cc587f12e21ca7937222414918bf18c21c6789715227c2b85f13b41c41c5312927a528b287b20e6b81ae2b8974a49093b27a1c5532164991623e4dc6b82d289834a424b42dc7727a18cc9a761fc70a9e44447d2b1665792f04e96e2a4628499c24142ee354af1ec518384b71fc26e5785e9ae2dc628ee12a2151107b20a44c629453044dc35ce12444dcc90969112c24acd2a9a4c49b8652922444296d0d51234c55113b5144b9291134142f4a912b42c628ae9513847d04a4d724c2bcc92fc24c44c5f9c21c43f8b714221a57856a724fc274c91454b416e8892a16e6286b97a17e548c228a434948a929533)
(k 9 33 0x2944f827d4f1c22f4979111f429d8725a14a9e99504850b32d792a62548290d06795216e9c85523624c5689d19a5546285892a32413a2a47d4c49e92d0c953c9084850b2f417a6792d2aa3144e94f15a2c436a520b133c5e92119253c4e9aa25a83827ccf12a88aba1431070231c249d2326e25248c868e116e41c731050e646c9493b51450c95b66b5886b4630e4dc9d92716e47d5309b15d42c6a97915e90842c5b8af50c42d532221364a8d517a2982dce10cc24e13b514a515eb592d1c21b4488b112941cbc897222418cf8af06e21c5089724c1dc9b95d0ae25c43953242c199e458122678a34c410a548651aa1b4648c515a7090d15349c33d210cf14ca790719a2bc5297e08f2a4488cd2a22fc308a74cc09746c958d52765e96a2662bc43893936334899660b8929142a99664c48888b2ca4b4a68a72ba15cb58969c214e828cf29e2363e89c89d2fa1f4554a28cb2fa9793b2664c4b894d12a1ec8585127a22c949050d2445490b324c5ac09288a765944eccb2264cc5483286aaaa254b89310aaaa6354589312e25251148c4453d16b0b11422bc9c93f4ec659132662a45729a1c235457afa5aca8a225f4c395715249c4596d23e5943294325e4dca98892524f42e94d2d285834a0a088aba4292d33c5544294a0a92149316b2166097a1c21531534b49b97a5f4384be9312e255445a525844496a26e3c8cd1822229e85e9312524454d0d22a65889f94a1c2a289d1aa414b71311aa5e40fa5e86b25a1aa2f5292dc2d45eafa1aaae828a9491648c930d54bc1aa5a89d16e44c918a2966284be92f2e25285a95d2a467a4208517a9982a9aa1aa2a4a509d1ecd0870b121ac48cb50e129c4cc972ba13a29c4da0a1c24b49086a8e14a4599161aa0ba3da362ba6786a8e120a304b1434d7))))
(br 102
(k 8 32 0x29448d0d0ae1949b8c52ba5e4b596528a1f4252ae813a5b99619e4d8951528b93715a0caa7a5994313d444aa9650ae3844d859aa63241cc9515a2a44994e28c45d6342c4ad2d0b321a5545189d29e4b4bf18221a578a194e47c5f8772be314709650fa6792b1524e49690d11114e294a2971242434468c117e3245993620c3147095e0a733d2911e21a574648832522cc970735ac29ca329e5551b0a296e45c94a6644c1f41928d87f16e1ec4789d16f32c9b89345c254a70a94b412664a8a14a29d5511b26645d0d04e96632c5194f1121943e9112ca33d2935c0e642c62ca514d31445ce10a51944f51125a678444b312e385370ae3042ca678932bc15e708652a45189b96e22e1dc9d0b723cfb11b12b28d070cb0a535cb5)
(br 87
(br 109
(k 8 23 0x54a764dc5287093b25a2524dd1f13b13f4b486b064584ec8f98322c22d1127a4351b0a925a4848db4629622ce728e2a22224a54f1822be9ca0a4bc4a52b098952c98398850932a44b94b11127446d0514a3549e9292641214354f14d4e4c988512e4fc9895514f252828990c9152276a6a5a20aa392f17912a67a2615259ae2434ac94d2722b4414bd1394bc708a8aaa272184b71052a414c70a5a10a2b2659552644a4e71621aa3e88d9611aa4a84a49d1aa6488294d27a654aa92d25239c978b112e6088694a9986088d8b314a4ccb697b4f44d95f1c2634ac961093054a0a8d93d1334dc4ecb329a9c9110e1182948b4ac614a236aaa4214b2944f4829524e89983fada6a8af894a9e4accb96d12b564b19891c2274a4a1a8b86085e8b709690a608b132a94842ac225a4e97d0e111a47c598930fe274a5117226242a699e10a888598c117a57c95151324fb)
(k 9 32 0x13910d1aa4444889326e28645c384a921a8d85490d2a2254489114ec384b59062565199e09f4b4c914d4eccb26e1b4bc92d21a29c318a32d64ac4d89513b46c549554841b49697a04fa2e3ec4d8c52a222e4f4bea722a48889133caa88ba0a264b304c4cb4e448ab20bca1a2866a8632965ac9595532d27090992a786a833d270e64ec568a121a27c479311262644a8f20f45493729e2745196e1293ed130b72d4998c1121050c484b3354a68b11923844a8bd294549052c60cc4d8c10e68b88ba221924b4aa89516aa485991b276444a588b17a2585e9111929989094622e5349494b0a65e44499529e4cc4da1a24289853d0d16a2668b8c11174844a9432222f44d96e09944c5e9266b82f46b8b34e44996529a33c528c943498a261aa4885bb2a25444d512e2274b482d52919228c1f54725e908a91512524c8989395aca493f22e29c4a4a89174cc4ccc139c4a49c851ce725649c9e8a74850704da361aa4997b1622a46292729e3842596b11715cac88728e4acbf))
(br 103
(k 0 0 0x0)
(br 90
(k 9 37 0x6b294305292ba1f44e82dc2428594a6a92f24626c998ae9390290fa295291174c4196252859129e9370890a546c3093954cbd05d2464f4484a112e3684e56b2fa25caea920bfa76659232a615d3f11b2540c6294b5a165bc9f96526e4bc32cb70394e4a935c1aa65a1a21626c5b94615135c9905287d2625f4c085d0a232a4c4b09491849e8a335c544990f259495a225641324a4284552ba17a9883d93a17abe83c8990e24bc8589d294359ae564b30294445189b2964cca19372a628642d1b27a274d728e564b292f21a2949189710d1525b92b12a22c609621524ec589260aa1e44e8890890f25287712a272548a8aca1123549908b2dc42c7d16228c8712912110b16e9492f2925acd712651cb292b18225486959514574858a52a2304a2959256254598a924445c4a98123e4dc9f92f26608ba368897d2ca52c3b94312a4c44e92f1622a4519364e49d8a528a2dc919c20e12f4bd9651165746593f21a4852d0e1246254549650d52f44389744c2c4c513e0e15242f498a165144885e9232d63543c8a99162744a9452864ec9c92f25a434d705e9463551308b27c1365e9434fc888399454ac4ec42cb73142525ea66146608899a11324f499887122294a48a9222484930c11368b89389928a5c4949112ba434969131362fa5e8a91222b46096621a2b2898aea5253c2f54912b4ec4e9452ca1742dc4d91617a9881c9132a45153f09b4844a44b2e213a6a8ada2e1625646295f0a621a4c94326644c911452424a4b890b22e498899661662649094f1132464848b266594a390b17145c4eca90892f4a50b322e8885b92121617a8685e8b71664344894513222cd517127a4e5231712742dcc789d12e264be8939169491135ccb39c2a423c8b94a17a909133ec35c3845284997a3545493f44d07)
(k 8 28 0x3ea162664d84a9f63b8489964b48f8a114607e4149f02b11a0f4531052a442858a8a08b13e34a521f62c48b89520a46c4590d24c45cbf0b120a9d8122478694c49d84d952214508fa12a45c9e8692422fc19c3e8459f642d45276649b61969384f889996196328c924e4a4a988b9667384f84c44e52921a1f4b289526cdb2f427228c7da265bc5e90519242c26c9724e5b844d4f1225ac93a0e2522c47394e29e2464d8a909492325645c8b4144189116649c478a30b71f45e90b16246c538bf21c28c5152909509b4143490b17e2dc868bd0bd2a48b25e152918b312329a1f4518a2a522553309999536c85962116254919551660c94350509b2c425498898aaa4b43e97a17a42d651521ce4294e1964dc4e89ba0a54c52448a1a48491890a522862451b14d1f44150b45cd7))))))))
(br 115
(br 99
(br 156
(br 96
(k 8 24 0x9913514d1294d4a144caf94323210e5487b17b2dc2dc4c9462b421c9f08736c28c598489328283448b2561a4ac84b2ee53ca285f1061ec3a8c51662dcd50914c424e318b526a21c688db1664651129e498b72ee1ec418db2320242dd3d0d54c4b29592861a29184b09938c38d111134d438c95a4e1aa1d44c94624e44494a5a5781c4450932643a882899a569389a96a2f63185ed2738c2654315920a244bb96d1322d54b2620c62d51123261898821d272324d44195e1c61d46a942226548489962dc4f814946414bd)
(br 87
(k 8 22 0x1132d649ca495f27e1cc33d231c25648b8b31461ec4f4ac92b50c37a26a68b3a57c629172b21a46d9312d64fd4b11353c44c9aa263693f0a4a0a4d4e322e26a49d4303c8691322dd974ac4152909124e86870a9a1230f48281a03d244db0a54642853d0e118a968959432462265b8529c2226978c51664649891721453d2108bab250c6a98f24e5246285ba6a6744d5111c225e9696ae485546d26250c14d1329e33a9580c83d1a4398aa90a1226d8b49552a44d454a9a24e5a897a7a2568ca66093256898949c62b291851aaa5acaf84897a29e4ac8713f4b425689aca1464b4e126612944c6b29aad848c5552f2864acd994b2b653d131133522952709914a828898cf27a4348295f22e53581089a9e36ca695b2466a4598c361c53c53d995dc20a488790a52a5310a79b650c438c51a22944594b25630c3c8b544438d3f0a7933605290e316a26ce10a692220a9a93d1b61229892921a17a9087928c61)
(br 150
(k 7 25 0x28c59ce32223145b8ad2ee2cc5ad271362d449d3d13d30c1c668a5e2b63857b13d4ac6d96eaeaca2ccb496d0fa2d2dd98914a5e45e54d18614d26c708a52d6bd8a9a9e116b384da1a1469a85696b1ac26d9b14d0a94d52b09936c61c53c5332c28661a322d61c6aa93d4bc3843849934513)
(br 159
(k 5 13 0x1052ba53c94a5626aa593d0a5484a983ca462424ad591062566d887)
(br 195
(k 8 20 0x1c51918a4c4af90509594a12c9191926c294e10afad65d8ae891a565b83449b14a9e83a89e92615cac9450e233c5d86b1a215a718899964c426c911125a86585e912908c19231866cc8b8e323266cbd96b2ce28c44c42aa657cdb14519656ca394315b15b48d5915953c2cd6d0e120a988ad1350a9a5e7085d99741432c458bb564a384c8e156c4bcad94364c5657b29eb98a284da621d8548b315a6148291914a53c978979c6518256a29866d8894a49b2644597b11e28ca196b12260c50d5909b2562b24c9c228a528628b316e6a8564e132c5ec94895a6a4c50512926a2dc8c9b62b254c9e89aa8a4ac6da5e898f20f24f450ca31864d4869492f64ac628718c341438d2f0b72f64ac6296b1474c45ec959590e29191f14f3845654323221a978a38cb1069aa2617b44c4892b36c4f424ca5306252ad8829291964ad1315d07abd895a5e13d44cdb2a467)
(k 9 29 0xda24c21c991162dc1b47306d19caa8708ea354384c50a92b4d284396a2246d828a1949916e27c688db2a44481e5451aa1d4518891c21b4732b26941c6458cb2d5130508cb5cc5186795a36c1c2459761662ed590e119c444710870ea448a924415212b49c89a0a53c79051184aa8509aa08a688548ca166628899120a2489a50ea0cb1e4b51f41e45b89a9432b4389a52aa1161d4b507534416e16c792ce23c264e3292554328d1384c30ad07193230cb51121e8488c51c25e854c2b2b99855acaf96d514514512ce50cd18d129e69428a3cab6624888458cb384315550c50f4a501e5590adb2622c2d8b307a28c5686544c9eaba45c2d43293d1c2a28709274bc5650d2aa1160f22dd2731e51c2d92f2f218427ca912f384d283d4142dc7097a28e22ca78e134a48c5952f11e2b4519111860f4688bd2949b0ae9c228abc8a334a604b693d2aa244c489ea225646a8bd1111c531116a29b11065249e9553465e4a79ad34a6742997d0c21d4c49a117a4a44f4d509216a1e8c514611668a421aa2dc2889b1c21ec4f83c97628c6887115a2a41e46a9331c252856a222245e84887a69431111135384ae8d517a2a519))))))
(br 136
(k 8 22 0x20a5342a64d5274b43054f1552842449b4d4828a30a64644a8aa93520a938d51955942749f1961aa2dd4f0912149faba5d955182214ac9293325248b86098a4149a8d50c2285310d11cc284ac9852ca4d46a8d11924bcb394b18a708ae8d647caa9350ea61c4a9c20f4188618c212a564390e215d14c708d50ba488564e15c49e92f1825a8628a592708738c6193518a664c10e6274308b52bc13130c6d8c516a96836c792448c94b20a5549495912d14670b020ea13d30cb51b64bc6086090a16a4bd2714f2542846904d8e127e464a68e31b628d5d564385050e131499026cc91e44c9190b53845a52f1692744bd272aa52c8283ca6a564a5)
(br 151
(k 9 30 0x4a468adaa28b722e49c21427a44d450ce548c14142dcc32f657c44c95ab652c4ad3f0a51aa65493a860fa21cb48609861864d8b494a4fc5eaaa27a50cad94b28e2f4b683c97b0ce57ca595b4145295527eb28325692522f254a9a0994a49393f2d43242b4a92569a85493d62412b5a5432aa13acc8938fa5b4a6864a6a2562144e8bb14648c8709d2526193f17aac8c99272bc5549a8871aa2bc478a31327085645356912649cbc95b32c3245988f0a924c5e9c61c65d8a31b648c2a53506755920a3254529a56caaa26132564249991a24d451986224c48af2528684d894a4e59cad92b18a4d43a90514632c5e8a29c24fc5798929aa484f4a94644d414a57c5d9a933230d4545cd08db2b2314a48530c22265a8c393f16e4ac6d92329649cb187d22628ca68ad1825486195e16a5ad794c422e868b491e2b46a8bd13249c2646ab320f245c6d8c324e9a8868a90b228c568568ce664c38996942a45d8a315a35579082a8a2654915e3042b2354478b35a41a4c32f21f45a9a14c4449892324884c8b51190a30b732cd129a6a42d4e33842b42d5130f6525450995e434a3587b4cc3443454507a18a4c84f21c2649313f1132a4af135113264c48b50f6598689132324a49e94917948d2704ca260e1226b894929a5a5bb352464bc84d95e2de23c6b1cc5ac0f6a196b49cc31271c22dcbb04cca944cdb4b452c24e2926195f26c6291e2dad48948a53445acb714328c8c861ae615e28d7f1aa2fe5d845c9894a658af919123294770d1186b38db0a54ad21)
(br 161
(k 8 24 0x11324e4a9862bca79921825a8c50b535432461181244304a90c12aa53c548d54f459432cd5344136a689d18a2d45e87b2563542d55929249c4b50d2642b53f0a314f4b45a8c5384344554a78d14b4be9650d235465d590792d4ad8ad18a52853d231234f4988a793d18613c385274b458c61852996152518e31a2305210b52421ecd51271c244c4b55d16a3046b51ca28618b5a264aca2851861294ac852913354564b50e12a42f45295929665828d5925a32cb70d5192988af0af14b44cc11134f40d60fa65883166325132322ec3d8d115f51498851986226678e3485351225d8d11123145a98929224e549630ea2f443899131304618a2a6a1aaae86099227a192988a5122524ad0c32bc262b48892925646494b10e264b18c315ec086a9c28b89a95929a26c608b71aa1525e8890a532426ce11672962949a93d2b2304909461c252c609321c248c8712d3450b)
(br 76
(k 7 27 0x5944a8c544c678c314a51c71896a6642c8b889a56a697f1aa5645754b20a252869992922ba9f82a4564b732a244a9a0a2b4b894918a51c6a88ba3218626d2910b15a5fd2d1172526088c92d1829f89699ea286095e2f220d2715d25a5a93d)
(br 139
(k 7 33 0x2749994a2544585f0d65cc4189b2aa52c9f953246038952a2a6a2246494902746d94b32d455341c25491e21c32c912c60cb29a9895a2625e8959311aa4f49193f2cc28a354e11b64849eaba13a618484a52d457589090a9a6089095e20a35527)
(k 9 29 0x9b0a9294919351aa3e8b497a658af0b517a294438951362bc4798913a53c4c47d38426a89a5a2d24b4354828870a2a29221452a41e55d26a3084285d12b5142f52107d354968af1a42ec8987b13e5e46d8830a1145384cb0b523c578bd09d2dc969160bd1761843a8d51166589d0d525a9094614525a9995a2aa5648596d2ca2444154516a4b4548bd3044d49395f1aa26a7092b12a4fcad9332a626ad48ad2d21966090b15e434890a510e648708ad0baa48c326670a0a5ad4525a624a492325225a5194b32a26cac93d10e4846089985b0ac9195144a56936ca997b2b648c4d8b30908fa9593d13314f5bd2d13552c4cca3067d2d20a51cac8d51f490b028987084cd45252464438db1065245e8911824b47d4fc1cc5d8a361c25a1b66095912226ca49233023e93f30ebc8554d78c553c1f4c11364342a4e3121354a58e11665785c5451465dc15e5492d2665fc9e8e153c53cd507d1826489109b524ac899af29889a8612265682a4bd0b193a13329665952708b29361d44d5052b216e4c5211335146485649d312484649aa12d2f45992217a568828a94fc20a6589d19236c384b761c43aba0892dc2dcc519e1d43d8870c52b2528b492218a4a52112b22660c1196d14238ca48db11e648648db1aa384a493f30e4c4439692f416e708cb28c44d7916611944c2255d2f257ca4864a6256821a42a2636c488d52bc24c2156b14632c71889a6a0fa4b90b1226091613a304309691362ec4d521095a424cc9191309e2269684b982194b712b2b252cb69312665146494a15a5e89592d3845746094617a5a47095d13648986a6832c969c257ca990510e2b45786a9821c2858c9186524d1)))))))
(br 96
(br 107
(k 9 25 0xa91324f42653920a2e22c4828a74d4a888ba3214e9084a8bd2a644c5b90b26620c30c14c61a6654c2b86b16e2ca5087f07522c4850513345c579b60fe918658c30b6498649051622a4a323c598908b7a6a2dc0c91917649c488c511714f3254525a22642845845ada29ca916a30a448a68969524c89384499252c428bb5445442eca790729a30d451452148d034ad28293a2324cc9396925a888226908a322c5393331e14e918992b614f4850b14b4fc44c5490b1b430c539762d44e45da2e24214e9194b0ba2ec4b50b20a4cc978c916e186899692f44ec898aba7a3466591726627a9798520a4449c96628a4f45354f4c454c54d3567c3a98d2164ccd296927a59462ada1344e58509d6a45b5050c313525d1312d6542a46287d26458d170b108b2a44c8629422665d98522ea2854a626da522624848b8a295322e998bda9e2644d4950b563c28cc91175ac4f511059a664982d493a7a14e8c899a962c42cc9d132166498a28da1324a89ea0a2a23288942c254909171dc4cc4ed9516a9f83e9391394c44c55148c2ec4a89c97a4885e9352464e4c3859935116274bb22628cbc94f5b42725154f2262448f92332a2aa514992a207a2ec5b8850fe25d331450fa2a8459334f415c1e87e252828459294c42763e8854842bc4f4b323223d1736cd5)
(br 97
(br 113
(k 8 29 0x2521291392f52717622d550bd1b62b44e8fe16ac696b2e6ac98b2ce5dcb191320e5acb688b27a5e4988bb23455551093a424a8a896d5c44a49e9322862554d19212a88849cb5095545650692525b4339332e22aa3a8db2d6544a49392564c48897d27a324388aaacab48988b131a1d44e92916a328a18a4a4e24c53a5a24e2ca9ea322a25946589912f5b44b93924e08a4585d88b45c2c49c8bb14e41cb589d117265190cb2965b456a8e24e5a84c9a2a284b8a11212ec5984f12b12e3184b8b5a96284672222d63a85d8fe11a6542a95e15a688cf8674a4938464952924c43386d15a5e89384392a9684384b8ce5ec3f92745c2a62b250a520ce5e8d12221fd3914b0bd2ec4b9290ae2a23192d1594e49894e12a0ea498bd2d535)
(k 9 22 0x872c42c4971592a22c446a0a20a6886d93208d2b468a72272a187112b1a29386da2e15a6585b9162d432647cdb045a8a4b88f97a296688a71451165992d1452724f496931544344cb16b2a6a18448449b65942255315a22c14eac9a20db44d0515528aa489e9924442c6a196e1452ca4e4919b65ad071430e219c538d12cd6f0a2a9654d1709ea765351903253b54c898b327a15350d7b2fe45d2723c1a49a992838ad14b2a244864a560c94d57913d45c164b315932ab489aa922644f49a8bb2664ec4c951554264b504cab20c8a896d20a888188cb19223432447514196a2a32232444d10b7a769685992b1162248c89924619619cc90b31b4688aaa2222296a4e4e855c32d45134338aaaf648cca8908938ceb68689552dc4854d0db2d24ad650b70ce838bb1490aa8c893a5a25628a25c938ce9a882a222be1429a91f1664848b94b2ce54c95a7224e28a8992b29625c9c8a71763282b29d94941ca2899a8e54c2ed4d25a5bca5883abe1a252c9594e17b54cb393331626a654db20a5c49586d14d52c5ea2612e6585e8b796e97883a3228e8885e91f49d9f13b09732c9984ca264ac83911352654c6890a5a5145b9312d529))
(br 87
(k 9 28 0x22212c6488d0be27c50d35088ad2599391321ec2ec8b0fe51c4ad5b12b58ca58930908792cd2313541c4789593d2b61fca187b0b60f4b69192764bc829330934d4c98bd1328988c92b1765aca7a4e08b26a8987b0da2cc5397107a56c4c89f28c53c5a53327641c49a7e1131d4a79a216625c4892b09924c4cc4c8a6a32898479622a25d9350fe6d84e5352921669096922e0f427d4f12e2a45d8a794e0bb19447a0e22e98822c1f14e1ac4ccbb3860ed2b095a9e5e4d89353526549893f0d62645194925a45c9984c9664986888992629c571230549164f4998d144c518b306755c5b52d14d65428c7d1134bc8893122e6da5214f25a1acad92b2c64fc6d98d2d23e94927a08b53c48c6d97a17a688d504b4bc46894a4224e4d49796b58c2f53316ab68a796d15b24e96b0628e4c8a18bda6ab88a392d2725ed4d0c2a425acad9492224cc5352b090aaa938992ca6349c93d5644f51914712748c978d529a4d551088a5a5349115729a15249d551234ccb8893a220751952d25e28e9a89a8bd2d494a6215258c5d91112a5ec1d92f27e50c9985b1b62646886b6544cc458a79b656cab92b25e3445444b92a11a07a9c9aa1b61529490a1a23543907d16b22ccaa462524c85e88b2d44ad2744ce3)
(k 9 34 0x6b13328a4d4b32725ec45d331175a495845a425949e87f1964b527091242a78a29b67193b10b11625cbc86b1124f49694f0fe17a9884a9b6284232489460fa9091e0ec264438ae10e328599392f61dc8f93b2464ac9993135445ca91231964b4a78950b328c6492115225c9d08f24e1a45689913a54ca2885152b589586a92219f1dca7897139444969c60d6328488c91523544e8ae50c67ca283b9aa9881dce313a2683b871afe53c3591f286228989331922a490845066bc9510771aa10ea29071c61156b1331532864cc98971276a78be1b63543d85720e32c4c4e31fc354328a61c653d292ec23c598ad12e254719310fe28cb503a99609921c234889392565153512e32c4a8a916a7189d18b2224e4a28752be47c4a9432762644b9332464acd52d6688599171464987188b16624ca7037065264918532a613a518659162d423ca708f36c49c539aa24c45ca786513a22c9190e16623d2927c5b83a8d11062644594f2d63142cc910ca51c9984d0912c44487f0b31626584d52727a484b491925222c4b8a927427cc913528c498570aa9464ac689c61464f44e92710a23c1b9450be2844c92b08a1a2598532624cc5a8693545b83d8958d10ee5985707b5ac2d4930931fc2d4970b323ca7890a8e1c65ac4995b12e5ec9d8db55464815299a522149595717a48411e6d88522c36c8309e54c9389494612a4c8a29a224e6a8b50519aa9c8958b312a4996e14236c4a41c6229920ca588632a44287518a2649583f97a2cc1d4d116a11e518508b52865ac278851324b49c8a324ccb1f513))))
(br 93
(br 106
(k 8 25 0xb113922ce3274c92da564149270ca2144ec9c9662b43894a57449c9084992e5746796b27e24e9c8711f4bc8589512729981847913a448531452425384344f8b3294a896a1b62cc4685530e1c4628bd12e254429510892d45385aa2e22c2245b4db274d709096220c4691707d254628ad0a61844295116629caf0851629883488b8a1a6253d4516a62449c891ae2628885aaf226a578bd15d4344c44188b0870f25292f0a6106578a326620a5383b9c6266a882c9792d445c6d88b2b422c22c438a735c5a8ad2862f4894e49113f13959c8b82995b5649891909d0a713e4ad394d42e82bd395544c5910c19592ceae9315a42f52f11112647cbc8892b24c442a0a0ee2f444aa225610e538ad18a1162748318342c2c4b509f564a192f266a285e946434e1)
(br 113
(k 8 20 0x1b62aa5448c9271c24884a8a50912f49895513e9686dab21b64287095929e36c9a87922214ca30569862c48285f14e3843b89f274ad1c2414aa89190a17aae89f2d22c44a89894a1e49389d2a429e888c31c2648a796920a4443c91925e56c4e9511925746da0e0a34b44592b22e4fc3c8b313a5a8988a6986908618ad12238464a8a2b656cb52665449aa6250c22252b1622c27c9725613e22d4f09f1161dc4f12d28a2b827c458b52949091925e26c948be0ee1165ea4e1362d47f058905192a298325e1f4ab8330f650ca789b1cc324828a11122443192929d5b2b24d44148b22248c3e94d27e29a99897aa20f2ae85492227e1e53925a09e5e94f07716b22cb109f21a26c9389714f56ca3384cb)
(br 134
(k 8 26 0x3b9c25187084196e5888b1214ac9a85aab20b74c4709452722c453936106b3895a0a2448b81b882841a2e3e8530c22ba459513064b42c4b510526c22ca1ace2ba91848d5d5e416662c7929c2c4d71392863589c93529a136a19462464ad2132c4b49094a29c832ce50c5655d12a54c30870946146a78b515924249c9b12345c5dc4d8b724c0cb20c6294a48451a72256828708b72a629882826c14ce14acb712a0fa51895ace256ab8a717360c4ad5322e2b214e8289527645d4329e39848c38ab21742994f3064ec3d953286314428a712a414449222ce2c48b8b517a4d4459052a66bad628a2b25a88525262417494a5a28a484ca93a30eb482d53b5e44ed1729a3429ca5e24235caf145116574b68c52a2324298af1661849c91736c4d49792d0b734252441a9a4e44b4db15e22cc3)
(br 148
(k 9 26 0x4d90512332c7091105ba465a8988199c2428ca8db14c9789d96627235d3308b1ec3844149b166c38588bd2b42f46b8db21c4fd0713518a4144289b24233caf08b0b74845689596a29c9984597a6189a92128c2a53f11a28c499ae49c3d92b10a38426c9f0b51544b4870969ae4842a88514e5649589f28a8383e9332bc33c708791ae3687095a1522f5170af30c35c35d211c24148588722c41c4f88515a28c619b60832a45b98a32842cd711a4c49383c85b91655c538a32a44b49b19224e428b39c21ae5784d8e14ac524958bd123256459961961c299a5e2464ccad90b25620e4ac42a764bc2f88719e55c4b89b14f2bc98a7e1168b8a78d71c21ae5a93124e888ae12304595e5ba9e1ae888e10d728c8b8709112d43852b0e15644bc5aa6211135cac9212ae858858db136a285650719e2d451a7615e2845a8cf14e28c5e986136266968b32561527088b276658e61c253c4bccab3e49c5555716626c5685698625e62887097b3e6d86d94626630d051232763244295b2662bc4fa0e29a4ec70b0a25a36c9e95920a888708b12d49d)
(br 78
(k 9 24 0x7099209aa563993332c6b86d0aea4224e8293316207ea98872a429265a5e1924a8b50d7624315110889054acb393326a47c978af10e17c418a72921b4c30c328c1ec428a716a444b30ac89629d45166244a51260da2a882a6a25c20a6594d5744489a921324484c529211932d9916a624918c345c30c5788712255c54cd71062cc979b61592d2574a78a91962426ba9a5244acdb0c3124428a716a2564da0e18612330cb11c21266595a4ac659052e2a28a6ad2554ac854a5e2ba515490a52cc9189a9190e28b8a29b62f2244cc94923414a8293524e5653d3121272542dc8b19620a535170b757453a422ba384a30e12d413e22ca5292114569451c2a88a68c191645c9992718628c4ec9514e314c90589860ee708c925e2d49ea22be86488b83b96628c53859a1618c4f83196e56c565230d724448c9b32c45ca6a6613535d530d741c28c8f891a0e4cc368a722e618a292d20a708a693352445cad1272468886b92f0a696e8f90736d6f)
(k 8 23 0x6124c4f89710e41c4fc20d391f44689510a29c32cb50a716a214910f622e388538b52b4234ac8950a9414530ad13b32c8595322c22cc309f0c314e27c5a92f2625c43d85d294388e110a9688c9595441c25388506dab25b870aee4fc16e70a3e0a350d6d16653c36c908a92a227a5e88d20a152709171234e42d4cca5e216459ae16e30ca186d15221c9789110a33c50d1f14d3842f8b311f4fd3b02e9361520f87916a389511161ecac8c920a528db0712dc29c389860b48e258846a6a6b845c793840a51363c9072629685b89893332c969525444cc618b31366495907a1621c49114f0db41c7b0c34bc30e9da2ea6848483916116658920b71965892f22e2cc9e90511a2545086d0b7564550cb12b16660d8720e26c438d718a174619212a6166a189f052a564ec618aca661a47107936c41c7b4e403316e5487b19e24cac99614a83870a5a22e5a8950e131419e5288b3241b60f92242a8a398af))))))
(br 87
(br 113
(k 9 22 0x8b22c991c436d2d0db23ca689aa3227436d2112e41cc308f23410e26422d0529a5c49090d20e61aa208b61cb8a9e16a5ac2d54b27e2d2958db2322244289929e4a8b8ab626c434254b511e28cad89b10a4fc969c221a4d49f15211e08b36c5292724629ca895a232618e112a28e4a45396728c9a85196a2728388383926a1cc2d46d1b6464549620c22d42b51308f2c4594869221225193108b38436d2b4b421a3f93f2924ac8c88d28614a4ad2731a15a918529862264349192b244990b125e4c4618690561844288f1529097a1c217a568b30e125e4a4a312958c14756d3953c1469ca262262aa4ad271c2604385511514642f56912136cd5093a5e4d4c314f24e0e4be8e12ca2942f49113a4c89a9591325a4a389ca5a1623592f2b61c294a0e12a27449c791c225c42959292888979514142c4839526885a85689f09f4ad3912b48449d0d29a26a525110caa7a4355b16526c1c2564d524e30c5a91627a4bc2b527226484398b14b42d44594b29a2f49092f16649c22c9b28c272709132b626d070d120a4f4a692126249c3e8a72a429aad9952d6634c089129650c8c94927a2d6ac96327e27270911264cf)
(k 9 28 0x9114b3447089a99212a8392712b4644c895a2209a92a1ec8c87330cb71ae16e464c53261b6414a907912f2cc628c32b613d4e52b0a95349a86d8c32e22ccb386d93235c648cf1a28986786da722cc619350b32d45395a18a4e8618938d71923144e96688830d3917a26d07044c5ea6a9c8db28c1a289851a9e1b68c88508b31444ca916729c55cb31555c44cc549ae1b64d883a92276ad84d93b38456d3f24e9684d93b2561363f82998616ab894d1131a46b8a9068a72654bc96d256284649632ae30cdb12b4bc28ca794d52c44cb322e90a522b228c528478224c32624acb996550cab8a90a356cb70a328633d350c353413a56cb70e659cc18a526a3154f1ae0c65382a4d120c186bc9264fc24c6b88f18a2266189b19258c44d4b09629c8b0a312722c4185f1ae184548992ce52c4f93f14e918619230b70c28989d14b23c6b8931926d8898649352625cca31b64aca696612b30d1703d9791462b6689692ce23c4ba261b6918a6a562569093f0a309b33cad8972424ac629662e66b89189b2565385a92b45c44c44d392a52f4342d4538831a24bc2593f2b65445453b17a4348b83c8ab89329e4bd2132649cad8b148c159344b326a414908c507628421c4b0d120c48c4991629c434d726253c708b14e44d56b090a760ada7616e45a72324b1a262b66b99b14e116c584848b14eb58ad8d116668ca78d752c48c9d1354cc106688689661325a8589164f84f468a420e4b69331392cca890d5a4a3089a46344911350fa599190d21545b9bd17a294a78c51c24c456a722741d88314f4842b8a70994144a8b101f24483a5614f0ae35d21266242688930d7274b689097a59c4e52b1332cc9889136cd5))
(br 156
(k 9 25 0x710c63143f8b70aa1ec4389b10d23c9989324e44c708c302b4b3154869652aaa9865a521c20e209e599a125232c551322c4909c605e35c619490a21745083a97a63c6a8e12222cca30b70b7434a493f14a2f69a89316654c226869535ac54c9b13550c9884885e5134bce31292a68892b0a32924449f888aa64ac86ab612663c619c2969450d509944c998d10e24ec838678f62b4478d70b3315590fe12c2287b26a354908751a22a444c7d1652948892932c244688c514a2a48b89f1ae384870949964d84444f1ae3844d94e28a5945153527621c918110ba41c298d70cb3143a8e122219e6a86793e276688e60a51ae548e10f626c4f8d118a5b894825a1a2dc9989f0873444a4599c64c44d826cd131e35c949c2518ac92926a618f216e4d445ccb28e48c518c19c62f2a793118f3846186188f0994344c4d5112226524d12f208a7089992363d510b31861ac5187b13656c9190e2263852d15d17d434a48c51522c421d351c245ca2a760e1355110e32564ec618cb04ca5a5645887d4345e9a512d1c4264b31a2948598898c651c3b87f31e26c0d659a5621a21a4d93d16647d7b08733c1dc6596e0cb68ca3113252ad89f0b309b4a495a462264ac5b8a313e48c61926196196bd89f2b62cc4bc6b09f4ace315b2264acd561c1ae658e32523853f19c2f44ac2c50721a618a2a621fcad89d94620e688529aa29ca78618a5a8a16e398a31592cc2645292624448c86a6a14a3a84792916e5e898a221662be909aa65830d4b35c59c689171aa51421d2b3843441664795d26a618399472b62f48f92b262564478c51325b8a994a1832c4688c50fe19649a8a2b226452a1a1126aa2613532c5180c8ba08a4985894a1865989495a1666a89aa9222630d070a70195e4e11072265252138c8b)
(br 150
(k 9 25 0x4ec9193532c8589d0854445684d51341c224c309d1520aa3084491e5947089994725e4ec9e9814a41629491113235c61a0e5183c8658708c49364cca32a44989794a2b41b85199e146448c338c2523855709915258a8a0874bcb182e9ae30ca78992625c4ae9450a341c1b93d242a49622442f4a92160d47082b2662b4294d10ba2524c858a7e4aca484c89d50c9e8850b113e24c618750562442c4cb10a7184f4e31234a4b291323c35c898c31c683825e4c962674528ad5141629a8b3444670bd05bb128989196226448c8712251c1a2b894a24c24d3312730c9586ba1625ea983890d1320e29aa8625e7085e92f2f24d43c8d120e0fa948c338c4bc2a471a6a1c622ce1674294674a92de524428e15142a4688992b44a470a222786b9131965e44bd2912941c599110a330c4452b0d753c44c658a725642c61a762229889314a2864bc65a1a0e258c28ce1256444868598bd21a384c30a94c5710bd1324a8978889162cc6889527444c4790b1262949190712a71826abcb621a29499d14a5bc5489490a524988e151473)
(br 144
(k 8 24 0x32c8930a33aaa93d0bd5f47189d0572c4a2865a6a055624ce8e30522c4a306a0c60fcd51351742b244872116bc85387f12614c718a333a2244e86d17a2c4a118a0b71c614265a2635c1c49b02130c4aca794721a5282baac9a1354850b12249e8f225e2250713517a3a80b128a5c4296c4978591c4c389d2da2845c4b695d25e0e58905a56441c4d4e324651c44d4b25610e9d90b25e6a93f0459aa5b49797d3622ccd716d2b244a5217a4a4aa93d0d702089b55c83916166528529292da434791c42f42948b214625432a467549)
(k 9 28 0x11328c5b89ea76a989aa4e2b48387513a1324bcd519d1321d4da9811e44d45655332a2b46a94f24e67462afa0bd264d70ac9121684e8d52444d45eb520e34d5490bd14a48c99b0a0992cc9aa2217a4fc624d555422648af217a3448f052ab22244ca1a10d4ec859473525ac839792aa25eb88ad5b423c6a85ea1a98816e2eb3a27c6a86aa564c45688531223cb68993840ce448310c31e4a193f1c223ca48aaa62b2871913564488c51ae42c4d8f230c166ac8b245c2c5713526c44ecc09c519e5442b2ce8f257c1c94f27a33ad09711736c4cb0d123c256cc86aab24c8b2a6213532c8589b18647c598d12aebc898897932a48ac92b12a344d091721456842d430a74bc619c22f22a42a4e114a2650705f4d72643d9472621f44992b1c621442ca3936152898ad17122e6a85893e09b44cd115725e7084993515a18c3692f28e384c34a41c51143c9d9302544488cf26a1621964584c99e528d1564d88589525250d51413b44d591321aa988c32aa17a1a25190b1ae0a361ce322e30c59891859a6265927085a7e9a8d88a31a24349a8491424e8989356742464c952ab89a91f0d54c56313526648c4389b21651c8f8c3262cc89aaa212755d4905e8b31164f45b9ae4ac488e110e15719d1304a470b926c4a4b7a938aaac624ea8b121320aa5e832d3531248c859172565c4a89aa4fc624d709f5e42255b093384514a90d54c42dc4e9513128684ca92a189a870a862526a8cb12256854c9d93d4a44a4e1146061ac6a394b25650c9d93326a5e89511327652c4892b1966893f2a22464f54923e8384a44e8e14ac538d521610b354b30cb26ca784d8b32de32cbc877122988d70d528c54c950b112a4786a93e2923844a98130e4fc9e9330e142cd14455d))))))))
(br 125
(br 136
(br 150
(k 9 25 0x19b34ca78c72ae6d85792a2942bca115518a2dcb116513a02a4a99a1625d84a8af30a2845d9312cc614c10629b62dc5d88719e554528669c2b88d68d72e29784e85899a5541d4c118a294598959761866386609b254da8a110a30a608a781c99a17452aca544aa8574db3842dc6792b2ec6886d9550ea58850c3327e0669d9654bc4c4ae842cdb4fc5ed4f13151c5753b0669a2a18618512d42ec68946276978a1ace19eb69515e4790db18626e9da6a1b62d430c7092f0d354c658d71cc2cd1b0db274664d10d75bc5c46b98e1b6608852645daa62c4628a525627cb38cb26a16a334588669b6c085354f2bc15d8f05289918233cd151c4aca3ada2a64a86d9ae4bc54d1b16619e2bcc70c716536c959474c41855bc8f4ed390a52da1ae4897a1351b631cc32ba27c30cd11624e4ad836d3b2bc13561cb28c536d4f1393044ec851761b60fa5a9390db31c9e8a50c217a5d8b70b134c31ca335c5945a8af4bc38c6d86d13a1a4658214d10db14c36c69142698a70db35c56c7913b4bc4bcbb38529)
(br 174
(k 8 24 0x6d9aa5b93d2965644e46189f2c43285b8ea1a64d9851315941b65b90a1b630c4f946186598699492b26882753119e21c9512b2c6564b895b2662549a8a3a3ea885089153c1762446198b2524ecb6a726b83855125c214bd012aaca72618d713926c6896317a63829e438ac95b2623c94923660cc8861a96184e10e21865889a9391620f4ad93124430c30d1b13a4a8cb11b2c64d49493314622e709ae0ea2b26a98e12230cb316f1590a71ae7083e9621c2988852f65c5290a15444897a0614a4b381e4e15648d91f0e26049e8b1344b50e132446c638858ac89515c255492d22b41cc714ac254858b747c14e708b74e447c5693d2566885698519458931058cc398e4e48b8b11e458d531c25f461ce30a392a31d1b0e32366995b0c70c7524d15945647093f19e5e45e463a62584345490492844c495868892589892d4cd)
(br 154
(k 6 24 0x1536048f9c29c99927a256a58a992e584ca85a9674dc2d56312945c2d5771c623e4e8c90b54bc3556d0e32942d4718c953c25e2d4e12ec6048b9ae16e63931)
(k 9 29 0x5bc9c819e70a7222e6b86ba76c28614916041c24ed8529410a9c9830b1304ea9532ec648488c522e594754c15a41c22ecad96330235c8534c2149c89cacea4847ca48bb4e456460a56594598c332a5dcb1969262c68acae22922945793a22e11b2cc6d97d27e236a9838458a723c859a6ec28b1a6213ad289cab258416e8f9655e45959518e2ca47d691650b2524638ea1c2b8830ca11625282c9493244e4ac9172d231c64b0212b2b257c5b83994a2567094f5a447d911b533c4acb2b52286e084298a4e416e6089c9c258c6389134a324d88616144e51b15f2165ecad9432d2bc8b19771926545d95923ea489ca624a99a15e304c284299252c58861262604c68c5252524bd0d70b10d22522487313a4d8a51321367093b0854a43c98d1621cc9b0ee2ce8d89797647c9f94317d4ec4c8a51c22624ecd35cc524b51496140664a56953c5a56109bac64c46994f14a384e3033344c08698bb2da2a2c29c118e29ed685790a1226a89d9862dc2dc590d730a628a514926457c304b723626eac8c718629ea195118a26454d3b0c338c951492b2294d68b71a614a2c91f26215e4a8a338423eac88f98253c47c772ae4ec3052f0af5b45291b34539554cc8958c10b14fc348611226a4b692f3626642d5490598e326e0cd45cd399929a57c4c8450c7186689a54ad592aa35539031d3f2c2354c4a564ec4c9995dca583c86199534a534ad8cb5644297727e5b49c8db30a5555105353727631ccd4cc4e45a91719a6b8c0866a728d8144588a52ca1a4d48cb334524c09a5544aaac61532b256cb397b2da57c998c74e4a8a9e14a354c48851821aa655990952d4c68bd2e29882dd4f06d30c9f8b307536c1b51b296164b894917a5dcb18852624ed2919516d4ac8d94f34a304be9612525243a8d5332544c91492753d))))
(br 133
(br 151
(k 8 29 0x64a8a35c9b8b716225a7085b8ae3444b44f91e3149a8a531e4ad212ae286548ad2ce13a3b84990a34450c631674cc35cbd08f14a9f8968ad17a4cd8308f292598989272ca564a88bd1925147092919e6597628a55cd50ce2643844b4c31963245e89b96e4ec6a8db0ce518499472924fcac93526213d264ceaa26245245e8b72b24d468a42049932a29214ac2dc265352b44a4cc8bd2f2344d50ad334b50e119a16a9687f28a36c334cf1924d4a6849d4526455cd51492744396938c32452d6527630ed796728e584a68524b09475156d13132c9f89119a63c6895717a5445b49886a8b351430ce31452444ad5127e2d2214a29b612e1b642932276688a28c490a5484a99a186658658bd1c651c5896a9e8654a68d130c9887d1522ec23ca688a2143284b92a2dc3a8b117a28a668b09ae9086d894a8a49c9f8cd4b44b426d29314c1)
(k 9 30 0x23d5905699225a5b8aca6a54c4b53712d38c514a3a92ab8730ac96a6a8564c32d25244789b15249c911a61826382765baae6685d8cd2425144c8c717a525550618bb55c9993b1b634c6385899a524a30d50b11aa3053b292488a88bb2f44389309d9821a4c90bd4d43045d96eab8db0b533c304a90b0a4e6b855cc117a908609451aa5682ccd534c564b298e05f49d55cc93344ed331574b53d05986b986ab89ba5a192a985899a38c478c71365257f13b2664fca594f26a554ac95d30252529096a7a0d52442d4c349c49d211270d74eca90d734c34d290db31c6699612e2423355926e28cbf9890892747188b98e1766a8c48d5264264244d5256cc8ab9595a42dcbd0cd3244fc6aa5218e3349d95a528a495916a334e126213a19a514568b2a622652b09d2b255cd50c935c4d45889f1a26585a97a19a15ac3a760d55744c94b27e5642f4c319ac4895965131276a2982262a8854aaa2ca4fc295472a660ccc9450a559c645354b419a968aca8a9b86393f5e44d54914513b27a52434865304388850c95b43a85bb1228c3255d0b52c454c4fd45294574c52aa2769686695a1920bb2744c4c762430d792b238d3548419a2c49d94928e2d4479834b48b8d11327089695f4cd430b1a522249f8618ad8618b347cae93728632cb09312ca6397112aa28a2af22c432c30c915641422b4448d52ba5e5453125a46289517a4294f0cb25a4c4b197912e6b93b031d210cb5a4a51c612a9b9452f22349899a1434c549189121565510d51492f4e105b9ae0c32dc7919e1cc628bd10a3543545192225a708b30a33344d4185290f2334ad34c524639a512e52cb694f2b25149a8d727a294991651214ec9897925a1864c8969214a4c28c51850db314989652a251445cd535c1a4cd3054d))
(br 139
(br 156
(br 112
(k 7 21 0x6985b8d50a159c5690e16e6d93f26252c2ed2f0873344a4978cd63c5951b12f2ce564a589523636c2db4a1362864795e01ac855549891b594a492f2525f4a394f4dc29c5d8d10b634c618cd0c3564628a395a065564b701d99a348959b65f436d4905b90e498b2850a36948d2a7632d450438b724c5a9aa2dca592f15a2a46d8c318a33c71957176509d118725652cb98c369435432b1e1c6a493b14f2bc50c2a4d332d35)
(k 9 26 0x11e25224c0fea797324e50cd32bc319370af31c9782c54326c21d4527654c1422bcb11264ecb097d08543453d291614d4a29ae2cc15e65835d4322ca98a997631450cc71664bca51451661768d8d321a4dc594c70932bccd0578da2c41991e31c9b93121a1a2a29821a267ca99871364dc8d0951552c4cd1452ec6b45890d2d42c43100756b46d5643290d2646714d21a514578aa29a628434af0af2545689916215ea68d12945545a8c715a3041263c8b521a244638d7264294b29760ce2648d0b52aac495d292315991271621322bd370d243428ac991a3142f9a61320af50c5d927296639571263449d85a94b43446836962142719210a732d350b2867294608b518a2644c50d31235c6586d1a28d8658aa897aca3326099d356485591616045894728a0da628d11ae949864fc2ca2dca50791b46989b90a6ec598acb4a5f4908911370a51a62c51b1a1434514991c631d4d09890d215891590d29375644992150c9785896e2b4b51310b7514a98d331235c9d9d131e5489b869a8a6289e9591ae948a693b0b1564948c75744bc6b9211222ca4bd451a22ae2b26195e1965d8ad0c331c514e34d4cf1290a591e618478a110a22cc2ade2444a8b3094aaa1ae42a1a0b72bc9d88d2944acaca8a2525cca926e182628524c331c29e578d7276514a3a6a25231c4693f10a4c44d89114a2a48309b0754c49a9c60af30c51531276304669a66d85a85ba6e534142b298224eab98f1272cc4c427cb50fe1a45d98616216e97a760ee2ae5d90e28628a9e8b9a4e4c4c798e1866d8c0850a4e1dcc797329e254488b31623229d8cb34cd5))
(br 144
(k 9 25 0x5ba6e2dcbf9490bd49c98aaa04f534c90a6982c984d8a6aaaab84a94d5744fcab92713723d850b717a5a8c52da0c10b755cb698118a648c71a633ccc8b5514535350851453042bc9a9625485e863a6a3245898b0e6192719532dac4813c4fd57324a18bd11a34c5d8d11352a4589910f25a46099916a568225350a796e6488513626a938609ae5a428a64a92b08648851a916e15cac86553430c3989317d3256113a2a4a505799236c988b71265bc2bcd71763346155914d2c4cf89a860992a28469a61825a85497a17a638cf32c5345cd3532a5f49384d561554bf97714d5b4b186ba7e196a5853d4d2b434c5a89b5749b9454a40c330426cc923cc486889d5f4578a495b27e52c57a522aa2aa6193f15e2cc6d8951d33242f4a55342923b894936628305591b64ec4a97b176214498a52da2dc6319e0bd50d371450af36c6893719e2f4570b092632832461a8a55436c892e62547315517a254b99c6262584515292a42f45494518a5ec588ab96e2aab69892d4514989292b4274649451c64fc55c9f9769aa5e13d29e57d312c21316545ba9a1926698516a2d2cc8a79435245256313f3145356d0a129a524658c52da34d450d715230caf94f1a62dcb1a522625f4979630d2234a68c96251b)
(br 162
(k 8 29 0x1a46594732a27448ad2262c08b515a344c29c9294508a18b2a5e7097118227a3246089d16a6746d9aa5841c25c4be9926444496155c3249919d18227ca18db36233cb296110aa48b288d8913024c4cb10e36cce9491c2cc860d6505b59950c56a965fcb18952ce55c18665a92196d48b71a636d3505aa6a52cae8d10c75245d87711a2ae6485290a286c085853532c15c71b3a149304cd0d336c6745b9c2ac84f55916e5845696911e2a4608c927e2746d8b49aa1ae36c668a92d232cd31493853b0db0bb4d54d15916e31c6b87b2ce25e658911862649d94b09534c6d8ac89d27e34cb191b3525c4cd05497733654ca509930cb50afa9255c9899d1962dc549652d260a1a1862dc2dc32cc34bc49d4914912f304c91c219e30cad0cb08b3845b95b296ce8599a62ca6386592f16e51cbf8c93545654d0b72c62a4db18327a59c6d8b760529)
(k 9 28 0x13114a24e25eaa9474a4588948ca2aab08ab9b627ab885299d254274b0afa0bd5944aa1a2c2a48de95a0931652f5310fa5842a8da3a89897a2c26daaa2aaac99b0ca948a38aa96e6a85953d13a46cb88a91aa4a8a5a1a27a4a46babe2b213d4bd295f4c2894a9a1524c43683513a1f42285532a1e4869616a41a49ea9260852852a7a354a699212933a6b44f995694a985d11b5556d09793128e3245690a254e10d52fa2ec5789511224c555592da6143c94913a29470922b4832caa8a50712a5313526541b159469ad22dec4a7a12a2949eab21c24685553127e654ac949256c084c4b71c28d826eb28754f4c10b491e2dc609921925682d2b8a7a12a6491b08a2c4c48cb1312d24bd4935aa689e856a9a46d8518a6681f42f46aa6258c9395928e244a196d1c2324c289e94a14a2849d5a4568992c2525990ac91b2aa5b949186384569610ea2f46a8993324a4b526a16249c6989f10a5a49b8939352a4708a1a621ae49d4b1b60bd16e9a93724e1e4d49312d2638549313024fc6b8e12762b4c915326e6684f466aca3546289116a664aa97d28e584c4a3613550ca98cb564565491312b23550d0b71422f4648ad0b330c32458a6211b59ce113d2144d54b08d96e638db2b294835cc719a2ecc89595355d))))
(br 148
(br 106
(k 9 29 0x38431ca50b309f1b618e618bb1628f88dad222c6893a13ec79271ae0ad14e2cc5da8a5c4c690d1a233c619960b313e5d89721a36c933322ba19e5db0229ac482dd270c63c8bb14e10a528c507915a8d85b9966384fb5613e2a93f16210e2be938c314e32cd30792567086588524c47cd10c735d390a70bd94a1749f8ad0874d4a5852d3544c6289a93213e588428c336c31cd74e4b88d115d25c86aca23e46c498d71b625c698da1c2176528d30c7264368c958423610a9c98e24c9586b8d336c5989a9a22c2b890d063a72434988d71b4a30b313a13a42a5e27e46c6542dd451a21f4c70c72941a2b291627ac49310b75fc384a28b11464c4bba5614297827d5d0c744d8f2c22ba2ba959260d144ccb16610a2852704983dae612629d1f4e421cc396e4f451849d395fc4e5890a2942598b10b323e25c538b73125fc2e93d146224588fe2726583f987344b88314d40b71a626a8f90e342618e11629c8b6b120b29e9631394fc989712bac08d70a1137294618d31ae58c9f931434b505a861a1a16a598cb4e4a59691394fc9e84f93a10e958659a213930c999971624c49b9b625c5152f1ae9d8a286b8c31b49581a69da728689cb0a31c1b51b12f4f4a68698c511430d1f1393442ec8512f226939822ba21c9d8709a62ba618ae90a1b4bd88d18a49c1c97f0b75548685d1b65649a94d1275a4bd)
(br 112
(k 9 30 0x1526d92d2bc718ad0b54d4959532ba13e6184d4b533c4bd0d0969b6a68568b529a4eca9856926564ae9471923153f05ea9a2a56320c5b8a329e2344488709e18c9f87d2a626c3695d25615e534c318a38c648f21964bca71390b732cc19a322651ca98e32ba4584e4a921a21a519ae27e126869492a657456842a9a3248f08b16ea285745b9532f4958d146c0cf5751b1ae1746298118627cb49612aa32c869351b61e4a692e2dd2d1625245698511a654be94726a2846289329a21c538448d130c648d72a618c3691b256574459452742aa0b74d5532a4428790a55349f9592925145652b14d5dc33d67186196868a9889a9a196ac8cf28a59c5388727c30ca30a29a22f44b53f2ce4dc2dd2b0bd5344fcc929216a36a5e5d86d8549962ca0fe9a8b50a91ae26c4788544c2dd2b26e56c9f8428a334446844c855353932a1b62d55508516a2a5450b518627c478d121c3682dc65aba2ecb38a916a4e86d8892f426a32d392ba4345e8e31a226c4d4b525a274568893121b4b11672262c46894546cd3)
(br 147
(k 4 11 0x60a5e6545e8c512f434438b726a51c6395d)
(br 109
(k 9 29 0x32456a9e15ec295932a12d29e2a89aab225a5b94b1a61f426a2dc58a4253d810bd5a40b144cad1591625babaa685b8c14ec2be6584b9826b81a5552be66c1697d3024f41fd352ba21c6b8c92a45340faa69670fe5ecaf8cb2fe52cac8a93056501a4d71626093b1a621c6198a07a29a24215e54b120d24f99b16230c2a84b8a9274a399607a568569461ae6289b0fe5293111f2621142c95d0c730c9689319635c599650c3305451551520e30ac44c8534a51c9f82ba8a126e18a389331428a4ba6614926c7f1450c32dc5b137262bd89f89b2bc5654b304564a2a4216e5b4a50a2a42af86096525a5b462946979ae4cc418932a65946086394f44c9785711319c26c871134dc4bc7f0a6a26678d11532664bc9b8b68c735cc506957432d470af2cc15e315131825bcb29532be18a6b8b32dc2bc6b93725e51ca98c515451c609861ae30c5b9372562a4a394615e2dcb10c526a2dc438cf2565753b0608b72be4f41888b356154a10a547c498cb2761326ba8a15e30caa8750c33046888994526a4c83398a26e2dcb113b28cd30b71420d12dcc10c131c328af94a30aa38aea8a0d31e5350af2c430d3756539)
(k 9 23 0x2a4c709598e5b8c52c21ec2b4d319618e4848692d2bc5b432caf35c14a2245695e35c36a761532dcb50a911a54c3d9a216a22c5386d12e58c578d715a588638b50b527c658d130c4d4574852f44eca286186196a26a8990d15f54c31c850b74ec31cc505aaa65352d16d22c51d3f0a935d392565a87916624c5b8692a64fca488b17a1b45489b2c24b4d312e4c9310719132a49f8552b228a3f8d297a226989471860e624c4f87f15a29c2b8e32942dc4c88525c514a389716e4685786526c2a4a298a9782ec26c8f8c331c5b8bd1624c4a50b50e66b8c50c32bc0c52a54524c18c98b1e186a38d305baa64e4a29632963144f5212de65cae8a2abe19c978970bd35c2f4a68cb2e257d4709b34c57a268d84854d05522633c44cbb14a4c431d6d0c7524304d7276a28214c114a344cb0bb58424244c61a9a5a4af14d0bb2957b1214344847512f19615e5b98a2c2694be9712b21b4a59453321c44c8658a7275350a110a24c5e96508a3149d8a91961d446d31574c9)))))
(br 151
(br 112
(k 9 27 0x145354518ad16e50c98a8a54c9b9551462b49f88731e55d350d54ac344851455244ad8d1355343451b04e85295232545292192478a32b23549a8a29228689a94511a4c4959531425244395715aa885098616e5e838ab285bb425c5693322b4a898929a4e49f8b08b7272314a894d17a9a899a9223c61a5a2ee1614fc939512922922653516e2f52d2960ad4d5390db23c4b54d15556450c99a7613a27696a6e15a535312362ee55cb88cca6a2c2a48aa9b624ec69371334eca59792b24c4a6a1a26a6495e1132ec868b71ae1cc2ecc331a2545e8db1462a4970264e30a130c6a8b74d45d89c9a21aa5156d3120bb4e5550e352423c6aa624ec1761b451a722bca490a2b2c684c8529a29685b8e32a415e9a9ae2925e96a14615e15ca394514633c5b857a6225cdb14919d4e4d493f34a5c45c56131225cd115512a294a68d127433d1b0a29b6c689c8b74ac2a45785d10e46c689551532365baf21493448906896d4e4a6ab209d5a4528c515e28c988aaa9229c548e30b714a5d89696215e46cb099e868b088514d4ac2a4a5324cd)
(br 106
(k 8 26 0xc516a176588d11322851310d63443462ad22722d5570f22cd452562dc9384e44993e5d9711325a42d53d12a344a5089966338ac8891224f4bc9690d22646890d30c30c970b394d1324ad3928c50d3b17a2aa49c5d9692722555112716a4e8a693535c2be9c8b72ca4ecb88b3159284938bd26a54531065957274c91b61131764889c82787f254368692e20fea582292e0fe2dd0d176618538db38c1392dd0d2a2514cc849aa64fc538bb35c30cd105ba7a5e8618b749cc1)
(k 9 31 0x2649717a2dcc307d28a6b85e8d22442f49c89d0ca2542f49707a1a45504e986564718ea1fc554248792725144ea622f621a5b8950fe244b10d72144e4a28434992aa17a4a9510eaa697b162898ac84d96924212e528c31951fc46a1a1ae565351214c44e82ee9a93a4c55117b4dc30c9a9c65785e9350d72745893128a38ca910d0aa2649b8892a22144a8571c628c3989d0ea0ae54535135294c904d932162272869ae6285545a571292694ac8aaa420795356d0cb4c48f14913b4849ca1a1626289684849b5344ba8a162292448319521a4234752745c4e315f2925949d90d0a92bc28992146524549710975ec598af2b254c648e34dccd1310d10c916e54a8a29a435390659529a84c5455446852d0875244ca5a6342a8bd2e25a46494d2362dcbe93d2a252c5a5430932fa988a1a6e17a5995e1a92da52c2a97d2d2544428c927a57857a363682cc42a261945e949262ac850cd725a1ec5895917a26a9894948432c4c98621a2dc9094b27a9d89c8bd312264528588af1cc2f4a91924ecad1530d15144d4a91324ec6192e0a51cc2951b2b22c43d89927615c9103889fa1a9a93b10d56444c529892621d4650a52dc2ec570c3284434850c32bc4d52110d2c42c51b10d2f42948d90d054932a288528e968898d70ea2ec9d93114a14a5b8bd4dc1c4ad2d429457830cb5564e30b704515e154c494d3244885690d2c42dc750a56542dd791651629c896864a363d85896a3145342cc952145146d89fa4246842a9214543559334cf)))
(br 141
(k 0 0 0x0)
(br 154
(k 9 30 0x54c5e4a48a915e1965dac252c2a5572b24e44e4a58b7514132ac9792922a4509912ce2a6398af2624b4a59131465a8a68a913e34c4891f25a524cca6e1864ac2b52d262274e30c709da4e28c5886d142ac8772ca24c2d52b14503c8ad18aa29228f8490a516416a595611a65e44a9321272d58911f183584ccaa228a574598d1146186c08a512a35d570a38cf1668985b83c99e24c958a734cb334cb709a24c538692ae61d590c7a3e3f893b5615d564899832ae122459760d32764a92b0fe2eca313b2a657cc194f10e185510cf12a58867a7e28a2ec488a50e633c958ab96614c8686919724e4586114629c5506727ed28498a89861e85183c98e4fca88da29e2ceaf9472ae22ca98515594ac59c719860c32ae8f9530cf51da109f132a8849c9f1fc0cd3f09f28e29c8698724c4ec44ce14cc19e3f8d12c429c3f85328cb50c72766b895a969c9313542ae26469aa25e85c4b5038daf21c565a1146534e11592441c25ab2e2749685493b29ac194b27a51c57d331ae152264ac8d112e28ca393b44c4b4cb0d15e430cc70d52f44b4af13b62432d49262a1813a5b8a527e1c4a18a29962c49e8af2ec6b94714331c9d98119e564c924218e4e4658e121a30c4353b15d54c4355713a52c4dc97035996548930fe0c34b4e328e25aa88ac8c925aa282dd390a90e62c52d139514719534cc38c9d84e4574842bd331261fc488a928e5189b8c72ae988a585793b1c69c89734e5dc4e4a926254cae85ba8a95866429e9c93f44c9598b2be51cae97f13a272a28a69864c4c726e54ca895747c1c2568c30a92dc2b8a321a13931caf26207531d2126e1b444c9d34c18a9c830d391661dc4988734c369611134cca589726235c5e957354db)
(k 8 23 0x534ab9311962bc28a9595526263d390a2a565a8c8aa621a9f886a6e35c9994b13144c5e8ac9432a65349b8d719ea48498b115215a14ac499a19a3c8344b744c44da918a152a28c19322865a847a729689c8b713a5551f12d089a6219a5b96d2952128a274bc9551694b45649912d26270aae25a5a4c52922ae434c91134cc4c4d512d34c8fb12354a994b2c25bc99898ab25e48f93f21a1a6ae8bc9325242dc2bc6690a54c69a42182628608992f2a284e9c226e3124ca5aa6818a608668c11662545189f19651cb74b43993323e484a48c92ba34cbf9452a430444cd725a2c4368851161464889f113186a38588a33345482dc8f19a28ce112d21c3843c94a33c55c730ab959434af4e4db))))))))
(br 113
(br 102
(br 130
(k 9 29 0x1c21925493f15e2cc8d92f09c9522ec599c228c3f87123623c5f84795a2cc9d2462f65286d91b08e1dc2b87f12e27d6d1070775253f0e114a57a6617e2b4750a121c4989c99e19e27cb1026d3336c498b32424bc5292916233c8d11b0a920e9f92f1234c5890989622729194514a33ca492f50c2225894f21a524308e134c31c65a1627210e10e57a5e41cac8770cf28c23cb313f19e26d0d023c9f61d1114315e4cc948a532c152578bb19622464a421ec858918c92742b46590719e1ec8585687090a4e9212722cd4505197e246658af16623c5d90b34c33c624a90cf42c5154311a29442cc92228d88894535648426d530ae42c5f8a3a362bc41d3f05929486a9e538214791210791b60c4be94d4c4c289f81e8bb50d4931a5684da1a1ec28a3254928e24cc68a1ae62946d95d27429a569434e42b45f9390db274710aa1c2234679393225c4245892aa53490859a861422b44985711215a308a717e1dc5895216d2a4a18e22865282a52112f514c918142d1b0708a493e63cad1666995909f0ee0a127c8511b2922e858a9a29a4b84fb1212e5683894d0c22849c98e1a6368568638f66d9960ad1626988f1962ecad88d25e61c0f24f9c21c2638db15d1c24e8a51495c45251b14d09d5248d99288a2e1a62562c5110e2164434892862445c44f9525142bc8894a2865b52f0524b3234448911a64285696542c0f25d8ad162434918af384d11070a191e3c9892f614e27c5f99653423c9d2720d113a32c499365686890d11e1b66595e16331c6d8590c64344486d91a344348cb2723d8658ab93736c5f95314e154ae87912e2464784ea2e164b1898a1a174274c706393a3d86da0e344e10ad1b6858b28708cb11a3452f2561c4c6870992624ae8af24615a50d21121534605110af21a2cd3922628a9490b46cc3)
(br 112
(br 101
(k 8 23 0x5289898529e9681e50d63c868a7174c288ba1627e2982b4a913a434610ad344b888690b58423cb15145652312d624114c310d1d445d3907511a36ca393316230cb897d252ae861a9a1f44b445c214a54a42e8a90852d2a49792b25f429446b1a604294948db2fa2c461a8a14e1f4618a52d624c4f93f4e41b642a9a1424b4a193f22e2c6a4852a725f44e9312ba1a2468a4a9a2aaaa2920a545d0d25a5842164fa5253c294d10a52a4294af12f14c514db0db2c436cad09490b21445c9f0b21b4688a91b62c439052a164985d88d1522c47d04b21a5842b54530c30ca4a9a25e53468a72b288c9392ba234a69170fa30d11)
(k 9 32 0x22217145c7911a46cd28611122746790a3455d19230c344db11b51c2a89593926e4b4b08756142d5231111942d57d09d2365845a9232542d45d129222a682ba6790a594a393f1b62c42ea0e2ca3445aa5e2562ca6894d16a4fc4a91720e528508a515224c698cf16211710a8d9292d44b4c31a2274b883da9a564a994727e272b089f14ea283d8a90ee33c5f94715e868b0a36a29811622369c94f126184c292314a154698af09790a4e52d0a92fc234530a54440889764e48512258c9fa2e4b43d8931522c55d0af1d4214a595d117614a70bb10a3e896850a8a61886861a5e4a85792f2f24b4ac9392465a8a28a716a8386189195e5754d23c0ae2fd110972d44186d0a73246d895152514ab8b129a30d0b0b29b624c152b28b51a29488909ca8a3689485a14e30c6993f12645cc69473126d42a8d11122e8958db1a2858a38854c4112b28ea1261a44e8891a21d57d0db6b41a4b288522e154c92461a25158504f8615751112d2941224455d25e3249516528aa695a2962929789d27e33e9686890730c41cdb22e2729889c8b1a524c45491724634c5d1614345a48392d51c52c8395d29e63c4bd6322e4fc9881252d2625849d12334d890c321a58cde961362634c095928a53cae8b52664dcbc9170d34e5431075344990b55414c2b42524489d0d65297d2562348c90d3440c25959d0525848394315a6049c94f51c508428fa0fa3a863a9a14a8888692a2ca5555d087152254a712f33c33c58d2f2d451c5392614e4ad850a3a5a2aa63856c8893750d5d23636c4a94d42ca3))
(br 100
(k 8 24 0x1071824bc6042664a8a92b254c6db2a45ca492110ab1891a260b0aba4aa4e27aa78d28a91844456d13d16127a889132b25342146124229e8d8a30a492145c8995a216564a696d14c4fd070532a58526225a2a52914325e1d4caa1a09b24e5398e9697122648cb686d2b22baa494d10b46c25e63a621dc23d3f18353c5249f0a323686852a520c6548855945745886d12d21648c8d9a519e45c9791922632aac92a3e8214be92d4bc93855cc13b2435712b218653cb588729257486aca21645c9516529221a60a8610d23ca5086982ca8858635840c124c468db16685845d0b25c1668590a10a5f88f10e5251b0429b6a689484a9828c8b283092d142484ae8db10a5689fa525343e90d33d45)
(k 9 33 0xfa6088a2b49e825cc1194c29890ee56468822a221a22b9232ba065a2e85a9a5243444d8a714d34c19529594344550a712e46d55155093aca34c4fa22484968a30fa3a90712b2bc4a53321a1620a748c75142166ca90708a2b44346517e2bc3887f0d124e52852a162164f858a9a15e2cc608609a25948d0a196d1968b9651a22349689f29a41d4511709b4a44a4aca4641cc7083ab22b49c92a1665c44aa3225a1449c843a4e232b6852a522e2a989f0d145c4b49108bac654cb6a9a1b45354902889117e23c2289f142b2aba34a58849c9530459531444c310a16546c3b95310b4bcce858ab20d12c5710a928c8386993e5842b2618e22145696a0859392a40a88d1a54529a434968830f2094ae8c306a225290ad2c42b4752462bc2a89513929418e61a0e22e4344a8fa1625185283d88312e5896a1292948694d2925e4ae87d11a4284f8a327e45c2c4b55642b4229710f6256388850ea12a535170da14c17493a9218416629cb187121628c91186ae850b4a12f594b11651f51133c2e2bd86586884bccb19e21cab8b345ca918641c2a4a315a25e3895916d234a51173041dc12f2a5651654c4ac96d194c2b1208d0faaa8d10c14bcc2871154298468659523f8a78a50c230c869550aa564bd8d21965b4968610a646c618ad1824bc7501b4c126d110c11122343e86914a4284b4b125214aa68c7a228c89685647327227c549131128c9552464349505951713e1f4beada2cc838c308b98e2143b88719e27cb290711b30c5694a14a288598fe2ec4a4b12b227422e58982235450a51292b4b89610e22cc429891125a48c97925a56461861a22234514c114619e5886193e25a6884f84da2e4454f42cdb))))
(br 87
(br 97
(k 9 25 0xa58b6a2244c528979aa1b6948610e61aa93894a1a33c7092320a4d44e88894b24e24e2752b1953042f4e11a2594a390d0a54c4564d509d29215952c8990d30e25499414524b512f274aca4e654354bb12744c2ec610aa234654c117a4142569392e159274a519514a1f4a58721821e53116b20e2ec4b9110f233c708b29a82649d25e296958a59b63445d8e6091ab2489130994146897909251cb890d1594d49894960429288a322b23848289f0da524c088b2da2f4b287916a61c6789111b43489544444a89432e2464c991b1273849996b19632639855cbb36c384a18cb60444d4d0a69111cca898f25649ca1ac624e36c8396529a304604cb51c2d6b189136e41c6091319650c93a5e22249d314b421c13a93a461fc2848d07927c23cbd0ac93a6884a5232b41429495933c2269192a0753545e86319e5a84a4d512ab4848d2929aa485a8cf12912c890c111a4985d92711e26a4f4a492d2aa18cb52c41343556b19623c8d92f0fe5ecdb1792b216a4494954426aa5852d591962ec978ad50cbb96d08d292988839628284b8ca9aa8ca422a260c4856b2ee344564c7292262aa91328e5345450d05ad2b44ca49430d5584908958b3ad6978a72ee51cab9114d429a9aa5a2ce2fc359772662cc8688730626a6591325e4ad271590f260c4d50526e12c5653d135434889492424b444d7b2626d899867a9649c8292128e5349e9372ae4b4868d112730255d7925e61d29089a5e26aa693d2926045997722250d190369422c42222544c90524555093354244612da24696929094aaa5a9471770c18f2bc8a72564b4b695917a25a43a6a25a2f54d38539)
(br 109
(k 9 24 0x4141fc48d352fe12351c484872624dc4e8972340a52b0c726c27cab8ad2ca5346aa0a11b4149153c53d8d1352469c85449c93718e4cc95a9e3449aa2220a27e4c49e93318e2e24b9471053449ba9e2c5691111394d52d065a422a460a6a4593f2c21aa9c9472ca534918a7aa2654c3888a6616b53d631314b4688995ec2fc1f4cb25a2f41365e98225a8884fa723541823493226a12ebd9620aa4d46a8c226a27d3312d34462491b0e13521cbd8fe1052a5314a48c85513a33c3087d1a23049092d4d49b9570752144b49c95113e55cb486153c24225ccb2ae4684d4c12f41ac5348d14a2f4b495a27a4784e53513551cd5051c988cf26a658bd2a42a4991694b42b44c9364842142a8d10ea608968c11f45a5330c1464304d50d51852903488d28e5493126a544678bb13a4cc688d54140d24e43f92b2624f4678d14a4998d511a27aa8a368982aa2e69aa7271c4d50d27a272d593731e2aa5449e94d5943455702a4990c24fca69872ae9c9791cd132c6274535691511f4c685cd334b44ccbb2964852f09c8b4a3625c828772a24d48b11a2444cd230cb4bc2a4670b11225185088b10e25c3388f44422cad09f1964e8245511314e49688f18441587065aaa5c4be98932a1129a8ad2ca25c43897a9626a958b1a3210a2751112f46c46d0d20a6884884286d2a48889f11a2c4c685499e6544ad870bf53c4e4d123227446d0d264e1)
(br 103
(k 9 25 0x1221052a53112a58c3856924221c4852d0871625184ac8735483888905105294468bd27a19654854a4241c126549211c21b4ad12a262ac8709aa1c2a886584b13658c5292f18e444a592b49c4e44bd2d2421b53529c8983844589710a4f8508b148cac89694a13e9489c9aa2cc226588854845653d1312f4498969392442c450cd543444824e45a46464a893f12a2b4b59632261ac978e161cb512f13549cbb85a93e1b451c851352c4a189b2325c4a488c92f5445498d12f5a416b1c4bc8972865a8a92d2b284d92b23624e6596b4b44885ad2f2b65f4c595912d4ac8d89aa3225a94923161434c489c9aa1d4e11651664a4b197f2ae28cb897d31e51c8d9771274bc1d5354f45949a94b2925649e8a544444d0534497a6a9195b14a5653927e31c8d91910a0a8a56b298131e26c8d9a626c6398f2b64dc8d8395e46a91944c888b314e344b19270d516a564918a54344358d14924452486b0e68cca86392b142654c08932e263ca69472225249f9354f499)
(k 9 31 0x52985146594b59053848394326e46ca48d52b2b4a8e0d125e708b32b250caa8266ac94720a7094327cc28689aa5ec5352b21a9c870ac62729e82527090d51c930d127412b2a43e8711665348d89f1a6499331aa274a7a624644a45e52f2564cc6884153331e60c958992d63448c93e20a4ea261a222c434d52d423219952ce12a25253912e534ab9432c61c20665734e4e127c9f95712650c4e54b17a654b1a5e1c24e94f4d424c98843a6a2ecc109314d53c4c4c084b2f61fcb48659a65448c99535450c988d52b644c632da13126a6aab2908688bb25653c4993313e10a6584f92f25651a5a2861a21769691b29218e4c8a714d4cca79c212abd8c0ae218e53d050c7274ac89787097aa8896ac612e6089ca622cc27270a5614a2ee5e89d25a2cc4f8d52561cc4b92626a52c6892f2c51106a93d4bc384aca922721a26aa6a4ad270b108b32c5d89f32a2cc6396d0a788d0ee4f4ac891414ca97a1aa89844d055442a44a4d5294272528d514953c9909149c272938d313613a9a82baa2524528a913e688548939312ce5b449d355e4c394d31e24cca88d13a2f28694f3843445f8c716627c9595917a12f4e56b236594a694f2260969093d13a43831c5d9c24f4355271392fc3849b1960c6a7a66256344385492665944f9311663544c49397a5342f54f2e22569ea220b106890e979c21623c93d2422549a895aca44c4fa5a15113149c9c8689c26a9132e2254384ca93d0d549cab907286484b889f4d426a70913196978c7aca26c4bd2d2d453c2b2b99510f24cc8d85b3262ecc696d1272642e631a726a89ca2621c968a930523))))
(br 105
(br 112
(k 9 28 0x2864a44acd52b61ccbb8990d6b388f15304fa8e5fc4cace644bf0d50874e465a321268392709346c1a227c5097a2343c89b2662645389d0992b51116b043a6a32cada7250c839112324344e8959221cc939315643549c89f25431c5e85e922a685f94713131d0509ca6a898b19110ae08751c8b12908b21d5b0d620e898a3aee46c82b061161aa2597651c47919316264c789d12a4591115321cbb8a38b62526593726241489858a3649c998a6a562ec6309f22218ea184f9aa13e4c8ad0ae2528390524e3d8a495102a4bf5242a42d99644421cbd0bb5353909309ca6a4c99d3564445e98e28e4449d0a498e2f45f96a2264d45a90713a53443b1e286534638a88b15250d0bf2262c52d48c5ac4ccc72b213e5d8588ee1fc4a8bd0452fcb193709d35417a6a96a4442a4870d52b22648285e97e05b2fca90d514e3382fc992c4354b515a32d3918f10e514659111361f45094313a43449a368b84f87b11a2646a95115a25a5f8ae96a196a286b29a10a2fc17545132548688a721c45c329272fe2b46a96229a28a2d4bf1323451b12a17e2c46888713e264ae98911e28cbf8acac246d0542c5349a90d0aa46c368499490a328483aba135265450519529684ca2e10a5f8538a335425a5495a262a88a18a2a524b44a49ba722268391b0d525a9185092d42cb50bf444cf)
(k 9 27 0x1662a4a38cb11e2ec4584845fa2e4f4478a30d522cbd13a1e433c45d0508b2fc2490b149136a286d25a19e908679525885e856911414c708b14c2746388f117152678c21aa2842cd11058a428289d29c3548290b0f22842fc5e9521aa5d8488fe0bd42c8f10531d4f09f1aa31c468a70d61f4518548e251451cac89d15d48c5f9622223c95109b28496a661692f5290d50bd45c3e84896242c9087915a28cb89292d421a5386a97e2a4639824d448c9b2b2514aa92d0ee2fc99a720f650d110d129c4459304d99e518a3923145264a1ab627a4a49695b1462c43590d28a2345f982286bf85aac21232fc539aa0444a710e488bf45c688c74ac5249095128a4b4298a114629c67a6a1aa5d82a45e922136639962b233c2f4d50fa32d0b14306890e8891e1232f45492126a35468a0e9382649997a24e26a26a45a8e6a82646385e99e9c90d2621849e85e9422fc5d8ad29e20e5a86a93a11e9086a91634460a4620a26a4cc4d8d12d6a3ae62ba2fc5a8bb29e2c4508c111613e6a8d114732c99a524b513))
(br 99
(br 112
(br 150
(k 8 29 0x43adab29872c61145ea5e1923a865051a5e529131262aaae94f26622c61861a460565a852b0a2c2a2823c5aa5e25ed09336c430c9c9b609790a274a35342a4ae94f24622cbf05d0bd25659cb51265744388b22636c344a329a16a29ab292b1f41ed4f0b529e51c6d8750d2604ae8834cc514c346c2c621d2f0a69a829ca113a29497898a6614e68847986888918c59450da858688f620ca4891ab60faae8b58ea2842949d12653ca688b22613e22cb894917e464a292f0f26d8b58bf97309f62d2f4cccb0888c94bc3296b116574a793328a32c62cb198124e15c6493131253ca288f116684a529a46c30cb2a164e41cc978aa90e17cd088b29e25e61852a8ac184392f22224c22ccf24630d351492d543)
(k 9 33 0x5944a4b28b5a6236ccb10e20a3d842b2a252c286512a46cbe84bd0d12a08db3a5856524e54842922132a79352661846889d0c910e23c8d94b1429790b2ca33cb892b264939190a94a4a995919d5f49aa922e6585b112924c61807b296a48ce5c43c95924e4d4992524c4959b11765389789984793229c4a4892a4a38830499523b829c448612943497d0cab486d04bd632a47b24e22c14e3d88f10622c49885a365f49d0a7344294a107b29e5d8b4812d2f22eb094b1164f88687b13a42c9132d4507b10d0d14bc8524ec4828e548990fa48c85996106b289329230c45a9a2c2534ac8c91324d4a394b12a33ca988713530c858ac9266049188ba322468da86266194858a722e614214492f44d49496a1522942753516a28ac08c912616a8c8949862f4918db41c888a28b9865a6a43445ca392726a1f56510750c989521050ee4d44a9526485394228a2a553082a9248827d296244d446c9312a5a86d843a0a5d846cb509d284c304c90a4d4b08950aa1d44589314e2625a97e0ea25423d0544409f32ca909946c4585518621c4988d92a20a88a9a2ca2d4aa93113e2843a8551162448c9352864444a85aa0e5eaba2524cc978a10ce6644a8550ea169524ac93714a2843ca0a2bac08d114d4d424c910cb264459192225181732d4992845d8691520992d4528a92142fc6190e0ce1882fc675241e48f0508a50ba19c269bb2323c8451071265aca192b08a6945db0ed382d4a10ec36c49d7934a6582148b2f42a45da9a1594bc184db19e4c45cc679d748c5554915345c23c54c9914d24c5da0a1329ba7e0795e47b0508f22141983ca5e22c688bd1225343d94609127c6791929a1ec438690c21b4618574518f22449908b2941883d17e30e5ea2220a2ca0ae29a9792326451cd3a2e132a29520c2c28d108b22e4ccbd0a130c574b546d39))
(br 97
(k 9 32 0x4d43c97330241c98885a5e136304512d207926d392421323489d0e227c931212b42de60a9a1824e4911b60599824349390713e12a538d115a534992362e8568461264a43104a9324a40e26090b26244c932d2574c08d116c224568568931824a9653245d8568910ca2d44d09d11b2b44d5730e22ec9c97b2ba345051070aa23c46d3929424641ca1849cc14e4750c15141d460b0e22c3044d53901a29c8388592a1166d9320c1272a288f20e36c919711455544d93d0aa4342b52117414e5b49963c5251b12b1292b48db0213642c4a89ca6aa6825297982534515490c15a45947520e574c09921454e4b683ca1682814eb9a6a11e8293a15a4884e45a8f246cb48838aa2b4a528422449c49d490e62ec8c9394d42ba6d90b17b49d290db60c4a54503c8ea216c18ba14a274568a225eb8885a3624e3068592920e654a689393a20e5d83c8732948d992226294cf11b4c52d12f26258c245590b54a445d1912d49c4bd0b26a2622724895a1364b54d0b51841ec9792d0e62b52109a8da2d455093a72534bd9310508ea2425a84492a9189a9b626a31894a161548c842c391b6b483382a8ba539820b514a9c9271226ac8d9290ac96ac090b2c64c8aca0a5e8a189a99559c4d4db29a4a44a5552925dca58aa834acab493d15d5644f89912f0955653904ea4e528a695926a15a438db17a2643094b6041953116341511)
(k 9 27 0x36cb29528b90d26e4e44e88b2b22ec8c8b316a2842154325a086932979372324b4c90cf2725382295a19e6882a48c9b6998b6a0e13a26622e859528285389692f324aa8db09b44448850850a869c8a293a13a9084852f1965ec48d3932a4450502952f2f426c4e5174142f54d1054a44e8678ad1b64e4a197151436c5ea420853024d9213245185ea5a5482a4bd0bd214a28aa94eae826c82959106534cf25a4446d95d5e413ea296922248c9c93f23650c96a661365542a8db2f251494864a221d499982196252978bf0f22b4b54c420a548b59392422d4a296516524496852a36988c498241c51c991893242952314550c2a4a32fe2aa888a190e286a9a9e0bb09319e4c8b35145384c8c242c14e21c5d9315147711665499855192344968ad16a2722d4a117a28c88a6a04d8c92f49c90d2da608ad143574b0879045a2ea28a2897939304b0aca0d14bd2d07b32c324a514608b4e4a293214a838969672663444c8910f25942455d08b17659c8725652d1110712a4e88888ba8e192978cb20e9a85e91116a3044bc9912f21c488cb42c28a4c8752b24844b4b1945574858b192d3442f5351222b25a8688a32942c656a2e0f226d1133d2709307122c5289d15a1964f8910a2a52654988c126a54ca90608a94a44a89113a574a6af24cc27c4d8bd4bc36c91887034a9e6084fa5e5948d99218207311646c931822365e9231122caae89a8ea2b4bd89f0a51c44e9b64c8648bd2a62fc6589112f294608a313a22d1912d49c10a26a499271424c84ca0e17a5183994a2b4cf12d0ad20e264c92b246c609a210a4e426cdb12f2a621c4f8a106d932b284fa662365e8d12a40f254a461964e88391b0d2584a692f14a2b4cf4142f44bd1b2d513)))
(br 96
(br 97
(k 9 29 0x1365d889a7252426d271a22b288891ad646cb18b7a8a35424c22c1ed37169134325512922642c9550c626a134750c926c1e5430d51929394219446845ca12162344c8631124e88d8d52428683e8278f21aa3a92918f5ec5143121a59845c6d9425d89a8654441c48c89b166224a490b11a2c4950db26a544cb1a24b83487d0f655c4d8650e2164318951065946888913232c7f0d50931d45896a15509e94b5552948cb48919424443289513d2962349498d242242ca9612f62f624d492aeac9191591554455104595355513097a4686893a5a2b2b8888ac625e254b68992521d48c9390ca4b4db09396a858c90bb12a25c649291431d4a89192224b49c865216a69174a4714e4d89a332a5dcb896b23654cbc9632963246d90b2da634a894d1274b46890d5944e48b92f1555a4a58bb12e36c9095112742c5548d0ad44464a6208b2f4284db0fe4642969ea161b4284991a21b6498ab9662a22f511165252868bb3542c49487d1121fc5d9512322649c88b0ca112b88590db1b42ae9c9662d42c49504aaca6488b8db1762ccd511743468a8a4789c90d16b48ca88319aa1668c8278b342c9689787b22e23c4a895a1a9384a97612a49cb591b2560dc4e87b12b2ec9888313519d110b30bb4447f13932c0ce26a21c958fa9389ab3e2aa2224d56d2324a4b296b272a589396262c26c3fab226a9e9a907f654554b487a0ca4a89e9390bb13ca392319652c3690b16c095565556341fc6aa1a08f19caa8bb4b41d454535136355312f44a446d0b2224b89e935272154d483ab2a434b489ca224b448945344a7)
(k 9 27 0x2f66d92325e5645d83c9495549b1651d4428b31aa22e2c4a492121a53845c554a42448ba663240b49964d96514322d0b29a4cc5346591b2ae4e4598bb2666d8772a2355450d52d445cbf26a22e2cc8885e8b32165885d09723411145c969452c4bb10b04f11e8b99208d23ca30b12724c8519aa11742c689532325449c85d8aa8fe444b68992a251422ea299228a8593629296848a1a1422cd8329c2228597e4d419253c2ecd52aa2f4b495125aab84d55748c4d57911725a888a38bd34661c55d4f1522643395b24626d3902ed172f45551102a94745cd550c5e8eecf8d51222741f8ad11a26c5897642c5095b13219c35a5e25a22e444469551433558b1176dc1a4b12b64ac29d0b1062647d0bd15a56c919472161ac4d8532224b44186711a0fcd102925eab209545cb1029324bb15a51c4c86b21613c8f17a45cb0895286539552b64ac688530d620c3388d12e26445cc91aa2565988f58c28e2850b1922fcbc9430d148c48d1152c14e4d4bd1aa1e45d92f09ea9e908b32561aa554d12f25190e9389089191121d0712304d8b113206a54c7d26a9487511a25422cbf0bf11e655230ad14cdb0db4bc25a979354cc4d4d109924421cd516a28d13))
(br 90
(br 112
(k 9 30 0x1424a8bc82788a2749f13928c4b89c97e2724985095a0ee5d9434d424ca921626e8b85e5353444dc13e9a949544838cf11e6044d09b9a21328b9591266044b98f28e58c8590a0ee8c88b87912663cb189d216604a9b1a355374e45692f27e1cc3b87f02a46c4d93111e294538bb2844bca490a1491dccc8a3a725f89d099292b189f856a6a354458c35e43549aa3215a30c95a1626a41c5f84f9aa525290a59522566a8990954e48392619e096428a73454512f24624ca989caa24d4c790b1526048c91b2f413e6a848d3945c8c84fa52136a386a91e63c1dcd10d160426861a0e2c60f65897a13a284a313142c2469ca921420e4ad1950ee46498a3626a2842c4bd26226ca59430d646451ca3041a52859611395244ac5fa3617e33cc311917a8b90712c0b26a92b1522c6838970bd50c5257910726a4f89d22e26a9c926ae8678bb16323c5293713a26c4f85e94e54c05305d4bd892f48c8429a225eb08bb0caa926789d28c24cad097a169f8479864ac4bd3512f4e52d)
(k 9 29 0x9391b2c62545946242840845892d4c48f2a44bc491224644497a2549b1a22baaca16136598479212ec32c9910b2fc9a845d312525284893927c49c5fa8a2b48389722619617a2c4508951a22cc4ba4e2c22362cc459320d11165648693529651c97a8a62429c45a72658b10cb1169694a25e24e8b8f627225a4dd2f15742c32c9912646ca309f0a532c51a0e07d1ec41c932f60ec9f81cd2f32c58d4b1222fc4bc9ba561468d865a4625d131352b4cf024d351424f822c9f9994d4c39792366793d2622ccaa8a3a860bb2629a8b32869789aa1a28a25245a4e22649d2309f2ae1fc86aba2725149113d1274d4b88930d14bc98aa212627c4c9392f449c1328c9393322cc5691b171122654be96b50c27d2f1294c4286529191f5452ba6245ea2e1664d4a78bf14624c6587d2e21b45e8d10594c4aea1608f2f4ab8bf24e909aa1264bc22e4f89691e2164187b0da1d4a48b11712ca8d89528423cbf03aa5256851422d29362674c49790d54e4358bb0e61ec589422cc3a85325e5248c8954d42945888b9aa4487f12b1292b21165f9191aa4bc3087945c4e8671494349b83993e21a8986a86749c126a296326e27c938bf2cc9912126a17e9492e09533c4786a93e8389182944782643d48c9591b45c4d4908ae14a94852a1a26a2386712324c1c49722c298868fe26a97867a0e2248599622e12f4e48f2424b432c23d3920e15c9092d0fe3897110725e46d291291629a8938cb2fc5449ca3214246467a1620e4f8484a10a11669c9aa0e244c908951aa41c890951352164e46597e17e9787310b15c8384e5592c419c9f12744c992f4c3))
(br 97
(k 8 22 0xe12923126d9652724349192f1a222e36c20a838950e136ca11174341e5651a2478478be2725148714508f4156111b192388828fe0c91194848f0a629441d5127c27425c4a49f2857308f0db284ad0a11b62d8d509f11e15a6894d09d3845355109d4d423cdb09c91e354688b115c2745653924e458ac8db41c254a88c225e4f4a88db25627c6d0d122e294aa92909d49c9714346c27247a6288823c8d89c93e1648c92218441d3514a29cbd12322630653981252514708458950c949c49d452d64789395328a44470b1e1b6444898ae1b648c888e127c29c4392320e8d9311352952d)
(br 109
(k 8 28 0x41c48d2d0bd4dc9f9532ae20e9c8bf2e24144b92b44c44c4795a25ab589ba624cc518a69232d653cc48bf46c11341c4f93711e2b4988a32a4998974a441c8da3217a97855ca512e8b825c42a3643448a2e5ccb09375144a585232252968b2a26544ac95314948c4ad0514517911721d1b4e407b15aa2a2e4e4a51174cc45d551394d425ca30999464f84ba9a12d46c828fa70848c2464791b2149b91726611e8293517e11a5685451b25ce123241d11)
(k 9 31 0x20a3545152907d0898f641d0506654c259291aa0ae10d5dca2992234ca85d55caa93909d4d4b58d515a70870a521452aa414e10e14d45690e14521c4b16b2929b89f93541cd10c62fc9884f84284d44d44b27ccb1463164385d0872f4569c213a2f4d52365384cc32cd506b1dcad9532ae196838a327c5f86110e13e95864a6220a4a8b317a44ca54bc38415d3557426a564d086321aa995b09d354838bf14a26c89853a521c299a4e1462f54f0a522c34413a53896955344a689ca0a22ca795d17e25ce109d13e4d8294a893e2f48d9275dc17e4f9224c51103e86a8689964f86115a4bd132d64cc5386309f2665284c4d524429d11077266bb88997e14e26c47a4e1924f45492126a44c2cd390939a2978ad20a46c870969112b22b54920a1e4d088899246c29ccb1494d45287d10635421c6d08715a32c2b9111aa2944797e1a232c9390d17a2146a91b2ee1b463031a4e4fc3ba6670a4604c569049324a9302464e11622549a85d0e25345689ea22244414bd11127a604a693521c1c24f94a2220f62b4bd1c24bc49c588f21652f44a90546c17e8d8ad21c1e4d14e40794e452a4e2ba24482889232709aa2720cb554ae9c225e5e9810e141464ab20631d122c9a94d14e6589718759414a429aa24432c2c48b1534bc998ee2ae438659591ec2c2708d514e0c64b87092226c4389991e63c9d0c90c39c265a920c90d53843245d272244cb6641969798f2ee464a986aaca196355292b25849b93529a1c299a7e1c227ca10528a92fc658b314229c9e89516233ea189b46c1749e8b11362cc478a11a2568a488b0cb274cc93f02b9c28d82e85f94a3d85290e17e48842aca2c49c95915a15a2a5351573550551421c4f9552a60f29789513a46c9a8d548517)))))))))
(br 105
(br 102
(k 9 29 0x1452746593711e514a188888f2b4a71622bcaa8256829763e88882b8f25a89527c444c30ba1ec918286a2a564ccca888b0a1394ac8896a13aaa84e945414555290c248cb7073091444a3905112234949490912ba6588891e2bc61894b1248c2e87b1642742b94620a574478cb1b42dc1262565ba8a53853ac220aae85b8fa1843d8568a296e478a4aaa14e2dc9509528c2dc918ad2d4a90b710e0dc4e94d0a9184468770f61f42d52326e444859051868d848cad2d26a463c9b8850cf46c46c8715e16e4fa72286ac85f8ae16e1942d99620a1052dccb2740d28db120bf574c0882a722d421553444292a289d0fa32c9ba3210a4e43a89c95a1ac8d86d3126b4ca9114a42a427c9d1371dc4aaaa8b85d9493525e4b49b10d22245f8b70b7254588bca362a4618549496240cb4154558446d530a495291854a5a15294a1a2462bc9b86129a4fc5b882a664a45a87b2b212c619192228382345328a16e8d94730e4a49b9671051844648f11f26e2b51113b11e4a4918a2a721128295514626e889860fa444870af352a785152b16e555171173128685691116e839b62521d42e9b50752b44a4b503aab6ca98730a13b574b78aeac254c0b756d29594a391725a9c8252adaba5b4568790851251112d0b72d51b0aa90a4e82dc8513a46c45094ab6524888b2b2a50c650cb2aa42c9991f2264443c98522e22ea48fe10a525710b50f450c8391b31a4e4c48db1862c4b495905a5f4568164b51d448a3210a8685b8565394ec8692d0da2444488d25212223445cb132c2150715a0f21c96151446c29c5ba765844688713a2248592325410aa28ad414d1)
(br 156
(br 90
(k 8 24 0x12927c5b9aa2b41f8530f626c838d715228a5f9490bf2f42b22baba1274d4be89b2c24fc95a2613644cd109325422ca98931535643d91722226c5f98e1aa35c9594613f4a4af9532565dc4a93b22e8d859c398459aa17e948bb4d4ad8588af2ce6889aada23c8d92312924623249aba27e41c68a2615360cbf92755446c2dc8991626c3d98e1a24d511129079354a305da6aa4af211311459d294b411e5388ca2214945c2fc53a322aa9492d18e23c5642fd2956d530b3aa64a4d709fa528382dcbf28635c2bca499b41c5da4617325a9a8bd20e4fc5da260952841ac9915e1066a84d0d52f4a483590a18e2f80cf0ad6b59c7706b2fc5750715d2b257cbe8bf2a2524ad9814443547d12944c54d2311126a96a562865145152b26c5245dd5322e22e5f94f2264451b21c142ac8aca522b2d685129244c5e8af23e4b457496a8e17abe8a28ba2d6aa85b94713e33c4c917262524ac87944537)
(br 72
(k 9 22 0x13b24647cad95313b5148c92b0c719e8988993b46c46c355671542fc638af1326d86a8d71942bc554d1091aba9a89313e524548db0db26a44d332ca0328f82fc650e623c6a97d2b6a283069aa8a31cb38853128c86d88515a888575651aa61488a36bc854c9398e1a242a5a414264588950c25641cc6397a17a6a8db09f14c478a113329e36c3548b2ec5686a95e15a2bc5d8b11ae2aa354bd30d4d11719e2b29d85888fa7622ea195b126444959aa51c6ed230bf23c62c959b624e45c5796119e35d050b117e2f4a68c320e36c9187319e61c8b94754c4ac5b4a4a6a554ae95323248c355611b6c788f9072d630ca18b594e48c998d728e2d6938d55e43549f893a6a89847a5a2d863a6a14c459aa2142c54516722254cbf1275541cc7b095acea6858a5a16241c51a4628a50c63b062ec44453d1746c46c8f05f916ad88d9110bf22c8395b2b2a385191b132444db1230a92f51311b18e154328d52228290e1af35a28a36d672aa5646b91145c2e92d22653537)
(br 84
(k 9 20 0x3446512a2ce0f29486509548c4ad1f342246bc8b7a862a6a38a2a669a841cdb1a224c3e89914e2ce534a394625485173043a8ab395545c2148ba6e04d487264948cb15a25a8d9791454dd6716e56ca6aca1612dca2a762522ca8b842b4225a36d531455e41b6428bd57417e4290e2364a4a9ace10a22ea29262362ca9d8af2f647caa92a2ee21ca991717aa39532ca1dcb78cf2146391b28e10a36c8db0a50c58b1222e4a57d0999b6a68638d128c36c575552fa46cc38b117e2552308f8bea66328cf14657445c7313331cb588728633a968aea469ab062761b64292312a17a36d5528e31c3449988b1329a89d93e2c4264cf0d14dd1301996e11e6586d98e28c1a4479260ee32c498ce063aeeae8c22344f8438bc99624ca717910e1f45188d2c411e41cc713e28c538b115aa98c6b0a2365f85191b22667845c7724656c54d272864cc286a2a7632c5248f13b44c5b0a78a714d4cc852865f44798d2bd05)
(k 9 31 0x13b2549b887196689130ea12a0b6688538ee32c26aba26c2a82a95e5b8db26e45c4f87d11635cad85509197922eae9370e64a96d0b755423d4f28a1462ba4a92b354154cb0db6145644ac951475149d88711653828cd563441d671361aa254af28423cbc86a93232c3489b26e444438a9aaa2bc2a84d0ba5f853868986468515793760aa45cd507715e4392314710e9484ca2636c1ccc30a3877514d10d146c515370d52b65549192930aa6833d2b09332c564b70732fc898949b610e248d122cb108b1aa2fc8987b26e1aa32c5f8a70f64f8af1361942c8d11b646c888a291e234bb0d508898e27cb72ce0a7354af0d522c2645b8af27646c4985b8d635c4da2e09915e4a97e0a7284cb1230b74ed130594b7264c495d0534ec9192d2264a4d1155142584968cf12651c4a94d28aa4833c949852844988b17e6d829c991a4344a28db19e4685f9131424cc6895a022a2e5087f292464578458a63446b88f13629c498bf10e354349764285e4bf2b650c8988f0621143e8cb29a33c5b83c93e30ccc8bb0c7a2e58826cb122c4ac5791a15445d35092614a484795a36d0509b1650d244c9f0ad36c27caf0ba28c6a8951265e82f49b8d711e33ca315e0af2f5670bf45c618a709534459c5791a0f42a8bb13611e5686889b14e23c56a5a27616e5e89927e2ec56a2617a28c9487323623c538d513243831c4993b0ca4fccc99d2fa534951361ccc294911e0ee9583d0aa828568429a2414988c3266264db0954d461))))
(br 150
(k 9 28 0xa326a60c358870ad584ad8693522862c28996e2aad18549b61552dc5a8d71b6a79450b715a4ed1914352436ca2ad210a28e5486928a21c214a14a459c26aa696931289afe1465385d89a9b62d4429690534a45393b4cc27ec19233445150b16904ca6a4645694717a3454326230ac48a1a4631286853a9242c949622564d44e93727e31c6055328e59c60cb3a465244d48c8690c223c215652ee252a986d88a21c4cd450ad59c5889489f2e22f4c313526491856a92a688c94931215a948569b61b45509926e1169a89aa3254ca39672923a8a38db61444cb394924e28cb5216b58bf0535454d4b38a72c24344352315e23c63889889ad6948948d611e1625b8ba2ce4ec2d9472fc292a292311e31cb092913a4983a8638a713e4a44789d5aca3a162664aca794326a13a9d84c89348c15d1309d2c44ed0d28ccb10b18e2625494f0438b142cb094f15a30d450cf2666d8b714728a24c5b93115250ca78b11316456507d132a686d86baa69d8a29a218e17e8598f48c4ed1308516e26c488a28a497a464c88ad276344b513b44ca6b0a4ac594a2a1a8d8688a106db322849d1762ce4289aa526242856917a17a36c910429a2c289489b55413a6d8d226a344bf0ad13a99808359d191322842990e26c4644c97e17e4c450a562f4c48d72d511)
(br 162
(br 84
(k 8 26 0xcb1b619e8f94f2ca57cb198326e32260d33129162a684c8a497e5685ba4e26698883a8e28ead86589942c4a4939494ec1748589945c5248706d85d11426c531625344ca360bf4a4a49832e24c4b5049a9213a8396924e4ec9506596b19e654988ad2929a865a2ea188f9532162ec9d92722e23e23d1b11f0cf5a567117554c8865a86196588b58b113e32aa196e11f22d4d09329232d3112b262196a1899a9a4d57111b2164ec939432a624e67931136bc865867a3e24c1ad172aa23c17543143136bc856ccb20e939710ad4c59941408b5345a56b414a495323620acc88d97e196b3a1a10d2fca694721646c4cca390b59d61)
(k 9 31 0x14305ccd52855931e959191ae2fcbc8c092b47c2d63450749c354bb0bf2b45948c91f24ec182d559584565490a1a2e65a6a02396e1aa538ad24e32c6b8772c29a9491552fc478d14ec4ec464cb51c52431c43ab219150c688d723e23c2e9a12922445694720e5a90a16508c90e5a88bb1e9a93f26e5e493895a3e664b48a1a92214a388f2b632d6704c97e50c3c8b70b723e4ecd118626c5d93516212256856ac6122a485b8ad32c345794145842642856b3550b061a6a26c5893736c3544a8c31b631c5b8a10852b54d09326e4fc9585d13235c6a88d12a45c438791962dc6386b9622d450a360b7284a98b49b659c498c317e4d48294d162868a48794c41762dca112610a0a11e427cbf14e2b4d523e5242b46d22e5a85b9b61b68d8429a22352906197710527c264d72a63542884c91e1a4b707714727c6883b9ae5886388528427c414658d52324a4359530d2284b720e344468b529c2dc3d8c30f4236a490e0f220e29d5910e59c588c714246c688b52921cc9508f96e16e509b616e24e5883d0fe29c8295a08b0b713e46d175744a88f073434638851b6498858a72b653c9b91923e50c28832d052244d88311e28436853ace524488ad0b746c2dc23c79354688b10828ee6b8872ec9d))
(br 174
(k 9 29 0x1532622f44592b53411499036a6a65995093664b495523658424c918b110a4ecb492a14e4786da92624c286d85f91a2f4a68b7020a92ca8a6aca1b48d8b14a4a90348e629a2dca391707246ca18952144c95a10a8889b8ea1548c8548b71a224c4a5611861dc5cc8392726e30c5b98e2544c8959134d44f91716750c5250b27636a5e8838bd292aa84caa218e23d5905691346cbe9352b29886385fa564cc285352761530d6958e632a91847aa22b29886389f12b56456c95ace13e368bd14234456a521a227c5e94610e59d1b4445896a0b3a526bc1e93b0fa0f2bc83ca861dc5659d312554184990fe1225e853a2e256b889aaa25a8299125341e4952621a4b49aa09331d05082827c99a0a02d4cd6b1262d25e4a488f1ae4588d36a4c54d30a4dc22d2912929c8b8b5aaa654255612a4228550ea3446aa1a13b4a4aa96120e2248592328e45c6d8d11522544c95128613227635436c4f8ee5b9170db2a44ada90fe21c2a4d71a26642a50718e0d72645d8a92f24985d95a16e284568d14a535236236a48aaa1a2c246c3551709da9a8694961420e498c712a4c4b513b1861469a91709b5cc4d52b18e49c838d541441c568b52c249c3b96731e46c4291328e42d1909909f354a19310d646c8394d0359312dc8b11e35c538589461131aa5b98e07b1a4851554344d423c939171e46386114e5450518552421a5fd7922e5dc46882ad2664a490b3124a48391b15a584c295226a26a5ba326582dc5a9462a2828828e64c45085ba2e0f40f4309b620a2dc690b7214568348a715a26c689913062dc5a9512624a48c88726a56cbb0190532323cab22b227cd54449d)
(k 9 32 0xe649c265591ae285353262c45d91730a12b5446da926343493a2924a88f18e46c274a68b722e1141a9bd24e1d4ac98526a1750d0888cb1624356938a6d42c8c726e5c4ac91b2da534aa9354c42a24d44d49531a6146891714d08a1a44687512a45c53849146564c69274346393a2c4792ca6049486390d16b4a4b6894a9a46cca88694d2ce51d431b629a54cb688b32a196a492b544688ad30a14e83895a222648509f13549cd509a92b0aca6a83888a6e13eda93f30a2244acd509f5541cc952da6345850d28621a2b531274c991b2ca60494b3217a0992224ea6a26a6588f18e434545431353545251b1355348b92209f1769a89a8e64fc9b8c711e4c4b2854b1a50c8d865a1a254434548bd38a2c45f95931a5954904ac99112a88c711e1cc3548892323e4cc638bd5bc3549517d5244d44c90b2f2b291b1354348b8d124415a82b262a242888ada2a24d58509aaa22643c88522245d81252368551112562aa5e895226564a191b2da5a919))))))
(br 109
(br 102
(k 9 29 0x575292da48c8f87506912a28cb898a2ba8c8b2a621293152d1535245950d19618a6542e9620b232c4a8b1146525550cb2a42ecc39792aa48c8f96b26e604658c5414978aa8b10c20fa2dd111312942959507d1141f46903d2b48c8aa91125432c8cac20fe27c5898a2524352f0b725e1265d89b0fea285b92e0638c2658b108a2b48d88d20a8987f32c3e955146324499610ea2244888d12a11f2dd110c7214274c50c516e224bb10503d514ad21a16e978658a693e898888b74dc1dcbba3629a6618a4dc5b97b2a69c846c7311b1392bd2b21a6240ee86a5e3123e85daae60c2bc932aa53c58c8f14f11a918508450fe5744a87d12e26c4149d1374c4638b72324a4b68c544427411a829554cca398323216ea283d87331c1182b8c64e4c784da462224986385b0e647899a1665a2e15d4a4978a120a5245491141c23c659450c60f24b45d8626243a87b2aa292b285914541427d391390d64649695e14926c579190ca888a289d41c1643d09ca0e4a8448950ea20a4e85525a5682c4490b22d2255652da15aa285507a4b43c88a09532a0fe9c91918a45c948f23aaa29051122b45892d2dc5c4c385525225423d631b44e42724b54d32c2dd611391d44a84ea0a25ac48518bb4442547b1452b4226b088915a59c438c725663c32d0712a1cc4dc9746c2b4658b118f2dd63574174828c523e4dc579450cb15eb0864a362441a8951614ad0d30c4a44b421c4b98d292215292b4c0894afa574469ad0a55943a8a292a28ac2894aaa5c427559129112b089b9bd1452a6c38a9a7e2b44fd5d17d46c2c52d4e414a968851742743f97125e694ac9492364fcca9132326158911b0aaa52429651955150d095095595110b48ad51454879414d1)
(br 99
(k 9 32 0x2aa19661cd695528e1a4b087a6143690710a5b8692ee42c3388f0f6554b096526616526abf9962f441d4907d6245951b0bd1855d0aaa661852f042aaa2e865a0a2921a50d0cb26441c9109489992f32c59d2b26e2668f9521dcb08831334342653509f11e5084c8850c245c419532dc214c5052a5e1424cc31a3627c4e92226624c5289f0e654ca691f0a62dcbb0cf12683a8a0bb0e645c418b71962640ba9489947c859615144d5132462bc5e8a322c4a4514a93129888b9351762dc64a321954ac659052ce41c648994441425241851110635c8994b12e4bc9d0a693a8f9653022bc5e98602531446c991864cc5d863c52985284518590c21944889317e2662945f8a3196628bb0c347c888f20ce0f5491a52bc26ec3830a362bcbd091091314348991262fc24d4513e1425b8af2542ec284bd0c22945783d16e9f8244a318a174be96d26a19c9f86108a21c8389f19626a5e9451322fc6d0a11762482dc8b22e4bc3d84535a5244885d97e22e5283497a0c25786295d4cc28a50a0a4282651b1052fe5544fa662a621c1554cd7310e3d86317f0c239b326f40d249b0e2665d8a78d720c18499a260ec4ccbd06111b45d3f2461325188f9310d62849599e54a720a915e126a79322ec25247c20d4f0ee164b49890aa194479452722a64c9315341e48b10a26ca389c87b26647d232dc85842c3eaba5cc8f899a6a252a7899a8e44c1524ea4629e2164cb124e44599625217e1ec9894922c48822ca4aa66289b8bf42c53d450a513c578b29520fa2845d177216998858cf1422dc2dcc52642844c9371529ca3634a10a314359474cc1f44d8bf2a41cc8f16f4dcdb8a3a7262cc38cf0a32ed2f02b89353c9184f0bd5742f4bb135132998b70a10a12ec790cb26a4ea2217613a5b89907926c20d4516146c2dd1105194246c478aa4642746530d2d)
(br 131
(k 0 0 0x0)
(br 87
(k 8 27 0x2225643c86d12f4d43989a92b2d623c48d11136266ca98515113282899a9e10d196a8a3e2a268821a82995544c49575dc9f92325e4acb196b29253d4d2da6151b2744458d14d18655c4791111698858d4f26694853ca493713230d4d20a554869116048c84ac99a3624c8f91930e53c5f84594a2f45353b11e122534c31654bc525231655842f6b0aaa10ab68aa9331869485248cae668c49b0a15232d3508f31a1b42a497a5268a7213b30c46ca30a7a3630c8b25647c30cbb0b1a9e5c49589d292b489d99e2d62925951b65446c4299548c30c4ca1a19e654a904e90a4fc215372524eca78b112f4d448d1f13626a9585193e32a6189d90d594d107310a5a4c099523e4aca78930915346551b09b2a42751126e99a5a2961732968288da4624c978aaa665b45a52927653c2852b4e446d312321969a8b693a43517)
(br 156
(k 8 21 0x27c628691261226184b4530aa508ad0854a4588a50852a423c5688719e27c468b114a2a4b39160872b46528a152184a293514a4ac518b10d24cc6196e2768b94a2444687f08b21c3b8458da26249820ca90d2228294d72f40ee6b94223e6783b8a914c2dcc516230c33ca310514221445cbd14f3149189312d28c5f8b123c514d146c22c23c5b9352a422c9114a1b4978611262b48ba7e05b91e5493710e11e8b88d1864bc23cd108f24c4886893e0c25184dd1b2568288ba6a0452842848f3142dc55d1726627ca511710e5f85182aaaa2344a53544479)
(k 9 29 0xe614f574aa86526a62cca96d15744d292a46285521a2a28286d0794445444487929253cb6a3647c9589f05a50d2e28296e6554d252252c28c29111a44a488aaa194224a509486910e24d5d2ae20ca48c912e9a89d91123ec6844d350ca568aa95d26a5493a2a229e888a90ca13a444790da9889a8ae93a344c288b22645c9593f3125945698d2d22dc949311521945290d2aacc8889532265943291b11e214c69291515549890d22e978328852b25244d58514a154828c52aa43488b024641522526287b11e4dc8293b0baa685b90a5844ad2f1051866891912f45c47c8c87942c1ec91066d3325e5cca99610a622cbf07b35c0e64290e0bf22ccf08d3445886b8532744ec8b8b0916344b708f90a324588ad26e4ac54a9a17e22c8293b26e4bc6b91e23216e8f92b1ae61a36a28568d724644c8f92b2ba53c999350fa3145284712620c4287711627c438cf030cd70a63c9312c24bc6759925613a348ad0c36242c245832a265144288715d23c5692f1464ac91952029a9a47c9a8fa5145692b4cc574429331862f45686146427c569a25b8bf06926e594c297326610a6b8d12561469a8429221ae23d1909d2b45fa2210d4ec5293329229a0d4428a114a6285d1654444dd9515a18a6182b4c35142945b87b12630cb390b2464582b50b2662dd1f1731192dcab91130642c4992361422ccf25610e4cc9b88f1625f83184296e4bc5f8c3162274d146d2d))))))
(br 107
(br 99
(k 8 27 0x11b19235443aba196a68aea862444c93520e4bc126548d50c630c9aa1a10757465b024648281eccb0a52145084398647c32c930c34144ccbf0991532149391f25e32d0b10b14264a8a1862a685a2207b0ae292618bf20a186a9aba464b28af2225188d8cb026493196ae93a4bd1311b25e08a9991126c5293315229c4789912a61c285670e620c8f86715e2ba6583ca4e52d230cb50c2646289514229c2648729e51832d2344c48c3c94b13329e5d84d90e2bc3d9170b6498519160932842849b0478c219cb52c21ac539869c83d8a493742c56c858af0d65ec3996319224c4591126a49c9f8a729e4cd6712316746c9a9390fa22c6196528c30d1316b2ce4ccbd91b2b616a8589b50caf8cb091a924fca69652de51417a3d91927e2145495b14a26d430ae2a6358a4a1607330c64b461862ed130a31732153307b13342ccb4bd2d)
(k 9 29 0x27e4345899613925e65a2e29c355350b128c28c8b1172fc2455106316e5546a94b0f64d46793b2d45a95d30a5f4b69650fa2945493b27e45ca589711653486a365e85192328a45c870bf22e12f4b44455d2965e8d542c272548a710622c5f87b2e22325a9512a625c5e93560c4e4a693510e146ae95117a24646d2d12951499ace2461368894b10b4bcb09071aa4d4244970971643c8b7146264a29860854e4539352c650d0508b8a10ee2153911610a5e8af0c328c45d690d22246489727e28a5490b1aa434950b715245ca595320a21c4a95d0c9544a288b18642c9d1530a92529a93f44c498c28932e254c4e8870b14c42dc4ccb98a4b129699f29e10b4bca188545c26645d4546c49826635a5ac889f858a2e9889795329e2e698898962c19522a648d0513f162a688b8931052324c49688529a4a4b70f61672a44494d25291aba09799624c439524dd350b72662d48da2606544c828a991346c8591620a8884188911a23c5389d15e2148888725e4a4d50b50b723648c889312725952f26660c54d1315327e4a43d9672d621c88a9a53c8b889a6a0b744ca494d26a5a4a791761c2dc2dcb5222ae817491a3658894897a3627e899962262dc8b13f354554af2f427246494a2e5249695725e08722e8d8e6116b99330c62728886aa6a44c498532fc15c5388d0f20574b4b528c2144899116aa88116b4a8a4d4968919171452dc45d692ba24ca90a9126a4822d690f23d8c30931b445ca498a25e5e8b112d0b14bc8990522e246ae969262c48ae93317a16414ca928a53c588c353432c5892f0da44c3155d4a41e4d5434bb))
(br 103
(br 102
(k 7 22 0x951368996e18e9187b09b4bc2d50b15e1f48686911aae8434b724c508a51622bc26c26d4928a4e42dd3745c8f88b97e16a29863a1606526ca946c444a496520a534968530aa2bc4f92917642cad1131764185ba0e05d98e16286896952ae8af28c2229694b0ee4ec9f929272414a290716e4343d8a90f245ca716303995a31c8290746c604af11b43496824d2b27cc3)
(br 90
(k 9 30 0xc30c322ca58ad0a512a272508930bb2b48585d89588b30c832569a93b02a20ea49470934649791b11b45cb88a914a214990a12dc53885827d1f3545692f14e41c4c8eea286185b916918cc86b1768984589512651830c14d392848892f12a48cc38a717e2143b91f0d528c31d130c346c67085a8a19c4c4a190a2dc4c96729648c958a5a2629d3f08f883942a2a6e09593930cc898314e2c43b894a2648d352762765193723642d7d0d525e4c442ac60c341c30cd52bc0959aa6190725e4e4a5868a469a89b8b226a9f94312f44c8591b2daa88948c313215c4287718f2ec4bd0b27e2dc4589490b48c88832a562928d8132618bb59c8991b31c42c8892f0fa4ac89889a6e6d4a38c728a2448f91b0652b4d14b422285849a521268d89f1111ec9b83448712e56c4c91b0872564186897e4dc4651308b256464950ea2164b49f11b24ca31131aa1ec28d1b0ee5149f8a998e5b82fc9590a2c43b89108b146548549422ce638639262221dc5193e5d828463a262528d8d541c4ac5650b26e2645389545c44c1aa419514ac4ac6b1161464ad0712b20e8c91b06aa568b846c9513e5f88989f4b4254ad30d5d)
(br 99
(k 8 26 0x2ed1b13248d4d262254b094326a41c5192f0c2514338932a4414979591aa8b8d114e30c8883681f451a2650c2a523574a284994a236c084291616b28d1104d4a12b24bcb71461eca28d5302444529762364ad171113445389589b0d21228d861176344c34e42ec28c9b92b2a6194a29632861d4ac9364448389f11620c46ca110719c46cc30c329c62a9234a154b18a7116176a2a3e0c31321ec499170c33542649b1a229454a720942a90d2bc10ab19432b222c5289f18a48c488a11864645391108528d0b12f10b26c4192309b30c8f83a8b710a1329785d9868984d84c90a228488aa21ac284d8ca23630d450a1a261dc958a126247c4f90b30659c3589117657c578932941364bc9931430c8b097a861226192b29d2d)
(k 9 29 0xe6659a22c52d10e4e44351b186314ac94b12a2d68289c94b18661c9d94321aa683c92d21a9a861842a5a26d3712d12d3445489b10d46c2159511b294a58952b24c88d90526a27c48d0d5444dc19686ad220d170c7a6a5e4ad94326e21c8d89320a28c9f8d114e6a89c825468a72214b490527e6a89b13946c26d1709b2a429d2d2324889c8b125a21c4685510624d572dd5d1392c44192708556446d830772fc8585f8b12b249c9a90e23e3d82fca94b421c5b84350532c418af0aa56450af20e6b382b8da458659221625192f2221461166593e15d0f68289b1222bc2a92f1464d48888514a308ad05945789f41497a862dc488b4b121ec3b8b11432b48893905b24c4c4bf15920c2369ca468b8659432265e49891f21a6a88d90d1aa4bc518ad08b4b5510ad30c28cb291b1062bc4d8c31622b428d351231141ec579673121dc459591062b4438b119432c9f12328a2b4588b72526a85a4a916227cac8af1462b5050a313627c9a9590da50c6a8834344e4979452861229690521648c6189b2364345baa20594e48691a4444b427d45232434228552a24449a989085224c9344bb08694d27620d69126053106344a690d214bb0fa29c4c8c322628c97))))
(br 134
(k 0 0 0x0)
(br 131
(k 9 28 0x11b1a29c89193a1525785d0f25345baaa2aa529650c361c13ea2a7e3143451b0ee28a2750505d1b4515853345745753f464a88414cd4440d609754454a66b0a6a25626a549160d14d4d517a2524aca995528628c30e4142283d94e46ca68c54e44e85186596e2fcb18888ad9963d8bd13946d5d13909b4449548c25665ad20452dd1323213916e2265ea46334649691a42528d8cb5944fcd51490ce20a4d97b2c65ac4e55327e4d4a192b4bc46c1354bc4d96e25c318a14cc4594b14e524a19535144cc26d1313226a5ac89a5e1968288b1695148f8a72224f891865aba59c4a86599a60c9f96928a16eb195317a4bca1abe22648cb504ca8a105574a29653065b96707b28cc09130b64641425b8a70ea5342d87b1a21853913947c4a491a36272142a28d229a4d49995e2aa414a689ca2212a578b528a28c5084e9366683a84a96a5e98663887032d233025ac9f8919521862752b15e58c30d453561524cc918c346c54d6913547c56444d391522bc538c34a414ea9a9613a4d51914327288830d35061a5248c95a72444b511b2265f8918c32a618648ca1a3624629c618f626a4e91905718629ca791944453c9f1965198e54493)
(k 8 24 0x18c256998a329c418918fe2ae29c3f8bf1dc398538c227e4785843ba8a4a45688317e2c29f8912328b8968a72f46a84c51746c22e4e92e25a13e95aa215d5942c4ac8a9122aa8d520a6889983991717e5254530a5943197d09d57420aa296127e4a4931055340f29494650c8c89109994a14a5182e2d1ace4fc9994929a1d5470a52ec5ac7314329a3d8518bf2f44ac5ad2f68451d5d16729a50c3c98523226ca299f0a6498b5a4e9689692f1a22fca4a22054932614498534b49592f27e30a5f86124e1e4265111a25e424c5fa524152304e8f22948892f146ac98e27e194b88939762589328e4444d845142614419231462b49d2c628e8d86d1450a3294a9019a2e4b88b8e60a52a48c88cb1249cbc92b22e5742950515d5641e5311552ba948490a54441524996328e114a18630e648c888a30c22948c98533ea698e33a27c4a54d2c42746892d30ccd))))))))))))
(br 105
(br 141
(br 118
(br 107
(k 9 30 0x4e49d8a10b747c9e8970be9f84f25a549110a92bc3cc9f9f6242224898a1162348909451b4464908e113a25c589431f65d8750bb1ec54c4fca959c4fd2311f28e23e5aa1610a468a29320908f32ac2b9611365498a32c6185784a827952558bb0853841b47b0ea234274b293b2dc16e5790b2ca1ec3a88d1623185885496e48c4e8d223e6191112332d0d14f16a29e3182e89542c5fc6b0b52c4a588713d4dc4e50d08513c1123195159c9486288f2a413718c5b92d23cc699f44c2245a91920a5349c929484112a394f2bc2dc44ca910e29e90843ace30ca89f61674b4225411324649892915d44c2d4450995442ea2c46321a388a9a72938cb91347c2d44e4911c22c4508972a212e4c9192521625488702d54757490a2628e91a7e5e843842cbd1c230c8f08549c4189708527421c5f23e2cea7894a7e216538c095628c5798e16144c8c885a6e434a997324626c5796617a0b2a724a8fe1a43c9291d22ec2cc5b9622724484aa7612a2f85894e2342d4c505f29e2cc449522ac4fc5489e27613c468650ea414558671d22c43d9110feb485ea4204396a254829655f47491d2d21a4628a7176234558b11522149093617a1564fc748990bc484750748bb4fcb796616a4d8a798a17c4c4851692444494207f1669f93a13914243565276a282cc410b14f45085a8750fa2ac4297a13f31c9488d19417c5aade2244d99614f2aa60459a7a4c4a684a83ca9a164534a914d4341ece114d2dc999371660b31ec278a70b23a43c8a912a3cd774e426c450a94744e84a8b107b2f5210a923409b5353924253c938452522429888d23a4dcab2bd17)
(br 103
(br 109
(k 8 29 0x11316e17623c629770be53c1ac9708d29ca914608a3585f05a104bb86709628c38952558509665442cd110a14844980a6898972a45084394e28c338934ec0f662a621210a923cc39290f21fd1312219c4b93122224c730a90e62dcad08e9228b85691207d2dc5697712628c538899668f83e85498a6388c8a92f42b462a721225149913905686944c9485f16654814d3f53c5198d0aa252ca86520a4b40fa5496d0aa1fd7121a272415210954c4af0428a112e5456936208f2144896127a5cc82a8a4ac244ab31a0dc4ac6d0a91f4214890aa1943a89514510e19c8b8910fa6542a97520a5443a9664444989f824966434a795e0a12152d1452645147f1460f615c958ab0d221c2589914625c498af31ce1)
(br 121
(k 6 23 0x9385954f146358c316e29c2f8ad12e284a88b549ca6a562a630c8f11d5c42dd452624ec3a50d13b48463caf09716e2bc47a7e17a4dc4b89314e2d4b694f0912a48290d28a2dd1f)
(k 9 36 0x952425fcc186d2865bc9b90d2bcad84f166544b29412ba18c9595307b063ca953d170da0f64895b0c62cc959832a65744c9516049681ec9095e26e968b52a28e85490d24249857abe29e48431caf2be2cc8716505f31c8b90d20aa289ba222628f86388e92a6185152b29a45ca79111125449c9712ba47d4705a4a92be5349095e434a28b51669f82dca916616e9591f0b33a445d391652142a4af0b54444fc95a0a4b4869c23022a49695d2a623c388a113251ca88c32f41524f48ea425945d56d1214ec2845e8af27651890b3e23a12a90ad24141692a4871a43855103fa5648843a8a4442ec4acab11e30c51cbd12d4842823548716a4b4af12b4449da6e18a2d48e8bd2a25cc8893b43428a18ca91222f49093b15c0fe4c49496b11c61873146242439730a30ec2850d0be4ec4d89d93f0c62791161c15e51d3f15a0ec2f94f18628d1f16130e26eaf8c3ad62ecad89fade604ae895a1a2f48f96617a09e548b31c21cc57c4798708e51c23d5b2e69f91109095243451951132578958af23a1f43993b2a2514d193f53c2bd2d14713f6dd1f2dc52c8c8633065bca095f15e50c94931276256a792d19c2ea9f8318b7484ae945176244254c32763144c9110992f42455110a4ba260e92a4514a88c54ac3c89916525a8c97926216eb48625412324b43c9790be4c4508af1325a9112524352702b5212525049c8d51465449695e5b45a89fa8a1469391d13217c9882d53f28a1fc368a33841525153f1f444c49c3f9c29584845796e438828b545c4d85392226e26e5789da2e4449696624e2469692916a24c57849a821c24ac2b9456048e83854f4342bcad0a91262b4948a73022cd172424c48898e1412da5ccad9292221a43e94349c28d2b21a48ca68b326e1368b93b0891525785aa42242829312f4e3)))
(br 99
(k 9 44 0x11108f47caf93f0c612c4e8d50fe5b4518a7242604a28930691125791127a28c3a8370c2554a992d0e24843c95d12e3146089d14f2a44c91e12c538d50be04e9212864dc3a91e1b42a92d2962143595e3543889518a304258a31ec2f48f847a5a25c358c11f424d4536c112384578d12726051f29e5dcab1670a3384cb04994e8b8859371328e870a5628e23c5693f2be41827429e3d9452a423cad2ba25c47cab18228c4c9b635408a709061068b8cb24e5b8549660499d20e44a9410d25f44791717a4889095e2dc36ce124e4a53113612608328e126a09292224b4e1302282828570f645c1c2b48fa166a28a312d4742bd212dc9885e9221321c23d89323a20a5393716645c9885748c63c9892107e5148e8af26e24c9b09909d24d7f09896923c498370fe28c5b85f42ce308f0b3a9e49cb887b13a594af12e28e5184a88f1265549f893a0a5489fa8a1b690849a5616e658498af1968b91d1451fc24ea785191e24c9f905304628d5017a548e12b614432879196304628db12647afe444a594d3025b4a291922e4843f91d42c272256549c23546091d196af8b38cb0e117cab0bb92723c4491d2d42328596612622e7093643828a3046912e6d86d9c22bc8e88f88949c20c9305791e5e8b513661857843a8e23a51d173660fc15e3d91e29c2bc7f02991d0cc4c8b314eaf828caf15c32c578be0f62bd830a30be23c3f8c610e6a8608af0af474c30e912116e568751aa214518950fa182b68d13022f45489929e8f84a8bd0f69888f83f31e5cc8889917a53c9891754c47caf90d0be5dcb98851964445e9531522648e9171172bca78e324421c5784b4fc186a3871a2e29e2f8af26cfb)
(br 139
(k 9 24 0x4f0feb48991276643058920a2d2868508508feb8842ac210eae89d2524e416248a622624ec5f0ab2d44e4b08ad252264688e327688817d1126c53c9f92626226c5999609b53c9f86a8fa5749c88ea623cc5685f196908598489122a42e28e9322627494d25258417629c9b96d59494868ae610e5e860a7638cc0a9e6344e832c3483f514948852222f4e10db166262c092b2e626e798bd22253494abe1c63cc9b08511117a608890e12747f09d9424c42a4328fa3444485f1962f52125c2d4549052be634868693021269c89d0db12607da9eb2a3a2cc68a8a049272b2a4e0f26584e4e12f44e51129a13d3846da5216a49ca2a760be4ed331291529083e9452729889d8a11c232c988b52222f44fc7094f2623cd3d20a3996e165474c68992ce1b62cd390a95d4328891a20b32a4e10989b64e9470f353c588b724e3144e49b1272d44849c8384b52cc9890d1272f44e8bb9652be474948a7a425481ecd1534fb12132caf)
(br 113
(k 7 28 0x59c939552224a4c08372d65c4ae9315a4a287f16b44c8e85a94527a67c3d91d2665c4b3a8e414438a313948409e3449998b63c4785f3365ac3f84b1061ccdb8a320a5dc9f96753c5ac89a565b84ed1143410e5b89142c11e5788748c59893)
(br 91
(k 9 32 0x1b61b621c4688912a0bb36ca917c5e8a28d117a2bc9693922228a28289911262089514e15a48f03da1a7d82145084a254968bd57430cb593b0a785e2f51318c4eca70619a211e21a898929387096622624ea7a560db24ea28a7a567988995d0db5149d85748f53c53927256a38959311374347d92928e5a8a7aa629e16551ca093121a4445e94f44ca18152b4a263cc36caaa661b64e4504b538444531141515371132cc498a71966049da7e1a22f46086e22629e7d94619f1454fc8c94f2be5bc339b61b62a4429553449c9770856ac508a291e20c9495211e9c85932a0dc20cb322225ce113319f5146095d2aaa984e9f614536d2b1131868681866d8d121a21a70a8a4148c9394ec28a6d8e14c42148997a15225a2a5132544fc59cfb49c44cb5054a7e25aa98372764e486931182574938a2a56554254b51451f4829e613b44c6d9462721ccd504158b162254688c324e4dc8693b13144c99ad23542a571113094518b51f657a3e1374e4869130bd1f654ca290d2d40c5a9e8f8e14e4af0d130c2ba8f8d13043ec870399291324646a8af12e8f93a226598fe28a0d54dd131124fc868899a22f45486511f25460447c952bc5a88fa6223e79859d1f3ec30d052a69083ecaf0af1fc2bcdb10632c599530bba6e1fc7984727624ca78831966253f2528e810e5388f19630d271a24cc519212621cc3f91916647d0b)
(k 8 33 0x27a53945262046484db2aa1a2a290d26265c8c83309a2d44b92747cc32e632cad86894d1214351310b1fc4c41b68f95ea782d51f2164c53f093a2618ca98a31822d4a292312642ca923a28e7089b12721a7d83088527219c369511222d43197a27a3ecb3b1e051cbd24257caf18a4c46095d28a54c938c347c8e94f1a263cf3053cf317a48ca390b27632d3f21c1e693a560d22ce4ecaf2cc262538988bd1522cca193929aaf8a69c227ea28938af4ecc784ed1f5048e8fb24217a4e4ae9452163ecc7a8e2be9187d90e53c4d8f32561fd37)))))))
(br 116
(br 109
(k 9 24 0x4b88b9aa2fa4849127e4ac9e86390ea28608c518e2a449053ca498516667942968548c219e198539452864b4908c11062ed3b14f4cd1d06aa168f9110a14a40fa54a820cf1228e89f90e3988f13210523e6387b1062ec588b325210a2761a43b99e4382b56541c4b81fd1d2845451108f4cd130a911d1aa10ea2922444b89291454144c4730f623a998612a25044c97e27a31c898cf23e1f418e82a1a2a29884e9715a423e4ec9ca0a548a11392c44cd2d12d4a42aaa8a221494b48993208d162b488515a284c69751461fc288691aa4cd1d0a127644c3e96d25a4343551d19e47c2888915a9095e121354828639821f4438970d52765085792a2a2414839224b44b499151444a0890a3a1fc2224148e91720e42c3c9212b43987f12e5f829d1f242474a18bb12a14e839172264acc509d93725225cbf22e4e48989515e5898614212a152a286d0af31ca887920a4c9391332cc4e4ae8c70aa25c3684c90a8b8ae84a8da244518552a221496865095166998990fe308968aea7e23c8f84ca8a41c9d95115a2345893a0872148395d22e20c4988f0aa1fc4b89d20a5447d0828fa4cc184bf2ec4e49685884895aa290530ce1)
(br 136
(k 7 20 0x5aaea7d90b21a07745c8693f2ca214829811e642cd71175a427e6baa221a35c8f0b321a9588b8cd0b52cc0ecc315a5a47983b93a24c2792b09d354bf0ab27e2c43f96921a45c8299e0f34352d07f30c575172d42e86921a264244ab1135a45753d2464148e92d14733c1858112e24cc70c702fc67a1aae9511e63b98513231466863aca2b4949312563ed1f)
(br 145
(k 7 20 0xee434525513021a42ad21132798c718612235c618cd28e49cb2a161c24e4908c72a44e442ccd33c49ca3a5a11e2fc4d87f13231c67ab610aa188b8cf24c5a8d525257c4a98d129484aaa92674b289ea72266829510679329696f0852fd0708b8936ec29c5303b33d3b0bf20a3546792d276598484a910b434cb)
(k 9 26 0xcf3ccaf2a482a82235072ce2844b4cd14130c3cd3b2aa11314e264a98cd25a5487f28a8e8a49ae0b12a4fb1aa11d5a46095d45c3ec2a51716a4b53d13f12d20a8eaf24a423e414a90a94f43f9330d24a4969454e45749e91d0fe154348c318247ca28cd42ca885486193925521165196384a982ce82a265f55d27a474a48af1ae4dc3d85a8cf1568b8579863049692131c13f3850b15e35c0fe5a93323a4146295518217e85a2e155065524a925a5147084399a2d49e9e60992a47b0d21ae839290b53540ee3341dcf345cab0d52169082ac5a8c12421ec6aa2e6382856d23a49c9491f15e3ccbc90b2425dc4a54530c2165f85f96233c318bb0d729c6a97315e2ac6192725613735c22e3b97e146868631860fe434a713d17e9585889933cf313341c2bc8e8c32529083541845a9c21566b8af15d30c93a0e2fc438cf31c33c8b853ae69d87988699e96ad6258b30d713b1ae29c509e622e414cf10b49c2165396623a9087f0a14ac4a51313724e96835cab31c1426a90b15230c82a0e1212548693911e2cc4f50b25226e9d89d8f349c2851711729e658479ae16533c6198e1aa2c4b50febe91f05f90b514618b519a0cd47d4118222e9c86251d484a89290a11652a49da7a12145c6905f8d745ccb0e11413cd2d10517d0fb284cf1822d45388f17e47c9382851d30c6b88f9c263a8e2e8578cf1074749894f0cf1c25485791e20e6a84ac51c9530e679f62a65384749528e1aa83a42152b388ea7620e859291690af21c21c9994e25c1b83b92212a6789891d15e3f9290c52aa9093b45c5e45a91710530c4787f1aa24463c9485e186908b38b5186579410e215e0749d31c30c828a7a2e868638668ee56ca2863a3e0eea3834a42354618cf2fc93))))
(br 121
(br 139
(k 9 28 0x35a6e1cc2ac5a5470b7142272589731124a4178990589422a4bd0b1132a48ab4fcd70d70d721d6f13f57c4fcbb0ce30c48ca71b614e4984992e1ae334cf94b10e49c4989d16a2ee5e8e125236c4ca2214e9584b8c51493344452715f2dc2dc871861454ace116514225c3c94910e354889f612626d3f08312a6b8a7a522f86ba622c42587b0d21dd4f2562b42c4114b526c3046d0a75b4558bb16f31e51cb698616e8e89309b13910a4748696e7089c9a21694f49709504b52494869162a28b492927426c474d712651d2109315f29c6191152c244444e136c35c8e8c51822c4368ab17625c888c3136438fe2920d72ca9e9331525b53925212a2c454a9a1523686b86327a2ec5e9220ae1fc5a9f61622145a91d0da3885893a2fa35c266a49291b45a99a1f62e63b90e1325385e94748426629c709551569c8a92426d95e0d7524444c113a4845a94510a124948988a90db5142a50d3841a49b087131445bf1210cb86642c4b92164cbd09d2422d44390d24c51cc30b521a57843826460892b589095e1745a9bf10a24d1d0911364444e8af1c216a869391863a8b691d16a6549889d1525155505495529eb293321a4c4908908b52f48889d1865b84449b11a1c42c8690ee1c2578c316e274568a9334bf)
(br 107
(k 9 27 0xaa9332925348c85b5475149891d25a27ec78a4a460b76cc8591925a51d371424ec0925b8b528ac882592328c48d4b09715e28c631470bf23a5145a9521d451d2920a17751d2348413b2dc214b54fd6f05753f51ca28668b52dd2712312328a2d53f53c31e54d4716e195a113b29216e5092d0cd2bc9389fa8e63c91ad615e09e2bc5a8e126e2dca90ba17cb7afa444182a791f15305fad2304cb95d2720f65ab1e2a699860a0a2a6aaa8e4dc51c4b9373223184e4950b52645587315e2626053d1525a48296e23e20a574608a92aaa394d1f65b48ea4229a63ca38c7a6e67c5a8af24e9180baa9a9e2fcae94726eb582ac9b89da9223c508a9112554388ccb3e52ca396a2da305330615a42d4911391514cd4d07d1328289c94d4847da7e5e84882e8fe2fc4fd3b02e9362ac53a9e594334828a597a14e3f8bf0f642865d3b14e2f5231b707d2464c4b695b2ca3844886d4fc539692bc2dc91a5a16a5e4b48a7146385110a909511a2444b872184618a73020ee444791711742789c8a62dab498b0da8f830688b1e18c4a87713f296eb90518647cbe89fa4253c47d535250d)
(br 103
(k 8 26 0x1369f94512623a474a68a353ca92721469887f04aa3a5a96d2a223a4fd454ac63c4752b244ae857a4626216e4b5374842d254a8e26e618a78a3a424fd3b2220af2549086d2a6574a28a298644482a3e0b725628c504610931149691d2a425450a422462985896a4442d5291866686685095211e9d8b8a5a1f69f94915e16e4982dcfb25c28d230a916e5a8588c328a2dc4995329c19a5ba3e0da5a5114344ec0fe28d374c44dd1d0ce24c2a49709147c3ecb711f4842dcb513b51cbd0439312449b83e89114266879048a5a58866aba26211ea095214e2a4505372a68e8a78fe14e2c49d83ea3e51c22853252a285b91f11e9f82b43888f27e51c912fc29c990af484db08e8af0871aaa38710ba23a509314ac4145f27623c0d69591d1862bc279492f414e9ba460911ad1f08291d2a45e9492761228f84da462bd3f12b44527)
(br 95
(k 8 25 0x1524b495951474499110b52dc308c311e25630cd128e28eb6830d45574a98c58a4af22d4618bc9473442a4472da28ed78b2aa617a4a92b38421c9b8c3484384a489faaa62cb092b1262745254512e334b9939149504444968932d4a996d43462c264489a24cc9089d36c3848e95e0a61462dcafae620ce584c90e2e62dcdb15e2d49989ba8e30ca9a7607730ca38db2765389c92d2a23045487b19a24c708bd1465149082f537316998af1864ad310e10e11dcb99890e15044390525216e21d1d30e3349d8b5a5a0ce1dd4711d29c49866a5607b4dc1b8a710e6d85baa62bd4f10521a38419a518b113a2d4489a212d2f2709051221eca905189130c9f8cd4dc54caa8e14443856d12d2aa1cc3892126e5e84b94f1c25782f4b72229886893b16e4c4a714f14526e1ed471374c4688750e61325b92136d1f)
(k 9 30 0x96a3e2666149e888a5a5c4a8a8a4ea7e1fca68612d228c9e9c25b89998a152438a7aba0bb2a4fb12b2442dc5794e26249c9594d1c2a482bc2f97d14248c7d8752523548888f49c2a4e12d44ac2c51f25c29cc107096e4fd5b11f1391dd1f2622a43491928e23c27ea68fa524c795e16a244990911fc51c530af56c47c6b05b95e7d85792e42cbd0999b6554a495b0ae2a49f89316a29c4e46d96e8686aa421212548886d27a52cbe8632d617a2dc6092926656ca287f27260c90a8e61851460860a4e5cc9f8a295207f47c8512744447d4f0952d44fc9317a5b96d12268830c419550a649c368b514641436c910db2724cc278991262a4b4853ae251c9f8b110616e908c310d2d4af0e163c16e20c5e9865cc48aa68f94b27a21d3b12725614530c165504aeaea4e42a4a310e4648892d11f11e1248687d2666d86196a4ac17a5aa7a7084a8519b69896e1a236c910db13147c278532926dc438c324e9d94b0b7485370b70515374fc4acaf1dc9188314e2563f89faf24a4a9868a924349089b92e24c6da3a13a0b128d3908f2a49d89314506d89523c2549c8be1c89c94627e3b8bb9391066149d95325653d330d121a5d807258a72448548db2b623c68b168f8d493f4842a68fb121334e4c498f2425ac618fb10e23e484b590d23a48c4392a23ea38b52e25788f8db2e218c3445a8ab0f61a4a908a1b42989718a284618872669486d921266a499a0d153c2bd2b18f2f4478fb10e25c9b)))))
(br 125
(br 136
(k 8 25 0x4e49f89cad25b4498c322e7094925219a4b95314e0ee6b94708ba7e4dc498c320a28c6797a20a1c266a3e2ee638b496235cc188d15e23c6794d10a30d0d2aa2cc7093d2520cd45c6b96e16a8f94b0b4a525e83c98e16651a6227a3348b9a211f26e5b43d92d2665bc5b9672b64a58f02f4c35744b9711821ec9993719a545471711866885babe0bf98e2d4b696125ac789725259c6896619e4e4518913366244ba1a26e6ba2621a54c9e92b296624cc9692a24b51d)
(br 91
(k 9 30 0x1210f24a84dd752e65bcaf8b54ac5e853ccf4851d0af4cc5195226e6a89b91212a3f84accf26414e8695d132354a3af24e42f529054a3a6888e96617733c4dd5f0cf2bccd9832a66dc5d547272574c708695e9384dd4124e6181fca29c2334518b528630c9995324231c5f070899146274ae87f152a79ae18e57d67145087384949612aa5cc9891d0a128a0dc35c3d8fe0c64185097617c2723f926a784e98129a1ae3856518657c34ade0991fcb492706e1242844c8a9254b109518b33e7094d33c514cd1a224e598a283354553c5a99629e33cc70b114f47453d290ea5149b8c319e908638aaa422645a97a10a2545a8d123a4a44e4e10b5434a08bd090aea0f4869521322549c98e23a6695e8b89b95d15d51ca991e2e212a5887917a59c898a32aa5746392147c28e638a28cb29e51cae82a98e2ca4a99d0c763d2706e22e3f84c8af47451c31a5615e948c30a395229c9488d112354598b119a678c108e8af45c9310d28c57d212661212a44a8549c244c345270af31c5e4c30e12cc4c857a528f8908af2f432c578bd35d05)
(k 9 35 0x38c638991861dd171290668f62caa297145c4c99e2de6b94114f32c4787f0b481ca5a678972a23842d4c50cf2923d8c11651c22546888d182a28a990e6391712e2b444939282264a785aa7a5c4468569aa304688bd1749f9671392663045a96228a25ccd0cf44c3843d8c10e14fc4b9ae0960e427913252384318670fe25c6b8d130c31ca309497a33c608a319a34433d4923c45ccb51c14218e4c92911730c6a89d51c658d70be28e3f88f29c0a92ea8e8cd28a35c5394d2f21623853911e19e9489d14632c99a8e30d0504397a2c4708d70355471625cc6586097a8b8b313cbb86a94e23cc18c30be9381c8e147c5781a2b890d1522f4af10e264a28a723e1863f84b8bd51c2a4439870f20dc4c94514e5e4a68a292a23aa895f2624e4ae857a7e2566684fc708da9483b89490e5a87f056a0a30e8ea4215e0a9594ad14e0f62bc989452d4534850952f51703da3a3850d33c16a70921182264578c312a4346891e22e484488b511f30c284bd26628c2bc7f2fa0fea38872c4254414bd35493)))
(br 112
(br 109
(br 130
(k 7 22 0x1122742658929242c59a3e10a5f8488b21862746904ea3ebc84e88f12e41c7909d93aae85b98e0b32b51905997e9c83099e4e4bf1a22ec4e88b96e25c9184ba6653c638a694f1325785da76216448a309733c5749c89d18e15e4390b1463084293305f11e638fa1455249da3a0da9e86788f98e4995215a2ec9d89316613a5b8af0b316e9986194625ccd)
(br 162
(k 8 27 0x5692a8b84928e4fc3f8a10f22765b89d06a1b90715624c4389da821420f65b8bb12a0dc9f8731061fc5588733a4ec45cbf10d5040fc9d29a2285b822aca2243b9411566397325a47c478249672164b49d89da9225c23c911121fc3b8548f20f2508a08bf12e2243f93b2145253d0452924b49d0794649908b95a2743d84e90a0f65b9412e64b48f8c711e2a84ec8f96e13cbf8670da4ac489170fe1225f85ba5a31cc30b717e2e23c8358a91764297d13a24ca48a499545c2fd1d0b74b4d1)
(k 9 27 0x419323448f85098e2fcb48a089bae62725e86684cabac089ca9e44c2453b15d32a5f84ea3e42c2a53125417d245852524c44e8a945c1422745e8ad17e5a4852524c41e93d1692ba548cd2761b445022a722a445ccd5b431c45c3f92a3281421f4a92a24aa3a19a31c2bac29222748f8ea1852750d4cc9e97928e464255232be15eb38b4b3a27a2a931139544ae89c89194f575490a90854e4bd13123a858a0ada0cd2546515d4448f86185482d292a080b4953343349c8922323e854a62292888a08aa2664446511f2c4255470b318e858b4a3a142092428f2a689e89317a14f3024a9414e4988b4a3a5b488a2e2724cc6689ca2e2723c8852f21228591333e5a45e51d23e3a81e5510bf5250d0c708547c5356926242c1fd1728e2ba838508754f44cc5486d0fe31c4c8ca4eaea186122164448ae952352a7854a624fc2a51f0b0952665492f22c43342c986a09192524442551d0370c20d4948548fa8b8cf814ca9254990bd0c72a4508792624ec4e5112322b43691d25230ca88b11142724ec9b94917e1b488aba2725e8490c22148f8af29e464568cd1d42a4b49292320dc2487f12212261a7a2725341f4cd0c72641f44c8da1fc650af18e2dd0d5940ea638b714615647c7d0c76149584ad47504998474349394dc2dd1f1dc4449d94144c10a63899a3e2a8b284290d30aa785c5412168f8550ea28ccf04e8fa418679662661d43988310e33cc294112626eb485051f51c23cb718e5f85f8b73452d)))
(br 113
(k 9 27 0xa79672922744c8af14226ca182554916e5143455d17e9385e9330fa18c6897715e59853d5d1fc3542a4990fa4385b92e2462d4bc89d19a2c4bf85f13632c57857a9221d0707714117a4a4829232dc4d85492e152b285e97e5242fd3b0b72cc46a7e1074fc2f25a8a32dc16a6883b0c6334bb95e1a24c92d26220a3e89d10e4ec930992d624e918930974fc2d47f0bf17c1ec8391e1f46891142c992f2534a28a11961144296509921c48c691462ca24d0505aa8e8e84ca6e1a28889f96611e1655053f14153c15eb39050fe3169faee11e254414af3444b51d2dc16aa091123a5e83e8b72964442dd5d1294fc2dd1d13748c4fc4b4cea824c4935ac48ca79371ec53c9193f2fe29ea4a0e17e2cc5148f0bf21c2fd811311f41f56922210e9683e89e34421c7f0be8598e16e16ea087d2ce24e5f85f11d4dc5989b8fe18e94893a2295849831c7d2dc3d8892924cc85a1a0a12769c8ad1622ba4e4a29292622844287d07d4143295227e2155107d2926683e8b714286842a5a2764f4c789b98e47463d2b08f4b431d232162465985093f2569396a0c72651105aa9218e5094335e8399e28a16e17d3f136216c88514a941c2b8248ce222828a2b3e0be1b82f44c95263854850a8a4284eb1a4cc4c4598ee29e2dd6f0bd0fa438a292216e16e2f96a0951495154f4e40da54ace27a2625a93733a10eb390515a2cc5d82e91125c7f0b39472224b99a1620ba514514b726248c638b32a42649106e24c8884897a4342b4cd16726e2cc9896a5f89b84d8962ba91859a764141cc9719a2762e8a48a1a6ea3866a221424990b33d17)
(br 131
(k 9 31 0x5b84e88a2bc6184c85b8d22bd6528a5343d8ab20a54cc08b28f228491a7227ac48892324a8272604b4a7a474ae94512e2151752416a2bd171b42bc1264e93915e35c9529228c588910da3184285aa8618c254a12f26784ad672fc4785fa3e15e6589c823d392544f0731391264a88921621c6a9192525e4658b228a16e48c950ba2745151d1124148594d2c25e48c9293341f427a9f88d0ae6590b15d48c254cd1492d427ea3a3e2466788588729a4743184f26641421cb715e33c931052d2514ae85d16e16a8f98111f4cc5249954c2dc6789494247c658b495e282998c597e958308b708a0d66582ca9267426cd70572842dc7d049a922dcb51672925fa2e5488b8919895d4a0929196272b28478750b51525b84394216a4a8428d212a2a53d0da14248aba2244e519042aba8585a85a919504c4b6a604272aead21232d51d15d0b52325b889302ca82eaa0a72234588892fa244508c3534464d52f40f22bc4154917e42c478a95ac174bd12927a414a091d09e2bac08970b513242c53d672a4474999220c23a92628a5749491923a5a42f8a12142a4a293d2ca4dc578a10854749489e96a282bc85aa2628c574bd2dc28453c3f8c314f2d4a09370b72f4a185a99eae95f1492bc53d4d23a918254255410bcbb95f11324653c258a127e5253717e52c4dd3d0bf1268b89b8ba10a25448cb722630c5093d5342969188a15e24ca4a0a9c98e2264f45585918663c5f8cd13a1dcb391f3025245087954419c5446193727232c9489d16a1d4ae91d14545d470828964c88fa1612e4687b17d1744288282f0c5a0aa689d14142c8b85fa5223e5f4b515d1d44ad1d24c62c28c932a62d212a415452a65745195210a3c81c85e1dc544af1293348b849a3a15e47cb526e5b8a483a9815748288295e475230aea824a4c09691626d4ca8892f4d1)
(br 133
(k 9 28 0xcb27e09d2aca089513251c8b95b1a213a478658308891664389320a54850a3e10a5e8c305593d28a1fd3715d28a5984b11f1744996a17a5184c8a911230c5e84f23e2ac498cb1469698e0feb788307f0f61ac4b93104b48c16a548912ba0b28b90e254888264b124c1acb3b3a22e6a81ec655e43543da1a28c3548289531e45ca293b21a5980ea439452d46893b23c1668b8bfa8e1f84991127632c5714716749cc312d17a1522d48721a28c5988f123222345270872541dc5445330c2cd3b09135427eb585d515370872220f62549b8bd0572a4b507730c4fd41057344a28cb31e24d5b09921a16a6891147c2a42e8692d24b41846b1aa32c0ccbd12e2248884392624e5185f0ea6397e0a995f48cc08bca7e24c4dd8f27651c2a498a2e5f87d14215223c938a3142274559774344351f53c56c21c8e9810b5444868cd03b952b2886a769b84fd5b2ca4ec86a4e0ba1529193b53c1751709b87d49c439414b48f99e1dc9387d2d44a9291121acb498105091e5e8971761e4264509661428b905063a8ea2847a9e18e284850b52ac8684793a13c28a438991424eca789712a2745d873106234588b304f12a55830aca17e259522662a45891717c2a4ae94f22e6588890547cd7)
(k 9 38 0x17e07b2fc1fc5f89526c6384e4872149496a0bf1ec948890ae5e812c872a42cc6305d20a2ccbb0b332c1961ec598451529e88521a414af0bf15d2d5370b11520965a9452741fc4c98602f2d42d4870bf1424283fa6e4cc5989493a28a658b48c7a7257854a1a414b715d2c21543e8a10ea234b688520a20aa49692624dc86a2229e14227e8897111a29e5598115a2c42accb13a334a8a8e57c57411e2cd112e65a895a5a18e94905152504cf07f1424a84a49991d2a2505470bf30cbd0bd1664b89f8465474448e97125a2749b9051666b88294147c25a4a4518a926e4c4c712a53c8f888a9a13a828bf96627e9595f59c15635c99a7e30c9ba761ec2a4b4866afa2750d0618b52fc1ed053445ac4795b3062fc851a24fcaf91f15a125411960678d11465497929a25c56abaa38650ea10a254610aa4f4508792222ca9d83453f2ba59c9589716528c598439321ed0511f14228c9e9192d64449d9292744ccb102f5472e653d5d27a1e45893119e2848f95f252272888fe05a5655049d8a126254a1a10a8e85053917a57c8691d1125a55109592a61847c9520a152b299a0a3574274c717a434d518f2ce35c9b93b21a57c9991f1862cc68a5a11e31c4a48894208f2a4bd15d2740b2a7e42a8230c3d8b113a59c950bd4ec50cd123e5a96e89893)))))
(br 103
(k 8 23 0x14f5342455d2161aa1d54111341442c89a8a0b72651d10533498866a1a4b4a9505392325b4a29731aa4c45093b25a49c2f51105d2cc5753711126449c5490515e43466a460992451d1f44142f48992d1422463eaba2c46687723a8392106311d4848890521a24223a598bf12621a578b74fc1268e8989526381f4c7152838cd83554b48c2bd2920a21c8693b13f42c4acbf16ea794e05895e11e93a46514958968959325e459a3a14948ca397925a464448a92ba42ca29315c42bd0d14b4844851310b33447466a525a831c9b2d20fe4f4a28b114947447495222414912421412a45890d14d2cc8e834a222d4595290b3254cd0a2a3ab08a28cd16a2c45f8be96648c888a749d17)
(k 9 25 0x32c08b8f25ba3a2cc49ccd1a24cc2dd4114f4a44f0cd17c0b29525b8b30e68b90d2624fcbf1171fc13cc70b11522749c8b51a241c3993f18e4c85f8b514e4886690d12a5bc9c89d0ee2a45f8910fe31c4c8854142668b9360869628b8c70b12cc4296f0fa4144d8d14444448f09d9522d46891d0be5ac9b87f24243493a261212c466893a3a4fc4993110531c31c992762fc5985ba6e2d4af093a2e244b3a464fcc7857096aa96a8e919272484b3a8e5ac999712fc2fc5d11d1f42fc9ca6228223a3e96e04f21c2a4bf4a40993051d1211f4a38912ce8390504389e8982fd1715244c4d8e62724fc48d2711d5fc998a32de27ea79212524148987d4ec51c9192916244c9893b26e1a4b491912310e908891072a453d3911d2fcaf0254bb8a320a859072448989390e216a7844d055aca692927624c688731364784dc9125a132938c11a217e8b905444bd051a6e304ae92b24e2243687312226c4385ea162164b8771665244c849c999792624887310e5f84e4bd5041cc49c578732fc8385f28a5a85f92729c24c2fd0b0bf53d0d010e939310f65f9211dc4a96f11d0fc4c4bd1391cc5084a89e23a4842f8fa13729c43936222598508bf26225c888950a12dc7f45cd5)))))))
(br 147
(br 121
(br 106
(k 9 28 0x1222469084b8c3136072a48a4a4248d0710713c7d8cb05d9964aca1a2e15628d4f05a90e48c5d90a19e2ec51a3e4ec3045a84ac85982464659292461161222e88719d3a44aa2e2f93b0b533c33d2106330c484bb12147ca714f13d23a2ec4e53512148c9500629e258909da32c4e95116a5789b90724626c658ab1762d48f12116a1ec658911751d28e98f27e1b51f0a127e4ac910c3484568b510a23cbe82453524253890ad632c484af0e41122553529628cae8853842bc4887918233c9b0851822bc4896548c484711232743048712319648421d4945c53d0513b2fa48d1905d8a730c29c9107721c478539f619e4d8284c145c2c4cb1590e94d498921282a888f88fa6a45c82a722e8428af13a6749198f2ca3ec4a8712324744488e9212842c4bb18a0954e4a089d2ca4c49126e136608b288533c2bcc311e15e4c48c9292b2474908c347ced27c5445753909f45c2e89ca0a3ec6590708f15e9082592e27e12147c9f3044849c8a34d4bd)
(br 78
(k 9 31 0x2ec8b2dc4a90720a42c918bb88b162254385530b142c25507232214a092911748c82832d1714e768be08b32d9d0cb03b9964dd596ac20e29d2b4b419a45cb724248c859052a417c2a4d714630ca191914e9d8a289494e384558750ee1f8571f62344c83712e2843847d11229c5a8a308b152384d70e10bc254c32dc2645e4951529a8708458cd2544187b13224425ab226a12c5f0b513524257c3c85f26628cc596e30495845986244ed12112a30c4892b1b51f1052625044ace12523b448494a7e256968c51892c2384568952829a870986244504a31321c25a9512bc5545d4aa82fa0a4593516a2328f8af2464cc51a2212a0b48cd47c859210da9f8cb23248ca918a1d43d8c32224789f86582591112e2f98b286839471da28c234a705f2149d853a3e23c4c8564a391147cc305893f22e43a4668835d0514510550c3ecb12aa4c49995126e2769f90b1322162d54111f11f4fc3c8992e62149d8af4acc58a32465b84c5291ae2bc428995ac4fce1159276a982565ba7e968225591052664c88295210ecf89da962d4054a313148c2dd290892545147901513248891a5a12a70a6a23e484d10e115e34416eac9412965a4ae9292de53c48953415190a296f2be26a958cfa862469f8e929e5cccb1068b89584cd0516e2d49d9292964c55d25a5b42d5551553443d88295e2328b8aaa6e15a256a5a6a88842d3f0ad4d45a48593512a7090511f35c5d88fa42196438a895e2ba4fd2910548c4b490a32135384488c354c4b4850cb18b47c909a2296514608b11d22144a8b545c07e5a9290fa4c49b88f1371b44ad052aa345113b49f)
(br 85
(br 79
(k 8 21 0x16a3352b10e2f92110a2a45e89fa6a0424d56b0a719a6889084a99a214548a110e65cb097d2d63b83b93f2c2578389452de62c9f921216345170af0c53345886692229c2c4e10892924d4688912425e442ca10f625c9f90e658214a71424c48f82d45f33447ca795e30d2910511f30c9f8cb18a21c6691e11726a4393f25a4744ccaf19a15c988ad32e1dd230b128a2d4458a118a3364a88f10a0ba548a30bd27e8284fd113345145192152452c5385726657d2306d16a2a53511122e254538b15acd719726e2be8b94f0438a75dc2785f2624852b12a4146888f0f622e9f89992b2bc9b13509c93523a66c85933564335111114140be538770f61c42d8470ce6358947c29c9f91e2427692315e45cbb)
(k 9 34 0x22d3f22e0be8385a8fa264448a113f244618c502f83ba3a48cd79172c24dc13d4705f32cdf9070b707645a7e6b86bb2e12235d8b1461ec05735c9b85f4fc8b8cb26c32ca38bb53c51c3445f19c1341f53f266284a796b32e3152b0211a21ac8292110a4a4a707096e28c8281b4a918a2845a9110ea2143e81f272564cd05330c4886709126a2245086910a1f48294e0d629d4906192e254414b71123b52119612a12a2243b9520eecb9ae16e4841dcd719628c9b97a03596e668e1142224238a713f1dc384768a70fc25cc312265d2b09a8ee29c3d89713d1f0e112d41c90854a0a1da4c85f1072448885a8769071462b4659221223e85496e47cbd03597a6181f48296e48c968ed08d4444489917a52425a3598617a489a206b1074148893f2f4628cd1a24d8688e129c8f09508d12a134518b5196244969a22c4428459520d22144749511228c908cb2dc4d85aa5611e2c465942256c586894e0a14fc6594931a28c5a88f314314908d113c4846592e068a9e2448886b2de2fa2e4394728257cac8a12a23349893d10a4b47717d2f44b87b16b4d445c5f34e60ccc96f3160ee4ac9b1475242793f0cd05745c998a32426b83d8860f69489091e2de16f4fd6b41c4ac5487720e21c4888f27e2d54f047a9e5d85187747caf))
(br 71
(k 9 32 0x26cb518a2647d8cb11a9f94f27a224569331465147087712a54c858548568ed1325a8a328e8f8678f621c52d1912e2bc33d0718610711113e51c768c510a17482a322b49109213e3488393220e44882841d052449d9492a444483a5a1369f8e10cf25c50c5bd3f2bc4450b0a32a62a49b95516a2547092d28e2bd1f1052a648c1ad4927e41c4b9111052bc549ae5e89188c9da53825457882a3e5486319a1762b42a90b1864592322213f384508951862a48593e4642d45e969232ac84ab1a4cc9e96e20a2b22664ec22d5d2dc51cfb1468f8cb07a04f99a25d1f27a1b4c30e105d2d5190cd48c858549da1864c81864fa3e4882d86b17614e6590e20a28cbd0829762a412ab2ad628c4888b09130c4c8bd0994b43354908752c22d2341c4d9a20cb2765b8cf0cf21c5189b08930c2885bb125d448d4915e20a2a49b8750aa3ec6897a0d2ac8950892d4414578950d23c8e906906917aac94217a9e84f8ad1052f44a8539a21f426ca913b21c658af3b521)
(br 50
(k 9 24 0x1824e4ed0b4aa64e450d1910b5749f85ba3e3a43a5494b4be84ad1108cabaa99492ea42c66ab223e2f467a6225a5aca913f35c444af90b2b2838678cd4842a46893f2764443b4a720e35d230b094923252c9fa562926886689599eac8ac93f47c464bd0b727e548d71610955252147428c1dcc50773045a85189a1a427d110c309f29c67a962f252cd1175292ac86b8874842545a8e11ae5ea6a08b17c9f8cf0ad3a53d0b515923e41cb59212c417ccd09924447cd70a73b42648b05726c25c838a495a3145aa7e2fa4d4bb077046a7e1f89929e18c8b8ed0bb22c25a32c6b13c53c890791765382c45aa3a35c538fa08b12e9589a976574418a70c64f4908d72d645c2f0b11ae1c24b8be5b87b013cd129c2dc8b08b25417cbb1361964b8aca9216a90874a764384b8609764e4488cd16a20c6b87b30c5648e88e90a5748f905176152574a79352c25ac9da7e13690834a923b4cf02c85a93227e8fab223a47d351355744d4a90cb1322c5170cb0cd45d7d0390cd1e5491350cd0faaca421324d48d0568bb09a33c5d19a2a458a0a1322f29a9a22424d44690535c16a2ed3538420a0fa95a3e5849c84aa5a2568c88ea1623a9a95d1ae0b68b88f91d4841dc539331f627e6b91f4ec2348291d25a2d4c32dc4845a49a9961d28f8aca3a1625a87490a4b44b54b0914145ac65a167693ea28af0b712e2b43d8bb13628c6190723e0f25d93f304a590b2d24b4588589c221c4d89aa4610e42836a3a1d22c89aa921ae47c578b116a908828b53348c8a585156567c9f97315e0ba42cb52220e2999691d24851727c4fc8f858a42678a593b1454849891f19e4144fc9095e296968909455249a86b88528c7085685b90626c4e48918a33c5792d20a669520c61ac2dc8d0be19c368b10e213e418870b73ec4c84394614327c8286d1464848f94e09f47cc334529)
(br 74
(k 0 0 0x0)
(br 59
(k 6 18 0xd1475210ea1a25885b0c241c5188b09f33447c852561464acc50c51765484fa7e0f41761a42993e13e2d88b1462a4b709b13c2dcbd)
(k 9 27 0x44406206e6293d08733c51a562e69094e256a092326209b2845a93d112618a4aba10a4b8b712b3ec11129c9f11251490a6a2225e8a599f0b65dcd793d2de57c5ea1623a9f936444ac8a30260ec4493d0c6574a590b26a2dc26c538ba95261cce8e935e116619331469599f2fe48419e5389717622419e538bb266305112421ed5f09b2222f44f1f635813eb5a7e116c58fb09f17c8587b35c33c889531322d48b0b618cbe9354ac5e94b0f62ec519230ce0a71f49f96e3042849724228a2ec608be8384f862ac242c2f87da5626a888958cf0a95845b889186458475355bc66867a7a26a484d717a9d8458548bd2425547d87da7e242cb91211688a3e0b71343351110e48c54d0b0e21f6959351464f49085b17a1f69f89b12b41cd100ba58a9e2dc5da2e2b43d85b93228c6185d8b725c6792d05a8a121c7498f2164ec33d4916241442d3516e28c66923082a760f2aa8aa9425143b4af29233d211351368884291d19a52d2d1454649f13f41c18627c58a422b4b28c523a4fc578e110a26a5a89aa5a16a66a3e14210e5a89b0824c47086915a13622cc506933414ea291a19a578589121464285789b19a19690a0a5485889f89f2dc4c89b08529c33497053a860d51109720e3583aa3e15a619a210b0f632d1f0a94fc6289f9761b422c6794626433c909361ae3185b9c2242384a70a92429a824245a3e6189088d26e3145d85b21619cb084594e26461820c7510429c850f20c34846693f0cd344428e11524486b8891c467867d2112d4fc689312224d93e15248c829351494844d53b1a21a28884f90633e658fb21c05d1da2ed5523a314888d128aa19af2de42c305610cd4c450cc5a922de52c5d8a73ec9ea2e09993625c9f0ce6dc5184f0fb47c6b87b10e18c65854a2e29c2a45aa6a4f4af15d29))))))))
(br 113
(br 131
(k 8 23 0x11e0f65b9463e89923c2b83f09511e4389b2f42f94505e8b71224b45a91e26e16aa0a16514d114f216444258571360fa2644db1e63842cd12c448d1d0a28bd42c32ce11564b53508594928a5cd4f48410e478a789942c708912e60aa428cb2226a885b7e24612317a52ce12522a443a6a334255211354449691d0bb2b626d492bc08590e26c4f11d2dc5588588b23c2dcc725aa7973063a464ccdf98f5bc44c571334442dc3b2ee2424447767c18c4599512e1dc6391d2925644c9670ab2167089ca225bd7f0a905f1c22bc2a4954d46689109511e264214e119a244b513529c2f42591625a2f45d09ca6a5049192d2521ec384690e14745789115d26cc70bd26aac82a5492ba9084b4bd444cf09a8cb17a858489563344c9290ab0fc4d4a08cb29231cc182f0be23ce11362bd3f)
(br 136
(k 8 22 0x1392f4bf12e2dc214cf5742647d23a24617a859da17e17a638cf43433c5faca16e31c2c4cf29c31c5e85e9c22c44e4991942c4638c115a33c5f0a39235744b91d16629c9986d2325a44e886a166a85e85897e2824cc5d8c714e598ed12e594868ab16e50d5309d0d513a5f9650a7122608ab1364e44e45e99e0b333ccd5245a4518b734421a3444c93926291855a6631a678b714651cb489698e578564a4a16474769331a22ac5793921a9586890b4d421c33c3b92258c6083da660794e4608cd21a598d107b1b42798f1695bc638b49da4d517)
(k 9 28 0x38448c29ccb2328b8851464d42fd2b15644c29caa90e16a3043c8992323e88f16e10a3ec8e9130fa2b4558b7254908274e12cc2445a8ab0d23846097a27e2f4609210fa24222e4387916a44c7089e244a10a7a2e2cc9193609f9c2658b30cb2f44d86087e28c42c9091929c42c518ad1362448c8e12ac42c8ba520e142c384bd12a2d4568fb23c2d45ba8210b23c9905e8a913a504cb0e12dc3a83512a2d46697e26a42cb487d2b22dc7d88f29e116659230cb44c304bd0914344d4692524644ed2109094e4d9aa155047354bf0e12cc2450d1360d23e8fb19a2ad1d5842262c4599293324ac5197f10e5a4a3891a42254d51524b47d95e2ce0b71c248ccb1aa4f4ac8b11aa59433a2e5e96717652c9594104f28a5cd1d53c12e21c7083f1762c4959670962bd4f14607b45cbb9210be674b714e7d84b8b74344352d13252459d3b057a3ab785ba3210e59c384b714f51c3850d36e5fc5988b23c2425791d15c3b49188f4fd43117050ca1384b52422422849b0d5244898474b50aa1f49a8832524645b86910e31cb486d2425e89e92121a2648c952162668a195e31e16a859464b4cf1470871493845785d5493b46751336a06aa2615ca48cd27eaeaca196aa8aaa5a9185b92333a4b42f99b14e2fc599552923b4bba6a4ac33d3b1652aaa989aafe19ea790d1f6196484122b18539c215a9099e19e388bb14f1ab33c4897a0a133d130e12dc2fa508bd2ccce82cc7b1569d8658ee2b232c1dc9907b18ca38ed1310fc2ccb709129c9097e04d5450e12458509a5f96f1562841344f0b731c5cd430ab26c3390e29e174cd45d39)))
(br 125
(br 116
(k 9 28 0x1aa8b870a3e1943d8348a30f6618af0994a48e92d152538bb18a2cc639290e144c4b845c6aa726188713222e5788baaa4f44d52d0d54742d50b19a3042eca90e490861861a6a828668948d54d48d0578d510e30c8b8a74d44b8c1252274b105da6a27456857a562d41e834a2e1862644f98e0e142cb31472a41a43551f2c445cc124225819c3da3e42c4d89711a22c598991c214f4e46698d45c28a6a9292a26584f91e2a44a4b10c34b4908ba02d83347c47caf17629ca197327c2bc1251f13563cae89b2924f4c309f12118e618ae0bb27ca189618623e51ace1861868f8f60669f824427cc347d0b0c61051c28f89b17618d2b0c715e4f4cb11f216354468630f6484a09490fa26c32ca725225c4391613e4f44e89ca521326389715a2de274b495e18e548658c74851714525629c4e88b0c631d2d0af21630d3b3b40c34853b18e1c2a785147d15b31c9096f32c51c9d90e33431c554a90ed2d4ac88ba722ec7088e9174a46695e15d4ec8ba1623a3b52d13918e22c8e8a28c344c958a09056b45fcbb07911a6a870a52252c487093a2764a5211373351f11f2422344c8e125a4ec4a50b23cb7)
(br 156
(k 9 31 0x11e3b451c9d9aa2bc3d84fd594a451cc726e13b27d0d0af1ac29c631360daaa29a86b1062bc6890d0b521a7689a8ce18e4789b26e1469487698261809127c518b747cd515e4dc385290c630c4d9620af1d330ced28a385410b73349e88713b0a34d45687b0cb2d45889f09a26d2104f9aa3064a4354e127aa38a39a24b45488f166434908af44c434624b287b1325055f28e44cd71622699a3045d8c511a868691211745992b2c24fc9a89b04fa1a6189110e4a430d4509f5643348518e3844c8d528244c4d5470c75950515914210a0f40f4a116a304d50d5292c692116728e6745254351427c6a9292ba244909051864d56112935c2dc484ac91316e1ad7f0a74143d8a4a9e30cc714919a4144293f2b23b50d0b11c244c458d726a10c0bcb70c71ac5d84f93f28a4340ccd529c3841da539aa484869450ed15c5d94f62ccb0c71422444c89496227c31c949862decb86194e2ca5d82c49915c2dce1292578868d526a6bcc7882a7e3b45b9214ed17)
(k 9 25 0x988870c15a44c848a828b88eab227e85827cc113a42c970c12f4226ac9972aa59c9f8a312e1821f5992928f84d4ae9492ce3b44ea3e19c3d9860ba3b48f0990cb4749e9492ba28e5a8aca625042253505a9da4384391722623c9d31c5148f93123a23aac850a6a3842250d10b23c5a4bd2dc344549290b709f21a6a85ba42132628619a23343053f1529d86aa9e13a304688a929e518c703cab24f431ca30d551c9f8cd11e35c90a9223a1121b49f2ba214a38b31292d4439511c2244a4842952182519350c1264bd0b70d523aa38e119a484429352b45152d04f5172269a84f8e151c4789aa1a13e8e86384ca6a82813ea29aaac9210969174d4ac843a8e57c1748f276414948d51c25e84699a12d26a4f42593b23a26a9097a2ec5a87919a414a28a314e274d714526a3442a48d0ea56423cbd16a10e638709aa25a574aca5228a42c998b526427d1d2dccb5845642768296e5044c91318e45caf1863b51d1322c45e8d50be2f24889b10e66c4e8d711d11d484a48cb2ce16e9d89d2bc2fe9d8d52924782dd2123a306b799b1aa22c6b8874a42b223a9d8873364f96710d4a42f8d70ba7094112920a89866c4b0673044185d92e2c49d84f9c210e274d515930c304990ed2b427cb703549f3762dca72566ac9e88317c3d8430d68b8344ed132304638ad0be25c958b9857ade66c254bb23a29ca296e3542e88b33e15ebfb5e18e2828b95b1824c46693d25a4a4b796335ea38cc96923a58451d05282274948a394544c2ecd1129484b3821a1a23c5796f2664ac96a9e1590bb21c4b4fd43)))
(br 118
(br 133
(k 8 27 0x10a31c6193512a13a194ae87097e4f8b71424f456882a5610d1e4d11aab58ab1172645a815aaf9312d2132d39055ac6b8e131ccb23e132a48bd2760a497e608b51511e45095512b2ba4c85fa262567084e8fa35c3050d1412622b2a8922182384ccaf221a2ca3288518a4c4a08916a42664dd492820e12d55161409f304bf5a44acad0c12825943e9a22925ea220d618e888ab18635c35cb72a64d45e88b3526243481a4c112228c688b75a44a93d4b45ac5088b22e254b490517a4b45690d2761aa5049684f2769e94923e4488986a88921c6b863af22f4568c327647d2115220a23e51d5d27a5549a89a91d16e11e8295f5144fcba98932c47ca28cb2844d56b2fa28a908478d71224855304893e2fd11032cd718c524c326a1628284e9c223e5488f96e2850d0a115d4345fa2e116226439aa14e47c264b516e5ac8b92a06b91629ca09694448e93510d484549454ece9)
(k 9 31 0xc58ab2dc5d94b13928a09f29d4316e2d49e8bd0d62ecb7858a6627257891a1a2d64e43d9166589c94b5244fd3b13b2fc2dc55ac619631ca28a2a965fd8f0ab2625cca19492522fc368791428885392116e16a4c8869622a48895313d2849d8c7a727483da522d49f1ae25c3545596e16a9988f15d28c5653f312184b48b5a6a5448684f95e0af3548b8ab2322dc419291122ec4b8a311a31428eb58ab30656c5d93f22d2106d25417e5a97a3445e4ac98923248ca78c31761165a92b27e33c4a8d114621a57922016e448b11221ae55ad64f86b13625c4793f1a22ec5784596a33a909960d52bc6b90d1624ac618b728c5085792a4e811726c9193d2ce4d4af85bd4733a2ac8717a2528699623c3e8c331e2dd6b304242658c123223c5b86895e56898898a2e514b48bc88b93a8285697a51c32cc10a2a2e4352128228a5a52950c5e49b9292a44d49088f3525e4b48d712e4345f8b72522a45e8ad929242678d11161166196747c5bca192331e4d46793f26e96826436a5645c4790d15a2ba3484fa321822b4588d522ec2835d192ea2c49b9312f45655504fc9931230c86955544b50ab16a1644e8492d2a08b488b9823849ba52143304d11650853449588c97a4a4a0a5a27e4ac919470d213e4695525219b27cb693f2ea8b88688b28e23c56a624dc4dc48aca155574b11862526a8d11e5110b70b70b7274628bb0d230443885136176678910b628c9f0cf16a5146d09aa5a5485cca115230c2892334233d21053c41ae623ca12544d430d0d1514848b8a91414b49495e22e15e4481b59b0952d573152152a084f90a29622ca10b74b445d972462ec619ae15b2ea9a92126e5a4ac9112be504c799b12121a6594b0cb4fd1f3a513))
(br 112
(br 133
(k 9 31 0x12b0cb14527c688cd1862d5650cb15218832d4520a52d9d03c9762a48514f28c9b8428391621666a86aa922d64ad170bf28c12c688892b62ac4a96517e638b55646b8cf0d123c29c868951162c2a495327e1564146187912a2a4c716a33d230258d55ac2aca92ca3341c8b12fa2d4a489a063923256c79772626acb29332b65f45ac63a82354514aea9e524cb25a3482c5450392a4668c315613e4e8a496a1969192d1aea386a86a90a2d46183f13233ca104b4a913127ca988b1a25e4599492fa4dc4b24633c478a12b454496917156146638d712a1225a97a28e0a7514cb19e4b45695d4ec4ec651124f46394110628ca792911e3443a8ad0bf18e968bd0ae21c4b9590588ca668ab0a2a1a6b886aa2354cb06d1522f44c87b14623c4a8b50ee2b4a119e2e85f866a462821a4cf1591962b46696f0ee57d650bf28268868a9e0a95746895920a5aca291e2ca5645092b1529f81ec4c98e344518ad17e2c48e87916a544548cd2542a4bd41c4ec4eca3a7e54c1426597d25286848a9220a91894843a8a66886a2e13d5d4988950ba334a296a19635c4f89516b514548b58d517e428b50cb68412c572fa4ec4ac4f94151c564cf20e28a47aba748a390d15a1aa41d4519a4a48e92d47c175524b530e5aca98c30d51292de5a8ce98e2264e9872a641c57d2b57414e31c9d5a42a2ae92931a5a5651514742ba5a9561644a4bd05aa525a4d105593a8681650d0ca2ca9491d3342c233456aba41c8f8cf0ca4ac988bf30a4746903c8bd2d4899ae0ea554518a717e2b42749916a2f41444c9a21222c8d74b511)
(br 131
(k 9 29 0xfc4785495e14623c4146395e07e5254f0bf5442bc8299a9180cd0e4af12e29cab15b2d65948291e2fc950a717e45829c54c6b22623cab57c2d42b53911e2ac4495f08f1acb497a08f1960d65e95613c571351562725e949063036c18bf2ee57cb494512354c5385591615623c571531ac8718b0cd2bd2b1410b14d49ca3e15e26a34463872174a29532be041aa64155b31e12a55a3e1a2258ada4644416a638bf22c544b48ab26e57ca989d1a25156b1231565448291e17526a4acb52f423c5a95128a2ac25935256ae89485d0b54449187b334c31412521562a44396b0f652c9586a92a16aa88af4d44745790a15231d0505d1a44ad4906395615e9aa4626a26aa2a3e0b531d1133c0d14446393d1625643f12a14e2f9291292f44a4a928265c8f85491f2a21aa5a8cb4d423a889592d656d8319b44c57a7e15e15e1429ca6a26a8288517e1563544ea3e2564588f0af4a43365a45aa3e654c496154c9c95259cac92b25260c9e90533e44d3f09d44417c6a9112662fc47905282ae847d2b14f4cccb24625227e6588f15e2e68291f2222225d4b5074ae647c691392545751923a13a9e83c8e92722a44293d20a2ee65a8a26a575370ab22615eb587b27a4148e911196c798e15527e5e4c49352d46589c9425644ad1111e224829290b535458aca1514ac8892312b32ccd05f18b47c3b92b15e15e2b52912b22665823d6519643866a3a2528885048f28a4446396a2569b86584aa3e334ab13916a919a2155085614228572269c8870ca3549191926a4743a8a127a11e2fc9e8870552844a9192d4ac8892f4b7)
(br 137
(br 136
(k 8 28 0x7b1562cc4ea6a5ac5587920a30cb39892ca23d510d25649892910a4ac8c835c9f2c24ac5944c98e1d26a98909d4a44cc6908b4642d42753323214263a2eae8554a1abac685915d3444c46a9195a45e89f91716516a61cad8852d623c99969232a38b9ab217aa18a1959232b38ae9892cc948918bf22eaa855a561566893720a9c84d49d43452c9b9392861652d53f22e3449499a13e11e2ac9485a98e434cf0ae1a44589d15f2dc31d231a21755aca19550c760c4e92330d2d)
(k 9 27 0x2f24a4748d51864b451d1f09c8cb27d6b15a1392accf0ab23eaf8bb07d2cc32c750e920c2745d9510cb4e45a90e1565e8871562cc968572be658c316a33c30d5b0c32ec2f59d0ab2543d88b13f345231232be47cb2a0a1961960a9432d23550d09698e19e5095f1962752b05489f16a1acc68cf1065a46682a8b8748ab25c18c11e6593721a2c4618b52ca334b98b29aa4b4150b31ec4b4cf23e5f847ce90589d216a639191a29692b21a25a658ab15d354354bf0b545c2fca398e5099e4cc5d87507b30c5f8490910911ecd509915c21c650cb45c5ac830614a432c6a91f1e428d874d44a5550bb19e4288ba7a19e2ad050bb0cb31c67a469c88295d25228e8b90d25ab484799a1c80fcb584399e9a89726e57c7488511e55433d29151434a19050d72be33ca8a4618e434678a32fc31c5a8bf2728b8624cb2a230c9c97a26a45cad05ea7247c4d4cf3545d0a385fca790527cc78b109f3545fa664fc479960852a465aca20a09f285334e420a2d2af8d509e2aca78bf12a998b2b0656c679236342ac4d56b6ac2ca3448528c33c434aaad2968679472be8f832c298770cb23c5084f51c274ad8ae1968b8ab14111e3592d2661aa2ad8313947c4acc314f48c08712e4ad652a44799e63828ca912e2ec2a98d2a210a998518c2344195352f428c5e9470d522c2852b13225427c9d23e25222c95ab61324784ac679755948f89f1aa638ada462724d49e85188b2b2b2899252274ab2d4b7))
(k 6 23 0x2725bcb10f65849f94b27613a8288b246658c317a28a368bb04f93a284851692bc4889c96a09f32c8298e2fc31c998bf2de2bc415690ca58cc792927254c9d9d22c22ba4a4e94343a511))))
(br 131
(k 7 20 0x9599e42d350b1564429892fa234b58af1942c53f0b54445254104ad451422fcb58af2449e9412222d45b9aa28a5e49e9412c25449c9114144442dd052742a52325218648c142b990b15e524d50af252678a94844b44854923c47c33c9925a19e2e97d05b10a918618cf44433d050a709130c26523182414888c517e2746911f62c1ac9489199e4148896e11d30c8992312d444828c623e1326a91152cc7)
(br 99
(k 6 22 0x15e1c842a0a15e4c8cb11618633c5d09f09126227c4eaea88861a461421243585f16a32c45867a224ad2d31214c2185712e4444f99628a2d46b30622c968c32b633cb703599e4446aa3e899772a61eca491d)
(k 9 35 0x6a9291171171171765a88b1662c23c9aa5444b8c11529a88f09f1352bd0509f0393544e88f12e6589f15e22c5d8b327e8293721a1529a95916a1962cc8b9312e66a95b1352b2508a3a3e4a445c4a8991166186a8d21766083499e334b7043a0a4286585b91726a82865a666b827d0511e2146a8cf16a0999aa5dcaf9435cca09054e4669511742dc4b08b9ae91833d294b44a40a35745a93a5ac9686a9052bc57d3724630c4dd1f11e26e6789b9ae22e948ae99a13a16230cb520a33c428d519a86a268886a8cb14213e2526589b31650c44d4b2da4f467a2e19e8f92b11748d2111154c30d491391412753b1694742642d45322e1f43492128a30c4b2d26a94106927e264b713b63c6b89a91753cbe95f12116e57c6b9411491dc5f12923c16a4c93e2421429a8d518a53c8d0c11452dd050a126a3345490529e2645a87212a28a4f9530d523ca791751c4d43552111e0d2a2941252264828ba0cd09f30c6a92122e17d3b22635c35c8f29e2d86b83baa2918908b322e30c4f90d1ae505750652666c42488692b22e2542e9232d41889d9522babf8c498228c5b8a10c128a5d5692c4484a289dab223c1c86696e14223c8295269cba834a466784fd052924ac4149d276256c4882945162868acabe28a2c44690533c90882a5226a44c254c33551f0b31aa4ac8690515235c8b947214b58514a922e4349986d1762145a8c11462cc2dc6a84f29c5044ed4510557c8e96112e2145a9ae10e13a5b87e13a43427cd747c27cbf0a713e2cc6b93b09d45c9104f96e5045a88714e45c5709120a4789089e9aa9489499a658434d50d51861325b9750ae97e4398d0c61b4538d71665a88689f5a46288519e21a6691d4450b))))))))
(br 153
(br 121
(br 107
(br 134
(k 8 24 0x9885d5235743589d93508517aa09112e2968a6a421213b4970ae93e27e54a522c24a54b12d14f4a4be9712462549099a4e456ca795d1da25acf8bd2d65f4af91112eb78bc98113f5a4cc9291d22f4d591116a2aa35a3a23a2224d94f0a92f4445391d20c16a491a9206b4b48915327e4444b8a371c4447686b13a28c708a917a2dcbf4dc3b8a92d2504a997123a4d42a89317a3b453b0a5243580ece93225f8359124dc1dd550ed56c574a693b53d1f05b2b647cbd96132e6181dccb1d230a359490cb58432d4b06b30c418448a5ac2c582793f26c444a494b2162748f8fe19a5785794929642cbf0bd0a960448d4928a47d3714904db2e629bb2a65ac4197f0d6514858cb4c517)
(k 9 26 0x5143a54d2462851d1172c4a496111a4a89c93223e7084fd455043b49091d164584369214d447cbf05592d2546508392a474a99452fe5257d0ab53c45c3284ba3eb78a291f1962b845d3f23e9b847d354ec2546325215d4fcb096f33254c55866a92276949a12fa5ac485231324643ed350af4e48584a4a49365845b8771262bc42d9f0cd32c47c668ca27426cbf1868b85593715e57c9a8bf2765254b0daa3a4e48c99f53c9f09093e4785342c4aa93528a54d1751c4fd2d0cd2fc4649f14742c2aa3b5470ed4d4a48294844d44d5211da4b85e54f1362fc5796f232554b097d35617e8b9374742a63149c8af29245c4f8b52ac25ccb47c6a42dc58a423842d51d11d24c468d4a2e27e474cb09f96e1e4668bf2aa4dd1f2fa3589f8a3a429d88f9412d648c9a84ea7623c2dd071214a41989aa1646415ca4a2e16e708a588c9624849dafa1174fc8f942ae85b84d94345cbe94724623c8592114965d312a43224c4ae971292162559192c223c9f0d613e4dca496d0d642cbf27a4d4c18a31d28884d87f08927a1224c8a123c2fc65182136548a489caea9088889caeab484786b242a58484b510a4748b91f5542bc508a93149a84792a13f2449087d29e4c42449523a112544e11211c4244691420d654956139122305370ea2aab49190562546286512e2325493b2c4bd))
(br 131
(k 8 26 0xb185b945344525292ee16a5182d51125a5248f1112fc4d8a10ab25445caf334334912824d449899057a425bc608d117e544ae9412a62b22b2a9a3e2b2a48b50953349b94e2dc5596f25611ab495526e5044797d2d651c47c4d0b642d450d14b41dd6d25211e2bd1130c2dc588468af122b19532925b45b5231425049a893132548579230b7344a993553c53c9f89717e244a98a12c625a2149f8b715215e9091e5e813a4a986304a284f16a214a595117e6a88c85a88f96e9a89aa4618c8588fa2e23e958345174dc2746d1412a42dc8fa7e24647cbf117152578ae8a7a8a2dc578a11d2948334d109d2d5111550a92dcbd0bf354e1)
(br 139
(k 9 24 0x156284952221ac688e115928a24c30ca10e1262888b19b61766051d062abe4d94e0e129c988ab10a30c9089e14e5486091f10a3845497f0d65e88888311f28a2a44e89b29c609970a913a384a2a561866283055d2223144288f97613c8e921152bf88f97a3b85588f9a236c475432221c2868e909b4a4548953342865e84da92444a28cd0c647c4c89315f2ac4190b4fc0dc9f8668be12e4fc9a8c50f6264589971dc17c673163545e99610636c498bb0ee2ac36d1112b27a555310db2565088fa3a31623e958a11524b847ccd1c229d6324623e2ac858831b69f8c5996065384bd2dc474284b10cb282a28be6cc9b90d10d1428e89bb3e33e118a2a5211a428cfaaa2d4cd10629c67c3c92127e262bf93705d1965156913748c5a4ed13754c9b04c52126cbd0629490bb214b492905b8be52ccfa1a2b4cd16a4d5110a4936274cf89716e2846692a1374848e93113a47c1747909e5fc174cd16e444c30790933348f8568949626584992a30c5e866a1a09d32cb71594d44d51106593aa5865a16354e127c2224d8912aa0575fc4a92b27a4d4869c226ac78989861113356d0a4a6eac8708cd24c3844a4cd32c262889592744a4959410cb38432cb11324d4df937186a286596e1c22a661a3e31647c61a3a0ea6a84d57f1da2641949337e4a48e8a49aa2745bac616a2dc619591524c4bd2fc3343348689517c4851d0c60be6d8bd1312a41b65096d156524aa89968c4c466898ad25248c94b2b210a5588315a51d9709d16d43477121584604b48a1a425649c8991d236d2915929c22236c9b58c4a4196ba93a2726a89c94e2beb18773844844ad3919a5f85e85aa1a29c5f98612a2ac32c5f99a19a368bd0ee67c6d8ad1524c43552147caf)
(br 143
(br 91
(k 8 22 0x1945b30cbb05d9864d48cade36cc10bb2d4578828af16a54861060a9e4dc2f95626e9085790d2ba3449d8db0aa4142f93717e42861846a8a4d4a78ab4e42ee6d93f1a24788eb6e15e53c9a95d242654a993f035986ac9631564c49b94527443412e5893e22454d21159282228348b24745a89c825cb14349b8850933044683f94611a4784795a2725586134430495145145145286b490d12a084448a6256c58c5aa62de514868692a6d49232724dc5a952069254e9334ad0ea2242c86b1a21623353714f4348c86690a26e5f8e910d2b63449505da1aca85495622227cb506b4d49c886854898a7ea291910a5648893926a9585f97a0f21762b4851525544e84ea762bc9a9b613a4348c9312722a42fd2d6dce1)
(k 9 30 0x4dc2d9971b62ec9c8930f606d8be9b92b1f61ec49825d774744193e0be3382fa621370dd9f13517e9d86185f25636c868338ae4ec5f9c734e4d54504b8669263b4488bb27c919351b669c9d04fa6e27627416d11334cc8891322a48c9451c25642ec5f10d174384db2724f86693b0fa284cb8568be9885f8ae28a25cc304fa6e91aee3b806e2fc9713abb8b5242574349390ce17c2fd3104f92e2ec9a9866a85bc13488a562f9a739e6dc9c8a910a16c3d84f17603c4c46727e68cad8cb23a5584f8559860c32fd311425b49d8618cd0adb6e36c3d8fb1322149f1522ac918ee17e3391e162194176ac9861b63a81d4a886e2145a8ab4742a2618ae0bb0dd6d06686e988690cd2842ec6d99f162284c59191562d4e104b9864785d85d86e4ac2317526a36c9cb8e17727c1d8db04ac370b6bb8ee2ad971771b6214278431aa1ec558cb0ae20cc5b4e26ed485d8a119c2f8fe0372764fd7758c25813a5345091911e3f9b62a49d9a714d4e49f84b066a8a4992353c19a2a2508828b1274e294f38e6850d2aa5649098b09535425cbd15136c2eda70951aa69c2590d1b62384b8ce3b43b4a92464d4968b52725784c45d9b615ebf897272444ae835870a224e4ae90543436c4790d2a436c930bc92228a708af56447488893246564829a21792226895525a274869860552bc708ad2ba2ed35111126564a9ac62ee4ec9b939484a7))
(k 9 26 0xba860a3a0a12228e96a0236049f18117c21a534b493d1d24a4e14b408ca7a6221a12d274e1554c294508513a2244a89f11a48c9499a08d4448f05b14629ca186b12e1fcc31450b7077176668bf9962224792129248d7707096ea78b1a5256c6a89b017c4f444c311a2243a86e2226687b0fe17f1fcdba920c54b4170a8aee9f80711d1322b62ece111e514b18c32d65045dd591111763f8ee2fe2ea8896b1da1364449ea3a2744788eab235467d4563c4b430d0b0b5a1a8886aa3221a8e8a919c0be708a7a3a36c6187f2dd3709193112d474ac9450a2a7e565490492a4306cf8ee9b8434ac888aa23341f8a916e9b866870a229582453f1863343d8831362f8708c31dc4855b5dc658ae1c2434184688ee3544d92924c4442aa859292222228e8668e14fc4a82e95223a6d886a464653714f32c27c475bc38454531232232b1898a9e1368e8a90a89224844d94f23a2a50d2f448caf111131186584c5a1a1c28c9291374ac5446197a2b61ac8590528a498cb26a1c24dc17c851265b92e2ea9895512a2a44b51d05f344c788eab2574475454dc4dcb71864d44dd210db58c30c9c8e12625e84b45ea6e274b68970be6bc9093121a9588692622257896a9e15e65abe5f8554bf19a2327093128a5345fd3f1262fe828a10cd1860dcb1a2232c444af1f650d47082afe4444d521262354a98a7a5248d3b)))))
(br 125
(br 107
(k 7 16 0x474a794d286474628c715f32ced484434e11214fc4c8c115317a1629da220b144466a8e4449f8bb3361dc4c9352e632d5f2864e4304534bd23a2a49c8c7286a398327a8985ea6e2745095512a52444b0a4849e9611291212dc8ea9e2224f43b87f12e29c6598e13e1825e9523850b)
(k 9 29 0x30225a5a51d30a2269c84ad1127244cb509c95e948bbace18244c5a9395542d4a88c1272868889aa0fa23a96a8a21a60488a621c24e4b787f11e514959415742b2888d51d24e447aa623a6052113f2725243f0ee13c3f88893e28cb39b613ec186daee0d5444630bd1f427c4b09f54c4155f0474db27c71a622221524a4db2ce3d84dd1d054a3aa790527223cb704da262f85e85a8b31465cca28bd20a4d87d3b42dc4b4db0b53b4ac87b29259c2dc76a9e4d42dc6111d52c9c9052bc23a6d8b725a44427ca32da58c3e9452ce44c9a90543423a25c474bd2929b94d2ba32c9a93913544c82a426386d83f89b1b61592dc5f2929b9052424fc518cb11e2bca72761353545193112b1531c2a696e23a14648a221aab384485d8ed0e14449f1464e87089a8a69764f89744c3542dc9d27e5248892132c4d42ec5b9aa538a90b32762ce525454e42448f14d1374e4af08295e1aa8e96714d54c475112266385489d0af31c9093f0b744c9b8bb0b723c54c970650fc57c5714e444489d204e4e12dd4d04d5393325798e15d3b53703d1f444cd50af29c5351d0af0c72a4348a110a26abb89914629ca9870a3a3544888d162146629d208f31cb38e927218e9893b2ee2dcc104f93727e5451309d384bb89b95e272574b38a329252caf9530f663848a3a889b68f85a91d1821c21c24e4ae8c12dc5487114ea289ca2228a34829cb39aa1dc6892236c2dc5493a2bc4792613926e50c4b8c136c29c304b7153344588c516a2751115362c4457d126584276274b75144447b0db48471888a1a18c12e47cb70c61ec3a96127223e898a31965f4ac9112922344993b20a434719c21792c24e47490d2dc9da9e1b69f9473345a41b68993717a27c32c5f0f628e258899374c4bb98e12227d5f10d3347494f2763850b))
(br 113
(k 9 29 0xb59372bc4dc9f0af48c1b84fb5e5dc31d311474ac18c31d2311a2c46aade25c5383d92316e5f96307b12c4b4918be0e14dd5302dce148ca984b1364c53f11315e4e48895620aa2891a76334a189f8599112c22a4ac9312de50c9c8889c22266582ad131c29d96e52432c910ae1965fc9b1111ec0969f87096a2646093b2f4384cd0304bd24244c5fd2b27e18c7f31c354659111f41c9451391742f56b1113b42ecd526e122264548ed19c1f8c744c5985d8d52c244c4a8a117a2769c8c0a6e444e10831aa2b2988b34fc3543e96a1aa90844c8528a226829430993844a93f0bf9110f29c9aa2725986aa421c25a93614532cb48bd47438455832c8c96250c4685d1122a4196708a912c9ca0a474508a6a8a5549089516a4dc9f99a14144411ccb06926c50866a722d450466a261365489c931156428ae8a91c48e8428a92f438459a76568ba8a11524dc17ccb07b10a3844684ea2209d1eccb44c32d3f1214741f49d96a152384bd1134acb727c4e44889f0fe28a0fe9c8c71ec3b83856b13a1523499612258cb98bd2425651d0ad1621ac9888d12e4d511111334354c12fd1705798e478918c70c751d4f0ab068a0a25a5894f0ae23c9f921055a8e6aa2628e4885899a20aa28888cd09e1fc7b02e99a2dd7705799a2dd2311331c07f2dca2afe63cb797745c2c5531471195aca492305aa6a5784aa0a20ab489faa227ea2891aa607b2dc65a2e4a41fcba9171aa545110973342ac8b9522a64f46696928e5149c9292925cca193f53c45c5738507)
(br 118
(br 133
(k 7 24 0xb08969c23a4a88b532c5f8a31192b431c4ba624dc89ada5549e8a925a4ac9b89317a524518ad2625dd4d11330431cd50c744447844c2cab21aa4c8892324dc564519c22a47488f2444fd3b29e15243444cb716631c32d170429964f84797e2f413e659495ac9685fa6e29e8c844d371d24f44689315628459897444d709091e17a5f8c798e3046a896abe28cc3)
(br 137
(k 9 28 0x15902a49f1612ac8f96e6dd372ba18a2bd6f06731e5982149f244504970fe66c0c136d370faa197613e6da6e0a6bd9b709f604ad96e34e1d94b03e96e5985b9961112b28f8959d24fc444db2c269c9709f66c31abe20c518579432bab589b19b242242659a70b31824ac284559962b40be609364849f0e12868e829a4b93d176608ce182584748fa2d24448f9aa1673056b15f13e548ac9690613a44e86a9760f432c9715a5bc3389110a2643a44f96917a435751212a48895e13f0ad5a42f8b132c9e8a938e63c8fa8a0ca20a29a9095e4ac6a4ab1213a42ecc11662f4888cb2ba23a1664f93d3843a4d50bb2d4b745c4dc25a6d86317a2cc4f91925228aa096e26c3391e12b17f13d534db2dc3389110626c519431961564b96753c57427c428cb181514ae84f0af2d46083097a16a88811c9f2442dc25c9f15e3f84f9c21b69fa2e53c4795151c21a8b8585694fc709592fa21a2bd6f11f3545189091e0aeb58a5a3257c2dd4f08351c94a760b112d3048c9362f44794709f2645694f27e182224d509b54445d3b1c22a4518b723e5f81fc8f96e1765793b17a6042bd6f13e13c4b94730c08f264ab1192749488ca8626e47ca0a5a1614fccdad2286908b4a9a23e9d8a692a30c2250d0910992d44b89d11a5048e8a10a67488e8ab13227e4788d17a2c42d48917e25c8c89f2a427c50d6728cd7)
(k 8 27 0x4995652ca18c5176284a482ccab32c3a47f2322f4d72b21964e41944492b27a749c213d3a4959394c435c9b0cb0cb2c49f0e9162234b498513e1d4ac90519638511049a3e32c3f88313613a5783f88313627257ac628a9495923a4c82145495e2648e8f615e26cad09c95e6a81fc4f9115f43d91f15a2142f92b05f3a46591d0af354484750952cc5b98e06b35c548b52b24c45d89f0f61b64d92115a1aea28b595e15e6a91d1965f89085f9c216e5792e0671452dc434cb1664f45f9ae25c3d8d54ec2be17a639362dcc1)))
(br 112
(br 131
(k 9 33 0x12615642c284b12546b822e4e84ea6a4a95d1352842485906919a214899565b8274951b42b84fc9d32c4e96b2dc5185714e4e4bb86713625c6694d2fa5844d55313551c2788b95e23e5a94f08f8af2ad231414dc4fd130cb42ca90959172742de95a8a13c6b95d156618ae8cd4444d44294d1692a44888f9ae5544b97a14906d47c1c8ca24cb695d27a5549194123244c57911155222564bd2fc22e429472162c44985b91f2746584baa22bc888ba96a6a82d42bd392f4889811564aca793529a1e4a489d0da33445d4532a1525153f0b7355291191172525049a84b11a25ca994d1292b2a4a8a36a8888bac244c445370b748c1949b98622e4dc8f8ee2aa4d4af09352c15e5888d12930c88923274252c594b0a654cbc85445a919514299552968f9112464dca70bd13a4450b0950ce1ec3689928a2464888d0fa574245051392dc19a5b95244c4448f866a3254c972acd109316e0fe0fe7489505ba2e54c1fd112165dc4189b14e4e83597a28c4448c89b2ac5244f05f2fc45cd716b10b2d51312917e54aba1672fd230958a0a2616e8b895232156858a304e942538bd11313c2247b1132a55d2461265f83389d5f5990bb9532f650ca4aba16a8c8972e6a78af23e2d616e24c3a82ba465a8a314e0fe2325a9560d65e8a90a916a9f8558b5a7e8594d16b16a89826cb51265f9690b547d750a115611760450aa65dc8588b94e1d29494f1672fc5dd7314f5f5450b595d2b642c4d82b5d44b9862fe4f429c57aee4a4dd98f2f222247d3529a27a574a092960c4455313d186558bba9e26a1ecbf0bf0be2de3f855a3e919054e4c7)
(br 137
(k 9 35 0x6519a09510a5b8b1434a096e634c599915a5bc9896d2aa564be91927a5aca38a12744dc991462f42dc4ac9d32c1ab2dd431d22849e96f2760e4a6aba1590d147c9d2fa51c9b88b9222f51108c9962f4ca91126eb082228b897152504a18b11464ea6a0e9274b50504b74dc9d93d2565ac5e9670b719a8896126a28c434cb28e574ab1170cb16628c868bd23e20cb7354584a395d0ae15d26a8b96e34427cdb1551dc9e9050b72ad390b709f9831762c4748892aa5ba6e9685745bd39444a68891525541aa4fad26ac3088b92e4b4468a34a41291ec6d8cb2765b94721659d4f06aa2e17a9b89caaa4345489f93932c2f4c30d511c4e494a7626e9689ca3e1474e494a6a26e35467051caca225745d9554dc7713736c20a8892e5f855828427c9b51c3c93d0ee20c51a722cc1fcb71414fc12e4dcc096e4e84f8c613ac191d0be0bd27c318cb27e8b85e9b616a858b589f9b69688889f22e50c518a10564b44b84f30c1965b952139534ac95529656c65a3e0db10b2d47523e5f8a396925a4754f31c27c8b8554b71565a49e99523a234a189f4fc3f89f96a196be8a31174e42644f855942888bf10d22245d1f14713a1529d8c311147c14255a7228e8c93d0b745c5f8af87f4a44b50d4d4d7)
(k 9 33 0x1594fcb389d0e94dc18e195390ee4f4d711a5a49493913552ccb0992142722e97e16e4a99509b8bb216274d72d4828ad05d3543d850d3f17357c5791f12c276574d70ae4e43488d18e3544d85a98647c2dc639321ece90baa8a2d5590328b0a1613a2a9431d21d48298f23e2fccb2c62ee9c87493916c568b524d1702c4d72c68b9592b62f4578bf27659c248652a64a4559691aa47c2762b45aa2e355452720b745c4a9594dd19139065a2e3a46389b26e2ad6b33a4ecc796f15e1ec655470a73548f95b48c15d42c2f5372d49c93516e634b696923a47c8690544412a29c5793b0a72745e8572522325993f08526c4988f98e0c74e49904ca8a3b85992e0beae86389d1fc2644a4e92765744e4b72fc5dc9aa2213a86a2e6d8429192f22a4a489715e56c4a8a2a862dc9c9291452fcaa865ac227ea38a29d248c28a4f4aea2e2dc9c9b511f5544687f13e584748bf4dc514b504e8ad36c9f98b2de51c919532722dcad91f4145599a21a4745589d1234dd5109f90a4445a8d713f2245d48c9291d4419550f62b52d05f8d545c3553f26e2d47483fa2220a4f8ae8e910a254b08bf272434a99292a24b42fe8fa8a51c55857a6e4fc4f9b6958659050f62b44f89b9d23554d0d70d73a49fa9e1d2554a7929196354828ab13a534a3)))
(br 131
(k 7 25 0x16e414c0a26559212c6214a78a112647c45cd513615ca988993a23c2ee8294f17e2149f8a12d651c4da8a35c5250b06ba3e9192d16944494857889a0a2529097709323e2825595945c5652325a1861a44996d13a5645b905444a78d731c5345b94b29e23c9196d2a2524ba8b50ba5549e92d28a4a4cd)
(k 9 34 0x1b6b3821a8297628c4686125a4e45a89d9522b46692b166264b72b262cb596112e51c574a92723e92130a15e348cb13a5544c8c516a03916e578574b1434568c51828289316629c1526d8af24416a8688992e29cc30b312a244538c51961b40c257a422d44b9aa0db2bc8694914e30c9b0ab33423a11a558c32dc9e8cb0c32c4434b50b196e485352865ac4294b1366ba2e2760fca396b54c1ec6196720a20a4745684f16a264488852963349c89d9525bc658ee26c4b92b1665aca3a8a18b414b78d52722cc9089b2c225cac96b28e4785781368b8fe28c3551d1731443554104295682a26524968ae95b2c656436cd547c0a947c2851d10a26c968cb2d651d1317447c18cd5106b38a291d113504990c323c3555f2ee11f1ac7b1ae1b64995331c17313a57cc088d16636caf44cac8852ba3049882bcc732c538d70d523c36c932924eca292d19a4149fa5215e2348e89c8cd1dc4d48e98e1aa9489753c1622349518215e618c7132514628b50a1354434b30b129c0a912ea69392de12a5796317659ca58a1abe8989947c304a28b514eac88e8d5214a9851457a264acaa8d51664e45aa8215e96830c6da2629c9893f0fe9495105b8b52aa8b99a0db5648e92d1325446695324436c8f057a2e2eca794510a4b4d7167525370cb2765bc3da4604915e6d9bf20a47cac91d0934ec6684996e32cbf0d71134342d54117625c6d54b030d5d31c319aa18e8285bad222e6d8c510a122a88c797e2269b89f8c54b44fd1d0c716e36cb319a48d1112911d2524144289313220a8987f05f57c58a2e2849b9110772444a8d513f36c2dc9d9860bf20a53531242a485fa9e17e4782348f23a4a43f8b322e30c24c5f17f2d65f91135d0b)))))))
(br 150
(br 121
(br 131
(k 8 23 0x1a21864fc8b2c4514d110a2d4cd0db4444858909f99ab283e8c326c29aa2a561b63445492227e4ac5f8cf14e5dc368771d44a9410cf2641a53517a2bc4fca29490ee5944a8af3165044d961232a78b292128247c2a5291231dc4d49d129514484b114d13217e9a96517a57ca596b2c29f847a226b8484b1216464a2a6e27e21c8595b2562d422d6b0b52fc524d115b46429d6915b30c2fc39839a3e4c86a55b29eaf84c8c08bb12d430bb0e60e6bd99e29ea589a868a7e2fc29c748a31421f4570f627e2dc5cd4f26453c9084ca6a678214a92925a85f9869b8a78db0a90ea21421cdb142314748ad1322d25fa7e30c8f8d74a40ae678bf2f42dc244628b10ea2843b85b99a26c3e89916f35c88a7e12a568a794e19c619562520fc2a8ad18612c8898f0c61dc918a72bd1d)
(br 143
(br 107
(k 8 24 0x1230ee9f8c8a1a51c335531464d4a4827d3f13f2f6558372aa292cb8e121a2162728685f1561d45096221a156a997a16a524cd5d4655370ed16e51c9a8a60cd1395ec358cb4fc2aca99372c486866ad228c650b1152265290b14642a4a284f912232588a297529c608c31815744a8770c35545e894b2e25266a4214558cb7bae5dcb189306e70cdd95128657ca3ae648cd59373160834fd5b1475744359709f4a416e9f89f26a2d4608c331621a9487b54c28aa79355242545a9350ee909d223a16e358bd06542c868932464d427589282216cb8cd2724a4bf)
(k 9 28 0x2f8730db1862ec918931a228c5491e17e3846d89a9769b84dccf19f51c708674c458d971372a6c5828cbf1262b86193a26e51ccd08b1a219c70a522ac56c7da7e54c5d87b15666c6592b2b653cd595f2826dc36c932f6bb92325213cc58c327c19a9482fd2936c7d89116a4845e93123a30c9589f2bc38464d530ce58c919892ba22c5a90b25230c30d354342fc7d85f19a36cb1ade12250ca989d09d17e244e116f4dc3850b0bf142b185d92a09d4a4af2ba1c28688698621a9585f89311e4744a88b0da28c36c42895244558b134458c688bb2f65152129c67c958428730ab2d51d0be60c4785195e12a5e861a5228a6d84fc7d1a42bd310851521528e95d2c654c608d1262b48bf0b48a2a529f8850ee58c4e4d10db124988a31694ac22c5a92913e28c42875474614af12a6684a44795d5bc15e479b619aa99630995143349f0cd3441553528e30c5b12908b30d210c317a162504cd4342a46886899a23a4f8a313519c474db2ba4c4868bd2429b8458bf19628a1a4a92c6162224d10b5089344cd14d0b55bd2b0d119c274a2a6a0b63450d17a083034a9e4287716cc59370ce6d823ca917527e1a4850ee2c4668fb0852d41cc8b10616a3385a8fa0ce0f8921521b69f8bf12c274668d10cd214338be32e0e6c99432e62b654c9f9a728e334c7af627e5ec9a9d71f6a786dd4f246b783eaee13a1a2428be1525e89a8bd2d59f0b799a2d4c316909f8d24ac498555143a8cd0fa29e4584c96a2ec338c32c617e5e83e8993443a454a1a27e9c86e17a2a48685b1061dcaf384b7))
(br 140
(k 6 34 0x3848f2ea314609a310e24c538b12da2749094508f28a5488b2761dccb9ae20cad85f12a17e6884fa3a32c474c985f1c262d2b19333c62d4f11d26c54c558c32e632cad93b0e617cb09291364744faf658ca18af)
(k 9 31 0x3148885ba1a4a444417ec99452be2ac9f94d28e22c43a562224786da522d626a555112f24f494a761c2a58518549112525e427d3b0ee5f8548851321cc3e8ab14e22c4a88713d0b085b16db83b8ad4c4b1a6e2224d866a4225627e2d62f23a4aa9da24417a859552d4689311865f88b1761a2a59631369b88590632c4dd290b52ac2fca71f650d1d09593d1b65acb99632966dcb798326226c1b88e94e9b8ab11e4a4a194753c9185bc4d52b2c65aca9895a222c65444f04f2de8584884f4c44787da529b852c889f65ace78bb045a6e1dcbda5620c2e28891e1f694a761869085bc13c4ad6f2868e85bac636c5187d93606ea7a6e0b7a3a485371f6a287d91e43815d2b57ccf82851d1da2f2889312da484458bb2c653c4993b1454342dd431112424d8a28b720c47826d113ec3356109154c335294fc1813ec429452868e93129e42c30d0d2d623ccf95f29c4352312b12948d4733c10b09a4893e18c42c88865272438d12aa53c16295a1a216448489462543d8bb2629b88891e1c2cb9292fca18fb14f13e4344a93d2162fc27cc311d2164384fa621b6a196e26c12a958a929236c4d8ab25253d470cf58cbd92319c21c434cf086a7616ca19232f21c4b185bb4e1cca68ed11e274438ab28ea795e32617b2963b4458ab17a2a53f15c28a869261acd582764fa7ead8484ada7e67ca2b1e0992224789f93e514559cf0fb15c4f0d493e8589f93d28654ca49350baa6e4449f5bc2a64794526e4a47da8e2461294dc8889b0760ae9f96a26e6189bb6e246a097e21a3388689fa46444af16927e5249098f1563a49497732e5cc2a4a99292fc3b8af4742d6869491d22bca593f13f4849aabe1261856345aa76574539c333e246c98632c622cd19532865a4bd93f28a0869b94753cd7))))
(br 125
(br 143
(k 8 27 0x4dc4e4b7126594af0eea78a731e4aca59b65dca390b0a593a6184d5392442a4214bb87516c488b516216a9a8732962d24e86d21670870aa6296254908ed19e5e442a8a4c442ccd0992d28e83d8b711e2245bc690c73b49c83b8c72442dc9311d5dc474a2a8e29a988cd14e608b6863895971474898af0892b49ca9a2729885b99a29ca302f5132b65ccc796325654c6789ba6a4fca59475345389328abf8949132de2bca59960b10a92649c94d12230c4286933c5d49a84e9624fc595291293049c8c30a916ea29b616e23a9492619e4a4b1a8e29254d3119a0ce16e3289aa6e1b64792913a28e4285496a708a28534e127c4e91d2264fc4886719e2bc3989aa6e23a23a578c331c2bca73b4e9)
(k 9 29 0x8e8bb8475130874a43994b31c718a58ce1dac1863aa6296a3858d474ec2dca388f5bc44d3f33c25219cc78ed1c25fc498e32a630c9594733d670a199e53867844c4c99e24c9d9772ce2ec538cd1c23445889d4fc7195316e8888e946222608cb09fa42276889ae18108f385112624749d9671863346ba1623a4ac898bb98f13a9a8a319638433d1109f98e28c498a711e6d88eb0630caf0cf1c24a44d54f14e24ca38d12924acc18c31da54c71a7219e1ae9c8c114e0cf2864fd4f59c618a31968681545186d90e8e847447a961ccae98f30c448888c12865e94518f25253d0d0db44c16936d1d26a224b18194db3a4474b50e94ac44c749da17c4e86d9862ba30d0d11d13e50c9490d30444d39070a1a264a396323c1464f8b195e344588b522631c9891d18630409d055693349a8e9444b70769611752baa198119a5b88f17b11e6da422229f84f861a262dcbb86393f2b62a4a495328e5dc5390d23ca2854a762c4708cd42c50c56c2866d8c55846394b15a9a9d22f4c2971474b78dba7626ab389aaba224948a284c9b64d54d0cd5242d2bd9632c229c4f89b12252c429a72e230ca49931322b52b0db23c2b47489a87512a8ea4226a4a53f0db25227e768c325631cb49790c53a4988b88d20d2488d996227ead8244693343324c97a888349112a2334989432924ac588c31da56cb194f2a651d3913b2868689493f29a4ec2c9690fa254bc86928a2446688926252454a166784f8a92862c44a8cd15d26a8990d1364f454d3914d53c4ecaf1614840953f35d37))
(br 113
(k 8 26 0xe116b42ca596f17630455a9a21618e48cb48832dd3f44c5889104fa2653c5188f3b44dd310ed26c6684fa7621c584a7286146578708af10e48c598c71464c49b8b1252464a489b23a42c6689111623a3344888f11621d4333c3844fd2326e5f856838463921296b58c119a4ed0b51c28429c689c22c45588996e23c9188599e50511058ca6a7e4a4458d144c9b90d12654c7691128e29d3905399e3346392110b2dc4d88591e58c17a678a70cf33463a523442825e8b115e888578a499e344bc96b23231c919112168e831c479290960fca38a7126858cd4fc2dc31ccf28623c42c94a262424d8d151507)
(br 131
(k 8 22 0x16248c1a5290c74445f98651ca788885049518e1851d0c73149c88e90a5742b52913548422ccd33c47458a9619e534a093515653c5899312335ca2855a3a0b5604a1095184284851115444e8b72642c44c891916156959670a748452d372ba5ac6688f2a431d3f13f2263145d8c111d2c450a26154ae8ad146264b713a51c31c43a521322c55f11d4ac10e8ea420c70fa4a4cf2ce154a395f13a9183e8be19e8f89491e1132ec44c4798e2c45ba222fc2522c55f1112fc8f98612150c4789d13d514a58ab29cdb)
(br 137
(br 118
(k 8 25 0x7e1ae28a6da3e48c4f9ab27e5046d95d1a264ca893b5a44c97f57c5352905153f2be8f9512464ac9db2a1b6344478ce0db51461a860a91a2b4a9e16e5193d0990e6256548991465b8bb26230c2a8c50c2a695d12252c16ea29d229adb8748b51862865e8b35845859933c26a50c3d8c335c5e9832164f49194f1b60873a4cf2563456f1450351ccc10b70a94a56b0ab16f264348a131618ab48b11823444ea2215d4fc6b91f2fc36c2bea688ea22b982fd735943046b0bf2c4b5835a8608b07e5ac5d89f2dd0b09f21650d1f0c987e33c8f0dea8616a8895e0b51125b8aa19e304c32620cf50d5d14d27e444d729626a5845b9511822745a88ea42184988e125217357cd7067af236c9092947c4ec908855a435c36c1f2c41b5113a537)
(k 9 27 0x47c53c5149096e6d89b9325ac274c70cd4ec1465149918131c2651d1231841523e96e23a3484d5376545849198648486853d674a4cf02e64c99e31c5b9b6ae86d84c98e57cb585d0a91b65b9290c730d410c70c4af25043085d8612dc66a3a57c33c478cb59c31da31214ece086dad25744ec8b4fc5a8a594d2a25545d99519a2d433c4f8bb30c4e8b133a1865b8b4abe504ae95b4444fc4f92335c48ca7a6a1ec5899b34e47c5d458a46678b0abe162d1863a3a4a485819ea78b70a32fe63a6a4749d90b27c4acae8bd13a2c29f90d2e2594b393b216cb8858db1845cc56d4f3160db31c1f45a9311665b8cb0c218eb498b4fc31c6d93a18e948a18e9435410b71b64a49d8610b718eb490b14645859c5bb325a44590d0fa6242d5191d288816e88a7e464a08a92be434949510ae98ea68b49d228d9505aa7e47c8897e0914d4888cb2725bca194b0ab48c9490b18e28cd715f28652cc30a1a3e4e44e4c706b264568a3143444d10c71565cc569295ac2646d85b95f2d69a84d4aea96554a68db16e6385ecb7222434b195127ac185ac7499e9d8478af96b27c5b9ae2d630d1d0c316a858245351124ac618bd10a568cc95d2625c4b48e94fc11e5b8b521a4a4b5a9e0b544539057176444d10991d230c544b747c544a58d111253cbf4dce1))
(k 8 32 0x11e264509c21dc4196d2c62dc2f66ba7a36d1123a2ba35c4f8a909e2c4cb0cb514a589ba760e131c6b88f2cc3b4a30774c431c4e93b26a434948d12b65bc5b94924628caf88930c30cc10474c715220ced26258c9d8c34ac1372645196a678548d72765b4b19311312dc678be0b31b69b95a15a30a9b99a0be1c22644e8d11762c5112764c423cc311128c668ad0c32dc6094e10e4a4478612aa4ecc49693849485926a36c28cbd0852b46296d0e22c5110a917c3488899a58ca2870a6208531cd70d72dc8689d15d30c6097e1ae32ca294119a4ac6893f2964c43b91d19e2b51f08509d4443b49f29a5b42fd652762a4628639ae474568cd12a4d446456a8a484444a313f2dc314c10c333d61))))))
(br 121
(br 107
(k 9 22 0x26ea38630ab5ec4353f5dc4358929a4d4cd84d53f17a4dcbda7617e9889d93142c4a4c30afa6e26ebb931136524829192e611ea38bf54c3ecae8ee31e4ec8b0ab26ab689a894a6e5dca18cd2464f885a8a2762a49b93913920ac08618b74a44a4b50ad9534a44a877272575351532522d55513b4fc5ccbd0b14644ecaf90528651d970bd09f2c4bf0398ca30a448970b54e43a53504f96a548751532624a84ed8126a4e49f9290ea5f82ad81464414af89f65c54c2a50d2f42d44a875284ed47c2c4a48e92f22fc619730ee32c5789313728476a3a2ba0d2948b111e52422c9315e2aa5b4bd0c31dc4a50541c5f42f5370bd2ac8e87905b8d25084dae22c4919491962bc2ad470af24c5348ea8a1532c4a29192744e48f99528629623ea989d1cc328a10b54fc1269fac21568e89ea460f2988a2b0a1123a89e94513f584348e94d42846318b4dc4c5973b430427cb523a23ea28b109a93e58d5511f2fc2d4af4a517)
(br 102
(k 8 25 0x21a13f4a41c8af13e58859159174748949520b111f1d49f14913a8382c51f2dcb08cb0b52bc98822e4b94256c7d8b513e22e54d1f2e25cc658932c213e23e25d174a423e9495e2a8468949a2478aca1a23e0aa4697eaa83488b8655351f2aa5885491227647d952fa5e474832a922b4564c30b7296949711074745649488f9791d2564aaa0e9f88f91e23e5253705ba525f8228a933c474fb09308932cb55140975149d89dac64c4ac98747c11e83abe2765653f2d61a430c8708f48c5accf1593ec33c9593127252c9f96b24626c3e88730e4981744a4b727e4c4368ad47c6193e0c147c6789324641cbf09f2bd050b70bb2aa29aa288f2344dcfb1861443121c9a21d416e8f93f24c5148916a56495)
(br 97
(k 9 24 0xfb1744d4bd1aa514cf0fe0e4479172e69b89b9ab17e142a187db0e33c9595b12b29c47abe26ece89b83987d89b2f49493e23c958bf2da56ca2b3e2a64ad8f02f5172fcbd94d2b6514a18a299ea3850d171f656caf1455ac45d0b058c9757c5e89b97e13c2ecaf16317e116aea8e1295648f1590bd33c478ba0bb1dd4541c26a4ad3728a7688384fa2e22e5788f28a1fc5f96e0614dcc794b2be22cb992b0be21a4ac4f939176344a594e20c5f84f15e5ed3b09513e2a62769b96e26a2c53107f69c258bd0973b45dc27c9713c5cc8b17571c27d9715341c5cca9897116344c592951c57c9889aab64a485b462e68b82b4d50cf0ae9d8a11123444589aa6e2c4514ab06d0f44e4b509728a4c49d050a6a534aa8459da414688c226a4ec33d5f2d25547313b2be8689a8ed4a44a49d9472722d44e53722e13e45c3f8af14e56d435658709722e3a4a894320e4accf87717a276a9ada12e1cc1cc9a8748a115a464d529c0ee6a99e1561748f0cf22c45cb70732749483ba1a14e33c5a89d2524dc558b73b45549895926a63ca398b19e12e278bf54c4a50715b276434af58d1f)
(k 9 25 0x14313a0d2a99372fa2f42bca115529a4f4c08bf1962fa368610b26a8578c13a49a89f9352a5172164ac4dca28fb33c3b48ba3e1f65ba6203f89315e5d8b741c5e8fb24609b2eca284da6e21c5a8b714e20c7da2e27e246354bb16e2d49599608b14921d1716a17a5b9ab14e5485d9371f654c53855af66ac8595b2464acc793e17a2dc4983aa922bca88b51072ecbf02a4874fc3549fa2e15b6dcab09b4ac1aa8b95b256af93721a1422dc5793e3ed730a715e4fc5d8ed1f62f4cf0a116e8b8ad1a241c27cbd4dc4d57b09b4f44992913763c2d4cf10d1d2578cb10715e9181d5172fc21d0b0cb1a21f45b8af19e21d2b142438d108724c3e94916b354568bd12e1562dc5d8cb8a91f46886a97a28a49a2e1962d52b10710e5a50b0490931d4bf0953a41428b95e12b2fced0af48c67a7ec0a3a1aa2fcb185592e29c5ed232b624c6588f19e4ad5d09f92303e96e10e7d92b19e2b45f8768bf26d370bf2568589592617e6584d8524971fc5f85f96e0fab988b8d132c1564385f9525a92319e83a3a51c8fb260870af0c11a24384397e32d0724663c4f85784b9aa1964f83ea6e5142bcbf45c27c579da0572d4fb04fa2e2bc5a97a2463eccf13f22e2bd5f474a3a9615927227286a3e4ac3e88b11d2d49884351f16a64c5d94b13e4fc6088b3544fd612fa54cb58438b54dc33d23087514ae8d10bf42d3b))))
(br 113
(k 9 28 0x1f4768a311a584448a91824eca18732929b8930b70c72322bc448a91da1cd132f41da9193625c16e769f61da5383b98f2c426c8f13941448c4e53b0d25d4a485ba562568284fcb74742a45b91d116a685bb1e51c3d9450b744c26c8f1131da22c4d9aa11d226508b313622c478a72462245490e1aa2d4a333c4d4a290532c32cae9311465dce389329629c608b0b1e2b4d58d52924eca7a1615e3046a89328e22c5386a90e42cbf0a498523a654a288b29a678fb2aa32c8999a182292039a92438b51a23f85e9761dc2844ba7e1aa4f8a38c126d1d149584ae8a90c14e419f27d4324663c13ea190b356a796732c32c4f93f31e5fcad0971562b40872f4b710b1f47f19626ca386a8659453561fcbd86aa6e2347d15a26c1fc8727c0febf9471dc5ac8598e1aa919871733061366a848cb72f42b8ab07d51c3f85b8a94f426c974fc1ec9f853cb71fc56b1e8986591327e1dc3547d17c4743554933c304304972ba2a49c83e89f936658ad0be33c930cb09f2dcd084fa620fc8e84495a19d2623e95d2ce2cd6b16b29c6794928658d3b054a0a2b413e51427ca2a8663cb58770ae474988490e20e5052c4949952aa2d43f8a690533c4a8559826684ed311312f449949166334358892ce5fa2e11728e21c4fccb2522d445c8588592e1dc1f59d44c6dcc3b5631c53d5308748c4f1562324e4564948d12722d456a9e1e42f49312332c42c899174fc42c891731aa48ca78951cc7f021d1327e24c539530bb25c5892924631c4f63c1b43ca0a08b22e438a707912c44d231264149b07d0a716e5644987515a2ec3b8c711d345052bc2d627e1cd0b0ea52d1326e54c4d8d52862f86a89195e4785095928e4d42acaf20a5144388b0a729e8e99e0bd0bb45c918870a133c2ed4f474b388f216a4832cac8bb067a4657a0a174508550ea25453d0b1292d442d5533507)
(br 118
(br 125
(k 9 36 0x16e6043a9692ba314b68734a49da2e1c44785ba3e56420a94a7223ebb8b121a3026389da8a2862bd4b2a642c9584a89d14e13a688b114225cc319f1f428456a621174a44598f2762f4ba85721a23cc29512162baa69ae0b74eca291f27a9b8948a2a9a29c5086529e6145e9172fe28a24d61286414629820a153c299931ae22e8988f26e15a5e93629a26e579170ad50c5393110e35d3f11f22ea482249f2b24ec5a85a97a1ae3c88d2622cc514d123e434514c709f4e46088696265832c26cad1626146293512a2dc329752d28b833a94a2e89854a164ac2b460a6e8e863d371774a44789d28a54c47c2b49513e2ec368af2a25849e94b30c2bc6529215e6284a92632ca192b21619e44c5ba760b747ca70c51762cc4f8691962dc234a113a42c6190e14e26e42c9a9865a81451f3022ec4b8a910e1529d8fa28a2168fa7e26c0f29a8952766543e89aa3a2da4e89dafa54c23a2d4af31c2d457857a6a988a989d18e34a2e7488f8ad9864f4958cb2162a44389b23a44ca197d2c2434a3)
(k 9 25 0x1ae4d4509d21ae389451aa5642b4a29532b22ac388bb12647c4ba621d235d611230a935d4d08d1529c84d97a08715e6d87b29a20c6794312e5653b0e927a5a4cb0a713e254388ad06a2344b8b51525fca996213523ea193929a584948cb20a5642526b9375146382795629a5e84e95e1b7684579ad0e62345a51d2b29d88e9aa2ea2bd6b2dc274589632ee234548a10d72bc7497f0ea54c3a4950d71d22d45893732a4ed43093196a28b695a276b59592242dcd104f13648caf85f17a47c3f9313044dca194b09a3140d23999e2d436c4d5172e6254868449734dc302a196a314a11430b74a4bd0b9a2e4dc5ec9497a4f89d858a6e9f85e8cf21a2769b88f28a182748acaea1525aac213f2dc3f89f06a16e224a127a1862d9ae17a53c588ad1825ccb089f21a16c5b9461812b41cc9b84a99e5084d0b62d43688b1171f44d8468cf27c8c85b9626a85b8628b52c2464d5184448b11a222e54b022b43146a976152868584e94dc2a4bd14d13b0da679c733a3149709b96e4349e8d52f656cbf8bb5cc0f6748b52fe4f41ecd527e1d2a185321aa582a45596e2eca59ae1ae478868a11ae5195e02ec69146b09822b46b8b70c23144a8b53124643c9811525d4588bd2fc23a9f8b089fa8a11a9485d9aa2acd589e95e8b8398fe0f2b48a3046a2e3084a49f2326284f91e2c25f99614f146252a38d51866444a4cf1735644fd4b534cc9790ac8d74a4a694726aa186ab0e16e27eb9a7627eb49310d1182614b98bf12e2b53718728a1b61464fae61869b9750c314430c6919b614a78ae91a16ad689a8a96240e6ae8ae9b6434ba93528a6a8c5ad274a3e8984796b05594527c584a796e13ea48a594e18a5f855926276b385497a056a9a2e4ac1f53118614b5142d25ba1a2fc6a8a72a68f89a96b2a648ca59311662fc5e88f27a45c9f8cb152638254548c718a5154d1453a44f94b17e1d247c58abe48c3a53135d0b))
(br 125
(k 9 34 0x286584db4d450a7655433c4da86664948c516a3443a4c32d21d43fa3a1614746db1e0cf60575056a525e8a18bd28c26cb492933a5883c8a11361b69dab21b6a48c794511d50cb994930a314589551465d54f1352764746294953436c8f14f046a6e584498d14745a9590ea2c45e94314630d2b05e98e6089e93b2b663ca486932a614628a190e514234e959c26a6789b96228c608a733a54c988cd1865cca4a7226e54c669591824a53f050caf29267a0a32c06d23a498a11522f4be8a732a2d4a2a761969a82f5614dcd70e919a30ca493b1ae8589c836c9a98611a678a90db2bc2bcc516a948858fa1b6a993713928abf88990b5d4535310c318e8288299a0af16e949890da2744a8b52621f46697f2ea0e6679052a6588639292f42bccb47c36c6385899a0af50cc30b123e1ec9f0691125e8515432a42748f96912635c549052a62c409d2bd4f18635ca983a96a948cd0af47431d3109488d2854509d23a4f457a7623a4f4a798f23e2ba94a6e30e35c9b97a5b94908d0b74149b92929226c2dcc313b35c1869490527c4f49d9372f44dc9caea2924e46d9052c454ca2a7e13e186cf93735e252ce97f27a2be2f94f14936c5cc4e96e314a2849a0a2529f84e8574ed4330418e2c44f0c527c27d451314149d89d10b17c514cd14547c5844a4692925643d87318e4fcaf1294e4cb05ba5231c5e96127e52cc997f0a11eca99450ae15e398c30a28e64dd3b136524cf00c3154694a49da6a26a8e9430b727c4745713533c2857512626a328a913654cca8c10af5542dccd04696e4e82e98a19a658b53a517)
(br 106
(k 9 30 0x1475249f8b70fe2ac5f8c70aa1263c88e94f32a4a4af41c6287105387329665421c5506125c51d5d41c15e83a9e5c4a289f16626ca119615e4689fa7608598683a3e1290a142c9aac64fc8f85386d17e4ac9189f18a8e94f1364ecdb08f8c29889d05794541cb506d95a29a0f630e6d8ad1365249487350cb894b28436d9511a48c1853b1073142dc9d93a15e988a7a3e27650ca994f57453cb514f30247d0b27232d170a115e1954a44e87d1295c4db2aa434a28a3a3a2eca58508ba23e858629171711745d94b28e9d86d9160b745c8e93b23e27ca58bb18a6588b8b59432c2434aaa525a8508cf17623ad09310c29a832d2948c2341cca12961c82ec790ae3141a8a319e1cc4684d15a184510b5154a790d27e4ecde9792fa5d41c85ab2a1749a84188b1b63e8aead227c2cccf284b88510b21b4b09311762ba5c4c092ac4815a5b8f24ec8694f13a1425993113652c1cc4798e5141840c45589b5747d0da16e678c08c312a1b4598cf21a4d4af12313a41cbb06d9424581f44589b2962851711e47c368bb32c690704695349f93729e6b4a290d2ba144de8c526a19e45c919352c2574aa9374a447d314e513)
(k 9 33 0x184ae8aa42c5f887182e094f11712621c859423045988b4d43688f6ac4d5bd30a604ca822e618aa4a4a990d2341cca91952742168995508691a6189d30236c5487d276a68948609864f88392a1862549b053a6e98816e608613025244995330a23c9e8bf21a32c4e89b234650af25262816145c47d471864a49193727e4344a49d44c8391a5589a9290da0a15349515267845842c951233144988396e15e9d96d10b4f48d21a6697502a8cd14e4fca78b726a8386519621c4e93b226a28aa8ab35c08b2ac638932543688b8af30c1cc6688d1862a8142b993b2dc4f89517e524578f209aa2e31c619426d85589b90718e2ad352b40d2509490f22925699e16e48c1290b196555750c2a2e234ba8ca1864ec668d70c342c5f8a799ea2842d4512a30c7d01e92a32c4d48d21a31c5f89f2ea554a28db2a430c4990b2924ec918af181292678948ab36c2964dca18cb0cf254691864ed4510712a5494e19e42c658af20e31c9498a8e8b5))))))))))
(br 141
(br 102
(br 121
(br 87
(k 9 21 0x21a22e8888b8e924c5253d1652243a56b10d4e42c55510d4142cd29105292648a791736ca48db27e1644d8891dc33c4fcc516e36c898d722c18a458d74b436c6108b2922fc978e928230d510e91822b4428a52cc1668b93a136718458c10ee45ca08bcb2216e2c8bc9b620aa483c98a868544aaa1a49c6185d98145c95864a621929e8791712fa614619410954f45691d0c155442a921923842cc5491a314e918921a45cdb18118a948da29221a5047d0bf45c45cb307d4b46489eb0a09b45d2b16222e4344aca9166324314ba8da192749f624e51cc31255707d12b22c3187714111636858a1a2945f8c50ab916598598d73ec0ee4492931e4acb718921a4a84a9472ee7084a8978d70ee51c588ab5252705b9925244a8a48c936c3a4b317e38448c608ab0e293b0a11f1dc4787b10e5c43192f2966194608b2c422c62a921649483c9c2256288b194a21cbc8e907091d1e4388a51425989c92a5a85336cc595b10638c5f89f9361b64a8fb05730a2ee829521ae434a498a57c5dc4bb1e09fa1a6b8db272146718972bea385546d9ae1928696e1625a8c31392be5448692d35255c648e92524f4a391d4ac2b691855a9a3846489717e57c5051d2522569c86b957555174cc57c458b30a92fc6b9890c95446788706791610e598d72722725485491d25c4e4773ec235470890b3234c30fb0a54f44491d16d2fc2cc649362dac48d745c2fcc488e9f60ab57c5fa2e35ca38a6986144950b12d42d433d5b08ea7a4e4fb09b57c4fd1320a3124c4aa8b547c22c8f91732435c868c354447d2b2dd21)
(br 107
(k 9 26 0x1162dcc923a1343c8492222d4509330891b4488c50c918a548558a929e224628911a42dc8d0970be254ab84f13a1ec648ab08f1844893318a5284b89096e474888c50ea4bcc112118a2845486d0922448b93336c23e5496212124e5b9172221e4509490da244514c51d2124589331dc2246488f2ba45ca488d13a284559331223142dcc10ee2c43705889b2a42a4b50f21ec438e91121363888b1421624b8950b56242ad510c5266608a299219e2ac64a160ab2a485a2e16216245ca88613124a4748691221d482885116254ab19e4684848b15628a5485496a4448b96e3983245b8a530e6796b2ee4dcd590b2b619e5745b82f2420ba5aade0458f23b8c925269c9c8b547c282458c924642c309274f41f8a0a5e45cb3054a664446489522e2dc8283714a2ccbf26c628410ca2143b861092544388910b221a448e91926143684388d2a45282dcc11663241dca907728436c5f11e4585f83098a998524c51523245992a2a22dc58a4223a149504b323e9389091f16e1d4429510a54345991112a5a82ae51c770da49c2f8a12c46495112122c468b73eca3)
(br 103
(k 9 26 0x12e18c694fc21d4f11f4dc25d5718a0d25f834a7610e3ec9b8761ec7302b4fb16e2d53f24c4b49b256284a907d8e6624859271424ac5f8b716a4a86249716e2945f89e0dc1cc4d97d2d648c429110ea2443189318a2c45b8fa0b75144b88d0ea3a44892b24221421cad1421525289092a2fc7704ba1a21a7489130c0d224ca92422941425492e6d8b30598fa1265485996a2565f8548548c22b8588b7192868a088696a2383e91116a4a8869860954ac6d92e1662d4939411d2224648c30c61b894897a3a36cc2905484a309b8db1f621d050e21662a846b0a1662343090a28ab2842a9e20a908970ca0e28685196e21a528908b7254544b50c905716abc9411124a50b07d16a2148298511e11c2d53727a295270a49511dc889865d829814d5718a5085892e044748650ea23c4285896e0f436c1957128c166648b712651c3b88712e36c6192a0775e4648851863a4519392942c44ac5094636c5291226e15ca90971624342c4a90a21d44a8a52d42ae5fd6d11f4dc968a8a8e30c9489b9c62d49d84fd5f47455c9ba5615298a421621d42cc6905d4ac4ac370bb1dc1a49314a256a388588d16a2a55d0c536c25553244136548b710a14a2a4214b30c426c26d371523ec45054a6e4789f8fb06eaf8958260e90944e4a51f616e6499128e868324b352c25661446a3e1dca48a517630c971490a95349c8e91862ec598c510a1524daba14a2a4719b608526c6d09590d0a23a4858b30da6491d186294950b70c92cc9309b1122be9f947216908258db14a3a4289220b29628f929126214b55148b)
(br 95
(k 9 23 0x47d5312b4ccc78a9a82256345371491a21c20c25295224c295891374440dac39054e44dccbb3e21a748ee26e4bc3712b07547cb50a93444185d10e4cc8916a114298c30891dc3487909352445d110b74ac2a4e908524224c8f92b4a42dc5291f06e2b4298a9324970b70e23249085496a0dc2dcbc85b84547c28d110a516e4b9230f6688498612546bc55cd12220dcc384312e2d43f02396e2781c49c929146274b729258ca990d2be3254f10d246978648a60c555c344b7192618688a08b70a648ca9222484152a087b25e86939111077524c30b72d448ce9085325370228b520a3148e92f192294a92a21649090e272444868950ee1d2324ab08f0d6568909292dc5247095216a2a4e345c73042882a224b88b96e3444187b0ee22e2749325a055c6b3446492e9d89f89e4bc30d1f2d61923085494a26e918708a64e45a96605a86124cb30b24345188695610a3845a9a24842349513747c2ba5b451a523063845195329ea4849a3e484868e926eab89ba0a246544598b52ca22ea090d20a384a99374bc24c24c4e9a22d44a92e21a484c48e925222e5994a22e43447c95324bb)
(k 9 30 0x3845891e4bc17d731496244393f0e924c624748b52245283844d9666485d91114a2be9b89e0b3385290bb14530d2709325e958525110bb5945287125e24c648e92ac56d0b12911128e4cc909455242f95710a294438930a29c26490b38c2cc9789b2a42cc1cc8f25621cbb91d1124a4c48e336c04943468a6e1a242864a5a07355d2b05f28a9c89584a8973453308b12e6d826e3c95f28230c308ab0b22944e8b35e402612a8892d5e4a083f2569986911651c7713913921a9b94627e272a78db22434589137024a7e54c6d923192625572de2cc7d88312e5480b54e4a693d345110d236cb289ca8a2a4649891664786893f4a41528e97d2464e521023c4f4dc51a7624c2ca479290948c92be27aae36c5993708b4ac2ae398fb17c5485d9891dc4dcaf8892ca65c549392b624d731571374e5330fb12690a2e1520fa0fc23cd1222214348e611e6d8a092922455c771264e4c4858c9d9a220c5a92b2621a52107330c5e4951391061b8939f62425984a41f03e9089b912152c29270a287ea98ad29e20a9f86085e384224692ca2424aaae15286894a56444306b281bae65acb79753125454102b252438528e1306444a0a722ca4e470823a522548896a28a0fc55c3710e1dc598f2316252d28a0952479162be5bc224971062ae3b81f01f4e425c373162553315707d91690822d45434484a915d2cc2493308664899834aae4349d90b2a61b6b28e10896240dc9ca822725a86d8d14a4224c92ec2c41dd2114f05e9589c96612622d29082a562f85d4d12564a8418775e44ac82955166648448a8822a98b289d9523250d046b2e1a22f87736ca347cb7)))))
(br 113
(br 103
(br 81
(k 7 22 0x12708b18120aa4853aba112a08ae8fa44d370a112a5483a94a29e9582cd492562b8b1112154224651422144692f36c414a90b31924a83e92615a2386d94aa588c8af14b10a508954842c45789b96625421cc70754841424599215a8896d12615ea0859a562984a8238fa2946385311e484a786624e86831c7b11a4ac5895b0a663c5294125c2cc549210ae1265397e1374ac86852966254b5)
(br 99
(k 8 23 0xe108b136528971261d4a48438970b22e8294851a4a0825cb523c14a23d392922d4c304ac85285290e12228c8255411f64bc8e99210a3250b03a9052443b869232214498b51b63244794f28e4a44b8f61422944d8348f642ca710b27226c3d92919214e478c3232534a096d1c24485083582124c126828972624dc938651c2224948f61f4384770fb4b424ca507b2d4858af2a41a4488a129a2a45787114a83a2e1ecb595d13614e3a97910e1927d834a8230c5a888871244595390a1122a68214c92942956d20a10e9483083494e2d47d93911d30c528950e24485951714e2523d88742c26caf07b12a2245a8af2a4ad)
(k 9 29 0x11a4dc618710388a12229188d0ee5cca290726e58818ca752c384388b52549583d859a225f83b9111422223186512a21c468a726c244db0c907b2cc9312111a5145a8e121421448d1721a4648e8db12a41c9594a04dc7b325211222c43287109a1625a83da0e29449952157594a2889142414498a50b14a44889da7e14e4a89097e2525a8869212143249095a464324524ad11a9584a4ad1921b43b88912258c9b82c54f2c65386b2820ea45858a7620a3884998512a5295111a464898870fa6d846850c49a0a5145093b2822547088d1ec438711053ec284ba8fa13423cb10bf1dc1f49116a276529524b8415491861f4388db11a21421488aba14e9088929e41c4b8599372626243887d22225c858ab9362247d8c314e50d1708c94e3ecae86310e26c4fca529e41c4b8654c90c229c9c81a442a724883f11a2ae2486d3128b852a5a0d2908349124a814e88a2e12c9088927e36c5288d1452148b09515a5249691910e25c539212fc2cc4a9212d42b4528db14e2344d92611e24c25eaba22544a792116a4b44285297e8685885888b94a4789b14e41c770970ba1e4a71165ac918fb16611c2793710e2c445c6d8b308e12c478f611e498d214e1a84b88f0fc11634a5a1622685692209345c3e89b26e4b45398929a2fc4a88b11a328648e215c1a50708f1dc22e488fb2945941dcb12d4a91cc1e42542a5050f236cad0e114408a508b31f6428568ea1c24690d1292944e44496a28683895962464af)))
(br 95
(k 8 25 0x12f324a79372d6504b29712ba4e49592123208732486a2224e9488ca0a15c414488a51c45449312742c3248594f2662d42b92712a9f84b8ad2164e43d8b520a2ec498a545c12349c574868852424a50b12615c9f893a5e24e8b99210ea7864a662d4c710521a45c858c75b41ec23d051162343b8a319642c5a8af2a43d88f3024e43588312e2bc8895d28e6388592611e2948715a4ac21d37093073272598989161244b9290a531cc487707b2165484590a2725aa2e12e1928b93b1522941dd0b25e9f8214a543426e2a42ccb51ec348ad27e4745788328e14d330b314a2a48d08f0f61a4254a293b12e0d22689311a2d4b324e4b42d477093434434af30c2948b88b9522bccb0c921624c9588b28ce1)
(br 99
(k 9 23 0x2220c60ea6491e618d10c95043244e4a54441ec5f0ae1922229790e2452708f24c15a978a54149f82cd0517625e254c328a6446588916d222918b546406492945cc322252ca09a712621cb99375fc91a86034a2e1752b52320a4fcc90c929c978572d65b4498b553c18c829731f620c3a96b13620a91888a4e5783d891a0a28c4bc7709a256324539262b46588287d14a8b82f14920a2f86595e1961a52916a5485249798645c9f9054740e22b45999230c65a160c914a5483489c94a8b86587726e25249a8230c294af1454641442a5294bc5042288b25e1f46187710a4dc515195343248c8aa0a921c508c9116232538850f62ec6187707b2b5050c91d453d1109792622c4b8870be858a18ad3523249f89529228c57a3a6d83442954148c9996528a2724bcdb1231528b8a296a23a8889185295ec084996625e21d2d26e14f36ca30d114f3125488b0d217423d3f0872144fcb508695e4a51d06310e4ac869494bc225450a945d470630a123c52893152648a592f146858528b541c254828b316a514c3077027a6e2ea9183b8a214a28c1f1494444dd170334340d29b88e97847a9e29e4b45f0bb6042d4c090a24c7b05a8630b5166498c923c2285729e1ec889070b5214858cb574e1)
(k 9 29 0x4594f10e344a38a922226c445272564a44b57130aab8234db554635050ad1b649891849aae86848ca388d4143a89515a9081b64752f554868b1157444112a891924e4e49530a608688db21430c30d472d4256434708db11a21c54a5e528b395121a294bc929152464708770775cd332bc3d89d92f32409315736d2f35e52c7d88316a1dc4b9372bd3f0c329e85853cc291d1365cc4684995a6487b08f4446d937216214414084b3111047966166708ad324691431ec448709114a43248507510a4d82c4384c91225d9422d426c9388d111324a70ad0e12cc931811b62cd0b1292222444794a27e23ca38b51c226c528ad0b324ca925c36c82a720db25c5ad2326e3ec2c48f21c1121e48f24e26c389470be2d4498a718242c438a52722a4770e11a25245491114e61c5a9390ee48c5884b91e658414fb1924dd2f0a10ee1622684b8f24a46584b04d4445a8a51260c6a8a1d49720a4a4c393324224cc925e4e44390b2464dcc345c0a51623448692923a4444d9274bc5449320a20caf15242c7d89728c3845d84b8d105d22c8e88b8d148c2bca526e5fcc314624e22ca712329e43870b0a23a3845292a15e2b4708b512332ca90c3242ae865a1610b2c4318bb4fc1434fc2f92e14221ca38c115a2947092912922cc29172d6478a90850f61162ec8f29c284618e614e3443a8a50f6464a30711c23045891925210a858a9134146a79191626589d9051c23b9b622e0a123ca71211426189f8ea1b69686d94a22e9985d8be29e1cc9195226c0fa6d89a136428a332507))))
(br 125
(br 103
(br 99
(k 8 26 0xc626c284c92e6096ab842a824e423c53c8512255ca509b1c49f82ca9c94a8b8a1a9225a3a87715f2bc23a2bc9b1762982dc9f917324ab08f2a4484325492e655c14c4890a2bc7b15344c48ca9917117624b307b16e4e4c51215b48f83d8509360f62849c98525426ca51235d45a89c98a1928988e8570f6314899562e257c7496629e44c8e891aea4ac4796e8881eca91162ec2fa48ca914e2ecad0ea2ac26ca513f2561ecc92260f6628ab96e8282d5111d21d445c8920a47cc3)
(k 9 26 0xe13a4bc94912215c6b8a7136324438ab09b4842923b96215aa885591a21a62821cad0c61a4484c909347496849a9262416a538f6234588e918a2ac6b9522ba4dc5a8490da27e3498911a5142948b89511a57c4dc9b55c3148511707b55cc91491929085b51110e9c87483887b2445888d1922b81ed492a421c9e89b2e617c9896322e9186488e2ae21488a5a152538908a92928f96610d1e43488d1262949f8910e247c1d262a56126bc850a422144484989b2b4524708932d45b82d51d1621a45e44fce12b44151f1472ac4685a96e294314e92a49708b8f62cc16a9c9490d25097d12e2344449513924c4e4ad093224126ab9392da4fc9e9d20ee24cbc98910e0dc7489610d55cc90932a4254428c925a4e4708a915a5282d4951525e48996e0e2166648a91232dc898618ee18a254e91629095e22e11d484469450e64fc868ad11e4a8e122214a484e91621e445c9109cb4248c8e96a27222e828b111a474919211b410c8692122e18c829920ee3a5790499c2254648a508f16224c9c93615a8f89b91a1c28b87096a5982548f22e18c588b50b31264348886325670846a863a5492ec53c48838462922166498a115e214448c945c29e86abe4c4968428e912e2c4438c92be4dc52a560daa790d31e21d8d222594b09312b65449688f2becf882a3e22e6b88ba8e4fc5b84a85790a11a598748b31923884294a15e2ccc50b323c1664796229211e749222624dc7b0892dc4c4a494125a624a881b8f60e24496118a294624854342cc8faf2ab88b95f0c9384828648b3284a38a50b34e42dc2dcc92241e4c50c9166bc8499223a54509118a23c23cb115e3245b9521660ea2dc4745d162295170854ac2c50d0e1162888444b35e4b511d192192468e90c91d28b8649521762cc8f13727e5b4a98650ea45c5293920a2245487111e918b518a0f61525296205748cb717947c35d2d4848b))
(br 107
(k 7 22 0x11710523c36a2e23c898a51464ccc193707e558a4a3a2224152f12f17c57888a7e5dc2d54724614650c5799209c96e8285b89c98a1d5111172945585b91625449cc92a28684143a84e8f22442c5712ca162a097714a4744aa1a12a6493f29a21d790919922d4438910939925796d0a1314c70c914232ca9)
(br 99
(k 8 24 0x14722e54ca09550ba514939a228c2952323a14a4789d1430a193f1431415955f2542ea222245d54924e1d25e53722e2ad112922862ecafb124c41c4af1434fc0c29e93112a9390a12a0ea989414342551d0b70b345c3197f1274fc388c093654ca384aacaaa810a4daae15e558634841c4939420a129aaf91d1435d45792729452445c85514c906b1922845795222e17c888b71d20ea12aa494d24226c528a132489850a8a10e284a48e910629d1d30c30cb2a3e2be47d6d09f93728e648ab24e28ebc8558359429c80432a54f2ad6d09391e4e4c323e12b1ac2bcc92222145e4d10a9164c49392dd050ab0a52a42887527e3a4c5)
(k 9 26 0xc4855855a2e2cc29933126254af14e1c460855d0510a18c908872665144a9922b45185789547c3245994a093414938e115a28ca9a7207095e2cca986312a97af220a47c959532422424e45aa2e23e8888697725645d370d14744e4444d1089272c79230d154c24d2b14548438857a2e21d2f01b93945c690aba22434c49312ca5049594514648c9088724e16424c8914a1128e92a11e2ae578a30be2568f847a5e5e4c906247722e13c2c95112d34434a5e324908c65b8709d207e0ee3042da2ed494441746912a14e5284b9264e45692319257d1725a34423c2f9391924ac868a289e2ccb71171c22dc4992b51c1264b50d07e5fc5098112e55cae921139344a48871d25182246496e3844e4748892924849547c45c7095f1cc12734486b12594a09710da2cca48434b348c2249314147c52579068a92888908d227a25e688f22425252b0b32227486884992a292918b50954842cd271111c49c8939561d23b83b94a0ae1dcc51390d155cb708f24e53a2e21a52490889324af30c548294b7105434c7a1a4f4a688930a4791111a16e4b94f2ba22c59868a4624c15cc308b51c1dca710e26628293a922ba414438a50768f847c9c8a4a3a48c4596311f514a1a0a5c5211410af1525b89720a16a23a908ad1223443694550c25cb32622941525b8c64bc2c4730c5444246549560e61264b8b70d2618588b71112bc790b70735141ccc30b5444514e128e0da558914e51705392e0ab45caf28a47c909233a424c45d114fccb))))
(br 90
(k 6 25 0xee858509661cc4b92d33c8f94716e20c28c5f15e294478bb384979111961224980f6638e9162838cb1665c4a08b71264449090d14a6185ba260e11664350b0e23445b97e14a6b889)
(br 112
(br 109
(br 99
(k 8 27 0x648912ac5d90e1dc4aa665b9230ea14c32c4492615e4785d17610aae86588f244214c909d3146105b8ee3d848a7220c2dc224cb11e20ca912e1561dca10771330f6574368631564c4498751924a45488728633c47883184a30772662548c8a52724b4214a112e2282788f0f6156678b72523244485190526632c2788905e5081a5052a47d0af16e1ac3b95f2ae514218930c910e0ee558a608690a8f88f20c4888f99647448c415132524c49e94523a32d3f13f22651d5d08f1965190b0f64581f4ab11f1965b90b1528382846308f0d657854a8a254258430f62524983da6e2ec979332568b80a64a95e12651883176284a2851a56174122478b74148b8998f641cc3)
(k 9 29 0x74ccb26e474528734cc598c332a1b44987b149414b289509d29658cb282950c6049c96130a5e48c92d1a21b5372bc2bc8b13d5142468b93753c1cc3b8b12721d46194601b4a34bc3b8464cb11a24c4a8a14ccaf286a3855c25c8f24619699a2e9f8ab86b1171dd2b1330ee2ac458b328626e618598da32ca3a3e12f0a54cc4e8a918d3243d8b30c683345c9312e5781126186b2bc428b11241dd4504992e658c68a922c5583b9461664895a1570974f48f9190a611c9193f2bc9b8911561f45190e44c4188c82951912e4f44a91d28ea284289d11e1252f09712aab87d08712e124a90a90a515268a5211212a8c8631864a4af0a093f0dc8b1052ca5151701cca55144188b4e41844488328c25eab90d2ba1a4a897130a2ac8c93914a25412837624b70ab0d247c284b10d123a4b8c908b08307522cad12e28cc325611e8b82ad4f23e2c45491d32c54c39a7e29e4fc8f96f30628a9596e8380b74dc628bb1cca98399560ee2192d10aa08631261ec2ee3985148f45c3a85710e1743c84316e59847a8611e48d4f1374ac89847a0e15a2a4558a612a2a4588a116e3e83e84487b2ec5b89e29e1928992e0b355caf058a8a51c3585592225c9691110e2ec2acb715e0a914d570731dc4991610a2ae2cc7d28e1d44587b2561428389728ccf))
(k 9 28 0xb315d1662664996b1a24dc23e549563243d98e53cd59965fca194726247ca793710e59c949531922e8658ce9525149b8c910a8b868a2210a458629266144b88525a6388923e4dca78b10fa59cb889511654d191171524cc558c53a433c2791109b214b588b9111262acb393f1162f8872663448f8e62ba25a9791930a53c999470ee59ca98d128c4dc504cb0a35acb38d129e1968ba4e20c232638a921a20c9b88709e54cb289712a2668b8429163242ece923e2cc3d852a225f845ce923253c8f8a310e22c688a92b433c19e748c7434c31734acd194b30e45845a2e2449b8bf10615214a2a5171ccbc857a9e5742a5230af4cc6885292e2464a855c6199667ca992b1d213c4a86895e4cc55a8e2269f8c909989722618c9194f15e49c4599630c3d96e19e2566194f16e518a685d54930a192c5a7a1f48f8a10ba3a4429052f25749485745088b2869498a1161748e91f1963448b86596e30d4508ba7a5285086798607548d4914a0d26584aaca47d3931c2922bcc718647c2146912a4f4b58a4a5210531d5d28e2ae858aba7e2b49d8859962c51941c214638a318f2ae4e4a28a119e6191f27644c5f93f1a22ac8f))
(k 8 32 0x5b49986486d22c22ca99611364bc9ea424dca39232ac1ae908ab10e504539672ec48845a2e2964193318619e19e8695518a3685d8c32fc2946b87326e47cb88832663b89b95b07335c2b43b8a728435c8713b30c22d5f12e2fcb312611725cae86d17653ccb0d708b294a918127a5b4a09512ba594498599964bcaa833ca532422cbf23e468544a52ea2a2b291d2624a49ea2218a47c3196724e4dc294b32aa24ca387728c1364a8629162a43b92f05ac7333c9196623e9389197e1662449097651c55d111064cd3f42c33caf2560c318a29c3b87d484c49552ca5749993b28e19e484999492aa575171891b433c9092a22e648970559164dc919672a2554628c92565d89497e4fd07067a8219e86a260aa99212a6198541c1a57d2da5943297128a44c57cab0e22a46294725e504888cb12621cc7))))))
(br 93
(br 125
(br 103
(br 144
(k 9 26 0x2921125b92d1a72a49f91f27232a948a11a224d4929a45cae93927e1712a54f23e694468124da871474a68d12bc2a53111d2842dc899892f45892a23a44d6d0a10850894dc979311624e418c792dc9f898822a7a47c22d3f26e5484284294f2ddb50b697a2a49c88911d6249893625e53c9eb1a2ae4fc8f94f2264dcb1abe54c634a68e91573b59503490a1cc4747f19625a3088995a1e94a12a4dc9f831d4f22e5a49f85290a4e5a52c644cae8a6a924a46552d50c2544bca531615c3c93115729e5bc21a3a14c399132da286bb88eaa611e589ae0f22b4434a130c4fc6b985544e92c2214bf97926224ca78afae24ac55d772a64fc9795115f10a7988bada4e42a250a9a29e5243991310e194978d74a42a44a5432a23a4a494d4b457c2cd1730623a6b91332c2be94a3ea284282f8469495f45c4a12da1ae94a8a15a6888bb1e10a9188eaa215e44cc908d1945e8b11b45b4bc84b56118f4f5892522c2d295f089544ae91f09510a44cd8a621aea498512f0ed0ba42a8a11e618768c32b43b5392d40b48ee97a3a2c22bea2a6e47c9493f11727ea18a1a722724bca191d30c2565251d6241a41fccb2926b851435d494bd5105ea924a49fada15a2928e96211d4bc5692923e4fcae9392a505)
(br 90
(k 7 25 0xb34e4499421f44f46d1a2354c88989223cc2952322225e968bd21a10e55d5d11725e5e48695f0bec189491213f1b45e8558ae0e6c585ea1a6b8a192a1c250cc313d2f2a88a2894a7a4c4b69512f2444c78b99372c663c8892d4ac86a3a2a62ba5e93f1ae4dc618c721a17a4b51d44c0935151d2a230c2a4d705591e7094352445c1229191e444658f30e244c224bd21a2be6189694a474b1)
(k 9 28 0x12b292584c295d27e1b4af992384468ed12e244224ad08290a2acd10d12bc12a3189128422ca89d210e126428d5091234b30d115112e428a144c354514d1091384558d712f08d214a1163077514b995b2a6624a895f25e4fd05145091384b306195a4386895344c10e599d29c80b7214a14e468a1a15621c5b9130b72be9c88fa0a0ed23e489866384348519645c6491f2ca1222142c8c728a28a829130a134254ca1a1a30a74a7210d2145b91755c10aa294d0624bc8294335a24457c3c92a684112d0a1a475692e2528a4844b125e8b296d29a1742a8b714a1ae44d5d34a434688952c454c384b332a6145e8911b753c2dc70aba12aa4874a861d24dca68a54ac3a44484da3a344489830da30c4f5772ae524c704890a6b897a3e9682944a8fe27e8291323e4dcb193121a08d55c21c85226ae84298e2ae2152d0b119416e63a3a16e4749e8912da5744d84290d162898594c721a1dcb09432723849f95723e32c594ab8cb6f4a50730ce124ab88996e21caf0cb13d1622f4b74c447457a5a08ebe9490e11563688e842a7a0be528c4a0a4344155d29227ab09920d24b42951d08511e4b4368954f4c18509d2122bb88b850a3a2291324c45c45ca792f2a64a4b72264c45e89ea7e26e2f842a92434ae8c725a5f4368cab48428899232dc45ced25e24455ca525a6b86b8979051ae2086b05b8827094308296e8e89e89f94ab08384b72b450c9516d1532dd1318b3a44148992f3425745983e9a25f55f0cb1b4235490af90a50c8b8f320a28457ca508538445ccb08f1c4255b132411a3689105f11764c852262dc9312d11a09228644c8716e18c5287495631c9690a0424fc2dd2f24ced514a9)))
(br 107
(k 9 23 0xb395227e3194d0a11dc658c11121b5211c22a630620a9793f2e25552329a15c468cb1825954912f18a6184bced50427e76a523543b42a63184f2822bcae88f10644c8296e1672a53f16915e529491aacf95715e20c3387116232c5b95d1214fc2544f11e162948279aa2a223d0548c1da978ab9370ce1c4b3a46354529865e8249291492d4528ab10e214308711222bc96894a7e888909130961452dce10a925a2f438895294588a988d0c682854afa2824bcd51831054bd4904796e28a708709523545d0b717a2943f8b10b72bc659da0ee384a492d2d25047686d1562f45719732654453d494442a62ac969332dc369411da4dc9f96d18a244a88a94e429248c5287116e384b2a5e1368897718f2720c4bf84d2249b986868214571212dcb39a710e2943f85f2ae4587091118a48a722c43388915211642876ace10a2d4a11490a13b54513a17a1e4588ed1c4604194be8c3175210a197a24e618b13042c4478a10c34bc9081fd1113c4bcbd2dc4bc0ee888fe22c548bd2942a45b9962722945b95e043a5e16a888c516259c4e86296e6193714958c7688314a2d25794360c524485892824a493894921121524b50a96442c4c10c1152489831272c6828608af292cf89f8a0b1e9ca468b83f9231124740785722217c6a96726e50c2f54f27e10a4fc5e89513a8b85e8852664744b15216a2a44e8a50fe3548290e10521cc50c52acc7)
(br 99
(k 8 25 0x30cb2a7aa7a3a2acb288719629e5e8d545cc185289ea524749687d49cbf85f12147c59c23c3fa2e7685494f504888619273a449ca304292122e5cc99abe2f445c6590e2aca9830cb718a8fa0a127186af82d4c329a4cc8694f2624788ba424b48895315347455aee2622944dcab91758c8888ba9e18615228c9c89d1d2414ab90d49d8f23a10e45c4f0a54b52309697a1da2f4c307f2ac3545f1232944b51118a20aa9893a3e48830d051462f4d28871aa4f4a18630c304394f48c2c6479866bc2b863286ae90d15f3545292b49c8884f091a6e30c51a3a24ebf95313724e1fc9893d23a3b46a85714a0871fc458832144a827a2218d1726c4c49e89e859c8720a918a510557d2723e11724652a42246478aea223a53f08faa644513)
(br 91
(br 139
(k 8 22 0xb2a0aa7a422a4a9a3a2d26583fb0e50c53cc7ac61aa63cb2a621544151113d07f4c539044ad21214c462a72284c30cb27404f32c60a3a30d45097a3a23c9189d2c62d25948694129a989a914157c4754509531557145262484ab8a92d42624752131a154588a910e274474324b4aaa4e42a890b0a314af15741453c4390551581042a724bc5148295211e2bd0d09d2c4214371391525a8bd38419630c97a421549885e9422a45a8e128a3144e94a1651fc578c31622ae2d2579822722ae71a5e1421b8ab9a215e5e89193a1425a8cb49c4444446455757c30c4103b986508cb14f2f423cc591212623c830bd4a46281dc8f17a708709a72a55d)
(k 9 28 0x13727a0afa3a9b98f0ab4152130623ea28ab95f29e474f312d2824a5b71231e69883e94125aa983148f953484a50968795c4e10909432a24e49e94d25a58cb29454dca9ace2424b46309cace2be8292128638c5193123a26c9e8634ac48cb387f1e6226a7a1a09ba9a21c708b51aa23c4dd051dc348592ca444a19231924a4a085055f23a4a486a5616aa986309e6192d252519294849b8772465e43c8429928e85f27217a9888e9520c95546909b94d25a2c43c8909928e90e1aa2564d8d15144846885110e2745a868b125043493925260cbb93130c242618cb17a528294a928a4e4215a115e274e10a50c92f2484e08692528e9a11524e5530609a22e2909292721a4554af1214142158b153514384a28932a452a6623a20a5146a8b507612e7098f136688c5a7223cd08af44c2f41e4c931437a07f3256714d63d69282214528689c2282384be9552a44dca2a5a262654828c325a32aa69b76245a8549792c2624a79451864b5210773140a2b398911153c65cb3ab65bd390bd26656c619131525047083ba5a2d4db9452aad98c49b754d0d0429232f43c9371862745a97925250454854a7226e8285a8a910a444949412725a4d109318626c659572caa28919c22d2514ca8a5157485331711525a51357d2f1690fe2bc9c8c91452ca30c969372a250cab92314560c11a3b95e868870af2f4d188f23e23aaf8869690fe57ca2b0a4ac4e54112322c79896a529388284e50516a4853712b49c4ad4113910e5494f1274a44ad1108f60c4dd230d10a2a264855f36669ca199b18f60c1fd232de4ac8b0a92625150d0af9a22746294521a322a785a97a13ce11211526249693354d5d))
(k 9 32 0x8e926a28ab16210e5e8384b530c1624da421215f4889a150c514c50a116a4882e8b118660c8292f1da60876929162274a48791969384992727e384890618cb5a4a513101fa2e1922f4438c69f98311e3cc618275271e6b78315174dc242528a917a4c4415831d222e79abe07f30c4f1672425c4d795f25a5947493727ab182e8ed10a2ac2cc8726e3cc65a3a17c3cc5eabe354cb88f10e6257d15a674b692708e9925489d16a22e4fd650d5244355391571d2274a510a16517a798a30c630ced167166b98599960a2a892d4bc57c649312a22cc5492747c286988b1a3e8894e13f18357c9490d20a55d271d228c8e854a5e6042f52d12758c9992148c8985985b48295527a4c43ccc92529fa4e1e6888bbae20a93cc931234749085e98614a968a688898695830d273443ccaf96920a30c768c912312a41452916c1823cc34342243244c41897a06268aa21da54889898aa2398aa93a32ca78e105e98f32632ca91c630cbe9112be545651052221828e98a10524c718b322295825c9343419c3cc872943cc828ed222186958899264cc2c4d14e4314618a515214a5589322234476a5a0b11da2ad1d2724c4af8c926e2a42ccf30a4937474299551c617c4b8b32ee53c7714e18a48c648ed1e6438324934ac13c958970ee6193f4852f028236b1a166488a114a61462824ced59c314e114318682847ac69c8c938655c12a60888a0a1da9c8c90a92ce21c44539186aa8588c93843058503f95252ad22744dc458918a6916a78afac66a4234c525e0665984796211650d3111d5f42c4a1062a465584c55f2da294f30a9274474798ad30c2868e9234152145caf)))))
(br 121
(br 103
(k 9 28 0x48927292354c297131e4fc2f53d53c4382dd4f5dc86857927116cb8772fe29eab8c326c4b8498cf91e294438a325e8f83596a23e3b43b4c348447c5f08f0ee6d8b98730a527e3245b8a334e5e8530be2a66883fae224e33833b2e17a4b84799712e868cba4210514a53c471dc2e63b4a921c61c21ca92de4c49e9971450fe65cb6a7e5442dd2d2721226892136c16e9f89e89816219949444a99452d6226528c9093b2e6acd185f2a662c9093b34eab97f05d56c23d8733616a4389688e14a868772cc06491115a435131854111126c26c68aae2265a85494a5f84f49b0bd2c4749052b635452896a1a1665a8db1312fc55c969734bc0b55243b9662fd392422dd230b71454fcab9271424ec519511132cc6a85751334455c689361b6968ae92d22636c2727692d1521b6518891a255c912f425a0db2a468a8a465131aab8849c549365149691f0ee1cc7493b1b625cb89162ba5a86d89fa8a2f4a50b514a2444d9632ae4b44593b23242c5157106d49c87131105344c31451d249ccc9652222f4c698118636c5a868a5a8e89e8b323a60c244c32225045f8b508f27a6882ea5e2626d9055244e4a284e513544216a29364b44e4571835244451d0da30d0d0ed2ba34418c1b52f30c26d2309b2a45a88296e15f29457c9b4745448707724662c8fa322765151348537)
(br 95
(k 9 28 0x1dc4a8689822cc4149b23491344a984b2221c22445d13f2bc6a55d0d24b43447b1622544ed3314aab89989791355d210e12764845987b12e294b513f0e91c22c4449192724b4b506e1dc870491924ccc597f11a44c529521564c40e12cc931525ac6485a90e9d88694ac381c26890d5441dcaf27e21c4ec68b0e1665a85a94a8f87089108991f292a090d27a4b4908af2a21512524b51318a5b444d3b122ab931184245a70d117c5293336c1c22920ee9f8955046116a464439c62920308cf9a22b91f2623a489aae4cc5291127a10e4ccdb2169f84f07e6fc5c52f31e2762a4a09231b610e3452f14a64c7706154cafa9e2a64742bc2346487194a2ad2f1510fc3245718721c2445f0a5314db097aae54c8691121698824b6e3444d94e156114628d5039952899111332141b8c10db2b42f82b9461464e86892a1aa59868a3a25c9084ec9c8a32346a86d9560a92ad3f1494bc36c9716248870891152438588214e12222c5930be4b41b5511aa21c9b0e123e5a84ecdb29c57c1b69d8908be53939122266868b51334fc198e30872cc888a92953713915e16612c4dcdb4742a48f25227aa0870aae15291836c9110a254608a94c436cb11921924d8aea22137234708a921626c55a1a29e384548579563b8708a924652852aaa24d17)
(br 91
(k 9 32 0x4f423c1f4770608c91a22d55f2c64ed3736e1a2a782c57917c23d8b21a315130a290a708a12221c29d8550853449691e0bc2844b8be22c4647d0490e698847b1a27eab9331466d85a88525a22ca98c55bc3846d87738c90857c152908909823e96927a38496a6e0fc6d9533124a51d0a90b13855b07f29c27e2724847f0aa5440f90d1422d47192d2f48588d0f20d22f8b107e54c4e8c52940a94fd3713f304514c53165bc718a716a54c8703ba7e5bca78b512e16a7098b13d2ca47852ab629e4a8b112616a8883f90e55c23d4513123a53855a4e8b8bb83e8a089d0fa708a79166d8529621b65189da0a1529395d16a3442be9b9552ae54c4dd7312a274ad835866284214e114624c504470db21c9f8a515753c1dc9f95610d22d8b13723c2f4b505f315130ab24e53857c4785f44c5292e8f80ee8f83b28229cb286914255c8892d13a2d4e5a6e54c3384721a25cc593d30e5bc3184f13745c68d2718f38cc308f1b60c35a453ca09271fc9695726625c57c8b47c25ce312748caf09311e65c6295f12d282444b288523a4f45e8b518a9b92709e91ec589393f414518869212a689857d171a22b62387e0d117c4fc4f17a5bc17ae629c45c3e89e91e5e49895f2460bec88c518f4341b933146a788b8bd2bc9b)
(k 9 30 0x11119222e4f53b4dc6b2222841f93127a53c57ca786322261c3b1362765e94a26e2d6a98a327a26cc309ea9e8e88e88ba6eb7814cc323c23c5729c1121da479363255b0428b54dce1145064a6230cce93316a0cc9085f44d8ed1925dcb18a533a9ba8a2daada2e23ea98930db4ec9698f1c29784b44729a4a4a093d23a26cad92f0663849b93b55c29429490a8ab984b857ca74dc498572ae56c4743325e2da4d84d88e38417a8b91e5982cc484db0b325e8b89b29cad8e121c4845295716a514b68909664753f02455d11f54c5293d10e45ca70e967c2f4a93062c43452f27e9381495b44fd571424449726e12e5a8c12722a51725e53cb99c629e4bc8b90d1b6919130bd1132b62a449d57504b58c315f2264bcc783730a17c48c8f08e65c558ed10e4ccb8a9e27e49d1f14129e08e899b625a48c559392a28689194f04393336c9f8332ae4ec598ad15557d1f0db25c544ed30a49c61aee12710e4bd4921a4cc239a329c0cf9b69c96f27e4a4938872ae4f4918b153c608b312e8b84b84b94e21c2ccca92d3b44596b09745c45d2311911c5585598644d2117312349c5c54f14a2468689183e2469089390e6bc6189738caf))))
(br 113
(br 139
(k 9 27 0x60a3a2a448448a863849c8548e120c3051109c93d0f2a79272b626c6186089b1863843c981122182a48b50ee4b8e1a8224e2d49ca4612349c4bb0e41453c61a4227238493a2223a5949195741c7f0c31c20a920cbd16a12e588439921064a8938e11862245e9070ee254b709b1622d27084190e16e6186192a25288b2216a5149c891222a089e93931e604444911072c449d831c29189d89125216e9c8a92463049982698650cd795512a6d8a28ed16e9082749724650d0523c384484708852222444b8c91364f4a4a9e9ba824dc25c7d0e11e42846712a2c4638a70961dcc199f013ca118c3f8278960bc9b2d65dc1fc538e61053853b0a50952dc0f82f0fa1fc63997152418414e148c29c4f5af49c13b25c93b5e48c8f0449491624b93720a48c5e84b91e4886d90526e41c658d5182574468b127649c3b86d93b2ae31c5a8a525c9c92312326e1824d89713a31c5a8e111e2629d9272dd874fc4f421c574c30fa2224890513f3b423cdb0ed19213a6d9c20fe5292e2525a853a722a4838304708c925c9489e4857f09494a15a66c45815262a290a1749b8b6a72708950852d44e8524e116aa085a854a7258871182272234d509c9c227282965182918468439b61c4538d50a92c44a89d182c48554a53162464894949c384c49921c210e60a2248431c1dc8714e4c45a9271166585a8c914a3045a48508749d1d2fc14a08529421ca93846585299249c385112fc318a116d29c5049b96a15b384b714524e2dd1d0b48fa49cc113926c475210b730d2f)
(br 131
(k 8 24 0x60c47463857a4241859c8ea9e4645485f27223c4e52748c48d0528224649c59d4f28aa485b82bd210c953c9c94111e918ed21c24e918c74dc4b97f1864746a8bd12255c5187b0ae25c5a94519221d6714920a544a2b1e12a4f58514f44cbf85f14a9d85dc4f523322534b58919865e9051a248422c5ba265fd5d06890659464945226484829371512768e89b18e08f20c9b8bd61c4ba7e05494a2868e82f98e2f53f25a1423548287f2ae5ad2102b92e4885bace23abb85bade08e66c1cc830fc28a2787f14e504871515fc4a411c53c8307e5453b10e5bc9c9211164785394f4dc1fd2307329ea4820d3b30cdb)
(br 151
(k 9 28 0xa314f4ac70a6e2f2688b51696244b5232523242949b92310e9c88e8a7ae62744392b36e32cab8b38c913a1ccab9391b69193b11d4c42fa42062d67242b99970cd3f091a3a44c5393b1c2324688771868689089b9514e42724a8e117ab492d1231c26890d14f23a3845892d5244e5890688792825b870a4629d730bd1663485246a8a51426248692d272918c35b40fa5b8c31a24485e84e4bd3043392b2822749685e8da26e4881dc96aceb68304b72a2ab92109129cdb0e14a4af0b70af30c438911663848f1391624fc70817c34537272cb89d16a1ac7080cc5f25a72cdb87743463c2f1b75444796e29c9b02f8a336c28c7316a4349f8709b665d7321a4c4608b9a720facd94116a344658fe1dc9192b24225a16e4a5132c62c4489212764c4594e107f2f4282198d64146885b8ee26caf06723c2bc8716d29ca90db17124207f65caa99f475373660a52423f89b6244855106da429189d8cb2ae4ac5f09b1b6db86d92116a474a28cb18629c4d8772566dc5cd2d27686891a7e2aec586d91ed7853c36d712de4ecb993111e59d972526ccc490d27e4e58703319610a3846587d294508ad1374c44a8998b51a206cc18c913a4b4a2a2661c4dca30ee4745389b93608738498a462466189c91e1869098e1953440ccdb28254443844d654ac2f4a711362c5353f2425242dc4dc909b61b65387b1225249f8874ec384b30c31412dd872da48c47a32122324608468c92a436c7b0c946421d05086945042a6621c7b20a30965384544609392423844a8b32326a8b116a5f80d9490c729250523186246055c335cc5a9612f2a79450be23cca96e1dc61a1a2e6599291734fc9d85a97e0b318c438b7186538a493961d27)
(k 9 31 0xbf2a20c22b86336ca693b34e28c4d9430fe1921922a416523a638af2762cc3988327222c85294234c115a6d8a11961dd3f0bf15122cbb93b0fa26ca18ed21c1131fd4f2f414cb10198db20a1f4908775cc2392323a44d712d263cb586da82514968a0b061a29e8a3070a9e9d89ea22142958bb8fe2262bd0509d95e9089689097727a4ed6919270417829eaaa4267c899052763846895e5051d04ec7d2bd1911d15e36d434dc12a639132d42269b84f0ee4143853b0e11cc2869ba3a2d453d290db23a438a359c44c832dc16e2f4918b527615ce10c710656cb38ed44c504af1221dc14cb123c5442825f9232763b431cb738444cd104f4742dd21113464464a52ce50c7b14909b83b888a662b82bb7e61cb588b2ca59c6397e69c4fd7736c5e8354574a4318554bf21c4dafe2464ec4dca1a3a444bf84692210e5785f8f64a44794e0792565049195e5449c8c90af4644b53b1363845395d2922f4c304447089888e9b62945a9651525347095d27228d972824f4c190512d464484a7a761311c24b4af14aa8818c3c9392bc6495d16a6196e524186474a19b61552868ea4216e16e6da7622c65c6d2ba1b6a48b322643a6e69c47ade17725c5052324244c5dcb596914a5146d9134743f0af0948a917a21c5992b4f57714910e17a4a85eb1e55c21d5d0f214e548689661654f45291d31c2ae5bb3e18659d910bd435230af25648d4105791d28221c9516a514ae8e11921744fc8f4ec13f4a4868aea8217a4a96e3589f93b09116e578870c130c478972c431e4a95514a354bf96f07086914231ea4a461dc488973065fc2dd4114a9e8b323a4345893b1ec4ac86a2224618e384872fc4aca316744d27))))
(br 118
(br 109
(br 107
(k 9 30 0x2224a90b18a3c8d52a25b45e97121a6648e961312504528528bd1623153913938420d29242142a284890aa78488a12da154a28b11c2414908a510a2f43849d3a450c5792d29a614858b71c21224284d15d31425cbd0a54749485888f20a314b0a4210aa28ca0550912f5390913a4908290da1d2508528b1514285290929e83d95111629c518850e92846187118a2343a4bd0bd1fc4dd3934e1061f83f83f9061a4748c713a29c57a9e11c142274a28833a4229052de3545888d18a558bb8e955c514908ab33c314a890b4bc3a45187b1aa4bcaba522985292d18a2344a87490a25a348628a511a1fc48a4625a9c848a2e28658833ca51425ea0e10523c308ab18a28c4bca70bd574214b30a51c454c7d0bd2c4b88d52428c80a6c2965214948b294a5b49696711e0a72144a94105d23c9493953c5cca1042a7e4eca79211663a414d8511e28452a7a2e6978624ab0bc2ba20aaa10a8b84a8af24614c5183a12a342429412524e4aaa0e08a11e5089d92d27a474b395722e2dc7090a2865b447a0e42c97a8a25a2149d8af05e254e09210458875845b88f50ca7a6e0d2294588af1568c82093b11a31c518b38a11fc47847a5a06910a5148f27e31c3f8a541c4fd1920c1fc438ab1d241c398492661b4c288391e14a4895d2aa284bd09997a0a61f847a0e0ce9693713318e0664892146414d570870ae178438911062784294606620c909451463f8559424bc4fca5314a9)
(br 131
(k 8 23 0x6083f8a524631ca911d12a3e89d1a20fe2ac514a52444749d89e3324ad3918612924c8f03492a28c4eaba28a2aca695f2522745495128423c26e47b1e6dc338851a22a4a299914e614958c72de4752d048986304549852564fca797a0a52accf03994f3a664541232594508a0a5228a608b293b4f4304bd048ad25442acc50aa6545ba5a5a42394f23c4396f27e27eb986a9563565289d9222768284393f11e0f9512ae5fc6249711ab389f95115213d1d0cf2a23a496a562be3fa2613d5a42a53b0c14a4ae93924623d17)
(k 9 34 0x13717a1c48c88515225a28ce123a24c04344c3989d2ae0a9124868e125a4641291e48444ca50e14e4485310735cc1f47091123219c529310c60944b87647444c47854abe18c9891d186384869392664b5450908be958c74dc44cbc95717a2be579112a62c2a19890e14649893b2720d221c8c9391c254c465430163448f23a0fc2186314e358bca266ac8c92d272484dd96b31610d17d7318e9b92b08710c988e121658c3191d2a650d4f25228cb70a71fc598338aba6e48c2cce105291d59c7098e53c464970969390d6b397318a61ca293763c29d2116d18e8685494509d1734a48c8bd0374b4638545134cd6714543423d390c3484218631465b81451aca8a2667cb193b08f13cb717317c5888d09609708629cb71ecc389d8e62445189312d30cbf85316648d530a72a24849c8910a61cc468a31262cc9ba569781861522849f8d544c21c690a2952a090b2725b860a624741a4628a11d22949c8a29524ac579c214c344a74dc1f8931661fc470504a925a5742a4e12a24c48e945222284218632469b8971623049c86d13a2447483f2521fc298a72ac28a08761ca944c5185496655c23d3115e2ae5291d0872442dd2114f5dc57c670a515e4e4b290548c2982dd131ac558a292e10e6385488c92a2949088ca0a11e4287902a4ad2143d8d112e294d889111d284579312220e2a88bd0e94b48c8aeb1a4344752125e898a28689c29ca6e26e16e4387f26219c4b8c70c65dcab89ba5e1d25994312628d2b33c11d29c1ec9110a3193311e15e398988e114a91854a4224c126a289c89c9c2578a292e262908b11a226e8e96628615e9894518a2dc9590b15211cc107328618c18d1d023a9e988a5123384958931e51709f8245311522428ea9e1cc4786389716670a2e4b4b98c322617c83)))
(k 9 35 0x1691450fe25a137284968c90e91425485594318631c45926958aeaae48ccf0c31224784599618628aaf8cb23a284439132deb3a0e20e216938e11624c489a7e4ec2d231ca19231862beb38a514220a658b141c8988989e12741d3b1074fc988e12a25e833c911865149591312e4f45883e8cb2dc2c4731c226cd11665c4a990d0a299e2d22cd1d2622745896711e49c70a2e06791729a25c4393b1968384897a2845ad3f4f4708b107d34433d370cf3a44fd1310b23cb89532564354f0cb0cb2944687b11e21c5b8c329c475210e107931cd985bb062ce91a5e1965789b85eb1e26e678af08ca762bd3b24e414b78cb2224c4aa9510f20fc8c8a114c33cbd13b4848e8748911943a45492a1529e843a862c2ad83291913b484505611514445093d54d3f09e9194dc9488312e5985153b0654dc8e8a913f5843f92959c4843f8b30b74349faae21a2f44652730c4fc155644b10e66bca9847242a78588911941422a490a9e4fc9b9564cc598a7a460cac185892326e4d89bb0a083166488a13360e62bc5084190a5485488f1aa9082854324e2d47087927653d230a91332dcab0d52422a5290b34dd3d0b127a124509452423850545c1395f49b84925248455a7a32c4e8a9091414c70910852a46288b92329445d8d1172bc49cb11461524ec369991462d47492a55c658a10ca92a2ac6296b30a5cc6596513d2f4a091920a4a43c8d51d22856923a22ea282a4bd1d2638639172742f45b8c31422948997f04733c8e8b115e968972a2838215452a22f4968c7242272485374bc2f40fe4295216f29eae88691e54cb528a27413d2d0cb17c0bd2a54f2fa2764a90523211e5597f11617c96a4216a83818d214bc4f4c38a9136434918832a6598548b391e3545287928a12e978ab2426384eca92622f46589d16a6241e52108e4145592f45d0b35c10e4fd270a7474579132562ccc1))
(br 112
(br 109
(br 162
(k 9 28 0xad34496933116224438468329225884514235c464c30ad22e4b8652b44789721a5044584791215aa6857092174618ab0ad4b4438d708a308c90a11861845598a0f233822c9129422e528c31921b45589731c1744596e04191e5249b8d60748b93316612223c7b08f4ec0fc8911a09a5285b81291a5685b8532562b4a1126548348771164cca693f2562cc5a4d72f220c9485b9420a923cad1261332dc6b86d29229a61a3e11e6893a04395d2921fc3c8b31223093335c4bc47c912fc3483d98a0ab22ca10ad1442449ba761ae1944196213a6485094a17e53c930a91ae152558ad1621163192b2862cc9b99e25e4dcbb95f0b21144195714a21cae94f19e266a086e0615049f92f16653c4991e23e20a4895f15a6186b90514a33c973a420c5689d054d3b2164644e8a535c1dc6b8cf0ce21cc3a3e13f13aa998e458970bc94d112274dd90b34e6b8b714a25c63a6613f35d830d711f4ccc188f8e6b38a9829a669580a66b83097e998cf11e4ac5ba5e12e4cd630309ae256978c609d12e2ad334dc20c6ba8610e20c508c711e33c9f85f8660c26b94f13318c1145fa6e29e45867a8619eaba2e091234568b73442b44e8c709d0dc318a90cf14c4585f24c85)
(k 9 36 0x6d15e1dc498ab2f221cc68970d22341b4ad2720492b4bd2ae534b691d0c20943b89c94224c9688f95a0dc8b08b1426384fc8b6543f89714608f18e548890c621c2a48b08f28c418478bd27e5e43b91123a5248c8890c25a43f9ae24c4b8fa2d28690a18e1fc439191462bc4b88d1422245f9922c42145088b1e44b46b83c94225c468b10d41f44343ea7622c5883512e2849104895a25c648a1154694c29650c714f10647c7d1662445788fa562fc9ba5a25659d390224855349ca7e25e1066649f9372464ecc29a53022cc4494f27a1845f9522b4749195c463579079434a50d70923a42724286b922458519920da125a50a357409133c248b72147d5444a42525a4568a117a2a4851229693d27225d3313914965458cc2aba4cc4b8b31922c45290d45c22431c8f15e0c44dc490a61e4978ae9521b4518910d715ea8830a661941787d2742523c8852921225e8c91495a4d690d12e1b43e811e4ea7e4dc3c89baa213a31c7d16613a4baba0c25f823c9789315644d4f1535042f855a664344cc558b708b20c9c8612168f850cc709998ea9abe4ac1f5370852fc274459192725045986b94624caf8b71923a55d4b42669c9292ca2cd1712d17e8e98a13a5443f93915a17a578c709d2dcc308f18e48cb08891421dc4392b28625c45cb715e2466b8cf0a94dcc6833d4154415344cb6ad28f823cae8852a43b8b318a284c68d72a21654d16932415e4e89319e2dc649170d75a50d15113b47cc30f213a35c348c916e31c67855a6e5348b92b444141256548c70ee3146bad28e91913315a22ea0830a7e6342a55d0f228c5b85098e22645cc687718e458c50429426b89f94a26e2b4c34e4116678c918a234488a52ae28c9d8b311e6042690d12e24c3b8d71421aea884ea224647d4145a42a45b86511a2f48cb0a20c598b115a2ac488a317120a9b8518ee20a8b8568aa20a4b88f93a4bcd1))
(k 9 24 0x4bc4998e50c438b385492223d170935fc9392d11114c2a4d10a953c24d1f0c654447c2fd4f0a92d62fc2fca545c58c5994350445d8d07d28c414d116b166a88a28ab13d4dc8f8b12d4ae8b085495d214659921224bc1dcb529e9184885aaa231d1112f26e574459274b4cf0498a52224b48b8528fa344c72745e4588a119e10a548610b719e4bcb515d2cc15cc711125a2e83f98b3423149794a4e4548a1322ae85d0d5294b288515d10aa090d23a08514ab48b75142d5110790872a433cb35f42c45b84d98a2944496941448cb390508e4e8575232864f4694b32229b85f8a916a97a2e13d45c5f81f95655ca78434ab27e544599492d651431a5e54c259234cc174a51064592f26e26ea487309650cb38390a51f4514258a94cc28a54afa25a15699a4625a10a54aba12d0962a56b2a2298969334444cc5987b1aa574d498925232c41a2e10e11e3d8b30872fc5152f0c72948f88889790a968cf1a31d25586a9452c45f5172d411a3b8c711647c5289796645c9d42cd70c71130bd1223148f0b14343c89d1452469788285aa224a4ae923112275170691422f8868d533c519ae57c42cb5a3e24c6489796e1226892b30c5248295b23a2f48687913a22caf))
(br 109
(k 9 30 0xb88aa8a88c34bc7f09d4443e827498aa24849c8390d21455d15d1aaa985e83894a4e50d0999ae9684bd2d27a3545289d12f484c915d2c43549d86310e574918969ae444528ad1921a458931186a08a7a520915449ca0a14a29c6488326631c618911662c4608bf1aea291d12e6b93f2d209e9694914f5945c4c3ae66544fd0503e60c17a6ba6614a679532ba272a09110714ec12135c4a85f1824b54f15a22c838b313933d2304b99e41d6f08e9232ca9f867aba9b82425392e4dc4387f12d504af04a53f246654c185f20e69ca993b35c8307f30c5745047f19e4b51f0a10c34a4bf95322248c1953b13a33c5793127e31d5f50c23a9691f26e484a295f0af14507f474d723e4dcaf89d11e2fc2489122c35c8e96d2c42bea28a2a3a97897829a3a47c5fa6608e54cca96528247c9ba8617a4cd5d12d2824cc9e9392429184743d8ba47c4195f0be4c45f89115e538474bd2462546108714a0fa54d130e62845a4af1662444fd6b08b2fc998c7043a822bd1f14e8295220a1071f51d07d4ec5289108391e0cc4984f1521dc6488322c20e8e94e28a2f91112114a5f83f88f4cc29531001c7d31c9d94114a9785291322241d1f02f98e3248887f16628c3b8a717e47453022c872fc4787f0fa5dc9791117a47c988e614626e294b39492a64448e84724620c3f92f29cc33145942fc5489728217ea2a3a1dc2f87326e14c598908a533c9888f09b93151449911244294a18a347c5155d13154448d2f02f93731e59ca093d41cc30632742424745f89141c9b9532464fc41d4f1664bc2993130499818c548a726ea18c30e626e48c230972664782fa5e27a598c38ee14e2a4a78a64448f88f83291e4184597e0694146a93325e2949d35d0b)
(k 9 31 0x5149087f2945a8918c914a2445889b8a2a862cc648bf0d232c5e852aa257450d2124667814e6a88b0a75c4be8cf4842a54514508b2154112228a4e89192f28a61cc692726e504b515328ab58555212fa94850a0a16a2f4869621212f482945304292918d507917a52891155485512ba6b8528cb12135c33d6b47d0b04bc608b123a4e48294123e2e89104f48c44c9088f8f25295d12754cd725a324c315e4ac638918d513933c488872a219e0c60bd26ccf30cc7861ada54462a4213948d850d523ab3867952094a92274c723e8294115f4ac5f4b10b5a9e55867a262bc186909272a22148294a28655c9b98524e246a787d2ca5442794142c2a53b15726eae8505232fc25a918cf2f209099e919861215f48b0cf2d2b58ab052afa5485ea7625299863a0a504ae95135c4746795d256504949272ce274528c520a42c9d9511821b4c913b1aa57d3f41ca7a1a3b96117e244d486927a4c44d98515d54c8e88694a1e457486ae217aa496d286604b493f10b2ccd713a24e638af19e31495a2211d12322c998b52ba5444a43b96d2825449198617c85a0e20c8f855ace19e9d93112b1522f4b393b44c17a8391323c4b8bf15e444a98b321a4bc93)))))))
(br 99
(br 125
(br 147
(k 9 32 0x1c6166af96e354df99f14a1fc8e92b29e4b4bf832421c594a2a9e5b423c911aa1fc6b9da2ea55aba52c528c7b0644c514a79412524e50515d1452dc5e8a532c4b46ab3e16e688a2a3a4ac20d5f51c1fca7ace27a5549c94f262504af0768ab2aa12c2ac832f22dccd96528a1a46885a8fa264574c914aa39730b72cd1f16e59cb1989336644ba97d2f22455d2864dc11234a725dc25c4794255cb098f2624f43b882a5617a64c718b72f2264749291925954112b2bc86857a3a2ce1a2a39772ca4e44c90d4b4c3057d6951c3528f9692822bcc32ea4b49ca9207f23e55967142524578cb34626c259932ee2cca18e32529f82929e99217359c59d4957ca184a53d0d54e4438349773b4bc89ea921924a8cb9932ac74a7e2be51cad8bd292cf95715f4c412aa4a1a1654f4a4961322244ba90d2ae29498a9e27250ca79572622dc5e94920a4fcaf063ca95754117918f4e4a0a5a2922bd1d11d25a4c49c94128651c63d3d17525abb85748f14e518a49d261a4605dd4314a3184b0f655c8e94128e2dd3d31e09894ab289d2fa4a4488c923a504e30e35fc2a4419d231ec184aabe2ac12a5095758c4f4718e952438c23c50494931574649632be474a908f1d2608ab2f42ac5b95e0c4ae69e9772b660cc999f2c655caf8648a90872d49c89c96e294868ed5d42729e95e9186494928a60ca087b2ae23c5783d94f2f4658d552c0af4f5232ee4344e8a52d2504ab8bd192474a2a0a10a0f6918ab16e244529051962bcb31452721d2609050c12f45249d18f4f4574b495514a504a28d155c57d9f30d17)
(br 98
(k 8 23 0xa5a7e2be44c505231132469f85d14a32c418a310d26444cb70853554f30619ea9841867a268f88993711347d451533545494119e1aaae854aca434ab8868a544426d3f44c21c910965dcaf87b17a3b491a8e24220c5e8d52a62647484345c44c9b8a39d22d25f459ced2a42dcaf1452d42acc116748c51ca3147414292305a125290867a9628a55cb187f2568b833c89a8e2dc5292112b3b4998af25a4458147414e2ac3b94914a4b4991423042468b8cb9566a8a305095629c1a4a913c53c7b14f2425e8918a52bcd7)
(br 161
(k 9 31 0x33c24667875132154a096d1132522bca50cf1f47689112317a25c518831961ec9c9535d4262679aa15d51c872aaa78c32a6554999291825349e86314660c8992334aa397921a5c4a48baace3242aed2a4234a5799329630cafa3a2ce5244750d12d58c748918448bca462d43a94b2bc2f983091aea524cf11d3b45252d11e5fc9ca4225aa69411ab51c47513147246aea6e094aca2ee9684294a25a488a7a6244cc199e20c6196733a0b74dd571715cca48cb5140a923a444cf8d51864397130644cab83f0be525470b3a8e5746a94930656c9c8a71864dd2335c21c6786baee57c4e5312269f80632954b16e508af1da32c888bd26232420ca58a509e174c190a07f20c218632a4292ba96927e66ca993913918c6b24612a2445a983196444b694557421c9888312212219e528e24fca08a29da2ca8e83b49935cab83599616a5e89c95e16d4e4ae9451222f4389862ca32c578a10a14a4ae8bd744214418c323a2bcc929a9e8c184b98629e2faa28b54f45793a2721926b95f15e2f45b97f306296619820af3242845d2ae2522145794a2d45153914d48c4c53f0a115ea7898ae6192524579ae0832bced08f16e33c21caf24653c5dc8e9c614a6197a23a65a4210627444491152554508c910e24218d1d186186a385a8ba17a918993a517)
(br 91
(k 9 28 0x9092922e28a8e96528e35429e38c318b314648d370ae504c194711712d4842cd2b2464c4b98af33c242318958ee2ac998a310e1f871863166504918cf1fc45c9091e428528cf0832bc718b314f15e478a32a433c2ca354be94153ca3a46ab8528cb356b382cd450cf4c53923e14d48458ca2a725049197723a61853c47a6214551ca0a3e104549335741556acc795b474a7a42514c18d52ca59ca6a6e14aa383b98616748c418b3306274a990e14d4855d23e262515390b324613c958bd2ee47447d214a4a084e9670b54751111d2d2584a688f89b242594ab88b51426cc12721654dcc30c34ac514b311f5750515b0fe2ca8298310657451c9b06313c58c6b1052bc484c345d5f12911f09b53d471464c44c4a92422ba1c6908a933c9716309b25233c64860a22a38af0c114733d7126620aad8679874746197314755c30c9491d59c90a2608547c6497121a474518c12ce2d44f46048e91f14a948b1a5a23c64a8e4ac53d5712d18255c519da5dc4b52314757c44c8f98625a4e84f4cf23a5dcaf11f4c4246a79310a93268e95332a2d447c972724acc19772ce23aaf95d1869088995d2ce4acc197724630d050988af484c19552c256c9486b1211f49585d11d21c4e5412a651c8289883f95e6195d45d89)
(k 9 29 0xcf245310cf4844c8889564144dc20d172bcb3888a3e24248c8709e156ae8b191f52c9cb266bcc596334256c9b955137534a495315d504c78309922cea58cf2da0a52bd170ee0892bd2309e55c989861865249596729e4cd4702b4214a487d224948439d2c08ed19690865a9e22ea586d052a42514b514551c2925a92215660821d2107752cc347421c3a4ab4fc51448c7489723a415470bd4844b4889332ae35461a262564854b1134e44746194614ab98485052469f931060a8e2d4768a708f2f42846a9560c14153f35c48453d2313a304aa8b526235cc195e27255c5e92b2fe1acb193119e2925fcab92927ea285ea42344284e909947455c5dd232bc53d1120a8b89b810a648c098645c76a6e53494a42504525392da2ae525450a295d10a4cc57a6e4e4d39732da8289c8c920a9f84e53710a57498973163262584c89732da919412a64a48899e16a4842e84f15e4149194111721458d3923a3b4a28cf3a42948e8af2563b4ab91126222e35a9614a302a286aa662a68e94b0cf594888a2ae632e8b8bab560fe41a9e145214a5899a725754757c9b13327a23e9592111f15344d292ca5f4988ab93117a8b85595e242414a9a4614a2bc7b026d4733c21448cbd0fe4146097769c9095514a59cbe83b06345c51a3a14538ca98b325220c9992303b4748f89997a28ced07f0b1a6e2444c87b33ca99411da294959392e617a5cca09291d21ad310cf2bc23a919414cc2bca49660bd19e3a4b8969474ae86b336514a0aae32c4186483fa3a18ca2a2e17548d671312ca9f83d898a528f8474631d259c918831da28ab2a8eaf8a489093d12a1da1ecaf19620d4f2622f445c2153115e5944c87b2aa574c913f1c652848d4f4145182fa2626233d5311327e17a8b92314638c870c91da8f85a5290cf4b4a98e30be23c8f92b27e5749ca8ec482f8a311e22e29421c559da44c8e8cb146c48af35ca9)))))
(br 113
(br 112
(br 150
(k 8 25 0x216294499393122bc8e92b0ed36c9e957252444a088324623c4f4a793923211ea48a0afe5145299d16e27a57857a564dc474cf17129ea1a8e28e48c99a1a26e8989183024754729e274af3b44747d28a294ae9331a22ca5a90b1661ecabace1462d4998a914742c598db10e5f82856532a2cc4e9131a23245a94530c0bd6643c94d2142a86528a4a4b48911662968692326eb886511e61c6d8872d2246769892ca53c9494b14f434a903ea1a36c43a8221a3a84da922961ec4d96a30c58ca78baada6d4cc9651369c85297e9789185499e2d44e8af15d51ca28a50c1a46b391317e2ea16691a5e1168689b9233442d43255d504284c197f2d2594a285d26e4443d9864ad27)
(br 156
(k 9 29 0x51cbd214218833b494aca1da688d68c25045097d27a12a2ca5e8a129e4cc68876b0267453c4f52f444194508d21a23d8b9a82ba8294a690a9585b8a145c5ccb2a8a17334491869256284b309e97aa4845c9113727ea69412ca4a5850af14226c95917082174490c296e344479410ea146bf9451320ea59aba117514919892822cc9888f27e574a48690a622c5197e2fe2bcc30b2aba0fa768d12da2444bc9496b2cc2647b0d2142a282c97e15e618f20b72ca264a11161a4a586117e24c2dccb28228c5794907930d050ed2ba4dc4c8c31a21325984290e10a2286528a2fc6d04c8762463b53f28a53c509331a24acae8a388a49c1da42a521435951720e05e4788b92332c2dd9d0bf28c32c214ed27e4cc8b9234bc31220ea79325e41485199e514a195d266345491051653b420d17196674688a324c32c9fa821651b623c990fa3b45b8cf33a45c9485f9065047b1290a68fa50c0f4ed594d08a1a2e5f445c9309332c1a2b5a9212621c949672fa60d4b08b92a12a3c9b616e45c651771a14bd23179624066ba9792ca6149394526e29a578a35041431f487284254b294d20c1846597eb98978b708f36c3b42908f0cca39232e6524ae8a79062823293d17e21c509852f4a908325e12f254ed17f59c9492329625e5f91317316559ca394b24624cbe92931241c478d2a6250d3d0bfabaa08509490f63b49495d2ccb5)
(k 9 31 0x3ba0a2565790d192284658bd1753124dd651755842bced1265492314149c22ebaa62266c08790ba2648c8534612ce3b49894322e24c508bd13316e3248b8a11262f4254bd132a494316e4642549312f284312a4b0a2da292939194fc9885250b2fc216549ab132b88a392e26e24c98a2e126689130f25aaea32c415814f414159450505126ba96d2621d42c8890f21744c919302cc81daa687b10e53c9b952224cc91730250ca49950ba36ca3891192264b09852464648525228213724e36c499433163254108a45d5709a2468585a90b0992fc938db14645c1dcb59172cca7a920fa24c7691709a11424cb5192b282fc2fc918b70d4a92f45d44c94228206ab0a520a9504859960d14a42fcb512a264ba943122464999371491ec4e8b2a0a4284293d09228c898db1da19e36d23252988a085b8834ac918b32164dc9891917a4a54d0a112613c339131b621c3d90516e2f4c35742d22eaa688534a1142fc598954f4a910d0af5d4659b734a49c0d14d27a155610a94c4288658851e44f58113d16428254b324a4214890184a95d42289d09a1543a8650a21644490d3024c4211891744f4990ed4645094a1328e88c8992ba134b096516566450981119142664790355a4a688907b0a5264524931125a4a684c91e4883c89932c6492912719216e4c8a11a45249880f6978b31dc1d28e20c4789788914142ccb0b716a21c528d62828389f9071064c4b09411128b8438b75a45844d1924a41a34bc771064a44a8c95344fca78cf06b4c4930b52844aced2a40cf4349b96e52c4389710614a5f88291e50c1ed330bf49c9888b1372928b84c9421da8e852d7928e23a2dcb98a1152295992d41da345734a40f2b28768d12a45f86112a1dab985fa66252648a123a52445ad219d4a482a3242a8a16e30d11)))
(br 147
(k 9 30 0x53c514971525dc25d2911d344918af25a2eab392b1115745dd372821f44b4a48a59af2fa5fcbb937306274869692bcab9391672944786913925a4a5112822feae92b12f1115fc8ea2e618a58b49494bc435af3364a45149713d45c8e85f26e8588e84a94a4ac898af2524dd3f12d21a29eb383e89528228cb393d222ae9451291465b823c8525a44442d7f6548984792308f264c307b27e5046190d2469789f95d1a24a45191328221ca397f14530c59c9f896a46978a2a6e4758313123a2d2a292f28244452a2e6486084590a44c9697e0f65749196929215c4387d15d06845d5045b8a52d50b1232541146934a14a42c3eb3213d2ce44c5792f2ca54a5216e574a59822fe292ba98629e8888b92343444519053c8308729e4fcbf45c5797711748c45c9ea5e246619374e4464294594875a44a9132825d4c90b49861068ba3a2ba4bc918aeaca29e88885a1a2ba54822d232162fc53992186a092b4b4bd09b2ba5149b116948af25a2f4be8911861943a891a721225a85e8d627e324951293444a4a314512a1a54122617a2dc5254b4bc5cc9194b2942f2a49231a25d51d09b24609548d650fa30cb491d28a8b8a588b8664dd1125624660c899310fa25e42c5ea5a11c6194523a8682d450a3a294a485aa520d2549412264445192e6784e52313f33c659310679392f49894550433c6914b42c21d291552bc10e9e96e4743047d07f15548d2f05cd452eaae8bd3244dca589c92a5285e8a90992bc429290cf1a4858c123a51496b0a21632cd10bd30c4c456a2208f246c7894a9e5fc9f864cab97548ccaa5e3361ec6b0b74742469ea6e12330ca7843a5e2dcb491d27e4a86592e07f4dd0b091a52a5ace28e5043e8a50cf1ec8e90b25e5185e93913960ca392323a86867867a229589c95d28e56cb19570b54a4b48c909b1065b8ab92f16a434a913a5148e89709729414a5e92a1068887d45ced)
(br 137
(k 8 28 0x9733c61d2f0bd25227e2829494762419ec483089936c5a97309328c57a5e2fc419521674a4b294b41c33c7514719e8e819e828db25e5cc4b9522fc4590e282264c913f2d655c4bca0855262534c092125a5746790723ac483328e0bd27231b1217c968d10ce1fcab89310ec38cb1464fc199472d6a78ab93f11e4186da6611d12e5741985f15e51ccf2d44bca089d25a484a29312662d43e9b7326604ae9072d625d732dc474908a127255ca08a0aba60c9593f2629b82dd2f132574a088b444444a58cf26e4bcc303252f5341a29ca8e304a094510527a52cad98f2ae5a4a28fe2fc62ccf047a0a2dc67aba1b68392109ca0a5c4909452ba5e464a7e2d519)
(br 142
(k 8 29 0x12310e33c8b88314217a308908ca4443c9051a2296618911da0ed52cb512e16a5289908b85e8db2463f84995e3b461a4224413630c7f5141b69fa7a196278a315b2924fc5793729a52c28aa4ac2294cf02792a52c9e8a319251d650bf8fe2bc4c8c328e28cc114505f5455946db324854f22235e136a78a318667c51d7f25696a8628a32c1dab299d14a14f5149085ea6641da512145c4aca11a5242c483f99642825c8b93353db7222242284a08d113248c8899e02151726c5197712a5e45699e294418871332bc9196b18626468b0227a484949452d448d2f14f1da21c4a8a10664ac998a39064dd2d2dc32c26cccb029b83335e66c448952965245249133e24c65a8a10a1f81fd8162c1fc4c8b717a6088bac61922789b8c15fc17a4d8b51a23b429ccf05e9368b8cb2c69082854b30c2924fc9b1da2946087f19624cb39071864b91114b4b44dc8728e8582cd17129264a093f08725cbf)
(br 152
(k 8 19 0x15727e678a2a966791114b3b45cc5a96e9794f2462aa3b4a285499e9085b8a928c45d9712f0b73b419eb6a523c8c497e4dc17a4b4296b4a5e528551821525a49095d182514650f2524289112523b43a9b6136b48bf1461b4a48db1163b4889412ca2aa6092d624a29921220762dd2f30c48c9e94d2221ec4b89f96506b1b64b86da4614f325211211f5172ce2224fd4b09127e5781ec914dc4b445c6b5042426798622251a861294fc4fc499b725cb192f29227e1e476911192a589798630eb38a59b60a496a2452f4dc294a325a19e10a5ea4205296a5e91125a2c66d94b26e5f8ba96514a4b4ae8bf48d0b)
(k 9 29 0x44450ca38a50852dc6926e2fc5dc60888a5a918b5091a5a44494aca0b74b54109196e828a58b699e21c6d99314a2da52c4ca4670ccd93717e978cc88bae24fc2865546496d214db25a59c6154d1a216e8685ba8e1b64389c92a097284b6a0a2ca8c850d2920ea5852c5925a8585aa8213f4a4bf0b8905272b68a58b50425045f94d166868b726e3244899312a97a8a57433c859211b653414aa29212922fe648bf9b631e4991145cb585557f10b4dc485891335b5570a699ea599f10648c33c242c79332524e5631064dcaa94351c1b68597f2d64a49195759c58c44421a96a16484a48a69b61a2c491907d4ad4b2ce1390f53710b0ac465932469784b43b5192164794326648c4b97f26e8382d447a5e26ed795720e20caf11120a45c8592925650c9193727267c9796e61832cb70ee24c28e3180fa3499e15c258539b627230490a7e312a38a1b2e32c5f9372bc2548319228d4f14345c50c7b13f46421c6592d3168588591717a28a45c51a864d812e32d452ce36c8694d1462f5432425048394723229ea587b1454dc52d890b720c4852308742d7711219c389412521f4508cb0472f44789953c3b8a30f62dc079c1366324c3823d452fc9b8b394b242524b99231422f46489b21c4dd95232978214691414145054514160c294c1afa65453c82ae22e65c49992b35663cc48bd232604a48c12ba41c9193220a53c838a2a82604a48bd14225cc4883246a68a2897b0e2845e8a297e48c419894a428a1f4db19e2846095d2724b4769812926245e88312d48d470bf1ec4151704493f5144b8bf14620c17ea292221a4d87b0a54b48b8a72aa48c5e905182b2817ccf2d56d0db13632c4bc959672ee464a1a8a28a5f8a397a1ec64867a1625c53d0714720c41497a6e2da50d1758ca9))))))
(br 118
(br 109
(br 112
(k 8 25 0x658c5085264434444452743e8529122322649108f254518126cc98a4441e84915611e1ac528019066b4854e41324e8da11e6184fd392bc06b594a692d27a23cbe87b083195390aa3144644594a07423c4908f28c254750a32dc989290fa25c4497a10a9c94f0fa17d6505a2949e89d252614ab91d15e2ea0fab6a3e14a2646789d25e2bc4981d27a10a5ba5a07d4b4ab93d6544e44aa0e2722ce498bd25aae84489323e1144b85f51420c83afa08e504c385f24620c2f42f12e4b48f06b11e5148387d414214968992724ac0a82906621c2143d09d20c3588914d4a45951d08a25c9e8af124a9)
(k 9 41 0x14a628bd1562b44e823e23c932864343486525a22c6585f06b06b24c478ab31418a4994e5288315aa28748e20fe6081fc91624126a58870a6444658852462f4568a3182859190c299628a998a2aae54c5e92d1465b84984986350c999231469082dc54a8a54c5593310e10c6a8531461b424d212464644189518a2f4608fa018ca922e1269087b1464fc8f29611d4f007c918a30f6a78cb23cc114f5cc14c918a30ea22c3194e02f46325e44465abe29c5192d08ea7854ae648d391432be8f86595606314ea785529659c3a88b4dc4e46b07f0f65cc55823c7b2829984710e2544586b1465b95e09915a2a49b9190ea2f4519222149712b08b887594528fe0fe2dccb04b0fc51d2d26e26620c968931ac18c1f45310711ccf0cb4bc314484e915a2a4a70cb42c2b51113719657a3a0c22c614358d6725a5b449a720ac2790b12e4ac4ad31053a8a8f88ca0e2868e88f96e0fe749860ad186988cf0ad514948890fe15a5e842ca717a6285696e16e24c4b90e464558851322a55d0038a90920ccbd04a0d4438979461ec308910f21148f252614b89530a221c4b88924212c2084315611e458488f61525187103a1523c95714b1528f84894e1121128c9961542f45487d4b447d072945943c8911942f5050ea15228c5292a1432f4c30871565b4949550d2154459310c24849c87b18625c329050f2244e904710628c198711226648688ca5a0d254854a5e2ac9904897a21c4a87b12e10a559550ca414618750aa4c4b69215744b44c8ab186a28428953541524c82f97d28c21c6b0830a64448f8661464bd2d08312428c8b0a710a2f47b0bd1d44fc8f9561469098a10625c1a95314623e5593a25a2464ccbf9522744dca728622c4391114347c574c342cd7))
(br 131
(k 9 26 0xb54a482874855a0a26c5195b49ca1899a9a5948c8a2a7a48ce12ca414aa8aaac66bc4197f2965cc3f84d9272ac24c428d217ca2a722e62725e92316a47d4f10b252534b29572ee26ca193d27248c6184591e53cd71431234e45b93327a6085e9864792d24e15c4a4b71563a49692230ca68c09c25b4b984897a1265599e28212630c95122af81ece124657c7492d53c33c708972fe20caf89309d15a3042b53d30c3f8d215f5d49e93326e534a1a163a22ca709793025343851952c3043485f19e182498709528283a4e11265cd450c317a2ac459ae28a20c49cb695f1d2558a292d42c3489316e3164e4950d753d1f57459455c934740d715c2f87f02f92928a4f45716e1fc832ac999431262948e88f06333e35c5b9430fc2ad5f2ae9f87095f20a18a4d8bd23e35c5b8519261f48e8d114a6585287498655c4984f0fe52c22c9b0c31d430d2912718626c5f074986968254c32dc15696852d2d5951d1961771869388f8ae4746094615650ca98c33165353d27e9585b8c12bc2d28e92927217526c549ae2725295d13d32c2bd050cb26e1364188b0c62724982f192474e10c142c4e8948ae91d5954545c63c474a1a9e4e42d65787f2ca70857a4e23a28cd728a2ae126a7a9a2668288b12329e28ccb16560c48c55abe266bf882a7e1568f8939732c61a4ce98f2ae13c4a51f54c47828a8288e534498b726650c9e8af13d1272bc83139139384b28ab96a4b493a4611f5149718335c8e98624e1569e95f27e4cc58d2312d4644b4d742d67)
(k 8 38 0x21c9785a5454f42cce116749c414a093d57447521169126295312320994f40af3541b48e9292657d17f5749b17d2945485a8991522bc359051d24bcbd05e8a926d6918f2fe5e48c905296152be8790d2604b4a16152ab85993a08f1d2355172ae4fca7879484264490b48892423a90a51423d2d099166132578e114f15e5287f0832f44b89091727e52d2f32c0d22544c9212cc4e95328e55c8c92718a14a538a912e16a4792d17c25e4283192728a5a4cb2a650cc394b59c2425788510621cc902b91d10a598538f6314a996517a32c8592709618ca38a58a623c4189722c14e458971668f9ae24e294b7057921272be8490661aca293f23a22c5390b18a8b85f23215e1786588660c2f5530a618a3a47091912e9997f14f4441f9ae112b38918fe4b4af8a593147c35cb32564dcab0559225143c89d2963244651f30c49c8c8c1132518cf)))
(br 112
(br 109
(br 150
(k 8 24 0x574859322bc2654913247ccf0f22bc2147511e24c9e9422445743e97a08a5749d0bb9322fd4b0a313a0fa508aa15e125410791222964e8ca19e47c499412ba1ec5f88f12225e3ca7205590a3e85f90b111314990a12444cc9d0508a6194b38b708a614b288f2f44a51f272c0864842c8521a114a59325045e94a2260fa478529562bc5188330a2fc1ad331265481dd33282a2828daf15e296a08931561ec918430c517c23d5d0ab2fc214cf11f2748b13725e4ac8f9190aa514c3)
(br 156
(k 8 29 0x1415cd532ce5f4d094d34a4a49191114d284264a30616b41e80a3504b71425f4c50f653c499290ea4455d09508a2984c8a0aba2484a5452220852dccc96d23e5143a87b08a2845298a458c18a50a5315170a513254ca08ab0d20f424c614142543c8284852824cc5196e18829a5094312645c852bc9e85141e49520a5293d0459425595d10648820ea28b21e49782f26e47cb491135a4f4189170ea22c578ae92f31223c888af27a1ec952fc2aca28314851261ac3f9421d48b84295e1ed4905594529e68494989246444d690a264229170f22bc5dca988f0c245c4394117e8287b27a3688f8498fe14a6582990a0d69987b0952ac1941fc9510a47c8307f10600c358b285e5f8a3023885156a091733c45c5b942548a087b0a210a294248b714228d4d0911a49e850a2e0d22285f95e14a5497a095284229450ca414c3)
(k 9 39 0x20a29e3097e1dc3195d0966048388711f32c32c450ca35ca188f1060612aca1883302112ae93a52d450ab5f42dc5f0ea08684b2ee35c3b8432baa2a66524318830ea2a8b38b72fa1d42f9990f62fc5292a09d214be87714c20a4c94213a1888288512413210a2fc368e929221c2f95d18447943106a291d0ea4889784e8cb142998f213a324529732461332dc4ead2524a589345c20a558fa28c5789991310657c5f88f1170d2988d708341c52499a6e20a9189ea5e08a8e91f04e9320bc218571464f4829330cb1ac67842a922245146105f19420d1f11f294be893504604999852ea22441893146508af095106474578a11122a64982f99e23c47d071454c4518838a512653482a7a6254f02495f11e33cbb96d2620bea4a825f4b394f09a2847d09586112653d450a659c5b8898fa28cc293d07d624249614a4214a790528a5cca495f2865944dca496d2be21ca99430cf18c418a30f62fa4983eaae196d194f11ea088ea1614b32620c49a820c299a3e1c929254c518cb29635cd2a9a282a2a5e10a2ba3ea5214105d252a69124140d630882254478a08ca2fcb081d2941051f4b294529615ebe92f505bd0a292a42c2551d14a98830a95a824a450965262c48504852925144fd1f10553c5089341c0d69989514a1a45096129e41cc4a7a08a2666583ea922bc4cd0509524c594a29428bad2548264419295141810cc49887514ab0622662748c87b11eb497d09217c1486d14514c3a82994213a8b89f97e2941264c85310a4884ea961142dc7d146628b482243590a3e97d0a54f44f42916945c0e8ae88a1311f56730a284bd05ba8214a29294843a464e8a299228a5086b89d1b44887b2161e48e86497e28c5e8af22c514c3)))
(br 131
(k 9 30 0x1535ad132dc24d4f19e23d4116755c16eaea2e13f2a49388b1968585250548c2dc5588b3442144f54f16e23ca316d47c1d24e94219248cbf14d0cb414af0d7282284749aa26609d4155d1e4284c307d2f44f44144a9410aa2fc658bd10aae9220ab48c5ba321412dca78ea1412dcc50a915d12a27a2585f92621635a9217a8c8524a912662ca18ba232d88791171130baa091914148d5716b17a265990931aab985e96e28430caf0308a9142246ae8b74f4bbb4a47cbc96a19924c3c95322eb282264e89e96a1e42ac499d20965f83ca46ae8c90ba5343a4be8752862fcb293d60451a52149146534a90b527e4ac659491123246a8d118a2643a891116a09812ca4a51d14a07f24c42c618ee2169f84d89e0ee2f842c9360463c850931a4b991f0509526784d8c612754c99849a8247c4cc6b8890da3446194d1529482ea165582ac9332c1164984d9565f8558829262fca592912a528998b18cb2568284a9864f49496ea2844c8519e5b45f9451d257c33c57cb73665e40e45baa61567152b5045357d06917e59479153129214688e90f22fcb38af2923d8428cf1b444d3702f0bd0f659ca58a52e647d630ab15c9b8af142524b50bf2963a45782f16e8b8a485aa8a5045e9862ca2d53d089a8216e8b8e91142dc428c317e1849b84294a07d2845795226630c4511732c33c429630964dc57965186a48498da8288291718633c284ab26e488b195329a574b699b24e196bb9731272ac54d331a215e33ca30bf29aa082f4750c26944c8d130c2929e8a0a4e5ccb548d39)
(k 9 28 0x4e4911321164297113959c3e89e9710fa5a4a0a5e12e358a106b2a48f8a39125587f0ea23e59cae9861aabe88f86b2ca3142b9332ba9689d055aa64bc3c8750ce1ac27255ace2726a87f29423e4bd5312a4149e86326625ca393f1666482e8bd222478528a0a8e574cb15d25a8684c8a5116244b484894214223c790b332c32d451120d6548508a91a421c6588f20c48c5a93a0a111e1a49b14a54c5f88b12c48c850cb07f26caf0888852d47505a8ae6ac4786911610c3f95b18a27252969112274429451ec274c902496a294358850ea4349988b2f427423c52c7f13a514b530d1704a8bf15b30cb895754c4e90d32e2a4a0933111574a305087b2a49687518a11e268d111630c18c4b0c528c6a89694a03e9932a49b0be514a994322e1565087518a22c17ca52142ccb50b314a1814dd232a658c771051533449794318612d1f12d2ba8884cca51ab2522ac9e95b514ab88f10e2cc265272921f451899899a8e5252d12f48c0892949195255c3e95f27e2cc478790fe10a4e89934451caf8875f44f48297f10e24e12cbf5744b51110513f2469e8bf0ea1f43452d2ae4989393d17e4bd1713f2465fd430a92868f9960a5152274b69454bc4585f0fe1dc2149516a65ca191f1454645fc8fb0a23e2acc38973065e44a5192c24c4a193324e56c8b92354c28ea584286b23c2f8b319673cdf8ab5742d4a98672223543d8cb14a25eb18b308e25e919432660748b835b0e11e9b817a618a523ca994309e17c658b30dc55a7a05eab6478a508f4b45488509932cc394b0d654c5594312f12e998478be1ec45ace11e47d050a50b3163574b512e136548549452cea98309561569982ccb5156358968be28a2cc8b22e5f9ae858b7)))
(k 9 29 0xd51311524cc53d432e22faa080ba5a9361a44787913a3052914347426c8b08349c2aca190d31249c1fc7b10617c478bf48c16d2d49b2643189397f15629cc345c4fca78af0c609b15e5d51749c968872461ecc90bd4142a4a306491f2ac474a910a6784912e20c9f8bf04ca3a286249924d8678a716a2a82a51359c24c910ab17c24c2ad1322c28a558f61365146087b24225812667a3a4e4949331061eca195e0678fa8e9462d608e24455a0a25c6a91d26e2bc474c930c3546489d20a28c3f9ae12619ea189104f53c4296d2d62d44c8619ae23a3f89d0932bc4ccaf9560ab174a911d31517105082ad6679431055f44c861a3a20c325131aa9383187b1924dc4884895654c9e929282594484c126626426cd52ce4145a849c8f30c2f2939414e463c998c317e6b82fcd71522ad1748d071232fa5aca987720a5b43d8ab1522bc619572cc15e23d171562a43f9961660a91756d1966949684da4251c919454bc2f42f430c60a3a4c45681fca129c3549118925426650a8a17a38a862425192d0712743052f2a60d20aa2144487d28a15e4e97d2ca28a5684e94530543143145290d517a17a8e92d0e24cc61a4614610a9ca8217a558214a11824e45f829d43354568c30d2504558ba22635c8b92f264474474518a7126264850660b45088e92a2aaaf85f1224c4265452a42bc1fc0fa6b83e9494741fc550a7514515312260fe6190d23e9086ba5a54c30467a461824a94110d57438a866484749594114147caf9524dc919291694e42a8c31ae8282ba3e90a1c447495152414a097d1052744c8330be1524888e94657cc536c4f426cd5332174828ad17a32c508693525b4c096919224c5591d25a262af89b98a33d11)))))
(br 121
(br 107
(br 87
(k 8 30 0x888892e63f94b29a594418229323f83f10618d4f07f4155110d1a44347b0892dc1ec9c9160ae5341f95723e51c979115242f44487b2d42da8697920a36cb110d27e7d9190b10ca36d2d0db29228c998b71063ec5a8711d44cc970b549c6249392a0ea0fe919660971168696b2322925989529c2aa5b87d45c52c8284fc3b917434939292325898a16d17a998628fe5485947d262648324690c92f46287b16214e998939f61523ecb70a597332a47c8b36c2dc4a87d8c949c6a8bf06e4cc48a2eb487d81d51d0d25b85ea4612e588a6a325b448d050a936d21)
(br 63
(k 9 29 0x2a44e42a428cc50ea25c4c5892325885891a49c8b8ee2d4254850631162545494e1aa36c355232fa22cb30db0ee2683b8b330c264b49210ca464ae85496249c539392dc48459a0a1666352908d1b605e599050da096458a90ab96e3b8519321b62984c92e26ca108516e2843e885a8a5442848b15136c8c885a524142856521a64a662d45384d92a64449d050d62463d8a98e6214468a9216464268418c610a598539475441cc54a4227e27e828952dc49c1ed471212dc64853a0a2845483e8333a41324d8b72545ac26d370ea29cb15bc42c939861662a4db13f2a253d4b17715242c8c96323a26ea39272624b89f8c344c4f426c9ba422dab28b5a1645c4850d14b216988c3a3a127174b30a936d7f2f41b61b6458bd20ccf9050b748c7d91307d1b62442dcb116a21c7da7e27a5385e9865fc0ca9e8ab9b64b83e90d4dc2c436cb72fc5a4cf9631368b8554bd49c4f449c7517e25cc688516a464b34442a45a8b996611ca79330b32c454c4a98629c6449717e324518e919530a54c6a9a119232a8c98920a5148596d4842229f858a9a4cc9b8a6a423547489ba0a32485a1a2aa5a5490549061a4508910f621c4e82b08a14c514990772fc3985b90a11c998b336d1f)
(k 9 25 0x13c4448685ea7e2745f94512a2a2648514492a4972fa232b58628be20a3549798b23a8f8752a229c2395710a354d3916192a28bf16a274b30831134dc7d91d2dc9182a497232162a296918a5ac8f82796e14cdb11f13d1d21aa634a8afa3246d8a925c47d6b08b4441d9235242265e8db4b430c6da7212f54425d0b10b1363ec2595d2724f43b98629a4151923a142b689997e14e5b8db24690836c8693723a4c8919f630c538b50db2541dcb32225744584ec5b521464508458991864cc770a96a4b881f57354c2e64e4774341224c8c916e2345ab0a0ee4486492e08e2244f0774c4264bf47c47447cb349ca30b710a0bc5884c9b648c29848cb72723e8fb13a04f36ca48fb2a4998b51113224f4a724e52c3246d91f2a69783189b23e52c508a916a244bd09b4fc0dcbf07ea782790d0992dc4a89d0f609e5488712e36c5184282793f1dc998bd0c50fc1f4c91532d443a5e1f64fc5f02dd5314265c9496b29648d4f29c13c909492222444a89d1422d47d82f14e71ca589722c29c4599b12a0bca787707e26e518a6b0e2324b92f47c47c8591130c434bf1cc0e65b94b1622744a4a718a36c2187b1374bc888bf1862cd17)))
(br 87
(k 9 25 0x16a2641da44c5712136c1c4871521b63b8aba669783b9862764bd47129152324a38bf276538bb882a8e9c83b4a58d52522fc548774bcbc83ba7222c1dcc32d64cc96a6217e25eab89b14e444418fb11657c55c7753c4bcab92d3142ccbc90546453c53d2f1869587d82cced25c5392b20a5346496307da5e8993b1574cc3b4c30ee5ac88861a8e1f651d4f23222d6916e0974349f876a420eea388898609730d490db2665f86da5a2662fd2b14725622cbb8c329c2fcb7aae04736c7d9830b5484828c32dc292a78c516629e8692d24416d4ac628a92f2a694914e25c5c4ed0fb4fc94a6227e0992dd5f10625cb694f16a3ec4e4bf10d30c6289f96689830d471770ee598a72da55c89876a6253c1dcb758d1f2625bd691214a49198b2c64cc9793f29251c2dd390be16236d4f29616e548911391694349e8992fc434a705cd3157c292afa4258c9e8b52cc4ac56d3122229ccc98d2724cc9496127a53d770b731416e989868b88f8c32563ec2cd3f2f2246b584fcb33242cc7db0a2d25489e93f1f644c829392dc7686180fe5bad29e8b345d27)
(br 95
(k 7 19 0x9688e86886e9b8c91261a24cc9713947c1cc6913712e4c93255cae92d23e4ac9094f12a2a487082a264cc770b311d1cc9989b2dc26e8983f9324b48f89e09944c8f88996a5182a47309128c44cb506892e48c5b8a92725984c89e2f2349334ec2ac4d92b24236c54877266a3855462a3a3a4a391f11d434a710d09526e53a621893242e939156df9291aa234444c517cc9842a3a1d43aeaf9b6344548489c62621fcb70398b31fc5b8a91dd17)
(k 9 27 0x919114741fca326e5742f98536e33a2cc258b5956958599a20d10a35ac6482aaaa618ab1268f824422293986598d212747c14d6326e42c31a8e1a286857d2722c5481452ac97244178bd3ec1d88313a26e3ed5f2b62cc648711420fe8591130c0ee618fb23a2145e8751214fc4e8ad23429c8b1523151705ad5126e4745094e4647300fe9784895745c958b149ca715251c9f9c607d49cb69552f243454a9e26e4ac549b70c617c458938648a110d17aa38ed1274445f51d25c42864a7e04aa4e3f9c614e30c8b0e34e4166938a12a462a2e3224bc1fc4753c17ca994624c3993605491729ca894525a2142f95349c358831262ac42c5481fc851424b45191149cb312f1dc2ad1f27e4382cc970939a2618bd18a2a44597110648c8694f2624753b22613f2c449c5a96f0aa5f476873222534b89534f4868d107f046a222f5371364b44dd6915f26eab8b511128c94a2616549c5ea0a1369085a41a4bd49c5a513166344a992d073484664829524a51d09ea562cc5a5212a60b34fd131264b48701f49b28a21c718445134fd2721a485470a71c69d8484828fe6185749b1665ccb78650a7aae3144f0bd3263f8990852a41669e89eaae9384853725c10e3fb1a116c189e93117c4c53910b27ea28589868b82c4771531512be4b49baba2c425cc307d4e5131452664fd051452a43446190549c9d88992721c46455cc32cc55c25d4533e03e9c88526662c219771465bc2c451973154938a90c321d831211a22cc4594e07d654bd07310e314b28b3186348968c34ac2beb993f18a5945152b4c51f2dc23e0e658919312154988a99524e48e8972de0fe8b83991d13cb711f13255d3b0da4cc4889325e28cdb))))
(br 113
(br 131
(k 8 24 0x1130b510e28d0b2d62bc3ba425445b83e8b7254252a79928e93924e4cc2428e98616f29e4a52127223c93a46169475651320b72bd3b09497a2444996b28a51c9d8c327eae86495217a5dcb594723a4ec898af28a768a185787f2525a4ae9aa3b42dd2714615c1266aa261aa48c8d11e23a8585a49695e1747697f226514c33444fca796f17317a5b8cb2ba4e45485f11e1869da2e0fa244368772922546888b30626e25d132ae5b44ecc30b12f44c87693a2b4214a907f28cdb)
(br 139
(k 9 26 0x4742e8d114e14e5e9576945987748412e4d8fe254b38889621966d89111d0b296e17c458a753d930b124236caaaba16e2ca2424d8b116a2ca4b8a713252448a3a32d6f02d23ea9e8e85f4ec31224216e9e89b1fc25d4327632c3ba3a244ae90e14e26cb495d1f642d7f0538771662449d8cb474bf032497254bf8771660b75a49185992251c5a87d276b7841b3e0ba5953f13d10e2344c91616725cb10918fe2cc21cb12fc50ca395b16e5fcc796f2c655cb09670f621d830970c665a4e2e614e9b818c7f21c2dcb336e49c49cbf0b73ec65813cb726c2dd3b4bc2dcb294f17a4bc4193b12a29c658db24622c5f88723c49c438bf0bf53c6588f1261cc3883f9332dc6d94d2769c80fa438fe07311442a8a28a908db12a4cc9d95228a15531a4ac9989ea8a1b69492e4bc43afe12e5b84ba1605525c830972d44bd1d0974844bd391434dc0fe53b3e04b91ea1834a8e12aab8bfaba32c3b8be48c49c988a72164e4b19372662d40ee5b9556345349d94925ecb86aa424756f11122cc3)
(k 9 26 0x4f48e94b25e4a40bd1293252f1fc4888f2de48c2ba922c42ce48cbd0bd4bc2f499122a7842c7f34425e096bba169f89f94f51c4349712360c30d3b2560f21226185a9621629c95707f1a2b488693f3b49586b03b9b659c9c8370c62648e8a709b152355231326249694d2f24444995748c998919da53d5104d96a5e4889332ae5a4b186b2722a5470db4dc1320e646aa26180eeb38b511e24c5393f4eca58472468c86183a9a2186869392d21ad2715124e2563b93715712c549f6978588b525c28e2929198653c52cd525212c2344e5272321f51112b22ca18a91da36c872bc4bc53c9c8d524e24c7d883232578a78db4ec1b697a6e11a4885392a0db2bc6491e50c21d0b0af2d421c7b1374c429c9b15225ca31471374bc4dcdb44c12a3f89709d8fb246b395e17c598ab962306ae88699f2ae618a90bd2528984b8d223a9582d28e86d9da5788ea7e574918918aaa3a67c9ea9e2a42bd4311d49c8c8b392123a9d89fa160632ca2545a95e4b4ae9869b849d652ae17c9d8429364e44987725a21639a8a17a23a2ca354af12b242a7a6e15e6186d8be23a598bc9275144790e09e1f6938689364e44347310d26e8981f5374ac26c939392cc4dc9590e0969f8278475871cca284c9662384e51309911c519b623a10e3fa461b63b4438fb246594989522269d9733065e4889575545cd13252264214d11233545e53b232246938a92721b6d4876a622522648c9392d45a46d937594242aa95b28e55cb493323244c9d8472a29f88ea565786891126e2a29192d10d2d499899a42256ab93b30d2f2dc46436c49aa22748887f07f4bc5188e92f2c45386aa4e0a65485489108b4350b095a4e474c90af2165a849c872dcbf)))
(br 140
(k 0 0 0x0)
(br 125
(br 143
(k 6 21 0x28a95abe2bc4c88d13a2ccd115a618a70b71a4b68888ed2524fcb9a6253c2dc3ba4e0a730c4997a22c15e618e61864149118a2a430cab)
(br 73
(k 5 18 0x25caf25e9891d28a5b88f2be5745449129612e39846ada2145394f27e2a46289b)
(k 9 36 0x96a1a1543c89d28a32c9483f2ae10d544a698d2ca122969452ae0c82b09395e4452b10d1272bd49057a1a47971057a1a344b892922255ca38da07715c3440bc888c9434a187507e17ca32e21e86883fa1aae83192b2524443888d52c4bd2130ca9821a3f85b87511a5193d2ba5243d8a115a0869598614c358579060939a26191e54c1fc3492318c1fd2126e278524af2424aca39532ba5e80fe6192949c319452a6574a385a9a22dcab065852527072534769112bcc3127574518658c62ac629532cc2bc8508696e4ac908691422cc5e93615e5482650d0f62a45e8572263983e91616e15e574598b7256938d50b744430d4712f1162a45b95654c970d153c03f95e264624972dc4685ba4215e3994b0b71651fca98bd0c9524ab98313a10ca5abe619472ee18623aa18830c662c5728a0fe1864745a9570c35143ca1a08c2b83d12e2145e94e28657c9b09753c0ba2fa69cc387111e63c4bc9715e3b89d097284948554af32451ccb17a6197304350c7692349c07757ccb87114232c5e88d35e50c1fd7f31e0ee5b8732ee6194f5742bc8b11d2a4444c545c2bc9394714e9f826c93826d1130cbd1461fc14654c9c92a264a29472524449383b2dc13cd505bc770e652c64977264538971232f449c9ba0a60cbf891849cb71dcaf0a31861d828cb714930c28d110c32f4258618e635499861a469784b4a31862c43251d2ee146918a717a28813661ada54462aa68686186952312e9785f0fe59c5b4a8a8e0732c47708694654d4f0b123410a28d0d2dc28c9192916a514648b749c630348b715e3247f13a16e5084a94e1aa628578e614e26c2c50d1392dc7b14f2f4978cb45c26c2c51717a2bc358cb12e9f864818c4f11e1dc388c51225088d16a1ec26c9695711711d2f55314e27459d0d20a5b91314522e5fd830d517c658a312e2bc8b14506506545cb72a4d7)))
(br 118
(k 9 27 0x1071171a28e885a3e20e25ccb04f2dd3f25e2c425cb09224b45696d2a230ca185f0a2a0e4b44986d2da2b44e891106af88393b1262228591e0b75151f02845b91e47cb68bd16232c6a91d30c628a927e45c8b09f8910da1f9172ac16624c888c315653ca18834741c50717a2526595d27223c8f8fe0569662dc9592e988b1897075474598d52624bca336c30c8e94e2724f498882a426242729dada2da50d3f0554bc4345487f2224f56513b4b450c47ccb28e25c50d172464b49ba9e15651c4b9371ac6a8a193111f5b49688295230cb318b2864ec598cb2da2a451c6b58c53c5b9315443a454a3a41c5a8c52bc2bc51d2b0555892dc23e54cb72144b898a6e20e47ca908720e30c8e87b122a288391d5442d25b93d3124aca98712de1d49685baa22452f1690f62be548af20a20ea88c49323a48d05ba0e47c5796f3126a89e91d21a444a68712522523f9512424c49992f5b41fc838ad2de24c598ae98626e57a8612d2d25b89726624c3f9111961628f8911664bcc536c3454b0bd28d1310715e30c9b16708eace57caa92d2624a49d93929ca284391620cc793f10b1564349f92e45c958af28644d27)
(k 9 31 0x1662d426c6194e2a4488658b30ba4cc1f45d1fc9d87719613c31a2e2443250b32e32c3c85eaaa4a4a2a9e0bd42ca384b2e625d7f2de5388e99528a245050be14e26ca289112e4149987712a47812c2e92d276474aa9052f4284b325225e918c930c49d3f1651924146905097a1163f95141c2d5130c925e51c8292d0ee32c9d93f2263586490b2342843493a10a548869466b84a4c914632c5ad0511e2451f02cd1711a4cc5a8952ca4b45496d2a228c839ae57815d2f4c335c3b95327e0bd1968585f1924a49b2720c90726ba2e4b49d88b95e4ac42cb31051968989fa461ae5188b2c40ba598bd23e5588b91d24c11732d0b2fc5946b89c8475052a4a2929011c5735d4311d0fc8b26e20a11664aa220a2fc83abe28a4ed4709d9962ccbb95317e3244b94725257d5d07d48c17e5149742c17a6b8bf28a9889188597e4dc2155128657c8f8a30d7254ae9052724a44ba6625a5152f10b139254a189ea0a51447c42c8f2a24750712f12e20c93052ca335c4b8b325e1dc9192b2be3f98617a2142baa492a26250d552520c3574a58a910aaf89888e90a9088593d6145a4af8a94144c4afa728b85f92d1964bc4a9331662445183e96216289905314db)))))))))
(br 102
(br 147
(br 121
(br 87
(k 9 23 0x228b095251c648312b21b41524e43c88919295a0a4c42a4829394a4474998ee13ac582a4ab272be888854a3a4a83691d1f65982a4a084aa8e27eac8b54ac839792a24e49486d26248ce30b50a94148f0505111868e96d2725d48f86526623c5495928ea48829492824744f91f252aa814938d1d4ac9f8891d24e49d94720e3249188f2529e85482345507d6b45a91118a4e45b8a515a35d290494744f45296d272328a49560e123c568c110eb299531a504bea7a4ccab95922227c5a51d61463cb4959292194ab96523a4c4888b313eba8548ee0fb5bc4d9312224a86153d2524ea2e1075649d98923e2b45a8b113a1948e822c4286191e5844f832cc3124214e918f23e52aaa2740d21d46b8b1136295551869989e88a0ea2c4b508e912328ad4a45489495616ac28479070ca4fc23d851361b422c658ab3ec23cd704f4cc51d2b1611dc5551d0ad0ee26c5492b1f65989993a1863169193e828aa8c316a71838d1d25521)
(br 75
(br 139
(k 8 20 0x9f92f31e274bb13e5cc3d8b12fa30c718a91292ac2dcb303c9623045f4ab1d22b4548b50b327c70842a8e23413e42a52a48ab8e32941625985a89530c38ca528e5084a42296e16e4385b9861dc4a46091a2528e84f8ae0aa1c8ab1291132dca5a7e2520be70a8e156718468b72ea284978ab16a478478e925238c5589d1c24c4a532c4c4478852a615c2152914a42ca58bd90b29629545226296b992b13a256558b732438c9f89d11e1d2898b50b54a511)
(k 9 26 0x5589b8ab17632d59111344c5888a52176528528c14842babf93a105504aea7ea2815d294844d8959f65842ec3292b1362429fa6e06b27c48495a3e4f53b13b1f654c6313b2cc0f2588891922689b95110a2d82b84a93e888aa83849f2ea2cc3ca8a114989960e2504348591d2224c28a292a0be6486589b4cc4acfb2744eca08cb2222429f8e923c4ac7d8e10fb484ab15d07e0ea428cb312294478e11134f447d411294741645b0794444dc1e4b14ac62c8e91154c18244451a3e4a8b28ac8b2559a25b8475592ea554c595316238494a9209092b2662d44851d1460fe598ae9f6bf82998b23c8584ac38541514504d12421069486886962c28a9fa3a112aaa3e11d2549889faca0b66895514a2d55311f11f2cc9f92b4dcb70ee284a49522ca0ea5a9212ba2346490513d15a1e52908f30c5049b22216a20c9f08f152898958920a947c5094922223ca891316a30c5d8fa6782ccc903e956548c113e1525a82499e2c42a4a508ea427d8484a94ccd71210a52d4549c619613a4842d51127ca98414b74ac23c631111dc20a9b86511e4bc7089d2ba4a45b91130c4a45592b16a3843c89d2224ec4a4394cc27cd708f294718474708892d42dd331ae38ca49525d4608492d22c8ad12214a5489b9121961c48d0f218658854847986238aca9606b2955712138c0fe5b90a28a28c3c8ee2ba0f28e9593840ca468ad13a2d4aa88b0ee2442dcb12ae5d84155d13a5d4528b52be52c95a22162a49a20d1474478a513a5143e9331ae2a45a8e125430c5b94b1764bc9d8ab2da4ac8292914a5d4b293f2a26489493b4f507))
(br 93
(k 9 27 0x2529f9211463ec65a2e47c27d211d2244828a315a47847847a2e23e8296625433d1d04a53f15a1840b99e29e8b88d1820b51112922e688c199e4148f8ad2c2444a08891a251474a7e58c6089205d2465985729e2347b0b10694844b03152911e26e4682ba0a23ab993e18433c8b9112d4458688b63ec8711f2822d45689b1f612c8e8b11114a48b986222514ae9c212147c45888aa22428287b25a48c8995632c3e8c32264dc468b527c8f88ba524f4b192d2820ba2d28b85896a484308fb4fc45c678c316a2b44a87711e458ac9a222ebe8678cb0ee0e5051c212c650cb2224e82422546547c4d8c322e3ec998b313a5284596529e242829921c257c8e8414b59169086129e13e618afa660663189bb0e0922d54109f48c4849503ba2653ca18c92528b88b89516c3a44b49d91112a9f8a315c5142f91f3ec2521fdaf0955dca78998be1543c95108b33c96aae2ac28a60c5a83ea8255c215292464f8710b11241fc3b8852241e84698211a474950948fe304a31292b42224a8ad11e1c49e91d1164142c9566896e2ba04693e458cb02a57447cb7484574390b753c5a84f8b7072588588b7272274479050960e4aeb0a1594854911d13a889330b616e16e5589d13e554b692d0b15642144fa2213b1948892d4dc594968ba15d56557111474a48913444dc6886896f25a94868aba2baa786348c0912c23a53f444574452fa2749504fa422546194a25e6484588f12a67a0e11e53c5587f14a4fce3)
(br 63
(br 107
(k 7 20 0xb30b61425a8ae0ae5488515d2748597b09d16ac282b855184414588a55142cc5b9961663b89f8b32541a45a90519e1ec5744e9162524f894b122948ea422460d22c2b29524f46790514a0d29085b26e25442911194484525294cc32c4854527e7d8a08a4a424784f91114b2cc4a87710a2dc27c8b28a27517)
(k 9 33 0x1864ac26eae8b514a1615750512b53c50c8315d44c2cc529c60b32c43184908e2b4428a561415c6192a1422552133c12a3245a94254894aaa0872ccab0c58ba6584ad4912a55c628a4aaa284b285d2a64751708f956222658b512a1128288514a1e4d10ab0c145c7711123e5a4c28a92a24846590514a4e84a842a224782cc174ab26eac8cf2fa2747196b09623ca38c95142d4598854f41160609463b8aa9162b4298b30d21ac5285984944d370770d22cc7093a09a2cc6186916c91aae2262148310b4a49f82485145b2424fc6531657c1984593f07715d370be1821169b9213ec0ae6886b25220ca30ad1371162b96613f1949b832a42168948fb0d12424fc3453720a3287d9661d8619370332247092913742cc581f1f64ea3e2a21169f8b324213c7492335e4788f99b13a1160766884f19258cfb26e42c2f86891e1a2248688ee0925984ea6623e89864a4248c9e9561a257c9087510a564748e110e10a448c516a2525883b1664ac4844cc958c510a3a43a8e11862d93f2744cd2309d3ec4842a53f23c0869f85493a5599604f9664e8650c630c2185f27e62cb79231564a51708b1a22b4748c92625445992922e25403a4f961282039252559a23a4ba95107728c4148f12aae8648e92520e24a93a8896e08b2a54514a0e420cab0a91f422c4f1d22249196e214ab94912228414c8889f88f88b0ae42d452ba0ba55905129444919964f82a42c48b2dc418a11054449d0558835944484f13a5549088554c2941165b956308aa9112525bca194f15947ca995729258d330458ca2acaa8a12d422d370c51ec648689c60ab1dc9b957296214508472464bca494610548452c559a247871a7a1112425b8851424a85494520a12c22d2323a294518c912a4d8458a91212d45b88533d07))
(br 69
(k 9 39 0x2c226c8e94724650ca4952224488a30aa4440f47520e2840dca510a1427194f03891e594a090b23a13c439111665a8518a285323c428a111a21cc510505311e59883949484718851a40ba38c7483b11253c5a8c94dc528a34ac0572ccc923a2d452907254cf0952423284715a3044e8889961962c4d10b314626c33ca125a2568889092a242ae88f9a211e2385a8ca274608c91966182d462ad65f4aa9132165041d91d11a414528548b514932c650679291a5111a228a618a295a1622a4c11452740ba6791d0cf1a4a091115a3444e8a548c5193e05bd554a49586518665c5695d222474cb2168b82f8c318a09f1f51f22e5584dcc322213cbf90b1362a42f8cb27e53c7709f1211a29b94113713c27c9b12a0ee4846752b4fc26ccf05899e5989f92d23e548908c612a484599d232c14c9097b27e26e9589b03596a1a420c371464849f046a3e4f4438ad13607c26c9f0ea3145b0890d226e4291133c20c6313f05b4ac5152132c4fc90a4624214a959f63287d89f45c27c8f8af94519221d2125a0d632c3721644442cb7a0e18623e3255d0bc2a4aba9e20e6dc4f8c516c27d17136196384b30cb4f447ca309f48c504fb2741dc4fd070fa44c948c91f63448b8b31534843295613e19290866c828caa28c3064a425884fd455045149d9662422d85a9213a416b514cb45c2d429a220b547c838852222826885b24245d5323cb70a90a90962dcc5146294444ae96a3242949505b8cf1922b89b2cc27c648b70bc294649292742225a8a523c294514b711e1b48287b32c50447911252324858571660c95743293d23a5585293a8b89498922e4148e82b9662525a8a49561924a51f484d7)
(k 7 21 0x24651c59a92234648a526623a908770a92ac2ccb71213ec2dcc12a21664e81dd3716a4f4369492425441f4c120e18d2b0cf12f2cc870b32564849f09f18252c2789b13a12a908a111e256678fb30c256a492f2427182ac6b0c620c4281ad1f2923b89b86b27c2248f07738c27cb10874bc2149d11f2ccd1))))))
(br 113
(br 103
(k 8 22 0x2929f92b16613c2d9613561175243c95a2261885525a0a70c326d2f25623aa59170f663831c96a46a182946495a48ca591921ab998f056a2e234589412524b48c92b24258c9caae4ec4ec3d8508f24b82c5132bc458254a530a1b4a89410a72ae5ecc6985524578648aca3a52ca087b31c294a31222b49c852ca098e4ac2557b4b42bc6494144c3243d8ad21661c9592d10b28ca883d90e166618568c32840c945c952ac25445cc943431c508aa23232aba0e22cc2463a86d22cb14445d459d3d2422d2b19872a223a23a9095e5cc294a90c711696870aba18e524429924ec4e49696744507)
(br 112
(k 8 25 0x48ccb22d1727e434368658d12c43b89525615a548b515624659810e458572562aca716aa38a18aca225cc9c9234ec25c5d88b15a2d4c31231522465da5e15a2ecfb11107f32c6885690a2d45993b25a5bd0b11144c1ec445171862d422cad12f2ac2ee8892b11132d0b04691615265a8e112254aa93b1762143d9921632564b44197929c5485296625c4790e5f88692f2922a4a38d12a64645a9130612945594328c13a2ea598a74442465d4a532c0c66591144c2542d52f30c1ec4448758c3448b8952822a45a8c342c1eca308f22e9f98e07f18e2d4bda46234b293d10e2928e8ad0cb4fca0842a3255c4653925628caf0559a256442ca513a544ba868a8a2529f8baa32684564952fa4f427e9e891a726386394910a5448c99215a8e8638ad44507)
(k 9 26 0xd11fc3045684756715657975434859532c442a224ec216589461112c48d10d23aa48318f62ec41c9710d4ac41c68a7e21a22d21012e8888f5748e8b52aa514979628b8458912fc1fc5f8a32cc2fc3492a25e41ca918e0ee11715aa28a30fb1ed2f07742c42c8b12f21415c29c7b0e22143b8ad55c2fc8b8a125c14e859172a25044298d16529212a9188f57412a53a3a1b5110b30ab25c5544794e14c3050d10d10a0fc4b8f612b2aca31172b49f8a90434ab1fc2ba5eba829cc10508ba87eab854a5e8b85395a1c44847b25a25c529452ca3ec478a321c22e444a712328e5bc8727616f444bb03f4fc9685da5e21451a8623a2c6474a593f4bc4450d147292654a0a5a3ec5188891d15285821c56a463ec3b90b1522842b93f252ae92111732aaa89790b514c70a910b32a18c4b52931c52885a7e4ed073242cc568970ae87112e2b5174445888894218ec189184b8a511a12e4d8aea4629d1709516a22c5095618e3a8ac88b8a5444448872963ecb093925e3b91e0c70fe9191747414a60c8e98e96809a47a2e48d3b061c458d145c8eafe2463fa5214a2ac9592116221c8e92325e4a4cb08893b24297863a5213c4449712322d0711d2422a22cc4a97504f4343f86891610e638838c14a4474948ab27655c388ad485230b12d44444488d25248513044a3a7d92b2bc1fc1fd1142c25c2551115a10b4448b2520fe25cb286d0ea484a29550f6648af2fcc3)))
(br 125
(br 99
(k 7 22 0x64855d17214c911759461864a1a3445496e087324c194128c28a2b49c8a92dc48a0a13a11e548910c61a4a08871dc2bcab05798615cbb8852845d421c30c3253720a214a394128a5b91755c508ab47423a504b3aae8f8b2a7e23aa4857a5a23a414474175052a49f92d2922ac10a8291f25a4fd3932c505571555248f992564b693f08a282ae93127a1942e98527218c5a8c528a4b4e904e8cb1fc4148e8c3192484b195f47c32c4f27e2850b)
(br 107
(k 7 31 0x14a9791d0c6594ad94f26e2343f8a7262514b395f11e32c4d96312f2c63d8ab41444d1714f50c1564344e92d2ae4ccb712e20c5195213b2dc3252f25a4a8b28cb19245d0b113286a089d95f27228c5596115250485aba20a4e428a5ba2e11d1dcae93d2825445088515650cc951c2ad491210754345895f196234528632865f49c94120a45d230c108b3253f)
(k 9 30 0x25c23a5544798212e748c516a2741dc9528248d490c14ec1dc434952dc2dcad0a728c29c628b326e274519420951fc44c5b91e5845587e22e4bca49212862b4af89a15a4dc478871566883b8a4a8a2d85ba5a2ce4847494920a8f8a090529228c969512863841dcd10b7197262524b9a5e16e9ca1a22e21a3452f12a5589c8908ee50d3706894a234648b5584304294c91a259845c8f2b445c325493a42549d2bc16e304651d22cc29c9d90b4dc27857a861463050d15695864845cc306495e55982182a4882a8214e318648e21868e868a8609795e479624b42850b0c321c21ca30868d10da2c42e91311625c8f3841748295a22e528224b10853041dc8d13a2941dd1d10d117344e10ab8eeae81dcb2a1a5149b89d07648d6710d4b40d130c4e8530863b9331064745397325a48c7928621650c1dd174ac294950952163484291715e648709050965cca0845d2148c9690b22c4341fc2faca3196e2ba4ac42d212924e4558b347c42c254b709ba3a9088f3a4bb097434548530ae5049090513a12e2f8d127e18c59a5e48c4188b0e128aaf94f10d13c29c5485494a4786194621a4fc7f07f22e23c1c93f2722942cce1282284688a92ac2ac8b83ba1a58825d1721c272868458b15644848927a4b4a494110d4747485910e18668844ac214a4148e96620a4e8529524fc614369492a2594688ab1494349691d384af0a714a8f8998b51a22c44149d08b51c348892b221a9188d10d2264e4ac96f0ee55c22c632468b89184ea26a082bd0d2ac1524e5051125644188d2463f91f0515052a4515174742c42b4a923a4f4868d12c2152345630895445646948445c2bcd112e618688869c225ca082fa2e474b314f0d11fc8691f42c504ae92d2c2474e92dccb)))
(br 88
(k 5 16 0xcb29c958d116928a9491920a4f4cb1394ac9b95327e8394312e2ec8b88f)
(br 112
(k 9 28 0x94822d0d18a4bc9d8a5122888b523a414a594127a21a594488b52824749e93b4fc2a2575116144ac518b51222252d15751428c28ca731c3a4a909f0a50772acbf28a2cc9f8598509562744f8fe13e2b8538f61762525988321c2cc9709f16b2fc3450d12d2ac4352f16b4fc59868a4614a8881a5410c24ac870a314527c5f8ab574c708d14a748259232221b4558c514217e5198665886832916a98618cb1a21d29595a10d4442acd114131c55c851162ea186a29d21d29f95347c5295135a524549ab10e52cba95d15e58c344578b71524e9962528587b28611d3452309d44c4a8a307f2460fe5153330644c4a88b06499e5186898614a4b95620aa988891d20a51537065a4644c274ab13e54cb49571861968587723e2c6b28b3a5e0cb5751925618642cd58cb16a88848d552ca5782453918682861a3a29225e428e9514444b2959123186ae8899562269e89e9965ac5254513d42c59422d4547447418d3d2bd7531c3448295325222658d0b2924ec578872869fa0e16627e748baa2613a2cd9d0a5594318b294219661865b0e4eca99630fe22c32cad45c2222ea5785096a594b48d123e5148292f0ee16e8998652c558a92764fc8f)
(k 8 24 0x44d1728e2149b89f11748c5a86511313a659832765144b91f176136678a308e89fa528f88f8b3214ce8b70ee24214e6795d2d2544a38c91469d84f4a52344a4a299627e4a4ab8b3504276a892f28e30c249692564c4a594123a88835c34a1a282958869294444a4c11522469fa6e12932c5f91132a60c1f92b1362a444d1710657c4a86310e28c4ec299164ea1622219529448a1a1a4649412624f4aa8418c916a4cc618952ba2454515d2344e8c122e4a55905499633c8f18e09599e8e92d4dca894f29654c918b514a8892126644c468619114a44f488a161862ba888a523e2bca58871464ec4691e21630cbf13a0cf25a9182aa521f42552f2224ac31d5d22642c9d93d14a648af8ee19e6b895a7e2a507))))))
(br 150
(br 121
(br 87
(k 9 26 0x1b6534459072ca47c4d8850a51d4a08b118a2d436d1d0ab242a485909d4ac0a947490ac227495090ac2da86d93e1b64fce10559392551111f0d73ec21d2123a2d461823cd722ca38bf02d4ab4850718a1861ae6d8c60909565488913a4a830cab2be55c9d92122620e9f9714ac28e5488b38427483a2223e2946b93e15536ca3a9233d6f0c90fb21c8896614a44c8391f13608b24635d552962fc6491f25e4fc998b31b61123245094a9088389f13647c5988a065484a91553844445a4a92926284cd210ad1d462b6a2f655d654a441c41ca38870ee5c43287130a33c4a885484a08bf14a20e8e91112f544709c6022936544548fa28e618ab94f156458bd8bcaae5b8325410929f894a422542c4b50a3a5e22ca50528ee7d9312220a5224444a384916a588299212a47484d99230ccf0e11b61b6948c9185504548952224c5330e13124a4b28a9133504498c32fc16214a444770930f21a4a912a7d95f23e51c152588fa0fa9486111f22c254b51d22665044599209b3245535d0d)
(br 93
(k 9 27 0x24442c529134349083e8d62d448c6311d2227d89f98547c21a2d48e92312618c428a528621ccf2cc1225a88912a18c6487709b504bf09f1624785a8e21164441b90d0ae30c2898a10e1dc9994919222427d0d11e4bc2c89987911e26c568b510e308438c63ec3e88b38412213e24c5d1562744a97e688384a492928247433c6918228c2e8b115a32438a3e6d8af82f9b632c4d90b27648c16c4dcb52423246249c91157c36d3b1963ec21d4f2464f5570651b66788f0fb29e7488688f24233c9e93b07c3a417c4faae24c5590b4cc0b62d5571563ec8593b26626c479215ec57c3843495f27c6d9212ba5ece79b7246c18ab8a687d2ca574a783ca2228a8988896a26694889a164e4648ae9d29b88599e18a4a49d965434294345452665588ea4632d3f15712a44485891a263249088f9f607c4d94604e8664342b45b2464e447a3e32416ccb1362427d8e91561b86d86d99ec38474345110ad36c2d52121a2d252889a7232450d2913142d370cf29e9d8cb2462789c89d16a54c9895d0db4fc628e90c23244aa825b8b12662749f0c61c4568ab1462445f8890b510a5a521272624748a291d1a4654618d11115949509f1a236c590458770e225455a425285b8a296a36c9196d2424cd852a230a2d47489114247c478c319e544aa8ab9b64855d0b15245242952112a08b485292ba4d8348529b6254618791d247436c5131442c5b8cf32507)
(br 81
(k 9 28 0x2c451d21256152838a9a3e23ea09512161ae8e911054a62474a891120e9b8e90c332447c524d719230c838a0ac24446d8869c642c4f8ee23e4448987d166344a39070b50fa30c428d117e2cd290a09ae44cbf91f29e23c688c3216868689c621a444fb033d2123c5f8c52e25241f89790e1528f85fa1620e4e8ab0bf1dc344b710b54c598318751b68684846d90729e589aec38278c90c930c588a92526cc3159723a9b835d0d22647cb897723a36c8388fa9254c344b711d0b54bca3a422a630c5f8db10742d330b72cc4bc83a6eb7ac605491e86949166484679112261ae9b85f25615d2a495a0e3446185493733e5f86b8c923a2fca4aa20372a4630bf1661dd0b10b18a35c8390e075252624d724244c838852a232441d0b07e2528885f8d723a485375bc4a41f4a92922cc42c9111230c608bf10b2de689511d24fa9609997e42c2fd0d13e1ec2fcab14f44c4792f4dc439c216253c2f90b3125b8fb2f64c48e93918a16e95894966524106949b6166b68a089d1c4a88e909f08696e4a46512a54a3e51c1b643a0e13e3a5111371b64345999223a708308e1095137474a511d4bc3854711d2568387089ba7288897a4614a4e897a82186434c92fc4848685f22253cb597b0fa3ec458d125636c5889b21651c4f9c61712421666d87a4acae92f2b62d43144893e16a1f4a08a1192548574a941c2949518667894826c24889142948771665eca99625844a51d088a525289d1553244a44346533644c8b03b96123a979f62a23253735d57)
(k 9 28 0x26e30c2b88312618c388e11960ee254314a511e484a492925e1c2648630ea2243d8708ae23e4188fa0e20e918932fc4dd4309f14a344a694125e24c5885499248c318771b64d841a161c214f4fc90849a3ab48db2e2156bc868a161c28693b0d1444918b48d108f2a4bf0ab2464ed070a91a22d25853f28a314318db4a423e5488f9c21d48892921aa08449d221a6496e23a4bce31550c9214a28a288a224a18a10a78a66292f0b742c3186da462525f84da9218454854a0e2a667d1f1291422525487d6d453442a4224236c44885474162548912224a47496a1924a8888c910a24caa91f2164749089f12a9886d91d126444fb35c084349b633c9589f8ba35ca99d11a213f31257c599211a5a947416633ca94747d8d22d6908db18657468a9a1520b54fcc48e31561ec9192b4757107923ad08a68c514f3124dd1d16a8f8548d713ea088e8a212128a5c4b716a3046191216a2b4608c31662ac2d97913f244d09411d4039aa68f895a6e48c4dd0b4fc4e8e31560d2b890d0a94745a84dc174cf4fc2dd0b31651c4e8e31564344385b9822e2908ad5e414a1145a9522249e8cf31248cb2a0e5883492112228468829ea295238c3a85b9123ec688b53128e85e4a51e41d4bcb421445905893e33c8697118624c4795328e35d490d727626e8f92328233c2d89fa1a9c85583496e33ce9026c41a0e2ac6594116652c2dd3729e24c2dc659ad19e16aae92129258c9b8b347c33c9b9634353f10b4ec8989091f20e918a394329224c5991313f4743a9210c64ec9b89b2c642cd712116d290b71ae27e8589f8ee1ae9d88fa2616e35d370cf57452cab8be29236d630b721c47c8f0a5a42918858b630cc904f93b10744c5592924626227d0b0cf0e92d4b74fc1669f93920e9588389d1c62ac859292e2156868b758c27c5b1571ae6488390b2d22544d9a28886481f24614d2dcab3848b))))
(br 125
(k 9 27 0x28cdb09796e8f897a6e29c9f8899ae18e23c4896d136314cf1432b42dc628a918e6581a250cc7266b496111f2a48685ba5e4fc538d715a85848cb725e514628db1a29082dc4ed4336c998c51862d4a994725647c5d8a30d748c4482acaf2a436caa94d48426e33c36d212bcda98b1c62cca095311628c9591f28e2ed6904596e28c538d742cb10af1ae33d4905b95118a42c90af25a42c82dd373044dca3097986448908c3624544e31962ac16f36d3725e1b68f95225e2de578a317631c449ae0a93125b8b48909532dc62856812aa195a284b08d2548a99226385b9661690a931ca196e95839a5e26ea594933d1d0568850a509542c9116a6784d9864bc33cd710b624244ab06395630c5988f16a388b887b6a4285510c719e628b70b7116608528750ab18ab495e07118a4346789b2845b98916a2485e4578bb0aa51c9f92b25e3c98916a314b10bc96e18c638932da42cd11460c5176678284cf14a6386295614a5784a8a51223884d9861762bd2f0911642bcc11a21624dc979752ca21ca69532c61641d495057a1a478ab1a22cc6396e9ca221672549b81766787d112274b72964cc444af1111cc2224acb722c9d8c30c618638819e4a98e30c388a10c622c9d89d126505432da3488896624297851c998b531d5d143524514aa8ba10e9f8a93a436c718619968688b0cb2cca698516f2b4b893b149474498b52bc2cc9b91d2ec48d3f22642c2ec21a57a5e2d448953116888e92ba054ce9152c2a3e4e49d90b2224fca19494ac4bc36c4588e96e16c4347b122b485795a0c423c592962462cc89a725242cce90b715a2d4a933c15e435691524e4a29111161cc488ad3444e5470b729248c9586316623ca391321622c548bb28ce1)
(br 113
(k 9 26 0x26e679571921863441f4c912f4445a98e0eea882a4c738418e9797e12f31d3f13f0db31c3d8ab18665868847853885384488b510d2945893310e54423d210c74752f08e9492625b49e8e115227e8698e55d430b113d384cb1214a47249497510e164c495d12a2fcc28b10b1192678d11225451148c51c2226482b5472da24cdb06927c6185999e638a19694ac3d8a18e219251c678b11662ac2392b0eea69372a22a45191922c58c678db186574a992b0e25349f88e86794e30c97a6e32c68827c8895a1c47082ae9ba2258c9f8a329c29c4a97e13e6584f9a25341b6a58bf2464dc708918ad1922fc678b1a22c38444a73164dc5f8db5ac4394d22697845a82166166978fa2d425e568cf2522249189794d2d2a391930cc742c31c588a52424744f89b10e4649b831c95165434c295d10e888a712f15aa18909461c265891a565d82a22a5672a65252f25622c2269787b15a36c44cc31661c4385370b5464a198e25e30cbf10e18e5754714e9c86493f25e23c6d8b13041864d9452261148591911d28a4a4c917622ca3aaa2bc2bc750c3304c48b50e2465210949454843251d1642328eb0a0c94a4c4845a16ae867952252324ab12313e28a679331925884a8c329452c2c51d2ba53c2bcab11e48cd1055a169d8689852a2575650529a220c8589f26e52c5198514e12a648bb18219e428750d15d430cab16226ca8a220c742d3f05191e574398c331e21c63cbb14b27c24447a7e0f6a783248f0c928c908e2276ab8ae847a7e4d8115292a428c978eba7e8582c4a715a5accf03da1626c4594d0ad4a4164a50a728c3247d0e246430cbb07d2a4c736d07)
(k 9 38 0x7d06125e6d93a2a4a288314a24c4489511e998aea9e324b712216c85a2628ca492125648c5a88714e2ba09ba167088c96a5244a9212ec1b68992158c55ca729e678324e92924848b1a251c09f2ec998b51d28985d94e30451a3e09492f36ca390d42d4b14b19e61855ccf0cf4a4a78a716a1c46294b2664fc648a941c25e8995f23e54c9192b1075ac0d26488b0b736c3a89313e2a8a91731161f82dcdb10e24c2912f0eac4864af2113156a783f2f22a4cf08396e3586294e4c4598314a725e5345987d1122445493342c33cad12926642c598ad10707522d11088a164a4a723eae813e6491141c329532964acab95f09547c9b88899e2749491928a42c36c7530c16e2a4a29391166da821d24a4a991921a4849c9712922a444893282474b509f51c50cd710b2946898e10b33c5993b2f24cca788598644c4a94121a3446b97e067a427493f095897a2633c30d4310e24c709d257cc71074a4598a92e2192a48d12824642550d28e19235d1f0ea294589232bc17e14227c4891123a47c9798528228a5488fa4620c48c890891d4c70c71ec48c8694a14e4385f8c20af8ab17e14ab08b325e1ec1f98e55cae85542c438a723a44412263a322ca948ad0ad2ec4a55510b48c9c9453445754f11e0f25b9493845a8859862c42948b15e41ccb))))
(br 113
(br 130
(k 9 28 0x3f8a1a2e534972665689798e2ecb083f89307712e27c8f28e29c9b0971c455c45ccf0ae1dc438ab14e31c6890a2921887d91e29c4289f4bc618db252564a385499e5782fa5693b624998bb10a9c850caf1544ec48d6d4643ec51cad1ec3244b8fb28e2bc9491605f25c5d9230fe10ca489f95ebd89c8fb4dc33e548cf23448c97aa20ab1764644693b4bcbf05895e52c9d8730fe30cbd9510ee58c5d89717e65827e45c438d118632ca39792b45889d0aa565572a22fc9da16131216569a90e25a42bcfb0ad58c27c8d2b24e42a97b28e274458bf2324dd2b10b19e5183b81dc9b91624c2bd2f12e5e4cf1962ac518bb11e1f450d5d26651c2a4bf13e30c689e61732ec5146d96b10e356ae842c9f30ca7aae52c27c6d9461b630ca70773441925086494654848c8b33c1ecab0c31924bc999372e65b427d191a26382a48b17b28627cc192f19e2aca583914e508549924cc58c8b8c31521529988622e6383d8ee1162256d1431164285384f95a2c45d8f315653d3f04f8b123431039a7e50cb189798628c4da32152688588c3154554624a11a2a8a9211a33c5ac2c4d111a2844b0f32a42a415042a461c91d18e1464f95e28e11a9187b0ba21c8c8a718e45c258c31b62464586d93a42c6255132d07)
(k 9 27 0x9485983b95e2b2508579b6b691a1c448c2844fa2e28c4e8ad0bb09f1b6468ad41d431172a41a46188d29cc491909f29e4bc5694b42ca8883b0a0c341c4b9511824a81524a94514e4690b2ac2ac1b62cc3ccab0f32bc94a9a5148d09e91a498a715a9f8919074dc42cbf163116654918af0ea6382190702bcc316628d4d10a2fc8d33c3cc6196a11727c0fe4fc53a2e27cdb09f30c29d2f0f320e5786184531c1fcab17e14267867b0a069524bc8ad0a2564950592d2388a294b17e28c2a93b0c7186aa89514b3050b16114335e29cbc8a32d22468390b27aca89f8ba286da9a5252c4850ccf17e36c858ca18209b224bc9131f64acaf26642c8b8c717e17e598610a195e388ab15a3a8858b312629c638af15a1123a9a211227ea29555444fc524cf27632c619631a22bc2887f0c326ca88ab2d51d16a2ccf30fa2863a93b2ae2349c8ab0e221ca78ad19612e538bb048c948a6a8657aaa1c42d50d3122ec85a5e0999860d22343b9b632c42c4d9462924e8b69822ec3cc9195e2d5550db216c2a0e1145480ee6da0e0ee7992b216272a589314b32c9d91d25ea2852d4512645c6509b0ee1c45a8c315e29c54a6e1160725a8af33c33c5a85515e4bc608db0ea8c96201b2a42a4bd8bd91926e4ec58b0a8b8798ea1762fc4987f48c41cad083b0a4f88b93b29c6142b53f33c5188c90736c27e4284ba768592909b14320e4aa3a28e8692f0bb09b1662c420ea1a925cca792f45c41ca713f24c2cc9f1495441824697e2925486d94642d550b6a0e1d4958fb2ae0d291947252286978ad21611e4988b31c21c5988b9763ec6189f93e1822ec3d9292665389f99e14e9787991620e518838a331c569420aa88f1526096b29a4649b8ab1572329f96d1572fd170bb4bc4f8be95a5cc254fb11711625c8999e19ea585687b1f6114c7514c9))
(br 121
(br 130
(k 9 27 0x176458b707733c498cb1430bb5cd1f0b71969d8518cf51c33c548c220e48cd712352c1529da1612e16e4593b4ac2845b42ec474b741c57ccf0cf4341948f0b74eca990b12328ca585b85d99e2cc5194b11e9b916b582ea522ac568a927657c9f96f14a4f86595e23e23e3e96e18416e4fa6e20e23e304a691d27626c4dd5115e2949f1dc27c630ac8a612c1c8c90c224c6d0214b74dcdb0bb54c27c5ba1a20ea3a6610748c8f8a519251d2f11f10a2344f83096e0c29f89fa4613e97854a0e51c9c95914a2243897e12e13e1574a49596e33d1f0b74cc26e459390f65b413a45a562a699a0e19e27c478ab0632840c8712944ac47d332c61ed0d11f0e42dcab89b20e5ecc902e93e3052f0972cc21a97a9615a324bf30c1124a4514a50fa42c5589491a1242dcb115a26e54859ac68f92f0e290a6c4b084489f3042ba5148d0a43044290b2ec574390922a4bf04f8b147d490859434a42c5491292a44fd89302182bb865a3a11242d5916d28c514bc94311e554b091d26e28c47d832dc1dc42aa2838aca96688868af8a99371269f89f92e4bc2b5511572bccf2e64ec25e679632a24ec999235dc2245990e26e1cc5da3e1664e85d98228c1dc459962ac274c311f36c6249b9792b24e48688f99e18c5996e246192294db25e28c9b94315622c858b735c25c4ad33344fb)
(br 142
(k 9 26 0x9d874abe1a261c20e7498926235d3f14945c22cfb08b92ea588508b09b58c550852d4650e90ae9989f8d111a3ec998ac8852543a95518624830c7f292214c1085284a882fc6d9a91f65e474907186a285f9761d25b8a10a2a7e6b883ac214536c7d9312464bc25ccb2de5844fcd716e2fd5713f33c4fd3b0b520e45c6885098635c548bf0c14ec6d89f8b52dd370688db13e2a49791755d33159112a88e617b54c5a88b28c5784b8a95551715a5145b86b14615e458cb96620c9d92b16f42c2ec578c3073294978a31a2838345174cc5f89790b14a6b8cf0ac94545c1497933a5243a9951793453f13f15a1d45896a29a65442b12133136a18851662b45486516a9ba520d1514614918c32563ec431456946b90709322c5844a95e13e508b10ea08b3a48513327e54c9e85b926514428d12521d458b2a1294cc589360cb2a4b508522e6085f9611453053713f42c565512ac0b71a4d0989176564fb15627c508608a54bcb195110b2529f85116210a5a8979862aeb5824c692fc554619b52b25449b9b117e294224b510a614750c13450d)
(br 100
(k 9 22 0x2666b9362665b88b97e11667849b1623e23c2dccf13341cbb1331aebe823c950d75749d93d09ea2e4595115d61c45d6d25c16e459460d213a46847afa1cc3d95e1162e68ba520952b21ae60abe28c9f85fa762dc8f8b12a29b84589f9f62b29b94715726e8b845d895b40af292c4a2e1ec9995933612abe91e266d682e8452b25882557d42c26e4aac2c282d64794a45c5b8531f6614a88c10fa124ae8856942a427ec4891aee1ed850fa1621822bd7725644c2956d0f654d9506214a3983faa22922bc9b09542c47c5d2ac3046b94b30a1763e8fb27e0ba3a93725e2fc5784587d25e4fc5f8af0c25b4c29d28688b89b847a7a22e41d4d11f4cc2547f27612a5f96d0954341dcaf654a886d0972cc166a6a5e618305172c6a48c135c41cbb31e2a423ca50bb2742ed731492140feaca3e22e5981196e2fc5ec9308b93a1f63d84f0da3a4548c316622c8f949182578ae8c327e4cd6111318641c8f8bf22e4ccb696306193a51c9796d2ba4cd7d2924c5570d71574dc17eb69632b230d2f2c24fd0d09b25e23e6195d26e04696657a2e2869e9611172fc45d07057a265b845a162c254a52aa8274558872da23c49a2e1765351f1373ec9785b9125442ae7d99e1765284b9ae11645d4b04196eb58ab94923e6183055911214c948612a25f8ab94b43545)
(br 148
(k 9 29 0x5b46d82bc478ab26eca8e923e32c5f85594213a2a4b31862b49ca2e2e61521944985085b16625c418b59523484fd9516b5b5870b32ad4d1952fa7489f9ae2b2a59372f2458a68654329072d62745993d534568d21449c96232a13a428bf3444dc67a761a230c459390895650d04f91a296a19391368b89716e4345f93325e08211a8b93e0d25994a0b71a4528a210b2fc8f8db1862eca48b71166881a56d2a42945b8ba107234574578d147c1f51730430c3049e842d5750d1723e2fd131631821825086d0fa5642e86a0d245c134b99125882c483ada2dcac85bac620e99899a5e1624d8b1852a6668889a96296858ea2b252c99a8e23e55d3703f95e2665295d1826b828c9b04d95e659471472ae5b88b96616d5aca994722636c689592de8f8136999626b93713311347c45cb190755cb884ba8e4dca9858caf4bc16657aee0f64cd5911735d4313d0cb4cd0b08993d196a19371a251c5855752c555541a245c458cf1565d85da162fc6bcb715261c6b94714710a1cc368cf1122c42e6608d719e32867ac63a447c5cc7d1a42e82e8b7112aa82c94a14a6192e2da2da6886125e35c74a7ea285b8b690a27ca488b10b47c25ccb08951422842942184126449522b45545d1761162ccaf2ba2fa514549a532a554a495d13e0c41a8292c4b5)
(br 134
(k 6 20 0x1a22be5b9231f616ea3851d1f2c42dcafa6e16ece96115f0d22bc5a97e14a6749714a4e4b10b73ec9b88505aac20e6428c3734bc95d1952541485933c26c4e5850d25744a95532a674a1564249491823a4548d7)
(br 174
(k 6 18 0x1390fa234be8459525248b98233c508e930e52c57cb111f51c6ba9a086998479462162dc850b11542a4b508d1d4aa951)
(br 196
(k 6 21 0x30a23e2de2251f29491861a0e4f4678449aeca8c3a961568b844c35ca55bcac9616144bd5717b1171a2675855f41423456f2141a2c28a211230cab8691823a8509a518658868aa6a68b5)
(br 158
(k 6 21 0x2c4a554cca96112632cc297317316e5a4308cb2ac9d9570af2cc2da8b8751864cc6d93a2a6428529392544e4cf08f52468a9a2d49b945)
(k 9 34 0x1ae26ed496d1864cc568cf15e5e40b125c3e86093a33c5f8af11e4e46913915e1c9610b22142fd17116ca94b2c61c422cc304f2bc588570a21242c45d0a5194c68a2b0a14abe87da661623a8a190b0a49c8aa8553041962a8af1f48901ca721462aa3f99d12e2ec1ec8b2248582c93a0723a949182584d115327242cc38491822745f8855b423ea288f25430c654a528559026cb1564858592da2dc549565442a48d1d222e30213ed09d230cc89a50e9554186518479f64495100d24e9122ac658ad5bc959a55a460418afa3164e5d11855c42ac4ed6f1843a450c692842d630caf16e33c6b8fb5841ae2cc5d8ad11e348c89c135258431156284e89712a24e55304f91e0b72ac398bb2aa30ca98891264a9510b72746c40b75ac690e24bc449330bb45c309d1186ca83114252845d852d2b88a49716942aa448b3126614458999523eca48715848d0c314226c5d8651960e4678b712a2cc9c8ab56427254c4594a428b58afa7e2ec2a42107227e1cca58a9072274e909f92f3a4fb2a225e4fd5951445c8f8a92726a4cb92b08a194b08af34a22ec288ba8a60823ea29851ae154a88a315e15cd08893a4aa89d2b2184608a21361b654c8d2b2214308711662b44a89d1d40cb25c5bab21fc30847c9f2244993b089234a995705212454949344554226ca95306d86da725ad6f0ea0a6459851661dc6889316f47d5523c0e22289f91e234b98350fa14a68a8a13f5143449714611e998af2a45ac28e30c4b96d15e44834a7247835152a48a282bc6d89f554508a92764789209793f22647c839852b64ed6f2a61ec8f15c514549822a62a45689b30a0847d8cb3623443e83508a144188492b248c9d16934a5f4a29311450d2ac9490fa33c650bb12655962a684dc388592a62ac1483935a174ca858afa6748596d08b2145087515eac9512923a4b5)))))))))
(br 125
(br 130
(k 9 24 0x27627635d6f0cb45c22e64a621661768b8b79ae5b8abafa1174fd8b13f54c53c9f89b2a42dcaba8a16e998a2a5605b88d33a21434953142608c556454a6e15f3049324615cd70d22cca98ab352534a293f0af1372dcc92164ad6111f26e1966d9171574fc598a929c1929b8a6a3e63827e63a9a27e8b8a6a6232cbe8a91a9514b088fa6e5684dd1f1372dcc48c75e44dc35c3041869b95323d590d73242f8478daab8649521cc45ccb1175a445c9da9e0af45d3f0d75e486a8613f55c5788b96e1ec325370b71c4589790b21425485ba3e678a7865a8629a8f93727e33d4905994f2465ec628a7286b789b2c251453c9d9560b155c5494914235d370c354c22e5795a15e2c4cf0af14232cc7091a6e50ca58c74ac31c6d98928c564348a12922aca98bb4cc304535974fd390c1030d4b0e653ca48ee26c49854842578ab1921642dca31172ae2cc2cc9d292126d58872ec2ec6308514b2cc2ac771962a46d05ba1a4ec2a9ab29e54c4ea660b7146314858ee6b8c48c3292688578d70d723d3f057aae678679495452f)
(br 142
(k 8 27 0xd7292564598872a6514a58bb12e1168591755cc488b89b9b63982c4c153455857857a8663836cd71561cc639460c1224548a52921b6294850db28cc48c529a182858b51762ad610b099d2dcc48ab29a42d6306255745cbc9312c22c45a97b2162eca195a0a78a12762aca29929b90b14a748608585550a2294648c51d220c468730a52b4af1566244ed4d14224c2798626e302638bb14e1dca9893156514654508ab14531c605491492ec629d22c248c6195910d2b2a789ba9212e67d4526218ea68a9a2eab8a79372625e45489d9d250ca295a2866b99e15615e6390d11a58c6199628a16e678ab5442aa6d87329a0d136ca686314e254c128a21c8b8bb187075434ab98618616e5d9561b62bccb0ab544314ca9452f614aab99e21a5844289517610aca95336a514749171952f)
(k 9 33 0x1864bd1726648c45ccb2fe50c4bd612bc9f8a192e23e5397317354c45d451171945588f9532da638b094542c4bd5756416e47d172ae2544e838a1632c638852c2b48be9735249e8275552a410aac9394ecc4831c578591525299e3a42dc2dc27e4495a67867a8a5545185b9963441a433d59142c285b92f4e40f65ba2e3144bc9b14f2764cc47d3f1462bc6184a86295333d1713a32c599d21760951a2479861865594f27e09d2bc509b60c33a4a892e12ea986595942c2843a595112678a88cf5842dc67a8a468254c295e1d2678d1524116448a335c45c092274a992315a6d8bb186114858a126c4bccf0ca69422e9c8cf2b242d8518a19e55962a682469b91f2c425c2ec62a9a8b84ccab42cb08aca8a1623149d2a231d5d05544dd5736c22ccf296ac96319631c8589d2a24fc6b8a918286815736cb990d4bcb486da922145489555436ca527e4f414d4bcdb123434d71161165d8a198e2b44dce90d292f294cf19557455c9b98118e3a45694954c36c67a761d227a4fc6b94b2922764a99e28cbe95926e43460b0a27e36d4516f28a22c5d8b71d231d1f0bb1d229e6384793713d31cb72da18531cad08b0ad4fc5d94a19e2ec55cb74bc2dc608a51d250c9b85b98e2a4558c295a57a2e0a755c20cb70979d26785698e4ec5191f42cc9)))
(k 8 26 0x4ec64a76a7b0a654a999e4c4a392f0cf2a68b8679172fd0b26e09da16b895325e998a793b4ac4dc5daaa0a996e33cab9610a66b9231765e4b594f21a5751304990b176574d747c3042ad1713a65823e1ae4fda52aa2b4a5196858af0579ae33d1310b2ac32d330da9488b8fa1511963249e947294c30cf0ae94f55c9d92f35c14eaf94f2e69f8678d20b733d1f11f2fc9b92b04330d4509531c116528af25644c6545798619e428c90fa4cc42c4cd1345c5f8648b731c55ca19332e648ca48a918eb684aaba1161632262748b10a51c5b97330e29c60a524fc6387d51419244cb69572964fc3f87113a27cc72462a45f945176214438a511a42d5541c0e232d4d20e23c9b8c71174a43e86131435cb5))))))
(br 99
(br 144
(br 115
(br 137
(br 106
(k 9 28 0x2ae2d47911631427a1dc9594233c6289508c0f2509190c24d5871573062cc5a8a527401355ca3a9e1924589594708c5a9352bc19642d8315624e9587f4cc03f95e2982196a0fc8b95d07513320c790ee508720db28424d3317e45ca589516628c2d8b19962ac4f0a198923a3149a90b092744b895913e28c4d8c92845646490a988650290725e8309425b90d21649c9a93d2ba26a4595919e07a4e94517e1166282c96a1fc0a6508830a12143b89b0a21c8298920a6133284af1662fc1d4b51e414c8b88b10a4d4690ca1361a4bd2322a8418a98ab1971ccc507d2740e52726a26a5e84744596e4d58908528e8c84ea2e2542ae4596a52c2aca592b2cc53c4988350c1d49994627a2fc9593342cc105a88524c8c8a2852232308cf1291d42484f8cb14626c7910610e33c558750c2124c492a32449c42d571924e84ccb729a4349e91d10e2fc67867a4e42d2b09f29a0f245895182329a219712626d29262474a98c910e16ac49230a115e9a89513528c184c50c545c4289a96633c6244c5351362d44295608b154578a313623c4f97119e3141852b10a5e82bc9b13a1943c85aa8e5149893350ce9)
(br 116
(k 8 20 0x4a49d0892bcc2857aaa16e4a84e96647c449925bc3f91d13e2bc59839304274a308706918c1a49b14324c8502cc953243f8a213a55830c5512a23e1fc4a8c233c4f85090a4b423cb3174328b50c908b2dc5a89f07103196a5b8db13e214224c92bc2d48e94d2e21883e8b510c10a44a5a1b60fa5584f90a2545198207f0c61743488f0f41848328623aaa827a9e27c4494208545c6199e16e9597a1350e43ed711354cc1089b30a55422844b422d44a89315d4b43c89d28a5485e81f5672a4c5)
(br 101
(k 7 24 0x932a45989b1462dc4f8610a91e44584f8850e64cca125a10a4e88e9120d40d25091913a2fc550891521f5350608ba51c1a47d5d4156348a2194304c514f2d4688598b529e29a54844b42152c48b88a21523482751f21645c509392ac2d44d4d10fcbe8448a91560fc45a3a2e217cbf05494522ea68a123ca506915616a4b8478fa28c2a49f08526c22c610aa08522cbe8312b210c308bf0aa528478a516a1f4a10a9314bd)
(br 96
(k 9 24 0x4f8ea65cc488724e53485885b0a0d2a58a2a561435b4c50af2d43144acb721636c22d932de2661cc3489727c1f4a922e0d609314c418a355c688549b643a3a04e8af2dc59a5228c1d4b512a2884f87f15e15eb782e952ba8428b513e1123aad626623a8596b075314328a32ac8c81a4af1b621ca18b31462a4508b518a9c82d43444f26628cb896b0d23a8c4a3a36c13d170db2161fc7188315645cb589329a3e88b14d2723283a939145350554ba9453164d54314336c4596b5bc5599f09a8ea9c9591355341d4b713563c9591930c4e423ca91462849a89aa522525a94305a95e21c1c9350695d42e9120a6a8e27cb7216124548a99394d4a18a31941f423c4fa72664208852aa28c2a8aea522da5a8579294749882488a29aca8ea26e8c827c891864a97a0e611642849952157654858ea25c4e849c852161f6a194f23224c8f14d0fa278ab919216c283ed4f51453d3509308f1d4950850e64f85788f0a61cc598a313e49ca586b1164384ad2709e6183e83ead624e61a3e2d616ea78e32321dc4532418a949272164d4bf)
(k 9 27 0x13a1e43a8612e25e4b4868a164a49c8710532245c467952a185ea32112558e31161f61f6b189f23e1f693851a6636c50c7d8db2945748b08517a574a29294e41f4399520614d494851563232a691d2ac1949d18742c324998af4ac60c0bd48cfb2bc57461a8e13e4750b0bd63c2467d91e05790a1d4619795d4b493913e1e4c28398998d626c4b94a514db064aaa21495a52ab96e3144e49491d0f260cac82bc8e91250cbd2d43ec9c83c8ba4a45490b1262ad554747518a514a9947216256998a51711e4939792ba2a44746308514a49cae8c35646bd351831369c8a695629a4cc26cfb27257461a525b91709c8ea5a89a826d5516a1f4ac96d08a314a28794a4548e20b70b73ec6d83127252c958ab58c6789f2f44594228e15e23cbc8a527229e44aae314508beb1250c51c68b0e29a6184faba17a9388e96a23a9982948597a1e44e89f24e325350578d10629c95629e31e998b51a25489c8bd14332454933216192688578bd2ac26c5b8ab17e8e84e5352865b48e90b2d2a694645d6b)))))
(br 97
(k 9 28 0x9988f13548c12a294a315e1463a94507547c5d9350be59d430a186b28ca6aae14a4143894220c598e303aade534fb17524e146509292aa4d4229450929c8155284a31849c95928a2cc558d126a0f21462a94a1464a88b25a2e92b047d4d0ea2bca512349c318aaa524142951d08925e1d4c91394c41924a91d1592942843504219224850a8a192688224a51c44f4294a14e44bc632521424e44a9692324a5051e40f65292912a1d41c62493d26e26c7d9922ae4a52720a0e2a283e9791c6464388a52521a93a5b852a2e25e5e89481f52723e48c3c8392e25e498851147246ac85d28a4a48e96e2f41a96a14d24e434a495d27a4a45d4a116e1e4288c212a08b49c969362f41e5311752dc51d1f22e1163e8ab07d1169a89712612f154a1135174b50fb5140fa21c319425243f93111e2cc2cc9514626c9e96d32417a94aaa09397a26ca2845284224b725a2cc2f4ed15628a948d225e2bc7d92b27a1449484a8f22f51d3a41dc0f8db28a58cb7a3e27436c5f5cc478af11f20ad483d9a20d6598a189e26aa586309d1fc4b85095345c52c45cdb4f40fe6d89722c2964bd2309e18ca28579b62dcae89d0be2464789738c2bd190b520a1fcab0b516e14c9996b27a55c578e927250d2b051a862dca591725647c5994505aa525081e93a2548e9051562564b9f60ed2bc52c8f1161da749392a62865cd6b28e4ac4dc9cabe0ea8b850d1726e51c3b9191c652c9585d32457d4505a95e52cc49394a42727da3e2be47d3504a9f6828478e34bc4acab49cc1)
(br 142
(br 125
(k 8 25 0x1822f43f8c9136414b7534a586109b3446283049f17622ca11562cc2244f9460bd1f45195207f1461ac458b31365fc7d55c27c4d84f0f655cc18b3156af85189f15639857d430fc94a4e2f4648510fe15c6d8b308522c278732961ec2dc5bd2718a524c194b26a4f82847517a324a309f2a4314a6a0a0f65595e15e438cf0790aa1a43987b15633c5984f8a126c1544d4cf2f4514a90c49529685498a2660feb798226210aaa83c8ed2546d98522e19458c99a6a24ea5842a561526295e7482545496e2ec458770e62cc2bc9f13633c558872d453c4f88b0aa17a3493d1a23043999605d50c518b3145286428cf1960d4a5)
(k 9 33 0x314439770b718a4d8cf0a928cb7a461365f89192b20a1ac4b85193639830a7e659670f6314a787194f0fe5f57f25a1e44a84d95232e9584d96e20c53ca30a333ca38c48835bc32c4d92e14235a860e350d370bf16e16e2a49a9964dc65d2b18a18aa390512e50d630958b5286608971463546584f19e2463a49b12338c688b596e5983e8625232149686b20a25c518c512332c48c89123284a286596a2624ac518f216a719762ac0fe918918a90e61fccb13e2ec5586b0ee2fc22e608ed38c5b85e9174dc3b52b0a9314146918b72d6146b19166d81d49b0c64d426cb326e1fc718c50c54ac3244f89326a1ac6092b1c66d891952136748ab2bc32c358b715229a38ca1a6232ea390512e4ad3309b1a222c9983c96e0d548d3518a5a45a9790cb2c6324bc92b2d24b457952528a192f17e1fc5793729eaf8958b318228c5789b14b1a220d230ee2462ecbf22e2564584b84d8bf252414a353c05e9464d8ed26a4cc5a99f16691a5e2665597f14f2be176978a78a11129992b0c127c124bf0631069f88b1660fe29e5e98b48ccb07b0ea2d43046597a29628c768d112a438bf19e22c214af25671a4e1420bd2d45b8790ca05e448bb08e3247f1a216e2f44589512e52c9386324671caf8930cb2eccb9361365481f9561c6c785b8b51162ec548ab24e57cabade1ec38c6594d2562a46096f2964cc9393e25632ca504f94d59c939970b70bc32c5331e2784cc7f12e254648a10f213cb78870f638c458ee12921c658d12cc1843c8c90fe12a689972566a8bf84499652c249672fc1aa5f87d28c0d12ccd533d0b))
(br 147
(k 9 31 0x16eac92f21a654c48750aa464bd19e2ac9e8951463140fe5a87528457cd1027d5d22e22c851554bc155293242244bc6789f1564e4749422557d0bd192218325295144fca295210a25428545069564791292be45c3f8a317e292978c516a2ac9d12f1468289790b17e32c329290c91d45d81ec892921749789f2d427d6d08696e6885ab0a19257d4519e2ac828c509f2a4192918cf1f642c659467685b8bd0cb2d44a93717e1d2ca8b32562ac85850c9797642cc904296a12a64a6213a3244a8a3344d504e47b1661f691891a862ac9796e0769124648b9055d442cb3133284a59b113f175274a913548c4fc4b8b510a1544597a0793b54332c45c274ab09733c8c9aa0d515259867a46c48858bb324344998fb13a1d464854a0a07e5e946528c10978c516a2a8518f21da2246289d09d414349960c25e87d99208528c9a9052164aca90b1853d631422f4fb13a154a315642c958861961a4768659122ec558bd15232421b5618a2725e8b522c2749e94f28a50c5588b14a46428c598f210c2cd2b13554c768bb1926a81a4390449965e8d130619432c9d10a4145492b1929f83ec4489f08676897106254214a913a284aa85d97e12948cbe96b22e2a44187d8865e8329460fa2467d9921062ed5f0cb4bc1764daa6192598a1a8a354959d206938c6888f1122144a8751da1ec28c9f13a3141f4b50cb27e8594510b2fc20ca90752cc28c8fa0a35438cc910b2ac2d447d534acc121c22e9187f19e3b45e88710606b2f4e313e14626c7b0bd3164584d8bd4e420c7196e2ac17f31e2745497755464a5252cc19891894f4c28c512a5d46142f52316e768870b52ac555171550a33b43593d55c2cd5f0b32942ac5cd750d69a9f63125dc8695526a26aab96917e26aa787d9173123b45f97f57c3ed4b2d64bca39d209b17a2944f87f35617ab587b0b64d4a5a466a8558a3166355051594acaf)
(k 9 39 0x508fb08510e22c1044e8930d21e47d32c4a8b33325e435842ca908621c9189d1f624c458ee0b74cca79455641e41a43cab26a824c42952b485642f45c0f224c7688b12a9889c9aa33d3d09d22e3ec3f98912a4cc918ca2fc0be5486913a1969688b0855648f0610fa5188ba320b2144a19a21aa45c548d11f66488903894d18a304678a6ade61ca5a9e0fccf9890439c617c3098514d16aa796d29a314ac8c150cd294915216e719350fe4ccfb0e352c3153719e918305334141c6829291314dca191926a20c62a7217318a3b4678e30e657ca59f65b4829352324589184a4a694331221cfb2323129a821a0a22c62a9e29e718c19234dc55d5919eb1838d051ac29e6d9aa33e2867685f26e3449c95716a5cc999672aa58c6288351c2a4bf0a1a9e2a49a8570d62fc2f4e3266414b697f2ae314afb162962fd6b14f1c64986d8bf1c69f825299a725583ed4f1262ac53d3327a9589a8a920a246519661521aa6d96b17e52c679191264cc6283d9561ac304b32da8b95e07187d32a29e519592bd230a529e23c448e32842bcc90cf3448b84ad1f296324be8db51452ca3a661962bc5190e9784c51716e1ac9f97f2ce29ea18a31063549794726e2fc959d222e17a22e9190b25a4ac648b70c957445a62048d2b13a42992524389390f26a88b8d520a38caf1710f25a891a5216e2bca3042cc9214c290518a2d42e87127232ca28b714a76824c5e86948c6a95f12331448ca91173244e8a125210a6d9453a448c978b51564ac5b91205a9da1d5310c91d2918aba6e0bd45d6d0b7274508429520752965794616a9c8c50c929428d0528a42cfb0850b70fa1c49496d30a465232161948285d18a354a285b947232274a50a52465acb69870ba51cae8bd4e497822a2e0694c4cb0292243545e9312d44c46a9daac828c4acfb53c6590b3449b)))))
(br 113
(br 97
(k 9 25 0x538859421ac4d91708291e474a11e44188b0a128a4e86788f0fe22c4f9121924a885a5a5685697611e5a88292d1ec2ae8b9f6192498978568f29c8648ee24e4d4aa84d4ad4a4829590c6534a39192bc2b4829591da3886493544c15e5697a1392bc948449926887d9310af49ca294d21612a7691d10b25ec789712327c23c94a8e2b249c978ed28e514b1ae627255d130a13240d64789395e4e89191328e96848d291da4742e96a1234bc930472de49c9985b0f65ccb1899b1e65c979370be1fc68a2e5b8ba87703c91e4a49a8cf28429cd102f5cc1923c92615a45820a478d24d4a293a11e2f81e48f0a12dc5691d27c4746498929a9684bd2923a5a85a8479165e849d3523a2f4af41c15e2deab9432a624c7f25a60cb896b29a17aa381a47681697a1f439aea1dc52445d8f554498a395e09a9885e9192d49691e11e45d4509195e9a85acaf47428e858be12a09548caf0752844b89d13646464a6e17a1ac2e85f19236c2550b1362d4a286341c24e91a522d22e62f45cc4ea6a1929389a96a4344c4ed48cb1891b0e4a45cd071234744742da5a2464d45ad734e44ac96a8a16a474aa96f24e4d51709ca4636c4654b24e4a4af17132a45d374bcc1)
(br 87
(k 8 22 0x3c91309f3ec518cb0752245a8c497a1573ed770933040fa32c4aa9e344999051f62d4571234ac09f33d2350c4d52f1051962f46089b41c29c6791320e2542241f64296e5e8cb17930a568aca6a1422b44507f1445e9891162b49b1964d48386794e27c304a10399423c8931a42241846796e284b51a216e3ed0547411d2dca12720d25e93525e1f64f85ba260f25a89d1269885e8cf2624bc29a9185699e32ca3849a0e828a7ac615c898952a48c8448cf2ae524b99470b70cf2f52310e44d270870fb12333c4e8b50f2568b7123474474d10cf15c53c930a78833ec5a93e182a384bca38452b22d54f16e4787da0a246988a308732ced)
(br 137
(k 9 25 0x7509183f9268e847a165e96f04493316a8e9354fc1f51913a2524747907d2a42f89988b15217a304548930f225c4585ea161d44ea2e348bf14f0a11528b8cb13f42c4b85f24628c5f93315c21445c858b52dc9a91908ba7e548731071e452ccb1575a42148b1462749f026cb73161ac478bb45c1fd0b1464b44589d17e27c870871361528b91921629e4b8bf0691290a1625172a65b8a791d24c42c5baba0a12528b8bf1123a85d91607553cb795d27c26e50a66274db07534454c36c9b54c9689523c9a91d1891cc23d0b0bd2161f8398db0c62f845c2dd3f1f49f04d96e474b794f07e274d105ba9e49c5305ba9e17c858d1152308a989693f48c8e8db26a5d84d86b08f23a4b4c121c42c8b10728c13eb594b29e28c608db09f66d3317e6485e8c91570fe17e5e89f2168b8448c911e4b4919672d65748589f2dc48c9a94526654c8e96753c324d10752d4ad13504f9532f4aa9450baa4e2fd351b68b85b84f9b6345234e42ea508b509b23a1d52d27221ccf)
(br 142
(k 9 27 0x1422c643a2e2663ec49a4610c3ed2d26a5b88b0f229c51817a5b9428383cada10a5694909f05ea2e53c17a8ba0e5b8a714f28c17a5b92d3ec1e48b95a142184cb07f5254303e8a72f4518970d622c658428a1a2e4cca28ad1166d9491233b40db284bd2465b83fa560fe1f85e9f62fcc10c10a710a5243d97a13e5b8b31462b4bc88b0ad3ec678ed1472fd0b065a9e25e8b96f11614e32c3d8972923f8b0a161825f8a49da4fc3c8cf49c1f44a9a22522f46096a095142a487716e6242283e8a19822dc769330c13ed2d0795b43a86512f4145b942224288750d22ec3294926622cb68a7946142568a70b73041d47f0c2a927683e9174bc8514b10a1ec5b92614529e3ec82992284498b71da1143287512a22c6110b13e5a84c45d9492525b4a390b19e4287f11616f2966094e1124f85b8ca10a304b50b70e63a8609421925184f8cf3ec184608a124656841c85414bd1232925e45b85ea2e17a7d867a1610a76a4e12a12a3b9a226609e36d170852243288b96a16a2b4ed09312336c7f08b41425d0b12327c2dcd132c9b)
(k 8 25 0x3a8608ab92f42cbd0a1992ac8458551464fc1fc429922b89509510a5543b95919628c8589d0f23d85a82f555154768c28ea655290bd12309797a8b90b1da608a31f425e919290a797a4bd171061a23b8419960ae85847a7e5b88c9290c632cb9a8a27a304c7aea4bc2f5552966152328a15a9a8a302097a5250b12f1dc3ed291492843048312332c48d3912f16e32c5e8431161362c6199820cb53c970cb20c0f65b9f611e3ed0b45c32452c598771462f4c115c296478cb2fc8713d1294cc15d4f14f4bc6594541c1ec348bd26a1632b4ed14e28c4598f20e2d4cf0a2a2e4b42b4304693b40e57d05a15a6d8a912f14d5144502dc852166082a90b14e22c319430d6648ad142184518db1da5e85e8791445143886114622c7699e3124bc55d2311742c27c8b03c96e2a82a51732c1eca341420a304ac8db1265e8ed16e2746510510516622c3e92f14e28c5e9922469c8ed0e23a85e8932d531)))))
(br 125
(br 116
(k 9 32 0xa284d5711451364d4691521f46594915e5544292918a8e84dc96a9e348a722e4a45187f4745584a5451145785590a13660955117274af8a918a6d88b8508ad0fa2746918a4d54d0348c22545a95718261842a6231223a252508d293815e6792922e18ca492d24e2ac6587d1868e8c51521144789d16a27c2111d12d1372848b9730b71546284d98249c618ba142578609562d43927e13f36c5ba3e0ad36c9387d29a2dc9a8952aa1c4328b518a2888b8cf252be84a8b69770aa4a4988710894f4a68952ba48ca9a6a26c5f444c8e93d26647cab93f4d4a695305148d750890c261891982252aa89aae20ba48cd09952e21049889b0a22523899e0952dc5d8a72aa224be85d27e23c258cf13e30c33d231354a4389950ca3481a43d8a314e1528e8c34d44789b08a6d8d098a22e1368e86292936c9885d3124297a24e10a26e67aee30c5587f1292922f49194b0a128a5549890a15e2289d2baaf85551d262d6895b0a23ad08aaae224ebe88eb1214f214c49732ae30d5318919e44c5b8c32fa5c4559532ba274950a1a9e5c4be95d2aa26e949b6252a68aaa7e1868f847575153131215551551742146315610a5688ea2612aa68a7b0a2ae9e89e91e0fa5b88f9868b815a1a4299120c4a78b311621c550c328c1282a8a32f45589f08a2553532445c1eca48648b715d27d292fa9384388b95eaf8ab0a336c6785e89c93e5f44a8cb0bd4d5231176049684f4af26a4b53102551718a57a9a26aa283149b1562544f861485129315490af0845182a8852244f58115225233d2d0ab32d1d15708ea9255c9b28aa985787326228ca2a3e0a31122ea4a8bd47c6084a51f0825a92d2925849e94b04fa6a2d498a6e26c2bd4314533c57d2b09547449d2330ced)
(br 96
(br 171
(k 8 24 0x11236c4a8850e653c628a9136475592f22a4b49892965141d45689d30d050b712c4144152718a214a785796e768aa848cb71ec398479868b85391711d48d7709ba0aa988287698645ca985f15c20a4b4b70a130c142618ea2e86191d42c28a8292d2aa1ec9995327253c8ba3e18642c4d933246524aa9852da53c628b723aa68918db35c15a478950f228ca7893a3e1864e86b92711653c8e87a0fa428a91051231dc2f88b96e5c4618a112722e268afa9a1426b9361270e6ba94313652c5848523a10a41451aaa1ae5495e64849c692e248c5a8c50851923a94d44c1d41a4851522bc6ba7e0a70e22b4328a30891acaf0a11463a88b8d726e29c8f2a62aa6185b92a1360d62aa9210a5482c2478d68288ba3e12a524508a71ae26c5484790a4150b0afa2e5dc6b9534fc2dcb502dc8295e4c45190b152478b53b4bd)
(k 9 24 0x9fa9e949592aa4c45d5050a31554142e8db5cc1eca4a2e2ea3b95328a08518a54ca289511e1750528408f2bd1714222e559455343b4a695930c55abe5c4c19530fa28c628a947c18653d5f22e6489c9270ea8986192b2ee59caf86518a254bf87b10a4fc4da1606b26cbd23a0c31da36cc4931137414a69534e449d231050af5cc899771864aca99453564d90b17a3248e96e186968ac96d27a5f4aa94d16a13e629450ba42c8e8bd32c2722f5232de59c3197f1961ecbb94b13320a94864a2e272be91326e49c618a92166b84f4c313f2de9194f2be27a2929395b28a4c5172260db10ab98c335c48c6314932a314a28a3534a98514c92262bc5a89518a508988b79869b89fa5a1891a2a48ad27a4ac939234742ee60caf25a1949591329a474b706d93e6584d92d42c45c136918c927c59ca90a91c42aa4f8c615e618538c30ae4a43911d2262bcb711d4b42bc479b60b74746b04f9234fd0b06b18642cb511711749c329313b4bd50c0bd5d49494d6541294f59529e2a43e95e4342e6a1822eac97a27ab998b266275271521595cd5f554554bfb7a2be6592d0c92be0fa949596a45d56d0bd2be5b4ac89490a858c5127514324296c795e53c3f9851562aa659bd292186a284496a1526284294542c31eaa90b18648c9595f2a63149e94529e5b8a78b74b51d08e9432bc9683498626e5e92b2665b45254529a42c50d3f2e632ced14f0d72e62729390a3145b8a309f32c4e94541561))
(br 101
(k 8 18 0x448539da49c08945ca52dc224bd1394149891f2661122948f8246549b630a8b95962450823e54b128289a96316e4cc9191f2f4624870b71e4690a53445b87f1b625c558bb53c3b52728a2661b6a79424c42850518a13528a6d9052a435cbd27c2466b8630a61fc5b85295909d266948d21672143f92d266274ab16a3451314f0af16e8b95b1564ccb395f12741422cbd0853b42a4569a214a2f4b50b72be3f882ac629e96a3a27e142184a514d2f417d3516a09d49c9f9572a414a9f88f1e449cb70fe29a2ae89a3e29a828898b734449c49d453b435d3109f4750b)
(br 91
(k 9 31 0x135137564c488f2ba5a4768549634a4bd29a54c58cbf98745c24e57a6211252826c4f2841528ea5a05ea3a57c76ac65bc585292465a4ae95315345ccf12d2b26890b256a189a90b14a5542b8d113715e8e95329a49c4dd670fe27c27d6144c08ea2e5c4b49552ba4acb19772cec3b025bcafa7a11d27a4ac93a8658cb087751430ab1830291b124d4949052562c68e88e92b2d2574629592c24a4829455bc625170f65dccf05799ecf8a314564c9b92753c1a40f6b18a7a4e5fc2f84d9421fc5995b2c28b9872ee54c6d92d256414a29135cc45c9ab1e22629eb795347c50c5789b953216b792b0bb49c9698f0ee47cc3096a52324ac90b26a53cb986da9a9988f83a8a511747c66ced0f63c8cf0a9142c488b84f176188918791dc45c8f90a22e1da1853509199e2c68ba9a4a46287691719e5a84d5752a4af03cab25cc6791731253427d4f4142e63c93726aa9849d171b621c958cf28a48c8993120a54c8b4e40cf26aa7a4630cb497d2aa57c49d3928a4f49992b10526a4f4a2a3a26a968919552d24b49594327a5e82ed3520ab884f52763c48cdb1da44c49c56457c3f89529e6492d4742ec3252330c26a618be2aa4786d898a462b26499e08957ced0a91b6c7828457c3f9929195b31e36d0512329e3b430d052b644c988cf60c2b25d4ae9553425f5231521ecc78549b6514968ed306bc891a7234656c6496324eb4a6e18613730d351b633d1f09ea6e5e4b493913530c8995f312a9849ced2aa50c95864a4636c969535dc25a9190526644d4d1592a6534898c523a5fcc78cf2d226c919332864f50b0bb15e23c5a4792e6294aa94d2265bca988ea622cc17a54a4623aac89aa1626a564c3135344a28a98af1a21e4b191317512a8e95520a2b2a2850a6a42c2bcc33244d51f16120a5bcbe9891521a42853515e3b53945d57)
(k 9 28 0x21c5bd7118a2a4318b88a927cdf836d7153c2464297a0a529e3149a93948c959592e27685e8648ed53c9b8a196f25a23c5e9b630cdfb061865589bafe63c18924e5794950c968ab23a6fcc78c4afe948a1a9a13e828254ed47c858a28518618cf6051f22e3089717623eae94b4d496857a564cc3249d11f44c6253113121453d6901554f324b99691312bc6194b1461ec9992d26c2f46302bd57324b4889826d131a4611da224af85e8c625222a7e02a912514611da26c4f88507b1e4829311c429444c61ada688618bd2be13aab89b26245d0b09ea2e48c4492d28a2aeafa3a26a392649131354fc549691814a44dc95175214a68a682bca526a44c3c9992d267867b365dc48d5f0cf54c33d290f64cd4f0438a94dcb496d34e5349489aa26ce864a4e25248d73044d3529a254c90f25a49485388eaae52a2e27e2950b07505d30cb516113f22e29e8e8aba4e2d4af262768294cf2a64ac0db4a4a52629f842ca14d42564b4a50f6675991863b4939172e6a286d855cc914a899311da4dc2dec4a3a34ab492718648c9497aa18618429da55c3b4690ed1864c49495e0f26d8618cf18c4a49b12928a68831b422525a89a8ed0c349c4d8a21da54821c6928a2ac618090a228c25650a4e1ed054e4ad)))))
(br 100
(k 9 31 0x11736c44c9d1da2ec215232560aa2844aa0e10a2ec838ba09b2547d18611d10a4a43fa0e36c8b8f21b6c483c92b2264a4318870af2752708b93a6b90723a4cd5f1464ac5d857a4e21c618790b36f42753109b24e898838c314344c553541b64d85d09f2ec618870f61dc4984e94218c10a838838aa969120c31fc89a3e0c324622c4b8a71563549689f0f63e88b92a9a859a8a14326a2cc93a2e679d20f61e50b097a168c84d8184af3022ec5193d28444857aaa1742851f25a0d23c82265da5a47c1e95d24e2844392a4144295928a4c4ab96e0839562ea6d8a3232428451351465086d99e1464a883a3e10a9587b0e94bc28cb71764148597a05085787918caea6a2dc36d812562ac2289513a214598959130c24d8919131da6787f3a43548709a9869383da6213f36d450c347c8295a0db08528436c4b9261ec41c9f15a15e45cc31132dc12e6192a2264e88b94e1b635d1f08b9b62147f0c349c1544a94632a474ab0db2bec284296623a4a5451da748d520a17541d2b23242cc108f8af1464e8ea22e548a5)
(br 130
(k 5 19 0x166608932922b45e87342c919962bc3a86118a1f44a8a51ae29e548cf)
(br 107
(k 9 30 0x42c4e8c10f61e4509392ee41c116838ed36c4f88990b13a2a469034a2657cbb9271523145a90b4a41da4989f1963145a8c129e2848f9311662ad2f1350850cb2d44a8c53b436c304cb2621d2548a104590a2a4691132546284aaaa0db3a450aee5e8988db1da97883aa6152598bb05097a3b42f91324654c5d85e99641ca386593e5f53318518a2549a88b42c32d4545c1da1823b483b4236cb880fa8396125e3893d4a412e8387f13e23c692320fa4497a42ca289d30c518284bd4d43d8791362fc548650af21444cbb11727c5986d93329c32cab11325427c41d2f30ca28ed3a40e930d43176af85ea4e20e53d231463145a90b4741524b442a1617ca592727222c42c932a61168f8ab1762cc618a329410748c45c5e8bb16330d4318132c1f476a4e0558e24ea621422fa8ba3a22e4a84d9434cc36c184bd12a27c498bb19630c7f15f0cb50d1f0db5144748b88ba4e27e9198544c2f44745745a92716630cbc94d13e47d8928a5c4a119628c2d4af0ca4c44aa6a748a518a464859aa2162d475)
(br 131
(k 9 25 0x8a3c8ad0558cf1172dc4a8c3284d086506905d514ad4742863495f1424286186949c474af01a4cf0fe24c3ea3a4d44a8a225a5489d18a2d499822e4a8b51174d51311d4a40c28b95e4bc5d81f51d2ba1143d96314629c5686936c4752b06157c998a691d2521362a8ad11d25e9a88930c30c30a4e0db2aa25d1d2ba4cc3e9270e22545a90a3144d44292325252c6d8c533c2bc6845b9551421851d24e4cca92f460424c4dd812dc5f8a723e1ec5582d52930c44cc507b0fe0c4248ab2b44a85097a2a649c850790c328a1f4a10422146289513a2262f92f184c327a4d4a789f16a4fc4d8850b99424ad450f62fc538951762ac629a10b21c8949352bc4a46193516a2b4be98928a208c48791561ec1291f44f94b284db1761cc4d8490ca254428c53420842ca3a28a654578a213544c998c4a9e514428478e62fc538ad0852bcaf889a4e0afa8a48c9989b19e50ca115612a5d8b1a4e12a4589397a2ae8989a95e1c4c31a4d5)
(k 9 36 0x569272c21b6a290a174a686527221cb994909207d04f90a65891a4e47d0b16e6088fa6a0894752d12d11755c7511d53c2248e95e0ad474e9065a8a295313b42bc56a2603ea267495916e5f4988558af29648cac93914632c56a6a4643a90b2f4174214bd5541646d85e9d2628950a51821362149591f17644cdb27421426cc106a12c2e8592f2464988732d40f29a842d1d24e24e5599510e4ac8f8b529a4d44a8c517a1b6918b4ae253c53c9195e7693114526a898390ea3084284d49ea4e604a289326e5cc5e92d27253c8c9da2bc3a8e22a60d21542f4aaa2e6251d04a274428af2be50815e1cc8594526a6d8a52b654c598bb2468b91324e2d4cf05e8af266474428c52be48c4753708b55444c9b36c9f92f19e29c3a8a505b8c53b4898a137a0979426d92316644c568aa2269a87693a27c53ca52ba14aa288e9552f418a8e8ea8b8a7ab22d493a5208509f9422268b89d2a610e13a898a750c2f4850b71424d83e98a3b497822c3bae624ca189726655c658bb14627c978a717e315350b9aba53c8b8bf2968f898abe22e56862a567488b8b70ea28c4f8ad13a4c4aa8658f24cc9c8a72ba5e4a48af48c859b64644a8b52b249c529aa05b9b64d414d4f4745792f14e0229d2524499b632c8997d142174628769368b889a3e2165285eaaa4a44a88b8a70a542d4517d4c45a9272a422e4d5270a2688a183fa264cc91828461354aa92f1552249589aa161823a8a513a0c115e2ec9688f1452dc5395f0fe52c859691466d93317a1dc9586da622743a8a52b258caa91947c4a8d124e2d4c3))))))))
(br 115
(br 156
(br 96
(k 9 30 0x6582e8558a928a13e3188b21c2ad111668983188728c22e659da2262ac6b1ac918b527a3444c9852924fca989aa8a594ac94307212c76ab6132bd84386b0bd47ca18992a60d688a56156998979590fa28cad9c614521c5992d2ca444a38ed11348c15a2a48738c5197b2b647c99b521663551911309932c768a32b68293109895621c2aca1047a26264bd08711e1eca394347c18c9f135196bc88b85e4dc27c44cbd48c4d48896626a3881747f51427c559da25e8c8e90b311728505087132414c504c8ea34476919113414a3055a264ac9987f35491159039132898aea3e2a448d2927a594a49f60c60be112358bf106344ab0b33ec3d88b0fa1f622d230fb3b48c88c9c62f44d46892328caf1350ea1a44793730a5ecd487d8f25144c9432a61ec598e307d4ac7493125e48c8c96527a3b48291127e5b8478a99324ac14247a2e464889491da11f2ad351350d2514769192225689e93757c1fd0508f23e748948ab2324448b88f2925781a8751192bca304d48c82f1ac8ba2638c4c87b4bcc3)
(br 150
(k 7 23 0x21a23226a9795309144456943256718e913547c3b49a8873ec38d3d24629e33ac299132e5fd5b3360d288aba2a68c888b7e246978a50a311154da30995e454cab12332c5742952325eb58fb0e350456c67a5614f444918c317a2aa9496d2f23eca08ba17a2450d0a31522ac528912223a46286b15b33c2ad2f19623e0faad8cf5ac5ac5ad5b3362ac628a91963a56f4d513)
(br 87
(k 9 27 0x5553528e5fca193129e4dc719112925dc2c83aab65ec3eced27e4ac4d50d1174f48c85e8a908a1d486a0a20a94905294b68751aa384ad95928e5945b4ad96b2be594b18a0ab22cca3a6a2f49f88ba46524bb90d11721aa187da7a2268c8a19233b41f65fd35292434384e930c5543a93319144c568fb256718958d514a44c688c5016644a7a22ba8ac8a7a6a51c3d84b1664c42a425aaa1f6918aca7a3b445d4926e07ead89e9a21da8c86a89118a2cc6187b1523b50d0fb4fc26c1f88889114c6aa561aa1aa284792aa48c5692b27a2a54311307d2646a93d18a558ad89b0ca2f48c92b1f6718da1294348b96b15b1565ecbc8fb1a23363eca52824acb58959554151315559445d3f0fb2aa444438e12ca4ace31132569e8a3a3228e50c9494118a5949e8ab20a4448b9da1132f6aaa4614f4ad3321434414c22cc32f62cd130c344444c888b34cc2ad2f15528e56c7d9363b43b49aa465240fe8997e4fc50c8b8c34ac45cb68e125251c9f92f4f40d68687f1163ec959351c22b49e92338cb5)
(br 159
(k 6 19 0x252a192b2aa23ea093528e5cc50d172a6286918a095224651cbf8b32a636a57cbc9472a6b595b2fc2ed830bf2ac2fce315b4bc2cc95a32286464299831da5fc50d6b16e4bcb195b15651c95a7a2b654d05)
(br 69
(k 9 26 0x9585ba6a3a48f813e89a6a33c8f89aa0a3b42d93d2aac88679c630a32257cb7a6a4f51709a8e26b42d8d10c43ed37147222a489a94911345d23048a265e8769172562a6a0889a8a2566888b9f618517a89a0a20a3b471af22461968994923e16a24a6a1f85e8d116a3ec418c3112264718719668688287197e28c5a8519f62ac444ad9351f6136918472cc1363c96e246444e116f2a651c918b344d5d0e1092244768b70bf226124718b70c221c991860e3132a299d1da56c6192314654c3f935294284630a51f438844c992462949e9292222cc5b9a214a2449e87146444c718fb186414529911421249893d26a4a4ad0a11c27484c8a10992be33c3f935294890b31312b453ca51133ec7688311348c2b4e30a530c21aa29765249e8568b32325f84c87098a4286a9d2136448ac8bf0ea2243549134414a898e30532cc4ad3d1d230c478892841866886a95a414768fb14a518f20cb22471844ccb29223c6199b1c6434992621c4214e11d2284bd6644d97a384c18b333656c558bb1863b44445694f38c30ca317e11144c598a54642fd492be21a6791f11345c56c598e314a57c6790d18628c8fa6a1121f45f8cb0cb44c8c95b4ac4d4af889a1a1f45291f15932c4d4ad1467d85b8a324644c4ad0d3a45753d03f8a991e5745ba262cc5f92b2be2ec618cf41563)
(br 60
(br 177
(k 8 26 0x53cab89b20a265132be0fb435590b5444415331861f657ca3a3e26a4151713526657cc895b23e53c33d854ac075691591134d48f95f2b65b4c894f21aba8ac8a3aeaa18979172da444850b513522eacaca226918a7a3229e2ed530ad3444d41fa9211938c95899a0a48c519530b5524245350d116a61854c3f16d5241c6a1a1a4d4828cb322ba9da4f420a618ad936674438a917d16e32c9909938444cad9491866cc30d9d16e918508508ad1a471a22147415190b717626c8b832cad9375bd2309616a8886516f4d43a8898b54f4285050992fc4d4829a32a42dc890b7176288fe0632843a88f89638c264bf16e5185189a97e3a4348bb18a4f48284c952122988b73b55d)
(k 9 33 0x4d861a562445288912b2643f82193e0ec4788712b0867185dd6b1330fcc89a30e16ccae8e32925e444c870c656ccb095a0a26d370e323e574a489b21a3d88b88b996918959232a64cc8693d2be23eac895aba2bec8b3620a2be8b90d23e7d8869470ea48ca99651523845293d50c4349a8210a22cc3a8691421f474891a5e4f4548d50bf1ac9b84da0a2224145f8b344c708d697733a5b4b495963c514769051c6435790ed2b432c444b31f64148c8ed14f38c284c326eae8718b3222c889a838a2e52af610a2449a8ed16e27c5f8e90f60925686115210e528b59c212265946099146769130a24c49a8e91c226a3e8b316e1d4ac83a9a244428cd5069132414a992b0f64c45b8752b4564c31122a64d4518e111230ca516c2b29a90d2225adc52ee30c9b9912be45d7513226a228ac8e125245d4f0e33b4569bd0e316453ca90baa1a4dc56d852ee5acaf8872663848515f11345d7d1593440948b95f10ab288682eaafab23ed351d2266828bbb3a1a2b2862b7a1c642832d5945d2b08ba0a4446185937a2ec688ed54c1865091708a1f44487b10e53cac90d1323447684c91729e5484c9351da3285098a368aca462b65946894f2568c8ac87f23251cada7a27a5b43fa861f62b68290d1322ca958e12fa34457d171592e657c5d93354c5654312b22e718829174645ac44d732ca4dc45d4315951c4355b13357c3b51426a488e927a6a445d452da164a19315242cc45c4b04ca265b91f0f61aa4385485194291850a221942882cca11d42cc910992fc7691909b0b316c3eca10992a45d8e93142143a9451226885491211111e5086523e4643f8ed30c1d4284d52fa4dc8c885262244ad57599))
(k 8 25 0x4c9910ba50c3e8870ee1fd932662245d94721a528be8664f42655d03149926c5688290d25e1747d6a419644c7d0665e83ed054a43b4529551656a4beada14a2242947b252574419a90742f4558a52ba98821d0538445ca98652ba7184d87d10521ca101f8ab1c6438ad11229535082a660ea898a30f632caa81351730a5b43f8e914647cfb1134bcad8aa9c62b2a1889a4651c4ac555a52261d4a18e31435d50d12f0c355444d055941568b90d344266828bd29e226aaaa652447c7d9131172fc21c5f0fe33d350fb0c52cc32cbd0f611e61813ca32ac17c3aa4623e5d8958ab0f66783a85594221c748fe1a92acbf0ed38d5d244574b7)))))))
(br 150
(br 113
(k 7 20 0xa78bd29630c5a8af27ea392310e4f45f9a253c948a7b125e44a54b1753b49f8cb16a48c465494bc6084a8609462dcba92b4745a49f95a2a65e49897f3122528694b256898a9a8210e44c475491169a848887136294659291c252c9aa1614a16ea38679da30c5553709d52c655410690f25686795d1a2bc8708874d418c578b70ea4acc10854a511)
(k 9 31 0x246658b309aa5e16a888cb13557441a2608732cc109622233d2b0c351c1a289992222524868c31ec2d465a160f6222898cb2ac44c5ac44c9932c5793d30626c479570f619e2263b8438d62bc47c7b13623c649662224185a88f54c54c2ba4da26748648a51563e854d131a213a53d8b48c5f12f0cb17c558af14a5aced0599533a49e97612a32c4450b24615e6083d9d23b4a314714f23a48c9e89aa262fe9493f216435a9156294fb2862260c6216918b5a266586596633c5588e95e132528a09c2182568c3091a92978708ae8e12650d09921626cc909947c2264c8fb0a3244388cb0b53846088e9da32e6492b27aa192257ada4dca788337e6a4a98ccb224ac6654123a21c7693514a254188490b21c43c855262182648e13125a5111d42b428c4a448c991063847518a224bf9961ac67937091a228592b00ea2757f42c91a22474b30cb1f48f8b6848a821ac2a8e12b62549894506b32c9a8ad894982254a28f20c63487098a2f45287d112898318490494ac569562565d93d05719644c888ad06b4ac678cd87d1965d88895e19e324b33a415a7488933655c918ae8c62264d8529a22ec9e8cf30c4d48f89921a42c898a51567d823d1127e56ca3a324585fc978b31465d43d97950ca988b10d5145754135213698844d834dc26c435132f64c445a9e2529a8ab23a13614144c5991e85889a3e2ec50c859961863b4aea3212a9f8a09292169e886894a26264988c119647c8e9f61862ac8591f22632c5da56226226869412226145e52327e113384889454d4614bb1132827d91d0952824d4a289917a9593d3a4b7))
(br 162
(br 96
(k 7 23 0x558ad23a658659661ac4e8ed1521665a88e8961328c89aa3e0fe82854d2f2ac870ed4cc2cc7196e16e0428982f3545ac3b54327c44c558bf11f2cc769331c6858a49173ec50c768559f62668586aa261da2882e9662923b4992f218a8c8568b538c9107190e50c8990b1f627cc901ad5723c8c8b32d650c9783fa3a0ae5a8488b520a284598ba1f6af82e94316a8f88f9da2acc3)
(k 9 29 0x142169474529051c22fc3e8ac96a5049113e464769a90a117c292488a50be1447086d0e450cd10612dc6482dcc91aa3a4718ed21a4288990d1052cc419351a14c4214711171c2a18a195a2266a8769d247c2dd1d15326650cbb0ad1d2618ac9f631e5950b0a10bea48a182aa2e4748595938c2f256871a5e42c6587497e1a261842865a6a55c6494a1a14147096e12e4c87191320a4cc9a8bf18626a5984c8a145d5910554c12a429aa152a484d465ab25e42b5771321da8693d2623a4b55d432c5b90528e8c8429431c64747091908545c8594926a30d291e42d25648e9791861aa478f22b4a09291920b347499054aea8c83549141403592aba94a2d48289930a574948ab44c1172a47923242c898d52b2de8ab90525e44cb712b3a57d08f8cf2144d98304c8c24d4ac96925215c688c906931474a262ac3325997611f2cc23e42a264d4768da2ae3a4fb196ab92926a4746a8bf1da6642c84b06b2cc5d89495a3243d8fb08618c2cce91e4708bc8e916a2ac5d80311f15a5984b2323b4910ad17e2acb587d196418958b730c2ba6a864a261643d83ead64a50b07b38c8b0b308e8c615918d1714a14a0da861d2258319522ac32d6b1431d2b986a97e132828b28b74bc47497b06232a982444c8c9252524d542d3f12f22e14a2ae5b92b2ba54ca092944c21a5b95d2565f4a488727aa189787e25e9a889894a865684352f3b42dc8291717c44d0b2be27c5f93f0829132a4ab94310e284948828a51a4489491413b42665296f31638c318832861b49e9a92924a44f8ed10e4c829499384117294a19520a52cc31932284948e11c620c20ced214cb15947c4146195f252324569992ea4fca49330a545d1905d9922843c9491174f49484c959252a99430d146444c94a161291e48c935282ab88b90b2667088990b2444645ba0a2ea10e9a9051768f9aa0c626c3d90d13221c264c91da4f4a49293a49d))
(br 174
(br 96
(k 8 35 0xbf1665e48f94f2662d5110722244c93717a32a8c9d12963b41229a90e644de9431954f44d51320a2465a89522cbe8150963b41c85508a214628599aa50c718a10d24dc2acbd0874d47d8a195744c648598fb41442d3d5644455513517a3247d143226748b70b713710b5645a8d518a16a59883076aae1a4cb1566149e871ada4fc871d24cc7da520c912948c598cb1da4fc87137244828ab16ed484d48bab237e8289e94344c768992222b2d48752aa2a4be8b75ac196156348aca6a0ee5e8349aa489291523a47185a96e3253105aa224f4648991da47ca399f26e4147483a85aa265bc3d9232ca3ec55a525ac1d211d1f2ca55c559234d44f42f55925232455a321f651c9b87da525acb291957cc3)
(k 9 27 0x4c85f9364fcbc9290990914fd1109e2223589fa863ec3ec8f90d3a42464c8d516e2aca182cc633a4cb0869d23e874a6612a2b4e30552522847087527a264c306583d9aaa48cf2b63b4b69a926a262748989c23063a5290992dc23c3192928e48c9b8751166181d5112668f8598ed1c6292264718564d55b49b2b6254c89a91d233c5b92943445c919754f42dc7d1e44d43a84d93e4a46583a8e12525b87497a2222dc618e12644a8ab44c3843a535048cbd10c1e4b758c1e49910524448c3a4bd4fc8c83ca863b4948c90b71422ac4f8ed1225183c88b9d252494afa0f23a410d4326a5689f92926a324709c65481e5112822f4ac8ed11f22626a889aa1133a55508b264549051791f62194316317d50c5498314348cad8fb1112c685843146a487490a3242b26a9431d228c218c920a9e874ad216a42c8f9372b620c9e8c31f63143b4e920a0e958d132d210c51a5238c8c99921c2524c9051230b755ce1136176438ab0b710e258c4865ab29a838c873b45ac5f9461ec9b0b7384cc8ab2ea24425894a6a26ac48a304da465f88591321c4f4b5a0a22e769aa0875045b8dea525684daf228209950451862a52ab8baa8ea4844c8f30c504a7a8628242c708a317e64869d351753b45490514110e44d6b13232444da91162dc61a3e22630c9593f2ea4dc6494343454c4d96d106554708b310e1ec8b9491293b421cc91764349e8913a41c25b85baea1f42696d12250c9489b3120993858502d0d4258c915a8c85184397e344598e105916b1a4ab0911da3c8b708f91e619130e11562dc990992142683f856932184aa8950912fc899913122dc2a96a196828598a329653c31953226554508c916e0f6999d22f244d3510b24644c748559c24cd2908289b16e5a559133385194449d))
(br 134
(k 8 44 0x5b8a48bf0ca4c8cf17a2ac3e8a10424d44b86b12a2741a8711a20c41c4890913a46180f24dab230c490792dc5249b91f29e0951114906b1d248aaa1d28983c8c21491858905535650c3e84cadad885e875362d08a93522924d5792d455c2d52f1233544e91120a44cd48c91493a4bc95e29270965146ba8c48b216ac88a4b3220a9481f56913245c4e8ed2465ac1e5591aa22cb29a52221548502f5695d48290b22e524918a32b21f6948ed095324618b492222c9a9a51aa44531)
(br 180
(k 8 21 0x858439c608738d4923e20c518b310b5ac292489f60a33b5431293445548e95e22e9983ed3f41410e71aa615544438c8ba3a2869498626e51c979332865d468a260d25644a8870fa1746a8658ea296a48e313a1aa448439d20fe648d12869588e94f19628cc491325251c3145992f54c9f96528638d1907190e2cc7d8c325e5b44e94312a22e8c9491a21468582bcb335445d130294c53d14125e4c49484508621c9eac6226579290ab3050527e0ad4145f12f5942828293d32c4a48eaaa05d474a112f1564e8c903316644c5193f2945044f4cb2324a4e3082a5644c27e8ea7a3b48c9292aa4bc555532dc25e9e97d15a1b43e8912da2f42299528e54ca492918a3b48ca861d227a285172aa27a6883ca3a614305532321f69489ea860a545ced0ed23a2dc4ace92d642d3f214a9)
(k 9 29 0x12f6f4ca95911242cbe8aca6e2228f859abe29291a6a2daaa8439322a4d4888992122749430959231162fc21ca32162ac348d507d2cca3ab22a51d10b19657c9994b3065643e9435e44bc958992228284a8d1464354598ab3ec10e8289a9aa4bc4c9372aa122888fb13545ca39572868985ac88a6a3a4829171f64ccd487d2ca2ac5b91d1aa2244c92b286c8822ea4922594bc9051d2988768a4a2e9e85e9130ed38c8888720a1662f5350994bc3ecb713e2b22fcab099192b584c949354474e9044a264cc4444b0f648ca18991563ec8c95528caf0a991f2969a8aca225249191711e22eaa8449da2645649b8fb15a48caa8e30ea6448ba3a12b4754308f25e9e88b9532928c9862b24fc5048725e4f447460a2e27ad88550b71f4564505170c24f43e84b554528e1159182294b693d3b4505a10954444fc3113d61417a26476913504959113a40ba5544a8c30c28b8919d227a978aba8e6a4555592860c43851f070a46889650faa48225493448ba16a095b28e15e5e8951c20a41891d5544481514a12cd08390c1344b28a09da6a491141189255911553621f44883104c8c20c4148ab19e6547187d2860e4b28a08c11254914a345790959111c630c428a11c28e88baca184d48cb362684c29911d25247909522636274826511564ab92f1563043c96554c2aa8e93d226548aa871a922a4bc9650f2295310b32226a4c486589218c678bd13e2dc18cbca2623e44c709561964aca987712a27c458659126248bad62f225688986166444ac859996ab8d39173ec0952ae4c4bd30c5f9110c6226658889662267089f3a432c45cb31825bc9f89f0fe30c5b97919e4bd231230d3ab2449372564f4d497d2228e8608a48b321c7d93322e2b2658bd0d52ac5b81994a13e89a1627e4bca903da5e32ce34d4b5)))))))
(br 125
(br 156
(k 9 29 0x17c7907923c4faca53c3d9891133042648b28255c748658aeae653caa8d12f61745289910e59d3d0d22ca5297d26224432d5513d304285630a1254748b345c1568984cacaa085952356445d4511711728e658ab3061ed351291825a4be93f11e58c3d8a30a145d0d08ba2656c3d92b2b228c9ab4e27a3a4b29672b2af822660a2eab9aa2ca44ca395b12948cb39351464ac869572c66189196f16e1eca095f29e3b874899095624a28a32ce22e30d35524135173554c31292baa38f22141ecc11564fca0a3e1552b230ca494327e53c17c9f0ae2ac438ac92a2269a8d714365c538e945ca091f2bc32c1e4b98a188748c564c7b062cace8918ba58c20ca192a0c632cd51633a448d5709938d170549431762bc608d72c627d170fa3a455a9259c60ca30cb31248c5193d4a44d4ac8e925659c21cae92b1465b8a527e3551f0af50423e4888f14a2b4ab8b1a8e14651cc10af5942bc5b28248cc33b41555cd5f2c22cc32d132c63545588698621ca0985089a8eae889ace4acab865caf15715e1e4d795f14e4d87d0f62a457cb30c62ac5d88995732d170c11422ccc195715e14aaf91618622e2bc988a930a5b85798228c958ed2ceb288994716523d3f0c31372846a8a308b56c568aa95251c14aafa2e196c783c89b1861ec51aba4c4748538a124414c564af19624451982152304c293510e354aeaae17357c488c295e5ecc78a315f55c66d3516730d630a112a2b4564d530a2945489123c15914c568a514ec9a7e91a0a1413b4a493f26269c3442557514a5954727a4352d)
(br 116
(k 8 25 0x414aa94957cc115213eae8d52622144e88ea822d4968ae8b51322843197d27a186958c91aa5148295551c282768912b21a4998a3aea1445d8b30ed5143b49909135430cb18c6414aa8c94d45742d45e8991423249b8af28226c9e97b1aa554a196130c4754920a9493f1292824d42e8a918232496a261da51c988911862dcac9a71923049489d0fe57c9f88f1aa4152327c9198f2e64ccc994b2b255cb18c913a5bc5a8c12d2524af85f11e5749593f186bb82dc7b15527ca08d51325cc2bc690c617a3e831860906548418b521c2d49d14120a8983e9960b72d44a8a49aa1964e889a62116429411892a444d050aca8614231992ae864966149554ac93f1da5849a99b1965b43e8a92829189895d13e488448b50fa2644886b15d1fc5b85b0f213d2d4a130d17)
(br 161
(k 8 20 0x474b513a0cb23a519792b21d4c118313a5b8872ce52ca093d06885e96e4ac59cc34742ce9199f29651c8729e17c9e88f4b45dc6a95719666ca7a8a5a451ca2852a5a48d2915916f4a4ae94f2fe5a4a094544c5645b8d518630559196196bf85b0d621c9f09f05f43513159226478594a4a8a344b09632e69494111327413a61a964f4274988ed14a2b28e9452823065ccaca522ae304c953c14a5b87b10e4742dd3d2fa52ca08ed292574524a10c12f4a9175175282644cc95d18951ccb9452f6a78a78c344c8e8595732f62ed9f14f32ca494b6bc5a46489f1862944e8ed21a4a427ca92825246595e8b8a58632b244c528ad13d0c6648baa464b53f)
(br 171
(k 9 23 0x59cc19a726a53c4790d4b45a55d26225aa489116914648ca797a12d2d25b92b1224c476844969574ad08f92b21a4d44794f2dc60c47979226a385ba4616e5a93129257cae95209d2c6474688991da2d4b745c13a4743c8af1da1a4bc8ad1364d44c85b89648ca912282845c6195d2662445e9972965247688f226ba93d5645743492326a4c4619132b26488b8cb087132858c1a9e5cc1dce30b530c42d2d0b757c2be5b9da5245fcaf94f12282a8aaf90516148cc4979262216a48ba8a296e7687510b2ceb482faba4b4524bd0b753c42d9706b16e2cc82882a462545187523c42d1f0ac8ed1e49889510b4745e92320a8b85b90b25a8981749184d2f4b392b21a344a49130f25e4a292221626242c8e9926b8a48af0952ca624a39492ea8f96925a2f452d552ee19b4f4a28952be4148f12d48c98891931192898478952262923f8d145cc330423c4744f4859826194126a282458a28be16e86860a0a2ea4acb39650b632c5d9c33264d4a0a3e11e2cc5651f262414a0ac618228a619415cc2928f861a2e4149d1690f64748691f4cc11c609460c128a8b8b3a16898434c122e4d457d492829182742dd5948c2f4b553cd5)
(k 9 27 0x2b2598b72662acb389aa7a324a39993224c4a089520a0f2899690cb2ca09945d411922845393115923e598ccae62265a859a92a28625132f442ca31592262945b991332254988a31925048291d48c296a48631662dc325310bd28c3250510b5644cd450ac95d21698a2620a8f88fa3a60823d3d304ac97a2dc4f9292824d42dd1d0565493547911d1aa4888591d122a286253d16e5043592926a5646b89fa8a5581454f4b491721a2e8bd3044d4793245950505b5292f48290d2824d46494513d1e448aba22e2f48705497a214438b705e982a794622e21c9d0b729e968a514117a14159c5e96e5cca497d1175942a52309f304868134a2a1648ca494f2be9a89ea3a1632aca30ab23aac8439691e43054b08ba465a889889a8a42c8e9891135745e9291455a448ca335426aa28c141448c27d3f11e53d2d32c3248b949152624a09290b72be52451ad22944e93510e2d4af58451444d5d10e15e5194120a4d44c84c8f2594528b711f20a434988868b1a7a3b4958d123ea4848ad228e8e88e93523e4f4bd1922ce1aa1825ea7a434a288e96e294829355842b22dcaf8ed1172848f9825e482935574a0aea08f8d22844f9aa4e894a5a618a28b09324a4274692ca16a9688515223c474c112d26c354a51923b44b4c3169284304af12d0fe2bcb70af10a4a4529232624d450a0a47cad)))))
(br 113
(br 131
(k 9 24 0xa916cad817626d2f2f69688b2b22743c8c7a5216a4e45722608b4e4ae8bd38426c8995e25e6089a87b2ba2d44e8bd11e53c664952264ca460b605b4b4a52b23044e83d83f92f32c478f20b65186b0bd145294bb12344c0faae8950b6266979360be284a093d05e2ec1ec7f4dc2ee9a870a465796e12926c9711e63c258a148c888a712e12e4bc9b28a5049a86b11612d48cbb25247457897afe4dcc30e112d4bd4b12f4fc23c14e769634bc4bd351c254c23d5d08f5bc4582b95334e9f89196e1234b4b488b1822d5290b2a7e14a4792e1421232d47697a0c68985f16e1364b87e27a5fc5d52f1ec2964797f1134fc99002d6709618c3592f2ee5ec8eb1e56cb797f0b64d4c30a59da4a45b8c351409611ca289526c768a51c21f40787b09e1c2bb8a31869ba1614a0ba5a84f0a51acae92f22628c888b715a24626cae92914e1ec8885391625e5a94b2166ac5151d1e42dc26cada72b4824645a725e83e84c96a9a852cb510a2a8428b1a925483588b07d28c53848aba11e6187b1352968e81ac8f0f6a094319b4bc24450885524252ae8889da254529369689689189559ca487f2ee2965a8c18d64bc4b4c32d22a42649b2bccf)
(br 133
(k 9 29 0x1daa58b094b14a2ae549af2524c48f099262152bf96e2fecc8ab94b11c55d230cb18228e4791323a4c56f0c11172f44d4974fc324a317527e23c648b7262294ad04795932c5094933259445cc133e4a432d6915722ca593f514192478c30f65fcb79470be5049a8a51612dc8e8ed1c208719222c53913296478b618f48c9a8ed0d613c2f8a50f6238ab946968ba92d246678252aa9754b45089931632c4b5472fa5049e93112d2de5dd491495645bd6514955c5049aa2629662d6916f0688ed4b438549312a595935e2aa9882d9964a4275691324f55b0a49522d8ad17a56cd592919258c3da5a284598a726230c238c11c22444c8b559c525170c9169296524ac94116a296504ad35644d9b05664c6093f5152f0898bd27e4c4c10a51dc509831c24b44b4cf1469b809a1525a9292b2479170f29789514e2644b832ce11324749499d12e29c3847912a4d4a4a8a2cc12ca311614a4e82699217a568c10cb574bf08f0509c26485394a2dc688528b73b4524bd1324ac4c4608fe2f28e8a4a52296384438bf17a3b44c891a925652f0ae9869a86885b84d992aea822fe3b53716925226aa592f33d11)
(br 137
(k 8 26 0x6b09e609862fc9f8a92f466d7f2d251418261a5218c9a8530305892ca30c2fa2e1ac9593f31e4dcb715305f17e6099216e2d5411391823247712316316e4d99e2a65186795e1821924a4c312933c9a8a308b294bfa5a0c59174e4bb0b74ac9185499e30cba8518a522ca59c227e0972dc439c2272529ab34e0332dcd3ad2066ab92d182514948708ae1c22dd8f32c17e439232824ccba89933e2465b86312d16e48c999960c64b49b0c90c66082ecc951448cb503e93645c989350c64fc4b5452ce5045a98b0d66785d89911e61a5e26a1864e44d461aba608479c214228c578ad2442dc608ea0f25d4a513916e868304b715e14a7090d21430448860a1ab486193a1462945b8bf5040bb4e4332c65045789d0b630c91a5e136648b292f2824345b9352564dc23cae941116a9891b0696826c7925a59cc594b33d11)
(br 81
(k 0 0 0x0)
(br 139
(k 9 24 0x159252324a487910e6085f0c132cd69911162863599f15760c16a5546493150d4f1656655d16958c5653f09a98250cb294f584678b48bf93f2de2fa9e95331e28ec1823cc114a54ca78b755c6bd551612b44392e2865a59b282a289f8c115a5a4bf0988ed3045e935192384678a54442ca5045095d2dc27a4c9c22545a89b157324664cf12b3045e9632a44cc2d84797e6d45697d0c1594888cb23a19917ea49ab2de584ac98f26655cb2941182a293504d8bb5a49989d6945aa5e27a25e50cb712a6f42646090e10e958b312f2e660cbd92b2feb188b08311c16e3c8978b7214a289116a23ca50cb4fc4fc5cd3d32260cdd98b48c182438912fc554978bdab232c9f94313f48c9593d3844f4bf85b30658c9592f30c10a3c89519b4bc2388328a246458aca562e6598458f667a721522d48528a2a4a08690c4a7a4e96e28a2dc5d05b9da608438fe32454c8e83495555ca11861964ac3253d5244f4cf149196294ad065a865cd9b0c125622c538ad14a33c5b8b52f416c23ca1a460f29f94f07154cce94926a4cc59963256505390b71572fa47423d5908ea19632a64ac0f69e8b3116678d62f6294678cb2468881ed1107f304ad82183f8be2945996e1361f8888d60f62944391e1662dc479862862dd3f0d14ac1669c87b0a11c46483ca224acad89133c4744d54917a5692a19b3046596319e4d4598e118654c66c53d3911e1ac4e8e13561ec50ccb1861545b23a13a32cb509b11c32d4515b07d2f04a8f24fc26833116474ae9570712d4568708c62a432cb1a5e274608b308b3241ad2b2fd75)
(k 8 27 0x4784c8790fa30c978af5e47695b11632ca1957332aa856ac22969a9821869894127e1862544293515e5643a85d4340ed47498aea5041328e92a5a85e8c92fc2222649b0c130c5d8af2dc30461a52294444e114122209e4447095d08718c3a870a1a10eca93f32430d4911d2fc17e8e8a4a5e444bd05790e17a5f95b16a2dd2914925276a5a1823248e8ae96a14a61a3209b04b21c3fa5e5ec9894112a12a88864916296489291325642555d2326785d4af05b94217e50cb69572662bca515d25a5e8d125e12d4bc9b1768887692f186608b2953564574678c12d45753f26a9c8658438e114a2f44e8c92824c52f0e127232cb70c93045695202f55b4e4a096f28e565190c15745d8b715d4fca588cb560a73b4709291525cccb11963c4e9312aa4d4568a125a5853d))))))
(br 118
(br 139
(k 6 18 0x3d9d22d42d47105a9d24e85d1334bc8299617eb184eaa65a425ebe88b2ec648a90d70cb574aca160be9589793d3042526598f2b2594c19532aea28cf)
(br 143
(k 7 29 0x32c2dc20c578972b60714ac8b08b42c29dc309764c4b56316b2162d9861ec518cb0619735ac51a660e11964f84b13a4b4578a52665fa0e14a5493f1824b4a295b2ae2b46aa16216df883ad617cc183f25257cb197310650c6798f0664cc95a9612b30d3904888b2961327092d12d28c9f883175116384bc9592d25151d25229457a0e2166b8418e12dc254d50a32fc182999964e4ab0ab51c27487)
(br 162
(k 7 26 0x27a6a965292554b58b290a2ac9f84342c95854c9495f2ad7314a83865a8e19642c648d11523043196e2e62a4bb094ad6bf827c548bb14a2ce6b8c916e999930b64fc8ea5e2526189592f1869c8af9d2256ab8a9b06186a1842d070c350d2d10e1d2414a599e14932d0d)
(br 84
(k 7 25 0x11e0fa14642cbb17cad94b0d61769591d05f2ac244834b460848ad21562484aa9212a2ec2aca30fe25cab86b35c256a4b261ae295330690742ac528a992220cc98a3266304bd09d3842146092d14a4ac559362c612aa4afa0a3294b712d2bd07)
(br 131
(k 9 25 0x2923a4af1962acbc90559c216a4ad2214a989b175444aa89ea3a26430d2910b2463e85245e8af5b43c91d0ab38430d191113a45296a2921869a9a22964f4ac8a5ad2d28858658ab18d3f14119e4fc648a50fa5252b0ab1821054449e85b30c11ca30b70a32accb03ca7a5048c922196214351411493045908892948c618cb2d42464d8609222545f8e12f457c444590d65252b05a8a6628609d20cb2d422cbd1d22fc5188527e6baba15d12216a8c986564d285aa7a474b492910a4fd430b5232594b38cb27e2b2554910854f4689351ae4743e8a50912f4bb0344c12ea1e4349634ac4ac554af11657c6794930c2dccb1734bc186b18618b51323a48b0b615e3c8459a217528d3505aada385490d115e428458d21d22fc3149b0fe214c10e110a5049e95d16a1646295f12a2fc6b9561361464f87b1ae2fc578e11566581a4bd1a25d82d9530f22ac5d8b513632ca548c214b186195e3049494f50c9fa7209f1469595b23a2ec4785f0f618c97895ac60a51464c8890895042456907d1ae6485fb6615f504a48c114e28c9593530c30ca495627a9ba1625e2acb70b714930d7312f1161869596750c1e49c8459952b653c9e8891922fcdeaba13d575a9091504654cca921921a44915b2f25944289136a274b7943135654aa8fa0c15244bcb547422c4885f3445282bd1d30a4f4ae8678bb1561464c92235c3484a86329456d0b19619e618c4abe554224a0869132304c28c92f4ca8429755256748c2ae53d232aa5044d8bb27a5ac4d4e93222fcc286923a4fcae95f1564bc5b9694a52d)
(k 7 25 0x24af225e304cca4696a924c42d5590c2146b485a94a10e4b84fa6665852832d4926a4148895912e4c860ad23c8ad1691a25d8b49112ae5f499832c992d4c187097625456aba2461962b470983282bc93125625c57d590792ecb494b26e4882495622c244c31751ae156ac93118628ccc9693545b818c9895928215c2987b06627c2d89713148c998b70a338428cab16b4d48299630c9d1491694b48288954c4b4c9))))))
(br 84
(k 8 31 0x7088299e7494525227c9a855ce11e42ed1d27e4ac414c90d22950710e10744cab10717a594a2855aba17a3da1619e42d1f051a165986ba2e262146689572d61fc3d8972f22ccc98a10f225ab18a72668589913d4e442d1f2fa14a838259135742163ca0a2ea4fcb703e9565dcaf9472b615c5d8b323e25c538830f62dc6892b26627e3ca6a08542c4f8832862dc96a8a13227e4f8971061ec5e8b745ce132c41c5aca592b14144cb484ca160a5385ad13548c29491afa14a8684b2322fccb0b726a8f8514749964bc8c870a925a4a19290c620c959231428b8838b326a294568a10ab47c91a0a1ae6481f46b1d2654a38d105a10a949450d23149a89528620c64a5a1c22948b9230d220c56935156324bb10e26c9d0cb13720a45ca1a724648685ba5647c8e8b31924b4438cf2bc41cc1)
(br 112
(k 9 23 0x488b32860b31e4a78a52c69186a9761d26196517e25e4151106b1765a8b197a13e9f85084c96a578a591613e1068b8bb09fa2232cab0ea16a2845598632448c9d15d0cb0ab5bc598bf27ab59972465045da5a30a5745d895246ab85085b0bb2d49b9630d52ac6497a1aa2943a8c51862746490d5a51345c968ad9161568287f0d650ca58a70f655445cbb0794cca490d1172742acb523a196a290a19e0bd2226b89496a14a2ed411a221495853a6e2fc5042f956968214d75145d4d505f92d4445589fa8aae85d8b49aa2ac9d05144145f57cb310a07910e969052b29185592d12e55d131454cc48c5593f2c65a4898d11763f88993e1a22d6b39592f25249991709a9781b52d2d229c9997e14e5e9961752d48892b14b4b45f91313a458504978ab0cb5243c9532621329e8c912f29c888c32964dd2d12a22c6a9468582d42a6888cb42c998618cb4e4d70cb514a1a3e2dc30c47c5195722228a6194325e4e823e2849d29c5591142c2ad3f0ab44c30d6305092b574b7054cab5148891916b4742ac310f250c898912142d64597e2942263b8ae8950ee3a4979861840c4ab03b883156bc8a4a323a5751134fc2ea5590a16e28a74a3e5a81d2ba9865e8a09332c622ca493f13e4aca592f2d225c898a310609127e20aa7977216ae95f23e0d69783110628c2e9562fc5e8a532c464918bf23a4fca589a8f222caf03d8bda86504c3116294c588525e2fcaf85e54125e14632c9120a15932c1d4c31e41fc7b0cb30a33c748bd1140f2c7a7a4dc32c978af1865044793d17a5245b08b2d52307915e16c5f93d0c3414a18a314a54d2b0919160f25b8cf3062d422cc344c10a48c68aba53c6193326a4f45a937086514ab0ada5e22c9b9632be50d3f4e507)
(k 8 28 0x9a8853042e8b514b3543c85ea7e1828988b9321aa9786a8ba8aa2651106097a828304c32262544c9116644156917e19657845c5d22229caf9164743051f1232742bca325a0a330cc90b55142d4bb09c84d96d4b4a2a264745389c87d1894d4ba9112a627482a46106136a296a1351f4b484b29654c538a30c218cba99209b2dd331233041462eccf2442ecd71231332f4678f62bc4d4aa8baa8a254af9432b225a5d5230ad174a4831a3a5045d4aaa220a12ecc9169195324998592a65749c9120e26a81b4538654b44d43886520a3545b8f24c89a9232f4145415391842f4968b1aba2642f5112d413e4d92311614e9789b8af25e2f4af8d6609868388b8b518659887))))))))
(br 115
(br 107
(br 106
(k 8 22 0xaa88b8af1462ec27c4113d53441c7d0694cc3285085d92e24ccc8a309e27c3298714c5c5513ccb342c9188597a104a889f1762744a8852d253842d3d4642ba34a0a27622d796544dd3517d029a523e96a16636c2d49727e22e5d84a87d25e4fca71572f28c85e55d44d4504b8e620c9f94310b2ec999231461464a8de8aa28a498268d22fc4f8af276a7824c6922e31453c4593d29c2087717e194368b713e28c4a83a8a710a42ca28458a74f4b499227636d3909f12a1a4b11392ec4dc7116a9889a9332461426d84ba0e19289899a1622e5d8a497e19229c3b87922e4285f48b2d51d)
(br 148
(k 9 27 0x269123a44dc44cdb26a4ec4fd0522e2661a4c313342c5385f8532cc5d89a94316641c938fa1462ec578a71424fc8b8bf20e61449cfb06a41459c9e9692f25250b22c1a41f46514e4ecc294724645c268710f22244985d1f6324a965441cbd0a18eaa78224838791863e84ec8b2dc22d730da2fcc293927a27cb50618aa33e3a845045075284bd0ea1a43892d1629a8498aa2b83a91e1e44fc4f4c31124e82c4750642bc4d55705d2ec9f89aa66146938b31f424630d353a617459b2a0a64f4af88b29c24ecfb4a24e7d8938a1a6a8289a8999b6328838cfa9e2cc5f94917d4f4d28fb42c1162294d2ba4cd850cb12e4cc5f8af1462cc1683ec7327c4e84f9622466184ea7a5a81947d06a32cc282d24624c19867cdb2f47d8c92a56d05e88b2beae90720a0fa5b97115d3a45b53d25e0fa9c84129a21634b521b60752843c8a7152b6836cb11f4328bf0822745a88b176628b896d0318579b6a183996e0a1125275545f50b022c5d284c50b72cc1120f555414224bb1528e8458508fe1b65d90712e30c2ed1714e12641c539791f645c0e95220e4785893a29e2165388213e5989385e0da5f93d0b122e3282845d2d545)
(k 9 31 0x1622666487716e29c2c4b313e45c55c8b0c90d25483a8950aa9389a9762d42fa1f4519712964ecdb24e2542dc9d224a684790a3ec1283508a3cc1dc950aa0552553b08f1cc5351716d4bc13ad492f27649d4916d5440db232ba8ea2dc42a7a648a38f31765b413aa391f1f66d893a2e1924a94f5544ec9392f28e53c8588597e9885c53129a1c85e96a22e628b68a78fa2fca88cfaba30c8b97916a9a85d5bc0858fb2c4428cb5bd7536a694c298b2da2541c8c509648c2e858a6a3281a4db1264d4cc95114d3523c86da72464b6a0a14e0fa4a92d14708592e27a9f93a4b4a59271274bc9cb3e13a1264a9d21861fd310859190ba24c9715227c5f8b30ae1fc4d02a89a22c9894611e116498859b628d0507524e28c3cc51a0a3286d98a0f32aecfa6a2ea274c48ca93d0ca3ec5e87d8fe4c4555442168282f8fa5d82dcbd2d425e1b6858ab9f61b69f885a962aa5d8cf8afa661f53516a5889e891a7e4cc89827a9e4bc2ec4aa3e1f64789f0a71865d45a9172262cc4f94b16e1f64bae60fa8c97a09fa967989e9f636c5f8b716644c45cc33241d414cc914e44c5d9551352d4a30931b642c545354144d48b8a5a162ec5b83ea0e458e6a991d08b91642c45cbb2ae4ec979072261432c4c31170fe3283e84994e30c970b116e2ec28a4e0725a89e893afa7d8b889729a21c4991e0191445882c93a2844a9714145bc5493f4741cc52cc92324fc749391992729a8852f210a828b524e2845d5141ec978a791d2ec8f91313536c4bcc317123c4bd1712f2aea586da6624e48c4f51d13e7d897a0a24e1865e53520a4748c9170e62be9992f1662fc9f9e62aa4f47d8828d29c828cdb14515c5d88ca0a19242842a6220a4a893a3a3ec47a8626a146648a59164fc146648a91f660c358b349c22d450db50c28cbb0db41428ce927537)))
(br 97
(br 87
(k 9 26 0x2263ec49d7b2f48395709397a0c8bd92a26e48c8b24e8b8a12a250c5b85926a5cc344952ce14e3440ec954dc1cc6310522c298398ab41d6f03b22ec58938478ab44ca18fb52c1a255a5627220a44c23d555bcb99192561925088d1264d4db0a10d64bc9992b2722342548f13529c7689323259816f654768ea4eca584516a22c4a87d2b24148f2324d46889e0b526a9e8d10ab0a620ca19124649587312629c4ad0725c4ac55855a6a5d88992705e96a11a2c4968b56540c8ab05a4753d13d10416e6d9120ea23c5991608b1d4f308a11636d050b50ea3cc9694d272d485e96d16e8386da5e2862343a8ab4ac2242dc93a0a4d4d14a42f44a8468f32a2aa9750731e65b9291434e42ad072322524744684a44a99510e4788d2a24749b9af142aa8b70bd3b44bcab49c254a68a68aba8e898730b73cc5d52b20e4b84686316e50c978f308d2544986b20e2ac688979b62324a4bd14e4b53512307225c5384b1da1a4558a112322c6d92b2ece3)
(br 143
(k 8 22 0x5d44c50554c5a9550ab4d4a1844c7d8fe9b8b9b3e296cb852d534ac9c83994b0ab22c2b89d28e3247699f1b623d45046a8a50c9a93911246445b0e1e63ec8cb262be09750d4b4a41dca982e8799134d49488f2f4649171662764585db760fb5647985dad63255f15f3b45445d88b36c1766da86b7828c4aade2d4ba85711e4ac25c8b2dc3ec7992b2a65dc9d8572265144e8ab1662dc3a9a23cd53414a291916a32c439561e65183a91e0f69d8fb29617a7485aa562cc3cc9a92a26a12c5b93a1e66249a879a524b84b8a32e64ad4349c28ab191911e61c659471b654c45d4341c32eb693516e2ec3449d2765e422455ae6524a88a896d54c54d2b12b1565250728610562d190449568983455349c564a58939052ce2cd6b1b63247692d4dc4dc5ad534c533)
(br 151
(k 8 27 0xfb1962c49d8b51424d44994508f1dc4e8939472ac7186d1431c64a8a18b736c49c9a9550e629c7196624e8c9390a1a2e5ec38cdb1435bcbc8b71665248c93b2da0558fe47a4e54c38c770a72aa2d88b87f4e5330972de2ac7dace14e2cc1cc6d8fe3448ca4614b1dc598db31659ca18b712655c4aa624dc20a0aa6889d262aa89b92a1d4558a71274d44dd190fb17a5ec5884f11a25c94927192798b528c13a7d8a3a8a9584cc1d4db58cb592b28a2550706487324e1643d9190f228c9511a17c29cb70d23b42924a96223a4488b926232828971071052f4ab09336c12a5b93a4a4bb)
(k 9 30 0x2a610549ca31c625c8389189722c0ea9396a12e49d1714751444c7d8c92465c49c94d312a58a6479b610425c8915549c9a8918ee0fe718ab07515949cd127613555ccb05b8591925644baaa1969a8770d411e6d9d20ab1b64b88a2521fcb51752cc0ee93a8a0fe24e44a0a24e0fea8851a462d450d1d07f4dc49d751d24a820a3ba4eb58558b607f66c2ae47a4e2cc418b7063284558419d224eb188992e4148b05194323c5594b36a2349d94d20a2cc5b8559c60fe7d855a6a51453a720953eca1897106076998e614e24e13c9511636cbb0830bb13722d271a32a67d8cb12e29cf30ab8fb1fc9a8db27611e4589a8772eca49372968b80bcdb2d62dc4588baae83ade0db1554a5331334ac12e8996a2aa278ca92a41452d451290952669e91907520a654d123a1dc988999568b855c7992e9d845d59157474a3877133654969492ee1e69d8ab89e276a2af626a4ec998db54c22e0be8992952c3984b89e2ac9d8a591e2dc8c9752d611ec99160558fe52ca192d27655c2383d11689ade14311e8bac61354cc52c7f23251cb693b1534aca2a720d650c6d9133269b8fb0b511a25c9493b2d612a4e89b94b12e32c2793922c22cb309d4ac23ce91392852713722e07f2249e9f60fc4597309e1f65592709d4ac6d93b2ec11e2ec9725647417d4341d5f))))
(br 87
(br 113
(k 9 27 0x21c5ea9e58b5632a6a88d13b3b44f4ca96a5d45655525a2dada89348c4ec9494d16e0aeca87f1267d8ba8551da6542909494d53cba88b1aa1aa5552328628653d351236546913b1234d5371750555544993520e1527692d2323e82d4711ac53c4ec9515222c6d95525c1b69d94b26aa385993f3cc11a3ece493953c48cbb1561ac839a912a51cb78b327e3cccaa5e29a252a78d54ac3cca793725e41d6317926e1763ec4b8998d2176d7aaa2f2c483ea8e2ea769831564ec55d3d0b527a6149a82f4b55542d44eced5f43b49714f234a8846a46b684383197a12c9e85e9da3544ec76a6a2da9f8aa4ac4ec22c5ea7a544ac87d1664bc4ab529385499513928c5b88d2d21a48c9511e655c769a90aaaae154ba9a50b4ab2a7a9a08f1a53d1350931f54b08b49c6145aa5610a2a52d0ed0ed1ac6d95714f4a49589aa760ea5a85a9e649d6d0db1573b49c8939a25ac5a92b48d13093a4624e3e8534693ec9d9512f224e624a1a9e16e2c8baa5a29c4e53d1273b4095351951e45e47d96b2662c4aa9520f24e4b54c43ec36c5d5691d4318bb08a49c428938f212322cd50f31f6598428891b45385648b2d40ea449a226a1564497a0211d42143c9aa1445e8b52542244a86a8bd2d54908914e5346d8bd11641c898f34a51d)
(br 106
(k 8 28 0x1271da53429a48d3d2ce4dcd294744cbc82c96a09344d5504d5135cc599432524ec9eb7a4644ecd116f2aa5f8a717553c4ed2f2be9993733e5eca894324e5ac5cd3531215424c4a88b2922ec9b9551f4978f309f0f25a8555732cc8c8498ab3444eca71730aa36ccf9472fa29c9f97926e50cba9492722ec979da25d590898b5a4e0968cb2a5546893714e2fc9c9350ab53d17079a6645d0502986922e4693715653c3287993e2f42287691e1c40d24691631422c3896210a53848c6911e2349c8a31f42343489f12436c538ed17522c4f94f34a5089517312a1c4ac9370852fc538a68fa53cbc97d09f16622c4a9421b49a8b20fa53cb514317ea4a622d649c5f94f20a29c5aa5614344c5653520a25c1f4bb41c0db44c6549e9664ac5e8a350c22c7f20e2de5b87692e22e5d88b87f29c1f43ca6a1072145d92322e6285387d3442464297e0da5a45b97525427c12cb522e3447687f29e28c798ab49d1d)
(br 155
(k 8 24 0x2e63441ac286b78d14d45db2a6148c9491574f49e9510fa2ec5498d2325e4b49496553b13553c51d590d174495822c9d9552eaac94714e2a48c8ab2d62cc9a92b414654a1a2e276d4849c7d8a32862cc68973564918daa7a16e3e9472269c84d5134b43ec91a5e24e4d43ed052963b49d8e912750c4157d0bf44c96a6229e2ec8295525a1a5070a715757c6293517e0a65982fd232ec55d291231f6978898fb50c4a4255593444d4aba7a1660e67da561761ac5e8d113e53c8292b17e255270bf0e93ecab12b41c48c55d27286414688b515641c3ecdb28d1d)
(k 9 25 0x36a0d248d7518a5541d4b11235645ecb70a91da0fe4295522e3154d03aa2e234970d624e4ed2f0b32b222d0505b51c2cc5189ea621aca39171521149d9921756549896d13113148d55147564968a19da0d29d8084fb2628292f36c18d0703444d4ed11e4e54b0a32d452d3322e272694bf99f2a261d751693149da264bcbd87997e53c4ccaf9f620e20a7d97620e9f89a91d20a4644752b29e3445fa4e2760853b43ea9a1a49691d25e3cc8383b43f1521f4588f311a9a8a79335ac3a89aa6213b53c999072dc2f43a8b71ac0d27da0a20a1f6629761a25f844c8ea6a4f4458ed2924149692f51c1af44c8f0a64bc8283286b20a7d8bf36d6f2ac0fa6d852cb1a9e1054ed430d6534978a7a7e296498a79521fcfb12f2ec55cb31232fc2fcf305b8db25e50c548bb1d24d45f95753cca917166998a58bb1e64ec7693d1430bd2d448c47aaa16a5b85aa7a1554e5850693a4649f62da18a23d552b241815cfb112146478b3156194748fa16a345350bb2465fa4e1352d4749171493cca70a7b0a2cc538d133e2d479a5619f2ed0709aade49c5554316f36c5bd3b25615555da507d1a230ab98b54e4564999712f249c3693b16a3a4ab98d2fa6f4ed0a1ae2684599894f44d4099520b7a9a69493b0a2d5a916f4b43a96a4ec498ed27a5a4958b486624eaf89ca662342d4851896142564295553453c99b3e2c679855a0e16a49d5712717f3ec9d8b31422fca19072561f43b48b31455c62952b685cc799432765f5592ce55c959a933e3a49693d52d1303f8c51c4358a70ae2b2508b31571567683a96a1560732dc75286234890aa93e1c8286629da54824c9f1da45c9e88920e49c550b53440aeaa8224b5564bd0688c52dc490ac92f3ec2a4f316622c6893b20e828a693317a3445394920a4bca195524ea38428a69161249d9922aa3448994732a4fc9d9171662fc5592b14d614db47529))))
(br 137
(br 57
(k 9 28 0x4689312b27c4b43b4a69da45c5a9553124b865ad68f9370e953c53d0709e2fe3b4598c91f624cb584f27c6a82cc5d4e4a184f9e611a42c4faaea584b8989924782c49326a18c10d6f2fc29e6585b29a1ec8593b2561ac689670fa45c5e8a111e71859a461422cc659b60ed19645c5e89f0ea3ed4b21623ca191f1c63f84586b12642c1fce31e65b81fcbd2463246a8b707f1d4298ed20e09e15cab9732f625c58cb70eea783b93e0f6344bf17b2a68f83a4b55542acfb0d108f234508b127a42c8c87d2cc0d4768b12a438c5a8bf254a317311712a468a1ad22bedb8ab99641c234ab13b2fc9e8cf8ab27a36d371c62fa0d52fc658e320e2ac948e967d4b08bb3e4f5390ab16e36c9ea9e1572fca309f3ec13abe81babe23a9b8ee0ae38c5f845d552eaab8bd1562aec588f12a314a915706d8b35f55f29e2dc55931129664c58e920e2547192e27625c3543747c15655c254948e25d4b599957c4d4718cb59c5191f15f22e9b8afa163f823cb30ee2ac2622987b09728c4a88f2321b6a793e13d13e5994f55c23ce913d50c83852d6b0a63a41c5072aa50cab823047354478fe11e36c9a8a30db1fc47cab0711dc288b10ba164cb08f1661dc5587a10618c3b83b9662b84287526a53c6d99211a2a4e31391391b634476a762e68e865aea41cbf5bd33)
(k 9 33 0x2964b8748d116a4e4b582e93949d1f08b2725aca196e23e344b30975f425259aae16e47d3303728c2d4430b70be4ccaba6e16e6a828c2f8571263cc5986b2dc4f0771561acb193328e324328890b30ae1ac4495f0a61792323241cab863106b78ab9b602e95658c0a98b26e5ec8594b4d48e84f01516e54885075314aa855a8a2544d49d07712a17aa58a325c3a4519da48c18a0b23aa962145b92627249c329aa1461acaf93312eab85b9b63f841c0ba3f85f146a5851a9e5589516c0521aa518970d6558631da51c4987b2ae48c49c3b88593b28cb715729e2f8b119236ce30468bd15223e9a97518a4745a92e2cc588a30ed1fc1fc939c66583149720eba97f20e54c9b89d1624ece30bd1ac4183448fa96658518c64ac54c1fd4b10ab588f8ee1351da559522543b44a48f879ab24b8a327c1da45a2e20e146719432764ac4586b0ee20c1fcb39962967699330e2548bafa04307f1ed4b0aa4643592b29ec78358534cb25ca1abe08b1466582e97a3444189516a2a55704f9469188f82793e6482845589516211f2ac9717f1fd4b17c22c5488b95f2ac1b49d1061543581fd5715c3b8344cb47c28cd512a4986295523e5f83249b8ae97e3cc4f49752c8c8a32cc26e4f9a30ab0ea458830459965189d07f3543a4a19da1e6c184fa16045afe3f8c7aae60cbe89738c0860ba458834d56b0ab1dc3a49495730642c41abe129112659920cb1fd230719965f8afa5607228c4b8c91c648cab9551d21aca1aa619638c53d0b0862fe3f9431062fd1711f146344b349c252508a91666d90e0858331d25b85b9c62666d85e8a932c4644b9921165a87da46246a590714624c7d05b88b2623e92a0fa2aa4b93d12a154508b507248c49a2e1da4f84b9662fc8f))
(br 142
(k 9 21 0x2166592b2cc418531e60d6b98559292be2cc458f313f63c4f2fa2e64ac688659da256538799164f83ccb35bc142798b34bc42c27e5599625442cbb10b45c3cc531261966d8798ae354b78fe08342c4a9571aa22e7989eade5f8798bb4dc26a8b94f38c58cb78718ab20a4ed4f1523a4598549e62e69b9461762d6214a71122924a4a911717e57c628c91a29b85da9e17e6d89f94225c2521fca132c3a43cd0b30612e958832ac2845d9c60aa26e8294610a224b541c1492aeb98e34dc5a8cf87e58cc4827a962d63f9871a29184f88b1e6156688bb152254b787717e156598799aa1da9b85a8279aa9592304f25e2fc769c693829cfb0d12cc2a4a30ab41c3ed2b0a348c9b8519c614e2384b96e2529388714f1733ec9d9430c54ac49ce312b41cc487d8d612e438892ec5d88b0bb38ca7166112768f31a23ec2844b9b60e66584b8872d44d4858d528c29c1c4a111a3144909705a5489788b9765a4598cb0bb1dc468fb15c1466d89f9291c68583b9760e353c9713b3b429e719f657c1dcf32dc4a450ce30e332ca487d9661462384b9521469ba4e14e48c799470d65349f9071961aa598658ae49c1165387713f25c468c90a31cce30a79aaaf825d2f5154b13c4dc2854510a0e64b8c512932c4a8a70a21a43a8949260732dcb50498b71cca313725224c458b50ae36c5386912949c3b05714e45cc88932462d48702386b19652d2b2661dc6d91714e2f4688a30772b25a8892ac22c559672964dc4a4d132e4ccab88724e6a81e4a308934428cb50ea1765b8509924dc558ac94e0f216e6492a11a32c5d8a594e2545197a24e2ea9f9334ace31fc7d)
(k 8 24 0x34416a5989512e458798972168f93b29657cb59372729a8832ac1a26587227e42d170cb53cbe859a5e11f2ac6a8770c64dca98b316a4f827cb332442cbf0cb48c48ced1572723b46886b1421f422ccb1e650c979c60fa22c3d8a11622a45a868872324318719da3142a4bf0c514c1167187d26e918950799963a46485312a18c4f92e0ab38d1712350c7f11e26a4bc2ae71a961428596b2a64e4318771d220a9d8c79060667985e8c93165ac8293b4dca1845a461968f8719522163cc9f0b51c622cb328c38c918cb2561744489c891ad63cc1953523e2f43f82385d2464a91615229e459561ac22c9707728c17d2f032a464f8a183489738c558459663143ea2e26e4ac8f9434142a425ce30bf5146a90509f1ac628833b4bb))))))
(br 121
(br 87
(br 113
(k 8 23 0xa384293b1aa0eea596f26a30c4a88714b50c30d4709b4e42b29aa329782f5312a414e9791910e2a461a5626a1a45a84d8a312a6a89a8d530c4d48713f2ac3549a91a5e41a4fb15926630cc793b15932a4ec6592b156a39622963ecb79631231f6a193d32a4ec30d3315a2aa9aa3a2aa3ec508a30b15648e93507230c4693310e948a908b1aa51c618ab11a284439790fa26a988a93b52727a2a5272924a48e95b276464a194d21a5547d8951624ac30c558ed1272cca387236c4992e1165445889a9864f4c39572aa0dc3b8872e216a9493b25a434a691d2d689850d1d16217c2ed351da4a45496e1565ac4d48b11d61c22d3f2324e433a61b4623a6252d1235e41f5291434f41a42d4d5156508aaa662a507)
(br 106
(k 9 29 0x1550c30fa2325392a4cc1e46193b12e1d44996a51c9f8db17e17614e61a0e0f66b85a91945c5658d0d71b6348598ac9422a829c45ab26c4148b52f42ec939620aa5d45ea0a0db136aa90a2a28686193b534284ac8b53b43b4838bb2aa1a49c91a4f42262ec4b91945c4f4a71554cc2145aca3aaa2ac9d89f2fa9389389e90a768a685a2ea86836c8b9131da4f56f24e29ab588bb4a2a85393341425c5088b90724e3e91912a618428c30c3554768bf226ac83a88713e3b4498ab11621426d5508217a3e96aca86d53d45c9f8d734e126bab124ccca86ba0a1da9783496267450d710555f45d59914d2465c450d6927e35c5549eb4e1ccc92f22aaac897a7627e266bd92752429c3ea561552e6af92b20a8f84d8df91a254ac9492fc192978c31ae8683e86905327a64a6a12b2e64fcad91f0e635c5f86d2662ecc9545311170ed49cad9332266249192f0ee246252b58ed26c5f891a0e1421c83a92624e10a29c959072845887512a24d69083a864fca69490c368cc39131da20e4d8db17eac8564b31da56ca191317e35d5f1691ae9d8979074d4214979495451d)
(k 9 32 0x36c9727c2f86314228c1588b25a0ea278bf136114538bb15236c7d8870f652c3c94922e4f8450c62ec538751162a4968b119411a9396625a154ad14b6a405b1051945514222c895641528292f0ea3524692d22e2c4250d708736c6184696622c27e7d8bf2264ec9694927a3b48b832a6a5d849d596a44d5391b42265b9431d214927cb591710e3a48fa4e29c851592d43ec4d92f22e25a5b8bb1522145f8cb11747c32c56d1f0b555d130a4a3e27d3b11711d2a4474b713e2c4979b63989385509b1246188d1664ac7d0cb09a95927cdea4e32a9992f0cb45c5089a8da32a6188b9b60ea6b8a717e2b226c6b8caa4e4b4b31851ae4b489b5211627c1c8552d4414a90a10ea1943892316244c30c8914e1b42cca91262aead8aaa5e1274bc9693929a56c8998527a5ac619352ec30c7da661f624e59a7e36c2ccbf0fb16a414d75b426c6589e94210a4484d9b6286898a70db35c36cb70ed2de2dc9f8931b644c531052a45fa3a135324328b10ea4fc599a92c231a468b51863e8ae30e1f69388d13620c5f90725e25e8e83f1522c411a4294212e9982caf212e12e5b8ea1951da4f43f8bd1d44692b23a3ec5898610a474e916d23a3a46596a085654bc92d2b2a382dc6513f5d43ecdb08a2ec04d2d01530c2f4b51f445c27a9aa4e47c9689b1764fc5fa620458c35644fc4da629391d25e2fc62d19127585052ac4a81da9d8a1136978950ed47c959230fb1dc6d8c91861334ed470c924636cbe86532a22c4a9470b3142769514c42fa30ca89434755505a9da898418c32dc4ec4a9550c64744994707f30ca894e16a069152215474cc8988b0b73ec8291f042a666d8448bd2f225c5492917e2c4ca92616e414c935d0d)))
(br 107
(br 81
(k 6 15 0x4f8fb12f4349389d05b126948939420a93ecc92ba1124583e9aa1425a8a71310a122c2847d1263ec6183b93e48c7f09310530c154d51622a41f4b710d3246553307d36c5cd3147c354bf)
(br 75
(k 8 23 0x1291452c4348a12cc7d90d10e254548a716a30c254b128a2ae8283ba4e09347c8b1332fc3ec7491924e2a49a88b16a4f93a0692747d9054fc1a4a28db0fa328598950f22a44f8549261d43253d26e13a5f864a6a36c749494c44d4174db47412f3ec3a95f0be27c4a8498fa30c458a755c24c9484a9921a44487d0951d44a53752426649a3e2fc4153f0a12d47309f12f54c898999374fc4bd8f13336c4bc26cdb3ec8389aa3e21a1a54713f16f4dc6312649cbd10b05e8d24d4388650a69383fa664ec3246312717c8f8998f224e1ec770631668c8599b616647d2917e1864f84f91628e5a86d8b54fcd5)
(k 9 29 0xb729c4191f27e36c54c4e97d2922325e8d523e2546d93527c20c5389f2842f4658a717e4982849f22e524868cb1352a52904f96241c8b8b8a7e2146a82ab42144355290a15bc648154baada978284550ca2f46a8d21263e84296f16a8e8cb26c10a3d8fb2852716212cad8870d61420ba4f89526c5b45b16e22e6d9450a910a4e86506da92398bf0b71b641453a3e30c1aaa487daae4d48991f0ea2dc45d5b17e36c618ee0b48d2474898631062d48c8348f66a9350b63245b86b0a956c398db2f432449c4fcfb26241494a4630ca3935127226bd95b21622e6d91f0a921ca287d8732dc5fac61aa5444e9290e636c2be5fc7b0ee16c6d9662fd4b0d5252498aa90528e5c49a94d1262144391d2a224e648c30e62d45e9962624148ea1a09393e58d550d52922be8692765c55cbf06a97ab786555547c65864b522a62465883998649c859775b41d449c548c326a2dc5f8d224c65a522c22aa0e694aae1e4938c317e32d1d026d5726e56d9336e27c298b52de47c7d8a39962ae5f9490a94c53f4cc7f05e93e4a4178649aa24ea384fa7e2743a8770a906929c35895166278548a10d524e5e90d21617a4f9131964a4a28fe13e4384d89f14217cc307505e8d2434a28fe30c4b0c913e26e6191929a21c2f4cb47c25a32c9f0d23544a88517a4fd1d0c927e4a4829451274741fcfb06930c8596e07f28a8b8b723e27c26cfb36c196ab89f9661d46a8b72da2f45391f24c8b)))
(br 97
(br 79
(k 8 25 0x42c998cb15f31e9b8d632c5598728a42c4689597315a54d311f60ab1ac859291f66a456946097564989731f6ca839886a66b68ab8971564e49498722e64c7daee12e8993b47c1964dd1767c1cc5689d1122dca717309732c958ed10e0ac358a71464ec5589b1f623ec39374bc45ca19335ec354565291561ac5389d2d623e274cf88d2be4b47328a2dd0708913a26c9484b9da4588f92913c5141750506928a355351491454d4748bd25a1d28e883af64ecb78b70b7434950511421e4a70828ba4484493a3b4bb0bb0bb3543489a81a51f564ab0bd45c3553b0694a41fccb0bb2520ee558d52842ec20cab1073548b0ab27220a9494328a2d4518d53b41a49488911732c8c93a045a6e2845713a4ec7484f2565b82f4239da5541c85d2762dc2b8d512a1443c8a129d2717d03ed5945c6a90d2f4ab86913a2844582a90532c67d6b09d3b4c792d27628d4b)
(k 9 30 0x9513a28c4745d8a316a2c4348cb1560c65e8a28bd9aa3b86889e38c9709516a2b4559331463981363b85da6e4a4899731c62844ddaf13341c1fd6f19626a2ac949332628f8224bb17a1783487723e3ec5599917c3182755934432c8f9290c6345470ab3a41aa3b8ab13c3064cd2f1c69392e8b83c97621ca38830f23ecab92b2663b8b115a224254e32522ac4e8559a224e5985686d22e6587da764b4254124349aa2c48c83b1d241c5588914215cbd1190fe2f45bd331966749693b1cc49c949460d11123f89516b464565330971d4564948fb28c5082aa76176858558bb5b44ac4e5734c42244a8830893444e8b30775543ecb58ae1aa278790d14a52747ca713343432432441cbb47c9d93905d49c3189b1574dc3f8a31da4585d8730fe0fe3b81ac890b22d4c781f93a4ac41849c9caae3444b87320e4ac8b1530e64e4a292b22e20c4388d1dc22c6914214e464b321a8f84f2dc38c4e85715620ca19372562841661a24645e9354bc859472de17c6a46925c4bca11270ee31e8ea668b85090e27a458a32764b54b))
(br 77
(k 9 28 0x5eaf629c659331452a48595f12a2cd172a22665f8838999dac982f49716229c3b8932dc9682a45a85a96e9f96b1a23ec7692314e45845c4296e2546a84697e3ec5993e1175246584b8d52148386b05d4149189315713f45cb71b54b429cad0c9a5eb99764bd452149e97f1265d9550a65acae94312323a1fc558a94cc8592b0a94fc7189c94225e658af8ee22c7d87d0e326e48c4988505f32c9789513f2cc12ad497e2ba5b85f8cb4e455c9f09f2b23b42592317a25c6498f1422745f4d51c624c38cb71962fcbb1a52c6664c597d2464dc9c89f5cd1704aa3a3b52d4c427e2f43f93345c29d2f2464e425c8b51c2ec768fb1c651c5686899622e5986587736c318b50970bb2fcb10f62ac17e5d92617e4fc2ec45a2e5b82dc9ba2e41cc794719638c25cab21a354bd0be8bd26e8b88b9f65ac2ed7331e4a47688b9262ac6d83b9962d432d0727c23a9f8930f62348385d93e1a417c6495d2724349488d0fa2a8d528441c9fa5a89827d23066538b511a18c4b9964ac4bd170471b432cd112a1963b95f1170fe4e865a7e54c9b8d504f86b2dcbd0870a70ca45c4148b27c124970771aa9786aa5228a3a4cb1071aa4283b46a90a1125e8cb544344459374fc1b44a45728455c5e96e07e55c9d2ec08910a4f8cb2ec50811cbb21c3d89711a4fc0ca4296e1963f8be19645cb18538be4bc8584d28e1ac3b8588fe19683842aa635454c9f97a2789785a8fe55820c3d869152514368d112a2ae4e8570cb21c838ad16a3f88d16208525cab06482e97a25ca707d41c468b10be5d8a3a7e12e508539161425b9c616e1926a9930aa5ec279051162845a9669381c622c4187149cbd16218c3d9130be1344685b25a284598db16e2fca3)
(br 137
(k 9 27 0xee8b9763b45e4ad8971b53b53f07736c45cbd55c2fc2ecd12ae20c2ea42ad217eaa85f92a162c3a3e08f92e5f95a1514fc5e89f0ea61c4b8d52ac45c2f88f8d54fc5e97d1161ac9304c55745ce308f88fa2e5b8ab0aa3544a9420bf4dc4d53f1aa0b74dd574ec54c5d8949a296858ced28c3b56b02ec9f11a6889717e5ad0711f17e4dc4dca310a4ec5592d2de3548396a1172fc9da9617e1522fc428b11762f4d58ab09728a9fa2e2d42fc7f32c27c3452720e55c3454d0ba24ca58c4a7e26aac894a3a19626a45ad60ea5a84f94211f2ec5993b1262acd513b14547cab91d2aa32cbf08b2c4648ae8b71a44dc2fc5bc8e96115632d730ab4dd3f11f1a29389b9765f491859a96768a18aca7e6a4ca9630d52cc654d494547c25d372d610b55d1d13f63c47d730ab286a589f9d214b27e4fa4e0ab2dc6584ba3e50a2e27e2ec2dced4b42dc15a59a3e5190e1574dc27e51454c2851d4dcb58b52165b8b110e2ae4e8ab9663546d8fe0fe4982dcbd16a11c2d98f1661cc6d8329765146a95652c2ec731b69f90b1aa10c2b8630b60ec5889d0b72843d85e95616e418689192cca5a2e0ababe42c55d3f2dc1ed1729612e558be12e2cd6f0db12e57c0be4b88d45c4a4b50e620e5d98f32c2ecae86890e9693b01d25457b0ee45c5a86b2d617d7313f66c49cb12b62cc9d8db0948e93124e4a2aba11cbc85f2ec398468bd3448596e35465a3e05e91a4743196e16e5887b1aa518fa49c7494326e45c50863126176cb8832c2474278bd2dc24e5b9661669f96f09736c9693b0932b64b49db1e0ee5183f09b9764f83999652cfb)
(k 9 34 0x3f94e2ec3c87112a2b44489d2fa51c1c92326a32c9f8538d2196468a90cb2c405d29ccb0d20b132d1726e35420a5389d0e22cc2f89511a2c4aa93537e5f41748b22e5d86a96a4f85d84e99664829c9f0d22743a85315a2a4468b10fa4bc9f84f16a32427c8b4ec2246a93b2162ac468a925e2b49f85393e5082145896d27e5d5430ea2d49e937192234388a11122746a8659561f44f4972762c68f8a93b413a538bb1162d49b87d11f2a44a84596614e508850963581664594e95815906054976538c91dc1fc7689d24620c5486b29622c9593b1962343b8b107f142559c62561668f8e328c414948cb123274a591f12e0e42583595a1f44188291f2ac3a8e313f25e648539622ba508a316a8382242aca90ab4e51f12a28c47c9716a23e4e8599420ca9d92311f20c7196e06aa4e538b712f38c868ab0978b310638c971961c65ba2e0b71ac538e60a705aa4e5b95655c2a8548498b793f55cb715c868599aa0bb4dc7d90729229c730b763c4fc5b8fb36c2f44489338c57c2c4a732c21432c8d07512e5e87315124c58a5e3f853a7627a55c448a90508cb1fc4492326e2145489749c2cc5596b31e2a4ac8894fc2d8525171965d8830bb1cc32cdb2560a749c658db38c25cd11171163b8a31231c61dc3996e2fe38c9792614e9d92d0689762a422cb11172ac2aca71aa21452453aa21d432ca10d125e7184fcbb25e9683f9172dc4b4a30cb2d50705da6a0ab3b56d2162aaa892d0e929c5b8e326e27e9d85b96a5f90e8e81fc8696e38d31))))))
(br 113
(br 131
(k 9 32 0x1161928e9371061ac4e8d515214e858ae97919655a4e5ac871622462de3552f0aeace648572f655cb197651c19242cbd1562545a9462161fc9710b2463985192610e0a190e42ca31962aca394925ea796b36c23a9794b1622d4a99471162ac518db12e3b9330bd45c1592a651c9b0ea2ac09e5e8b12d64bc498ab29d1d4fc49c6d8cb21652c29cab0ca5b4aba8a0a70ab22cbca4e2343585e99618c3b85b1262c448cbb14b36c2a849c8590e29cab92e2d4649330e645c25d3f0fc24e43824e3f88e94620d4f02aa4e688c4ad64f413d3f2722a4bd1271aca3885aba1065a8939360fe1f8968e62e68b88e92e12e4988ea8a4ccb710b1aa2f85d89724622c8f08b9351622844997329654c859472d617c3990e32c21ca31351266483f97325c21c53c9736c36c5d95913532c5ea7e0fe2ec328a326603f8fa5d96b16a63c4983f95228c9e97a17c4d96e29e42cb588b26696a26156654458a713944c2353512f5ac9b95328e1cc8589bb0645c4dc45ac661c2465daf60bb48d570ea11e9982d96e27a49ca192e1762f92930c0d61766189b2725e861ad6186289a930a2145a891b2a29e48c4d9620fa3488ea7a29626d4727e0a711d2541a48d10a2c45aa461948b04b9862d49aa520bd474a89470e625c9c93f10a4cc9e8b51365b8a592629e112a59792d22148c8972a24e46598f0ca5249e9562b25eca88a187f0d225ca38b732a8e91913617626d2914722c49c474b721c1365e95610e60c558bd18d32aacafa2aac289785e98f475750ab0932f44aa6a12730d571952521265ea7a6a8618538ab11e5444d86348c47493123214c288e94b5ad6d04a4bd16217aa49694748ca5a2a4af)
(br 139
(k 9 28 0x850c642c1f8ed2de4587b1564d80d22b9365d8979421362a82ec91b565cd2f31e51c9e95d2165bcc997f2b2514abb1616cb588321c1fc5253f26e53c3e88517c2f442d1d1cc0f6938d58bb4bca191921617cc311d24e9d83d8c30558fe978b127699861893916658931730fb49c324324cb14536c588b51f617c598a755c0fcd503f992a18658931cc2a400d430ea2ac53c7b19642c769351269881f8cb065a869f86597624c399334746144a945162354538b323250c5d9274ec49cc325c05093642c589270b2ab91914e4b8d116a2cc3a8ab12a2ae3b93b06a83b992284a484b49c36d0b09b53459d192464e4a19290e64bc5a9861b63248c883246144998bb0c62144688c9562d45899624c48c871272f48f0bb07b12344c8e93708e4383f89617a558219660fa318831131dc2f53f1574cc1fc2ecba89516642c3b90e18ca2a5e29e1f82ec4397a2d8509134c42665090b23a1145a8d11662c40fe898bb2f42f4a70bd5bc2852f13a3983f80cd132ec4b947262478898be35e5cc9182ad3323c4a88e89e262a285f0bb49c4752f26c55c4bcbb12e6189883ea7e58cab9450bb23ca192f24e30d3b14f0898fe9f9265b84a44795b55c4e53b1aa4bc2d96b0e64dc55cac9355542ed1d15761c4ed7b2624fc9985acab8ad44c8c90b1566588c88724cbf)
(br 95
(k 6 19 0x13f29e13f2346a8baa6a1569c87b10e54c94a262460ee55a4e15e4fd6b1954bc5ac9794e32c3b97528e24c9693b14e4bc6aa465ac9993127e6489393f0954bc49cd547455c4392714e5b88988b4ac3b50b)
(br 133
(k 6 20 0x17f1461fc9b16e28a978a10a7292539534a4318d110617c2dc8507f32cb799d21c1fd1309b16e4b85b91e17a2cc5a92b12a284b788b30c4753b49c3992d)
(br 75
(k 5 14 0x76a524d5372ea50ced1b64fcb487b10e53d1d292276a38c912632ca68d5)
(br 69
(k 6 24 0x18613621c3b89e2844283497a2b44d8a90b129c4691d10e2620b8950874d418c2b1571da1f8318a61da6595e1960ea43992918588c3142234428410d217c3f87d0ba514439353265cca98c923a5fcab09b3ec4747b)
(br 163
(k 6 21 0x2ac5ba4e35449cab2ce086ad84b27632c9f8db0b62fa21a97a964e5230b727a9b83b5232a447489a5629696893a6a57945)
(k 9 34 0x16a7695129a254558932bca785d27e54c648438ab11e6549f9291521ec21410e538ab49c5a8d50c313c1f9291da9384695915c2d8b30c62969f97715a15149ca710a1e44391e08910e2794212f30c9512712f30d6f15720c14ea592617a262978479564fc498872869c85592b1869b8a92bc4fc29c1aa3182a83f0e22243f97a12c468ad49caf10616c4bd371264b416d570f621c1a4c912f30c9b0630872545e9192722a47348c30c3544749d8cb10e4b4ab8571624c4af04a8a732a5c43d89b4bc3f88f09e54c1e92d13a6184bcaf2ac3555d05892a7d85388ea5e7689a8d52764fcc90ab8565514bca9a4e4ed4f48c959850c3514bb1232ae5d49a8cb44c2bc4988529e2ac8984492f3064f4b595329a23c2bc4f0b621c8c97a5749c9570d54d43244795516a344498852724f4a68691364c42251d22653c0d2ab9190f230c534953541e50d0ab09b1262f45595e226a988e8871334dcae857a9e44c4bc938a107e6183c8c91621a44396b2ba12a7d8c6274bb04d88d126464d53457311d4b5230ab98653c2bc48d3723a6a96330a4cc6485f25e5153b0b59232a64acbd1f65143c92f18611d2f43d89314e4ac7d8c325e3f85b1929488e81fd1d09e2325793b48c48d390af4a453c5b4fc1574bc3f93f2ba4b5231864344189d1cc1fc438c32cc2665d95210a2f449d132561fc6a8b526a4fc418b33b4b70a58a5a661945488f26250c9ba5e58ca9857a524fc5549c86534a2a46a9352f212f29a26c94aaea78ed15a5742ec9ba665ec15d4b1374fc4e82bd2f03aa5e3b92930d2311d1764398503f8774bd2b06a93515a4b4ae963296275374eca28ae85d9aa4e46189d266899b62aa1da15e6d96e1f65586529a1b63b96b12a3549a82faa623a4387d85ea6e3f87694e2ae4983b49b10e6484189312a3246d93510e9d82bd2f23ca3))))))))
(br 140
(k 0 0 0x0)
(br 125
(br 107
(k 9 27 0x4bcbd08e9291525e8690be1fc162869292762150524c2f5270bd12454c24e42d2f2861d4ab8b5174c310523c4ed3f09497a1d43d89f2723149388b15215e58a2e0ea2d46515517a9b84fd0527455c49d492524fc9990b1261622f44f8e617a5d88598a1554742258911e4a89393f2ae474790829624dcd489d3125f4ca9292c2bc8850c322e4dd391552a52309cafaa28bb50cbb93128a1dc97834a762c44985b29a2522264f89491e4349892f1265789490d28c2c824d051623c845d2948c25257af213b414a98a321a1f5391374b423a448b10fe2ec3e94513a54c34aae21a2e65d98610a5c4a908517621a8e92d42c2d485a665b89683b98a2f44593d0c528c5bcaf0c5474a589b0948a1a5e2a9570755244a53712957ca8823c4f2dc1d579075315550628b71d5851290973142787f06d23c9b88b15e5845b8f218a1741d84907515ca112d0aa8685552927645c5b8591124e83a89e94d5a4448ca2aa9c88e95221a6245088eaa625c3288f13a4284dd952a253c2bd4b3122844fda92da1124ec9b90a0f24a57913a4c4a6834a728284149f8ba2745ba8a6d89488b0cb12f196869290954eca30cb29c2fa588d2116a289311d2ae48c9d9530324dc2d92f08b13ca694221a254bd04f16149cab92f1269f8af89392a9989784aa0a274b68690fa1543d0418ee1466d88b2761b69b89317a4a47504596e26e5091d25e428d488525228c8e85192a4bca9091b1e20a5bc4c47526e1f48f09f20abe83685543450c474caa4e28529152578a199d2e655c4988eaa644c998b8a161264cd7717320a948c31930ea254b18632161ec6195d13e2ea99a46112214829512621d48594512a9784d88513e4145094511625465875186a68548abaa226ca31ccc9)
(br 97
(k 9 29 0x15f11d4144ecac855464a0a4dc4c48f1371d4554ac9374a44dd2d16f16e9d82dc7f2d52f1232acaf0af58c11e2bcba92f2dc9694d27a0fe8e88291a20ab692b0db50c4d90b03d25e25c9c94d5542bcb508f52c23d5313a16e53aae25e2bca588d13655c398ab11e0734dc4e90d2ce64cae89717644cb191d544b690b28c0c916e9483d33a4e4c7957554ba84a8478b78b74a4c7957136aa8afa3a9183faba25e4b90d0bd05e92a868c791e27cc189729c23ced0af4ec574979392ec2550b04794e08d584988978c952c4ed4314e5783d1435742bc23cbd5d443539053ade6585b86591e5744b8fe0ee345570a895e56c989572965742d05d95e27c27cbd0bd34423ccb07f5cc2f50d16f30614cb089b50c574140975650527a5581d49d895146538bb08f2849d08684797a27c4a84a92e5783b8ba42c4e96a9385b85da1a4dc9d92d2ae0b72ec8f2c652c1544e8ad33a44cad9632962349589526e55ccd97129a54c498fe0ba5a8db0e6a284ecdb14524c8589d0af32413ea88af1b6574a996e16e768a593b67c16eaba6e12a2ae8594e12f5bcae9933122ed291892be2ed3903b9594144f8ab252938939d22524bc5e96a8f8ab89387f25e1ccb98c941425c9527a4a49b83a97d5549c825c9f50c25c8e8932dc0d23f8b70754a43994e2168f95f0ab8ee2dc29c23cb747c948689831626648e9292924984b8892f4bb09d882a5e49ca292e1365e8c923a09752c9e94d2e6654b1939356948a4abe47c50d371545643c92916257c918b727247cb505844d28617c9d89b96e478aa8e667c748ac96a17aa684dd39023d751d4ca89f2c241439ade24c2dcbb1712d4a5abe0552249e8d115a948a482ba522d51d04691e3a4498b1254ca9132c629c919571d25d46483508a1049b8bd29232a828d15545083e8da4ec4dc951611a49888295a1a22dca68ad2ea8e8920fe234ab2bd17)
(br 109
(k 9 37 0x50d552ba564b729e4e4c49730fe52495ade5b4a891332661c8594d2a616eaf8a695529216ea193127245caf89d2a64dc4794f4bc26e434af0af214ae99330e32c8b95322622c5489313a22845c9787f1525b485ade3284cc9195e194979495ecd289b8589554c48990b05b8ea5a4db9831528e82baa609b25c5193a12f2dd0d1132a6274548a321632aae2de1572bc55d312ee17c349530e69ba0a0ae96e9b855ae6246c794925a1cc6589b86b0feab8a794642d6302862ba2e1ccb19892a26a49896d2be1948695ea583491d4ec4745ec8e8b745c2148b0af41455c2dd1725c958a92a242c58d4b1174ec2bca32dac288280ea47a2e22ea68ed152194829512da22e559292765792d4fc45ca593f19617c9689d2761cc5198a0a195733a23c9727e4c4d593b20a4e517192a285792f12f10a25c398cb29257d6f1262faa5897a6242c2dc7f1164ec50d051464fc6294527c22611e8292f16e27d6f0af25e9b90b05b95e9484296d4ec4e8c52a65151f)
(k 9 26 0x49d1d10523a8292f08545c9d8b327e5349e8ab1a229c49d231524b5291615f420a474539da344c287743445c9490d3240fa648855545a95e23aa2889a160fa4e8648829564c4aa8a70fa154194b116a5148586312627c8f0a711d2ae1949b86291d26e41423c8512a3449482b92618c9b2dc11a8b89352465c9386506545c4793727c25e1369396e2f89395623a4bd2d09732c0ab49c544aca0a6141b89708d13e8b8a73b4ab82a50503ca0a8e8aba2e2249e88b8d21da3e96e08524615255a0a0d48688d0fa6489e845c57474998a7a1a4982348513e29c4186b1663445490d1121c41a46d0fa12462aaa2aa31a46832a2e2ac3e9620851628292a18a9695e09b27e55caaa920774bc2983f11e55caf22632c968e619245c9695520a22642c9baae2269c92f14e8f97612a106428858931b42245d11d1c44a4630575b418c414af1a42144784295e4354f12712a3b49190b0da0b42485b8952bc86a2608526ca706907724c2e8ed09618c2790b0923e88e88b95e23c575130c63984a90547c558b6894aba42c7690d1065241a53127a47c9694d2263a4a79a50fa328cb0aa1d425cb51135d4bd))))
(br 81
(k 6 26 0x4ed0758c558b32464dc9594b1764c49991311d254938ed3a43289a9963445a87512741436d2f0bd21a1745887b0ea4dc5b94e2fc578d5)
(br 118
(k 9 33 0x13e9f8832861f43186d0972cc9d8d121a58c5144d9764742cc2f95717a998b11574ec4985b09b13c96a2612e8e89993e20c2dc9ba3e23a43844d172ae13b45c2cd730d64b48f8bd2dd3f0469330fe2e69aa26414b596332c1fc9fa964e405f15c6593b11e63c12c851332265b89eabe8b84d45747c5b44d88f32a5489da0a26a9c86258523ad4845d6f097694a889b11335454905272ba842a1a57855c9f8abaea23e7484d8974dc45cb11572d24f54d16f35445d630afa7e22e5bb268988990622eae939089a2e4746589b13e3148296d2620f4c995d27251441ad623aa591615a1f46545495e524ac858a7621a8e8abade0f49c89ba6213945c8294510e5bca789f26cae8b4a96a1808f1a4a690a8988ba6a5b4a291d2e62b4358c50589450f6624428d51d2535130963e88e90626e8289f2ec13f2eca6947136354b198728a1fcb754c57c5853f2964c48f89f25a16e5da166d84d89d85789f8fe3145b96b23e0f66a8afa660f49a89d858a2e10ac48b5af24b45151d25223a45c8f99b4dc73055c3d93123e1244491a5789e2ae4dc9a94725a47cb6aba18a2aea2952898579d24e42bd4b13326e2bc9c95129252c6290525a4d86a93523a0af44d172723a44ed6b2924b4b99052ec26a9f8d554c4fd0b36cbf0968358bf26651d3729a3a4cca261fc8294319652c4593123e958ba8548ba97e899052a23142868b8c52a25745511726ca58b9a66262a789f21627ea9889ada1b68e87d48c45c2d4a29132fc55a4e2462cc4d94e13f11d2bd4b11e27cad9332a651c5392712748c5248709b2dc8f92d0db4ec95a5e1b62ec8692f0971d48284f94e58c948ab11f35426e6da6652c9c8732462d4c3)
(k 9 33 0x11710b13117aa587b0a497325a24ca3a52a18b4a9e2a45250d0c921a8f84293a26645ccb25e6b86ba3a4dc14221abe94523a29e948691294d4c3a165cc2f49a9552a6314a289d061a8a554c952c4393713547c4cd6b2869382be6ba4e55c8f96b28653c498b3152314439374ec45c4cc18c25c9342c5a97d23e2a453d3507b32cd710b21c29c4e87f1664f9372763985e9350c33250725622e10e30c24c6193e1866489a96622e5a89d35d1313317d0d285816d5b1cc4d96e117216254c911751c628b52f25ac14e658fe0ae9985996e41c95a7e216658ad1362a44297512a14735d0d1955544988713a2dc9894d1fc49d1d2de4bc9b85b14f4cc13a3fa7e32a39899a0e3152305fca29ae246a793f2be8595511e1ae4289d0bd1949b91f18a27c6497617632c10a59a2e4bc4392b1865788e8b4a665589a8c523410a6486518a4ac538b51762acbf035d4b514c296328e4cc25d7511a4fc1142a6a7a6a15e08a5d88f16e51caba3e32a4c4a39872f22b4a28af19447d6b1374cc5546490a8989ba5609aa166ba4608b35cbf1354bc684228dea521542ec692ea23c4e83e8ca6144d96304504515a348655142a64fd2921426a61992306a5a0e13b13344d950a595e4cc9f9554dca781122a9422b4549611292151d11d0852bc4d9566a42ad3113b2751711713f23e2fc1dcb72345d8a9314db)))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000100085008000000000000000000000001, 0x10d5048000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000000100004000000000000000000000000001, 0x412dd249000000000000000000000000000) := closedAll.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, true), (115, true), (99, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, false), (123, false), (117, false), (129, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1.result
