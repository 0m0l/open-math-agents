import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 3 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1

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
    ClosedState 0 238 (0x200000000000000000000000041000405000000000000000000000000001, 0x1d5048000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001000405000000000000000000000000001, 0x405d5048000040000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001000404000000000000000000000000001, 0x1d5049001040000000000000000000000) :=
  ⟨(br 119
(br 105
(k 9 29 0x630c12524f8bd28215c17f45cad9824390322633c9718e2d43f8bf1661f4479130d626c208790612545845f91a0ae4386b88d28c584574ad33c2ec45c8d04391a1743e85925a60942356182af9034c42f451b3a1613425f48c94b5043052d5d46742d63392b584994bc17a6b89794e15c4b8452f221c2b4712ea54c6384aa2e2649309f13721cab0a12828e889823d292d2978ab0d7156a089523212a9b85e8c14c41c49315f5e42348723a264aaa361712649687d0f650c4994125e2346083888a2b4478ab18e10e05759d2928228c6397d15647c478510f25e85e9611245545f0cf0ad27c438ab08d3041e4bd07416a2ec3dac20f65e94723a5046088d0fa47c264712044a4aa8c125a2da408b226e304478ab2c2575314442aa5f84698e2ec4a8b3966065524aa9452b428440911074176508be1561f4491455f4266b890d0b245c8c9492d41e42b8510c698845c9f2664b45d8b314e2d4348ab25e2844487d304e9)
(br 129
(k 8 23 0x85a66216a489317e50cca89914e5dcae8ab17144452c42ca309339c42ce91372ac89859d112fc50a622162369b8ab2ba5255f11121c50474885a62a28b88a1aaaac8b09071d250c9b89910e26663a8e2222929999e22250c3a9932d62845e8a72e6514ac93114551c8994b14933d2b14119e8f8ba9112668e83a8bd07b3422b8a110223415ccf0a157415d41141136234a58c114229cca8a30a133d0710721c6842baa0a0e5681f45394341d470b095314253cbb21aac8a3aea2fe5f4ba95912a24d330b198d6445fca0ac247c8697957c5152b23a2652f)
(br 133
(k 8 23 0x1668d8e714f4cc7488d0b34dcc10bd25a888608b32dd712861464cc569191021fc4c51b58c21c21c8997a56496a7e2c20e6a987f23657c43afe17a2ccb90ab51c2cd551674742265ea5613e12a5988128e4ac51ca34bc24c2e4b70ce12f24d3f28635211c338b70fa5185195664cbf0244bd1cc2225e8439664b8498f211a5088d96e17a3f9ae18246c2553705b50c9f85ba562569784aab22b25584d97e25e4c4a1933156a382288117e8e84a859a5e6b98e15a28c5088f28e45c8d828d1b59c95888ab215628c4889b0e646cc11310ce8989b88997a5b84084097217aa285998e45c504ad0bd2dc23d1b0b34dd2f05113e0932e4738812a61cca393f18c4c4ab26e1ecc18b73a4bb)
(br 137
(k 8 22 0x1571ae2444a8b0a3651c5088d95a0b0a62a08812ba4b473b3628e46860b121614b5591322665aca98bb41c51c35d6133c464e90b74ac4382cc569470b64b4b3a824c51f0cf20e174969312b21c4508991d2938a391b14154d4310728e1562f4bb0e72c22acc118f55c51c87157236598b795f28e674d70a116441c2c846a821742f4c12b451c49a869485688717246c25c519ae2344cc8d99e50c35cb515b2fc25cb71574ac19c5ba8e17e4ad3f0a397e2f46ba4e3422e4284cf282644ae8ad0951ec0ea508b256433d310cf2cc2b4504490ba5e8d497e25a608b72ed2f)
(k 9 37 0x285070ad94f2048695d4bc3c8a7b02254bb12221a7497123244458c5193312b4fc4787b4c4146949451824c47489513e4184cd294dc4fd5729216ea59613125ac5b8e931623c18299a5e5cc488839462ac4acc722229cbb30e5bc20d772ae1fcad8b1aa652d470b0a5e2dc3d88329612e4bce935c2c2644349292562552f12f31cb7897a7e14430891232554c09712ae44414297a625249307f47c5c4228b916a47c8389118e12b2d45c9022642ca3a13341c988951332e6978999d2106dd87f14f25c2ed87086a5eb1899a921768e8a3a225e44cd370e9222256979bb2f239cc19372ea59cbd90754cb79572964d8c78ceac6304aa95316e4c49ba8209497f584969592822b45151f1414648ea5e59805b19c6ba6620cb998727e1ae15c418a711eaf8ae96e16e639791412ccbb0bf56c9b94b23e1fca9a8612a41cac8c12e24c4a492b2225d44acbf0973a4b794b0be55c25cab0fe8b81424a97626c5b8a31d25785052f25a574aa899ab21e44ace93124c4ab8aca22266304558af17a5f94b132938870988c13a42085d16e2f43592b18e2b45d8b08bd26217a4da5e1d2aa84c45ea2220cce92713241c8f98d32a5b49994328c4dc93b0a1422d4c089915a1651d12f14547487232097ac25e87d11a1c4d68b0942554b699902eac25548127e182a28a992b5c42f5310ad17a1e4590a32ad2916d2c225ea58e91325550d13117a4a8678584751115f4248a59ae5e89523a5546384652f2ec614a59722c621ca796f28620c5f45ba966093750447c9795b26e2ac5054b21a50c8c8b8a5645c508995d51b)))))
(br 129
(br 105
(k 7 22 0x29c2b4b318626c27ccb1611d44c4830cb2ec8984fa5623eac8a1a824343a4608cb1662641cc9f0fa20c1cd1f17626c6197e166b584184693e478988a5a6e8888fa3628259c4394722220c2f49922e524cf12323e4c49d9672165aca195328e46c3d89310eaa981524918cf23e0e93049db266243d88f0a746cb59432b22368889b9615a425c56a82099102505710815854508d434504bd1454bc2ac2fc2089b2b53131c4bd1d)
(k 9 30 0x31c9f1d2a384fa226248d861a3e136438418fe1ec18e4448d2ac499171113ac31c8397d2a646c8b94510e8e883a7e2cc5dc8b97e13e53cbf93f3222fc3f9172226248e9ce142918cf1450e73224d8b0b121145a4592b22545e8c12229793b13725ea0848d572225147491b26cc710644c30d07126176738b51073ac9f84f8a08be3243a90d0b0a0e5b4ac8c913239c7490d234bc92b4bc8b841a3e1722ec63a7622e5646489915a508958998a3a5654cc713347c6452f2f2518739132ac3165696d2c248c4c8832566782ed3713647cb18e719e17e8388f14645ca09795245248f9332e22922e52b25e20ec291b2f28e831d2f083a3644ce71d627c95873a7e25ebe8b3a4645c324a10b0a5e6249585095a20c8897933c31d1d10523a48d490c347c7f57c12b31c5394b2262fc618165112e45a8a112f3244bd1f0e725e7583a966b68cf4c431c30ca0a0e6589594f2fe57c8e8b509790723a4ad9326252c9f12f2fc5390527e1060e2659891264bcac91d45c32c7f0c728a5fc8d94923a4ac9f85fa2eb3845d2f2cc4bc584873ac18eb3ad628e4ddbf043a5e26e4f8cb1324148b8bd0c9902c0a3e0b3a626389354c4c48e91b13145c5f90d28a4dc23c8716a2cd3b08699629c83942a182826396310e46c4088f246978ba92b28a25c27ccb2d223c445330cb46c2b8639322d4508639662ad3712328a46ca491723a24d5f15b29232cc313128ca59590c322e9f85a85089932ce913713732c438c30f228ca59591d253c9f92f55c4dc8d9052ae4ac8898f2b252c4c52f27e3a4a7a8e18e30426d1b312156ba96b2ae20c48cbf11b5148e9590e917e31c4da92738978979314dc2cd173ad0b))
(br 117
(k 9 30 0x2c9293322ba97894a0e4c4b88c90b75146588915d2644889527c3291b2764dc13e5085b9922e45a8ab09534c9890b26e46c27ccb45c4689f146b087935a254438ab161594ba8911174b44c894b3a30c8e9691922bac088dae25e48c902097a564f89b08f1928388114e39c8c91354c41ca1a922aa142b099d06322e4ec55957204204992e246c288610b54c4284911892e50d02547345ca390707221c9d8992aa23cc491d2e25246582aa5ca625e48588713241c8ea221ce8d898a6e196308988ca2ac4895a50454c252958954bc7391f1890959326993112655c8691f12223d17096a5e22e5ba161a64384f8ab30644c7390b2fc50c6ba9259815d28c5aa8e4ad07126244a78888911324f85aa6e44c4acb317609f41cd707317e28c3f95a1ae4b86193129c57883aa62ac20e4d9ce1ce4ed0d0e72ce1ec86a362861ae9794942c1fca49310f64bc59a2e12f132568558d74448d8af292434519a62c2061584972d23243a96525a21c248511365d4a29592ba1a45a8ad0610f24c8308ad5044ac8921a5b8a194511b4c4a490747cbd)
(br 115
(k 8 20 0x4cc5d9d21332ed1115e17e3a45793b2544452311749c4c4a325e2468688693621a8c91f11141c2626495d2964cca08bf20e305130e916655c888c120e46426c839926186490d27e30c5d90b2dc11a9d94722e2b48593f23a3045b9192525051b2fa3f8b72ca224ce88da1625e4d889b121245c4a0a3210b4c55d2b21822dc8db222328688995921a575750a32644dd491412765d44c8891762824d87f352644524c141cbd09b93623c498ab12345c15a464b317e5650b18626e8d85191b1d22645e8ad29e2fc4f8b716648d1f10b246a488d931434c7)
(br 131
(k 8 25 0x5553317e4ec18eb0a1a08e57d5310d16431ca1aba21a4f867a9213733c8d94913e2c2969554ac2dd3f0c75d41020ca638ad2ece905e98eac85d89f1e44382050d18e2fc5089f10e6b89d9112924fcaf95325651c46c9314227c4c92a175430f61e45f89710e4cc31c31c6328c4bca70c726cbe84889b97a678b51432ea4b5191831d28d83055f17221c9f85d9d218e868bf16a4ac8ca76182234c90a48c949c469192544349787493e644609591925082247498e5b98610ea584ad2f29628c8d85912949c4a93b232524464cf10e65831d332b232c5e85ba5657c3f9531d22be4a94b0bb46d1709125654c2285909499e3f96d14146423d3f0a217a6194311a26c0fe5e89b204388c114232d13)
(k 9 38 0xbd25c9b99e50c50cb70bd2b43a9272b24b44a8ba9375044185faaa1364ad470ad5c44bca391b47c4383095e1761720814acd327c5e88914344c4b88990e2622e44891321a3d89791147cab82ec89926af8cf0e92ac34c8f0ab30c45c4f8c732c2cca303d8c7256a1a3622e0bf25e8b94918e3a48f8a318698a4e2561968b9713240e64f8ab11723c5990d0fa46c448a32dc0b74bcba8ab2ae5e91b5040752b4988b745c228b323e4fc4c4c91465d432d490813a453c9528433227cbea6248cb288ba8a11415a48cb087b11e62c41a2e27cbaaba1992b51b0a224445c811a12845b8a31863248e95528252446d0d2344d9ae15d35c2c22b45195319e46cbd1965d54112a4b495a321d24c996114978590cb2845acad09f2244a8659262345184f9022d65e811a97a5618e2cc9713e57c9d8d62ac25c638c618ec08658f22a628c6391e11e16e2fe639964384f8cb13721d270b758c18e6588d16a23c32c9555432c26e4393e57d1d11732453d470b70d2166254c74fc45ca785b9964188b8cb12a2ac408c72ec1f42649f0f22543f8959462dc5a8ad1920fa5e85ea622ac8c97e1461645586392a4889b8b71822845a88f1564d86592f2822444394717a514ca85b9823a42c96911a49c409432a618d131721963245e94930c13e568b72ce256508c90b71564cca497a49c4dc5aa22166328a492f16e4cc5d9721272848109f16e50c998ae8c6478b0824cd34c4684a12862625e8910598ce5d98714949c34c81074a92514c49751fc49d1d25a8b85f89f17626c3e8912ae15a4a85690e266574c19755c48b8811751ec2b4c912630c2b4b91660fe65949156414c71171d21d2b89552824651b35d0b)))))),
(br 82
(br 136
(br 186
(k 8 24 0x23a7788199328e898af26e3528d890a3a779332a217a75a7a5c43bd5508e9de468779472e65548b91f2462dc8d96131c2dc8e98632c20cb28418ab1864dc5b8a711d40c7308345c6589791f3acd30c71673bc750e71668586793718e4f88f8a30cb1666394b26655ca392317246c4bc599d610b3bd370b31a68b8468d329c2e4659d230c156778d30d345c75a261de32d0311317a30c5590318e2e46599e9585c91b12a24c5e8ab0ae9de598d30f623ca388d9ce1de4f8c31964cc11e1ecc71ce4dc4f8cb14e265030e7216918739d60d6186aa8cb19e8988189f0ce7482e4cf20c9b15119e25c2c93b29619e74891847a06af87b16e16e758679ce45c116679de1de57845d3732d07)
(br 194
(k 9 30 0x204288750c22644787d15a2e4949692c25c41374752711b474939371debc9893224a467ac617251894ab22f466495026ebda7a49d79484245331290b93a4ac89153429a1e9555c44cc9080f54d3bc75913122194bc92b584474acad2d28c0a820ea156408650fa2643c8a314e1a529ebf99e1070f4cb03d1965781d43c96109ad296e2c20f4bd12aa885c81a08120e4dc65840a9a1d22049b991256b39590f43c83c9461d450d210605412d21e9791726951d1210cf5646563427a27a779032425343d17a624638bc8c6ab228c569692aa8e86522e6981296713656cb89893825e4329912264acb487788118eaa93f2826f5d50678e719646c999d244c2e53d0ca7544589522eb284ac9eade27ad28a307322e3bc4793f15e898b78a341c58c1ed1319621c9190f1463ac9f90b1a60ef44d2b14d2f2504b893d484bb0585a51cca08ca382938698ab89e99e898eb1ce48c27aa1a1e2464fd2110f1de8587795549c58485a82c4a5a25634ca689090b0b224c9388f14634c5982c98e25632877a7e2b86999612b684a9a063ac42c639031d6738c592145c4ac990cf21e91850c22ec598e242558b90acad13f1132569da5222e09543c5713633ca08759ce3bc4c88baca11e2645d95564462d7919625681a7a3422648796313e62c4889529e1fc4ace915a5e51f0ad0d32dc0f2779723ac73896a2e17690895a4617a34d270d347c2b4cb0b921640c8b9812d2254ac9791de27a022909592465559131c3ac34d0f4a55f0818ef156594cf1d648ca184baa6172738bca3e1641ce5d96e1ce8588f91716e5e44ad610bd49c4f52934c3accb20c33c1ec8b8cf16e5d88f0c740c4a4cb0c743c54c3bcbb3a43ace714348c49d1f41d5d)
(br 178
(k 7 23 0x358873ac918991462bc478e90eb50c938478cb41c61841c7f13229c5b8d32f253c4793f196678ab23611e45c9392a21eb888b9ce22e9890b0359790c1986a195512a1fc47a0e2568b8ab23634c988619ce1368597131c3ac8388110b4fd1308328619e6592b07926c30d070fa13a5384087d13a5c8b893d17231c25067a6217218e4da5e2aca988b0c742c53d4d11349c21d232a2ae8204bb0f623c4acc313241c6591b25503)
(br 202
(k 9 25 0x3bd612f25ec949991815345ba7a27c27a4aa62564919692e212b41c254639de1de8d90b166236818eb5542b4cc90775453495b1a1a51d20f2c696105541d4d3824bcc493f2565c4ac97a0bd4f591095902545bd0a6b1a6f49581a0b317a69c5ba7a6443c8e914644c5d9630554acb895924627c069d531a9086189b27439c9192b22e2bc4ecef21644c418a19d634c31c9d17933c5e851a6227a59877895a625584188b0591a45584d8c25b85ed3d31a42c8b9912561deaa97226449c8990b20e1de399172e247a5a2ae50cb78990cf1290f6188a191e27415cb920621e61861a1613d2dceb1b5216438618599727384c93b29a50cc70d097239cda99d3120832ac5c9d22544387398e26447b4ebd82267792b22e2544acc7206bda0e2aa4c42c92f20e564909910752547493e256cc80d29593e534989132764f4328611324a56104da8662c8f9031d244c7052b1022de9889593a22e559570e7172a58b7b4e2422a29e9132aa4c4408612aeb08a89611728384bd3d6645545c82ca7a4c52910f1ce25616d3d13d64cab9712ee1065995910f3a4ad897b3a5a44ad5512b52c31d1f15f6642e44f5614a58929a27a27a639772d221ea59712525644a551090a529d8bf9294bca68e0b3223e4bc4a9551327482e4ef07f2ccaa89b1d24c4858cf585a51cc1ec8992f0c741c439210b32be27ca312947c6449948d5d)
(br 170
(k 9 24 0x20e30c164c71a73222c6bda7a10331ccb0c74fc94841c955841d2eaa561ce3bd7112b3ac204d30eb2dc5196731c898eb11e18e6984098620e9f84793e2cc2cd4b0ef2e44c8839960b25b8958a5a0e93a5a1024ac4b53d20e2e4196408b890e49c9f9235e42049f06b52cb49810b9154c895906590274844d710c43d021c5526e4b4bb19648c255272161de4f91f0bb43c1f48387b1062cc4c91311e738b895e0b25b8819d62e54f03107a0c63c9ad2c21a447875166264948da8b22e4ad1290fa21c2c8b31d623c618ea9a649c858e720612a1542685a1d6d68cb1611962350707a2e42512b10332c639071724e84c8d6a56c6862cb30a99d65bca794727e32c4a90b4acb384fa0e4c4938e90b939c4b461831b0648c5993110e146858af9a6264b889da526396e98a7634c7389f0ea5c44c88f2f20644e8872162ccc189ea3e256949272ce52cef1292a626461877a0e34ca392712a48c408eb1ce898c193140d5d)
(k 9 26 0x9997940c4cc3bd9b42c87885a566345fd13306534a391f25618e7790f13232d5d3122045ea8633a8389582f4b950d5111f46c6a49894f3366845c9074dc4bc988c726648c31d0715d45c61991196b08635032a2584878a6a3e4cc8991716731c50ccb256b88778ab166534166aea1e6a4619911969484a52b2be42ca193b31a6b4558959725e44ad233525a48f879236644999d623e4bc9992b252ac847d532f2584899cd15d62c47d470a99d61946588198e12b31cc59272f652cc69de544574812364a5431536843bc47d5315d62c54d8d226544cc91b2522c8678eb1ce30c659270fe2b45187923e5e4a989b23641854d5d19e62c8d8ef3a457874b520b22a93326e9082ed2107783d1d6b08419023994f0ef2e4149310b22060839de57d9958c75840b022c6a58b1afe296c4af2102605511792c2234228d48c230ca889925431ca31892c25e8cc8a5a421eca69331362c6a88991462f4310af9762643c8ccac61de1943d1464cc5eb2230252c5e4b090f242146a5af61dea885d8eb20e58c9b857cef33c58cc70c74cc584a1a1e398908cf20621eb18ef312146a5b220bb66430c63af2188a69ce2a87592111750ccb0bc8cb155590bb3126d4598c4b6e41c678c322620c8f8b918962c43c97ac216e66c518b3132544ac93b25e3aca983a4ef1cc61a560e62dc3a54f66452ccb0cf23e39cab11f256196838e71d68b873841a069882c8a5ac25cc98a52aea7a0ae8ef50ca38af41c23ccf0c344ca585789b3ac26ccb05939c3bc958eb28e39c89a1627a3222c8b92dcc687795d21e51d710691de2f49095f2ba1443c96716eac841d4322613b2ec839de42ca58eb5e42bac897927669ca993749c634909531dea6852c4f52b3bc5791324e266a79370e745c2548f18632d314b42e439c205071d6544558a8a363369b90b24649d792e2242c691f3225a45e5591794b51d))))))
(br 116
(br 144
(k 9 32 0x17a23c1e49f0ca1a65383c9760b2c485da060aa4d812e569761145189b11e0f42a9413bc194cb0bb1961942ec5789f22630c81aa624c1e4bd2362363d96111e418679660e433c6991d1122b49b8b719603434cc30250a70ecbb09b15322c2f88926ea188b88f24c07ad297528a2f51b0bb14522c194930651e49389db2a11607a77a7a2de4baf20a751465b0a34a578d20af08b2cc6517a5588584f96e4e8be8c315e468c28679ee2c96e124739c912ea09ad07245cd297d0631f45193d156398a2a62664ca8a092a08a3c82b8348fe32c4b8af19434ca2ac209b33c558890fa28c618cb13d29c5d4af0722543ca36099b326141085f09a1644a83932a5d4e48cb23e1f43c8ab1cd4d07d5441a4b08bb17a29c5989f0721649895112a9b816e449ee32c578b30d330c8d85b9ce2ba5d8958d347454c9ba1e11226e5d96115e77ae21883486988f0ca2f55d07a21ea68678d32242dcab24e08322cc310f51c43cef1472bc21c4d8652ec4aca694f1122ac1e8ef32a49c1a88d0ca2c830d7928e9e85da3a11623ccb0bb19681840c41912518a221e4f4678cb10f4ac7789f08312b27c8787f12e69841a8e11732d1d0fa28a42c53c4f83d3bc5bd0f24e21e6780d12a1ce42d5d1362ba518cb2ec39c9e91d25642c8196130c8102cccb0cf15642cb78e723a5d8938f62066186191208a8b8178fa1864789b204468af16e2b4a1)
(br 64
(k 8 25 0x5e8d30ef2ecd697d2a643d6123a28a658e722e236b0955694de8f723e45c8e92b0bb0f422eae9652aa6988b91d5d42cc8b92225ea288f9969e86993d09e25c8387797627e6591f53446c8594523e474c30679ee21c4789714e46c9f8bd05da3a464ef2ca47c3bc8c9ce22e6584daba2344fcc30bd43d710ef11739c4f923216704514cf29a474b909113e39c3bd1b2461f48592f22e818a692f68493813e9191b2cc0f469a56146559472ca256aa839a3a13c938970b332c0ef155552ca34c1e95d28a1853bccf1072364d8cb2ec33c6983d13623c518cb2323e8af92723213e818d328642cc303d1de11e3f84791642c4d87b1ad28c0f49397a5c833c4d9664ea8201a4fc44c8590f1deb088e94554c5155d20632a8b8b90fa27aa6879342234a1)
(k 9 37 0x1a4658cc9550c4a289b31a2b40cc3d2361f42a8e65a4d4895ae20842e29594d1710bcaf8af12b15c1551915a3ca6223428c8d92a13115a254312325d4d49072f2705370ef20615e5e91228a5042d06706986224e5d8971862bc51a6217a449191963280651862ec692be5555d11a1f41e8212365942c9a94c44909508d5044485529a0e42495628e14d5753123c2355908d917282655314f4c48990a2881932554a68ab11e674ae93132a1941945927a5f4d69911450caa085d9662e2468a2ab21debc88ca1e2884913e2555108f0592f4ae89722e27c249c135a664468792e42e4578c317641c9393f2b28e89d19512b64447c34c1167799e4ac61862224469195c45458913123e43c23ccf0ae2747787b1a434c9905691d1461ac5394f5c44688731246c4c86913a23c090678ef1ce2ec44862c28af15d32c21e39c7795927aae92712e13c57a2e0251a44e88d15e2ec3d87927c33c5c4c31761ec5c4cb0cb45c0c31968c90f5c4819455344ec5d89d28e42c579de07b34c658cf4749e82663993d19e2ec358ad1172763d8a2b9259531312232c291b1a4590690ab26e5d8cb06930c40d1b2ea624ac92a488a0895aba22e2ca40d2b11753c1949b0b36641a49509b6d426d4d0594645685793e1225c42ed4d3bc0aa1764a922ca881a820ca5ea6203a5bca599d0fa55cbe94d2fe49c8c91b2666944e9716140aaa0aea2baac82ca3ad09810c30aa09589b87b0c55d1a4554552360cab28534b35144ea6243c8381a4ba855255191192ea594aa93f25648c4e9450ae4f832c6915e4484b82a92ad0818a7a2ba4bd891455645149599d5041cc3913d0e62488d88a2341948b932312685510696143e8bd172b08245592a261459879342264a1)))
(br 86
(br 72
(k 8 20 0x18ccb40c778b328242c3d84bcbb1fc1646599e0c250cbd07b99e18c87893534518534bd1de4b8459ce2bc25e6789b996ab8778730734dd0710b0f734c3583092a13c438e70691ee418a714615e459071d64788194324e34c1cceb21e42c73833c8711628c738892aa2bc538d312a7789946c11234a5e1490e19c4bc7308e234448b227a459611321de5e8cd9852865345e9a60d32f4f70390b23c8514a69ee32c9591b2bab882a8778c222c2f8892aa474468650125183f84b9a649c858cf25e18c2cd3d0c41750aa1cc7b11c4b87f10e0f63c8a08ca684308b8a624a98e0f602b16449d332be17a47a9a19e418ef1451de4f42deba92733a4c54114e8d82c91a1941648fa3a1964fc95903262474a886524e514c288b9192f4778eb0ef33c46aae264ab)
(br 80
(k 5 16 0xa296eae91d3bd8520e2bc438f714532c4f83bcbb23424c3d4a4818468bb15e108c29121664c88f)
(br 168
(k 6 27 0x34a0aa0cf4c4650ea3ac5c5853124f461541322464514bcaea0211942a85a5348b1064c4a291d3124f4bc8258ca1143187f10e2485d91a909611710445049511e0a4ca9550724a45c899)
(br 76
(k 5 14 0x1292365e8b3246534759850b75140488f21633caa8cb)
(br 131
(k 5 10 0x523f8891165e84508b1ac1ad630931ce4a8aaa8e19e9b919)
(br 144
(k 9 26 0xbb16e28a659471794bcba822d7946c57cc735a5849e852d3d5342f42f8a303996e31ca71961248907b2ac12a6384f54322431c9f0c75bc4b8b794d42c224cf12626e75a820c7196a291b2162169796135a34a18e254f720646c55a9a4f53107b8ef1a45989f07931c518751162ac09224348468f2614558750b61ec0943c8563ac6589310b0c734c6590322c22c27ccb25c1ec478791d60544983a9031d634c55916a686590608b1ccb30791122266789891640c7583c92e24cbd00687931ca304196e25c538b399e286b0845a6228c759030d62f4599761081cc8908a1345d89707b19425c1ecc7176034691462e23c8224a433c33c464d311f3dc9190f206a683dcc71263bc31a861a6758970cf2325142328d94362c759761de1de8ca5e0ab31ccb034c6b1963bc34c6591626c55abe2be478b32dc3dc2e265abe23c678bb17a634699034c46113d0b7afeba89729649c5d93101a634af14d0308eb4f481844a565857507a2ec604450bb51cd69d53522fed08a1ae214d2fe4acd4b4ac29bd01a4a53318511b514ab8678af27e49c645170cb3dc87a7a2069792904b8a1a162ac4398e236678a29764a44dd2f3bd1d)
(k 9 33 0x31d4d29632ca393b26e57440d5312633c9f92b2aa7b9270ca206b58e70c712a52d6714d2ac4ac8195546c31ca32820f750c8da262265546390355c234b90a195f15f46d3139a262ce8a1946624da8afb0a196286af8ab644d48afaae157505290b712357c699ee0c757c2911b32239d7514317a55c65a66216504b91412963dca1b02015b2a988ef4642e23324a98d4c4094b32964fc818bd36a6549483ca8a61457d1917217aba8ef53444c44c8ba624fcaf184438268bd236254890638bd0d36548faba08aa696913e322a088721e634ba9d1175224c48228cb464da9a933a5e4948af1454cd2f00b2638b31962ec6117a1954104a154d29451412e4048831851312f44c5031a4534f710e2ba3c89887315665431d7534a6448b8830f61e40aa535311a41c8bd30221c4492a26231d294f41363224987b5144f88b11e20c3a8a32aa21c1288d12a28a0f659cbd042094a99ad29ad284a8925f48c81430aca68951a4c49411d63bc0ab1643c9d93725e19e65aba15d184b91452aa448778f7232ba8c29914a41132f46123634c0c23492a2e451d8921e4a444a7a1313dc286308d344c659291d6465715841651d)))))))
(br 76
(k 7 25 0xa390b1a64b47589719e0d43e88321eb0842cb30f20943a83a2c2b88489960ce948b094e2ac1a4310a21812f412b5d4d31161d4419551d643ca68ef25a25a519ad0979a619e194be9292cca69174f422e5990b32c31c65a0eb0842cb32ac810bd19649c0e8310a24a4af04f4879021025e8eb20e2ac858af252b08755442241896e08715e236459662dca10b88b32051d)
(br 166
(br 36
(k 8 24 0x47c5d51924e4a4a88b32824c44cc4648193e11e4493b1d61d6584989865cc2c8a7a3643d2f1192ec51c87a6e0b08eb21e4843da366141eb4a9e8cc88955446c674bc9312c25549f98648c30d0b2060be1ac7b90f22e40cd31422be5d8408c320c4c4b910f1769e8518409762f41ed1b1862e450966a182ed5d2825848c8858879122ea8c8eb1862ed210b210f28e8c8592526045c8a12625049b8b32aa30850a7a2325045d8611665e96e564a11d61d4348e7062184149610b25044a84098e22433c8f0eb2bc3bcb9186176585191192f256481a4e13e584b71411440a13bd850a22547b88f0ef28c7589f98651cab8af54507)
(k 9 27 0x8f484578971762444f95d04498617a3d81a661a1e51c1491e20eb28285072442e43d97609f465751a54f52f2aa09a69490b0a25a485590d352c4f4838af1563bc759ee1de04a5e8892f22cc3c8451412320bd24e564c085f136d29552f22a95d13a0e844a0604a17a3ca620bd2442906389b1deae8a397a5c88f89f0b320c9888f0c2909462161662ac574f71d641cb88394642ed3d11218e4d841cbb40c4845505d98ea28d32aa65828c1548947c4c52714f45c5058509f3bc509471312dc32d611311064d832c8310231c97a4208e2624d8b72ec2048fa520ab3bc15e419128d85042a996584948392621fc8d9474dc47c2e265a9e2841853108945c225612521069085e9de2dc8d89b23c2dc8da1e0a12c24bc2f10f46d891315443dc4f8a312e49c31cbb09133c2ec2e52f39c2eca5a3609f4bcef0892dc46c989211dea388f88343c32c8d89398e5784880ea421e45793a8c80d64083c8c25d8ae9220be3bd6f0bb43c8f87794213b30c8f13b25c2eceb0cf52c33c438af18e46c4997529623d1713f22e6589688caba9388b96e12a6341e8cb09a154488c313f5755107ba52c08a0a068381a286a18ef04a8c85513a6a4da8830418311d43e96e28410634d191d640c5749f90322e2842c95919c8f0b712a20447b1a262a78a8ae21ee2dd0f0bb2cc58d1f0a7aba0e85d89b0d6262908815144c4819960ef02f2dc9fa9e5655512f23226d370bd14f1965d87511e2748c88ca1e232a388caca8d8ae8bd32a284a89812825550703c906544309555d40bd204834f435))
(br 176
(br 36
(k 8 27 0x30c31d2b504bb27a51494897a2e52c810a72f48988741c578408a718e778779452b2858ab0bd0ef0c730c5d9026985d8409a630c184ba91731c959660ab4f48791954434c15e34ca325a5146113e29c758831567b8778518af0832ed0714e25e5988f21e564cf1a515d4bc1d651aea34c9e88308946c4f4bb2b228e46c6915d61446d4548420451853a0e1024186910755408e5183309e194b30c450c27a8d8d227c94a6217a17a839720814f4ba95912a484599421162eca789093e31c599552a20242a8393124c4948468311a4284638fa46c1a53d0b31765e84517218e224778b3012554d08451763087584518e2f5070614645d43a9550be4a48c8b311e27c4181d30aa096e12f34c4787510622e4f847a162bcaa8958b73dc4ec9191b25eb18959460810971852b29e2249e91b31c2550711933ccb)
(k 9 28 0x1551de594a290f11620c198538f620e3594b14344cba85d9d642c7b8879a611e5988584e9de31d1b0c72ac8112b20e1cc5d94507b90220c3989719c8797133c15128a3384510658c19847a8646ca5875145574879550451ec8104a1acb911b1954bca2a422425b89e8520629898f51d9320eaa8408f66a4ce895b7a2aac684535a684ca96522e102908550a34c42cd3d0bd4a41d52d15525a8785787a5c42aa7789e98e48467a3628ea28518cf119252839a115e5c4bb10f176554a29653425043390716512e4f4ae97a284b71841664785596e32c16e908bb18611e5984b9652aa3bd0f30a1de45c41aba1a63bc598c3102898a98ef25e3a87791b31c28e779562362dc4f97a2789082cd2f28657c418959961665d89e1964f89b9d609ea5890a362ca87a1604f2dc3999e0f611e6392b14222e63c8d26e55426ccb16e3bd0709f11a19c22640a0e2dc45043d2f22e1365d91b2260f677a0e34c8595929617a5b85b830912205210910f62e4598cf27c21e9785ea0e2bc5588b9d625caa97107346cb291e2421026990718e658d60c715d106458448622745796e114408971221d6838ab05990223c5382296e2bc3a99604d20432c45284f704b467b4a408205435d4358b911e0e6aa84092e2ea41c5e8b904a5448d8b7232c2896ae20cab281ccb307541c5d8ab16e2f427cb91deae842c31d191a62688d0ca19e9e85d8aa2328d92211b25e489651ee4f5310458cf4ac2f8639120ea9092d1760d6658459662bc4785748f196488204c75546128c21))
(br 72
(k 0 0 0x0)
(br 152
(k 0 0 0x0)
(br 186
(k 9 28 0xa099627c6790711e5445903a6041c9590d21e4063a826588ca0e4f4558c21e40e95157451832c4f543224598638ab91b2264b4cb4642c89e9422327789e9194bc4bc65aa20cb46ccf0a711a5449e87f1de4b450a0e408408cb282164310ef09798e45c598c2578d094110b614b90cb01d1071968193d1de615412a22bc5980ea32044504b91444ad412664bc8d96528a4749e8b2464d488313e5e418879045a5631cbc91927a58c3c88313e3bc18b0a0e43495922e6042e451059544b71a104488712a46cb182127a2cc4f48f704188510f6a095913e5e850ca323a61418e9594729e5b85b99e2ba5584b9a6256a8869a8a0c34751b0cf0b29e8515432ba25c5588d91e418bd12d0c757431d3712b3dc8b89ba3a18e9e8cf32d2111f20e57c3a9232164ccb295d1071562549e8af19e2cc148b7196a0850cb953cd483122e0cb58c8e94227a5e9710c71de45d190cc8ea2822545588f0ce28cb989b28a4f4818c22f48b8796442cc2e4ef17a57446d5554430c34cb709b0ea5744a8a723e23cc70a7106644cf17a27a6588da321064757148411d53d212a25745e8612822829e890b224652f0611561ee3bc8e92d14e54c8126e2a2234b705b8c3465210a196e4185ca0e564a291b11b5549e85586396620e6184b96e0c41d5210ef18e3c8638bd12a40c77ae22c82911d0b34f496991242184a14ac35)
(k 8 27 0x30a32c8f95f24616e67b0a30c97a42a28bbb326b45e8950ab0a14ac94896a0eae8908ab564342216909955e49491e0c21e4348ca342b288e95d5542569493f18e5f4cc9851566545e9652b27043292d67446c6792d2ba55c318870ca40c3386111e242658b30a14a4408950454bc838bd4f419423a9090251816f57cd392318b6944e98512732d5d50c5595736a5f45791b46423a50929242c085141f46588f484a10440f423c23d1927a6842ed211560c25b99d35aae87d23a2aa0898d0aa16e968aab6a2aa8d95728a56497a8228257457551232604b9))))))))))
(br 74
(br 186
(br 94
(k 9 28 0xa48672043a4d70ea226838759922b4c0830a7a2ac63874a2e3528d85191e1462b4ae88124420e1a53d25d6113d5a41228b87509244c749a128e42d890ae95f28ea198129625cb78ab26e2b48dae21815254d11756414640840a36a884c8b0902818b89610c454c1de28d2b18c54ce705583a46d231b5236a687492e1023aa1621c448690b25246b89f122256568ab1434dcab94d5743bca892b12630c639934f43bc46d431ec3a52d10b2363a461a3e2da4f4ae9672565247b8c96041deb780a49147c8191e2362365791f41c51c6188d9ae1de9784baae39c46d0707795e4489595d2069b8458af15a7487490b2ad135041713a4a48a49a6408592a227c6492b2b210448a1a1a615a3187910346c9b87b8c22068f834cad45c28c9791f0f646d0b0ad0f2b784091b15323656a26156192524d49467388191e0e70c297851902624a891311734c970d715e28c2994f0d726c184ad0ad40c5c49f276544e94841de5785992e27c3c9231164cc5187797e31c3a451a5607931c5391728e23d0312b30c2666b83e94627c5513d1467587789f41c42c749032e24ac4f8409d64d85f89b9de29c4ad1b0d72ac2fc5911e3a43ad0710730c3bd0318d11)
(k 9 28 0x20639c40c30cab0cb2364bca696669886a0e256434710659663f8559de2924686592f1d29792b14629263ac2156a686391216631ca70d72922085193e1664587f0f218e1e49e86218e46d9112f1ae27ca687f0f23a481981236388639614342ac4acb31ae44c4690b1d68886985b25a234559590625547388713e534af07b8cb1de5348d9024443c8e721a2bd5109f10327a60429d6f1de2de4f88fa9688840a920af6a48189f23e97859840cc728c9ba862468697e15e12f27c658af11623cd30f2434738ef11a1fca12641965587911e30c738af1de908968a98ef5649123250423e6595325e5543f83914e1a4578538c621c5049f11a1565f80ab1cc4112e46ca69815ac349710c20e48b8872326380824f8d23ca464ecc494720e35c9998123e4bcbc88727a2e2ae9952c22345f9ad3a255471089a7a4c832cab2c2264504d3072a88639220412066388d922738308ab1ae3ac3588b2361e43a87b10e27c6389923cad1130e71965984397e2ac9182fc9742c3dca8932276c088692b27a3dd4b0b319627d1708b8c313d1b045a3652c3f87911a39cae89f25625e858bf3bc3dc97840946a186184f2366384f4a89191d644ca32de46c7791741c3dc519070fe21c088409ae1042ac9106a2645089b0b33bca194e09594659838a462a68986313621c50c9f0f729cb7885a6e1234ad0709123c0fe59a2e2b23dd0d0cb12320e51a9a10739c659420e27784bcef2163ac2e90709139d1b08d92d07218c3e96632c9907b1962fc759563987b88722e0e26590714e27a4cc9b995342534b89172a225cd70f20e625c6595314f6a49b96109744d210ab2d22343f8a32fc738b08208794848d98e1de3ac5f8d71ce5543c9372e2a588983223cad0a30a32c2638bf13e2365389591b2264cda915619c4354d2f2186508a699645c28290a6e113286a091b22e29ca8a0e2363889940cc9))
(br 194
(br 150
(k 8 21 0x810922bc7b9211425bc3288b0f227628cb7851a0e1d2a989e1222ad6908389e9b87485193263850c4f4f45bc8b8e71223bc898a310b2ac31cb34442444c98e3ac858639468899d0a35342bccb13d1c432c9e992196a5864a0e14658483a322163bcb793711e4f4a0a421ce31ce90cb284264659a63982fd4b04928c9b9692a631c9d1891110f25e8e91320e2c88a149c28c4ec9e89b24649c8ca0e5bc49ccb0192fc24c889ae34c174e704fa0e48c858871664844d8d719663832507146388408bd3a41e46513d1ce3ac8c8d32165597614617a558398a32cc878a129a17e758d30a315e504aa89132c35c4387126e32c409761ce8385f85599654ca090f12228c5d91e48461)
(k 9 33 0x49c49d4d14603e388a1274525bd12654c308d30bf2645d89086907254c2e8e9132ac96914d54416b2accb21e54c128c7176b284097a24440c40c6395a4ac748af16647c4793e4ec499692e2658f702259432c9390210b2064ac519612263dc6b9715b45597e3bc274e71a62ec188610a32365ea822c2484ab9d52e26f4ac95116d32c8588f236654519690f26a4bc8a12ca0c44885d1321c4c91270a332c648d30a322e1ec9d89315e174128ab2fc2ca4e94e2cc5d8749271465e9952d212ea98614640bf274bf89398ea091b126654189690813a44c8a10e218424450871132a9aaa4449e82bc1de9e90b31c8780924239cb884454d27a5d8590ab1141c49f151564488690631513bc9190b1d2684b894d2c21a44d97a2844e84a27a484bf13d324124274714645344c999092284b8881192aa98d6945344443a4d7063a82958e71321d2a497a292538eb2aa1c42828897e23e7153d12b14d1d2a09611d61ec9e9172ec3a4d30e946490893893a7a4fc2ac4fa4252421693849a7652c47d03226555410d70e931c42d4312245d2b19124e534a48e96641d255921584256a094b0e2484a89272269182ec3a4c74445388893e24e739552964f435c931ee3ac4acd312b1d634cd49693428b92354cad05d9d2508b085198e3a49d09e9231465443c95a204388ab12223e8c88f2d2264c9091a82684959172a21c4558c91323dca593d14124490a6e07f50c9e881a3e27448d6f2a621c738eb26e18e27c9b1235442ed190bb1232f49d899142544b786310e9389d92b3bc4dc4ea2618e3ac5d8bd11e6ba0e1924dc938938ea27e638bfac228274855a761a40755045d9172a22ac50a4e244649191d628c9f09d8e6498c4831cad1d46108fa82465691894f4684938c917e2b4c4847aca5345593209931c264ab2425051132d5d))
(br 178
(k 9 28 0x29aae8ae8cb102604979614346388704643d8ba71440b1a0810ba1cc24b1a2ac86a9a0d4bd14d694034611310bb634a113111910268486aba544e91512328385e9d223c65927156464a690322e10483991262c697118ea4886aaa01aac817a63aba58440d1b15ea0847823d1b2325a53124ec692b2923a43c8612b217aa0830a0e32c0d18e081634a10b0a6231c7134ade821a3254d575890714f434a464a88b095630cc481c434abaa68a7324574bd29217aa08350948888791b2162c28b92f24649c4f9a12a218e34a5f8af01a888a6ae215e5085096121e554b893318e5350d13d324990ab0bb45c618408ab2f48585f1612fc2ed0f16122e978b09170ca0643c8ab2e25741a84928232c4c8610e22848f19149c45c54ca31d25054d17129a42d3f12b2ba45d070af444312176b097a2645588ca165c46584da222ba2ac6592727622ca68911862ec711113a43a53131d2d10310e26c3484fa0e0d27b84387d31ca38912361ee32caf1422225843f9191363dc478a315e46ca721e15e5249690b23243c8b92b142244eb0bf113444e7081141262284490f223c489920bf2ac538af10e6b832d2714246c5588f21e3dc738c9534156888af94e39c83895a5a17e41d410ab31c41c8727624e8c883a9211e18c3485f0e624cb787f12e3ac8794b27ea688c95e2842840d4811221c50d30c31ca59033a49d)
(br 170
(k 9 39 0x2163bd5d2de4c9072263dc758631d21d26983999623c264810bf52c296889ce18e438639261425c431d1129c2645f8c2222938911591025da5a234c085f88898e32c9398928e5345da7a1662846587398e2344895e2064fcc305bcbf0e64cc69932a886595129a5c5492625042a89b90f2264f4578612224ec438bb11f23409f535110671d29894909d882a08888c22be95849d11264c70611764cc9887391a478b78b317e4982fd3131222c3198d0c21249d9512924f4a089332c4895a11a5044c8779265449f8911a611a988eb13135c34cb309932c958811862851b09192d584b888f1423bc538b30b0a5a959812a226e8f88f8ef4f49381cd412a223cad171196988b085396718c9d87518d21c4ed4b1315344c8b093b4f51b3242664ec938a11c40688f05541c748390d22343a959382644a88d2baa264aea1a15e0a317e4449f1de1f8a10c313e59841cc31ec27ca705042d57c196a68d2244ad04929a29a569921892c241c4d87330c284af22224e1c4ad1de3a842c938bf30c1c4ad15e126778a69ce9d88384f9d649c3a913102284598c90c329c3d8931073dc29d1b11143c3acaf0ad39c30c81aa629aa4853473986868388ad15e778c618e122659071121cc81888a9a29acc8778c7206b084f90246c5094921c15e4f83921635c398a13a49d)
(br 150
(k 7 23 0x10b1de44c9599d0e23acac9791ce88919113176978989891742e6a1aa62ba0d430881242124939192629e9490bd23e4654d12f34c0958b2ae8812f4645190bd5a4a48711a65e4ac8913a43bc31cacb3a34ccc9a131247c4494d2924f4749532643ac634aca564f4a109919123c2849d2922fc8ca0e3125c4c6969352564bc93d296264509992de54cc9)
(br 174
(k 9 29 0x1613525a4779812a24fcc48f72762742be6bb06a98f70c939c4895a13a318638730e449c57186988b0a4213aa88ce96120448448d613825b43393f1225bd8919d56418e56a7a31619247c20cad31ca88329022e64e898ade3d82b4ab8e71de1ec2b4314c44890f23e49ca8881685430989925582449e921032165430921c424c6123c4f4b09422c24c8b08bb11e5448791724e4649f83127a2ac50999262565490988c31a41a8293221643ac391ae28c3c8751761841882fc3a94d1365684e98e124619560752749f10213e2fc244168652b44d881077a6247855b325844c46112709b2448f88128cbd05f95a31c438c31c47143a94d265110439a640c758a317a2ec4895f1ce2be988518a148431c9d2d233aac8c494b246274988d32bea884d986262a6824d3113a5644088f684050d232965186734245c56ac26ec8790b4ac4789d29a5648f9315246245354916618438824a62105190c715f1465e8e70ad26461a22978598408c9176518a706a18e4c8d30c9132564bf0754648b8ab4342620ad444612f49088901a42caa65e86234c0b49121a1c44849d92b204a49590b31564e89394217a24e4acc726440c5090b1714c48887123234c4898615a469d22a62c24f4a1123544d08b0a9264430c351d21464c8a497a17a888738a129a4e85d8c92b42048b841322564584bb27a15a4891131d07)
(k 9 29 0x2c655cb78174a3112604324bb53428c710f229a7489717118424ea6b122b419298921236b692b0b194d584b4891262544bc96d34297886a0e242ac843d0d20e56549026664ac2a193f24e4ac9785351b13f0c727cad12623cab92f1d29882364854d27e44c8392b2de64aa218e8884f9a62220fd3d0ad1769d84694d2c25447598d1a65c4b792121c20e6494e11b18e4bc6998d1d229c2b88f20eb68871611225353d3022049090d45c3248d8639d223c89888a7a1113bc8d9911d248c9f89f2ec468810ae484868c32ac09f4c4388610ae24c409072ae21c9090d31c0e66495725e4444793d584559512de5f83bc8d91f21e49c8c8e76945852f2be52ca195a204908c90826841a95716111627c5595118642cb7a22262484e91611734c58d1112424ad0f0189d242c4c52f4656d15127e754b88e9222c498116f18e31a4651b2ae3a4c49a12c26948fad21635848d90f0ce56c489571d249ca593f266674b49d54346948ca0e2c209246420ce920432441161184104ad16d6846950f10d5a4204590ad2162ac9f93d2ee27c3c95b23e888408ef0c224483b1a15a6358119923e4bc9995f11e28c3c951352444d0a62a697a05d4f4704c956421a5341ce4088721623c698c33a45590308241cacb1aa48aa0eb20e618ef2621026b88704b98e55861a4e1ce3aca70872b4296485615c42223886920e204bf10d18e4c4b8883a4eb48988318670fe3bc47a9a2b4c911107120e3a89156451c186b0a425c45992b27625c1c56d15e21a5f9071d2c684acc315649c738889de2426b953246a88b086b90730c558b30b25c449ce911e2b498a924e84e91322e35c7791f19241c9584ac5d11e45c8394d0ea2350d15614630c698610ea564b32626f4d293d28453499)))))))
(br 162
(br 50
(br 86
(k 9 28 0x2cc388398b26842583889313d15648861172024258b322c32c574b31a411648b124a41c8598468931ce26c659164a45c9a12820bb136468c20e4208690b2228468e90832cc0e2229164382865f9260e441871020a064393a0312cc4b861122678598388592ec7384699e1047b81c9721665f824460aba348b090e5440472fc3092621c609410120e585045274ef0458b308b2fc439070ef4747131218294818aa20e421c9d2820625c822d711842c8f6031234358a718225c1c8e71365042089108d1649796712f33c9e8e90d223c1c422c5921c21c5593a638e2afae235c304ab1d626c3bc8714e23c3587f024c7f10e47c3993b2343d88e966348093a21ee0e24688f14e21c6ba521ded09410211640e64682d1663a461049a3a6584982d07b23a3bc4d9162083484997e4e8274ef11a1ac4793134235c4f55f08d3dc2cd1313b58440ccb1d2678778c70f621c2fc9312e3ac2ac8b0ab32c598cf1d241a420491d632c598c7684438cf05a0c41c89b172105490418cb1a65445d89711e5744899e5c42c8210c20e431c311e423c0c49720e104438612f41365e88d2a21c499)
(k 9 35 0x1443087104913a1c47b12e164b884ea564741c4911a6033c91584288ae8e251c8ea5e5c4e284121a1e4458891671ee644c72920c618e6b81d21a2344d91d0f25f8a8a0e4c8418b31d642c4d8bf28e20e4e91e12223c8f92f1161a43d8411a61c4ac92321a4f4948538d7624be93233c3f87baa2598c4a3a084908891362fca084932c236244b90e26184d846d612e4bb04c9ae1fc22921112164738c70f622c778cf0c7204478c31760925e88d06b2e42f48717e55841cc490259ca08390f21244489908214438821c8132c469311432445d0638f711e5995123e41c1664c97e2867382449b12e679471862ec3f81ee85817c810f64d8490fa275612a2144b901ae408e742c4e97257c15f27585104a88310a2645410c6a822749d9473827149e9a932a6442897d2a2574a490d23e20cac8690e21e42ac913bc98839d0d0f635c4395d08a0c42c8790fa28642c810c751c9891f1de504618bb5c41c521025d0b19c398511de50c0bb2048b12e02c128731564d85908124c3d83f08159c2cc690ba1022165988b0815043991e644a884b9324c4248792f41664885c4b3204a89a605587f614be8c33525e4810e2664a48792ce24424859a1a4851d0bd18e17c4e95f19e132658c32862446991274831c991660b33bc264e710e29e859070ab34c264cb24413ceb0f614e3482cc992fc20c5986908a1ec710409323e81742587b1d6524908591025591209b1573bcab21a3ac63845274434244b330c2c641c749062acbd0671163bc3dc912341561fc2087b13a31ce728e2fc758c32e418c4b8d31de1de558eb0bf1868587791a0bf3bc758c32e52b0ef0c644c9193321a2f439c971a62fc10e7394e0d32f4b30bf50c234eb14f17e4d89193b41c618cb2ecc1))
(br 76
(k 0 0 0x0)
(br 42
(br 129
(k 9 34 0xb9234958791020a70b92fcb89132049883193621c348410c23385389d0824842897d2e2564438fa1723888d9664742e49129a34c29cc901ed61234bb13d2ac2045c91217627c5588f8b311b26cac8ab242a684f8fe5d41eca70a7124398838f21f4bd0559021a4438bb18607f14e26c812b21ccbd1711e4448d33a42ac6487929a2424f9312f2524388891d22e82cc9d0210e25348111e26c42c3509d29c9887909d244e09751d2174309690812ec8e93d32c474bf15622c3d8a710618e469131132cc2f89b1d6908b88b324410eb881208f4845d09e8afa5e9094d1d2245891610b21c848aa211b484748638f29889085587b1161cc738b23ad4108312622c4d8e71223086788d0b29988591d13627ccb02ac8d244bb01fc43ae226c711221645d8830bf1741d15f2e410e4f48f9171a644c4594b1ee24c5c873956488490e63a4ba8698293221fc43a425e80ba38ae218e0f298a422f4bc88723a6484387127450424d0b19650c4f8a711617c758311a626c3f873121324448711041ac388398b22ec1c4638bf0e71fc22c87176156758395c44e8b90823a45e88a1261225ea0e079136225a108a184498bb16632c4e8b915621c20839524ad)
(br 93
(k 8 21 0x14d0093221045590d0ba56443ac2091136869710fa13d29caa80917220c4991315621c4789b2042c9820eb20e26cc132c2ace90c12dc2921744d989184b0847445292235712a224424439171236244ef08f1a4248c1082568498c90c12e4b303ab08a7252684b89512820a430991262144209591561de18e35c4c48f1a648c7390b1565686086b26c910778b894e4082993664498841182564a89d213619c478931f419c4793e0a98931f44f84919e20826ce91441093d0c2504558692dcbd)
(br 165
(k 9 25 0x4e87d20e242758c91212dc6191b07d1221065690729222430c5c93e2047f0ba0f7244bd0d71222fc2b8b92924346186b8b71563bc9d8430ae30c5f8e92f4438598fa1564483e9d6156468c209d20e2b47f116234648bd1020c8274b323622c29c5597d116409963042c95a1442e86108a116909490ad1365e8468ef4342b4b30bd09122c831214a425244d710764347110721a348608ae11a7585e89b0be32c3889f0c123481048a262265684d2242b43d8e91ce42c778cb1661c5550c10352cc388810cb27c7d13c2b45c84ea1a5245e8c109d5bd330bd1962dc6081e8ab1c446c8911b2344585e902124d308d12230c4f8811121242f4b91e433c18277afa50c3bc738a711244c3c8cf484618be8a7204ea877a361a615a2f9661861ed0d0c113a3e84f8ba15a7482f92b41c1f43bc9d11a41c49a7612621cbd13b32c2ac6589b08742c6185e88d34c42ce70bf11a4f865a0e45846d211922be47477838ac21048393313a568b0a8213a3e8909d20592b57504e93e3246991d106608b909b09f2b47497a1560a24e9125b84f8b90bc94927c4695a1645e8871663a4a085e90232c2b4a70bd1f42b48912473)
(k 9 27 0x27c205570d218c5e91b1de21c748408e919c46d3d19e13a5c82fcb7236534908511d24584188d902558304bd1722cc6586913c2744088f12654c3493d4cc1ce5e98e18e308409a60bf156608ba17a3c87584f9a62423c8cf0b90c2778c10832cc5e857d0b1de23cc70711045c53313a1ae3bd5720e04d8f2105a10c23045589310ea49412b41825c4498d725658c2d9331d641c458b71d229cbd1210ab0fe23c6108f27c2ac312a2504608898630b2488478ab2f42acb90925682ac610cb244908490ae648609071962dc388a74342e5490ab1361d22ccd09711d623c6119627c648712040f2569a617218426c5397a34c658304b32444f8fa27426c304eb116544858539de33c274b913e07d3dc4591d10621c4f8859725b83a49d1a43dc8f07d22613a4089f17213c9ea661822e4c709313a27c27c811fc1f4898ef41c26c610bd1562e8538cb26222c478b734c1711c56b1234a4aa9132562cc348cda3a0e2778cb09218e209070714cc3194917a23cad0bd09b18453907186144434b91023c8e6b782ac498a718241c438cf06911e304ef0732263ad7111e559690c1524438459264f4484cf5bcad1860544849d073164868608ef2042049b1530d24f8279221f4288b922431c2fc868511362e4408b7a2633c7309f30c30416e2487785b88f2269095a3985910230c289a60e6216638fe15a5380c4288cf0ce664a48d321a30c4087b1cc50cb922c2ae3bc1ccb088909f23d6f3042c88b34a5585b89095a2e51b04589b156b78eb21a1644791b186204610c109f3ac4385922629cd2a0e182488608812748d))))
(br 86
(k 9 31 0x164438832e21760fe3bc5d89489190e5344191655843a060ce2523f93611a22c6088725c21c9e8923884389a0971246909485d8d703d2fc24a4217e988cf1961165985986230a2ac5d9552f242c759911263dcc10be8d281846d512ae64891885a5610e2788d3826643bc7b266b0835d172ae1de6094d19646c6ad0b2062162aa758d60c927d530ef33c55cb30c14cc65c65c9dabe09aa691d25232c609ee1ae2aa8f88321c18c4ad8b1964cc4cc7b44d711c4749411cc25cef26250c9191b09645c3590b13e39c062399ae12e169670733dc0e6468be13e3384108f90b1762dd5f11720c8b1430fe2dc858ef21c48c1a635a4246c9588326c838e20e4a098e1761ae4d8e71961041cc9320e33c24c4da061162fceb05a0e224849966089abe5b94d1664cc5d8cb1d25581c44851d17e1fd710725a423a38b120e22f839abe41c11ca6882684a08e93bc11a3989b20c1d2558d71211de8d9422261d69791d156534658b308d4cc419071424b8691840e26089f18e40c0956129a0c4048493320e430931342504b90c10e731cb481119e0fe2dc679661827784da661962cc8590310e3bc3055324c9d0d090725e32c598c2a48bd)
(k 9 30 0x2ac3e84584344b1e44341243c8712b2c494d09f3a4564049162be46d2110e1611d25ba961611a6ac8871d29b8484bb4a421a498ef0e722cc11071d221c67a062c2a48fa0d72ec6107d0d74840c95109a1e48393d0fe21c7590205f2ecab10710e2dc12d2b30ca10ab0fe25c908b32fc1643882ed29262584819992841c94109f204a48512e419c6091b0fe2dc1fc338761763048b06340c2887917e31c3993603f2fc498871a419e2dca107e17c25e4d8e61de3d93b1214a42ecd307b30c288838c60f24084f9172fc236b098e21c558042838812ca46d613220e498929282144a497215717239c908e22ac1888125c31c1ac1ac9f1cc42cc726c8d84f9ce0e62585f92630c4385f9a6388c9a3e16e2ac8f8c352c18e13e3991b26c5585f12645855972242248390ab2c24340c9490ce21c5d11d1ec2d8644710f61ce4594b0325087f04d9de2dc288fa07126c83849292484498c307d39c7b8d30b927c971492c20e626cab14947cda9551215e4618b9204c123412421c27c4b96614427c7328e166136458399d631c17c9f10e5b9822ac5c8319420f4535030c714d18e5b8f20391242102b085956659c929a0e4a08350f62565086716641c8104f8fa4ec6789192b236544779032cc438599ae216558790421ae40c43936102509690a151c2ac5985fa161fc2095920c5c9d216e3048d2740484bb1a64b8410209760a41884b2963dc598d311621c4b87f0d24d9821e4678e91310c71049f1723e8ab042184bd)))))
(br 50
(k 9 28 0xd71321a66091b1d633c244cb12d474434bb0bb59c2650f23226c524a3149544619410b09ee49c438559ce34c538c314144c2ac8f19e25665860a3612211a6088f30229ca887141c2fc5f4a897234ccc8cb0493051113b11a1c4229852921e4be961236122558894f4074990c11328685853d0be088b169e9535741d25c83d19ea081ea362babe82eaa231a86902151264a493d47420c2044ad5d2d264498898a4e9e97111b274ac8274b0a22a885ca3a0c14c50d6950310b172559ae5c4518a712e3ac3d9470d72468383ac8997242c61a22304304e711e34c3dccf21e11e5d862d4111e4fca393b27a34ca490b2862ec50d1711754c445991495850309d32c0b91649d46c3048ca1a22e8e85f86b9564c9162c24c4868811315242fd3d23634c40c40c479460c6559821d2b882652305fa0621c1596f1964e95927a7b89e853a064ac83a2e464574b1a5a156206988479828589e8c323626c4e90d26273829c51aba6b8ae84bc95aba584b68e75049d89e8e749c40d310e952414683a5a2067b8619ae1868c841a2e2928586092b146c2835d8546cb91810b94451d0b0a5a1142c9492ec20e6091b23a21c389192168798e13a1fc3c89b03a1a46787b08a4646989311a26431d0d062544c68b92bc26c9190b1d2033a464090b1ae23c8b9472b2b087f04093f5854924e46c2890d060a92184c495734a434ae8a35c4c082fd2d11e2ac8d9bd0fe574248af24e674224c15042c2408518ab4b51904d9d21244b4a32e44655101744d902256609414b4be84917243cac91b21a524a88fa1024f4790e94c4bd)
(br 178
(k 0 0 0x0)
(br 158
(k 5 16 0x8e95a5345c941664a38cb1461269d8409861724d8b703a114968b3)
(br 170
(br 58
(br 123
(k 8 26 0x4ac14d2ccb09725d46486494142c8e850a3e25c9396e16657875a462866b9491020b72e44089f11a1726b8910e22ba1665b99218e5692712e51875a0e21a5749f9410b915a0a2a09311124acb720e205130c723a2e50303096631c5793b29220418493122434448a324e40ccb161129102474a134c2dc46a566995b10e4c4ab8a99d613ca493f14651c7393b0b3296585330699669185ba1e1de34c98a262564c4ad9332ea47c4494928e4ec7392e49c24663a062fe838598ef2bc3acbaa3a32cc1)
(k 9 31 0x4443125c95725a604a686bac22449891103acb91acba93b2461ae56aba172cc97113216639c4994f24e48c8599252442cd30d741c0f28391f1a62ccb593b2366587390b29246c95986a58bb0e71863bc698cb20e608618791962ed030ef1112464b5852ea13ab88888ef5744dd491111cc27d0709b9ce41d030b32364785f54956434d2921c0b326e888b71961843bcc10af50c6990e4ac838912622648683131c0779824389909e34c3ca9610e6188f14232c838bb2041362f620ea1a466388690209e4593119619247d2b09593e184eb13b18e4b895895a0ea584f8c724657d330451ce664b887326247c41cd713a3ad1b10d23e32c4b88f10e1fc9591b0c72dcb310d13a52c96971166ac8918c31762b4a092b172544a591b19143498a4e18e2e45b9610fe53c618eb0639ce59a161ae2b4408c734c30c448469822ec858a10c320430cb90833244c8930c71964387f0672b224c9710d2867388f8934c441c4f8869864c4958cb18c276839d623e11e83916186a58859668185044acb92ce585812b24446094b11d256818b88c14c44389592e6344ad5d11b4a42cd2d20e28e9384b5850c75c44090d2ba4acbb09334cef28c1145b90b13a51c57916778a329e2441885d902224918e721a102508869320fe10277a0e1ae43825cef2822ec9892d20e48c5190d3241de459820bb17128e648ae94235c858508ae8b25c85d9027792311216e8689e02c8ad3bc731362e44097b1124342254724642c630c10873bcd30a096e758968970ad2744c8779821264392312d2bd3f08b30c22ca099613b1ce2444988f27e544989113bc1ecb913f164ac8568e75043250b1d648c50c2e4a7a2246c9d923216a98bb10b4ac35cc30d721665839d0b2462ec618d72042dc4ca1a2362dc8689917630c9b0ef34cb31071724c4bd8b31ce4346591f40d13))
(k 9 39 0x631924342985f0fe23c4190b13b39c6994b1d635c538bb081624a30c70fc7788b173604948324811de29c85ac2184a89310b20bb28c91222468b30c1534224699510c24449f8bf0b21fc5988d0f222c4890e1125b839c6b93118e114a32761ee598b711a30c74853a225c8608304bb1d20c157d490ef28c3089123a4c42e5112342048729a11a5b84445b91a458409664d840c4a4e707ba0639c8d9132964c49b93f21e4ac758ef234434c32de2dc20471304304590872cc2348b5c41a60c65f9820d23587b0609022cc5b811052074a888917251860a62104488790814444385c8e2534168cb27c2e451a5a0b214416e5984f8bf1a44688924e32c6390708d13ea098222c3242888205949c5992210688827e4349f49c398ef0f72cc28ce91271668986587ba1a3bc638b329c5058120447c3f8eb1ce3bc26e6097e1823e885a861eca89313121a4304b311e46c2cc590b332c27d0d0815342cc41027d0d28c9110d1c44c4499d22925c89888729c29c48c959512051140c9d0608c60e2444b494b2364ec4887905853b1d2229690f221648b4a2241657511e275711996240fc319995341222c87215f5c44e99223aa88608898b2274a68a31d2a082961fc5d8e710631c6096f13622ae21a52907b93e1a44488f0f22441d0611121e4224c1072a480f6276c885f2660fc54c9f29a224ba8e2074a48e95c44e8630120e4478491721a43c8910b44dc468c70ef1142249d1714a45058d2ea20ca484121cad))
(br 129
(k 9 32 0x584282e09a9302664c49952b242c4dd530ad5852128e23ea58a0ad226ea88ab11f32c42ce7137141584a9a260c94bc4852b55c5849ba0e1562cc1c4cf12b31cac87911a32d111612928b9612d6959232b654cab8508c151ca788f3421e4739811375445050716144c4aceb15f2a66d5431414ec18e4dcad10e39c478b922654c3c8991426a58515128e88891a2e0c14bc95afe0bd31c2da505631465fca399b35224cad0ad52454ca11d618e618619ce2a6678bfb0a2565585ea229089b92319e2644d8c3222b88958559de204508c31ce33c6587113241c8b992ae8ae890a6e2ac5253b12f48c659072c232457460a22bc84bd4122e19e95907056a826388d1961665099946c2f4738c913e31c468ab1722644bccb20e868639330c73bc31c9b1171e43e88908950ca395126e20431c9b92f12639c1f4ef3044dccb11f30c31c9912f1668685087132443464a0e2422429794120e204505852f4bc883a22a68a38ab2e656c3e93325650c759411a645c678cb23e444cc8c71216145b4c111f5a4186508ab5642b5711512651d)
(br 57
(br 174
(k 9 27 0x48430ca1246464448a317226e4c85051913b25e22e9b8b89d65e5211425688c8859dea488c9964444645c42e25693e5647b92f504d493b22253d1f0c92e2868868ef41c15aa09592a248c9791910239c6790722232c968991725e45090d44d412b645c9d8cf1223245c8ab29e39c518a797d42c9194b1322c2a48a092f2a6a690d0ab0ad2dc5ca321461de859172322845c89ba2652d2d0b7a2688889a0e23e42c27d0730c42ca4996b184b5172324842450b0c719e2ac61a46242324638c329632c7b961102244969235043bc6397228627c558970ce23c4089129a5e90d12d41c15a9090719e1245b8cb1462cc1890d1721724088d1421362344099217a488968a8a924c88398697841d2f29e889ae08f845966b59ee5840851114230c605071d61a645c5b85c9ad3acc087ba4218227d0b134284b09960b7156c08d33bc27c5b84593641c7798b18c31c5e8b918618e658f225e16ec5a2632e1eec087bad64b418d6116f44c4bd571415242dca893222683855a2e2a2889ae4352b)
(br 183
(k 8 28 0x192778bd18690a1639c2428f9d634c998cb0a6a928b959137264b08a0a5621652479065a3e3ac5052b122978a096e0bd25690a3648c485110ad2928385e81a86123c4c8810cb2ac484c718554c5e59519e16e5c92312b44434c578e730483a5a14d48497895a2248c839492e2a882861854d2b49796130a5244f87d25a204204b94641af19ea09952224bc409791429092d16d5648c90722e8e825a77ac22e4568d725e54c9591944c5349194b20e32c5c899122564508b8a92464a887593e4ac2cc4ca3a44d0d)
(k 9 29 0x12113722e23e9d87b8eb14942d2f0e730db721a26e8e8504ab8eb22e58db715695847d4d4cc4748b8459d63dc559332826581f4594442dc568c141ce485190d1332f4b88a4a761e45089910e13350c5b8ad2365c45e8c91322854d22e21aac91d0af97d2464354d17a3248c92b05b9dea085bab221a468c896d2b64351d4842f44ca22c0855c5b93b4842429db0241c6192321612e8891928221d610a988db02304cc90d5b45b5591225a44ac5b9071ee46c9990b286b0864a762849191734a15a8c8991727251325a47d412f64ccb89172d2644bc8eb1371ee15a85963524182909de2164d89b8ab1325cd2b0ef29a6cc4d88d0f65f46190b5444856114144c484b711732c83923028c77a9a30c3ea4214445c611022e4839611228c8a69410c14851114d2162ac518b7132282b08cb2e2444898912f2132a896920e58d5912b18754c8c8af2c241c7786b9a622c5c48115625e438778aca2e8984f8a19de45c9585ca5e4dc839ee16e4649b9611a6908778d358d2d14129a2bc488a12a22044c88b2e219d1b047ca3504a88698c113635c3d8cf236908a1ae24645c4ad1328e8758979ce2dc8e8979ae1727791704941c484c92c21226584d8af16e4c890a3628689a1ac9829e96a3e25e95896a2215a8c82faa09665651d0a0a3e4654d12b46c4b4608b722247ca691923a46d1708b13e838969190b347c5586b9a646c8892b11b604584ab907102664889192fa46ca8a260c12244d8c929e5445691b232b89de25626432d3329a4ec9b92f16e5848c8c94354b)))
(br 75
(k 8 20 0x22647c8f1564444c8888994cc23d491110c95744444ad6128c810ef0ef44ca48978c329e8f91107d4acc10889372925989b11e6585e8812b2222ae94941c2564489110639c4c8b30fa26ca78909922425690731c3ac85947226584574ef20e4ac8889145c9993b47c244f729623ea987793345c5246b94f4dc34cc30ad3ac5249b99614245cb72a241c30414a2226cbca9a13225e60865aa21eea09074741967b8d717a28c9788ea0e584a484ad2f484738699de44d0d0459920c92dcab0f233c488a31965249590723a27c6187d10243519)
(br 39
(k 9 23 0x3bd332766448c8b6a862768696135ca99112ae39c83865a2e10731d2315b14689844c6910ea38698d729a434a98c72ac44c8c9072445c8638d330c10e698e71ee9d848d573241a68994314612228cef05c4893326093747c6491942c4dc1fd2113745c2b51920e27c5c87397147c2850d3ad5d1210c11861d65c8509660c64c89095a0c655aba08b1de20467aba4cd1315d25a3c890a1a2428da5624229a25a4797d0559d69b91922225a444b90e71ee11277848a5641cc71211e55d17146da504fa5647c2265c9074644ed3709911f5751111f39c4bcb093728ecc88ca2e25617a558a31721d64f879137226b88919ae26e738558c11cea99474b450c54537232a6891afa29a45c8ca3629a284bf951099524a391325686a962b22ac7594126e42c26571079164605171414b4738ef18e64c90a3a16620e3bcaf16e32c2e4ad0b346c27d0d1920b943441cc724c4083c8891973dca48812641827b8872420ae648cf22e35c15cd31861e46588120e5086b95613e47c8c88d172126868a12c2544ac8cb0b95244091114926428507604192758ef18615685856982216ac89093e1864649111b22e42c7911b1ee34c568c71d64387b8ef51c8391e23e2ac638b31ee1d624cc114f44497849a46166868c30c341ce70585714b4659592562048d96d21a242a38ae95a464434b944d6f)
(k 9 26 0x2561ae5e8873aca393719e34c204e708107f2e5131915f44ac89ac215a858599de2825345b4af46c15e2ba2e11f2b2524a395e1361ad370d74bc7793325644d0d08711121a8995614623e4acb9196264a38d70bd3245351915a1462b46594750416e8990d196558a091946d570ef1ce42c838eb2a2444304ab159196898ad081464434a89132925c8a89912c25b4a391717a4ac978b6a228d85c87f5056f0598fe22c868710ab2644acb70b94641ed2d15a34c434cb3dc5047b8a12c23bc2e8858ab29a15623c9793710277a4216e264558af45c0a148d5d26645d0d13732c2162f52124645ca39672c28d851985534b68b70f25258123e234388ef22e28465a0e216286778990f726e9787922e32c5050721a46d2b10744423c3c8b92362ba41c8121a3242c87d46419630c8b1422f52d0ab17a53488899244324244bd21c13711e1e4c49213224652d15a196a08a108f2b647cb95745793314146c3dc592d2435130a325a2ba2ba5689915632cb18913dc4bc95ada46c5783bd4d4cc4b5112d2d2839c5c8c30be2bca316e1c4568a112b4dc8b84099616e5585b91f1ce32cb6a22142a680e8814645051b0d728e4ac8c87112286a960639ee2bc585492645e8c31560af3dcad2221e42bc5588f0f2434888811ce30d211212343244c94217a4389089915621a8da2615a48c89879142434b95bc6110d0ab5448d8b92464ec9b917182164968ad1de31c908b18b31910fa21c4689129630a8264d1d)))))))))))),
(br 84
(br 106
(br 144
(br 150
(br 98
(k 8 23 0x38c28c28d5d12a4381f95618e4d89591f29e6b82d8ab184818ac95e6747b8a751c3089518e35c558731d253cd0885af240cc89615fc44c8f8af2948c827c478d709e25821c8f23240c610831e427c8b1922164986b87918e4ac598a71161c5530870a24d83c94acf87b91f2c21cc638399364647b0899ee51c5391714a4ac648184db0966b89d95d1b645c649452468785192608743ce311317547c6b93722e57c748b3a924654f5cc1ec26c790e6184cf)
(k 9 27 0x1190a64e923156038926a988723a15c5792a0ab2dd7f2062164d84d88791e698e307b29c22c258f718e2bc8989320626c24c350411e40d2b08f71ce5755332405b51c9f9171ce36c8c91f21e638e311335c698b707a29c830749370d344c6b8db0db1ae4dc9d2dc208859131b68c88c9ce1a67190309d087254ab1841363888b0c22688ca1e24c8e8712560c21a4832dc53d170d338c4f97f0931b67382dc8712c24cd70db2160d4149230398827194e21e54c2085f27e48c7192b2924cc7ba8e1a636c71841292579030e310e3dc399032ac4d8da14116e5742dd61292368d311631c31c3d92a0da4d94605b85e4789b12642c8185ba3e39c579472f211e4f8ab23a2564194a0a72bc208c71031e4cf0d31ce33c499031b604d31c3c86126e524498cf24640c8f0e222c10e6390644c368519c640854c8f08f38c574b9844d734dc1f8e90559c6a38674831c629d2b1472168c8698292ba0fc738a4a8e2c29b843a064754f0959d244c418e735c9514320423c718960f614c3d08f2265249589a18e3dc2264392a45c21cd712f12c31c9f0732bc50ce31131c6479361ae28251ce92322d69583494e2327383c88b11e9b8c98e340c5cc8c8d70fc38c4ad9d2f21cc5788f624119184832041021a85787e35c478e326c9d0f70d744c26d2322e4647390f33c08f1cc9513625e408c728c2ba44c8b9062042592f13e31c678e726e1ce3dc9b0c2529762ba11f2dc53a1e22c558e721638c408ae97321c2566989a26c10e0e64a93f38c4d99221e26e7398e2ba1b6439ae09d20503043a561ec8e8d716e1164e8b09192944799e1ce35c5ec6d12a38ca593f26622c8184d0db5cc930698da578738c70d347c978b710f15d39ce91035244aca50e345c1cc43cac8e753d1918924685881a6e1f821cc923a1c48585b00a084258bb24635c21c4e8e61024d834c711924a8590a4b3))
(br 134
(k 9 36 0xd2a38932dc51cc915925c7194913612e678da2b2614c50c531a2ec6388b1360c96354713e29c675c504d8e24b8c69475241a5ad1741734ecce863312a18cf6d4292c689f094035d503d0951a4beb4a0cf584a48a723416e1a65987113e314538da6940683d2be33cea8520a3834a3e9d8389ce1fc5389b2a624c4f89da6e33a8e92f302ac8d70c228e2881eea3a76b089d94714e3dc6282917339ceaabe2b26786b8678c24b834b12ba8e2823c28c83136b988192e368458a215e4a8bea8e0baea88d292a084988d19227c7394104d87a5d87120419e39c6d46c0940946929447c34c4692657c2d8812264dc4ba1e48cba91b12947c93841ac69d89da5e2ac2540da2553b1024dc693dcab94928e21e53ce705b0a7a867598b292584699761d61e85590f3141a41a52b29453c9599e10614a5d93623e43c5594710f3ac939c60c51d633ca48da4f8978cf28e4dc3185b9ce5244f88118e2ecd70f70d739c558e30b264aba09306c4b8478832363183d0fe0daa088b1a614425ccf06d1e4388a08d32041c49f0c71a6a48498e714e1443c9b50e20f4d29594a4234bb0d292646cc514a268209490b614cba9191c640c579a50931c62bc4b8d31a46784a96626c0e84a8d71361a84d1020f54d)
(br 142
(k 7 21 0x514b09293025cca095724e0d2a785d86ba562dc629ee46c3f917053a927387393e24e3ad5912b33c254af0568d35150f12314e3a449c8ba8634c598584348eb4ec5289f43c21c739ae1ae9995704d9ce8d86ba569b8958af12639ca790616633d03)
(br 98
(k 8 21 0x4988793b43c93a9e324a08cf2ce8f9790cf44cb088fa6e23ea48a194125e5249b9ae0e20e61141c4830c21445588b674a4821e4bcd0949674872ce3ca5619e4ecc095321648ca393724e524288ab22e718719362ce3ac6b92629c1486d0b617c399471341e54904d18421e678db1a635c1090b22e1267593725c27d0304d26c40c3695632545067a760e220ca38e929246427c5b47c818f603895926e464a085916617a9e254ba9610b60745852b136528af)
(br 166
(k 9 25 0x38c0e27191f24e4bd5d0e351c226c6a9e08714ce90d2a8e5782998e0b21040d0b326c11324cbb15eb882e63487b9268988ba064fc978c71c6b0838cbb2c226c3ca920350942899209781a0b758dd50a252451b1a1c4ca91b12e31d191190e71ee6494915e1c4a3aea13647cb09ae1ae1762062bcf71665cc3f8db1ae8985d9561767182554f1c612c6b8510e31c41e85b1665b838cbb226738748791561a549181292638b986ba9e52453c83073104a08f747c1649f1610a638c4b89f11f20c5582bc8191f44c4f8e71567b8c71ae6486386936a32438aae1271ec2bd573421922054105d8d25052313e043a7615ea0b3a25c9189f20c55ca08e757c33e51c9f97647d490b316f3ac8592331c42c674bb3a519274268b084ea321e421e738899a655c8191f0f23dc6911931c31c9f026a32584e911f136c094a23235c85949082232878699d255c46ccf0953dc34d0313b1c423cf70821fc5d44795e3083d9c61c42c8e913627c34a7baa628c4385799e15e599032822069385b8bb35c4655744c5d46789f1363dc26d0321655c6b9492ba514c703096e33c33d0310e12e6b94910228c2386b82fa0642cc70d313e75821cb721e2045794913e7189d8eb3dc1a44a91b29e35c518b31c6204c947cad)
(br 87
(k 0 0 0x0)
(br 140
(k 0 0 0x0)
(br 162
(k 8 26 0x1764a4bc85d8698afa86166878afa6e6384f9c60fe5388f9ae23e3689a26e28638c4d89a7384e85d2dc05395a55c4d0ad5fc7398e2ac5985d93a2fe36873b2a25620ca50e726c2745d8ad35c286739c609d2cc5396ec2850cbb16e58447a2616615a2cc698a70c71cc7189a0b347cd714f39c39c9b04f584cf192286a18c72b629c31d672369d95f0fe51c9b89d91e45c678679c626ca7871aae1674ed8f18d30651d03089b0a4dc649ce0a72aec28abab24bc4097515a12966c469752a629d8928e3251f12b23e51c8795719240c26eb08ba36c678e725c39c978cf28e2ec4ed3720625c16687a3e23e5687393608347c599632166545d9611365fcc75e46904095a23c41991166614a089d0831c4738678da12b2cca509d2dc4d9d213f45ce297d2b240c599532762ac418ad19e166958758e757c33d7b11735c2ed0b19519540ce90b347d49)
(k 9 32 0x1372be1762dd0f2465ac978a30832cc938ab4ac31d750b336caf85d91e2eabc8a788d22ea491b1671668588590f3a53b0b355c4ac9b05d95315645caba6e3a45999e6042dc2f68795320c8d9372ae5d42ed5f0478d2458599b628c5590b14f45d1312b35c7189f06909586920c4e85194e5b89516625cb38590610974aca78c094e4a48b8ab34c4ac9f0468690e26995f02a504ad0b712b21c9b90f32271816cc70d25cc4a52b1c643ceb08da524ac8987912a6b89585995a31ccf09728245ca596726e38c67a928f81668f9d646c398a72161d6958bb11f38c504d72ae26ca79920a520c478531922b45380552b2ec5ccd71661561b42f8731666d89b2ae18e8d8418a513e4a4a18d71362b4598db44c3dccf0d316e2ec35cb322633cbe8d221e36d4b13b23e34c47d4113644ceb12b31257ca18d348c14f3dd2b524136a189d94923e5f52b16644ca592342c29e5b895a1e524e324c21649c918a3126504be9671161e4bb1c625e3f85da1e29ea38718a49d22cc5593623c4f8a7a3e2764181c6a184f8a651c41324146718da1666788586928249c978bb23629e6b96726e3acb70bb13e5284a4831ae1263489b44ce7)))))))))
(br 160
(br 115
(k 9 35 0xe320c8338c2994626c27d1309f41c28c572666d8518c613e5782b87f0a338cbe8f623a8c8b18e952447c83a7e2aa9b8ad0e925ca6821ce333cb9089a063ac4189b1b65249305c99e8688b015e8196f1b43f94f23e3dc8311e1642295d12e4649f88b136204c90af1740ba569ae2543245785c8f625c4646485321c14c5709333c40c9b0871b671840916254b308199235ca48db1662b49d05f0ce1647489f12e2cc8693f2b213e1288ca8e2bc4e89512252820c4ed1320e17c4e49d91d28e8f8592e451caf09d91b64c4497d2b252c2f8af20e4650d0db14623c419c60e27488b1ae1744a89d2ac35c9785d13625e5183d92a4e49491b31257c4dc4349b40c2cc6b91614623a81a8619e17caf91b25e50d3b11b21c3a5270a324e71828d2725a514aeab20af0fe2e543095464db1231ae758b38c68c210e9784a9d21348189b1061b6244b910215a7587593a4ccac8cf29212d1845d41c3ac9b9ee5d81464183d0b61064f89736c5588b26e1ec8689315e0ce1c49519208936c9793711628c3389b92a44caa8c918424e5297613e112528420712943105f35c0b92242889521a368c91561141ecaf2ea4543885728a1341e89315d35c5d88204592a6b93a12e14c4e9d615e3ac4b86d9ee41c9391e12a5984a8892263acad08f91e3dc938a317646c2093f09f21a19c518972c64fc891c62b4578ba5b80f64d8a30952952306350cb895f252246c993f08f4ec4893715e13e2f887091a6e464599d62ac14f5249ba464b503103123434438b320c48c8c9b602fabe4cc4990d26ec995b46c5b850c50ce926cdf9331562dc9da4e2322ac2e8951220c913a419c126654c91871184938cf14d2363244894609d4ec1c45f24614a478368e605f2954705f25417c5d23a4484796e13a474b30308b70da6d8cf15628c598a61665689347cc7)
(br 129
(k 9 26 0x1768989d92d21c3f97655c9989991e839230bb3ac8692b15f08738d1f0e31769b8839271729788908f9432262ecb934e18c95836cb92267193725e2b4b894d27c2be5c8a506a4dc8d95524e4ac172839c64347489d0ba12c4a93606d2bc10e418ab13655c3387f12a8392721a6485c88928c25e4a8af06219c4084d14a26c4e87311255c9986d0fe15657cb93dc2b49788113e69838d1f11e254978f71b634c8692e1d65988988710729e4783d08a62c8f8558da11c4e88f88f2361ecc0897176244ad08715a5788e91f2cc2cc2ec8d28ccf1492b6a689b18349ca391508e2465991d59c4bd3b11b24c48c8e87f18c1b68fae22ac9587b99e10e298a68b325626c2d8a490e4189391f1d64cc8e92b25e11e528932361cc5584799eaf84188f27c2ce8aa860d34dc8389d9061068f89d96614c4d95e0f623e5b4db24e2ec1cc4fabe2664d88fa3620e20c630e94dc0422951f2ac5988da862ca9d820d1f3dc41c63cdb45415a438ab0c6294a18bb1362cca30b5a8e17655a5623e1ecb090711e3dccf17c51c919832664ecab8af25e4dc8a92719e246478661464bc7b82593623c59895276534678a5434c7)
(br 87
(k 9 22 0x174439763f8820b26382098a1271653f2544788b0591ec54c489061c6528cf1721065984d06d8c6244a482513a18e36c8985b1922cc5f03222c1485b8e612a2e8454a499d30220a7e0ba3391a13e25421c9118e1ec4d88f0c73144189b96618e6488999e0e355475a0e1068e8478db3dc33c758b35246d0950e312a3245583d18a26c7f09a11a5984512e22c2447b14a1882109d0bb0360344e91a46c6283690e31c21cd311b2cc11a598e608d1fc8b13618e18e5b90627e44c419071ee31cbd967292318468630ab20c5989b19e2363991d122a984689120e5286d8c70db2e4418c513a226598f62884684889f23a368839061061e831137174244c91662941749d89a1d2c48a3a52172678970425350d10702905b20c56a264bcc88e912f2cc628d31751a6638758f618e48c5b9531d222c5d9ee27e2cccf13f20e38c7b88321c0ce46c9192a55c3691d1223ac3d85b91e1a68f8c71ee25cdb09110e22c498ad2e461)
(br 73
(k 8 29 0x2dc21a5d95b4bc969292962cc1fd5712936c4a55307f22c51a2653cd7035d654fc3386d15636ca78b325a20d2b27650ca4835c730fe23cb389f16e8f8558b725c2dc6786794636ce30bba3e55d1b08311e23e8d8a52b2314a19490e626c6b9532464344a8e914633cc72563088d30247ca495729a56c648c71572aca59ab12e46c1cd3b15f2da75820c4bace18e9d9b618e23ca98ab13e4b41a84d2263a42f94a1d64d88b1c60db2946b8910821ae38cad1d25c8478b91d638c568c921c2ec4ec458c74aca588ca5e21ca48e333c36c47ceb0fe2546393b07121c4accf0da156648e312262a0e23e106759a620e2265d84a98e18e918a49d22925c86392926614d430b747c69841d431722349793336c2ec2e51323e4bc69a1a1761065b84198e2e46b8ab19e9582dc3f0e92ec6388117235d4f0c925c31c3982e90e2441888b29a2545284d0eb25c44ccf0712e44091218e0da294cf26cf7)
(k 9 34 0x8393333a23c71a5a43433d3f28e10749cdb12d19e2b4c71433ac11e2667589b16d2f12f06788f1d62d88741d49075a324ac970fe20e24e34c638b62867193e1d605b55c6383997626c41867a6622ca28eb36e53c3fa0e1f841c6d1d244c4594d1922ec2e8a53dc1c65d8cf06212c3f92208716e0b944c7116c418c71ee51cd723604710671937047906224e32a62aaa689d0e24dcb72921f945052d392a65b94726608c7f23a07e08728ce329a2749b82128a4cc9f0e348c38c1fcab3140e27192e15638cd31491c64085b95a146638919ae1b61b669a261065247b02688711c0a4a507a55c998ab08a0e24a85284635c2ac1e9151744e88d36c294d325e28e89828a1a5b88118a31c5687b46c20c7182f9ae1ec4085587f0f620c2958d13a2345b54536c56a0e05d36c418871021fc9b89715605f31d1b19335c5692229a27c6b82f98e18e2984fa0e18e4b85188f1ee27cc295608f31cd303f2b4719d607e2542285115a174468398fe08a518469a61463d8810c43ac6387b94644c2dce32a6434c90254db1a6514ab92f13a44d1b0832342588f1024dc188970952ac36ceb2461ec639661ae0e621c4f8b906234ca2871226718ab0f641c6389133c106464979890ba41c299233aca98949722443394b24e13e3f93312e10e6b89795a1066489505b8e621c2dc389ae5584fa2620e6786d9a628c5989c8ad0ce2244a89726e34c4089118a16e678c92263ace316d1f)))))
(br 176
(br 48
(br 129
(k 7 28 0x166899530f62ac4b90b10618e8b92318a28c4a96d15e36c2e4e911638c48d550c722a2e46793b106324c49331554ad0704d3dcc099d04197627e3dd0715e3249590b4b41068aafa19e0c94b50718e1354d12f29a86863caf16625ea29390fe4ad1d)
(k 9 30 0xdb12f10e22c558eb41c23c434e90db4ac8c895aca4dca5a1e256464971191b62b659a7e10f36d1321620e2529f9c620e12e959332461a6898f70f72b48591d0414344a856a9a2525948e9470f62b45ba722865348689746441c9f9c63484a8ad57c574718878f720e2ba4790d4a49f90b232594a6a9e14b43c8b8718ad44c23cf707e474388b90b941c44c890993a4cf08f11204c14f2a64791725612a6b8e313217c16e4a90687957041ae69984103dae6628d20a423c8113f09a648449722861331a48990b2dc45ce31ae5985988f14a19c458831025189989d11e314448b907e3dc8e8d720e0d25d99e11e488ab0b741ccf91d21655cdb3064bc599231921ec898891162645593712f2562e29f8b335c2dd530d71b64cc7050f0be3144c8e095632444a2e11e21cd30b31161344499e11e2cc810d716e518b69687f13b08996613cb713925444c5da5e096976419ee1064488104c9ae5687590b1161ec2ecf70fc35cab0d71567484bc8e90b35c6710f12f25a35d131d247855d131ae3f88988a9d68c82547b9768687592b21621c5694610d2cc9710f38c11e5d835ce92265990711225ccf0f711e6982ed071061d64389c91d266264952ae1ee518438f727641c2688322435cab0e933c29aa79a621e59859a1663883883a1e3ac4ecbb22a4744e45da3221e8584ed0744c17331cd70cc4a4478fe2265588b0a517c50cd30672cc35c971c66d89591320e3a4b924c0fe534948b90da758c5044c7f2b4d71562262b4759a63a422a33d1362462507033c699d2598bb0eb21c558b3a0e15a919890fc44c8308aa7e41ce31073dc2a65994329e4745c8911ae454918148d73a435d131136247b92936c6750d08796e0f645ceb23231c45cd314d11544cdb0eb1a6568439c633c4e48e8c93141ec48972a389487596638c698db25caf))
(br 72
(k 9 24 0x438a714a0e87b99e38c388d243c918694ac839151024986d9d20e2188838690e22e84d8a71060ba38893052314bb071a7618ea98970fe0c40484b94a65495052a562562e9460d24685d9560bb10638d3b2b42eca98eb12d38c558499ae20e2d82546923a6288d14664831c71a5a474479470b63a4978d720e15a9b94d11ace86d8418c91124ec348bb18a25425d7f0c533ca388d14a9594d5949690733a5d8671ee35c1e89f0da2acab9150622343f8891262b451a2610f19e2d91d2724dc958c504a0f4a69a122e1c4188ad2e445c698c725a4cc55863a0e1ee918db096ae689852a9a1b67195e07499d23c554639ee9b92b32a28c4189599225a8988ba8a11e678e306299e8388995522e2666d90b2464ac518f71d21c46297222e2bc6792f24613950d15234a68418979368e854cc720e38c4b8af1564aa0618a31c2bc51c694e4ae831c691262244083d5340c51511a12a634ba86d11a314959595950d)
(br 87
(k 0 0 0x0)
(br 56
(k 9 27 0x53c8f05d91e0f8570ce34853cb725c568ab19e21e1ec8b92321611e8996619e54c1498e11e294b90b90b31a54505d0d233c718961b62551d0c723a434679ee12a438638870e326e10f38cbb1a631c5591e09a204470c7106ae86d97f1b431c38d0f2cc4643391322e4dc638b641c09f06c5994308655c3d88336c5d889116574558e32e41cc294b44ac2ed0710738cb29571561fc1345c93e252a38cf10713e31ca58b92baa290d12e628458c51562644f8870da224148b935c2861ecdb12e0f46492b29622e4191325e1043385f1ee2044d8daafe21c4b48b1ae2e43f8cf0d44acbb17255c2e49f083aa66389b08f2dc0c4ab14348c27c4b1662e66985995a9485ca8a21e2accf067a3a04b3dc09a528688e95d19e43459b022aa4a8868db246a68a2a162164bd6509912b33c949592a6252aa894a1a534648758d72cc4ecdb44c41c44d0f246718958db2262744a90b17320ea98d7172204918ad46424642c9faa61a68c8870f726c628b317238c83a5a4986390721a454a287ba2621c5c88e883a5a6d8968a5a8a7185686d18a1cc41d1d33d03)
(k 9 27 0x25e18e6388f12b11c8c9b62b4690a721c23d0f29622e474a19ee0ba7191314508e25c47aaa12e20c4586311a6b8e91460d425cb921a1761729d99e12b1a47487f26e33c6b8e321621c33d132cc46441c4ad2f1ee43c458d22e4519131c6ab8ae99205d1341344f8530ce1ec4c8e914621c9d98e18e18c338cf0f648c899071364788588f16c458268a31133dc679721a64482e8511172e46785b38c3dc6989b22e52ca99332465242291321638c5d90720c1ee41caf9171749785d98e64821e7183b0a64fca592f0d226c4d1b62ec3388b0b60b645ccf226598258cf2752d0464968c716627dc92946b89b1123248694913b2b54d13b0959ae36c6d13e44c26cbb09b0fc0a49d08f2341745f08d2242166394618e4648690705d1a47588729c10e6387312e27c8685f1363dcd30f712b3ac8c89f14e4ec6990f2b42754d04398e4c8519c617626c5699e10e31c6796615a09a8790735a5c92612341c4ecb38419b622a9797d31ca58a2a2628c25cb911333c22a4dd493dc718518f70a3216638cf0cf2cd2d12d13e2b4c90eb43441c4352f16618e3dd2b4741364e8731a63ac518cf21a0f43484d53503)))))
(br 184
(br 56
(k 9 26 0x10622e13b4ac36cd343d2d12b6144784f9362b4256969c60d327c479ee0b710e9682693e8988b99e2667484ac5b28a8a81751c65ba56256534bb1925e52d12d31c678e9594a782ae5b88110f31c5d88b9531aea688b966968cf15a5b51923620c5585d0db294b72ce24434c5f12e0a19062acb729a7b8559d609f36c859590fe59c27c830c53dcc70d32543147b09f44c4643986387b1061126287e44c5591e28e34ca59530fe4fc20cdb0f63ac4890f1567182ac5f2264644087b11238c5b8620fe4cc308991021ec488eb1ae5684fce333c38c559432ce44c188950f654cc908318e31416e8c91e14c898cf0cf38c5689119216e6b89716c0db21cb70ab25c208952a613c274d718e0db1cc5b09534c2543119e44cb347c14535c12cf729e32a9491b1953ac0d4ab0c536c314418a51363ac9d8e922a46d6f12d57c4fa5638c8f844cb72da594968952ea25655895a1628a554c716746c3dcbb0f7226a188f9a618e6d8e318412a2b4615341aea6a322ae38c7b8b698a3a48c8c733c4fc8f96d2b226c8d8db0b73dc679194742528f9430a62ec4896529a46c35d1923a22635d4521629a9992d136266758e309521e3144f8a51c620c4d8cf1912cc31d1b4ad5324c25a2169591b31c3dcc5063a5a9b8a69d21d245cbb12d18a2b45d8e927c6d89692b2762b4678b32368985d91327e2b45989f27633c8ba2a23e8ea0621e19f4654d1220da6b8e9136614b996d12d4748a94f15a5542cc9fa6e1368d88b8a5a6ea29291ee1b64649689b1022b5130a50931cc4788116625c35d1b12d1ae859670b738c568871223ac8ba3e1664b5030b322640ccf0eb2ea5acab9431d23dc8191714d4dc4888c8814b453d4523629a5684652d26c4b4748db55447d2931ce7)
(k 9 27 0x8f9031ce14c8e90b31c4d8ad296a28a39920c689856a663226284ec8fa8a33c6486d206958af36a28e1364ac478d715e6385b22a0ad21e2e6b3864a764acc709538c0bcd347c254c51471034acbb12b54c5953303147406222e748f723ab693f25654c36a6e9c8ea8638bb11e3253b3122b58509b14e22495ab20b2254209171d2324b6a9a11212b31d4511a5743086d29a325550950a1b228f8559370966389b93620626c399922e62551307192a2c842c8922638c5d0c7112678168e32944dcbb08318a2644aa569683dd0b12b26e27d0f1ae11e718e715626c8982595e13626e3690323e18e4196d47421e96b2a1c640c578d71ce144c902118e5b41488f3222246112d0951ecbb02d29416444a9a2b42b4148ab0a24dc308bb0945751511ace88c9492f219e1fc4750f12d23c33cf70834ac26c9f0e746c2367394e14321c7ba2e1d219e4649326e6b97612e14667a3e2245d496859c968f21468c8db0db25a26c51a56a488f8a4a56aa93311f35c21ce706d46421d2d5d435c9b0220641880694a1444e91229211f5248f1121264d82f9ae14947cf717428a9d851a362e6a685323216c9690312d27e858335e435c599195f41847b83da3e29c6b8b34dc1aebc91916645c8e826ad60f2a692b43c4ac1797d0a655424c73a3a59444839d1f51420d1b2662924d85692235c47c9da1e22ea695d2327498e1c622a819451ae3dc8b9332565d4c92045b929))
(k 9 36 0x21e2068388d24e28a9591f246123514afb1233c62448d43081a8a9d90b1454ac9398e063aba9db6a21e2fe6d92712d36a59d1f226176818a2a56cf8c4ada12350caf92712b30697853a7633d1503f2bc2349589598e8d8bc95a0d211350d2d23e2d6958a2ab249c1a51b15a2bcafaaa256555171172ba40d4b21a1a556447d1712f46c9191520610e3a5451176347188da560d2b68c3aaa25ebc82f9561c62d82e9a12f25b4aa87f11a46c739171a1434bb153246e28ac9172bc5748d9790b65cc6b8e715e3a4208e302a26c44afa2ba48cac92f6b42565db121a12ec578611325f49795a22e1366399e9c8594a28af2be46c468a2a8621c4ac9681212d62443809554ce8da6844b52725e25a9d82987a434312968314e43882118a2b4b90858a51a638c6791718aa292e2925da0e17636c9b21646c18e969334743a483096a0e3889686d47c3a42e9123ac0da749ae22e524185232740db174858f734a0f4d09ad0e253cc76146547494a2aac6883afa2660c2749075d406d3a48eaaa69854d1f59450ce310713a89843c6d97d13a2ec8e8969ce41c7595723663896a7e35c91a32071a3e2aa73a5a2ec8d95721e3a4838f71d60aa9ce539072063ad491ae114b90aa8bb2e45245d43443c6b97d2264344d86389697238c5d8db5245296611f2321c45398e2e48d91327e43cbe9851ae4345999e23e1c6ba91a35a13a6d9a1146174c49bd21a2e44cd8d0c74748988734a5956d089a5a5d48d923266184a9829d7928ca58eb1ee35c59883a3a4344696d32438c748369b634c3a4cf1122464e8b31ae13e294bb0b9234a990b0cf14689891a1a03a6491b57420e1352d34a634a797518e0744e88908a18ea484e89698e74843a263248da9a091a9a998cf20621c5253f0e95743a48e94f55434caf90b0c74749f94f11f574aba76123524aea0e2da8c90f23644cad6045b929)))))
(br 130
(br 116
(br 112
(k 8 29 0x5d8a626c48d2b12328c4f9591265350324e45c4acdb282639431171264ad3d0db2fc17c5389512214c3d8931de8f89e91f28624c2089e966574a289b46c40c8b11f126504519271565b81f4db11f48c8b94326e49c36caf25e46c53824cdb26d0f05b22421e6da1626e56853843c5b1334f44f8912562564398e534448879762b647d1b10f2b447c47a160af40cb3095936498639561b623cb734c49ca11490bb43c538b70c745c478ab0db46c234528ad25e5986d97e27a27a8d95e1669b99e21e2dd13)
(br 160
(k 8 27 0x3131ca698d13a51455a3e4fc9d92f40c8c94326e2f45286da1626c598858819b65f836cbf22c4ac9304998e2f446cdb11627caf0d344c0bb49c9988da566d81d2724bc9b95715a5244599e1452f4da96e1332fc24d1f29646c4d88fa862329c89fa924bc1569ba06136678b3226738b385f1162ec599370bf42c40c8f06d4bc464ab0bb232ae80552726e4bc1e97213e31c698579164ecbf8bd47c46436d1f2dc1b4408a9a568989b8389721161b48115e1045e95363456caa88f0bd2244d8b30412b45f8b3a9e4e442d37514ef)
(k 9 35 0x46431ce71193bd3921643c4e94515744c4555503c84eaaa638b99662dc5d8bf4ac34c81a460c7236738cf18a4ac91a7e2a618e33c8d91339c294bb0915544695d4dc25643ca392331c244d32ca24c27c9588f54c5188d0c717e5744699913a67863a6e2b462a3e0e74e44690f20647caa95eb8824c99a8a4e48c8c723643c958488a50c45f8d312b40c3bd434e44795513a1ce09156431176a281c49359421caf5c4226b890348c0b74ad592d648c578b93121de2445c95d50d1f24e1ce9788d05d9592ae39ccf2665084ccad91b25e9c9276744ac6391921639c448c516e2745fa760ba145a16444ac6da7a095b122ec47923266a289e8da6c49b8b910e1043c8ad2f41c8174b286388d91f5948982d97a32a9b8a510b23e958639262cc4dd790a5555450d3675711224f48c9021134649188f8ef2262dc5d893272a290b28634c16e16e8999d5c4bb90b2a6564519174cc9d92f24e4f45ca9a12b0a12ec8a8b913a2b457b226744395d08a234aa8d316e3145f83929a464408bd27a3087399d2642065c42055d2a6314af90b2ea27d2b0814645943689d2ea998819de5342045f9331de5348190b063a7ab28539a62bc5b8c538a634b889f15a8f88c88210f4ad8908c92b216274628e240c9d90f29a4f45dab209591b204a78bb07a5949c94d2b26253d554919136040bf15716c7d13645c5382d89b09f1f4a698e0fa6782749e93b11a29cc724c54c3993b2cc1745c43d0da33cbd11f18e2568590321c6f4b906d2842f4638b319e9b88f93f22e26c9e8a12767390264427431c5d89b97d4acab88b93e2f48112b23439d0f12a22a3c89912b14445d4308147c9d850b025349e82e4a15741f5910b313e4dc5f895ae2314678d30a23689992b26e42c538bf28634d230b2d080ce2b42b4ef19e24c5e9021025d85f91742c10236a1e0db47ce7604610215649c810a5e10549)))
(br 141
(br 86
(k 8 23 0x47ce74dc9c9852266049481490215e5d4758c716ea09190f24f4bd1661a62f24dd752342dc9e834a42d28468b39852f4c985f2521e4388469a62dd1509b89491a4849e92b0e26394316e7185d5392aa4a45b9321d623c7191327e1a4408bb10e2cc738b924c53c9d11914542c758bd15e4bc9392927a6485b99113a24c204eb1462245d9c21c25e49094208d08d38c20b024a4a299111309362c2cd1f1a41883597a23c322484baa8a5088796e2824ad5f24e2524aca28a713623c9e91334c8b8718a14dc47c47ca139c57c9ea722524f5790e7464cf)
(br 76
(k 6 26 0x4e410e9c94e4ccb38710faa289c9662560a8ab12e0d65e869a2627a5783ea3218e7389d06a255911922dca6881014a9e8e240b023148a929)
(br 91
(k 8 21 0x4fc9780c64b99e2ca6493738c18e95a2e11f594db28247d2b2ea50c9b8e122e36c6713d42c4853b06da3e3255511f34c19c5088919e4f475a8e2424f432469a3e24d4d04f4db22e485472bc1a6242224cf29a6744e8d62e44acc729e09353cb314e29a70a1e1c645c518cf1564f45988d26e43c538db4e44ac8790b02e9425053d08f33c698c72ec0be25c468ab1466391f14e44ca193d39c2ca50975272082a0851041184c28ba93914a44c9e912464bd)
(k 9 30 0x4a424cc72a62ac4ac6398a1c632449a4253436cb90a12cc19d3b06706714e499a61c642c5c8b321e2849113b25e9c8598a73ac22a509760b31729589111226c978a10fe44c538c51924845d54d1a52eca1a0609147c509392be44ca192f14e1fc679ce21e174594a12322e4bd0628349922248c88d1264dccf0911a6578489721a65384e97639c51c8c8cf071244c48e71261b638c7383492224cc8a3e27a5d88d31c5e9894f4a192723e19ca39370a2224515792e24643248107a55436864aea6748a929137176a08a6a42142388638639922ec4488c97a2049105e871244e71740a283d1744a87d276639b62cc4e871a26294468a11893244f49b172192758909ce0a16254318a1c64a59d0d0942484288812f42f48926e879c6719ce26c4494f11a2ac56c6d97a2825c8ceb4a0e74659714e2ec6485798a62426d270cf34c3249d8931c629ceb1c21cea19172f233a8195521e034b22534648a52453d1416053923c27a2f8ab2c622c9193b25e2842bc4ecc751c2450b0cf324a19370c73ac26e8194f0af3ac6292928644c509362e612a818cea6e26c448a311636c91864926314509c62065c84f503286464948d32aa09140c949331468f8db2a65985c4d0992538232b3922738a0848ae229cc08a12ce464a392927a5e8678a09712523849e98e29c5eaba145244c0a2e23e50c8ca420e34dc604c4a7a50c4f4a71a61c67397605d252574c71455c4448a715e2845c8bb14d2e221c349a6252898e126e6744dc94a421c6a18a288ba7a0f4c09372265ea1e09b2ba9b8cf1122e4aa89318a64459c31d4f2b60db39ce346433cb321e3128b8698e750c39d3b08f09b2449e97a22ec08a74e47b))))
(br 151
(br 112
(k 7 18 0x2265d8478ad2eaa48d247cbf043cbaa923499e05408a0d48112a5043113b55c23caf0eb15e5b889889a76648324bb2562f25b94928411eb58790c644c528f713e3ac9b81362b91e104998a513e324bb15e8186785da065183491f27a40c7b8b73220e623cd314654c990cf23e4ac7599d08f5249d0af17927a8195b08211e4ec3e891acea48ab97e312958a4b222168f85796e19e8789393b28cc7)
(br 144
(k 8 22 0x52442c1a90218ea095a1657517618ed28168da282c68478223124e8274bb03489d08aa48bb2b4c686d14a1c4b6afa24642d6f0bf14912b3bc3bd372b4a6847a3ea28b6856a6e5f4c497914a24c24d1929a34c388a118a75826c5e89f19e3ac508b32045f88fa826945d98d28c2b4be9371d61a68f8a34a44ac5f54d324738958b6a9239ca699d43c5f433c6992b514b70cf1d62ec4d8afa326841764ea920f45283510212a5186d11a31494838a6e2f55d)
(k 9 37 0x9c8569de4898e50c75913256ba8224ad2162cc9f92b272a2895b1a28a2b819e4895a5c84e5752922893d5042ea488bb2724f565123574bc8322a091323e514ad27a674ae9a12ca5e5890ad0ad4e43513913d272054ad54c504505390cf2b45f8be0d219e63862139245b116d2ba4ad0f0ad29e26c1c92b2da594ad8510c54f57d053b2249c8f92310e43c5c8732163dc739791d62bc174c522a5745994217a3142325253b3323bcc72fa232a989ea1e2a6509460ba28a568a2976282d89d10a24f4a490f32a5749c97d2f29b85093a28a6480c74ecb34e48196528644c8f93d08f2f41f4c51362345784395a17a2d9320890be0c25ca82264878a10ae4644e8508c95f431db12ca5744101aaea18e4ac23d19172114ea85cb1a2829b9a52a6274a281743d6a4525d10b9244ad32a1455056508c93b504a312b5745293d19243cbe8992f24087048f1195b42759d1196c4208890c72e42b5490b35e431ca31924f44ca9a29a2564cc9d84129e9c9150426249e81105a274a28ad12b1ee42c518c724e454a395d2720da8c8a29a645ca69a95d42f57d1925e44c96e0ba0c727e55c3bc9399921e4f4ab91f2f48aada3dc9c95a28c758aeb3a5e4d88994a40a3172b286915a0c49ba822dc0889d2fa1220c42b56d29a16ed89370a26a46456527250d450b2b221a53d0ad4a457407e5c85183e972638930c72b423cc508f34c2ba49a522ba4ea8218ea696f2face8514ae93d31c0a8c52642cc518ad2762769590216650856af232471)))
(br 98
(k 7 26 0x9c9414ac9191324e0843e89917a4eca30da1331c51f3420f49b91927a12307d464938950da9c891ae22e416c9ca824dc9109c9292f26445f93b1c45d85907a1b48c90315e2f49e86a104a48a107133a57521027c15c538f750c9e9131d619c2d28ccc90f192104324a10b22ecc683d17443d81)
(br 91
(k 9 30 0xd347d211334e4949272565549d824e85859a56638639b60c7464eb50431c9095e1193bcbb0bb44c9e85793b13a4845984fa3e1f45688932244ce114123e4ec4f4e14dc44ca11330a29268f857145284368998b623e3e8a511f14144caf0c0a7a4e47793758c9588d33c2724ac8f89d504234ad13e43c1c9721ce5f849d2b2f40ceac890a9a55447d4527e49c9e890a524e423e43cb78f6498c89455944ecb997624234caf05147112653428ae242c938bb15e1888d0e32522729d8ef2ca3ad4104797e23e7187321e2b4e718527a2b4bd0e71de242759391c2535370ac97a38456890aea534a1038830a3e5f9950bf4ec2fd272ca234708931422bc9d0738938b6388bd11a5148794d15a5ca860e14f4949190950ba21649c958935d4368bd252574a2a4228ab2893af223e232a6ae229a604438731c44653932426e9092b2aa4f4a1927117384112718fa31c529470e333c4694111e27c5b0872b44ccbf031c5b38cef0ad12b16c67867296398648db50c93a3e17e45829c5fa3e324339391c249ca30bf43c2fcf71412bc4ac579d60f621c8f89d12a2ac3f87799e3dca18af19d4cc878ba9d649c3247112127aa68719b6508484e31162ac6d9451425549c94325243c9e92739c36c9395d22e47cda93728a28c95a260e211444c7b24227c0e638a1613e2e94107b28a47c4793d15e284438e10ba504ad14e2344ac891ce49831d1f1474cc9391319e4e48b90f2565c8a296515e2943e97122a2244ad752ba5049b8aeb3a5f4da8c730a2e48c9392f55713928a4f499)
(br 94
(k 7 24 0x57146c88811424844484790229c579891724a49c89950c2c91e0b26390f0e65f42d88b2525242514322423c690f204f244611372824a521143054514a1050a8a5f53d2b41320a4a293d08222450922484a08da0871425687d2e21444514a1712b44ac568af2ca0f54127a574649592524e44c85188a164188510821a981)
(br 86
(k 9 33 0x40c5d44c93f30227cbc84c8e2638c91753845d8ba8b789f89b53c69a424dc9c8892f248c34d1921e1a6858649d619e0c747c8593b48447cd322e51c204c926e4e44855b21e224bc92338c34cbb1272664dc8799d27660464a26a6831d391c244c8f8811262cc64aaa28213248a2a13e0b3a666399e15e718a711219e4e8611262644688faaa26e8a88139c454504711c25f8c08ef2843c8811a65ecaa8991261ad331164ecb190b1d619e0f64e9664fc4dcbb21e2428c8951374e40685084a6f45f915256a4833c47d371223dc9d88f9de324758a10cf18e578e724e4e54d09d464de8579266348a88b0e323243c4d8ef1426f47598d2765192b14e2fc89aae142234694c9282034698bf2ae204a4a7a1c6948c88c927a554535792821a45d8a129222e47ce125227e90a8a0e12345253b0e64f44e89d9921c65247793323229d1f1392424f43c95e15328e40c77902698c88d32643849087f1363acaf9192de1a62929090f5142fc5b14649c9c94d2a62bc9f020618c8d27a4085b2fc16c991362bc674c908e30821cef24c06247cbf1c43ace71394a449c998d30872343f8a31363ac21caf2a613a708935042ec910b324250a8608131c504cf13a244a188912924c2c83911a1e4b9)
(k 8 32 0x2ec7185993b14e20639c8f0bb38cb79452521c434823c948ab19e504b334c9b89991720649ca090f36214e26c3e89f0554a2b2248a06959651b52fa5fca08ef3843d9221c44387f36249c478611360744684112a1f46926e5e423428d2b16623cbc8ef52448c94917232c0845c8c9672ae26c4793712a4885b24e524948e73029e89992b29243c70ae263a7217640829e42ca340c9f9172264f4a499930243c918e11991a4b79452524dc28c28d434ecbf1031a639d1f11f0a52fd2106d0a4a6e7095e2822eca68309811de44c9192929a36c4f94a43c4891f1260e4288792e438ca101c447ae23853914251438d2107a47c5787d0d26489d))))))))
(br 138
(br 74
(br 99
(k 9 29 0x32446ce725642cac92d5c4839032c2bf89c8e70f6558978c924c1f46b8739221149788f2aa276498c928c24c818a310e39c990a31d65b82457f1326b4d093b19239c6926e3bc8592b1b626449953554ac94320e4bc5b539022174b288d8912724b48188715e24c2d21a20e2645bac22a634843b422086d8871922b51d11a086aca11d5559d049aaa9592f0b723cc497115615e9f95d5844ac5915a4ec2bc349222a62451f1577545c4e716546461087156938af85f94638c778ab2b64644e56112324ea7857a6e1832dcafa8623e6752f0db0512dc3107390e5687791f1754642dd6120624c2b447cb7234a990d08720624c711a40e25b85bae26a4b0a5a0f62343492f12659c5ba0e16e21c1c4168f615e498648ba0e61c4558e728c112558692441cc6d891126478594a34344e48d0711444e4ba8c205a234ad0ad0d24ea76a089c9a10b7474b898923e4ac869911126148380d2baa8227e5cc31584938a313f3a44349f8b991eb281899d2645047489cacaac8748d712b3dc8399d0d223a7794712b21c51d370e948c938c8a3e0ba1a420c611925b838d2726e4790b0afa6649c5f946aa85053b574e114113260c8b89cae222e6b87b2aa2828393b0621645682e97639d49)
(k 9 29 0x8d92714604c906106a08712c23acb70b225c8e88f9ae16e5583d9de6985852b55c2dc9d95a2dc519ae38c468310a247ca99231c24ec8c95923a1645694127e36c9317b40ca48a091b15f1fc418b31d67383ac6996e48c738870599a66d8469411065582c93215653c56aae2829388b8b754caf12211b07124c71946266bf9270b71a45c47b12745c1cc35c7d1061ec57956206758e9051956488ad0710b711c5585b26e4386b83d8a25749d8398d2468718b71d25c44391b34cbb05daaa4b43f8911462bcab95d2362cc5644505d1a6384598d22867180bc5da9e38d790e95248394213b2dc8d8709662ec818ab0e359438c9314613241c518b739c39ca0885afe6b8738f713a4dc5587b10e35ca189120e4bc478a30d2674819d625e2dc6ba5a1c21a48d0a0a3e4ac8b92d1325e456a4e05d684a13244e49782d96e0e26497f02e8b63d8a082da0eab816cb70db41c95883a722ec6487b0d40fa5b8fe11e4687088395e4c85bae216e1c67395a21a16ca49d61c621a7394911e2347094620e28c649271271ec6b8ad23a2bc9794906225e7381890d13246a3e0ad23c4e8a32761467190d1ce282558c940cbf))
(br 34
(br 116
(k 9 30 0x1565d88385731c36cbf19e25e17dc50bf2cc33d7d14917d31c778b31428189b9332763bc8d91325618e3bd0305b34c31c5d92605724c9b07d0be8fae228a23e4995d11b39c6152d7042765f95d6b46744982e4931bf4b421c5fa86b0849b622e2ad97d23ec4927204c888e81425d8cf09bae22f88b9a6408790812a69d8af0a12e493a926243385f04a5744ccb911a508999a61ae1f4790e6276b884e9661ae368b297e1a65784217217c5113331c2c8aeb52024beb4223a5b9192721044b4126b093a4ec558cf0fe6b4be96d097ac2ae94728a1e419c810a147440c5091a11a288598bf5248c810a722aa204b919d2921345084b3426448c939174698591842cc45c11eaaa06639450b34ec5842d99e1741b68193609f5849d97e25a8e8311372064ec7b91b1562ec838792bc4ed1f0d317933cd0942096b125e49d8a135a5c46d23a15e3085d2dc16c22eb089a34c8f85935240c778fa18e106518468cf2cc1b4b708d41c5583693e26c5e4b08b70625b4559071363e84f88756c21c23cf72da1fc2e9769c9c21a620c598cc8b249c7387096e4644d8bf28a24c558bb00852d384da90b1ce3bcc49c10b234cbc94930a464b697d28a3e8aa9455c40b23e8ba2748eab2039c8728c898d30e733c34c3f06217444c419261ce28cab0c723242c8991d0934cc9b0731191de3e97623224cb35c431c8f9071b633ca394327e49c9793717e4655d1724b471)
(br 64
(k 7 22 0xc931d1b1ce14f5052f0b61a46d0292c28394901a284d08e112f23217e2f8478bf1ae26c2a6b08712ec674e70f617e8b85f9c2b3851870976718519a612d23c4b8870d224c3894529226d675847199e0475851b0e318e3265f9560bb1c53b0a0a364bc8399214525a1e42f9765948d9b12aa5242365d9b128a4744b9073843888728433c63ae22e81f4679291c25242f8e72762e8d70cf284418b31922e43c8b0ae24689d)
(br 176
(k 9 25 0x7583bc7587d4649b8af2267789718e4dc4685da9e1464f8eb09b45c57ace11e2ec4b91726e2bc5f08d18413e24c8f11a44c598af35c26e6b8af0f650850a3a9794912f1260ae5e8a10c735c55a5617a21613e7b87f1664bc758bb1671f4468a128c35d370bd2bc4dd5b22e0c717a2ec3f88d0ba23ca305e14c2b89d3bd430c738c28436c7190310331cbb13611a59833c672e44e4610ab26e3ac6da3a2728c870a5619e2bcd70ef1423ac6d91906bafaa08a0a261843bd2b2f428c4983391e2844b8d71c450c24d192261c45090325641a361d61bb106b399313e1c4898cf1565189d3520c45783d8be5f82fc6d04191b3849c91e4742f49712d5944f89d12613a24c5991d0a21a49c8ef10463ce301a4b28931443e85d2f4c6a3225a9581f5410c41c22fc678da25c4e87095e2e44984210623c4989d06d2bc9b84d0123222586723a2721285d08f1a450cb31842bc27eb2a82468348cf02135c719552841cc20cc705a1043f85f06d35c5d8310fa3ac8d8b912e1a45084999e3889b8a39d65041cc469de54c3849f27245c638a09ee14228c7b8ae142388959661de8e8cb99e25644cdb12b38c27c6b95513a2348e8ef2fd572dc0be6392b0bf08f4b46793e2063084f92651cb9895a9217e5782fc8b8af17c8310311a2aca48af07411e00e7088359cbd06703a8e85f84397a17a7096e0572f4419420a117e2e821ca314727c478fa0a333c6d88717e23c9c91a11a1cc4d8a20fa5c89d2ec0da2f85d16e1f44683108f2f4518e112b29245c8e92f226184349422ae388188644610bace8208fa53d2d35d07)
(br 78
(k 0 0 0x0)
(br 94
(k 6 28 0x59c36d191720a25192d28a7042e971052565390420d41887d061624564e10758694e43eb3a44ce09b525a634bd9532862fcc2989504ac971256574a28110820d4b71391e4a48a1)
(br 54
(k 9 34 0x4784f91d1cc5581f90621c25e63a36236778519b6638b32c6024299c50320e4148670824b4a391d0966786904b99e3e81ce5198e4d826c3e86931d0705b09f20e6797211e2346784d07124c4d8a21de5783887189b20e6386113920c33c89992c488c827647ca798e2ac7594652c28d5327e45d392b2126959370f244c57ae21666b845d7134c41c4f8a30be38c5597e10e11e2fc9f28619c6991b1ae33c348ba0831669c87d1720d46990717e1ce6b81fa861269788b83f17233c6baae1060e29c8cf17e51c95a7607339c7591f324088b293b28218c2b8a38e719218c970321e41c46b8731de45ca98cf24c1489a0e411b5c47314121c3088d17e0ce5c8a2023cc928a26a8234c55ab217e126b88ba1432721dec8a825e48c85f85a044738d74b439cc48bf1a642c9692706a27c838419922d8105390a233caf09c8823496e19212d2dc3d82e24f89a3e85f03f2ac39cd717124c20c4b1c409a4f82d22e03e678478ce4ac2f8ab09f0fc1c8790b61446b86b9261ae2eb222345784213b464b29b123a5748d8b2b3ad08634a29655e45f94125a6142095d2b2256c89c2524674a1)
(k 9 31 0xa32ec649c51c4a192f0135392344d9c220c134b30c4a5e5f88f83c942e089c87132226c508bf232d883886217e464968af25e50c7096e3220e123c4daf2464388d22e4206bc9550e3594c881ce51873966384468438e72dd391572dc4f9465bc3c93717623c4d8e32a623469aaa2ae898aa97e2bc2dae20e74e52903229cae2614e091931d590cf2845c819e4e4759591c4b711b31c5d8b917e36c8185b2864bc34a8a3e846d712324e46d91d1062cc578b90d250c978c49c2308578a205e59d4e45098d384c295d2da044209c1172145624be9652ba0c4b8b220ba30851232085a102aabc98d1795b44d88715e10539384389850c7514be8512b2704175910c22ec5f8b92324b4aea0e5246442863bcbb07e1c65f94631c4704721c5f99105225ce292d1396750708f24c1f45b093184104af0a32cc4e43e9562e4514c90410c76448d1a9126286718b91390c74a4938948fa4b4aea0e2b297838afac483245d8ba2cc5c847ca32aa36d3905c8e718e0fc870d21746715e33a23cab15523266cb894b22658c8e88319233c598b924d1b0645d50fa4689b15617e0863e8e21763483889b33c174c91720711f4b303e8e21a48f1ec11e5d90b0cf38cc291b11f55447cd312f4dc4fd130ef28a6b94306ba721c50713f2fc13e389b60e317e33d1f25e4b4a1b1211e234b308717e11a46ca29b6574235530db1a42ecef07111a67829134184b92dc5544e447d45174e10690bb16e0e327225ccea0e4649f1f44988d1c21880e24785197e2bc6984d99211e5b8ba46416483172252348e10340822e5912ca28836c17e478838b725c7d0731ec25c6705d19e2ac2b85f1921ec4194623ec48611c4468af07e0e24985b1651447084204fcbf35c5d15e4643d8cf1662e441809a518b7032438ab0620a42fd5920e1ec4684388216c18e2dcd72724645d15e2e47d06b8e2104590b91442fc6113f11a6486a52541)))))))
(br 26
(br 112
(k 9 26 0xa62261a62cc0bc8fa721426ba5e9793912e16c2887b0b21ccc890d0965e8148532ec8f0a11041ae4e5372264345d8812865541e4c91a91849b05329c6a48d825e9b8eb23c468972262fe6bac23262d91f276272595792aa104508fa27233c9d9412962466d9c628a14c47cdb2264192b0cf17a13931c0da7797a216b18778b634c434cf1672829786796635d611925e42f4479262c2129584bb2844a4bf05d09311e2044e52f584559a94b46753b1610ef192a088d272ba88d8509de50c859c651855855c8fa722d8590324dc4382c97a17eb18204bd276a3831d79136204ac9922c6c886494217a2fc9787919e11a648a12bc2f48f95327618ed48cf0b232450a560572f48f9171362bc8992f35d0716107d0fe2cc439ae4aca985854120c46c7b12f2ec1757906d2826485103daaa3c96e0508fa5b841176234aa9070cf1ec4093a19e3522561b44189d91a9c98f31c8585844b16e25c408612cc4ac4187d21a5c48596115e5f95d0cf5645549d15532412c1104b514990bf09990629c8d13603320d531422562fc779660ce6782dc43a56978aa8f60811742c826a8a1fc519652b25d8aa86391a24c9692f35c2cab08fa11a11a164b328a1e4b284697e19ea98538f61842e89b0ef2063e8b293b2ac2acbb4e4284818b342ce9)
(br 160
(br 131
(k 8 20 0xba91e0c74e4830c920431d9108710233841a922ea20cb7063aea5c89c815cbd20d610648832fc434a316e102638b91c415c5f9063085d1d62bc5b8558e21066384188226c718fa27221c23cc9136678498438fa2ac01c8117a26c1841d2ba6b80daba8391842fd390ce2e46b841164574be8b09334b49d0c2ba84d17544c2e50314938cc485b2726a4c898d28a5545b859082568c49391921b4568811495848d0c907d2341f4710b7134204bd0b218820c6b91a1841845d02f89a2ac63a7228c35cb717a1c451)
(k 9 27 0x2ac0e25b8e723e34c638b319e25c4988135c2dc2dc1cd3f15e1192dc5d55c2dd0d2a640c11e3888720614cd489a6489693606728c9b90d29224c4097a2343244d88d12635c2dc7d1044e848c638af16ea184097e2864e85f8970b62348728a56836c970d723c2dc9311a08d2dc4d893104624c90e714740c42d3f2ba3bc9490e07135a47caeace2dc9f86ba1a40cb1abe2be6744695a03a2dc204c912635c59cad2f442c8191328a4dc1c50d3229da5e08224c5989b0fa18851823cc723e4b4579ae08d35c8f84121a38c8c99d0ba5b85b8e225e4d87b17a288478da6493f1b63bc3387f0a35fc23cb32a634c678af09a0439463ac6d1b634c7787f03335c610722e40c733c5f9463e83e97a1441343e91a2b418a7207108711a2b48697e50c8f08d14c6d8388ba35c2b49713a2ac5e8e30621045905b97a0e45984b0fe0fc2b8af09a18c648ad1260871b53911a27206728c6d0e617c4d84b0fe0fc318530ae2b4468820c4234510b21030f615c5b9461444089309a3881c45b85b97a35c3f85711f234578389264e5431ce06839c7d38c28c53d1f2162c28991913638c2dc6390334c5689c99214640ad62748304198e7544d8ab29644c4e4bd08f2726783e91a1345d4c90832325848684b11a5b82266488c9024789311a2e82dc5d15e6b83e86226631c718aea5e2dcd49910b25686b89798e4e8468e312658c3989b2aa1026b8bd14421c0da71a0618e1f4e702a0965b85b87e0c41f421cb71342888c8ba10433c9b13a35c7110d0833bc2f8b92b650c324b31362067184185b85f0a22ac71172464ae8bd47c204d70c72343245c92613b204ad28d1b))
(br 176
(k 9 28 0x1062ce8d90b1de13951c8d9462e428e9c97e2744a52f12e10d4e4cf10319e135570a325e338d711b0f628c718671062cc5c84d05a2364e9262522e5070834ac933a428c8311a3ad670a617e3d8268e2106478419320fa5550702e8d324c5f0c75c44a5471491666748994b1724649f92f1072f4a290b2aa6b89489797abe81d09338c14f0ccc72ae58c678bd28e35c0e8e32328d8958ef1722fc8b8cf14741c5e9531174b42fc1fce942c4ad2f0218ba274bb0e615541ce340c81071a0619340c1f497204468b917a0e22684105f16cbe862047926969372521344c94528e20cb708119e5948592f1d25143d92d1ae0d72dc968e30d741c8d9450813a42cc718a30f62dcb93521ae418678bd0e628a8d88f08217a7b8ab0f651cd31b434c5baaa10246c749760daac84093a1555d47102f8b72ae41c4bccf634368eb1ae2342f54928a1de0a62f82989619c718ac9d610869aaa2e9420730ba284948d713621c134931432f429c670a489a33c5f8bd25eba90203e1c85b0532dc4c93913a104ad09311a25a26c731722f41284688f15621c3d8e305c9028d93920e28c4d8ce11a418ca96525a264538b92b2524468bf27426c5b16e2881085b91a57817a558b71b648c8193707d1022dc839192aa4dcc707e33c7b0a20f64982b457ace38cbe83d8be5540a99d17e15ac4856a562dc4392d2ca4c85f8e20812f48189319c38c3d82117e4b45b86d2ca21c478710fa2e86989a1072f48192d1261c45145795a9785f92d1262dc524bd1a646d0b0838b71d225c7d0ba2b820c5690b286a48b92aa6749792916e2fc9693a1562dc2f45d28416e15b24c8f4bc918e9216166a491b1460e620c4387d0398d34bcb28a316cb88514b419cbd0812b4634a135c61)
(k 9 47 0xc70bf554338d71348f92b3825945789b13a1f45587b02a0c4b685d8a2af24ac188d319e704578ba2aa47cb68315741c9d22f46488f21a2e4d499d28615a07388731c3e8db0a620c3d86715642c4d9021e45fc5095d27e5148692713a5d82ccaa90242c6d15e1ae5c849a86176699d223c71a922922c84ec5e95a8385c9456440e701a5095a9488f849a56c4846894b425b8c88791048c86445d4b4256d0a5e19eac808d31cda8b8a562fc3c87d24e42ce9204c485d33a41ca192f1a62dc5e90d1726a4b6859192594bc919082644969595d43a4a49320c73a45f8a21422dc748c24e401fa7226c3f9892ccaa88128e3bc0da21c990ae28c464eb1364784e49920628c2dc730ba0c44b8810c926cbf0499928589c8ce17e268830990ef28c89877a062cca990b1365ac6d8cf12e2047d07327442c47d3935c1dea2895a065748990b2321362e84d8bf5545186d10b2dc42d590312cc269d205223c40c594e71f4aa92925a5d82a68c9ce5548192b1473ac8b9130a298e45c678a7aaa64863aba1235149d1172dc778738e30fa6d855d2b1761f5292162326ba36b894325e41c71))))
(br 64
(k 0 0 0x0)
(br 18
(br 112
(k 8 23 0x7d2445986390e49c3f9461556a4b086b1264c83e8a329c135071412bc3c8868f60cf2448f08f0ab1f49f12b04b0b69d8af13e28cbf0c715e19e479ae0bf594819752aa2bc5389b30a104c901463582d0729c8630f22ac3d81509f3a42ca0624c579761032346b9071924ec5ed1f08d1041f47b0d3164c88af1a423e12c6d24e28c3253b15e23e538992dc13e17c558bb122818af2f21349d89306b1442c8c916e1880a24790d14e2fc6b81565185191e9c8310d23eac22723d8b081a10416c1d24e1843c93b2f4d29d52f2574de98d2da6a4d69652b2324e287b0b2244585453621a4ba879084a10a70fa1a41f4bd051a72d48818be1469d8d323e146c882699e18e838af0a3236648b09421422c8d717e15e126538bf1427484985d9425b83a4591224c85e8b086647c838438be28a4693b16e184368bc8d20d2718348bd0c20e88594211a7489923c5d)
(br 160
(br 86
(k 7 23 0xc917634c5793708e47c8c82927639c38c2fc6799239c6993b40c1842108d0c426c0a48d13e1ae498ba0ba2c85d9220438e22345f8ba4a4c70310e424630a9206791a2687b27651494839232164ce91e07f2fc858c70b635c7589311e26c518830f6674308712e447c489272ba54c9f91926e44c838ef15e2e4698cf17e0e21cc739ae23ca485a216164bd)
(k 9 28 0xfe21c13e8391b05120c2d84349f13427cb70bf17c27c930c71f44d827c6792f09f39c2d12636c4d8ab2446d09316420c14cc70ab2fc1f91d17217e5b8591ae11c611070c43480fc838da17a1c4830cf2bc5d83893e01417a20c911340e63896e07305a3692609a1c46905b9064684887220e4dd4909f0c40268dab08a320c20c910be234a491d1ae2ac3d8a207b3245908d17a0661c4910bd1ec7193b16e0e42c972108290bd1b63241366390e0fa4f883873946524bb16735c5789311a0c221c3d8512924fc7796328e1f48189b1b60e25d85d92627c1ec438db2445d5711072ac2164bc910fa21c348c90b60a45197a4785187b23a2ecd303248f1842c8838a31c45583113e17c7197e0e30ef35c8f21a0d723d4728a624c896123a2344985e97607e4f8312dc5d0698349063e8cf05216c2685f1ae13e5f8930a23245b89b10411e1466381d20c2fc838b226c268d319e0a25b8698d20ef28c4791923e0a423c692f421c34b1e15523d3708317a4981a44b17428c5b89335c36c7b97633a134c913e31c6487f0d64741f93f1b64385193e54c6986499e35c18cbb016a065c86488726c27c0da4382399e2765f85a26c7d04f8da2d886838d9d47c9b89b2ac2324792f20e34c6b8b91362ec930758db17621c6b87d2a64784f9062e4b71530fa348e211e1765c8a326e1b42e83923e1f42dc291921ecb28308d24682f40d64388331c2f8931561c40a6419921924f8da35c5d82893710e28a648ab17432439c418bb2fa3ac77a32167174d715738c28c9b06c1342f48f0a418e33cbd1de38c6b86b13e174146ce9072ac7d11a4881ec9b1061f41743d922234310bf18e4649b88da3e23e8e82b89f41c27ccf0468b65d84348d3240e6418e717c28c739ae14609a469721643224f8d20a21463e93605a1b47103e9461b46388197e0b64d8718691ec7f04f8fa17c6d8510870e731c3193f0fe4189b2441b49310539))
(br 176
(k 9 25 0xd22b4bd05197610e5f8d718e2e4508e20621a48d05213e1365d92f2361ee51976564aa86b8da34ca123a1762591905f2b41ecaf0a138c5f8ba0e435c5d8a21030b45c8c717e5245783917a1444106d0d70f62ec5688b846a663dc7309f1f4438348e2509390a10a455c2d0720e22085e9060da2896e0ab234e907d0bf27c9905d02d2b4268690721445f87d0bb17e1c62e91d07d36c31c6d1660e421c5117212d0315e524468bd1fc2342dc638269d25685108e1c64c8151561a6ce96505d2f4134870368fe21c868ab1260bc2f8e30e64d8a484d0be478598d216e3882aca317a3e83697217a08716e2653915a63856a9217a16ca30bd41c578579d217a5c9060db1f4b190b08221ca487123634c4d8cf1662b4748a30932e45e9ae18d0694ac839c510654c15cbd0b7555292fa3a45c945292508468e90c641c3881993215e3d88711e11e6b8e316e5f8c206d8be97a51d390db5549b86644ca28ef20e08e23c3e88711a17a568a716646c2f48308f2e431d5504d074c4ace106144690ad17c11a11a3588f106638db13e26e8b8b3a0e0be52cef0b391a41ccf16719e2e49188e0d2564978471725982f90717a33cab0c71462565d8a71d6176778b31062ac2ec5c923234264e91b642c8bafa81818e95a062567b90b1d636c31d070c2abe5cd430711a49ba3a0fa074388ad11a25eb386935c22e8d92338c4649b9031762ac7193f1b62f49795e0ef1ae5d8a71ee2bc758e31465f4598b928491)
(br 131
(k 5 19 0x5394515a574949550fa5f48c85ca921d2645590bd6246d8c717e3244a4488e251c8e899)
(k 9 32 0x11b23244cac86b1de5d4ae91713327640c5c9d22b4858d7063c9b8fa21c2689b8ba638639ae58c8582646d2cc0ba558931ae33c518832ec134c90e705726439c6310e174288290d6082174bf9761de264a384c84cafea291d2aa8195d08f1321f85b87489d85a5547d25210e7389b2ba2686d89902d18e4382e9561ce5b8718a226c1f95d2528d84c96616e46cc911d0b228c8f91916e2449308e94747c8b9551ce34c8589d95f21635ca5a3626c2fc46d1f44c2ea5953925642caea3240c19e27c1f82a7482689b4dc1344c82d11e3a4b31b4712360c4738430b621628c4d23a4a464cd71a62ec3246b9264ec2f88d96d23239c4f99e0ba5b849aba0cf46c9c9551a6a98e20732dc610593a44795a11b644519550ba126bc8639d22bc649a92357111d12b4ec5688f047b228f9132da264ae93704eccf52d45192d0829e1268d97313623e698ab97e16e4c9c10b7174258e355465d474dcc49651c656c7793f2ae4ac4992908f8e29d85f8388ba8e97d4e423623ea39ce3dc7792b1268c83891917eb6845d392324ec8e91b09c98e38c36c8fa3642ca31030c42645b1132369484f89612244c2dcd71662fc6d89b072308af1f41c49d8e32520e247d1b232ae8948738c946c4c89f2321222fc5188f07216424c5d16e26e4f9292569c84b1d256ae22e4d0927674348568be8d7147594d089b3522e45694521a21aba856a569c95322e6249b8c92ba5648597a0d34a4679652b27145d9b133a1f4388349590d34a4678ba2e4564bd1925d4a105d524091b129c9550a24ec85b2220638c9b9271de4fca9af21a44e4bd2320e9085491b634c2843a4c75645f8c916e51c8e85cd912b24ed29132a18ce823cba8710ef11c469226b44e51908714234828b3a342b686854517a5d49591323256caba362b2b282e88d0c20e45c8d71a67489588d6245f8c495a312ae8b70ad4a59123a2652f)))))
(br 112
(k 8 23 0x1066388238c0882d031a063e86d15644c6490d04c9b659c5e89306733c6a4eb1ae0fa20c448872ac6491306722e33c4491338d0709c88233e36c439452663ac63a0e44d1b17611a17e9c8ab0320342886d1220840d63680ccbd1c621c868fa2722085583a2cc0b6638190da19c8d58448d7927614716c8592f07e4ec109320e64984f8439de20c758db1ae34c9d9125183e84d4dc4b8870e628c2d8b0af25145d11f10e498c917627cc482e8d20ba21ca7041264584b304d15e4ec8f84120e4184b47d0820fa2ea725b8268cf0d217a28a554b7174468b31922eca10610aa8823e86b1ae3245d89b03a144369791426444493a15e28ca290d04382e86631e9da72112135451394dcae84dc6310e9698e27211a3696627e2724683a2842726393f12e28c778db2ba514b712d0c24e84486389d21c488d70bf20c9685785d24c2064693e284174b755413e97a2613e134174912ece9)
(br 160
(br 91
(k 8 25 0x17a1cc15e3387d4e4438145391741f51d1d627c5d82889310e0ec869ae1aec481905d1c633c638bb0ce16c418970fa388b30398498870b62ec8582f134711d65d45e82303235c579921061c46905110624cb90af23e4683fa0e2e47182697e4683e95e6742ec930af2241fd6109311ab282e87d55c418a30fe3ac7186326e35c5fa7233c5c8b310c24c469611728e84488719c18c9f0949127386b8a232413e3e97a2081a4b08bf1c6468891ce18c4f92d0da2e44b8510e40f627c7127400d4fce30ba3bc6b854cc924c5d84699e2e423439112084698eb18e2f44e95a17e11a3f8831664644b86305d1c4498cf17a22431)
(k 9 28 0x4ec7189f236388af24e2ec6b86ba86226d4889b262369782d9724ec5e89798e12e5f82e87113e17a298b90721641891225e59c6382da264886789123e4eca48d31920d26385d31a0365f86b8bf14c5852f234ad0568e238c3dccf11236c5f8c92741742442d1b40ba578ef19e21c7d0972722764688318431c7186d8da28840d2f2ba54c678bb1064347189d1b6be81980b63e98e1cc4b8ba1845f81d27613e5e81699e24c5c89c86d8cf0fa638890324bc4989f17e368b30ef19e36ca189f0ae18c39051034648ad05999236c698cf0a22ec5f8b91ae0ba4f89306b8e62e46395a1921442b8631a624c5d8d70c24345f8ce07b20c4b89b16c29e4646990e27c5c9430c616c50cdb1f47102e8824ec5845f49da725744d01a2b46b8930c7594585492342343246d1262b44d83e91218c2881f8ba5f48c96117208738c779190ba4f8288778c25e88da261762cc8f8c90bb2e44d8ad2ba44d2f244a30489460346b8bb15e2364b8890a61643884d07127c2363685d32428c930911a42c224c4f81f07638ca32342f4310bf172146448d70d22889d0532b4210bd03895324e33cc71b66c48980ea5258c4383e9720362fa33c6d1922fa5e87d01d15f3ad7515350d3901ab382f49112620c6483f11f1741d69c95e2e639cbf2ba18e4b86da4e2065f4488bb31a4fcc2927127554a495d6753b08990d1b64a42441747d2f44985c90eb391b6242fc17e208c70bf324a38cf2b29c95d2ea0341086906227248949172468bf9271ce1846782117e1a49d05c8b986b2a64a58f1ae252338678e24cc5f80eac631e8689d0cf2bd67236b082a6b3a261ac5f89d9460e2a389d8ba0844895a19e36c36c9398e4dc4b8870db2ec2ed890c939c33caf38d07))
(br 176
(k 9 27 0x11220e5e8cf0da0b60cc7d09b1de5c8959c61465983f82b8871723d90608d17ab383325e2ac438af2fc59c24ca30666b844a8655d0b2ea57c8b825cbd4bca987b0d724cb284dc5d12657835c894743482691a17e15c9f8c70fe11a779060a20f654c8593725a5e972112234238bf05e474b29891062e41c86910424cb32dc2725789c8db40c288931127486395515e4a46b816a5a1a44981c8824e86b8c720e2fc24c8312d26c5c85b8fa1462fc3d8d315617e97a0605b2dc9d0c71ae36d1b10d1266783e8d210e1045191b2cc7107197e0678fa5f8e25f41c4c713e08438c3906724c2884987d2dc26cbd15e4c846c6b08193225cb99472363e81d1721886b89d1ee38c518498b940c24c990cf5ccad0a304d8a732e63d67326638b399e1063d8a1aaa44c33d3706913216c8c913326236498db2cc2cc5709911b0ccaf0678662f4ab02248731c9b8b319344c859d20b311a1981d1191eceb1710a331c8586917a1c4599ae1d22f459d1b2e44e41de42cc731250d6725e44cae95a0fa4741f4b941c554ac92d1434e4838a338c9108592f684a39232e61840484110e474b285e81b4670b728c9f91b2c62e85195a31e3fa522523881843f86d1a4b30d089a18420aba2ca2ba94aaa17aa4883ab20af33ce91292e4a1)
(k 9 34 0x1d20f60847d1ae0e4c49450c71462e89d9c605d31c5d95e3123123ea360725c838d890721746113909a175684611ae2ec5105d1a42e5070e918e2e45994e11a33c6b8b92ba654bc9192b42722651b12b3a41082d25a07d31c0894618e2cc610a20e92349b91b0a20fc498871340e8748a30d64645d92d0fe5384c8638ba4d88f8e32764b49f8971ae1441f87f15e4183a48726e448518438439d20a24c88d31c3a55f11f35c8984c8a32ac2e90b1b4234c90590591326386326e35c8981d0592ec8c85d05a224ad05fc6d09b0664c98e1d2399290cf2ac64819d672b45fc2e9751b6594c89592f22ec8c867a4671825a5a0c71767491326e4a53b05d6542ce6387499e55c3f8c912e074718891792b55300d0fa2657d0c20ef16747c7182ba569c95d2aa4a4899461323a4b30639061f45689b17618e3f8b322638c6989d8b328e678aaaba1668b8738ad35c28cef0e70ba8e86485d4a51b1c4a4ae2252554a29490c2674648d0aea2e4a1022413e368368e624c4382e8d62cd39226252aeae22ba7489909c91f1cc4e4871ce568738a22721fceb09c89920c5c48712e3e857d392a6434899072322b4bab622e4712861a446831c778db17634c47cd70e74dc1cce912910e2b48f97e1a47120e50c4690d1c62e49caaa0bad0844c264cf17e624738c71923880ba8e94722e44c839432f24dc47d7f25e4a4710721443093921a6b8b911a68434a8a5b82c62720bca30b645c85b22284910995146450705d2b4ae90d16e4a4a497a020a8a2dc3a4d70fe0744b1762aaa98515c4758168d746c6742113649c5c82099e17e569990ab9530b52902d5e40fa1ec4989b03a20c108cf5c4612321ae969591c4a192f20e234d08691920e49d)))))))))
(br 98
(br 116
(br 160
(k 8 26 0xcf11318e19e4788313e26c598ab8b6254919b62fc4e455a72514d59a132e58c5e9832566d93304d48c22d3d0c755416c9fa8e17a4d86da2630a8e831d3b2ed07095a0e5f4594ab8bec684dc5ca3e2f50b09552457420e0b4db5ccda87113923a22c1f8831765c883961286524a98b91ac908b31a651d2d15e07a136368d31662ec2ec6992a11252822cb08972f41890b26e0f43694723a3e83689a19e5c813e698a347c858b30f617c71123216be9ee13e07317c63823c454ec9309a22447c3d071184a485b2c207320c9589f26e1ec2d8c71b41b4af0871262ec3d92a12b5d41283d30a1b4c691d0725141889f0df95625a9d95e1747d11d22642c8d92b12e1149d91f15e0fa559720c225c579471462ec4789f09f2e41897a12e224b38c70b6574c6846d2b1b40e85f24e28e579495f427c678b911225a27c958d32c24dca28bf2922bc2d90e0ba3e91627a0cf5ccab93b24c23c951161f4578bd294ef)
(k 9 30 0x5b514ae95507e24d610778898b62bc8192723c959b114f47c4989d8db2163dc678e625a1cd1d0f708745c5783da3e2061e89793e51c8e85f1321763e89531c36c6452d25628c4b52723a9cab201691e26c39a8654c4790720648d611612252d21610e1ed1d26e1f44f8990b22944bb42488391561035141e89523214e23c9ba3e31c28a40c9922e31c7d0a54e41463987b272224931451b414743c9b8ef22621e6788fa3a11633d5714f21ebfa8a45c11eb695d27650c48d450ab474b797d1034ac4ad5314f4dd39059d1f674aa85f226ac8e211e19e6395eb881452d4f45e9490166bb859aa624c51ca189b29e2a69589626e918558ef42c4dc350c1a7667a8a6757110b052aa65dc3d94f07b8dab09674ec4f842d3b51d5d07310e9692f04996121636d4333a5b49b83915e8e877a7a0a2255494844e410e26d7114a2ac4786d0fa1748e96f484cc97d132554a493d2c2c084ad2117a1743e8af27240c8c9651214f44c83946c2543384790f2645782e97a2c23f97d0f210e3684b4ab1f4a385791f07a1e43ea3a10e4884a88a0bd2652f04ca7623a578672262ec478731361b64884c91659c2f836afa0da2294728a5541c8f610e2448e89a1c461028922524b9))
(br 131
(br 176
(br 56
(k 8 28 0x27aa98e312a3dca5943272504aa9372464cca290d23a4bc38cc706053d54c3d89f29608e9c93328e2ae91891a5e1268e9460d736c63a2e2fc13e1ec3491d284a084d28a5d827249a52504998e30f645c638bf28e4bceb0eb0be1ae4742baa65b43d9331291447192305f16c4f94528255835c570d21ae8e8cf26427247433d4128a4f49784d24c5289f1720d21266b84d31e3ac5c93755c2aa9491d28a1c64c8691cc24c911121f43112312913ecd97713d1a4a585fd29504ac8918b9474116dba561c64ad0f1234bc1a5334b421e498958ce21e48ca08eb0be2d8878cf21c3d91727e156778f71410f62448792323c1466da5a1d65f88795f17e3482443392616c999230f6122718eb31c4b43bc9321e07a3492b11618e188911ee0f6478a12ed3b0aa88e9929c88ea5a23a22e9e8cf2da28c3992b5645f4aca1a12203e4f46951503)
(k 9 24 0x1260cf1a4308871ec23a3081ec692452d0bf5cc10e4995e25a184ab0210c25181092e1550612ed4127e0848b9590890da25a1c8338d24883d8212bc2bc7f0610936745d16c36d8104492627c2285d08b0c2678ab40c40c7792b1222ec9f85592a57c2691707b13f5045190e0a72442e93e1462ec8b8ab19e04493324a18f62e49f97f32a5649195327a33c2ac3da5a28c1ed0305d24cc081a07b4e452848a76348ab11725e64826aa60e448c36d1b504276a7abe0db46d951844b44899e1563f83d86940c33c9f045a2eac89323c1561ae33855a46458c72664bc48c63ace4b41845047d08222453a7606719e8d9174ac0fa1097211b1a4448a74341fc4dd1b2ce0349691e2ba4e5192f41129d82e86924c6752d19e5b4c293d17a9484590328a1ae2e89707a0c23d92d0358c228c948a72f40f4678fa2065583484227c499320890ce5e91d07b1263486787b1747189509a1141672448b8ab17229c3398112a4a47b1b4085930911ee474518db1722942f89525605d1ec671322ec53a760c233aa090e042be821c9943c1924c8e6288268518691044b80d0a5144d29790422243103246d6741b4958671840a83d13b2f44e5810ab084ca89908743ca28a51761341886a07b1a44b46109e8d20648f13e06d26c2110f22c4f4eb13d54c0f610aba43446cac92d2762ac958d71a1085450398d28e819c7b0c25181cc6d2541883690d146474910fe2524f46d92b1d62446b92d23a15c1f82f0fe1cc0c8870621841ec41224a1))
(k 9 40 0x2ea2ba1175759b0d63bc5650d19b0e466c152a63369384991f1d643c4fb6a24eb3806a6646c1a5234e4d691912e0da04f92f47c3d91d28a168cf04203f0c45f8951762ac2c87b10e0d4a50bf1a41e82d8fa05447c4d03f1472ad2d08d8bebe8df8db19e5544393f1766a4be90d71447c9e88a3881d01f8e21263487b15623e2292d14a4581a4c710e322678ab17e06a959194ec12636b3a1de578518be8db4ec3994508d85598e388d713e4fc979193563bca286924c5155718d474a989d92b4b44ed33167256918ae90d2aa54ca29d60eb2ec8d9530db28c7781f48735c6483d1452fc8689a1762ac24c4387b4eca99c61464ac9b26e10e0f65595e23232e388ba89a604968ef21a156958c8ada28a208af33d390ba87d2da6048ca722ce184892fa28a2453b062114349b1087104da9852f5410ac92d27a388bd08a4348e99d2840ef5143495506d12633247c711452a64348fb222248e8a50fa2bab69814e423ed88422bc5e8cea5a4f5410f2948c8b1a24cbd8ef27e23c8194b1b633c8791324e615c52b231c7193723648c8b92f2a62822824dcab3024bc1f8870b228264947071272ac8cf22e4ecd49d15d4cc9bd1410bd44c4e46121e1e49f8cf17623d45185464d28226a08710b2464d49910f24e5754f448d7913d654d68a0a520c917640c57c93146388a0a7a6b49499d1750a327c50529352694c68a9a8a6b4410871848b9955546051d1744e4ac9320710d71762f86d2562454106a0bebe8baa76474538450891841741d14738cd08ac93243c51))
(br 141
(br 61
(k 9 25 0xa08a0aea174594a293d17649d3b2325541c6cea5248c3bd0b22e19ea385d9a60e26d8eb0e31de4ec5e8931d69c97d3bcaa94321a6143889b23254cc18e327a3ac38cdb12e4845045115e40cc70a714a26c3e8690971c44e43898e06a2f8184352bc831212826751d08f04799e3bc6d0fa6b45d91d2aa2bc4b91306d24c4a8438bd294254c907d45c33c1f9651364f48e9170e481867af2144509222724c8336779914f4174c712934cb284889ea064749da7250445c9d9652aeaa9230cf26ea38294ef4846cceb0d31234850d0a097aa783253d2425045394723a2841d92a282206a391d2463aca309317a28452d0328e26e5d82e86d1764dcb39a64cc3e8a52463ac4b8819365943bca70a52bcada5e26e8c8a985ea9e594ab92325e4748185094e2ccdb0aa91e2ec598ef1065bc8e94f1423245392115d4650b0a710e26e638a12ca55ca7877a9648c29e639a61de504a588714248c5d95e1c6a38eb50d61)
(k 9 33 0xbd007a389262acce8c92aa6b4a1175574e286121a46436d390720a7a7258c1a8bb21c1a4610ae49c9b957072084a38679921744b8af0af2ac6ba820111a48591308a24c3e8890ba5e8718a136214c4d93d38a2bc5ea52071674449031ae2f4878c91441453226a4d727a3248c97935a674ae91f0e210e26aea284818649260e25d90f4842445046da7243ca51324791d0c919e19233d3d1de4344487789e92143c648a0a1a33c4d8bb29e2249307119e55810a0627a184908892942249b8ab0d21fc3987d10e5e835c9490f1c64347794214290871282276289031431c653c778a728233c259262e84855d06a184879654644a459c6790e2545b53d1ae2f41228c830a7a3bcdb0bd40c55a720fa26c348678c25741747793d14e4649f9292f404a3494a0fa5582887d13c1363085114a1f43890e19e31c4891924c2ba2ac499654f45390d23235c8e92a4c843c778914f46b8e32064348c855a424a45e88c8a224c484212bd610958ef584458bb12250c9d88791e094869671c48f8c714e2829c9261e43e8a08ba18433c6b84ad1f29e21e4e46d0714bc4492314e42c5d9260fc33c6b8c20e45045d1413243c86d8fa1061c49121c0e2498912941574a45391323e4990d23217412894b22de836c778da29c8788b14a0e4948510f25e836c2117a09593d58444aba9490d28431d0304ad612ba555290a248c9d90312a2243e8a52ca42cd08bd0a11848f9196942f4ae87121a4bcd29792da504d09b14845845742453d23250c9393b22612621c5e85f2762ad1f1663ad4114114491843aaa0e28592114151c04231cef20c585031a129c29cc904d35c4ec3acc9285750951224ecd09910ba1f48683f0912f48c9130f24a48f932474a3))
(br 151
(k 9 26 0x52a32232898a71de10e0439a61de638910be25c2183d1663889b232498528f61fc07a3097a25a2f47d13f2fa47410a06b081f53b47c5141e98d0424b45997552419eb0a1a19f2069b94114144c1c54f0bf0fc3e826c7b1b64b91f14120644c6792951c47ca390d4e41fc25c5d0fa7785d85da8226c918f714a33c9c8c929e47c59917206b98684a0aea51d3d03527a6c40892d21a27d19071242878136238da08ea0871038b220841c9591341347d12a272528869195e44dcaf0878d2d083d92e1d6648a10a24881a43f26415e3acc70c73dc25d1727e35c4ec4c8d714e504db1b67b97d33e35c648872161b69d8599d651c4b8d34f4135210995241ec349421422329693e1ee34c4f92112e4dc6499e192504948af27a2ec679532461fc1228c9232767b97a10f4642687f1661a49c94f1321c49317324281867903176132879174341448697532a514a486120642c35d210bb45c9b89714277ac24780b48692628454d3b0c93424b58b05d31c4d87d0db1d626c3e89f1ec5285097a0e21de2f50d504438504715f41261748f92b07e6c4beb3a134d09952b233c438a51924745e93d4a424c6391921a9c824cc721a40c24d3917a28428881b4248813541038975504c192640c5e97932a0e49485e9225c8a993217343477881a3a21a91877aba2cc5f8d70ef36c4ad0b1725042fceb15d4f40da5ea3213b5ac4f48f14a55c4f9652921f42864989a87843cab94b29e50c932425047587d17a948d091d25240c0da9ea1e48d2d584a3)
(br 75
(k 0 0 0x0)
(br 156
(br 24
(k 8 28 0x19e3988a38c931721f4938f71d65d43ac77956246818aea761264a8e2224d08911660cf1de20c9686712b22e48cd71531f44f91f28e13e4895d17e3882f1661569b9320e45b4489532aa4348e9a12320e2a093d324126949a10b22243c8951920eb31c5f85f14e35c28ccf0a61341225193eb889493b2ba20c9187d50424c8791706a0f45585d19c1c84516c13233c2549115c1e8890fa0e22c848a820e42285192617e2cc4d9411ee3389493e5285844a8d707a174758f71de4dc1c5033225f4d091f0f214a23e7b87917e28d710830844f9492324c88908a1f8af0a52f42f41161fc4fd035843e8832fa2cc4a8e21e469)
(k 9 27 0x8c92d1845f90d14e0fe156256678e221c538911b64c89f08693229c9b93d1ec675271ae12b5849189ea2e132b884b5614dd0309922e07e4dca397127e23d035242ce4f4aa92d34223c539652868788b9294ac9e89107a2b82b91e4cc818a719e0843c93212b2bab290327e52d232921228684aa3a19e3d91924c24d4106793b252b885d4aa85d0fa306da9c651ccfa82332244f7181434a485b4c894907eb8a061225051d0b287b2460f433d731224a4a287d05d27c4999b23a25a27c9d99b6448cae2684a49328f8252b0a56174aa87d0aa8e29191923a2ba51c75a8223231d5312b1b63c87192b1d6a192709f11f21cf70930eb5050d2922c281833ce318e4642955306d27c21cc90c74343e922268cf47ca396b14b5b4b094f1665545d8f70cf49c2ea5c4aab026d84a52b66c19e8fa6624ea993d21a34a8e834c712ae13e8f8393420fd0f07124e8184f8679612fa1c91d2e224c4a92217116c2e96109524c1089f20627e8e83d1616049929277815621cb08c20e4184570778671843f87a2ed6b09a27c594450b20b91844194a4fc1b48f3024a4448792f4578b58a50b281291e4dd1724651c86816b420ba0e8ef2fa17e8e8b2a7e4a41b6389032463dc3d89f28e4dcac9a12324748694925a15c3d08f5740f4a517a0e21081190743d2f4388ef0d621c9158469))
(k 8 23 0x10eb89611c45e827d1f17a2e84f8db21cef2762f4a49532460a43583f4b442c8792723e5944f8e32a64355d0830f216c8583f2761442105d0e26483882e97a4ec649271ec47c21d2b0c720c6b83893e4357516140c2c223c3da5a18e2d93b17a40c0845d07d5b4c68388e60b62fce321a25a8e83585d13e0843c9929089d8438e2488868e30ef4a46490f12935ca110f09e879296859c634ca99231b61b65d833aea12b1c4ce97535c4f88914e3245e8ba8d724644c5d90f23a1e447c6bb1a4a4358ba10e488698911712aa52c9993d21a8789f19240c8992311335c6d24c2ea388a098e58454d0f10357c2169691d24e5048693d0f67789f36218e43c4893b24627c9312723e9481a87e2c25e94a07b13e4cc4889323a638a39c644c9385c4a38e24ecd89a10ba4f51f09146431cbd0715645852921a52499)))))))
(br 82
(br 105
(br 116
(k 7 30 0x87a1e9d91e4744ec8116c2fd2111f0fc458a307143416ccf10b17c514868d62724f88788f89931a5d49997e9b828e87a7636d2724625c2dcf702b90621a8fa2e2444d84cc9ba1e59828aa789a46495a263bc4dc8783ca422b68687d2bc24259a3616645c5795616e17e46caf2ec28a2ed2108347c2ac911212bc8b89740c26c93)
(br 93
(k 5 16 0x9695e4683091638cb719e2043886720624c488b31de27c5f89b)
(br 91
(k 8 25 0xfa23a9690b1321ec33851454caea3227695a1e4dc5351315638c9390b04f8b643d1707b3ac16c23d1f13e1ec8598e388e2114458871322543c8388b638c7592722645c4b50b062234511132bc43c28d1f46c43c23d5d0510611352d2262bc4f8314bc1441848f0e622c0e8e31a425d0d11d10627ca3889a4e31c7b84e50d17b1564b52b13e51c9791d12936c4bd0b10d44d1f06d8c24744195e11d4ec7b9d6a0887815ca7a1e2d91d13e03516d2b06b46c1142886111a22c1e89f2c2084690caac2578894842fc4785f8c246c5151f06244c4f90f29a1e406a2896120c4c97a0b2a5a3e95504a6342d9452ea0fc288d48f20b6bc88792f12e23c9c95e1124a8878c225e0d59109c8b62bc9784d25a2f4c888916425ec88af264e1)
(br 141
(k 8 27 0xaf15d11f5c5192060f623ce32cc8592b11226c498a323e2bc6b0e22642bc631c60c43844d0fa4843c8ef1560f65184f5750ce5989e8872522ea5790d1415543c8ae912484590960895750f0e327a0c455961514232358b32061e4aa9451a48e84ca560e21ac8f9171de2343487928a12c4889090b08a1a42588f1ec8e9260f60ce0f49323a1a4268a326cc70348108a24848f0e6164228610911123d8ef25621e1a8489321e423c7790628a3e97a07187b2043588d0b21c4778731564848f2561f44a88322e11e4c91d1262bc97)
(k 9 35 0x2561c60d295ac221c9e93724e3dc8182d88305a5843592206a244af12b38436c2fc40dab19eb892947c27c7b88ca7625a8790d0b3514a393915e1950d24ac7788712e0f4578911c20c5610b20db23c638ef2564a59107d204991b733a15e9da8211e143464a786b12e47423c9b31c8689f1c244c95aca13923c63848a760b67092121a2bccf13d15e2648b9131392cc5f9472424ac8ea0632207b0d658c4f95b2464cc8c95d4e47b89710251c8f2424751f4bc17b38c8691709626c958308711430960f426a5e2343c82921a47c4497143c4f86b23a6392112225c77926071464c08ca8969451331955844a91e63870a8e634448af27a13d2f247aea29e90a5e20d4d07b9665584f44ed1f17e4a49b9434bcd097121e44cc087906a1f44d8811c24349084f52f21aa68a09de22c0632440d4671124e4ce90d0521f43d8614bd6125620cbd12712b26649d430b3332388b306a384908393162f44c8890c29693329a1ac6780d43c128638bd5d4be8ef21611e29ab29410b65d44650b1663bd2f1d644c4e41664bd0f24642c43d394b41f46788f2f4758908469028985e9deb08958409432f58d03d86b1de16cc709f4e44b83597a42c67a3e19e4ec85863aa67186151f1325849991321e16cae82519e0b6c68c6a5e2f5290b32c216631d2f23a2769ca1a13b05b38c2590b31c359262aca3)))))
(br 103
(br 116
(k 7 16 0x8712e13e2d86d95e23e47857a3621e4ac3e91618c08936c1c52b062a0899242498a98ab28c5049b03f8e2598468af12646c4492213b2e44d8bf1160e24887d2ec0b343c17cbb4ec4d847d812c21fc4d8bb2e4810288ce23c358790b21145d87d2f4102a084385c92627c4b8e21763c88d11244c2cc1c4bf13e44c5788b2362f5210485232ec558b313e0f48993623644c8f04f85d93a388b21664c8398bb244e7)
(k 9 24 0x11222e4790f1722fc504bb15e39c2650310348c2329d92b1764b4818e71de474244b091929aba9660b640c878af2ea708778a28db25a5342f8bf2a6818b19ce4751f08ea1e3dc2e44d8b31c4739030a312d4ac3485907a594169220714657907b92315649c359032448f16125639d4513d132708388a30bf26428d71091464949811728f84d839d1925617a7b90328c70a829c8719332462f49d9411763bd3704893227ca39272ca47c5d88794640c738af1720810b247c912f451c488a316649c4d93b2564a49b8af17639d4144c498bd23e39c57903694ac8ae9324746c5412ae6d4ca98512f5142649d1c61e4c0a1a0ef13ca792b26e47c8186915e21e5e94128a908584264e14f4264ef24217a8990d25628a5049e8e12428f89ca3a43c47c16647c8f36c868ef0bd43c9092b4642c2518b308d38c184bd1f41de639ce2322241ac4798e4982f44b26c44c518892ac1f41c49b2ec1de338e72ae26c899720a257a3610e28c4491b0a347c8693708923c4588f95618e12e958a30fe7181a52b44c4acef13909931643444ac2878448790fe1f431021d2b1565349c88f47c4e52f13d51c19d611c416c43cdb4840b3584389b646d1d087a2657821cbf2262644797a17a3bcbb2dc5d447cd785151359c5b85905251c4888f15d10347d3905d8b397e2dc638910522ac71302c4863a5aa08c891f08f5144d8449465649e87926e1f4c0b4207107d2058516e18e9c93d12226c6148f28e43d4d030a825148c86a29abc828a38a82274a386b17e16e9c87931a86828c4792221ea690d16ed2827d756542449916706721e9690d1321c4348e304d1724983588923644cbd12d26c1122390d62c4b4268bd27c1c49102d92207d2f4a309327c4d8e326e2ac5b8bf0bd1fc8f07d2bd6103ea725844999109f0215848906a264188a695e2c25f89b38507))
(br 99
(br 91
(k 8 24 0x4dc9f1660d51f07116c3488f8f722e27c8593719c0e2a089f0fe234349761668791d57cf745c7183323a4cc9792711f46c5053727a41c0b65154129e45c8693d26e1f4ab0b343c51ceb4e41c64387b0421cc468b30d20964b87187e1fc4f84f8b323c44ac20a31662ed4108913421d613bc1c6594c890d2aa9c89f2c223e3390f2bc21c2ac892f41c44ac4b08f1668786d93e0d65e82d9769083f87b0fa1343187317221e4b88907a0e64686212b5843f91f15e4c83e8bb12a19c0888f05b1643982d9321444f84d0fe12a3c82d8620b6bc85d4952bc0c63e8352f41b687867224e10db11e2cc8684f9373ac5183d89f38c1853d1412ec8e82eca31c65d45991d3bce7)
(br 131
(k 9 28 0x2be1853925a1a54e55928a62446811e28c4689726e5fc5799d2562f44a922ba8a6a8a1460932448da462bc464eb1c60f69b89b4e44e8ce8714b45149694f2b64ac9e9562ea6751d094a56c2a820bf0fa5fc5c86711a28d4115e45c5e88f27c28a25aa69550626c4574a311a2454133a4e45e8352ec23cc48bd0a2878c084fa9a0a327c38aea2ea3c85593d6c40689123a40838932ae91e4093f1de2243595b22e05b28d3b04d4cc28c611175cc9583f12e1fc12a5d8f60c68d85d9d607b1465d9c607a4ed5708f04a8db0ae9d8990fe2ec692444ec38851a820ec5c87b07b1de5d83d04d2444c87f0db23c4d8e312e4989d8bf0bb17cab03188e1f44091717e1a4a989711a16c9f0670fa26c4e48f17627cbd11d11d2acaf58411f1cd0f0a22043d8950f226c5140849122443c450672744e4489270f40882356105e1a85f53916443c99089644282499030fe164488994ac2641f5392ac1224787d11226c49af202d8be818e321e25c408bf27ce1)
(br 141
(k 8 24 0x711411843f8791562644d98127a1324080f58128a5d4d8941156258b89471192644d87b19c5d4b8b4209e43c338879124344d9c207b38c779412ae2f5610950d2958166a090323c47d4706726c958ef4bc40c1c4e717a204499760931662bc7b09317a5da420449deb0a3a11e102778570c61ac5045f0ef43c708b30958ce4ec5da061ce5348590327624cba9c60fa4c91d0ab9de2cc7185f28eb08464bd484a30288a323c23c518be1de2399d3120e723c9b9230c6474758935d45c47788f9b61129b8449c2358478690210e228cdb22e1b6a293d1c21444698938c0f647d6509a40c36c6723a4dc86847aaa286a28710e736c8baea684a28bd0c624c8790d26e3ac819124f4708ab11a9c83d86727a28cb30879269583d88f0e22049924426c478b31de38cab8991b64ac9d)
(k 9 32 0x5d45751f286434675031363bc9e8a0a8e42c4ed6102f13b02786a2591f15316411f2fc5912a42c1782d136308b2a060b2738693023887f2641b6358db28a40c584891cc3893d2569785f1de38c23c8712625e3d82912a25c5588d2448e88c91f27c5d8b289904c8f626e35825e0e82911245c938b323c7f1c64ac9117228a1a87d0f43dca38db0f72ce2cc8f07340c558398be2243c887890a6649c9190326e2ac2f91f0f23d9411de2ec71a5a21e2442447f0e63bc4b83d0f21448e86221e1fc4b88717e22416c9b2464dc7391f1de40c4f8eb176474959022161b6b089915639c5d9033020c41f84790211eb886d9221222f88e9de1ec6713d09b1ee2464acdb167322224eb13e2ed2f2fa23e8790d0bd3bc3529e9c61e4e10e713d54c9088f8959c621e918738b60f62f8ce8e336c49d672e60e2ab89097610f4345d93d2be9daba4cc1c429aae933504738e106a1292910f1c648c1c52b09f36c1c4671c201a488a690b4cc13e7193321e464bc93d0f2644b910f2eac59294b48e821cf728e47477842cef24d610950b618c4388793617c3e89326451c9493b10f4cc21a73a4e4f470871a562ea39d230a79ce3dc3c87b1564ac3dcbf0be4cc358b393b0b64ace31414a46950d47d3909191e0665f89b13943c244db2f44b48f8338a0a569c895a462567090d1de11f19c9ca7a24e5d89ca3a484aba062425d43589313e4ac858a09222ea8192d16711e8f84ac4fa065f87b89125a5e48112b38412247c9091e43c959b60ce2825d92b3bc8e89908f0473bc43c9b1660749d85b17eb0a5e5184cc86a1e136a38ef2562ec9d))))
(br 72
(k 6 21 0x8f06723c319466d8870b225c2f85e8f63ac7186912a1c441ce91de27c59825c4f9b62cd2f1321b61b64bc4c87b10e16446d0f10641c8f1de17c718e912a2ccaf)
(br 76
(k 7 22 0xc25791f28a38c9c8968eb1466845b2062764a887b2239c128b0851274218790a306b1ec9585188125223e5b91717a1ec778ae0ae4e8a29d2b88b08721d21e92704b0e723e4b4818a35c4838af0af0f45e81f90221e858c212a0ef22649c7493d1ec418e321a1f4858b2584e107784a49c9e90d2c28e8144711a4bf)
(br 95
(k 9 24 0x598bd25a4a49393d2324348b89b13e1cea3849c8ea062cc9185ca5623255885a760c6948bd12b3848694625e1b69c8f60ab28d2105c92f28c578ef1b6878256969ee434a791328e3ac5589704b4db15e464a198343c5e8bb23a4dc8692b1de978e358450c558269c24ec5f1170e715f0c6338970fe6d822e39a5a7190b08314412b36c738970f644d5721628c25ce34ec4ac3490d3dc36cab121071aae43c938a31ce3dc710712ad1f04485b1b6b09c210f5847789f28e4ac8591f1ce978878a0a3a4a470921226434068478d26244f9d60c20d45588711e0344190f1465e86d86dac22cc47d3326e0fe718969461b65e9270bd5040fe959d61061c4e70eb435392dc1452048305f1550be2ac9ba82514625291b145c504a2a76388aab3a33a5548e90d25a515391396840fe5589b1392ec2d89c9d62ea5183d1841d64ac9ba7270825675a8228c4f86da3e2825e83d2dc1b62dc5155d21a4cc958a29753bc70a8235e384b392d252c4849d412c644c4d8bb2f64cc958a321a45c5b10d3ad9115d43c4ec2722544fa5a6d89b21a23c43d9d13b2ce17c8b89f55c5e89d89b3dc2ed331560f62f4348b722627ceb0ab0b6518038fe0c219caf5850704088591e6d8a0a4617c4d87092143c4e86d9562cc5d91d13336d612ba1c44e88d2821ec5d8ab16642c83a76282818409de206cc8859034dc08116d3b282aa87b890a068686d9411ee5785e8918a090b2f443c890fa1c29d9331de2ec47d0336c25c71514c6a82114a28199360ae438438fe1ec1e8268b621a4dc8913a2764689e9211e49c89d89d10e1fc2e44eace23c1e89d8ce2341b038976176408be176274291650815142185185217cac9391f42ac4d9330712ec434a313b1ec5c4790288fe1b62d93721a302909020ce5ea8e07317c3393e11a36c8e89f1465b89083f22e2ac3d88707a5744483c8a22345939ce9)
(k 9 25 0x834b52b12b28c978930f621e18c2d9022341e89d0f21a44589320c39c7f12d16e28c7492727e3e86725e8381a4389ce4cc4088d12619c5c9de1724b41268390e8985c4e70b61a4908e127c1c4778439461fca29650e74ec5b85189a1ac24d130d22f84187389f0d63dcbd8a33426449ca0e818388a190324e5148d8b721c0251c4471fc20ce138c1c6439171ee5981848c8fa0747095e0e2236ae8e731a40c968e91652764b4731d61412723f92b25a16c9d86328c558671a52bc950810fa2242c8630d24e43d92b2c23840e71f44706a3a43d8670d21263c84190283809a3e96e1849c84f9122ac4984397615e418671023583d89f1463dd030ab0692dc8f0bb1024d82ace920e29a408408830e64782908121e318838c21ec08f2dc898930ae21c268970f641c5787a3582508a2421d2878af11e564949191474b47d04f4e13a4590e10894847908f0ce3484183e9d2034bb0810a244c8f92f2ca3843d8b708a2c29582dc671848783e9d21643503391220e3091f12621c2c94d16320c4790f15e4b49e9652323843ca726d86d8932164bc5d89f15621e5b8878811ce28e5b92b25e2ec4fa6609b1842ec510f2574a33bcbd)))))))
(br 74
(br 99
(br 186
(br 115
(k 7 15 0xa38388558a21746486925e2b49113b3244190e1a4b38b308324c36ca30873a43a4448932ac05b21c2d2b5410c90ad2bc168eb2dc23e2b57104446c288610513a48e88d0d21c42ea42352604534c93225248b8992ca474ac95526e19d0d)
(br 72
(k 4 7 0x692aa4b87b36c058348622b4518ab)
(br 170
(k 8 27 0x42c34a3a604a3887062b088ea466c41699124e47c3d8db312324ac8748b39261265b88da0e0c2718ab94320641ca99831a40b640c871ec21c56a4620657c939922be42c2d05112b21c499071c6234db0ef26e48c999272561c63dc838b71de5ed1f08336d3b5040ba8e8e9192564c499123e38d1708d8e32ce40c5792b11e49ca388d07b28d411411846d85043890e57c7596e45c9ca7a16121646c718c248cd892723e624ac9910714e49902891236c719892760b4d89c1030926389590d24f4859470712b44f4818eb1c66a4bc9273244c91753438c50d1726e1de8e95712623a3389c88947c3dcd70e948c0be3d8672ae1749b8d3a3a23a648eb16e1c65781d8d247c6ba0e42c38c859031de23a9e946708309392b229abc9d50e129ac0923127624c8a1a2725cc4391f12e4dc6b95928e1c27492b22e42c384a30a35c456a922865c52d)
(k 9 30 0x1212822e9651814f4ae851a9a07e8d8e91321264ec4c8bf20c20d4903335c5243a51d2bc50c644e0a824dc9e9492e24353910712f1440b5214b421cad24e47d3b31251c9591d2e2564a491925a1c291849abe42c1ec1b49345c3254d1ae36c2c85b84d926126578d71b65c45110d1843246b87d15e45c8397121636c5b9592924688e939264568f21b5504ae96525a264a481123e1d2504a48794e48c90d15a51dad12d0d71320cc858eb16e1f4790ad504558872324f4145210ba26ecc81f54115a2650321a3881ed3925a184e094923235c838ad1a4b083988727a3bc868274e4a483505a46416e9c8352922890729a3a48325a2364ec6d91925a1982643b19c08321c5b95923434a2e0875045b87e04c9b627a8d92322e3ac298b30af2dd394bc29246ae201cc2f8b64dc349410ba7086b4e41196128e3d80d24185111a9c85d0691644392f0e6498198b88f61a4710db28c36d0b0859265fc9388d0d224e216349c216eb88a332440c46caf0b624d2110723605e499ae2b48f))))
(br 170
(k 9 29 0x1ec348e71072ca87a5a28c568e901a0b72ae594568a31c53320616e95849a4646c2446d07b0da5342dd2d11b40c518ad3244f44985b1d248c2899521c0456b4699c521e0d4918e224c5197f28e6555d15eb081923d9232be2dc4383515d16ebf8a3584088ac85a20848a1a23413b20e34ac2654c492328e42c3885d1462b48694d1d239c610969223a51d00e25185150d2d12d21c1288d5c41449d292082123146368518ba498e711a1923884e8692dc1cd8902369c8da174b72064f41288f29248c46c7121c2dc389432b41448d8450ba28c568c215e0ba144613a427a6d88fa160ad21d2b2460825189c8ad16c46c7192333a2dd0709e90e9388d923584748348db236739495741884e4870a33241a5072441148d81a8a2a6a821ae27a27241c75a2e1654ec711b65642e84ad3b1441cc568d742c9b86d8d3216968968620c20e28da060da5789da8e12b1c5231d210e8e83da9a0da86ac2164a49321d24e4879492661d2a68af15d49c574b713242c5251717947c246534b2883a2e574779370945791f13a51c85b4a3225753d0ba474e1)
(br 178
(k 9 31 0x14311b26c5785b1b4990f62569188da06b089fa3e1b64892709328c0f6368f253c46c28d2355c4ac48ab20914f54d08d3a48682763d8d31d63dc8b8af11724c43a723a45590b29a49c9ea321228e89ca920992e6624438ab30649c9ea7253c3593f0913a52d09310f21a7492722e4748586d8f632440d1b11a1a4a497625a0e2b89ce07115f24d3921653c28d3b27e49c2452d302234ac9a121a4f4a48309ce1a55d0498c916b16b4ac9d94f2863694d10b52423cbb23a232968911031261ac5389b1ec6950d0613a5610f239caea5e29e07d38c126478d2034868718da0fa8f8e2574738eb23a2bc4196e0c2232b893a23e4bc24c289462ac1b4439192c24345796e19210e6d88f96e51ca4873956584584af5fc2c236a7a23457447d3f24e28cb59032da9c84ad6119147d2d11b2320b43250d2e208f2444988d1568f84388d27a5248696b1564bd4711f4fc4fd2b176286a68d70c22e89589d11234c8692320616e1c85d25a0b426c4382511a288d706274a821c62dca986da5e42c4ec338ab21649c718b702c5254d14f06d9ae42d3f4f41d29fa1a23e21e95b0227446d410931ec40ca30b703d8e94e4499a50b4e894d32222435d0d0b7274ac9172163c82729e9435ccaf95921645ca79a912f146a490d2822f2a68a092f13ab08e916117e2369eb4a13b46c93aba478a493d474e1)
(k 9 28 0x5341c46b97f23e19c41a8220e164b88c243c5041c54d4643a5bd09d5249596119228c2e87493f1ce35c648ab0d22dc2090f0f2126a4a3a0e12e2a687f2b21b4b087b0d2104389bd0ba28c0d1321321c53d0e91ce488bf95a27a030a429f95b206224bd9231c258c9990726e28c4883127aa6b4a1a1534c49231b624cac9531a916e13d6a53b2ae49cbf8309ce1a48f8050711ec209610872b54113b23e48c8d8e7342534909920d228273922256484e109da4e42c9957428251989192039946498e22bc36c912fe246146244bf9d242c739712ac1464997f23c3483d8b0aa6224a79071465049588323a3a4b706921c10e1ec478e71464754149c5053d1612652d1490511d2a68a6b422924c8151a919c6a4d70d755d5d051274c4ac25645748591b15e4fc9e87902a7089083687b385031611a44f45d0e16040f29099214957519121059302498e22b42c29d8992663a48d8e1246614c09495c42926054d146034c48712e2264ac8af0ce2b43986d27a1a4209ce0e757490b4a0c40f69e92226e50c2649d9172464cc9f85d2ce4dc57953232b881455d3a47452f2b649c1890701ce8cab25c456507644912924f52d0174b89c23696147595))))
(br 95
(k 9 24 0x4b4ca85946945c4789796e16e878bb30a51cb6885a92272b28c26544e51745c8708d2bc8991e1ec23d070711cc1a4c90af2ac45c969c60c53d0612721494dc898e3264188c90f69184e48f3824bcd587b1766548387313a2ac64a3204695e308870f616c234692b42ac719462fe2ae55a3ab08e08a347c564969ce1b6266558438692dc5d8b293a0aebd84ecc18b71768390b16c23c7f0db1de3d86d9031de41cc18b093a97841c7795651819c318fa226439031062ec40d390e62bce30d709d21c164388310c242c348b738caf8a311e56a8208ba7230847aca28c3d8c915f2dc594e734a49cca8a0a324750d01c46915d0ad5d43e8d716c7388323a5b87314643413a568b73241042891a2ad210e31173124dc1a4ad1de11f595472b24eca0a7232485823c692ae22c198452dc8e8758b7276594778d306936d2f0e312f21c648e61394dd5d057075a3e43c2b9c65747787f1123d8b78db41c0ba5b889a5e8689b84ca8e42c979950114ec4e5570a493216849d392dc2dd2123a5841061e4459611a45789b11e2c22dc874f41ae47a0e27a3990d13b3245b0c8a3e2bc4495628ce1)
(br 100
(br 186
(k 8 22 0x42c1168588988da7a5548e9393ac93875a6e0825196e2363bd2b0a343481a7629c55cb70d24dc508f70f74b42dc3b24611e858a684891e73873946236265030eb4acb30539ce4d85991b2b42dc75a0e12d2dc4b4690e129c4389304a22c45ceb07d1fc25d030868e27388d93620e51816cb714e39c0885f0f21a4478ad4841265b8e1206242539650a71a49690d07f14e41c519ce0eb0d2174b725a28ca110429c9138c1ac2369090711b2447094e4bc4183392620e4d9531ee14e38ca31d61de4c8e616e39c3583f21616c349172ae2649c92d12f24c284ef0599ce9b89091e26c0ec5188d0f21742d8e12b428d070a30932dd0d35c09e17c4596e26475851a0e1de9c883a0625c2dc5b0a31d610ec096525a3dc6b87d23cab)
(k 9 28 0xf735ca193b08d1392c243c9e91d38446cd72dc3dc691411ec3dc870439c6284b090f1224746b92e2723dca70a98512dc6ba1614646d2f0d726c4fc434b72ec2ac2dd3d31a2743d9191467584990d4e42e9270da4dcc692d23a1c446cd71412564e89391f142868a0a165b8ab86d1227784b44b5611227197129c2dc24d0d3dc24c9b05388716c3f8910b724e21c7b2e23ac49ca32ec0e68b8870f720e49d3b1163028f81fcbb1c42dc5d92657c2dc971ae27a4dceb2e20b63ace114647846cb70622c27191f0b25c49689b264226624d392323a5c51b07135c2d8d29c21de5098d07791f22e55c9b9231c212a9a2c24c92d12328c284389ee59aaa0ef0e329c7baaa48c2ed1723e4bc758ab40c9088c88ea420a10d2b0a7a2ec4654d34a1212dcd0838ca15352d1360e2034b302e9424b4af88f28c16ea1851a0e434d712125a8191b08729a4648e88eac246c0a13ac710f63bc188594f40d48da420e23c8068d229a288369c2234930434690342c93a0e22aa6349e8cea5a4985126422e9596524e48ca690d0f64649091b0711d657d3b0958e21c696971232684489271c2484ef04b4712650b11aaeb2a20e16ea98a30b7055a0ea9855946594711651de41c8f07096e01f4b50721e484439232b27196d1210b728c9f93704b4712dc6b8eb24641c818970fea9a9a1de23a3bd5546c17153471342384909793620e2484818930d24656121646cac96d6941749692129a9e86b90714e3dc9b8e31de5fc1f90327a4c84ad6116e146a0871afe20e508a0a362829e8eb34238490aba275850e31815349d92324e4dcce9b1181474c682ea4246420ecaaba0f24e83525a14d2765b91b11f28c9095d13aa08718b321635c7593b10e45c538113424848f14d1442ec5391b2442dc9689b2ca28d7113f4bc3bc8d932738398e30b731aa08e707335c1a48f0690e2d28a72324741a5210b8abaca8484692064e8908f2174ad))
(br 93
(k 9 24 0x91a1e49c9b99d11a2cc7790323c29c908871368d87495d43421c584a996e18c9391714e96844cb7236718939331373a41ccf727255827443c5f0d25bc418870fe4f4979264343381791e4dc4acab0af46c39c6149191732a49a0e02b8e618c7391d25e1449087f04123a4bc86a1e4991b28c2ca9c886a8246c7385d23418c3a4ab2924849b91b29a234a110f12710d4cc411134f424d0b0af3ac2751b11711b505070710932ac9e87f2364dd2b1371562748d90739c23c8d95a25a13a1c4691462343f91d284b735c3a43a48391b12d39cd70d22b4910b71462263a4ab0f629c1c48c8f65c49e989146234558871ae45ca092353c4893914e47823d131174644592725615c74a8616e49ce302569c93d09474b4a0e48e8912828d8274d7122146398388d20391cce910e1428d8389c62355d1170730e90af2dc3491e968872824ac91883a4e1425751b05baa63a49d1412ba4691d55438c518ab18d23a8395d087244578718ab28423c488711a441c9308390f38c8e850527146968f621e2329392325624449aa622648c8e8e61411c49d0fe28c9187b216b093f0ab62c818b0aa639c5850f2b25c438839d530b41842293a256bf8a124e7489e887aba8db0a0690a29693d3622341a8393121422e896a9a634072308695242849d0b71d252446ae227a8d91d654db)
(k 9 24 0x434a08af1561164984988da7a3f8498ab42c5189e94d29e75853c348824f48f9412ba27a96a422362744687911e13c358ab0c61b6578a30af24c3f07f09e91e1784b53d4dc3889d09ba3e208831461d6868b621645c8e93d21e4bc3493915625e51893a6e23a7591b4ac6444847594153c3f98121a7382d899a3e2bc2ac931464342bceb41c0a28d82186327e3ac57956126868635410a21c82ac930ab2bce125a1164e88f90e4489e94d24220c2d9a11264b413c8f05d25a558559d20fe9b94223622c4b9330ce48402f264c29211cd0f033ac2504708970b638c8190b2421c25391e11a21e4c906434264ab04388b0e24c93d21a47cd706328c19c7b0af06b4341895d0e20fc2d84349e8765081061689c8eb35ca088d4349325a12154c2daca6da3e11aa78932862a6caa1e23e598878e95541c52f08628647d3924e05e9b86550f4342423494e1534f4859ae4786d816889434670931d616c504af23e42c48450a26474ab08fa7a5047588ba4218c4795312b4344ad3705f5ac45d611370e119d391272bcca9c65b9a61c61a4869531460f6559220c614f22622eaa93d38c1a44846123c6b89db2a55cb720611e09096e474830ba264d32465789b13d69418c6b8711cc7389d10e244ad)))))
(br 116
(br 112
(k 7 20 0x15cb393623c4d98e21e6d90b2ec59d0710334c4f44d8d618e2f88792d2fc17c5fa3e2a62f4bf9030b22ec20c9d27c26c8791b33c12c4ea760811342d90317a4584e88f2ac17e699032b41ae26c168411061fcbb0be0d623c9d15a34c8189f2b241c35c6d10e5089e91d15a48c2850b2cc1763989d15320e1fc8f1662acb7)
(br 160
(k 8 26 0x8731c7390b0bf40c2c91b2761fc34c6391e18e4184385f8e223c5f0bf2ac26c310715f413e6395a0c22b48b0bf35c31d7f047a9e39c9b9131ae5982fc6115a31c4b4d70e75fc24ccf2ec13435d1f06216c418932dc27c4d82d95a5c8bfaca0d716c16d1f26e0b68391b0e731c1285f8fe226908c491f1046246d11323e39c568b340c18e338d713e33c2982a4e873873a0e1de908a5a1646cab83da0654c22c81972206b2830a968e732267a2610616c73a3e1b641c7790331c22c1349f0e733c311831ce51c999651a609a85913062584b71f426c2ec0ae738e63bc678db00a084639912722e47d0fe1364988f07314426c6115a164bd)
(k 9 36 0xa79de50c2857f27a0cf43c53c899231068392b2362667790b2ae35c368cc97e40d6106712131ca990b1ae4e850966176ae85dada75419e978d31de2ac9583e84b47d2ec5f8c70a11745dccf4aca19853062aca6891a0e19e8987b23a20ebd897aba0c74b4ef205610b942c208778e21132dc9e91d25626c55cb92161428d851c859765584e9662fc698c702448c95a3e14231d0314d11f54cad86390f50c958a694f33c2dd570d719e918ab09346c2dd130b71762ac918d32be8585f8c740d2104789b0da908811722cc33c7d0e5891890c48ef2064ed2b26e41c5c9424f57d14d0fa2fc6b86213a2c233c508b33824cc4cc93204cc83096e13ac883927639c2c95a0d71f4b090313e0cc4580938a0144381d07a2e407a42cab11f10358421284568590220731b4484a11165343d8ad0b21e4412f4614474bb38a7042b5991a640c998b352413431d612da1741f436b122b45985851d2fc5b863040a424ec8e8a133c284beb8a3124e8a4b326445eb6204e9265d843c969020c48fa6b86793620c24c5091e2ce4f84087d31cbb03e8b65cac20d7584b70cf2fc6953b23e0c246c23d2f23e1645f8c73625e82e8821aea4840a0608140c3910f1c42dcd31ceb293901f49f11e6991b22642c5d812cbf23e31d030d32dc2fc3f10b2b45984590b23640c42cab0ab53c47ca195526e52487226226bf8b339c0fa739361ce1ae4dc9594704131c1496d1f4088cf2f440c524e70bf42c8988999e1365984796e36827cc717a35c8e90f38233d610409ce1366b8ef2a61b433cb305b31c0a85916e4e8474678ef22623c0a8471c4a484d27620c3689d966266568e723e10423cb704d4845e92608b48c899491661432fc2da7624220c9307917646c2d8bf26c21d470bf42c0e24996e1aae214912626c26cbd5c45c56129a1841cc8b03a0d42c9650be2e45108190b1a644c5c4b3176388db13a1448396127a2f559)))
(br 131
(k 9 27 0x11e5e88d0f617c758bb0bd26c368bc9291f4126679551a49b8624bb38c1681a42e99e568bc8ad6c421c9d07d14d2f4ab0574ac26c6b8e229aab85ea9217aac8a69721530c22e8bf1561b4189b119e2e42ec81833db10da59c8f97e2dc7594d1c617e5589325a15f39cd70bf1746c55916731c7103e8820c428859172644d88692f44e82691a0cf1f431c6d04d23435c3e88d05220863ab252c188ab0db2dc5ea720c20d22fccf1721266b80c4413524ec8d17a56a820bf06a2e88d2da31cae97d2a633c175792922e4d88174999769e90208e9b6d583892d4f4bf87d0bf1b64f88191a2065c8a3aae2ac1f4205670d645cab8e315626c1f4b918e2ce8e8b721e67855c9335c4f43bc7593d1b60fe6bb4238cac96752427c1762e48e8f6678a79ae57c3f8359561492ec6914340cac92b1b755ca12760bf11a1a45d05d33c5b88308d206504758e30cf2dc7d0831446b8a11721882ac9e8c70c22e88f0a21fc9c97a19e1425e93b0bd1b4bb9730bb5e440867a662263884ecdb43c45ce31d614d284a088d35c36d6705ea7a5aca094f2ce57ca692331d1b58431c174105612f4a684189b1a42f4eb1022743088f91a2e6678919612fc5681a4a698e7185e84793627c458871422b431cab40c2343f8ad524e1)
(br 91
(k 9 27 0x2e44e86906a5342e88d91f46c31b2255c47d2f19124cb28349ce2ac5e89c8da31246c59933106c28a7a9a2aa2b4b90b92729b89d14d0d44109d0849688784988f35c23ce32163ac2268f9a611e34c778eb4ec5d88f98e1262261899209aac8718cf17634c898959ae3c86386147d5352d0cf096348a7877a267386b8e31a63ac738ef12e5f89587799e21c4fa5e3893d0e319e35c778b91764fc2ccc91b62f40a69792d1c62ae569430ae15636cbd91b30a574614d311725e958ef11738c56b2251c2f54d1d62368e93f624a113929e0d71b41892d29e1e5910d20d4a68bd2f22fc3089d27a2886b829a4bca191b27a4ac71b124742b8c92845d04220c5f8b984ac711a61ce0fe5089645c978a7af2bf825a8e1428d8418d62f2a983497e1421a85089716c108fa1424689d071071534be88f143284b88be941644468d0a5e6a42857906955c6b95a2fa4f4bd4841426144757927620c4594125a3125e96502eaf2a686d1a41a82108f87327a3bc531c60bc5f92b0821ac418f20cf2b49d06918423e3bc8f4e4e10bb026a5a368830fa44c758ad0e207123c4b83ac4b2b423ce313e1b44cc9d06113a598d21665048d12b0d24b43101a8da6b8708208ba45c678db27e8d86b8bb25625c25c469b62cc4186d8f629a7186d9374ec1fc3090e3125c88b9732f625eb291d26626ea695f069384cf08d0d720c33c8711e4b4ef28438c34a721de46c4ad1715744c558bb13f504a688eaca0e2284d715748443c2ea5a1662ec95867a2657d3b0ef2262e46b92b42c1de504cf1062e48b8c72163d8648d70f65942cc9988329646d2b50c5cc3ad1321625a8b94b38c9308711e5042e8bf0692845c8d70411f42d60fa6bb124ec758bf2b24dd21113082a6825ceb08f284ad2f561)
(br 141
(k 9 22 0x638324e721e5846793622c2f4ab0c49de1e4858e722e21c2c9551d617a8794207399e4da3a1364f48f8bd24c50c6384d9262344b9a636c45c638e727a19c3f8bd2ec1614f4c71ce2c2648d316151ca084694d47c34d1306d1c48309307f2842843e89d1c26783e8625984d8eb25647c4587110e35c7382ecbd28431cb30d71cc26d4b0e744c1a49d04398e39ce30b324c2cc4995f1c639c6b8899362f4104af8948fe4846b8c8a665f4bc877a3a2427192328440c9089d0811fc348971367099e12e136638bd10624cd32b42f41c450ac24e47545ea8218e468439562c2408d72e45d27223e5e8c91666d4b38b911f32205d38c8713459c5ca9a23e3247794229a53c999396a41b62be909412a6638b319e3246b8b961453d2f13955445c6d94f58450c9b0485a117142ca093647cb9890b16102174468b90f22cc5588714c99a6e19e34c6b8e71212f431d2f0ef64447d332b443c5c4709911928faca0bb1ae324d0a5e51c9d89d86bae6b0887a420bb0da2e8d727620c598b9192948b9a722c240d370832b413b43c678bd26eb0a66252aa8438735f473a7a21e2f4818eb23e2cc51cd32821c4648ab0ab25c704bc91f16612e6499e1d69b95705c8c92843894135c1c4e744c8f)
(k 9 27 0x4b431c6482ea5a2fc5c85fa0610e598678fab088990f08494840a7623440c1353d1ae2cc49923093234a092912c51c6b8a21614dd390cf53c1ae8b881a5a2c2879233841c4524a087d2662e53947c53ce704d8ba18c4b8b093b10e3844b9d61b48185d99e1fc698e72841743bcc71c24ec7391f14234c5c8b35343bc57d6111f6243bd4d48440c33d4f1b612c3f83c9ce31c598bf14747cc4869274a984b4844e8352e65843093917644c25c48447d131a42cd3313655c9591d33c50c8d14335c2354b14d2c25c8898620d71ac3492918e648b993928e34c67a7a13923e679c205ca2e16c3d8eb27c47d0b246384b98632fc47cab867a4225c438c928411a5f8c719233c21d390e227433ca112e29a99a762722263899128655c508c911a4745c93d1027382e2718d31de24d432a633c998a1ace4f4384c286127a59d1d1212744b8468931026b8e71422e4bea921030e123c2ec9d242678439d611a858408cf21e16cc70b30c4504970e22564f89b0bb0e22cc931611336848b98921e59c8e921252384ea95d2fa47c2c979352648498b32163ac8e8bb28458445cb917e31c4784f0724a4648e104d50421ca135c5248b89f28e35c33839a3a11e9986b926644209410811c447cb598e698c88c8a825e4a49ce9795a04d1130734bc31d4304b12f33c9095718e39c8f2b423d391912c2a08d224c17e708d319e5046d1411446a4398f203d2843c873084144708ae23e3e8b91162acbd)))))))))))
(br 117
(br 72
(br 134
(br 106
(k 8 26 0x2bc63d5d4c43d9d11022644ad590c52ec154a513e2625183e5e41845b0a754ca187b91a22e4790311726c5188b9ae39c1a4c713e31e5da720b630c528baa3aa888e8c88b62fa9891369416cab08eae22ac1a5312269b89885b2062048f9372e45d42ec9b0fa1361e4b95340f22ec638620627b88f13e6942e91314630cbca2a14a2bd41052a825e4c890f155474b888d0a620c2f8991ae454a89311362e44789f1c430c2a244ca5262ae8a314e14e698af23a282c689b012a82628618da18a468a8972174294c888d13644cb087ba625044ecc51544c84caea1361b4318654559d0a6a464cc234d720e1728b90f2364ac29d3b08d5e46185ca3e24cac8690c35ec30ccb18e29a6982bd31131234af82d926564c514d08916cd294a0c7534ac91f14a2346292b26565)
(k 9 27 0x14e57452b0a464b28c517a5549593f2624cc3187b13e26627c49857ab22fe9d898a7e52c73a2e29654445d3f18a454a1ad22be8189892b27e47d1309f0c339d410bb3569199612e07147cc317a384468d305d29c5584797619681891a261ee9884b98a51813b464a5139454958a5a2e2feac9132461ce5644b2aa15eba99615e6985798a54c468ab4dc2862f495a7255c47c8e8a117a4ac4b98a44c8b93f24634c9ba1e17628c32cbd1662aca39ae04a0935bc9993a5746d97507b1322ccc522a1744acbd0612ce174ba9152624746289d2064ac3a92a6540ba4a9035a44692331c5045e53b2461c4c29952aa45c188812ca0eaa68a12e443c1c49c9ae5542f4e70c55e4508a523a1ae598738a11ae43c5295553417a6ba2a166314a7073a262e53713a0b89ce5453b28225c999471664c49f93710f38c9598615e39ccb0b917a32d170528af11f4549891723a25c958a71ae2f4db0ba32cc746c46c5043893b11e1ec559171425446351d5843c91f13211d584ae959464156d899d4dc4ec62aea1b62825855528e35c5da9a282534388b911e31c5d8c30f22ac8ca662322761c45ea3627c998c523a1c28f92b22a4a81964a8ab17a509910618bd5d4751511c46b87f18e2348c8651325042a8ba0c5574ba887ac24ccb689da2a176aa95128e0713151b15d2ea8c89daf214a31c5589f12a132d2a3a2829b94d4e507))
(br 94
(br 101
(k 7 23 0x18cd708134c7090714346c34d1f08148c25e4a8fe24c6183f91522e738408d724626c499a50f63dc738ba94a2a82857522a25e889391d44f821c9f27a2640fe455672b47089b8ea12a6993b09ba3e20e7089f11f0bc5d843a565298e2fa8b85b2a24ec458832825291f0ce44c9887f1ae284598a31ee25c1084e45190e1cc59a3630cc5)
(k 9 37 0x2e45289713e2844080f426c6b91b22e21c6399d4acb681d4e44186bad647c47c5998a44427c7911141c7389c94a42c4e421d0707364440a5a25a1ce21c8392b21e5b4c88d718a97a264c89b8aa1869e85792a1365584f81c8c522a4c83394a0a68596d2d2272b88d31c25444b852a7a0b6888291421089b91f1374554118b1d414a284888811560fc3a94115d2e50753427c4a8a693720e4c8d71422ac2a875174988998f71ce43c26ca686ba269793b07d12a43d2d0d74e421c7b8e713ea188991120a9888b91110e50d151052650318e504a692d2f64c42389722e5b4858791c21d49e88ba2621c458d314230c5588d8792623dc738af53c2ac5521e2724a8bb4dc1fc2992d27212a9e8e708e3851f04f23e4188f84395e45426d431c22848908914220c4c94a09b0848f899139134528f717644cc516114146c8885d4b91d42b86488712e8a90f12a2044dcbb14314354c9f00d284284ab41c7b15303598e5284bc7312b31ca884b8af1ee7086390b62487850a3e9e81655d07969511151246624b08931ce22226b0a18ea087b89b1ae20c3c8e70ba444810c31ce98898855634226a08091ee4e43d0730a52c2638889ae1ae1cd511ce0d6a08a1262128598951ee13cab0c30baa824ac9c88310b64cc7166284a889795107e4c47305d2045591f454126054af21625e638ab18647cb91230e725e6384b10e444498438c74ac2ed130b62ac6184d93f18e57c8993b2a221caf09715e0d24d9661ae6989784c8fe1ce89a162229e850a1e8295a0b941c408db11539c5d87321609b46c8890b12e9888d96648c39c5c8b32168988790e1ce48c439ee0b35852b0959724f84f8c547c2bcd30d32aca3))
(br 74
(br 99
(k 8 27 0x8f4c4839151ec4790b2324bc2b8c316619c23ca520e27c2ec4f8a51c43554d1a4262978812b2474a6a0608ca76534c321640c528ab22e21cad0ad0e21ec8391f2323144086aa065343106a87b13e5357f0ea48ccb08108ba626a92d2b25356904bd3b20e46c9c87530c6d8ab0db2bc2b8872ca10e6588129a9e8969920a230c5991510e4dc8c82ed311a4308812b22aa4e8a5192474e70e71aa42c5d0e70cb184184af0621c42055322a23247d2d0d515eca86aad21aa6285d19210e5689d8e71362ac618f610e95ae213b4bc176289aa2068b85710e186578b307b41c9e84398a05130c13c7b0ae21ca50af27c27c52a0a0af15a9c85d22a5c44089729a2751b12f1aa1ec07c9f2464f4cb06a8d241c0a99213655ac204f996144349534e42ccc90ba7084b87913b2b43f90503145c4383f81527423c3d8a22163544eada14e658b305d9aa2b49b1231365785795f39c35cab10614a156578b338511)
(k 9 32 0x41c21cd519695a2223c41d192264c48d86595a1769193708790e15c4d8e34f423c61ad21963084b94614625cc5023253986958d512e44c478e326e8f89882e8674448c9392bc2bc4780b64f98625c9b93b1c44fd19136384568c554c2266a8831c64dc9e89b2762742988f24612e519920d26989588f15a32c9d8570af18cf70af99631428cbb35c4bd0b0f608383e4f8539aa0bb27c879572164d8a10fe10638cc50d513e29c648e319c18d1b08734c12d1420f97622c4d93d23635c478f60bb26d110d6a7238ce104386313a184e12221fc6b9311a626c4790b2b517015a2e4bc2989b1921ec8c88f236176658a31867383d8ad0bb23e4f8a315e3848d9191a65584f89693923a2729b92b11126cd50a5384988a10e14f4544e309d1c68f86594642c23cc50c554c28cc90c9272544ab11123a1ec528a1246454a98a311e44c989ce19648ca991f21639c5594e055a3a4549593741c969232623148f84f8751fc47ca711d39c859868185284e83891e14c9e8310fe25c538a318a13e23ca110714e7385394a464bb09f10723c5391f14614e4b84ba061fc20e47a5e2327398626c30c4b9a614e47c899192bc1a45191115e8d823c2f8e2559b615323c8e8af0bb39c4d8d71a625e474858ca1927083312b10f54cc311b09c98647851216628db12f27c1945708f19229823d5328c32c3108f196408579c611b1c4384cb2741fc01a658c63844f8751c6508ab08f19639c8b8bb1ae26d1113f1ce54c958f717642c8b86190234c6b8ab2b4b3))
(br 54
(k 9 31 0x1f841c8793326e4e48f0d64fc958811c631c4198632c4d86398a0fc2789592652c879aa21c268790d523c23e6d89728c7181e897236464d322223e6188893940c30ccb1ce222508838c720a4f8639022aca711f1863d8468a11a63dc9f9171ae31c8a8d513632c710db1a62e8618c713e23c5092b196314c911704e94e32c2e87910e4bcc726423c4e48b08f31c0a865a2a6145189f11b2744649908d0f726c1f50318a18e8b89719152ca884da5e09631ccb0c721c4bca308330c4f84f9a66a93d02798e4646b8212964544b8a713918e62847a066140449911227c750d3021314650414c73246997518618e6a89d22652c4f8a31190d5314468e718625c8993f13627b322322342d8e11a627c5389b0221644490517418e1d4329992744f85b22e4f4c28d711634c82a2213a23c6588b28409d3548d97905e4747088907a13c9c93d1a6464c736caf11708a91e6542a93d20a0e621c8d9466489e92635c5542893a1466d86d91a204558389391c65cc958e730c25a629152ba3288294313636c8e8d70ca4e4274cb26425e6189f10e36c3589b1320e74e4a30696242082d0422044e8ea11732ca104e99641463a2234cb30888f63dc8c83a99222e4f9950a613b444c3063a2a388618388b318ca30712ac11a63939192b0863902192c282cd110551c42888a95645c0a864b0a42cd70128a36b5651430345447b92f3426748c89b09e4b46d8d706164442d612642322647566450c4553909942c4d84c8e22169e8ca0f6628325031032345591713618a1790b02f22614e8591f05b41c504c50c5614db0db08d2a241c458991c64f8c31ce38813d171ee29ca89311869b88f86d8c3136389370b64ed2b354b9)
(br 44
(br 184
(k 8 29 0xc72b465917464a79031c648c3c90511a2748d91109f98e51c4b8b322e9587398643c13b32cf70cb27257c61ace2348d94b47c48d131530e138c6393e5285686191e14a4643891131cca82948746c9c859a0a14a708ab1544445d4c31326d8828fa22e2b4b288f2a64148d88d15e1390d64445691b2ba414a531c31cc31b61f4d308198e2e8414a88e72565742aa225b48e805132176b29411b630c9889d11a0343e85d204174d70569052565647b98e5446d8c313e3842887d00a1c44c85d1968a80c44548b93a7b87ba5640ca59590bb36c6189f0c329431c659a622e8985da1e18e47c8b8d31b652c22cc32262ec4f87d2bc2bc44cad1b62ac990c338cd50db14e0cb21c4b8af21e24c32ce31b630cca96911a529530a70a731c578e335448c8c92b2ecc5)
(br 194
(k 8 22 0x294cb19108731c8b8ab1ae56865aa212b4648b8db2ec2b4a88a71025941c8d70fe8388398a0d3294659792b24b48396518ad08a1881454314b90fa1594745c9a10cb4b48291529a20a6b8ad264568c531c8184fa2632244d2b15618ad88528c724643da122e0fe1c4db14134cc48991021a4a6879354322349892842e42b46508b90f34ca50722266a82646a95a388a89432aa354969760a531c6595104a35caa87f22a1e41c8b913444c7d07d0991fcdb444264094329551328885595a3143e9153842824545595a52c408652da3848c9652b25449e94d0e7414968db13e2845d)
(k 9 31 0x6b4538ab05323c7190719d5d42ad2d23a4f4598b69412b42b488a9a14a14a478b954413a3f9962222e46a8ca2822b4b28652da2ac6d91726215aa89a62a2274ba87b14a2e5050baa828c8a8911034294e10d51745b4990c88d2986578c74bc8ba2232c41c65aca564aa86991a222858a15d4222129c22824f4bb165264504505652226348b93f206a688cb7a194a532a0342e87d1650cb5048c93a2e49884786195a04a528ba8ad2621f4c70ad2745d4d31132650508c89922632c32ce31562749b90b294988889422728381d1ae1743e8b94b420611a638931c2568830d295a4b8b392f32c294a708727c30d4b0a544c408ab1b61f442c9d1911942959508f4146b81ac8298e698aa9722a8328639a62042b53f0ad42c36c8d0db14c4486d93e18e2e4898d717624c65a562e629a89889a5645896897a828188990b43c57cc8a0e13e719aa0a731c6994118635c5d8a08c32d265846cc7186578a09aa25c264711412e44e4658710a64ac858c32324f4a09661c2d08a13159903898614a5d8329722ce628a105718a59847d0317238c8d91712e2955f27625c4688594e24c5d9590e25347096513e14a5989d09f4544185697217cc709f52c19c27d1535c4c82b52f1c641c8c93122a6585998a3584786195a1c48b1071aa29c87897081a2e5d8464cb27c30d4b0ad5d43555914222e59881a7a1865585d9ae22e6986a8a89666280f4ad1aa2ce8893d14a38c598234c895aba89308925cac8d30b315c418569321aa1ec268390d2144464993143144c9c227c5598e4381953d0e24dc4c89f0d71994452b05989f4e519137232a6a0a0b927c8b845cbb32c4586b95625c8f90f1661ae6985ca0a206738c544d5d)))
(br 64
(k 9 29 0x17615a6383926393b23a56818e0f5c12b455a0a24ccc8e11b65944f88c9512646506b9323e8738b923c35c7b0545c90243c91d27a8383187195a618a0aea4b464823c5b11118e30d61166222a688a8ba2a813e3f86d93620a858c92e44c85da32384188c30ba3a82ecad146264288090f241c618550c317688834aca4e8309a632c22e07a4f99641cbc87f12b30c29c7baa60e35e5030b339c4b829c8196724620c7389732ca19762ac21c3f83f9ee46c21cbaa2241c2b8618ce2ac4b89f09e1e4718474ad20e5384f8f616629c23a0a2ba0acb892d23c23c9931c20c47816d4d30c27cc714e6d94a09b15f2c25b4318aa534a09724ac36c970bb2741ee5d98e05e4f8478b91a61f4c296d23a5444d97242c9d88b08e23cb88d320632c638c91865b48e94129ae48ea13a29c8707f14e26c3488719631d7513210623ca514d1ce29c7b8c31a6614438cb20631c2e451aa2474a08991944c48886122a3dca891d0616b4ad11525a144568f2262574cc8a510e6149691d2ea8b840cad1b631c4f87d174d5)
(br 174
(br 14
(k 9 27 0x11704397638c918b92621aa4b93d0631ce61a062568f90f14e12b30c4687111314621c8f8cb0e330cd51ce11e5585d8a33241464eaaa22a508818cb22e39c6a91f294295751322b252ca727c6981944bc899aa5c89d10626c4b8ad0d62848a8692aa29c698bb10e32cd70d714630c308e30e626c5091311e2e44c87b2066283a87394a42ca988d15a02962cbb0cb23c1ace315615434c6b88719447cc30a522a4184bcd71ce45c329720ea6488b88708b94e9c98a5989788f57c4684394a22c23cc32b4294439110525986aa621661ad3d0c362c30c50c8ca5e384469151aa8381a4871664e8464ad20c1ac10e4e976225650ad1aa2ec410a526427252ab21aa648584a502142c5d8d50824c4c50994b415a2793611e32cac8e30cb41cc59751a635c4d88d1324f81f9561865386297263829e6a91b27429d11047cc32944685f106349310c32225985308f1ec20c529460c323e478e122a28c8908f0e22cc3d91f112148639ae26c14a479752c2508988a12ac024328a553447c2aca134c47c990af88d15688863146264354388990c418d2d0179aa4d8afa3e1aaa68a682f59454466d2d29a4e823511284b90c30e22e4959711c24c4598bb1460c496896932454b0a3205e10e968879661fc31ca09311468f84ca1620e1883d8b625a0768f93135429cd70a718e818479426289e8c50a11c46a94d0c54c48a91925cdb)
(k 8 28 0x11625c6192b1a647c878618b923242c468e122e1042f89b20a34c3581c4d53244c8ab1424f86188b2b427d130be25cb922a4144c86727a1ac3d8a321646456883136224348d31961d45d9ae15a52ca70b922a2645c45188321e4f43f9922b4528a70e70ca6596614652c8987f1aa41c978d70d732cc508b8b931428c8321e1ac4d8bb16618a4b8518b335c294710f65344f8b094217225ca691523218a5993223e35cab09722e6986b88d13e4143d8a31ce2641942f143534858e113634c4b875444db))
(k 7 18 0x5385284450534cb32ca1866a9030d51052b46591b22225ca6861a3240c9898e1ae31cbb0828ab1aa639030ad52c354792b244d150cb1aa28c899192624f8a58bb1562cc898e121626c8c9311ce35c3e9154b48b9aa3dc8791923e35c4591b11b0e6598e31862ac4548306b31c8299214a2ccdb0c71173549b94321638c36cbb14625c578c30c732cc5))))))))
(br 112
(br 78
(k 9 30 0x5ba0a5948194522a20e558bb0b736c44d1121a644a48651121614544449b2e2434a486105ba221f4a48ea20c27ca395e15e44881057a2a4c8790991942641aa8a13e32426c7d2ac194559555349089184996e2aa578ab2228298e23231c4451514d1842bd4907546c568811124a84348f06d2bca10c90bb4aca30a311e4444186395e528db41ca49172ce52c828871ee2548592123e48c39883a064649b92d1c62ac878af14228c568b729c1265b82652b29625cbc9132928894d23647c5588114627c508ad2cc29c092518a712b27c3c8691264cc8789995e838839c60929f883a6e1924a82856106a29cb887508a4844593712a5b84996647c19236c838a15849687912a47c90897a0624c8f1191c6104aa8792e628c5150710202f0e6878c92aa4a8478ca47c418b35344bca290311613e8f8a68ca5c4408878a495e29c499072362dc952325686d83d8b72548a94b12d4bc1ec650ca92a568328551242b4812b2256518838f212a554a111f48421e9592f4151130c10366c95a5e5c4aa843a9a0845152114d0c714f45c40caf12c998598c9264a1a0a04327c439611665684c92f2425347906110231c9086a1061d49511744c2b24392f16648489a5a13f584a188fa9a57ca09370af93e22ca7941286418b09920c26393b089a9a4649513f2ec254cda5e28a5c447d552b48291b1054856909d94327eaa91f29a4bc1c9592a21243292d13222a36808ae22aa308a50b294a408c69652465654909522a2ec411791423c848d17226829214440f221c5992b30c38ca18b32dc23e6194326eb38a5a6625696861a0646c41d1309f2262545d88fa8a222a48c915a1e52f09515a9085b850a568289684aa764bc9992929e23e908afa0a1769f83d92f4dc53d1345d7f10709f4ac2bc8728ccb)
(br 54
(k 9 35 0x8d82a1e495a2a17a8a88912636c3d87f5841e44bb125d44c87195e4f4a1051c99284251020fe4a85e92b0f6142658990d42f48b11e1425585e90711232c8e88f13e5188d10d12e34c4587b0790d4284a312a23cc308915e22c3c825146624408352fc4ac2294731c2568a9755c42542048e83994638c41849196ba88d166264b888aa5631c4bc9f11e3a8550671963286592b41430c578bd0ea2650f046ca1232074b287d12a4c84106a6d412e31c8a98520a4c8351461e4a8ab20a15459d050aa28e921252504156508af1021d43ca7a0456154511a102514205152f40d24a84b8a324646495a0a20e818c71451464c84a97e1f44685517a2bd6101093d5848791320e47c3a91933a1f49488122abc9920b315627c3a9430a318e8c84d13f32c8192d12b6749b91f0694f41444ca2a2c2468455192f20a42099d27a578818f22f4c928a6a42c9494e411e838bf1121e497824c970c9284b70bd0b712e509460ce2063d8350ea0fa5b8fe0ba16e509034ac52464833a1a22c3d8b320623c3095e14625c5588d0f623c64ae2146418b0849942129284438bf22650c96937232484b711a0d43a8790fa2545ea1e05ba2e6488c94141c418af0c2224cb0950b74acc70cb20e2dc4f4a48491161fc329410f636c4d91e1f4b88ab14629211ab294518431c55859126324bd1711e53931422a509070bd1d4ca9650ae226718870c225a4c82851732c17a8a9022a68288d11e12a558550ca31d11)
(br 48
(br 138
(k 5 18 0x19d51cb297a644a29552721940e95d08a23c579191022344a889)
(k 9 49 0x4a421e41c97aba474b8a222c9692da5f494951282c89810a20b45541d0120e430252852055444a082d242ce8908d25343c87d0a52048685689511457405957595444a68af09a1e43e86a14a1082c8922422e85559923e1d4c09b54e4242528ca0a56a4a69390921e4468830d23522c81a19130a4a88209eaba2c849222b282224094d294aa8690821f43d1071552fc3d9170bf32c4b8bb07aa484e4b717e22e578a3149534818db05931c8684123a4c8458f72721961664097e434c494d1b61e463895acaa2825c7b9172b45143496e0844d8ab15e40c4c90d1b65940a8c70ca448574654ad0592cd3d25215aa89712824e42559d0251392554d0a694a3285a54d47c4a4aeafa282a1852911272de8c2888939574e297d32ac689eada14a8689e84aa72195651652223e89191724247c9587d22254c4dc5518e4e4658751761ed491651041e85245908a1249ca8a27a5042491f2522aca289b10e31c5796d0fa434b28150ca4497a0c317e458579962ac9b8bb206242638db0ad2550505f84095ad299d2ae47cb687523a332b290d2820922b42090f1b620c9caba049aca9c91d0ba5349530a2ca2ac5999530a174328753024348f91d264a482a8d207a4343c8692824746395e0bf4846d90d0ca5944191d18e44859986635190b30cb0c74e455947574878c30f62728d90709fa720fc168212dc5247d095224268558ba11a0942685d0344e4550f211a2ac97146146154ae93d2f42ca4f53917a67413455139634c888912e5284e4bd2ba2ac4189711e234bb03fa7219c268bd23a43c2cc5f9462ec3299116e1e42e86a0ab264528920951743d8c71161d4528350925785249917a14a2255d0f41954531418a11e38c3996e25e658aa97e19c11ea992928c5589ca6e5284108f2ca554ce8c56442fc408c519640c2e8791460749929214a449454b42b48c89c8c71d4c9))
(br 60
(k 9 32 0x2525a124ba88b1025345d94726628c9b92f2364ac289196949c8dab5a194248248af106196498659166b45f8a325e5d4189472729685f85d98e4082548dae22f2888aa11717ec2b1a0bf6144580798e8394a09f2eaa68a68aa0d50d0db1741426593925a4c829a8696e47c418bf2364e44788125e41c209910b71964ad711321342aa8a0a35e4c917114e6442fca320e4344c91a2065c4c30a51812ea8c82928a644889790a628c4785d484294890aaaea26422ca10b75c45d4a50f728c2282a92a2ec2353931427c40827d0d2dc4b4c317e5c48c88d2722246da2a02ed4d284659bd434978528972a629c5b88321a6c45f87d0ea194628254a45359d0a1634908a6a5a095595390a117622c498a717e3144193925a324578954f4534410a50fa2546284128c09424a222722851501245913e614a522a434908810825144a97110613e4e54d19228e88aea17528425e5187f18e124269391d4628af0ca2e83a88aa22294bab221374f496945224bd)
(br 18
(k 5 20 0x22c879070c62343d8ab2545388f13e4442e8651761f45685397a34c52875)
(br 42
(k 8 29 0x65aba4497e2cc5b9a509f1fc7309f2362ac598650f41c83f8820d2248a308940cad0ad2f41262cc069254890ca514cb0658d23a88b17a56929186294970fa03a2f4268890ba166b088792a4085288911a46cb888323a51c3287d12a514c70a50518ceba91d0ba1a832c3a9025d82f4469a632c2e86517613ea288b08434c21e4097a13e658b711614a248c70a52ecaa8410faa688184089a8281a8839468a829da91761042f86b0ca1ec478b728a1a42e85e92a0148a83d2aa4743a87d11a084510510971561f4b78310e62e8a507a1d42c8a71662ec5e82106a6285688b0312c24a8584ad1a4534c71611022e84a8fa12a8f85189a4b45e83498a1d42cc1a4ad4642acbb324232a993d17e47c658510490d271851a364dc6292911e1045584a8ca15a5d8288fa6a452a720ae94aca97d0be1948e87511a4b4092529611862eda50a55d42985d22a28c5247d0d623caa8b70952b511)
(k 9 32 0x5f8ae82fd7547ca289ca5a0ad1cc890ad22c1f43129434ca286a14e8191b09f08731c3d8bf0b494a9785692e48ccb06595a1f45990d2ba3f88194612b2720c4c709927a4e43f8a32cc90a222722b4ab0224c7294a292d03e94a698a30a20c43a96e09f4142cc27c2048920e36cbf11640c1fcc710319c3a94a5345b9391341d45b8bf1742942252d09a0b4068312920f42645d21a144af090aea5745785f95a4e4818410ea468698811a42b4418510fa2cc5186b4a50f61fccb12d34c4685d2922ac32c5288d1a6a28af2aa2dc3a88a082a92614819612322240e87b15636cd287515e31c869324b4650528cb2243d91d106674558a72922cc9c86d8a516e4b4348cb14e1cc9b85585913947c8195917e276838cb25e2dc8e90d31c5250b2642424594925a578819466285688721a2cc5b8a70a318a48486aea0f49c851aba4b42ac9718e6191715a29c9d85f2461fc419962343d8a320611c2090d0cb15a2345915d5942e87d0ca55462852a8a52417e2ccad23c578b72ec8a827cc704596e31c5f8459961123e91115f18e8384485221a3d88395e528409560d408915a838b317e32c2981d05a0d4a69115d4b29610f65149708728c2b45b8af0e6104518ba12e514bb08694a8784f8cb1a62dc8d8ab3122cc8887b17628d150d21140f632c8915a3288390f2566288aa725e82323a8a315e50c2bd2113e1f463939206ba96107a2ec26802aca1a417a3e98a114205452aa2c24685d919454c907309a1a44487b1b61f4478b725a5241e8970ba21a0fa658ad2ec1748b20e10241c5b87b13e25a3e85d0d25e85d98628c30c2ea3f89f2f41a8b30c32351502dd590d65282e9768785d84092e1f44f4bd32422e6489f16e149514ad11a36c25cc34144149695e18615e4689725e2dc518a49122ec958bd314a1)))))))
(br 100
(br 78
(br 129
(k 7 24 0x4ad552422548291550cab92f2a2144108813525e418c8b91320eb084193b2461d48b86925e4845c91a0c65456508712e508af8a11762acb894102a544b2a8a28a4c8285074b42863f8b094698828c9b89ba5e20ebf9431fcab8971760d43091732c414aa8211ce2844bc8395e2ec0d2208978f26a8bf99620e17c3f9461562ec32d2f1464a88b0ab2fc9b09f97e1428f9570973550b)
(k 9 31 0x97839252534a898138a0341088f20e584d7838cd50d53dca384a9ae2344d8458fe14244c970ab1aaa28a695e6547388b2dc1f8931425145591f2362044f88c98528c176a699613e9784f84392a2848c8832b430a208ab32a144508ea2bc7b14d0b709f0f22343e88312e5d8ab15e6a8729081059d1026d4568151726a4a98753024c43496150409892a42c4693e11581116164518b90a215aca81515e1d430855942b6827e988658b71ec4fc8b21e38c2ad3713e2fc1ca422bd051452626548292d55c2045daca1aaaa80c69f92f0fa2849b91f136658d711a12a131144a094515d4841249f58421ca10ea034b709314247cb90a19963dcab91925e47cad04f97621c4b88b0692b43088114647cd515f0ea55428d0525207a8f89314225c7f09716e8d8c28a141d2b0aa8632b420cd53522e4838510c228515153172104128350ea4549902f8e726c8788f21626446cab0cb0ae264479ae15642c9f0ad13e3f88d12d262664b88990422343096e0b7184284ad22c16e4586aa622c24a8811b427c3901c8b760d210a12e4454af45c2ec3e88705d8a25048a9570c24788b0d52a64d88297e1fc4689f07f1021d44389729a2343e8950f72e4458831568f89911f17e15a858c315625c5c96517628697831a5a23e8388d0d526c4fc479210fe2644f96e2d8838479761aa8c8d725611e1f91f1561fc2049f0bb30c26d151322e49312f1aa46c26cbb0bb4844dca796e264e708a9ee26c358bf20a4a48b83d2b253426d2125a1d4355312bcc7))
(br 54
(k 9 33 0x5443f8630ba1d44191f0d657c3397a2066592b0f221c4f8e309f2fc41cab1862344785c9aa2364a855a3215612a83a2e2424aca99030d2134354c509f24c418908ea1f442c829412624f4908cb2045c87389523c32c859ee1965e87390b2845f96609215c438790621ec21c990a127c27c8a8c50ea268e703e9421ec4fa4222e21c908730962643c8611741423e8420fe38c2b8d20ae4981a91512922a1ec4985d2841265091348424d3d0734c43c8752f417a5085092a8386587518a6a94110f1ee44c9b91b2e62e4b28598b60a67390712a4696e16e4ac4c82f97e20c478c313f32c38c3548d051254908812861328d8b917e2f4558498fe12ea084c9961328f84a91e5985fa061962645c9411024f82cc229ae40c7b8e713e254a122ca112a2cd2146c388830f64649684d10e23c498c519630c2349ea3e1aa4588290238c4844093e1425585597e41c2fc3a86598a1044397a041254790810972f4b91531534bc6a8951ae38c5f91f45420e509192642643ca720b927c469072a23144a8cb0cb18c5084a84a91a5b83549513238c509260b918c454991025e84187121d2b155089a5e5f91f12b38c2e4e710e32c6aa065182884747f11a8193d20a14f1ec9f95711632c918ab2365085593e11ea084184c966b889ea2e2062384596e166cc840d0527a90816644c6baa24c97a0a11fc5b91f05e104838599723e84848d17b2cc484b088f1f440cab94211e5f8cb20e62859a325784c89317e1f422813c991810932546a87326e11cb305b08c30c3110623e558599ce2c25f86aa061347103f92a2fc3d8821d43c9a10d5204132b0a0e12ea085b97a2c25c82dd413022644a9051452046a8ab17a4f83dc8287d5848a95e0d60831ce5992a4b4289031194dc8f8e31ae1263e87187523c514b90951e423c810f62325790515612e5e8bf4c4c7)
(br 48
(k 9 34 0x35c4b8750d61e43e9c13521641e85517e514b28b90c288a11aae9213142e95725618c7391323e4a48e9421425c8628b222e6a85c8f22ba4c8351210f42ac909021423e862a5a23208a3887d0b22e4a88ea11d2b49088120a4b40a8c511f234550cb1861f42a8c51aa4e4738b717e14255a8a105284690b7172b291645441c8b8a12161425591f0bf32c41cc309921c32c8109d97e53c4d90b28e414b28d518a5192f06a8b92bce740c1ae2dc2dc3592650c2dccb1c616e618e70ab2fc2422b46a8bf2e24658125a57890a8215e81822a7245a7e0d5196819761811aaae8959372664749491725e6749c8091328a92d1152842b4590592bc504a68d52325c4508876145445592911e5349c8351aa264b894125aa283544508d28496ac21aa268228d4961234550a10af354bb09c8452345b87515632c968af0d26285097225a3e85d8354e728c439452041415748e87d0bb4acd51ee6a4a292d1962048c8a1484b30aa8599aa134418e708d1c44086a91e0d28a82d916604ad23221c2b4739151ee4649e8872dc2dc931072ec454a2936136828af08b2ac5848293211ab287d081132594a091528a164b912110e4142b49091a2642a85925e4f47531c12b0c64fc5c87b17e25c2dcab09744d452ca124508450972b414207a569164c8285051a42659512b28c57ac20a9a564ec8b8b71ce9492d2ca53456b0a31a1a850a2a5048380d45194d0fe2a85d1326a4c290715a5948107f47c2b4a291f32a614a094d27259418c2a99611483ada0fa1422e48389ba3620c518458a14ad61161264c502ac8b18a2ec838a3252509811051291143d8bf18e2ec578a316e41da515d7042c8509724b4269410425349c8354f429aa289313220479047ca895a4acae8412da2849687d2524f5851d4bd)
(br 36
(br 99
(k 8 23 0x2161ce5b9431161fcb30e327c8f8ab1412f46b8bf4ac4f4dc40cbf2543587f21c2cd8110320c50c9b8ce27657d732320831fc254811661e51f04690e23e4f90b55c234b705b22c1063f8338d622c9c8792ea7388c88f97e4bc9093d0434ec7388b504254bd11f2ac1ce3a838a3e0e28185d072134b082117a4b95a25230ca987d0ea45c504bb0c64ec9687b0ad2dc584ab17a1443ca0e0ea57859827d1512e4082109a0d28285b9765941e835a5a0b6288af23c234332568b22f4b912d0ea16499)
(br 93
(k 7 20 0x9713e2846582848110e5e8791564645b845cb316e2f4818aea0e1aa7385ea2a8b90727e1e48a9031ce1cc7ba6e2ba22a838e32842845b8d523a878509564a838c9528a2ac348cb2fc28411732c5b9070a2ae92a1342e85ba8a5948f0d50952cc5b8a10c325c3c8bd31417a284b723241caa87518a3544688f1f41f46287a0751640e24faba5c8af)
(br 87
(k 5 14 0x264bd25cd52346594311e28c4f91f2321445094b48498845)
(k 9 32 0x7388a8d515d5d4c4c284b2cc418872c241c3c88c8b096e314c28e7096544cb08b9663187d0e32fc40d9912f1aa206659072046b87b13b2062fcc31512625946b89f07f32c8188308d30c3188b8b746c27654c348e246c8f9172528389d8810fa5941e85d09a12a2a94518a23494ac29583f93211d40c4c51f25246c1f8992ac2b40fa4f8e26643c8992e41534542ad5d4c4a292925661412a1e471252a88ae89a262629191721f4cc8990441c45c93d04555d1c48d1aa594a29590ba2054108d084134bd0bd2561ec4190f11e47c42c3d8872562e45e894b2e0d6a38fe5b440854c7d10e1748e8830f62644790707f32c40aa217a4acd70b727a41c398ad22a23c178811720e66b90b106af8350bd0ba2dc3887d02a26859a0612a628c32842dc4a8e30c630c5f83915a20c5143e91f07a1149485d1fc2b8c50aa23c5585b8421e41ec8d0ea16613e6590216e38c879132060d49785523e5154d0951662b4d502119639d1948425420a39c7f0b7aea2647518a47c4849e90b2824a48f97a1322f45088d332a28388d62a2d284aa5a2781e82cc988ea15c8b8c52560ea5e89e2042049917212a2ac0f4ad0865085693e09e23e3542d95a1ec4f8991022848d05e89e15a738a123232d7d5742a84789f15a264314a115638c32cbf1cc2cc32cad04b47c5f87b15627c2b87d0420e25c88d09f2f44c8811424b81869c85690e5f87b12e17e65865a2e1d4738d540c8b023c8587f186a98b739c1f8c51322b42cca10871610ba1e4558b94f4bd1162422f49f0bd2fc7180ea598b72545f8ad172614b290518a52c1fa3225e3dc594e718a65862a0e0554844a8a1282594aa87147c39c2f4b711e50caf97324630c5594710638c5f8d723e12a8383f196145150bd11a9c89495308b46c2b4d5142454968e312f276598b9097314254b705709912a5b89f2f52b09f0c6454aa8b923e2ac2fcc520a1d4738d540ca3))))
(br 80
(k 0 0 0x0)
(br 60
(k 8 24 0x4a9764fc8f88b17e4f4102a893d2b45d4c71321041ce5d8c714b20a1d42a89522a568a35c46286388b26e4bc8d91d27a28c4b9152dc30aa889915a2dc8d23e28c3a91b0fa20c658c310522a568c50a325412a4c84128a12d2d08d6a5714ac27212e5b8d714525a4e4819162565d8c55c51717115a2a6c0b420bc9552962fd7123a40cd491511b28c951023146193d0b22886a98520a4fc3888b2aa31ca693d18a4a4a29390825c85c8812f435ca284d96e18622c3e8cb27c22d370bd4a428a569c61468d84f8bd0626388a91e0752b4a298909b5346292e17a2b421046ca34e45104f87325431c9b20a314254a30e340c4584a95a18aa28e21462fc3e88d12e0d44787113628a56972988828229721d44c8c511e354c281891a5784bc4f88228c9515e25d7509a6548287d14d4c40d52d08a15a2a88f05192a4082113d1744684f81a4552b5450a6b3a6a82e8d531521)
(k 9 30 0xc4951aa0e72b47193e30c258399261ec908631312349483984212a558908721ce234570b8921072568591d427c484e323218cb09290ae3548289a0625e8c5024c3d88327cad17a5c84a8fa22e32c558b30ea40812a2b87f13e4a45582883528a5e8b92dc3a8349aa1264091f0bd32c32d030ab055ae246ca696934259c6a9752a24643d87513f4843123a0621c5410716645d48705557528a2345c8830c5130bf1741c48e9212545e95a4586a9ce42c5b88721e4d86a90627c9c85d1160a4208430f620a908408ce24c2f86b2aa31438841c810814c48f9191ce0ba8d93b0d60a49c84091b1c4575150814b46283195615646c411c60e246d552542047509791f256388b310e0848a8d50c62345e9212b4036288725186283dd3709354c8b8519c626e5b85e8f64a840a5216e5584089caa24bc8c840a2e5a48a9290968385b9395144c47505d234205411722821025190719620c3885d11721e899590813dc288b718a21cd52ec262388ab23247c418bf0ea17529eb393b10622c2e8f708a5145f9611312545148d09f8629095a0712b4188421162881449520a5e8a09720510d4254712063e8468598d23dc6b8569061f4289aa1aa4089788a91a3dc5585117a5641c49541cc7)))))))
(br 92
(br 78
(k 9 35 0xae91e20c9193325a42c578a72621072ec9f25a26c9d9230fe4a49b91923e16d5d12f43c27d6728e11a11e5288aa2243c829b61075948b0995545148295a5f8568479761d48c8a1246c288392609f09f41c988e72fc9b91f0ea2844d91952441d4d0451ec1b68389928c8d836ce70db16cb713154c27c20a5249f14a57c228a325e48ccc9850da1431c43fa3e14a9d81cc3ca22468ab8afa0e59c5389b26e4ec3fa065f8a11269588896611a8b813e8397655c988b72362064ca1a0bf27e5bc2fc9f444a391b16e2ca978a528a414a685f9052b41b6a492b58418420c28a224acaab322221b4970838c20c2b09ee11e0b2838ad2ec332265150ea1e4a690514a5147109f0db4444986b047841454a3995132468988f62aa4acbf9472822b475232222528499112dca681fa3603f5fca392b1114c4a68ad2929781b632a224b47b9190c2294a6931594265450aa89320659497a56256b094911e2eca687b232828a291939d5d0b0a561ec40d7f2aa46c1042b52b0f222856932c285b8f720e5943c9491322fd0d31c2065f9370fe47c7391b2aa0da5b8a508331c20c7b20a1d44154d10723247822d2b43c25612681a92568a49432224644788d16e29a229313324f860ca6b12444b319914a3883891525e2fc9f9074a42dc2dc8fa2a46c8392f046a2a2c86505fa22504a511f28c60d652be146a683f95a22425e208ea25650c738c228414a88961082644a08a33024b4328932622847106b292a289588792f444a693720639d050a32ca415195740e2aa9450a11248a8bf434c31430da57c2290b0b24fc959171494bc24cc72322cc39c968aea2a24c24c8b0b25140d5650db284b70932b411621a388ea1cc1c8450420e2b08972624f8ae96122a0e286882b3a5948d10d264d7)
(br 48
(br 160
(k 8 22 0x146435390c7164c294a524b083394311b4dcbd0bf15eaa86d0a54ac28c830a542c31c979662fa24c8291503a23c388452ba1d4b7149107294bb0c49611f45d8831ae1b4970670ea434478868e24d839c7b8af29628c5cc75206c889725e0749b8452ba104d51610c7a0e2dc4991525620cbd0c516c3888f02d1b4aa85ea1a3226a91220a4acbf9570b21d44191b1ae2ac5998927a47c739072044149ea9a08b2fc294c716e28e619391ae14a2052b0a54fc414bb1030972f44188f0822dd450bd2bc2325291225e455490b7126aa8c0991354ad)
(k 9 30 0x4c8638bd31a23c4b8618b343c5b8a69322369584c8ad41d810a56442484ca8a27a5f8c52aa1662f4638ad35c20e4097617630c71072132288d69aa4e41166d86d8b32162dc91926126a588394228a534869232f42b4e722a4f41ae45a3613d5346b85ea8e42c7388f1b648c5d8c520e89843cbd256354838ad27235d2f05b97a2cc2dc9927638c3688329241c4984c9b617c4789789920e8a9550db2ec46c919151c64ac369aa3144ac5250d35c534a128c25c39d0d0b716c2293f2161c45d8db2fc48c4bd2b1ce81aa222a5248b8b30d535c4b89311226c1aa1d450859292a88971121ac4d9322b45f86518e15a5e86a96e4146295e1324b44786316e2bc25c23c4b915264598a31362ac638832061344552b18a368818aa1aa568958db1666184514a0ad1c493063a064b45992b14624c36d0f105534544d50d545c8d8a1a0e35c8107d28426c638af0fe2862645b92b1171ac8d86198a41c41c7d25212e50a6e26e2289b8ad25a45c8d8a305e28430d2b18a2583e89b16c2251307b20ca6819cb72cc31c89a160992bc638628fe45444c9725e20c4bc930b631e838b308a284d72f56108e35cab93f0ae13c1a8af0ce414b292b2f462919286144b08c785797a2ac5f8bb18e2cc2c89b09b17a978ad4e425c391614a435c5f84912e26c62a1a22a6a896b325741462b473a5e30c28cd50a346c6b8b315628ea688a92d1e48108b0b312e958d52aa35c5683911e26cae96e1aa204aa9390ea3686b4d515a3886b96128531))
(br 60
(k 9 30 0x2f420e2dd4513628c8291518a5092f0bd092969191aa1442ea3549692b08141cb797d27a102a690518ac0a92554204248458a32566a93f15a10711e0c49eb5a39c8995540c4ed850db5344bd8912e15a28ca697a30a204a694217a342a495ea8a0e5148c9490da2264652323647c9b8a6a7625c5789b92322c26e408d52362dd2b14945c638a297a314828878f714e2fc6b89723e29a8c82112b2f4bc84920a31c8b85eb12d086a98b36a6b43e86d1495d4c28bd0923145ba5a555c112b1422f52909b2aa2349488f0b224c5293d1762064ed4929a9c848cd513b1ce0d548c3553b28a40891a9a20e998a692e1168d80d481594314528d529a18aa2256c48b71152f48b89c88b31225c8f8bd18a3552914208a108af09231d0d12d03f10d12b25e30c5b8bf13622cdb0b6515290c628a9d8c48da28a73827c8b4fc39c51097a0e39d03544114210c545c568c71c410309b36c512ea1644689b95e22c4f94d31228439d8517aa88c715a2080d71c45d8bf12916ca291b43457833a2aa52314358af236614d694536c81894a5e5e485965544ba9d10d56848b828a9231c5e8ad64415a1d4c69ad1862345e91b204228252ca2dc9c85525a12f454a288d1362881ab1228446d0d0ad21a2488a8e2272629550a28a218635c8b8bd4544094918a368aa832a9a94a6210212e2045b8bb17e42c56a7619435d6d13e1554ac8f9310ca4b49f96d4a45b55f22e09e6385456d1d4898a7a7a18e82882a9a22e545651072ea5546a8e320a4f49f8dd8d54ac50c859862169d8afa2e27a45d4d5244f4b294a21e50c8b895a0e44c294aaa525345d4c711b2ea9e82ca7e2065548a8a54b41aa519131b5850c2a2a5f4b6842d3d181534a49150d7116a8aea29a569430ca0fe2dd052f511)
(br 36
(k 9 31 0x262819751464f417e528ab08b3545b9565348295716e3dca993e35a9f8d708fabe41c5b8230ea638528452725546a99d0b26d82682a2ea46c838d515f614a294d10b4f45b919665411414b4624e710302d0ca2aca28d55049e8da0c4224529754347104216e2b5a11322bca48bd0a71752f45042f8530f63f86529a35422c830bd584a492d0a740c5048f0e22062066d976292234479ce2ea234c70bd1164c86b489aa220c4791918a664b09a525a4f44695e0fa8285d8af11640c9794907b28c328a48ea0629ea62146584868ab14e264578bd2245103e9760b41c4a50971052dc2693d2f46283e94618a368af28423410b31c5b93e2bc4ec5b07119c8d93708597a594ab0ab1ec2f4a310b15e418d50ab2eca68b3504538a1132314410468a223c4c86520a4f44f89714a224569890421c8528c70d505d8c718c8b8b30ca8e29794aae855a2a08a4543d97536c554718c327a31c4b8bf07a4b48b30a036358ba8fa2bc574a30179aa27c818469661c42292d22a2aa638c327a1ac6d1750fa3a82890b2be50c5da9207131c6507f14a44ca18630ca4f4bd0c729217c598510d61f4294bd14635c5788b29a06a1f4110b71d40486526435c5d4c32842ec164a50ea14ca68e32da0e2a1838b0a156328bd08d264264a108d0e22a87d1410b2554188e71c6614a6aea0d6aaa95a2a1c6a481f5494c5050590bf0750b24e4b098e4c84d1aa0aa188598da0b41b4a106d1c4518bd10511)
(br 42
(br 99
(k 7 19 0x5290341c41d3b1660fa539410a2839051120cc3595524c4bd4310747c5fd311ce1ae4ac5054746c1341652d2dc0f64097a10214f46c96955584585a12062925d8988a2164449910c41c4ad04da822244103d89f2fc2ec959b617e988410714142946b0a505b4ac6d8712dc4c45308fafe478a188d35c1645285b8820bc8585329a1c5550ae841234164712662f4a494d2b511)
(k 9 32 0xc30d624c6b8e226c558bd23217e5b85309316e468889050d64645b87d11a1c47b107232a4887a9a16e86826c3397a2dc35a3622435c8f0592762245e95a354434434d517e7b85b85910238c55a2e1aa5989c8144db11e29c2d9ae13c5f88691a0621455d1361ae4b85fa0617e9e888a0a1ee5284698607b5048897a1ee2823548b87b0b648c2ad1121e6d90511f40c4b48197e1ae2fc6aa560bf41c970d71ee414330db14e41419a364086b8821031b6388a71862fc8d93916e448aa84f83996e48c4789744c574bf0ca514529491ee224ad22c0da3898a0e221e4987b16e18c4584990f09a4443d841a062f45b8b311619c7d06d27c5246a88897a3a85992e0a417a36d110a22224184b8f617ac48888ea5044789b2ba1c8a383f1260ce5e8650a527c27cd509f39c4450f1612221c53d0419aa23c4f8c31d44ad051152224ac7387312e0c659804a1a6b9021491445f8e70da18c22cd70a52cc4d817a738a218c368ea0e2504db07527c14a720e25685e8820818eaba97d31a5a4b69612aa3140a8388da2aace9a121a524434859aa2b440c3134a5e48928c2340b2889aa0ca2889b097524144a30a709727c7b088a924786a8512cc1f4085110c63a88692f17e1444b8e20fe0fe4f8bf14e26c4b8631112341c4650725283987f1042868a8b090f222d68d691a2c24550b1ad4644b5b1057dad58473b1222ad083dd315f46b5290db0cea2808d025c94546d88f0f639c9f9952fc584a51035a43556d1434f450d0d2822222c247a0a098917724092925b43d9412224154d41c918e32e65f4a093326e43c959292264646b5611152ccb49a13622bac499d0f6166528a4a1a17eb693d15d6a4c686aa8a276a6aa2408988c32b4bb))
(k 9 25 0x2642fca89315141074acbf2625548d92e2dc0b316c16c879169d897a3e6a843cd517e5549c8b70fa9683dcd539c3548f88b35c354898db14e1164d89922a8884583293207d4ad112f42ac8983297e36c6b93d2722f41c9120e616c818c31121ac9e93917a3a83a8821ae2dca28c328411a47c7125a2245087b3421fc8183917a1d42898a12b2f4478970f62dc26c6d88f4545584093e102068288751152cc869192641890f1fc4d90b28e4a43e8972824c4958b71161024f84fa066a831e17a9e3e92b354719412f220c5093d21626c4451555431e454bd2065544f97e0fe4449590716e6183a8821112644d8bd26230c4f8ab06a114478290ea10539115102284710750e2628329610e23148928c11a35c1ac59444194599032922882897e0ca5549925a132146888b308a43cbd0513149e90d0c514e20844c511d41ec4f93711643481942224af09f11a0db1c43111225e4084d8af1442ca27e95ac2044189550a21645b9a12642047504f96e1d44103283189b2f22bd1536c2789885e11a1d4b70e342c5558516622a47ca79071b62bc4544423425d114f4c7))))))
(br 76
(br 48
(br 136
(k 8 25 0x13f2549ca5e36c8a8a115a28c5dd0f25a25e6b85091a14a8e84eaca0d718e439552ca45c6d95311a82a561ec31caf21623c7385f8388a1254518db1152f44e96509d2948e852a528f88a8db14655834c2551b2a638c5cc8298e474c28509ae36c2523f85713622c9695312a4fc3c93918e5ea5642cb705ea5a47c5952b12f4a435d050bd51c39c9792330a4ccbe94d0a159439d0507536c36cd3545130bd081294204cb1c62ac4545cc5b2fa12aaa94d0da63831ca55942fc9d0c717e2945e85919507)
(br 176
(k 9 28 0x14a1e8628b325c6588f2aa1ae4a8144a50b72841a9461028e809516c8b05a0fc6b89707a62a1e0a312e4346297a2e88308b2524685e84b96643c6b8ca1ae40c519561421424ba2a21a17a518b306922c858830bd35c469031565f8529490d717e4648e89322c6595a18a2ac5688692e6a84548d9292265e8a123a12a65835c2f23a8685b10e17a59856a1e354af14a3f91d0ca3547b8c51565248c92d12f1362ac458631cc878978ca9ee598528f728c20c2ccb736c2f4a492e0931161fd0f23c36c254b317a5788b9c616625a5e90225a4ac5ea262ba1666293925a18a8c9131195946a8db6f432c2b419c898571369597a46496831a724746d883156554598d511e8a8414bd0ad4544a9132324b46d95511e2bc2f4cb1c65f9a6096474478a28459966b86b91d21e5086b87f2544a4969152dc35cbf04497a9c8ab1b422c658db1060da5997122a1b686859956354568414bf1ae4093a03a0835243495a354554a69492544e4a509595a1a8858ab11e2cab890206a454a494551c4e5070b30672950d0ab1ee2951d0cb0cb5745f9491062ac8183f3144746d1370b7314a690d15a5e82b5050f73546d895032a8a20cb288721a4a4bd20e15e558c535cc7)
(k 9 31 0x1435244e8150d54a434d5516e2aa52840a9a5143545ba5a1ce32c464a52fc2045c4bf28c29a2dca29495c4ab05d292838ae88129a8d831cab5943482b5490652248397a12a1d4b6896aba25a464d521a46d9125e2bc2523589b0fe698af2948d96d2ca0240e85d0cb5148e88d0da06d60457a2a1d42dcd710341c46c9510b52415a658579ae234698954dc0fe5285a15e7186991e22a2bd0d0b72aca10590da35c0a88b25a34d3902eecea722ee6590b3024745c46b1c44b48ea8e35431d0320e4bc8d83f0d26548297d2ca074d08bd12d5a4a28970cb286a49193140a12cc5250f34c2cc2ccd70949ae4b88796e5e89d0d316e2b4cb1530792dc9594910224c25ccb13c2f84d92b16e12e43c4588a9a635ca49423f89c9373145584585e9372dc8987f29e9f88f0b7146254b288f13a22c4687b27e2acbf15311b4dc8e9ce26e718658b713a2fca68ca9ce35d1908a9492f46595e11d2dd070919966a8918cb2724ac4991d156272628970c546c2f54d0c53550d10d0bd1192959d1654e4c28c2a8a20c3a86994235c828a49452326294d0c5354db0bd15a644a289d12e1c4519531c60f68388d1332cc49891a1615e8e8ab1b62846a8c540d51)))
(br 78
(k 9 34 0x1036b44a55d05baa64bc4688b4ac4b89f0b243c6d2da0f43a81d06d0cac282532218125a959a535a654a392930a20c8783d04ab084f9562b4a69190bf1968289790b0f65848794a5142dc691c41c45450535c3dc578db1566a81c45b8ad5745f9850ea1948a8821b6455490ad1ad21c6594b25e2cc898a30d636c5f8818d55443c8638a31d40d459a161aa2cd451711961fca695125252831ca88cb0b20288713e43cce8754141fc4143935c46cab20423e23e4bc5992d31c838cb0c72dd1522612e4544586d0ea39c8b8710bf31ca69510bf22e89a0a17e12c251490db164d28393820bf575050ce664368ca1154ac8f94721e13e8b95316520a1b45799923e66ca390f22e328329b6a583d8c70832fca50204bf1265543692314e2cc4147f5848b97d15654c738db12b31ca3a061a90e22acce9650ea2c8aa9a92caa899112e22a6d8b72c21b48d12d0bf47d0b4442fc234294e721e2bd510e21ee638d74341c435c3a96e104408389aa43c818db15627c73)
(br 60
(k 8 26 0xcb2b4c715a5b8568320c72b49f0564541745b9651b6314d30cb52c2b5030ad0ba31452a320e414a388a26a4518514968e22dc4f90d22a28cbf0eab88a71750e88bf1c43292a6a48c98510232c9f806a1a0e2a281c4c520a208528815942551510d3555117120a35432c4b056aeaa992f2964e45f82522a1f49699108228c62a922bc3682e8d31ae18a5b8c715e41ce089f0da294568652f43145b8ad0d229c5792f2922f43692e23e3141a87511e25c17a6992a25ea4847a6e16e8686993e20417a204d329412a62a0e1a64589b11b38c4fcad2062bc1ae5b88114a22e56843a06252578a8a7e43407c25a5621a738a332ca10e084a8e25289f0826346b90522a15e508d30ad5246d83597131a6449c8a9a921fc8597a0bf4548103512a52438caf10e204638651b511)
(k 9 28 0x2f4524a323e8f996a492925a5148a9570b34bc8990d20e15a34c31a8615a2c8828bd17e2cc9691614e4b823c4b8a720e2fc8587f5841a88e8b22ba9490f21a528698bf216174a320420834c8721a48c7386593e2cc32ca70d315a8584b9b623c34ce303514e28cd71565082b425e569965345588aa3e196739021a420a3207f1a618c858699512cc812b21942c8ab0826a85091a1b64dc29cd711a23a5585e8961960c8234a108412c310976042b90b08b10442ca317e31c2845b1666284b8ad0ba18c7188f17e35c2c84ba1a2cc6588293e4642085092a0ad0ce35c4795523a2cca111a1044f90508d0b22ac2d88f2322249d8cb25a4a9a617a3484a9161d46396e052a3a658b329a35c949190a14149c8bf18e1943a8ad1aa2f49695e8a94a5f8e72064746b88313e28c57c9529a22c47812e8b89f34c539662ac1fc34c632bc5843909c94a23cae88a92e22c8396e04597e23caa8d75845104a94a348a988f15628c578ba17e85847c879a62fc5785d38c2942949511e6385b91a0d61a65289723a5244691507a328d49751d51110d0af2cc8782dd2b28c4b87188f21a4f84a8b72c25941d8af11e0ea8d9ae16e27c3d89b21623c868af16c34c8104f4fc8182163a96e6d82ccd351440c4acb34144544985244ba223e9450f61fc6593723e12e1965190226e538a1a0e1464d89b86ba22578890298fe0bc8b8e714e16cc490b05344c8f90711235ca12f42dc498599963886b8a31661c45788d2721d45b85122c8c81c4b31261964088b12e2243f9aa0d529c4a92f28e27c9c8af16e444c70639ae27c4787f12e1448385d29644c3a951102444828a32722bc5b9560b32044f8b72fc6d))))
(br 68
(br 144
(br 141
(k 8 26 0x2c2294468952764bc8e90f11e1a47391f12626c578a304914a31c578a311a23c35c6388b282629452e24757512e2ba0f42bc2f45796e0792f4d72e247447aea1085296115e2545e81a09596e104bd1a633a2ac8b14e1945190d11e4744688112a3685284f07a12eb08aa1ae1262acb71ce2544d8e227639c8f8cb2740e6574a28925d4528d30ea20a314a292e2bc4e8790d250823ca518e2546b86593a164418ab14624c7391f14217a2e8528ca13a578b0981314610a08810f65c4309450d221c1e97a27a5788d1466148e84ac5788714e2aca531c294c312611f31c5508b18e6589d0cb25432c5e86ba822044a879414ad)
(k 9 27 0x8c93d1ec15a8b96e44ca08295192465149f1054ac2fcc30f728c27d1f1ce17a4b427ccb15e06b8c27b9466343151d0a303428c830af43c1a45e88d18a3682f4639371ae314491c6ba89d1845d449136434068c714e27c3c84d0e61b45eb3a2b221a5294216e1ae5189b881414968ba14721eb08bd19464cb789d19613f2f48784231c2dc8e90f184ae91f0caa285d4a5154294518408cb584b890533a35c5e89d25428242c4f8db18e5b86506128c43c7323c17e5287399647413c5b88b27c628c71c42fc518af2a62dc11c4e8871462bcc309535c184a589f34c14e5297a2ea8e82482a12a3c81cc8b13a2a89b90550447cc29490a54f44ed452da2768e8cb15e2de574684492f447ca3a8214a0622a82a6395a23e5145789da6e2746d86520a314738a340d431a50bd05b8e6639592e24348e8c31ceba99520a0924a89b0b71a630caf31a4b42d2ba8b7174508710da0e26294b0a52ea1cc569460f4750d709f1ae6589b96e0c26544689318a1d4c714b51c8e85748728e284878f718a2ea5e84698e14a414b694531ed28398a364c32d6f11d0bd4dcb74ac2f48789518a14631cb72ea2843a93614618ab78ba26e4743d87517e694a38a315a5785689f14531c8f0c719634c4ac3c95a42c8c85e8c317e464c512928c35c8f1ce4b8c692b28e31a478a122e39c51a06126234cc98b0da5bc9b82592e284578c513a4a45fc8f28e184ca8a347d2f))
(br 160
(k 9 36 0x11a0546a8cb17a5685588b28cb2855a8a0aa0c26391e0f428d050ca15a4989b0ad08f90738a675c108b4149e95523a47c8d9532464ac8c8b723a0bdc127e6349b95a4b4611610e4126ae91a1022a8638bf1066c4498ab1364bc2050740c2f44f45f94f1364bc6598e3dc1ce24a0e52c17e56a0623d750ad16e30cd50ad0490e66390311e0e8a98d50c23dca30568a350c8d8cb1aa0f4310a30c720431cc31aa26c8c93f1a62dcb88408aa3894a1591c50d0458b7294116838f60c4498d715635420c710b72fc12c8f08f28cdb08297e30c9485b28a54c3f8528aa31c20482a2a18e2b5391392ac1fc2a9aa14622c8696e15f32c5f8b725a524858c72a62ac439a60920fe56ad20a31c4b885921a34c9487520a5945b86912616c8d0c31561e8bd27c31c6590511e4346d86513630c5582e8ae8e25b88d1aa4b87182a84931cc28e72362ea5e86396e17a559452ca13e18cd50d54fc22c1549f1ee2fc9b9452322dcb2a5617a22c930c70f422d051b64344d88214a382184b297a4541895e18e1b62fc738a986923e63824a060aa8686390332c2046117a164a50bd24c578a213e2ac8d99d28a4e4828da15614624c9193f11a42ca19131a66d84e4ab1b44792f05b1fc434368b70c25948b2924b49585b9360a265824cb730c16cbf1290a234834c7109c8b21540e87531ca518d18e5785b92b17e16e659072d254c258590ea35c1a648c611061d48995625c499b10625d4bd31435425627cb723eae8ab0ab20c5f851455119354234b70d23685656133a868658bf35c10432cb7103184590ab21a164a28ca17e2ac5ba0a05b9aa6148283a2ac5f9b133a1841c50d2941b4af09189798e0d2438b727e27695aba256c297133a2ac8288580a8d518631c2aa864654915d5143548b0610841c95a15617e6590728e36ca290d1ae30c8d8d52049d)
(br 156
(k 8 26 0xda18a9484f89509f2949f8db0ea2346288f0da1862dc5584d15a40c7394615a1eae21462484a8a20a52ac8185b1ce868458d20b71a621ca505297a578839b61b6479030af43432c5b1262e2558529aa11608d126b892a1c65788f2b42b4458e221a3c8c78950ad1c44acc528c15e368838bf13f35cbd08f40cc094905d4348a8629aa1e41c45294618c2c8420b7414968cb2da23c0e8550b21b4da88d28a5548a8d51462ad291842f4c891d2946a89503a604578c227cba85849507e4692d1a1124575530b22e218875010ac22dc2c9810921e4c50711b41c8529614a4156248795643425588f15e5b4b29ad2ea0e49495508b2945389f2b20c4289150ea2b43d07115a24c6a89f14e0c41c8492b21d428879104c7)
(br 80
(k 8 24 0x1b49689f23a4bd5926e6443488710d07f2f42f435cab1b430c6906224c4380e86d4542bc8d03698a5743192b21a5184f89a1f56115913746c9184254c468a325e40ca395522a1964bc858d216e1b52b06d4a5614141744b98640c8b8db25e39c318ab13e2348e8da1343e8aea0a1a59d0818db1745e8c20871595d45d1e41860465b92f1562350527405b892a293d0d28295a12e4088587911e39c438538fe2ac4d81ac9483d5149695d0b25b86998a2342b4af0d2184a504faea1b475)
(br 176
(k 9 29 0x9506913aa993d0965b826ae21b42746597e11e6286b9462343544d8b636c10727cbf40c35cab0690a52ba2ac318a30c44690527a27a47495042464ad06918e40d0d10e27c8a88331c8189b0ba25a51827c9527427c659174141962490710e1745194e23242c7d103234274db07d25c25a9590b28e43c239530d236c619490ad4ecd321a0ad32cd70cb21a28c6d87d0ba234348d72064548f0c71868d8650ad0c3294d510319636852956408434ab1b640c3d8f718e13c9788f19613f22cad0d721e2dca48f71aa5189b0ad27c5386394a1449306995a22c8a8a70fa35c868970a541c498ab0f620c4d8538ca5e8af09d08b35413a5b8d732c2684587e22e3d88d1b616c4988e95611e8190d0d75242aa6290d1034b4a495e1b628c438ab16e32cbf04a8ce528558bf14632c6b90216e32c5285790525a3690d126175291370cb1332dca190d20e338931772545588d92b21a594a494520e0421786518e24c4b8cb35c1ec5b04d96e16e6ba1620cbd1490c720440c950c34ac498ab02a98e2551709d126074b71150bf514bd2b432c4aca315a36c9484d14a31c4a50d1c461)
(k 9 32 0x25a2749e91b12e0f4d88ab0c21b4949490ca45409d32c4991f11a1ec4795321a1966288689f28c28d030b736c2dc6590d11a47c4989735c28c659a613e1965298e08d67452a3614a1c65184b1162344d8a19a6074478812361b44b83d21aba847956389495c41172948d87521e2ac6b92929223c32b02d088e99d2be5ecd89692da5249486522a83822e4e96e4ac3c84598a40c196b888318a2ac4591d294d094914e1ae4348c86713e30ca49553224ac289a114e4742064090d3222543094a1e4c70ab12a64483919256684a48a725c519aa2bcb887912e2bc45cb70c732c5c579145664096a2b0a5f4d69050c42089d018a8aae859157254519693420638924ac658d36048b93728a0f482a92143524611431450951aa2a96918e5257115e8e84091714630cd08af46c4cd0714913a454d89a107a1e42a90520e46c528b73228c86a8d20c721654c492662ba8d93f30a694068c30c70f45192b4f41c95a14e256638cb1264345591b2525c44d86d12e5e92f))))))
(br 78
(k 8 32 0x16e1ec23c839232864a43897612a3e8f60fc5187f20a47c9585d91a18c418a792e0a64d89336c2dc6d9052365988989555c0db2dcbb29c0c66d9560ea4385b8750f621d150db20424c5b9570f621c8a95a22c36c2866d92f20619c119291034550709720c21a254b74ac114b308796e538298254712062348aa0e3a89b89590f4bd0508f20e718408b72b44bc87a162162351f0a68ea2548a923166414a492139cc308f0fe30c2291f1ee29c57856882a564345d88f14e21a8a89f9ae5b83f83f92a434478e310647c91a862a24585b8f620a408579431212b48702f1c64ac4fcb315a8b84593640ccb)
(br 60
(k 9 27 0x18a6b89522242c8692e3d8838750bd29ca308723c38843446c4b0be43c94886a0e21c4906d23c29438869314308478958a72f47307311e6b96e1b64d9a6534ab91108242ca191f106256538e71b607c1d8711360e66b88f27c11525cbd13623c5195a14e8186b8a7206434888e71a626c528a311e45814a5b8ba92a699c6236434538831360ec1d48f20e5249f84f9ae28c4384b9b61848a9111162b48195e15e12e46ca290d45c919211212b418d8d14e21c8183991621a2b4bd1512ee9b8f70974bc1cc124b721a2524f89b9c648c22ca74ac23c5e88b9c64984bc45a5624cc50bd28c434e70bd0c522c18a9792e27c2dc8f1462bcd732c1a628cbd08a94642ca98a723a3a85f1360d44784511627c810af05323c36ca706294e5e8810954fc5690307314e23c9f13d15a458658b739c35a4b8bd15e40ca488141c2dc2dcaf20e71986032c9f21a28c41a52174491020fa1a85295a0e2398388a9a9a1f41691125424c7510d1461286ba5a20e7185147f23c36c6186ba2228d0b09530a4dc8b86313e4ac2082d0db41c41c94a1a2864844a98d0d24dc2e87520a4bc9889325a444bd22a12621a6d8e612a9e883847a2e718ad2dc11327c8688132c32c931462b45b9360d22f4d083b1c612481895314bb)
(br 36
(br 98
(k 7 16 0xac83d21a4ec828bd012084e29a10e3524ae92d06d1791a4b4895ab255445d49242ba88688b1766845ea524c4c311a2dc839490b743425c399160b65286188390f2562588d1c43088294310d2bc418d32923488b91d25681823d031ae4ac9b9494bc2dccb12f0fe2945d93f12b1a4bd0a71172dc43cc308b0e61fc4182d2946b834a0a2f4d48ab25561)
(br 130
(k 7 23 0xd71764a4970bb32c888ba9464ac56c51a865e83f91a1c4234a511e12e4f85d9b6176558898a30cb1764a9450972cc25cad08d27cb70971661843889f2162360fe4b96e23c558da15a2544105e99617aa189f1561c44788d22c43c989860c240c598bb08f32caf13710f27c579471461fce3)
(k 9 33 0x3e9762346188107f32c8d8870bb2b42b4d30bb2ac15a6195922c1ac0fc7f1560c26b929102234218c3206368698cb2cc0e6176618a70d61eca68970a31761845f09f0b4acaba11a598870e722c578578bb0af2dccb0612b2698228fa19619c2c8d716e2e842c30c4fb5235c338ab0b22cd5d1961f44391d1a640816e36c4584f2bc538731462e8710a72342dcd705e0b72347f0d320455aea1552ec318730838cb5749725a22c2dce29a627a468baa3a3486187b11e43c358b31960b320c6309727c32d170b735c2343d8fe3692a07d12b0a61645d87d4349488a42cce81f44387b27a35cc291f252286458ab1149684711b42d891a9444165951a928c2223f91b1962dc6b88b0fa1a8318a316eba85ad7506a4449484d0e60f4369a60d61083495a5e853c4a8db2dc878658d64f8fe838170811cc2054f0c21f441c950762522390d0332062f49185e5d91f0cb20c2dca70b75d417a5ba3603492e5e95a1964585d9561b627cb311142c4782dcdb0952ec598bd14e4848f90b21a61845cb71167181f41e97a40c4088314e20e32c434398452dcbb0cb2cc41cc305b92e2044395a0c64584b8711c645c8f943166baa5619610e5b95e0af50c658b74b42ec30ca70ce468358590ad16e46c558a715e9087b07323c2dc9507332c2cc670568e62ac810b74342ea23cb722247c5389f25c32c8b0b318432c4346b0e61025686121e5e89e8e325651c408659169685388f30cd32942dc2ed171064ec4382eaa220410e27cb71765244083fa1a2e648d4307e35c8f97a176b688683990d1463f91b1ce20c47abe0fe5585ea1616616e9590b30c2ec5b89f21a0fe4a9172340fa2349d83f1025d85b92e2ac7105991a084658bd2520bc2288107f1c42e85b8bd0fc2dc9493e16616e5e8a34442f5730b738c8f8ab11e30cd305746925c478611761022cca32b515)))
(br 24
(k 7 15 0x3a98642c4d8b712934c0ea3990556434cab0810971a6b089f0e65e8ac84511ace8c503892e234698a716e3142101759d25c828950ea2c86582e8b228c8b0e321a46c878d70b25544a87518a08d4552906a5784a91b17a27c718c51ae41db1)
(br 54
(k 9 26 0xea6b97a2425b8b31864b4418338c314e234598b733a9596512d55430d1d0908ea40ca88cb17aac85442910214661a2a51430c95046955196ac8821964583a8d7156578474216441c6da95928a22c108b20e6186ab88d14642c11e5b89094640d4308f4bc2dcd71554a44088297a2ac42c1d48e90d20a909652624a51b09717aa285b8bd1140f624c478d72dca188d252204a28bd14622c22a0e1a630c658bd25e46c518479028a88d8cb16e0525189b1432522f5070c322d9d174564909a10c317a46c968ab6749498a08e8b7106398ba2ac9f8108692bc3f832c6922c2aa3491e28c084624aa8ea0c81a8bd19640835c1917a6450708f1c64fb6204a9a612e6596e27613e8298622c434c50d72ac2550722a12e28c0245d07f2ac35cb327a4557508d18ad885990218a234591c41264b89f1ae20419c4089f2f4468ab0b712a27c408830432ac4694314e61832c970fe5986b8c51c619c4788b21a40c8e859a5e21a8a8951063dc658bd0bd204a30829861ec8e88305d35c6582ac2127c254db0fe2b21a8b32bc4544685b87b174254db0b730c0686293b23c564a30b71c42dc61b1212a1a86290d4a4234b30732f44a4ab0b3204d358424c8784996639ca391d13e20a6d9430e2594aa84b9ae234414c30c30c31cc9511e23a51c3f89b13e1b66b95e0af2dcab08f98645ce30a31ae8592b1d45391f0a626c918cb0ba19c388a328e1141681cd170a626c3e9670ce47c388451460b4b307614e4088f15e1462dcab0b743c6196534c254858bd22d11)
(k 8 22 0x186388e27196e0d230cad09535ca287185a1ec838598e600d30c5b91e256414a31560e24543f9170092cd0d08f20a5143987f0f635c46c348a507a694b290505a1cca28c32dcdb03890b30d030348ab0e62e825c7322a2ac5195a5e8698ad19623c5782ac0917a42c518ad1a6294c322c0e63490d0971c61eccb25e17a5b8a687123c08cab2ec1a82f44794a17a6986da0a32c4685e8ba0125183a95e15e1648b0a52cc1c50d0711461d42eaaa0ba2bc598c311a2dc3a8a51a41642e8754552914718640c4b8c689511b454bd0d204a168438d722c25ca50ab1464784b9c612a40c458b30fe5786b8559b61741695524638c528ea1ae12e5b8e311e11e8b85b93640ccb0730452542544f20630c4d86ba5632c2acbd1660f4528e32ec2dc2355517a0ec2dca51c630c5796511e36c459a6888584bb116254c5))))))))))))
(br 105
(br 80
(br 60
(br 138
(k 8 21 0x33c4344344f9c65b85b8a612aae9111310fe8194911d5cc448c32dc7493723645c858712221c64c8d707628a3988720633d2b01d49f574ad08195e15e658b225627c810751021242e86d08a28c538e321a1c43e89513246cef032d2b44440cad143614388f704d93315a0945d3a42b5490e32363e8384e94343a4a992a5d844d5d0fa2b8ea8883b02523c40aa263499856ad23524c9651535245450d1514c4222a89a936a594a490d2b2228a89c214f544491530fa1a486857102564248e119ea284c92a224bd)
(br 98
(k 6 16 0xac95114a1d45389b14638c5154512a4c95d2aa25e908a3159524868a28d211671aea146388518cb246554b297d1c62948d8990d2ce88da3a4c414a35c458e232c348bd0ea474249430ba51529)
(br 82
(k 9 31 0x2281d186388492fa3a49e89523a5940165b8ef0bb3a51b11120633874a6e2ba408a74ac3d94d0388b70f60b4bb06a534a78950921789902f27a4a4cb03bd5d11127a17b0a6549093118d534bd0ac8690ce40c4088b12627c65821092184678bd4ac53a1a12216c538cb11f1dec68cf132474e311213e1cc6593624232c252ae894b0a8894f0b74f46151d00b30c594490bd264474e9112de85554f19638caf0408ea17a1681d1862bc5b89f044a1e244908b20c2a68250e21a48e8492b420413e2f417a5630d8929a0d61a49914d0e23a42fa9e1961965e95d0d2164618252b4342168e92244d88f90f19e718224ad1d27785b94e15a2dc2b4ef13643c44c9f10f0ad3bd2b11b38c2dd3d04bc9753c569ee0493a4a7074a563bc5688310226ccf2ed45020d1d2549794d28a57490857a061965684f99e22c2dc6244ca366d8889de1d20fe56917204196a292122e44c488830ea16444cb7121644ce8692f575)
(k 9 32 0x18925635c4912b15c2dd1b02152cbd14b3a429aa791e0bd46cc313622e71a8a30a3a55d1144f4710e649c308351026744c91132a28c538af15a15a204a8835cbd4f45388996e20654cc3089a426d85e90352435d1d0b7986778a6a1a0e632ce35d42564f46344f8e332c12ea28fe236a393724e0ba22c8794926e6b85b8e21ae748a29293dc7781a4208e32260d43882d5147b15e0ba594659bd1d21849387105e2bc7191e228a2aba674888ad32a5d82dd8915d2064ec99850c5693e21d2b2ea28c4791b30215a409510b736c2b4ef1034f450d1d0cb4343bcc31d46247d0a4aea3bc61a9a1c2749315540908d2248d74ac4787b1c25341fc4108f14c9e86108f24c1d87508f1c261830caf1cc23c5190212206929a06b1a5645758904a29a1688eb7a4f43a976075196ba8910e63849e95d176524e3024ab235c618530e61ec710958e32dc6d86136a1ec4f8ef29a40c408732924c8959892364f4208452b23845946916d6f42c87512209f5d50d262132ae97a4a851441829a266147792b08226c4526e56446d291c61c41a88132a29c5189915e2b4888478ac986222578ef1c6ba8e908d90d2522045944591e49c258c315e1043884093628a3d88eb7a0ba9e88a0ba594352ba654888ad2eccf))))
(br 54
(br 98
(k 7 16 0x851f56448a5e47857b424ac2f42f4d722e46c499960922bc3524c6d8cf2423bc2092b22e674a70cb21e1ed0d07798632c3d91b1ae2bca31c62b246cab03bca311e22c4f90d2c638c36d0f584559454a444c9719e9e86b95627a5795513d29c5188b9b627a878aa8bd27c2ad650a33bc32c5588194e958819c688833c6b88f30c71)
(br 138
(k 9 28 0x23e2f46790d0b31fc898679de1642647511225446c8310b2344bc8d8f625e4988f91b51c28d432aa07f07b384518bd0a34a4b307f19c4a47112e24c2e9ae1323844999604184a598450e21d4449290490f71fc992621042e8951024f86b8e928a54c8d88326e2548590313e6188f8e909521a518cb22e33ca70ae9ee30cac8a314754ca495521a1c4748950c340c6589f23c32c3f95623a51c33d2b2764cc9392323635c8b87798632c2990b095a2e4b49d93324e28c4785319e42c6591f3a51111322e33ce3042d454acaa93b10612ea391d12b4a444c9d99e49c17a32cf71d28b8ab11e1861fcd712928c07d44d0d0e642c6b8cb09723c55a9e0752527b8e11aec288588f4443dc21a7ba563a48893754c4344791347c1c2598d746c1a48688f254254384a3226718514bd21a4496e16622e27c348750ba3d95f2464ec89959252384618658aa93e8681d94623c718ab11d33c13e61917286a384dd132dcaf)
(k 9 29 0x44c8b84ad1709b8e68988ba1a5b826d113bc818c187f1c27b86702bc5d434a306b4b718640c57aa611a8d94e26e0279ae598e628c5393215e22646cc321a4786184b4a728c8108696e47c5192324e44ce305ba2229c7785d0f635c938f728e4cc3388f1462bc488899865584f83f9562047186b1ee134498b711e28c18d0d32c27c2228996654c8791b13b13e0e68b8af2dc49a1e53c4989f23e49c57853136264a394336c36cef29212253815caf28c2266b90216e47836c77ac26188ba1a23a36c4793d2061b68d9371035646b881252444778ba16e32cf755405d14625c532364789f0e203f56435c2d27645c3e9371c25b8618f6091434b308f04912e5b8d206d95e8d92b0d23bcae90325a5249906310d22e2268f96e27c489c610b0f636c3887f12e50cb307123c4984c93e398c48a71223bc478c32ac0fe3985790b2428d855a0616e8689310d27c1cc8f09395e47c559c66592a10215c36caf1142dc3883f8fa1a4a19032764a44988f136136558c30420d62e95d08222d4504a96e4ac518a707e2348b9531320d44354f0530a727c27c9909636c4b8b706a5982424a9668d8570b70a64784a8af14e618818824f44089b1127488681fd0d2dc53963116244388a30a3132124388b72cc51c8f0af0ef28cc321e16e749652526784f48f0e62aca18479de11e4f92b1961968b88ba36116a286d8f72c20d4939470820b43490b0fa5b8b583a93d32a4451308ba7a1749896132a2dc90a5e614858b09a132a614f72526b90f0975941a44933a264bd)))
(br 72
(k 9 31 0x26886a9a01220646c65829a9a38c958d24f42087f254174968c20823e81b6479031de45c9584105d2ac9504a8d28d81743491b32d1d6242f44ad5d084468534693844f4ba9121ae23c43410996042de8b0869574084aa9854b402e92a048212ba1cc349964bd8915d21a708bab2a3a8048bd1561844788d09a2b2aa91b0290847088928c2f41ac38cb31752ac2ac4b82691e2eaa68db0e65445197a2bc750ba22c4687d11b1a4b2a221112f4578711663bc8e888b0a5684b40d296a9e226b09ad38296ab22943f92a25a12823c956147081885d8a51a49385701a46d1d0421961c4478e104215c8d8ab5740746102a22426951136104469110b30e29e87d15a0f4e909b88f4441ee23c719590843391310e474690621c44a98a1596d44f4568415746d92d09e89e9651c45685344440c4f91f1de4ac3888d6c44f52f11e32c7b99126226246d5507136c70b3212b0a62b51101a594bd0cb2542e90d16417a22c898870b22684488d89b9d20cc6d88f14e1de338cb0ad3dc23c5711b38c6908713e25c1e8b2528748ad0c409ab08a50b42b4749c215a468410fa17545)
(br 36
(br 138
(k 8 23 0xfe17a4443bc5b9172921c4a286a3984b0d230c09a22418d49132514bd0d220487039869292d697625eac88d204678e12b216c5b88f10e27c4b861112084349d210e228598451752f4448e30e927c7d17515a5647486910623c4c8710fa2049983e976c2830c2697a1146b07d0452f4568ef186224a304182a02a3d8cb10223c0287d14518674a1a16e23e10e958452f430ca71c623c408ab12b0e620c2c88f1025d8ad1741ac45c778cb2ec1025d94e184968b488d1cc54c3a48d1fc1843f92b10297865aa21962f4a30558e628c9902f52754440c8bac28d85b94f236104435614c495)
(br 98
(k 7 23 0x1de1352b12a20c8789f2424346351d2625288d83992e6b886a86061444108479ae5d85d88f17c4445d4ac94a3884f5114a42921e85e9290a62344aa5e3484448f17a9683f84f8e65382951117a1749788d0f6224c3085ac20f617a4c93d11225c2c9794bc1ed512621c490929116a282949f0f72ec1ccd70d710427c5f09712c2952d14e1763f8ab32c174448611b6116889462b223c7783d09f444af)
(br 82
(k 9 27 0x29a5942562dc748676144a5590fa23c4c8593322f40bd4d11221e9e84dc8191b1dec28e95449887a0b731a2643d0622f4be8e911aca81d2889272a636ca68892521e959554535d512125411490a1a1c64ac3884f91623c6185e8e32dc4854d0bd22453d2f2669683095537a1c44692f22e7548e95a19638c38cb70594f44f4db1120ce9584b90222c20c4f9111fc7783f8af33c6183387f13e3bc6597a0d22f4408c35344f45b86797a27caa8e90d23bc6195a14d1862f4810ad25c4f46112b1f4235170ad1a42dd2d0468d25785584b996ac88993d44449c9e91290aea16e17a4f49710629e5990d05ba5e16e8f9b612e4584f81e97a06c730fa5b8811321324387b0b70bc20c8992e242a68349d222c5fc9e996a580ce5e91d2f24c54b05e47c45859a7a23ccf04595a778478749666350f0830db52c778ad13e4480e87f1d24342dcdb11232c4688b11e3bc6789729c1b61c442ca39020842ca9623e8e95627a17a2cc4f07319c2c87491625c45ccb1893bcac82355943498ade10627ca791b0e91fc5688f1472f41fccf05ea564b8599de8185e8cf11e1d25b89730c25c484ef1662ac2048b0e61028690f22e2f43d94308129c4f83889f32c27c5e96e0f62c85b91a2422f4a6817b123e83a47f27aac97623e584538cf21e3bc8d97538d45)
(k 8 24 0xd5a261fcaa82110233c558fa07d2dc5d0478fe3bc598591022acb78e10ce56840a7a23432c5991616e748c315907d2f44084b11619c23c3e84b17446d510b738c1a4e907b9027093d0ad16e6b8568b20fa4684f8b719e234710ad16e3a4959865d8a788f0398d24ac988710f62998914632c5b8411552642dce315607332c184e911e2ca1ac6195e0fa518559c615623cb74b420caca1a2ca43490a361320732ec6588312e46c4c90d14c6b85387f1c613ca592717630c4b91b11a958a30874f4810e344c2350d25629c9784b8fe264b71ee40c778db10d0f6598438af27c4744f8e611b2cca68b735c21c4693d1323bc8189f23c1cc3e86b0d25e81fc7328e3bc8e88324e29c7185e92e28c8107314e11e5788b2ac1a43584f94e61aea4a889))))
(br 136
(k 8 30 0x2dd5d20625eb595526643c528090ce264678a31d4b312e1665688f0a516e578c30631665d8264b332c06c294338e625c418a895a2ec6790f1464a49197a11e32c8b0a50ad2bc6b90f1de25c458458ef2ac082598439de14a4c88b1cc3125297a2ea2989e9b62aa4f57d1640b2554570b723c450559661b6398bd19e2ed490d727a1364b91d2aa5242c8530d70993bc8e92d1864cc51a5642c1cd0f0ef54c25d031b633c36d2315e27a4798a1662bc0e6a58bb3bc1cd0312e32c1ccb738c4842f4c515e2b45d8578d74f4585690bb0d487845a3a18c9894d25a114949551742bc17a2dc5590e38c8588328e28e918d711e2b4114e91fc2cd330ba05d3bc478e328d150cf11623d65)
(k 9 28 0x4f42cc2d1d48e838aaa5f415ea1a1a1340b23a84a2f406aea1551d44d82d1ae1345eaba43c2bc28cb715655481835cb31560ce1fc732540fe12a5b8ef5d44688705a5251d1751746784597a26c990a6a421c69e98d073524ad09911a30c9990f16e19639aca30c951372ecae9171de4ac264b316e0b444cad0b715a7185b8765542551d2ca0ba9883997a15e2b90d1a42642ec1744396e1d41a8991662f4950f62ac15e2ed8932c458718ab196518518ab13238a5a0d22924c87a0870b643c718a32cc2e83d0ef5446194d4a40872cc578b236c5d90329a15e43c950439320484784495e348164b319c2644397a22c23c1cc6925c1293bcbd0ce1c40485699e2bc6d8ab1660b30ec8591d05e17c6d8572dc4589512123c718fe12a2f4ba92d0d225238a660cf1c50d2942f40123f8518ba0ae318e30351cc46a5223c3885e8a316c818a1a9207f10e1e8cf0d25a44d83b1664cc3585d1c623c3a8ab11a11a51932132578658b70cb0fe398971ae4a825cbd4345442ccce94307f2f41fc578b643529165150630399661a44987d35c9090d0ce15c4788a9212dc678c309520c2586197611a208558bb3120d4208251741e84d05a2b4e90a51d232271836a52b1a4b4518d70b24744688b0a51c4658a79d2048438e305a4343d87f17ace8c68e33522942c8356844ac65a5208f5745595a07121a4749b81238c2cd29242684558ea14a266574ad16e36c5e9650ba3a43d12d0d221c2ba5e0d28a88a0bd12a3f85b23a4b45193121a484c5))))))
(br 116
(br 98
(br 36
(k 6 13 0x908e6369610a713127c6912a0d22546109515431aa481a13e968909560f4a282346901a6848c8412a24e41e92d28aac8529052ca5549c9450620e489)
(br 72
(k 9 31 0xa98778cb15f40c8293b29427c971450b41ccdb1360ce538530f61de36c81b226c4c29611a46589713615c8282d23c12a5291d0628d84f99e3dc1949f1365b49698509f29c690b30b4a89050955c48e93d0aed086d85725a26c298cb1441de538a519645c3282d0ae4383991b14e498598a723423c4a94626e88847c9f1b624c53d032a21b62892b09f28cc291d25a26c889aa1de4ec4795310e16c918970a536c4990313629c2551b11f42cc30a71de2cc254f708728a4f8cb22224cbb0ef13d232ae9451ee4dc8b9112c25c55904a94e5c48f8791264441898e11e3542f87f23612c67857082094328619061e43e8930f6134469752bc42c14e4f8c340c27cf70db43c30c6106133c23c438c719e7786588f0ac40c9314f23414ebc91731e58c7b88f2264d8554af27a4b8938c30a725ca30c31de3992b07303d27c468af19628a8181cc8731c45c972cc6d01e8692943e8ef1614f48e92d22227c4693217616c3693b19647c8b84d12a1fc6786a94510e16640d1106a93e658bb0db1964b94a2720824c91a13263831c991443548d85113231c659260a527cc30a9a9e144468299aa4648d85725a4445153d29c354464c72225448d8639961aa2995e082a72cc9c136a6842b8528ca0da6a8891395145151f19144c64463b0a4dc6152b1a459)
(k 9 32 0x961e409b2343f879186348bb1842bccf0f65142cc5512625c20ca711b28c235711a15442ed210951461f4710690c42ec4695604f15c1c44a84f47103b4ecdb10e32c551215440c41d07907f11e4a9bd0b62bc450950e4d0840cef039ae26d9a11440830a233d5d11e08438a625848e8af30a4cc690b886219c8b13123a4cc519212e20e2659665284e4575412e61f4a298527a1945f8832a23885791aac89586d15620824ca527214a518bf17610423e3893d0da1041c87d1543089b09a0794848d1661a4a484389b5841a52d0692bd0f10e2541d86d1546785700b31c5d8970fa074298294710c43f8513424f45395111a464328da83107128a1b57d12e1946a8c71e4504610a52bc208b230221c4991928a5246587d15e2cc9f08b0f424c23c3d88d20a21c4d97e164398950278e2528528a222e4ed030a50f43084984fa065583f8d232c2424693d2324b44983107a30c529032722acac97113e578388a32aa4f49c8f244836829214c6d1ded693721e5cc1292b17e5c555012114a886506214a8e96d2ca4842953d08d1f45d80d30a4b41ea220b632c518930d21741084106126cb887d0e20c45c4a505d2ac1e49514e27c99)))
(br 106
(br 86
(k 8 34 0x8f0811ec8895f25e478cf1326384b25645c43c9f09d9ee528878fe28c47c3f91726e4889709129c0f64789f12e5b89590f254a58ab06946c898959860bf4ec8894d1122645587312225ca991716e8589b04192a29cbb13b14a0f4248f7132222488859864584448d14a2548d8990b6604b98c70478994ed0f0621544b89b2cc4846792f23e27c4a89124c2cc908c72bc156638bb04b1372be0fe528c64ec4997e27622ca78bb1564789095e11e20c911360ce898409661224ca060c311e31c7912a4c40f72344d146186478390bf11623c7f20442cb30791541028594e11e6788b8cf26c1cc3d0c3504578ab12626549)
(k 9 40 0xc240c488da31cae85929227c244ab264d885f1065c41889b09529c18448aa209907a558af2923e83f8cf1512cc7101171b441ac24c95d22624c868f73421f4658cf1848f93914ec082a2558cf244538b310424430a620a229cc310f0913dc5797610f254264af1e42066186d072908ac8a70bb6341c8ba5041b44910b2063dc3dcbb0c717c2583d0fa26c518790c71b4878cf12630c30d1f20432c8f9032164ec498a71b654428881966104308aa9032bcbf059a825c42f93115e0e4618578a25b9110610b706110b2dc249310da144598a6166458969321ec189531264a89b021095244a705da423c81449513153c7d0e20612ec81010e5985f07647c6588b2da4a89316e30c8d90b12e0996354d21a6043c87d1023095926216438a3218e3dc3c8cf0fa30c4888f96e958465610f4208254911945f9111a4184438399562bc1889f09226c450911862dc3488594e14e408930f233c3e83e8612fc8909a09929c1f84d12640c558af272084208685392822244b89c956434988cf18612c6117e444489152342a8a09212722f22cc8988b21ea29550bb54c47cdb22e4342fc4ad4521a47c61895116818908a28e2178908ca54457822c4449f21e9084fa2e4cc484db1215f4c096915d544ce88187f22622ca789b1ee45d55103594515750cb2545450d145222604b29752aa4087b89f19ea691d2722428c8a895e3c85554121a448389321969882f89590623c448958af32c8b85799e4885988b885a564e48c90d2462066d94713b474bf09730c22c930bb16622c8b93923a46ccf1450932fc5d88923249c9ca1e1212fc4b8790fe43c6594d19e8f8194bb0e223c539221432fc8b9132062ed1115417648857a2e33cab13b07112e47c5188f0fa27c210790c4a89692aa11e22c4f98509a544aaa8a5941554d1591241e4af2722428c84aa8258423c4688b23227c4a8af4c42564f8659165851107922436c3d2dca5))
(br 54
(k 0 0 0x0)
(br 150
(k 0 0 0x0)
(br 82
(br 42
(k 9 29 0x21aa093758c5190f15552c93898ad226288979155584754cb1555bc664868e121e9c89c9312dece8a0ab247c8c8ab2420bb07f1467795512a2b59512221c858489ee43c5588196645c1c4b710d32d4d27a1c4671fc9090f0b61ecb9a6e604419531372b45185fa3e2a65b8af9032ac6559908f9611c2554879196556f10322e2dc3bd53444498519962be4847094f1ee43c484bf1212cc9c8cb23c11eb791f17e40cdb0a194d26e2fcb894b1c25559523262443cb0989232978a6ab21268b9032824e465a1aae823cdb2721365d9170a754c36cb30b222224d33077abaaf8959960a754d034142ec16c4ac438f721645c8120c444b712a16e4789095a21a99822cbb24c21e3bd9522e43449871216754bf05b14e0aeca966222c589da3a0a74448e93327a9b8908ae9064c4ac8912322baa68a712a4cc56a3e22e6582b93128e4bc8f888a9a4f423d5302a5ec20d21342818ae9030126848c9211261644090d2adb50ef1664bc9388f19e4446191723e14e65a3611e24427847cdb1362b49b8f71cc0d233c878e10f25b9161ee9c8ac92e1225d85f92b2166586590f13b16e2d94f2cc26e8f8a095a2cc5f88712e77833cf723648c85861a3e176878cb24c57c6188d90647c6d8a70c324442ccb0312ac2ece10419412fc61a421765684196681a8a09a4dc3187914651ca0840a76514939390ce5bc4dcb722244c4a8204cb2ac4889b98617e4989095323c568898cb2964e4b98bf2a636c32d172cc3dc9e93b07082a15d3715651c5695340c3228f8478e6186819611562cc2fc9315a778618ad2264aca788719e156658ef46d75)
(br 72
(k 8 29 0x46c7787310236c47c7795609a1de22244c591111a485aea0c49798d11732c4bcf70251050f495a060561cc952cc36c7799913e16648ca38a7226819532ca24c8fa8a19640d0d04ca5e32c6594f1ccba8812be15c8988b2629d89f12a4349c8399b6196959650b30ad46d0310f19e3bc568db21a5149c9652761588923251c4991f57427c9708699693825c9b9de0ae59854d033dc43c559b62328687b93e0f64583dd2f32c40c5793b2542bca72ec19c9382caea514ae8730672044988b0449de2b85d93e1164192323625e15a8185b29c27d2b08325c8588183394e2bc8d92b12e6d85753b0ce5144988b0ef2043bc9f2ca2bc9191b33cc3)
(k 9 29 0x1531b6a2b8247cce8e130245c1e8d261d4564c8f95112e5a43f8cb2826848e9b724e6052122228a82888aca5541b6b2887aaa475ad043c2913b5148108147ca881101a554ea8aa8e20cb0f48b8b3242534a882f08114438b1a08a1884095a28a25c4f9271de5643f91f0b4684b08ca3842dc28a3997e44b0a0b71232fc5987f0514e44b9515145d8259962350d0cb07f25c950b311e27c328ef10649c448ad12130c5391f22e09757c5d87310e204989112764148b97e1764a8514bf23e6da060e089a1eecc9026140a9192a243c9c8c6a42282de8cc985384225a1151564074aaa22674188b212e444a308f23a594aa8e107a4345587d08a164af04f521146614b78ab28a46c3389099603609a3e8b230c7115927a4e4b2961664459a115a16e1081091d12a1c4819111a4234819c217e28a818505031fc708a292e2223bd610bf23c445810cf54c4ad1b13b5bc40c8b045d0b2de19cbd97e6584495620609a7793b11b33cc3097196518908a349c811211de254af5d416e0685d8b70e12e233c8b8993422dc15d9d4dc1b64f5955bc4f5851214445186193b46c19e8d926ae8cb090b2a554af1193025c48f8cb22e1a4c69552728691d0b712e4cc5194f0fa29c448651262bc5750d13644c6591b11b30c818bf59446c42c8bb1a8282049095d12a1a53727236c8989b99e24c1fc67a3613e65aea2ea32a4bc829652224f55d6f40cf1b60fc9f1328f88b10b30c4842fd7140c8d87b9760bf40c6192f14e3846d88b13233c8d92617e2564fb0a10f47c499032a246c89a1a25e44c2ecf732c40c1ecbf3bc40c0952110327629c4982916e1f42121a4144c851196474aa89db0a4e46951479)))
(br 130
(k 8 31 0x4549504fa924f87f1568f85d27600a35c8d14e10b45c9314625423cbb1030925358d0ca01a1889b204254192e21023c8ba834a2a5783c882544128c79851171e4639bd03222c1891b1668886787327626c618a718e5c44b8b72a224c12a8a0c22ec5b8b315e5c44a9033842043088d0d22bc3c8952241ae6389515e0c47091929a5445b93d1665149907302693e19e478990ca29c31c9b20418e4c8690822c802a8a224578312e21e89989921629c8784c9de24c5c4c323e11b514c71bd6b45153b0a1b1ac281e95e102ba8952440c233c4f90223445)
(k 9 29 0xc73322243c8504c3074a68b32761243840ea920c40d29d9de6183f93e42c3d85d31a18c554186408f28183bc6b9865d8204c30c31a48e9170ba504310bb24c1e4a995523a584b8933282544c6b0a0944c83488f2dc2dc524613844ec8c91d0c347c9109d8c22444f87b1561ac5d9664a80aa638bb116224188e113e24d5513218e444209210ba0944c8e62ac150618cf16e2ac3d82d1842cc8d2a2084208e124216c1849923e0c40a84d2221a861830840a0647d5d126094da89f0924e48e9211c2328448c70f415407f2548111616e709a111a12aa49330691541291f23a134610824444505d08b276204319511e41941d92217e27d030e10c32443c88119c13e34b0a0ca0aa9da8610240c619261142044f91f16e29c4b88912418c6793b1663bc1e90f1561549091d2c2544498e15240312445f8b3242b89890725242cc499890b21141c8aa2dc1e9410941e435132a2830827d111e45184aa3631cb084a8490ca27c8d30a6241245928a0494ec8b86b91118ca284693b1941882d91133c30c9f0bf24c1e90205f3264a8a30fe5144995609f445510551110c61549d98645c5588d16e2cc6389307ab880e8822240e66394506224c5f8b70d24ca2a11716633c8194d6344c8c713e11118459112504709710820c430c4684927a5341ec991949087790313e0844c8bf19e2cc8b84a98e134208155d44888a87a114af)))))))
(br 112
(br 94
(br 138
(k 6 27 0x8f95e478bf12620c6586593e184958ab0b76744d9121ecc48108d228c188b09021e46244504a161204550b70891740d0ba9021022e9a90d44b4a89a9444164b0a7219118412831232614b295d2b25444e4350f220495)
(br 162
(k 6 21 0x492944f9431964480d00a1a40a85d0626449c87b8ad2441284891b1172b44088f17e36c7b90f2a647c868aa104244448b211ea484491b1e4124b0841322164568bb2720942e86d0d25b845)
(k 9 41 0x590d203535c35c2042bd2f1962fd751ee25c2054d1164a45595a4342fc8684ba3632c4394615a2262b4950aea185acad4e40e6568d23084a8f65842b424c9523c4f42ba31c7b94f584ac89f3222bc4f53922e47ca690d5d426922087a1650c258ab2b4638570951ec4f85990f28c5d8a691e0b41d56109a43494b0a06a4e52d02104128c6d0af13e47c9c819022144a48b332220c208590911551109792a2c23496e21a44c310291021e84794327227c3d9111464f49690d08221c4908f88893e1ec518b75d4184bf06212e248ba8d24ac368fa15d0ad6349146444cae823c3195a50c10e4a8910744990d11f2ac9688191716e5789b05a1f451c23caf1b435c558f60f4092478911964faea09f0ad2dc4989515e2444189b21e3a87b04925a6581d05a1f42682487a4ac8c92921a674ca86129ada8ae80a44811242d3d2b2544ae82d21a5341042517eba9911021f48884e495322444958bf1021f4551e425a2494d048b0a25c2c88f15e43c8f89f25e5842495a0b2585112722360b4c489151c23c210b22543d8b313632d3d30a03987f15e4488f1229e89b12a0d42c95a4444197113e5640d5511614e44441a83a034112d48352c220d2d0fa112a6aea0920c8488292c21289e8622c20520f725d6120650c3989f272185751541249c94d0f45d4448f22a64bc8988ba5253c8787d18e2ac8f87964429ac2848aeace84b4ae8cb36aa68350425c4ac8ad27a4cca08c2ac24e51918d434a50da9992543c88a0528f22a92d2da1a42e9390da32c128ca05221a1a86a4794e42889c8b204434851a926444481a8fa2924658d0695841644d02cb1a18830a5a1961e8658ca12f16eb09891475d43dcab17546c204a32721a43c8452922483c8cb1b565)))
(br 54
(k 0 0 0x0)
(br 138
(k 0 0 0x0)
(br 82
(k 9 29 0x2ba90888a7a4a43d81133a2220c8751111962c821eae8da85daf29e8654440b643d5d26e47c6d9714e42ba675393028c85391b35247c3fa060656a490b1a16e54c8189b242a68f21391e54505909a464a687a2b41965b84595a2fc4091218e4c840840aca103535211851754848195525e4e53d1655140cb2b45b912268658816742a227a1e8b28886348111449031c8b92a40c469711662b4cc9215d40db5d5212e22644a91243c1e95e23e32c286248e613e5184c95e22c5586b45924288857a9a10212f124909432ba27c5928a2bcb304c9211245796e2ec9c9914b41ac514a70cb24c165190fe1144689b11e1f45983912a2b40a84d25a0f425051a5a674aa951252504a68b723650c1293913d2724455d15e264908484ad5d4594450af12b43c4a8b307640c8d8aa8aea7a42c3284931c555331331b62a8655914842066148db5238c4453d28644ca88d49b650490aea2c82425ba5a2ac5d83d0aa23e638932362726593310f2bc614b315a0e30c73dc8f91b19628c56a72baa3210212e2c82c9162bc4e49507f40c6a4db29a09290b1a1325d45689519640c458ab0db09a5b912308204658750422dc2c8aa29a3c8611262bcde98d4340d40d51111e2345b8750422b418e22e6594725e46c56905176544a294d2524f4869020cb2248d8ab1761fc5194728a2dc5110d25c4912a15a4993915e095610e6b08a324e25c9c91b16e22c6d91715a24c2289504a0922a95d15e47c415210795144b42921a0ca2c83ca060441e86205623e4c88889905923c4455d3225844452b111102968b8a325981643f05440d0d0f720c0f61f9562660543f93b2b43dc6789f2ec4448287913e1887b89f20623c4c85994e1326d87921a21c5b0c70294b4a30bb24c2643d88f27a25a5d4c71762b4af0ab2244e44bcb30f615e5192a11723e5388912a2ac1ed0310614e5688f07193740caf0950c424e71a1a28c45d1332c91)
(k 9 28 0x8f85a4649393922626422c4f899932206408c31d450416b3aba84525608f2fa22ca188d23a6549ca92754aa865b0a2654509e902268164752562cc234691190d22e9291560b40e84d0121141509907f32c2688192e16c578a30d440c4484d06b1761a4678a7112408830f403189719e114538472861ac658c31a42ca8aa49a92321d44583d19445c5bc6192a25c518e32725983996e2ad7509561430d4d06912a8d824d2116e5542551732c1d440b2a17e1966b91b1ee4e497a561c60eaba8cb22c18c45c752bc2691104bd4912a2045585b12630d751ee818255552ea2ec658cf16e17e4c83a9661861d89cafa0b455929236444250990cb204478ab2063dc18cb316e25c9c81a0f440c859132a25049392f0e34849c93d13d2ac8c890a5607a228ba91e15e8d8954142044158d23a328c208b8812fa634358d71962ac5395513222d4930a25c22859514d685d0ea4643111f206264ea830c6789740cbc91f1124f54513d4449d8a091d614d68af2aa5d40e86191f254ae88b91f15e6592207312e40ca68959864a8554e322c9486191e1391fcb312b28c1a5332364840bf234692060fe4988199e12661893a661c6658aa946ba81cc554cb11e4a91120611a598cf0ec1a43f84a8e61c63a91127c196448451241ccab05745b50cbe8cb2225c4a48cc8922aaca92f15646c90919061103224878cf092a6b1a11e40c910398d22ac3d8cb04d2924588ba062ec2928b89116e32cb35145149091919644494939116126b88488b26742457d0f612aa68390821249e86119455)))))
(br 76
(br 72
(k 9 28 0x29450c8c95d2b48f8790a711eb887d31c3a83f871a3e5587baa2196458659ae15a2acef11f0ba67831ca520a8888713e1aa518db035a0a23e41436ca70d631c518b89ee14e15c338b621c308358db19e3dc0894510e4083dccf09615c418650d621c1f89e9025350307125e9683492d2726751906112d23e23c519ee6594a2343e9662955d31c6b87b0942948712e14a4784791616c3a81164194a14c7191308b23c3887a226a881b61e94ac2863a3614a7784bcc70825446b9130d61fccb07526c5549f13911b12e4dca291923e4b438c4ed61294479510cf1ac898875741ac4795327621d7105961431c4f88f0d6544cb2cc6346a4ba90530a6d4a52aa5841047511e8884b4411c6464a285a2762cccc8978ef40c4f91323e4683988e8a725a2c9391ee3549785999626c1087911e3e83c86b0fa1c4498189961943089f2225198a01e9661044f84398e33c358c28ca2342e87f164af01785287a05e2c91e14a49c8314f28a5842586786105e23c4989728a584a518e4384795e1e41647d02c86928a42c958871261e4309270943f8d712e2bc6b01ea26208478a626c314a303e8e64449f05920419c6388b1021fc8c89711e5685d07d11954c208ad0ae0b28888ca362369588cab21ae6381acb315aa28a2a3e42c166128531363153d4145ac6389f0d223c08f33c258a31262bc4392712e574088d615e3087b07a20c2b92d2942e85a5e86586395625a36ca70d62263886aaa26a48893d2322cc0e611e3e96600c2d90f2c62046388715e28c1f519126185050d533c6d)
(br 48
(br 136
(k 7 22 0x12b272c68a52e24b4bd5d4b32665a44f5610874b46b86913623cc529a15a256528831664748112d11f4150f05f98ab286290f0820749685d04a23482aaa0b2106628ad1d46f42b432956234314568652f54909594a5242b4bd57425e40cad0ea1e41cd051b621c2b4b31562dc2dd0b0d2235150628ca474a495515e2c22e9150ea47c6b88d28c12e4b43a85b2946b8e222a35c6d)
(br 176
(k 9 23 0xc642c459171de2545589591d25e1a4c50ce1cc4a98e3bccf8348db22e9d93312e598568349662050f0b31de5946a8a56341ee598ab1023552d12d1aa44c558a533c07419c8792a25c408490fe40c8709b0c72545297e0974a44ad2d28e5948e8599960d25f8f7112368628258cb294368ef28c12e569260b619c3f8410961cc8283d1261b4b70a52524747192325a2dc43cc720a1aa4b45297530a4151918d25a48cdb14912a9e824cad3bc0c624cad46c4b4aaa261752547791327a534439712ca1941e92d0d628e36905074af02cc828d2194ad1362ac5b8525172bc458930b33bcb288125a28c369ae2561968591b2ca50c595332a20424e42fc85881294da83bc8b84bafa529655d446caf15d35c0846d4f458c35cb3216a988b96b11742d371495344bca6a5a0a54e4a38d72922cc518af266535230bf11b35c5b89c9de31c6306322e18a109060ad5ec3fa2613d4146b91336a20cde92d15d4bc12c6d4a4bd0498b31ee0c64a8972b4aa92d0ae21c10624c4a8892f442c872dc5f848d370ad3bc979190ad44caf1560825186d14310e20c5184117e1a4578353544bc5589b25a32c5b93923d15)
(k 9 27 0x12a388db10646cc75c4294cb0961e43f8d729211e1ee1022943c85d12a12c204d76045d59122a6395a25c31413cb333c2ac4103f94a354bf0cb0b32042d8d72924e48706595a33c628679561b49b05f94a102569263024b49490513d294bd05f94a1c4558b899617e448413224e4628d728c294b725e2bc2f42da1e94d19e4742b5853bc4e48ea5617a658c68a540c294b30ea272aa84e4aa949634c512b21654c8d93723a204d50ad0cb17a528db1de0ab4e4c50a48b621e5e9032cc5249706518a234529461968c8d557415a3f8568592943dc9794616e3988995e15e7788305ea564e51b0b71034dc77b1a1de9382d89b8feaa85e893a92b4897903236a38294b719e8e85e8af29248c5b90b1ee1de498529b62169589599699aea0bf15e6a86da322ac778b72921644d9050ea4f46d0bf12f3bc6d8f71561de9c89c99e42c4385e96e28c8d8d50da1c5150bd136256499551562cc5783d1491d44685e8ca10e778a30da594629aea8869)))
(br 94
(k 8 35 0x6d19c2322c29587f0a643ca485d19c06b414a30e636902054c7d28c978cb4ad1510f4e4204950525511441880d25a4641fc408da25c2e9ae0da178358d72b4418598d710e294188832722bc294971641944584a0a51ae0a62b8870571642189b106408650f443c4d8d710e49828ae20ae8ca0948aa320814649528a3c8cb0a616c7790f29231c2cd151b414c3d11e1eca990b0730bc5f83993651c91835c6d2bc2e8b094638252852435074246256598da3288a9754e4414791062b51101ca0a174b09b5062074c690b105065544958a207312e82a522c21096d0655144146725a256ba88caca20c4a9392e22b5910948b2194188bf15a5b40e9a90fe5841c84927c0794544d88b14631c9495d4445691927a534b092d28a2542e83d1042b4398870ba24c4b85922a1944190f13635cb891216b44431aa89392165288321e0946b92d04928c194c72ba0f2a29290a3084b889b10e62869)
(k 9 35 0x15a2d87d10e25cb28a723614a27c5585d0ca144478590fa21c8d89711626d0311f28c8125a6449c9710e20ce90e44c9790f02a0c46d89508f524124750368e69682daa229c4d966102528c095a6a81aa408950c659c2d89b20a4ec8d99125e568f22a22a227c1f48111221c8c88b1364a422d2d14e2a2249aa0b65188f95a03692e31c3f8a740c5191f20aa4859815c539aa2b43544924e638cf10325c474146a8a5643d2f1169d80ae2b4711e5391ae5f82ac730ad1fc5188b0f60e68b8b311e0a52fc2e87f0ea28c2c8ad1564b81fca7116144478ab16628c08eb088911e164a524e63840c5992e4f88b92314629c2b8ab26c17e2486d14e16c938891ee1fc5182c8b331c8708b8e626cd732c0da6a8ad05390f0e62ac818a53544193929a21c6b85131c930710fa24c398cb1ae21c4d88929229ca29172c22060e8a495631c5988b13e1649683d314348414b31ae29a6d95e1131f46b8a711e38c5f8a304431ca51852bc1f5050d21e40480d124d49912c211e4685d032094569710715740f428d5d0b21881566588b97e0b2638ef20626c088ad0621c4a52ba4081c44093923a144a50b23292d0da455110444790ae1f44688711e20c4589f1ae1d48a8e24b4498af0d20711b63c851044598890b25841e84a8925b80b61ac791363bc678d71262fc578890d24141fc950ca5685d0fa0f26286a8a22ac598091c11649683f87a58441))))
(br 68
(br 98
(k 9 28 0x14a4349386103a48424d61092272969130930c47794a42c9794b28ca483aa0613e2e8488d21225e84f89126c4b849c779392c22726787b24644ca309140c8b95e067434328511221848588189c95e36ca19131de1843888b23c4a89708f26cc30f70922bc189560c75842e8591ae21c778791061614dc439790911643c86ba4243caa95e15631c619b62823683109124c4a8970ef1270c2a093928c294484af10e9482425783097ab08951264a4a093614a23c558e28d812207a6393e17a28c870bd23c28841a42528528f214a4d8d70fe25c368505392bc1c45d0d70d745c8f8f70f646c3dcc714a14412d410332f44a8b59c617a9c93b0b21d4ab0550612426b85108b25e9587314a19c418752aa4e44911713d2949332c21c32c5286131c4183893e14a458459861963f85592e17e30c4f90d06252c4989728c4b44f8a52728187909208b93e1964384f9c620c4988f21a5287d0ea1b44b922063aba2a92d0b2604aa88d0fa464948951a4196a08931b645c81936524d5)
(br 94
(br 101
(k 7 22 0x438b7184459212d220ca50fe35c4b89b04392a5589f07312c14a488f225a3283c89f29a14a258b70ba5a41e849102105450da1565d4338ad061294459692ba2c23688f07f12e4f856a7a0c29c8794144f41093929a5741883d13923c2543685e1e4750c70b725c5288b1ee1169086d25211682879272195271c10b7156a08750f20c42889b11e27d15)
(k 9 36 0x12a5689f0424e43e8870fe25cb28a50c723c11e15c938872724ac8f8832940a89503d05d55d2ca4f48f92b0f21eca512a104238590ae14d2f31c5583a8ba43423c12c2707b254084a690315a36c8b9561568590f2ca0f629a6d91721643c7794a8d856856a264645051b25647c8593d0fa565052444149c9650a62369e959091534208490fa1d4948620a195a674c890d2924bcb09710d224e2887f01aba81920a104236ba8510e6014828150fe3d85288b0f45d49702495a4a831296575211612325244d93325243cca9214b4156398151433dcc293d2165348b89a1648684b0ae46c6b8871061745580512625c2987d2444d85693e12f26e434a190b29a1f4912561642792109622c6b88317e24c2985d1362885688215a3ca8a08d8ea1057525a0e619e7b93709e092358870b61f43f92b2945f8830621225688b0ad24c2449f03214a1e89713613e3c88d81f25a4349519c2bc0ea2489f23c6522a12616127d2f1b446c4143a91e0a64585703f892514ae87520a454348d709649cb887319c2b43a92b1ae12c6da8621c4b88312626c329020358578bf10247c5595a21c0a94a4343e88b7044a8d710614c102568ab0f24a41082d0fab6863881156434948ba15e1fc5597d10e4a51506325c2449b0a51943692d2ca30820aa093701a3083d0af4f4a985588227c9488311e434ae851057c2695a3084584243447824a662bc2c89f1065289585d4b41256506215a3c84843094a6385282b44b8925344189f1ae575215140143dd211b44840722486d0822b57512e254188ea11b4ac8f8f7226434a187911e27d1501a4b892d23e5349bb823091506223c4f87528a1e53906d43cb7))
(br 82
(k 9 31 0x5182898e1cc950a710314e6394b07330c21ca306d8431ee51a4e1412fd8d065946828c0961146458568bf11e4149987a2c211656a8a2563bca387b11e22cab20415a4791727248c1887d13e3540bf40c9c88b13e3bd4128a0c51f21e20c519611fc46d0d040cad4bcb087d21a15aa1831c7323c30c8b24e4b42fc5699619618e2d9469086a82b418a822066186b21eae8493320e247863ac20d5564aaa1a2541e85903105697e20c288fe90830233aea254829212525549e94d15625e619022862ac2fc6194d1561ac4a9210b663a5a49c2048b0710bf3553912b18e2b44188746c13c9c82d9865185383995a13e48447ca311e1649985131ca583d27249c4848b32c550310398af98e56ae22725183aa5e15a8d9650cb3542c87d21a062538f20e209a2c2348e60a2459330691fc518908f25b86386a8cb1e43382b10e45c278590c7504458ab14e2b41e926082a4e15a8194b4849c85930a5c41890f2aa0f48695e47c908ef07611c6786305656847a7626c438590f223e458ab03f95a134b70813542c2349b609a11c478e210e4a8ae8c322e11e15c8f98e17e6d88b9962ac5b02d8cb0d29595529a575650d517e23c2fccb40c16e22c6d96523628c3fa821a45850f27a12d390592426b43ca1a0b22ac7788b13931c619260cb2fc408ad23e33c6d9171de26c8689990d1a42fca30952dc8785a45913430c9319c1645942b412aa38cf124288ab5d436d6130a41541096286778569195348790d2bc10245c9497e17e658af0951c65b8ef4b46111709f40c36c22cad0951ec10eb293d15a5344a8932bc2bca309535428d2d0e243447c498af1de29cab31c0b247d2f20a1e44f8a30af3bc255610af0c42b4a715d15695851a1a20c1e4d508194314e3548f36c29c63a362361844b48f0e60f4818ad5c413e4348f08f3bd1330c91)
(k 9 32 0xc328c32c6395615630c710c21965b869085986538388f2156358bf1aa44ca198623c4b86a99e22a778559ae2dc3bc931960aa488af09f0d70c4358f709e0d52aa23c5522c1d4ef11a22a638af292b880958aa38ae25349b8ef23e2343127a124a4a8a0f72458507b13e2bcc294909e1043d0910842e82444fae23c82ad4111f3546101ac9112e234498711542824ed5d454c28bf0ea1744f8411a40c23183d11627c2e91b3aa6f4c69a128a1c43a8910f28286387211a1840c225c692e235c618498e6aa8619aa0c2d0861a260e23d83906915e29c4b92218e4f8659562d68287511b2062dc658c6055a8227c3f8a730c6b8399962dc2343a87f0621ac829172bc491711e49504ecc319e22c8c93d2442445592a1864f45d15e1aa24848a0a0c7124998ea18409257869234108791641a4164979610ba28c5527a1e4828af092948c28658658e60e661825c951a433d030610cb5049e97e0690b63a98e2e23caea09a1e80d24183498e11631c319431cc50cd7082174550635243c88f042a282e86909e12c3d87519e27c4783498e24caf025c4189a085454a5212b430c08f1841fc638c64a41687514e619170492ac3d86a90327c14e398a30fe6141899e1aa258248ab35c19c930d222a1a44592906227d0504a95624c5183113e6586181d57435d452b429c8707a26c3e8650da15481))))
(br 98
(br 106
(k 8 22 0x1c42f8730ea5051311e20c4b8791ee1449d86912633c8f8164818f727c27c3d8670f20743490f2548684a88722224c658e34ec3dc8b04393e11647ccb4ac164cf0bb12625c8582d0a233c658c311628c3129445c9b12b19e27c27c3f83f12e6d851a1e2aa108299760732950d10d24c3dccb10d23ca7049c98aaa22eae94b0e6434a72263686790313e25c4a87910e53c21ccb0cb28c3d84110f24c23d1107514c1a4830f726ca098e22e47c2a281a6e4c487889a1a31c3c89c9465d4af)
(k 9 36 0x19e24c6d88d18640c2691721e19c3d83958417a2ba1e8cf58436c5e92e21c8794a1fc434d70cb0a312e1a4710b60f4938c317a47c8187327c24ca71030e24b42d88712a32c5e89691912a21c8290f17a5a49991327c32c3894649c8f91e1960a51ec5d95911d4bc5048f1c4468c30148a51c44a9462768c83893e2765385117ace8254598db2a222c778d719e3886393e074618528c303a518bd11b0db1c48f21a14a8c8a75d428c3490f1c645c2ed1b1264dc6593620a1de51865a5e5788c92d0539b621c49a3617ab294b27a1042bc528f217a7b84b5652548db421d4b695510e27cc799d12647ca383925a2bcb2812a8d8d2ba88d27a1041a47919c2942f48c93d21a47b6212f232478e30b6828b381a48c92d23c4391f29e56d2f2964f41a5171ee0d6cc8b791b414684950349612329790512a4f4468cec8852a3a5c443c15c6125e4745c51f029434aa8868f2056718aea4e46ca30478d23885193d2a64744bd272aa414b29175642948f85f2be48c3f8bb1464ac2f50315e474868a72361464f84f9ae24ccb10d0cb1e4184bd12aa88434a30a35c43486216615121c5749f24646c4999633c9e88d1643dc93847cf731c7185b12b2ba6583993e16647cef0ef1c6968519260b33dc9b1862365d85e8cb2bc24c8d9aea0a720968590cc4387b24e4f81c4e333c8d84147131c27c41106584104650a507444c4991f32c2cd3d25e12e57c878930ca4bc2981d18622c5d8cb1ac6b838c592bc4d8a714b28c4783d88196632c28c9309f1668987111e15e618da02c8e25284393e194208af30a0712cc6d25e23c21ca704f8da519de1661551b489a361ccdb04c48f4e49b96108248c658930570ec26c4b53931c4c4a509b18e4f84f45316427235a5609a164732f511))
(br 94
(br 130
(k 8 23 0x2bd1922625c3dcd711949c8791e15c40cab08f31c584a98c712e5182d8a316645c1104fa222c844d1946c44c00c2da5e48c8b91b63c44c8b83e8b64649e8592362e8318550ef1ee45c6b86d464870551462cc4bd5d0aca729e92a47c2324bd6142c42c438b34ac26c4f4b31041fc499330e62c69c84713350c23c858561668d84bc7325c4ccab08593b1de63d5f23647c9998e04a20818c5b2bc11659c7793b6348797d2a24f51111b2a62cc5796118e22c4d82a254ad)
(k 9 26 0x7b9170ae1ac8d87b8664d86718e4ec2cc5d9130c72be4b91f103226478f72b42b49310e11e2b44ecef0fe5586584787a4e44b93e15a1e48b0c88f627d0f09ca7a148a311e11ca894711327c31d231ee2268b94f14b4ac1de8d9230fa4f495a72b088b897a1650c3f94f24e47c7b99132c3c80481c8fa2e84ed3928e48c8f9271ae42c8b9130f232c3e92d04432c27c8f9561cc0e5910f22089789d9535848ba1a35245c2e2d48690224da9a3a8a285904220c1d8570e6654c281ca220fa518ad054b283d88f1863bc8788d8568c6174878fe1d44f4bb10e2362367795623686859c6da626a4ba84127aa688b92308f2ad850c30691ec9b0069b64e4778ab20645c8795e32a9682bc8f93b2ce8d9171ee43ca781e4af2ec958615942ec9f0ad30a4e45587913e5945d89e91e6583183a92e1ec4f8938614e41de6189f0f619cc71311e4a325412f1744c44c493b1a544b88512b2ca856b7a2ba9e82e99609432d391654b415e06b0a15a61499b6a072518752541083d0da8c812d0851911932aa694520647820d1912a5190d036d195351f1de03a5998502123220ccb0215d411e46440cf721e4787512e44cdb10e57c0ed3d0ae11c28a5e1843c88190d22e44c108b31ac57c8b97532c778519061784184a9969589393d2324ac5908f10651c188791660d695939262535110898d625451881a3643c1ac8107f3dc0e41508c9ee9984795611e57c8b8b39962667b98e1060c64a89315646c8c8a33bc43caf2b4a5))
(br 82
(k 9 28 0x20c10e6784fa2e1ac2383595a5986788890e51c938ad12625c2b43d8f27786790211d2cc2394312647cf70ad0ad164af1b609d92e56857a061fc4f92d23e4a82583f8c215e1843c8db036679270e621c4f89312e3381026791315e38c45c9f2ec8f9aa0d240c57a1a12a2b48b0af25e19c50d0313e22e40ca189f0ce888ef15621c8f90d16653842cae8b39b640c2b8a711b2325d5390af1b64cd0511b38c5686d9ee5989724e3548f0af0562b48d8d515625c9c90d28c44c35853a061e4354831191ec458a295a25e77823caf1065851116125c3bc4790f1066788c93e11f29c77a5608f3bc4a8932562b43f89713e388478ef2562b4a330c29aba91122e3bc7188d86b0561cc9684144d0fe474ac88f26627a0e8164871c51107b2bc1ec3121a2547b89c94659810e3d87a4584cc4591b15e20646cdb06b42cad8519de4792b30c1de5995611f1943c8f72562ac439aa10336c558730d6444828b31033dc3c94e15f58447426ae225c9388eb32066c2847d750543dc55097abeae8538f21414bc0a9612620e84b946051a7aaea22272272b799924e998818308d24a85753d1465d4a28950ac43caf2b44998e12a6a9372628b86730a5c4b389314622cae86a93740c889230b344c45c5994e2065689789f25c27d2715f4342b51b23e1aa20c3a91923e27c8695e0be204579561552e25791923c2044f8a710e7184a91f11f4749195d2ce62c2f8814ecb195b2561cc4b9391162549b94324624ca792f10eaf88fa3610e2ac2b45f40c24e408872725c4a789507c3dd3307b29e7187ba1a15a45c2b11e10e5789f31ccb)
(k 9 30 0x11f2bc4dca70c34aca091326229e21c6110614e408439961ec2bc618c72ac44d171032264d88983114e10349ccb12e4c49f10322647c7f0c73dc25a25a8993e30c9d88311e15e6d84da561ee5589582529c504971135744b50b053a568787b8af2169897613945c18caf25628ce3088ae205d40c8d23e23c3c84b1761ed710d2a283d818c678ca81863a3e27618d6f081a0ab886386544431c5d9564080e43887a1a41501ccaf8628282d33a0542683d0311ec2516d6b41a55d0558c71de1a4318a70c4478bb0ba1e45514550c03d164b318e584d08ef10257c329432bac284151f5d457833c6b91b1c629c3591f2ea1c485a0a498638930f228c598f705a1668294d11e2bcc28815540725588132c18e40881a0a5544649190b2365348f9430ef31d711056b45787782098eae8779261deba98608f18e618cb1561641d1170a314d4bc8f9410594c4c715620631c630979372aa47d031ee43d130cb15ea59aa09305531c1688f102aa8ab0ca272a294d11135450c3390b29a2049d8d511e6182c8b60a73dc3394d24e57c6a88f40c31ccb22c3bc3d85f0ce1fc7191325618c3550320a45c7b8d712e1865d8b305f18e47cab0ab32c16caf254ad)))))))))
(br 99
(br 72
(br 112
(br 100
(k 7 25 0xea5948f9070943a95927a044b695d2aa4b539095054a285508f6744e5050bc89a154a290d0845e5a912f20e20e8c83d25a5154d1190ea3e85eaea04d4e44a8ae92d15e1a55505d2f417a4a88d1020748589d2865548691d25a5356504aa72ba9455840ea22abc92b13e26c8c89514e22a838ab1760742555528a0ea5ea72154414210a446499)
(br 98
(k 9 26 0xd2264079514a72328684ca5a0a7464591615c42659d1612e21886d07b13e5e8bb12a0a513226c4f8b31ee1b482ac22544391e2065782f41c93d12a1263687511213439ac221ca308d36d991361b68d92f2c24f47b95920a23c368111461761886592a06d5843086511a2948f9432aa4f42c95e09f11c418a321e4dcbd069062194968af0da2f47917d02c8f228c4a89f08e45c5eaba5b411d4117d48c468ae9662ba9b9050ca474ac85213d1646d8f723e1a43a87926e0445193212d1d4308652ba1b45e91f0b2b882bca319641c134bb22e36c6784bc592942ec9b23a15e348b894e1964f85189f0f24a87b966265194e41ec1ec829661964a8bca0e196538b093928c3322c94a0f65d8b091e2c220cbd0bd0954f49685225ab4899026ac227a5e9852aa2343281d0420a42cab28888b81d23e4bc678f70f64cc9592321e24621c1b4932cc5d88f90f19e1889593e13e2353712f32c474950a719e21c468a336c0b25389541c0d23287b13e26c1682111e1e45195d264e9)
(k 9 28 0x1464bc7b96f10e2ac579990745c402a10aba8a812acab08810f24145e49524e18412a618b32ba6148294128a2ac3e8610220a444a9a4641564a81a4950d626c2b8292044f8871060aa3e8558c224cb88a28da1e4454af145194469d23a414a5a0e4ce8612b25048c9450811a4b287482a1e41294d30a24cb887d0ca414bb0a68af0d2224478c311a57423455829186155452b22ca3c87b0842cd551464644a87543420647c9f927594d29950f2204309550951d22ec254cb0f628c0a9952ba2ccaa90505a14440a9a043d0d14eb28691954503401d2cc6d29a0f40a8752aa20a4095d26416425ea6aca21aac829059852ce85989a1962cc9310755423e4ca7a1664794110d2241341c83d0ea194288ae81a20444ac213a1849e95e059204b88214b41464f5610c41543287925412a5789f0cb38c1649911a11c32c310819663d84a82c9327b8919461b632d0708399628c8d90357c878968cb2ec19c4c8871460b23d9569c89e89e87b2560d68391f22e38ccb0314141083d8f212a5e43d8ce0a21e44b94612e38c29d0b13e1ec8f1328894a17422413e3586d1562a8504b0a0e4b41e4294550d28c8baa7a0f4134895342259112f1963a85914520c3e84f88f454254504a68425782c2a28af0844bd152b236c3c8870af2545302126c0d621a58432d1903499a9a5049685332220c368ef25626c8a87d0ea21ca31750a3454094af1674b422475175534878bb09b5145d0b297d1062ad1514641cb686124e58cae99d27a0543bc27c58d2f41c8b88733a4f49391f0f2ba8558290b420e43c8f88724e1849566407ab0896a325288a8752a61068393d0c2674938a32c6088b281114a2c8d483dc8199d6940e91f2949697507aa684fa8a9c82c20f42692b272358521640a359c57a7a1e44590f2da4e4950cb4b44d80524ba7a5b4c289f03a62ca181493647c269391d40a515444bd)))
(br 136
(br 94
(k 8 21 0x10711f18516485a82b392728245c4dd1f1464fc9d97d25e105a910324e828255854ac0826a4859562de3c94309b20c5ec31055883165590811745d5a717553d3d09b35236a05a2092a42d2d19d14a11f1ae5587911e149434e44b4a089727a12e1445910662895877aea2829e90721620ca188592b20e629950c56140f52d13207a56885a9a5c88d9691b65648b90b13741c959712728a831417a0e096aea979594dcce8ad12e6544dd7d1755b441d5d028a5a26c5da5626e828298c50951cd3d06b90726c35d0b2ac268818619de22c658d726648c8b90720c5745292d535610c505132a57457d1542c4bd6327a05e8b84b9de09b2fa97a6e1ae4acb189b1de5584f84aa163c88b93727a5b477a0a20c2ba4a96153531)
(br 74
(k 9 31 0x1031de4781f9ce5286d0e728c3985f20e14c339050ae0f2388cb09b87f1ae39c2890511e32c790a541c298410720cc598f60fe1c4988ef2164e873abe0e219632a2e174216738ef0f61c4218ea0bb0fe30c7385307e20477a4e1d4858a70721745992e04b97614d5f0e622c5987b23a454ba86d08230c57c9d0ad2bc8701183127214c2e8753bc5acad14e27647ccb01f9de32c29481a16af83892b2625d83d87245c1c442d592ea73877a0e276206778a722e41c7388b15442cd715e5584e82b8f639c9b0c31560544588113a05f2ac9b0e2144e901fca51542e8ab07f0e41587102925c49d052ea3a44d93e0862c253c959071961569893a1de9e8591021ce3bc289d25d43f9060292064749190f0be0741894a19c3987514e22c4d8b315e0949c92d0d21b44198a13a28c4085d07b1d4af8cb09d27c4389f95613a418310ab39c30caf27a25cdb0a70a726c4584b9961e48183f95e11e51895a1e4dc42ce709b27c5286d8973144184f8f622e568c310323e15a8590e0673143d8c31161e4659270ca20d3b0c317638830c9192d14640c4588707135d2713142c8e9392acd5)
(br 54
(k 8 31 0x4d88b12729c24c830d20ac28c3f0a61746588f0aa91a1e4268ea4dc2344e8f60f28587106321c3986a88d25c14e969036144fc4bc4d0f23bc4386312e1c44799e12e0a340c9592f23e43c99865272664ba91a09a1c4a099e32c42d3f11e274b31651aaae841c3a95e014164a71961c432a2a16615e235552ca32ce707195e07a818792160cc5190f1ce1c44b93e0ea408858ef2f62bc418b313e6191d04589b36c5790b1861154eca31175944ad2f11739c4555f03927c5e4cf0af21c0551d087106c2826a7a26e3bd392660f436c4dc6308f26c7793d09b33c18c67216234750551464b86d91f27a2359905791a33c33c8708d27c4c496a6619e4b98a15e2ba51843aca33c6289f0c31c45747905339c652e4166454e089711557414481a720c4738e9185554d6972414990831465843a86b1364dc7786330a5d4828d727a2ccab)
(br 44
(k 9 31 0x4780f4a512e2acac88d13a14c5e4d521c2f2629b61b69894d1995b436d553bc6292d1862ec5797d156594aa8a73aa35c418550a607a47a7a10e18a27a5992f14e32c7115642ca39430f623c3593b29ace897a62166144538c538ca50bb36c294d52aa14c4f0821e4134989d2131256cc87911a35ca784115627447a0a04ba7a4bc658251b62cc4e84ea0a166748ab664650ba34a414a091d312274b48cc9313544e57d0d5554ad10515a24c268292ea474a0a2a0828ef2943d3525f4b685296d1946d9a111a274b496525a174665ad0e2454aa9321052344e86514729a4b4991d223c5684e92d624a184689d25a98896a2a554b90a1a0e65cac94f32a6d4298e32561049885688715647c958671941c82b4651fc69498820b3a2a865aea2562b455a16087674989de0ef4c4e90ad14aaa88a9315b430c57c8b88d10e104ad19e2065597512615643c208972ccb28831d29e8234ad20e1ec478711662741c97214a21c569a12d25945c95526429a5c8a70ef2cc5549d4141ce40c838e92b4ba95911a24c858830cf29c559aaae86289ea0a2bc4192308232c11d2cc4f92320a7185313223c5795f106438ab08f33c7381948722e33c73897156414ad15d1fc2051503d0ca314b91ae18a838568f218a2aa569053a4102329b62ea4548e9aa2d2554ac92d07f4f4a68bac28828e92ba2062b49c92b2eaaf87116750cac8990e7262528569ae43c36cc506b1592aa57543262454829c61c62042e89d2622626da5a0875648289d1d21d298873a3643c969de14aa68598d51762b45597542d71)
(br 64
(k 8 32 0x56aba11e4392725e07a42cb303d1441946705128c57c792941c84391d3bc2cc5191a35c262569aa1aa74897aca0a31564ec6523a55443a2a15649d7506a87a5048e88d2aa28c3c95d26c4f8a09151741661e83326217c5d8a30a22ac3ca5a11e3a828c4387f2b40acb306539cba83913625c4989f0ad2ac6d8e932c354454e920c57496813c9b8ca26c4694f2aa28c82a7a1446d8e9072174a70528ca16f2b45986706624c4f8a71561fc3a8a31b65d44b85207a2896d1061747483913649c46b5207929c5190515420a3290322e50c8398525a39c8e9410654f428d651651e42b48a8be1cc194598a309e1cc3c8ce2627788a8ea42cd683c8e707aba83bc4b88328c74aaa10710b5d4828a793e2cc738871d44146b04625c419650ce4787b07b02a8f68290723a5948d2e4047847a2a5c89b196b08e915a1841945d1062ac3d0621441c82d2e24c8b08a50d20144d8530721542f86a9d24149d)
(k 9 36 0x36c4380f55d0ad3a46d8693543a48d09a08d554c50ba1e4024a08ea2629785690b21e40c6d82920e34a62b326f404ab88874e4ac8af9610aa8283a53128241455aca1d28e94d27a13127a2ad5d352674b4835ac227ada86652f0cc6a819aaa1e4ea84793928c2169885726623c55165504262aea9a6f459c9d17127aac8bc90e4148e8c52942be859790c349c9b8ef352315750ae94a146b093d1b66a4208e91361748291d18ac28288ad18a18aba89d2641e4618518aa1ac6589333235c354a709d27c50d6500a2ac578b32ea0a42685d30a2940f4c54b403e8389910e2cc718ef1ce5c859a5e2ac4f8e7106ae839b2a034ea9690aa6a49894115d534ce97d2da094968c50571041d4db10e27426225e36c20ca310ebc8ab574658d533a5b4d496118a105650acaba1a462b0a1723c85d0b93a48e89911d2b4828ca09f0e32b4af9411aa27485857cad1a448c6a8cf13e26cafa063bc838348db20c3545689f32c47ce70ad09d3a4ab08d5d55d0ba5648e90527226515))))))
(br 184
(br 116
(k 7 22 0x8115a0622043686619440c5d08133c28819932286a195f1120942a93939c958f712a2f848ce722c186569ae2866d84748115e24c6596512a4d845c56a62514a9873a3a3dc26c81a2a2069594d33a47cd50bb0652647106aa862324e92b0d540c6da760ce95a5856d09a57c8289b0da2648d0812662768d8bb28e4ac274a3a0624c4c9de1763550f11702d262189451761ee8e92b2d228cae91921e33c43c579de1b64a91f3143544c89b23a4650d)
(br 106
(k 7 21 0x23623413e40ccb11ea1861865a162351f08712a4b48a8bb17c20cc509526c2550d14e2162cea08e723a4e45394d0c623a4d9461568b88b92d2ce6b90f0b68e747ccf09cace1468fa6212620c6588f0a747c14e8f91a1564d8a1a3a0e247cc522a13696865a1619647c5591b4ac3150f36c32d172de58c519532862ec64a62504ce90326e1368e899a5a22e8589308b9962ac4f8cf4ac2bd0f05290326e20c9598a29c568ab47cf7)
(br 101
(k 8 24 0x9a5d4a50fe4344d90b1761f42a95d156454408aa9152743a85297a1ce22e628465411364e88ba4613a3dc5d8ab42c2948706d93a8d82650b2f43147914f0db0f28c87510ea68b38999cea1b563821c48e8812546ac4c8ba15545c17a7b8a509a308872b40ca1049908b8c6154a523a2b44645695921a4b43a92a2ce2e8aca06206629315a41b65293b2b64cc958e7294e30c659c3f89b29a42c8d85593a08b90e20c8aab2174bb0e32bc598578ab35c39c4ed671ae42c2595a13b23e7397a0f62e621a7395927e9c89c95622ead96f1764dc4650b1394b48a86d90b4ac15a29533474f70a515e0f24f90b0992b442cbd0a52ad035fc13b464ba8f722a55c999ce09747d1b05517a25c8a89d36c39c9b08b27c8187b98a1ce7184a84a9ce1d44c86522a1ee4788f98a4cd0b12335ca3)
(br 141
(k 8 22 0x1432bc574464a51432b44b89887f2ec5049cb2215a469ce15e14aa1a064dd3923a232ba99f322274a790f25629d5f059ce71c6518ab1435d49b0a720649812a4d8b39312b4e7035a324390f2565e873a2e2ea2ea8a99e21e6b8ae898ace2625183d2720622f51512617a6789d3bc5945356713222aba88faaa17a4b9170c924c57d030e74750b1431de5b4858810ca51c4e92b29ea2824d3923e4ac9f88d29e2bc8b90f0514ad2ae574a6ada294519892564e5030618a340c47c9b9ce4ac87abe8288c9430bd254e313a47c878972be15e11e5ea9a5285e8aa1f423c5d0a51c4294bb09d20c15523caf1064c85d91542c28d2b0be2166b85e9562165384e899234db)
(k 9 31 0x554b19316948e8a1850d4540c60c9fa462868c91f0a512a3995a021294750a5594154c903894a5342796523e4ccb49634b44755910336c2bd051031b447c435432c65157508fa8a0f742d4d1696f4ceade08ea4640c9f95a2ce959172b24c48c90d19228a28cb290d12a325930da4b55708925c14a515431362344b90b0ea4c8146528e326e40c8590f50c648464568d71de5192b21a43c289612542b4650c91d41d4991195648b94520aae85742110e1325e8498e240c2651d15e6291503d08d4542c93b031194f729a1ceba8c30f20ca5d48710567441459a3234a5d4a294a19e4d8a283150cad0a5314295650a54b4314750a515e2ac469b619d315590c54341647392d5740667b8414c321c2956329a22c415532b23143a90f1b65e88a8e32ca21cce9193242346d11f1ee4147191715e4a843ca788fa56628c915a15643c33cb304723ca520a11e1b44189b29e414e70db2328a886aea18a6b81e4c520a224a78ad08297a8c94d1474348e8151034b418a57da508253c3091d21a24c0a97620a1688c8ba136314750c521a1b46510d17a8a862ada7b836cbd0b347c558712544b4a093b0daa1a8f94d23a5b4ba91515a19e4d89538c18a1885692a10e5e9de51a720c31552ec598ad0ea2645283695e519051315bc4994507a4549d)))))
(br 152
(br 116
(k 7 23 0x2bcc51de39c2545716633c318c31562ba468ae95a0a22c8311b44d8f70c623c4b848ca727c3d9370ca1c4a68658b218a5982c9761aa4a8499de1ee678e70b311a56856986348235a135a1546294520a4b41897209d1560c42b8aa13aa288d2ca1344f85949d4141ec6909532c12a5391f29a6a8c30ab09d24c6583109a1b4b30519724ec55915232414e705196628a178ab19414c819171de0bc468654dc0f47b86520a186818d72b481)
(br 106
(k 7 22 0x5da5e22c9501f9765188311e4fce70a52748b92b0a335c4f8c506ba5e5385392613739caf09530c55857849d1718a178b98a64ac49862a3e53438895a160e24b88591f30c0fe539761964189395615e2165393615626c579ce6d85699e14e2b450c8f0e726c36d4f1ae27e958d699924c18423d0b32c8f87f0538a51a45794131428ed6a2a2562565d915434f7)
(br 86
(k 8 26 0x294255672fa9793b27a534d288d94a49c39d1f5fc9188cac617a42d4725614a558979232562ac45a8a20639d550e74144f4ca95520ab788d90324e20c5393f25647c9e90b30c4148192733c514216ccade1542049522a50cf715d27650c8c9271961d847d5f2361043d9732ae2bcd7049cbd1a4578a71362ccaa85f0c63dc2f4e713b12a5282595623450cc98330a50f48a89513a4087390b22c2acd706babe1055d45c07929467b4a5148a8af199414e3)
(k 9 24 0xa297636c15a9a14a2a87d03d9764e915055254534b910327c27cd714e2cc0849395e12e3682ec693145841f4c522a47c7502132436c4dc62a0635c61847034a3273873abe324938ef4e414c328be93b12e5289b13b45477b3a1ce40c8f88f903312528b318a3884e877926204648951865346b91713733c26ce30af36c2bce712e25e4f4a515609e94a9d852a0613a5384a96626c40c26ccf2e4294af1ce35c39c7190b0c6204b294d3248f09b0c527a4786295e4542087907532426cd712a11e5d8ab2565ea3635a2aa388a52da41415c9511b5340845107129a3e8b68ce8a5534b493d50c08414a4ea9a14ac4882ac222a409695940c438b3214a1ce2ac4985994aa6881ac20e2534b9574254254c911638c368811155852d04bd4d154368ef2561d442d15085ac2b29052f417a4149b11550c325191c6664aa8b2aba3bc1b49306d1f44686511917a52877a1a9c84b46d2aa654d2804aba1c41487912a0e40bd39314a309d0212ec0696924e2acb28af14625e3dcb29550f71c404a8ca9a2bc4ad0d17a05ea288b9c6528514bd35c2562cc368d723e49ca09550848c89b10610438a7a14a1c46b95525627c4187f13629c5788b0a22ac1c49d2543421d44981085ea7a4ec718db0a220c294f72d2254695844345e91f1ee5755f01a62836c578bd1565292d12f5e49b852b4213d2955f0611c4b69450fe22eaa89b11717d4dc4189397d48c498b30833dc718bfa7628cc516717a4f47b87d2da1fc4d9455353909535a1374e4bd454cb))))
(br 176
(br 94
(k 9 29 0x1094a20ca08151ae1545d4c507ba6e48c9788b90509b46c4dd034e45050d14120a2a862ab227226d150629129586621626d450db25442c658ba09a1062a9de4b43e90711b1ae294a7a7a1ea721f428897a5a62823ab261448cf719221c4a823d7517446c6316d18a154858d72b25747f12d15e35d1509ca2a314529de0cb35c9c9154ac172628c927a51846d75010a7a54c4a87f15648c77a166548ab1612b5d50d1d4504918b1a0e45c51d032165147793d50c464b29455342326585289b19e3dc4f48da5e20c27c6d8f732c968254cb1061fc67a5632628d030cc779070343148288f08e4343e81e94a4c81ae858559ee11ca18cf0ccad026d3958c6488721a53448d370cb3dc57c83a561651929ca321323989187ba6e8583a8a6a4642d2d0f71b682808e1194a42c6b8670e62645c89f15e28c4398a4588588ca0e2166590506751458d390db63c25c8705d53441c11d0b4b42ec57a062169b87b90329e4cc9e9392b4464ef03bc9b1b628cc797710e35c57a5e31e7b89798932c8690745457c19685a6e2729f89ca324142b4579ae03a4e4ef11641d1b03152d2ba57d0715a4dc42d150f750c2ec3a9922068289c89caca8d85184387a6599521a9186484ac1d1168d90710d5348359c5cc8c9170db48c818871ee27a8595f0c54dca389ca561862365199e17440cad046ca523c7b90b2064ac8687a21a15a0bcbb3bc23cb9075324294990c920e5bc7795e21a5588c90719636c31545146418478ef4153b)
(br 134
(k 8 23 0x578d50af1b6134a68e320e11c8f1aa1945587f18a528c2256ac84b86215e4687119d14a0d2629260d22e85789332414a4983095e2ccf70579b641d690c31362ec478ab15e1194ecaf87d10626c2987b29a274db0ba38c4b11518a29436c9d0e21044f94d0db2ac25cb30ba4c84688a9561cc4b93927e23c4f89506229c578c3176134e90bb22a0ea4e8a5119324a30154a54645395f1ae22a3f89b03aa0e45c718d70a523c9f89f1762bcc504994a7b85296623a5583150714326c7b9aa658b68c92aa276af9432565641b51d1ee0d2778aaa720754e4c50c515613a34a8a0da3143111d13b514a689a2824ac4d943166554b493945503)
(br 54
(k 8 27 0x1d43887b11664c3989711a21c499031464543e8651850c2104348871b64bc146598cb26e21c34aba2aa5388a94311a654be9d2414ac840ca75149d09b1b621c8d8a311a42c82882aba5591d14e5bc678a310e3a42a9930c230c43caf3543894111a4144b8ef6b44ad3909a26e41c42cd50d5234b2831b0a286718ef0d5514829920ea42c57cd513627599031a863bc85a7a12d29c558539362bc23cef22a4f4950a32364fc3899d32a6144b9070aa454a095d1963a48e8651324b51909307e48c718530cf0ce5988711e42c658951b60d232c5793e25c19c8d1a11d251c4b90b27a464a308319e44827caf15916646c2b94e25c4680d146144391390af33c6d90b126a084dcb1a4642c519aa1c4c510313223c3d94104a3243a4510654e42baba826b823a8968722348c89caca42c068c502649ca2a818c51c410281875154b9)
(br 73
(k 7 27 0x32907136234648328d61cc514610b955419c9f0e930c5d8ab0210ca5183e8f632c0884c9aa2741d21888ca0a1483e8530fe21c8291b1ae19c3086b1961947504c85d8ca574b913a1d4510d21741ec1f47494620c4d88d0ba32c4d204628a5)
(k 9 34 0x5142893d084568c910710736c29d3d091a2e5294d28221c618b31ae2b46556713d19e4ad1b06a9b6b689d94525636c4b8c915a354a6a1621620e21d3b3bc32aa284fa727486d9034546910717646c41ce91b68785d8db27a28c31853a161c4598c31561aa4e88b9722166498910750c1a441cd51ae38c6d8a317287848d2b5047784e941286135151435352d12d0529b6348ab32a5351905d84204f9765bd0b1ae41c6d8a0a320429689b0fe658a29d21f44685d12d15a4c8c90610ad2ecd50309aa4e86584dc4d4f4ca9852ea46c56810a823548396d232534a28e90fe2355d027a5a3a4528d50ba0fa4e8aa42cf72b44f90f11630c4e91b2ba1967187f19e3bc96865a0e27a4ed4d0ce5282386518633c6b8330fe2740e9aa20c3548d06a94a136969b60a53dc5513b174514871072766484e8db3a4690d50a532c9708f0ce8283a8694543541aa959432ba45c7495a6b46b46aa5a286268a1aca10e3544d99228a454ef074a568286590538c414a1a7a13a2cc7511720a0623386d8f66b48e9411461449688f14128a5547d08a89a3a9652e4172328ef2aa274455051aa4ca06408af03d97623c199232560d24588c99215e748830bb26c54c9f8af0ea26c9e91d30c2bc2ec38a0e26d1b12f2cc558578bb1d23544189d1924744f89b14e10630c1a4db13696897966878839461aa8589d95a13629c578c327a324308b315628cab8ad236504d709d992718998b3137354558438ab42c705230ab41c13c558f60f7294bb12f28c5a48593e38ccb03a883a763a4690761f43f8311aa26c6296525c27a4e4ba94720a618b325e4747491b0ae21c858ab146314ef08115a8a8839432562bc2e9bd11b4e45688b90b35462832495946968969de6544e57f1055a44b4779434741fc568ef4542b53d40c95)))))
(br 200
(br 134
(k 8 30 0x286ac9ad2820ac8e97d38228c1ca721fc468ef0bb0529321787b96623c4e5191460849198a2825c85519d4543143492a4c90732a6144d93325636c5584c9967144a9ad2ca5545199d236464674318ab504505231722ca8a8e2342276be99523a59491959362bc8ad9430d2154918ab32a5f48c9692ae5944a9550752657517d2da132ac92b2d2464a085522a48cbd034a8211928a38b624e8a28ba145154b492b2664646185d1561448b91d2722544c9d209b14e5645198558c5784d9861269581795608f58ca52d2272bc8048e2454d5)
(br 94
(k 8 25 0x43c8ca72628ef1452b446cd704ca2e4e441a7657c4b88b41c9e85295a236818e71ee2367789682f43c5744f56915441c8b8eab18c28aeaeaa083154129e514a189ca32918528b98a0a4620c878ab1ce30cc49034e4a184c9de1551f0479234e50503495a0bc4993b21e15a528992be1d4778974ac41c5d86322e1b6a18e720612a9e88c8fe2ea3a8ba27228d150791b623e6b88312a2bc0f49907f40c43cef0830b9314a30990d72b49711b159464ab21c50428a959872361465fc5294364c87a5e3bc39cb3a764cc50d23055a7a8f82ed3d112b48ae9a51328c8c50ea2865d5150e72ea2645595d4b50b)
(br 74
(k 8 26 0xaa8d2618b792f232348739390fc8ea86614339171431412863a450d5539c959391412ac8700b5551796548e905156619894f440c73b4210611c3f95e1566595a10eb28558e94b42ad590349861e4571550f26d85583925e1e49f09693e29cc501c873a762385692e34b6a4b4575590c220e9c823ba266423c6503936c6655f10f0710fc9f1460e20e728c779754ec858ae6244e48720a23221c8588b16639c578ef2aca50ab1864e40d23894a3a83f85299615c3a8831362ac598e721614c3387b13a2882ea9d8d2754cc90523a5ccab93915e40c8a84192b21c658310ce45c3bcab0ca2e828230d3b41c47cab2da21c6b8a09ee0ea4d891b2a2062ac568af0ab26c7babe1074ec6d94f43c8b840d632ea11c57896b1e5e48fa3a08b5047f10316345c7b93b21e23e62a720fe47ce712b42cd5)
(br 54
(k 8 27 0x2b2a292d22e33c4eca331218c2cc7b00a8d28a85990e414469d228a25a28a818ca0acaa9ad2643a5750ea0c536c3c87110e18441ce90e628c8592b23625c819153540246aa820b333c6a89f314b5aba554e08a302f166ac9c528221c7387795e1c4c490522a6b53914116629c5798614e8e859845c696644b98535a9e84e41c48a87eae88a91a034624e92ea054a2999071614504c51552bc594990610a223c750990c41941d4a330a0ea4c87106211ab291939c5d48a89a0e4b906b8a0a4e4148591b22a3bc8c83dd2b1deb193a5585d)
(br 44
(k 9 26 0x11928a5642949d22a23a6a88ca360713552b15a12712d21d1d2322758900fd2d28a38d432361e47b8d51432b49993b18a9183886a93a2b5411194144ac8b8935145151722a2ac6596d24e1aa96a0e1d2aa8cf097a566b8599ce236a086191b464564e30e925a5148c90f14138cc504ca5e4e44bd7522a2826a9452aa9188c8e74155d12f355194bc4686b0d53dc93838a82112aa94a1566d86293e4148d8598ae9564e9150c52bc2cc3ea3a15639ce91050f231423ce929c264b904bcb31166287f13e18a5c8ab14e3a48ca728f89384710715f40c5d8e31560692b4538b31ac7b8db2948282aa362e408d4e55d314be84388292f0f223c9d9415744e43f0622bc654f4166314691594e425e3495a6742b51512b4643a52d13b236718528ad504ef06928a10e19640c3bd454bcc58572944bd5913a10e57d1513d46c2088d93d09a8289e98a1e44acd542c3540e4872824645d12f2fa15a9e8594bea0646d5f1072367789c8d55544bd5b11738c4bd0513d1392e46788ba0e57c5588394a27482a6623a2728f95913a3543894522e4bd0f14f23e9188189ca4638c658d525e2ac9989d4b438c9997d18a54c8d97519614ab285d0aa3a47391f2aa3549190513a9389992f25a858659032b23bc8e89d2169580cb29432a72474c289ca0a5944e8e91a42ea3215d0f45d8b315a39c32d2f23e2e44e87d0a51548d96511f5144f4ab10715a329050ba0fe294629aa20a2ea978c523e46cef50599)
(k 8 27 0x5152b504a50470248b90b2d26248a85282a314d51720a5594990d5564878e71de1328c8979593a43a88aaaa14a265750c514a9e82e4712b23144d062a3e40ca288735a5642882d2825546a81351f0f60f47388f166354a50b32641345d9969c82749c8658633542a8890d630ca70792ec264e90752cc4e46a90643c7381e8710f2206288e90aa1d28a9720ea5d46293d27629c4390b2b226865956968ea8e92b42647482389f57c4b8332b220c9183a8f202f41c678ef31411a5389922a30c3589d8333a44b9410e26d84e44ec4741c1989714f25659c198975147794a12f41c2ed451de564628a543c18a6d8831de46cab8c315a50d1908b0a620c3d91b1863542786b1d28f83883595a2566aa1612f21e9c8970aa26d3d0ef19e0ac4190b2ea598818ef19636c4b8650cb3a45993d23e1d46289f21c13a8c86da862944c8d539c69))))))
(br 106
(k 7 15 0x255070b246d0718a5789717d14c254ae93628c1d4c2a1a0956744d90d2ac28c4d8c54ac194a5087031a0e2ac4e92b10e2c95a12a2947d196294ab08d3dc40c9b02a14a1889304a92f40cc907b89332cc50bb23e738188872b4710ab146314aa94a59c3a852b0a5b43fa3e2564bc4395a1567b832c55a3e738a19154344991224e26c628872562ad2d)
(br 86
(k 8 27 0x12a618e711a514978cf0822e4d49191560814647196d06208e14a4488116730dc1312664b790b13622c958ef4642092a0d2c28ab0c31560783b0692bc276618ab08738c59059095750a51021ce19c1d8d21045780a92a82812a528d2194cb5548e90b3426a45c85d2d22748a9192fa24e4386312e234408651c1414415990872eac284a90510612849c8c90b59c82a9a06747c81956ce81c5430ce112188b915e464a304a88394aba91919e05292a1743599916638c6b90b32618d7512e14aaa9191761883495d55c3290508faaa49ca692f19e2ac8ea06031294cb04a9e84ec2510205a3484107a0337051514626e4f5a91b5154154b916746430a8390b0895b45b4e72064fc9583a1ce458b688b2c6236ba90b4141963bd1f23648c8393b14aa28ba9455f4bd)
(br 156
(k 9 31 0x13639d1924656c9b87511b414b690d23c468578be1b6438479162324988308f2cc1ece311b32415e7198a35c434f70db50c1728a8c32b238c828c515e7784b48f2ec4dc9f1564ac46c1b4e32765f44a8d70bd3bc498310bd192474528950e746c498d7062ce873aa61ce47ca1a4623254c5d97d3dc5ac71a560bd2556d14322a8188f9154b41b50d28c36c18a8f84a8da35c664f71725194d20a51447d150a33bc47d231054dc4ed0d5540bb5749696718a58c9595311a1863394a2766496d1461b45c89194318a5b48d8ef27e5784a8b6a4681840c9da46b98238528d2868518c920c1767ba6e33267828ca50ea35c8a9562da18a11245aca40c3392d03a3245d4b922a3123a9372765148697a8389d82f1ee46ca18b19b612a4388c95635c2ece311939c2ac2b206156514438bb0ea454631451044ec5e9ad1264543e8a30ca1b44a8ab22451420cc50e427c2ecc51fc24c4493612d2948a85292a578ae83118a554a296d22a20c1e87d0da26c5190d1c41c45d51925aa68528e72cccb)
(k 9 22 0x8284a8ca0521283d0122f42a93d16317aba8598a519c2244f94612a6b852a8a0626a55504e97635c195452aa14c9e9750aa2ac3d92d164254c900b4412541644da2a23c675192aa1d446d0510d10d1764a946031996ba8e72ca23c8c90d28a44849c4a8af1465e9031765548285925aa68651742f4b905193d2aa23628c8928aa6844a5e3bc468205751728c8ba86232c4e9ad21a1b4534c908462818c8f08f22a25e5c89793a7383287e15550c1d43f5742065d8d21640a434aea6a4919452ca36c8f94f17651c958894bca508924c2064a9050c421a1a52f31428c5994d2ca2744d8c320a12660c60cc328620d03095a065d8b28a518a2ec649894f428c4795d1864ac9193f21a718d711f18a2740b4b92566d85c8bb0b236c529ce8d85185194a324ab04d97612e4a8818470690f44688327440ccf23e362294ab18555c29455a760ab2546d88b1c65b4c29450da4544daea0da4344f5032e42948a9892ea0465c94607e1a4c50a1b0a6d4d69a91de564246ae97f2c66d4acb12314a297514d47c5d4c31032e52d41c2749785293e0f45744a9563dc2ac5927a20c1d4c50ab21c156529b623e3145996d0120548a88307a1f434aea07b2545586213e3685d32c71))))))))))
(br 112
(br 100
(k 8 32 0x9c84fa2a1540d2ba9652aa48c1b51f26e4f5392b2bc8288aa4340dabc8ba0ba2c81120e0ba2092a2f21083d0c210740ccc9212766744913d4142aabc8792824e49e89b17928d4d25a13d4bc8d96912a1f4cc91d3025349905e5752548a92925a4084087907a18414e8a8920542dd2d09524c2541113250c3493a01609da0e2dcb790b5d41293d2564e4ae929554b888f0ea2ea4f4ce8da12a4a49d1952644e4818515942544688a61408f1b5390d24bc919852e21742295534a5749d89d0aa5343e88141427a8295508a2aa4695e2564bc409292825349b9432761a4ae90d20e1543d11d1342dcbaa5ab089e91b1752543c8452ca454bd1592ba4e43dc7190b2ba5051506214416c5d11f2042649c9261a41327189e8d242c4d8c31565342e8a71462049509d11d07a4c8fa1469689691f114414bb12d1545e84d4642dc478a70b25d49c8bd13245545)
(br 98
(br 48
(k 9 34 0x32c9791f0f24c8bf11e2ec5281d4b8932de8b720e46c0f51d2821552545515e2f43692128a1960ea5b8658b70e35548323209915642c778a358c57a3611b042559ae0fa1122dc2112a5e82e8f20660844387b16e132478790d42ad0703529432cd4a5eba811a369811232ac48d75524228595491643c9b52aa2ecb689e832932be84a96e3325746787b2fa8c8664592fa094c087521e47c26955294574465656944642ded488d5754123a119594ae91d2da0a57107d2e220aa487a14626c504952f41942648d51433a5942686523e2bc1e8750fa1b5a91053907b14645c0280d04a25c9e97d0d626c8d07b1b44bc990952cc95a92114d2803aba90b0ea1b56b0420f6578b26042542ca7e29222ebe9851665b441569302148d688227a28c3da422728e85509e92a484b709a2ec6649094a13d2943d13d2f5110ab2062f40845184488eb588e92e1064a8870892dc234398972464445fa7e16e8795511e17e3c84d0d221e2544195e1364bc3d8b732c16c3488713628c818830421e44790f2aa1745f93210e48c5593b2361568191116e32c679662ece9)
(br 60
(k 7 24 0x2725e4b89190fa0c4bb97d0a72f43294525e9c84921625ca508213b0b226c49a72114c08970da1a45291f2e24349091b23414a9c95e09c91aba8ba2aa15e27a5b8a52aa51575224554a2b2212323e4ac8d9212344b8832324b49e91d0af2246585e96e1b6a2865176748c88a511d4349948cb294725e6842789716532c4bd0335a654c2849ada1deb490501a2648b90b139564aa8db23a4f495)
(k 9 37 0x46c24c26c5d14617c2d86921635c5f88f11a19649caf10b1964f8a39492c64aca2a060975853f22425c0825e9d23e832c2e841584ab0b715e27cae8750f64a43e8b22cc32c37aa49752aca190706728c868bf0832cc32cb702f9121f84850323416d5d1492c223c9483d3024847509a2ba0f6a48d215d4842694908b29c2e84b1662dce908a12e28c2864483d22cbd0e908925e4ec8d8a728e2ac4588f5d41e8bd08a2ccaf2ac4588d24638c2990b1464343f851a9225c4b5190579122ad8109a4a44788309609f2bc750f613e2bcbd0fa114598da2484fc991665d4418e90ba21c4f8a32aa26c5f8a706d2bc948450af2521463694508a1748d1262165e83286b8da1f4908bd1d25c42285d23c2684786d09a1142c86b12629c5b8bd11226c2e8d23981e8ae8595ac350174418ef28e0441483906a0923a8215d48792b07aa486527e134c091d34a5c404845252484968bd44407a232ba9321323e8a488f414358164992fc0db2348f5742651b1c626c4988700e94e7484795e0da8382c88d1561744389b126134948af1ec574cb2b20e41fc368821323a8bd07d2dc024a308a5c53900ba8888d0fa146a192f0b2ba85987d4b41d53f15e2ea65a9241c5b9a509a4a4499791d25141e84d97a1882aaba95e1065583509a1943e92d0ea4444989b10e2dc0c9450620f45e8450b22cc538a221a4f49698528a5748588707e444398530f632c5b8b30942ca9f94713e4ac2884f21e35c6d90321656423cbf12e26c518ab0ab02c95020ccb2924b42d90306d24c518d70d219c890ca1565f86b91e2525549f14944443c4594e2063e8418559122c820cab0fe1b48887514e288b317a13410835154234bb05e92b2426c45d527206674048aea1a12caa90f0521144912e0d45d93904f4490e6ba8aea722bc5d89711a0d4268bd12a24c43819164a291104a0c4a5)))
(br 94
(k 9 38 0x17628eba91933a2528a89310626cbf87528e6544989b10646c5782496e8a80c665aea9383d09b22aa987b11e2ea5286b8832569e90f2240c85d49e94a2ec498ab1861ec8a883136c4852862232014b89852562ec41894a2a518528478ea0f5111d220e27c5d93d5342c2528ba91235c5587b22a30c0d4a31762bc0c83112626c418591449c8478d22544f4294968752ea23c9e8518a50d230c458bf07a2ad4709735c418bb1754548116e27c208aa114294248ca0329129684f8da2ec938a1aba6744f57517503422419065534348312721144a824a2ab2854ce90a48653a4878a529a2244d91b20422915272a285384a10f14a2242a9955341e86d0824543a850515174c8851a925142823a8af27a53430c9528a295750aea7a2baa497d2da0f4908a3aea20c9486d22a8888a8590b70ca41c8a92a9c825c6513f25412893145154a39391365d4108691651f48783297618c5b84d1461b4e918427c4646949e91b15e9c92a04392b13e65b5222c7b88f96e43c21e1487f15e27c5b88b09f465070a742c7789d97e5283e8bf12a0840e84d0da4b4ba9460924080d66594a254750a512aca91113d6444f44103a88f1b620cb281d5d43291921a0b42686d25241c36cb712a448578ba02d2e643cb49190651cc4093736a4a8552420655359509a1742ea27c951f48888930a206968bb05195d5942488a4f4369d20e914a4488151479)
(br 78
(br 76
(k 8 30 0x9166a48a7222615031ae46c87a0a4b4b88610559d23bcc29060cb2ac4686943493859aba28c434828ea10d51496820aaa8a86787d2324fc1a4f728e43c6d0631669781a5491551d47491b2220ce4093325e4b4a288d0c227e604650655345186d36c444748f221c25a3e8752dc22a40c9694e1e44f86d1ae578868750c22bc1a89321e22c4b8831ae20aaa8b322a4784096108ca9a8694a2aa017194e9292156a2857a1e14a5188310e1965b9ad08220489)
(br 116
(k 9 25 0xd71544185b0d62cc45d2b1471ae19cab1360ce438338a727c414414cb1f435c6d15319425436d152bc2ac4106514d2547904b9b65b8938af43c5144bd0f1ae48c7b94124219e35c6d9271de464209650fa2ca32a5a454998229050ca504a48b2a8a154778ab40c0a840c4da2a524554550424841c84144444490a365d8408259662ac1281902a27c108af28222c5b84124c0fa20c43976136234518b7081414930ab25424e5daaa21e6b824cab12a23c4194547c1b68d95e1568a8778919ee5982bcdb0c61ecaa8b316e65849c52511236246a290d1b62acbb22e0be8f83395e03b515210ab4550318423c2064f94e1e43291b1164b48d83a454439192421149994325625c4084093629a6147d2ec11e5d9262064dc8f91711729ccb0498810ae29c4d86b25622cbb07a25c3f91716e234b309313e46c414a72826b88a830a92578514b715e16e65823cbb19426c810220811ee46cbb0095247d1122ba25d0d10529d651231664a835d2310e24cc28db0d72544b54915e1de8689f10349c22e59a561961667b96e1b629c8292b43c4ad0755469)
(k 9 26 0x41184b29556a44a4aa8f250c5140722947b0850d30230c948f20152952104a08aaa8bca0a15432c5944190516630a320ca1849501d12a40865a5a0421468288152415e40c5594a414524bb1032cc6b8831254d149065034930194bb09241c4b9292424b41e8550faa682547b1464499122a105b10a3aaa146554308cb07920c29507292186146879472541e46596e0aa6b9215344b475079514594aa881252664d69412420f45592d32ad88d4a2a104c886a12114d1ae24d0508245c838db12a4accb03d042594a3a3664425489024aaa5b85da8a454538751a406a0f62cc6911a1b40d155454ab8a1a5a1964dc9f32d052ec7792d0b350c1a83a882434204a71862ac838d694a19432c830a322a44851ab22484081a946498448348925785947b0868c314e1a43d9128a9552ba1963a9ad04a0d42a865a0a5bc32c9714a2ec0484508411b32c6914a1363a8bb1464144a8930692bcb758455410e3097924e1ec3e8630d232c2a8b7534b094507525c514b310f29432cd70c327c0ea1248292d1a48c895146538644578b321a114439ad232254693528a8438f723220c868db2b228c3a857c6daca3c9210484211de348453025949d8e333a28caa8b71191846d8934144dd152ec28aa690f352414ac9170da4b4a0834a52454c891f242465b105294735a46caa8a321eb085516e4491e04329220c1ed2736c248410952bc14e34b061b6438a48db184598878db5344ecab17629432c524a394d1492ec598d21949583bd49256554558c21deaea0a0a719623c8f9b69483a82768a8d254c7191b21e53c9994d36c529052dc1b6aa84a8b3a923583588223c918b32525188a8a72da154ae87f102294518410ea32c5985992a47c3bd054bc50c959372e26a45286daaa9685190529a254d68f2564256ae89593727e5c50514a1e4da9291375644fd4d29e29a8f92d48511)))
(br 176
(k 7 29 0x2253d2325343287d0ea25c5d9992825140499d2ca5c49683112a44428695a7a2482a8ef28ccc92312e41c8d896a520d4ca80d0aea7a06551757462d0b4f4afaaa594695990ca8881ea327240cb2fc6793f1de3dc97a7a82859a9a1eeb8896b0a25422e889231de41c97919236ba8a6a8a4090d15e09449939)
(k 9 30 0x9f29a2f25d91b28e4ac164450ea22c518290422dd3d2aa2aa9497d35211c3289513612a5b90d0fa46c519470bb534a28ba81a13e83aaa57d3d26e11d5d0ca1f44a85da1a5c440d47083aba4a4350b736c5784f5475d451c074bb26e4343e865484a2af21c62eca28af14e26c51a1e0955345d94714d26c5f8a74640574b4cb4ac13e43caf224790a723c434329322225343d0448a1873302968879324081117527a6b49d99921e25d191195640494109392f21e6c52d33a5549d9412b22b26648909f25c5913f2aa4f48786528e50445096a7a948978cb02a2324490f2769088597605b2dc59a9a30212f2252d12b4848d907282818c48bb1161fc8d907256234328148ea112d886716e26820eaa9471de46c890ce234ce9ad01262429ac28f20ce0e82908a2428795e27a0b2d69214442062343aaba2650d12414e1d45915503541c38c5926e4ac41d3d23e14e26d190fa60405a5749f89b1ee28cd293d26ebc92b20e4648792a08a968f219446d4505fb521e883b329c8479a90871192ec71833a6da329c87532c10c164cb2642aa5993917e498aeb2a132088d294d2728f84e4b340c0b2d2a220b7534550ae85f9321941e9212d25f53d21e4648699d2525059102c92f236d29652fa5a48290d2424f4a088ca7257812636c59136232718b2a8647c69d710bf0fa1087527a28d3932213208995102485750950451969c8499321543f84b1020f43289b1391f41f4bb21a5588f87795e50c4e4bf2164bc47d1b16527a888bb1360b28181151c17e2ca8a15e21ea697520632c559123082fd4532a5f47b90b24e35aaa8ef14641ccc95927a4a4c2851a421714e49f33a12aa683d21a2ec31))))))
(br 116
(br 78
(br 136
(k 9 29 0x21c2762dc9b8a722e348ad25646ca38e75540283924632c4187f15617e0f6418870db29c308ad08108f21c358711725d8aaa3628c4accb19e016c69554955342f8ab1542dc30aca03c88a0e4950bb0bb2548114e16e5685b87a102108410b71c4678409562345c9361952044690318c939a719e45cbd95f4b45a46d081254ac8458e225aa0895b325c440d211ad5f44b8610bf29293a9e4ac1ed0719e29e8b90f23e2be8d8db19623441ca71432cc18c61081996a08ab1210fe5044396e29e1848f8e2ae8318349361fcb891719e1ec469410bb2dc538971561856504d902206438790fe47c8b845c872b48d8db11a20c38834ab22acb886121eb69313541841fc4689b12646d031b62ac4c96f1965784686927c25627c4c9832665c4a388f16517c9d94d40c3085c5032bc878ab12e2cc568ef24e15e43c9394d28e26c598ad1a4651171de15a4bc958afa661569b80d97632c51cb293e81851c8babe49c9f96f19e91877a3e22e5b91b15f1de87a0a1174aca38a1a5a13e5d96d1434bc9b85d96e20e27d2710733c2dc979de0d23085550322e4b4409322065588b96626645c96a462468f8958db46c27c2bd031462fc558b309b2ec2cc7f106ac86a94719e20c6d89f1561724c8e214f3bc40c5d9b61b64f8b710351c5587799e2bc5692723e9888b99628e1969b8db16e16e9991b39d15)
(br 48
(k 8 30 0x6244d97623c26d0f21a524468b30da0aa9886a8821e45142108ca423e8599ae21ab286ba2a1ae454af11216e21c868930f22cc468ce0b7554950bb08a5f846caf10e8285b84a976568d22ac0ae4bc878ef07e17c24ccf0d65d8ab11a0f612a5d9361ae2347796628a7386b95a0930633542f8552ec2ccd70e72b4aa88d11234890855121464778592aa4390207222a554368634c4b910508f17e4d92715e2b446ccf103154414db1ae0d426c938ad21a4ad550ab2344485d86311e1b4958952ba554568b315e2ac2383190e234d5045166414b7086aaa47c575272e457486893a0a328228b70b732c6a9050aa4ec8f8419cea2a8207d16e1b45988d354868b91414148a8951c41de4542c90d0ca5f4b69455246a840aaa5345b87123249c99)
(br 92
(k 5 19 0x10546cbd90d08d1548f92d09b514b696f0560f45b89702223e9382d26208541)
(br 87
(k 5 24 0x1555241e8d2664c89a1236434c29792da5a44188929a5944c5610a4921104391215c4ac882a8225487899)
(k 9 41 0x8f07e1de3da42328ad10e2cc3f8b718515a22a8a6b44695505b82097d0414ed5d0f76548c98924608296a426a83f89090f1b66a88b11e1f4328bf12e8b95907b5342ed650bb1de82826d0515a55498820a8a1fca183f9662344b8b75041ec5500f4d5484b289f20a538d22ca2caae88d08a25c8181134a644bc96d232614a688b94d1e49d8092c24548686d2b25042a9056841149090d29a25c2b5455c43026a9210da594a28b712e194539122544c88786585b1ce0744597619cae91b07e2a63485350ca3853aaa2244b86a87b11214d150d60ce1ec4486b40c4c8cf18c2392b0692b42fc839152563dc4486b08e265191190ce1e43492627c4546d955057154818792ca1aca288a28246481a0a23221c538792aa2b4a30e71452fc5690523625c9591f06941c8a9171193dc4484387b14e4150313227c1f44717c2b47f14510520e8c95617624c238890be2ac4190f15a1464391b2aa7783e83bcab1b621c4f86b11932cbb0fe1465387925448c8d90321e50cb309f0924681f94325633c879051de1ec8b851a0e36c538ab1490d62ac8d95a25e4ac3587b1061f4829171261ce3f8bf14e36c55a0608a1b4599332062ac2ec5517c9b0a492745c7b90f13e264519190db47c55849d172462accb0bb25c2ecef0939968d9ae40839d2323655427c55a0636c3d8ef11a0ce4d8a0849ae21568384f9ce3bcb70ab0660344595d2aa1944b92711a4190f09f9561ec3489b24e32cd710f10f07e3489b19e18c2f850d232e246c5350323243c6d87b02a0b4939aa02a1f42582527c28cb707b1b607b1a5231ce12e4f8cf0f20e81f833c7d20e6a83512a2c90d0b711e46c4189d8c640c0fc930f76545181f86a0d24f8479b63bc67a4212a0fc659ae20e39c1f4ef2ac024498ca5d88a88a91707a7b8971de2669d85d89b39cac87ba8220a818832cc1ec408d726471)))))
(br 98
(k 9 28 0x6d83481094e2fc6d0b71e48e94107116e5184da420b728c610288d28d820d032bc2063dc6d21e5c49091d2cc2223095659a767791f2362dc659031b651c0ae1ecbb28c3685994943c4ba3e2cc838ef0fe2dc4b47d12e17651838a1e0e2b297508d5552b0511e41a44694e0cb19c8795e0591a51d0930d24187ba322be46c818793425643d94110f21c8284bc6936c559712424d838881a625047b8a3176484438ab27c9528a05b93621c678ef1b60da538d21042a9a92e22e29089f21e124ac8592225e83d0cb10616c484bd14649c4b8930a346c57857a1e1472ad2310f0ab16507083a82ac8a993b2661cc458933bc684519552b22bd0304185b26e6595311a33c9391f1261c4838ef21e48c8d9031a41c49093e4488888193925619c3e82d12e27c5187109a368bd07a0bd28c610621544983e89c8c23c8d09762221c97203091a5746583a6444180906a0b4ac945017a41911584478791843485121e564650ba2c24a8a2a3a0ca2c89f0fa464968310e25c499)
(br 94
(k 9 39 0x43c0aa4092d0c329cba9390b24a8398c61431547d0e71842ea40a4e1215145d0961432048b91124e464249ae21c2564a91923e53c9f8bf0c61fc6b9560fe4b56515e15e4445184a1144c49f0908fa114b296e0a606139c951160532ec538a31f4b288f0d60a49b0bb02109729cd69a105212a1897d3024082d0925d4a093908a594128b715e25a3e89f1651e469096b52694e291113e644b09710320c4ba8b88f209410b0a13e208116a18aa564288611340a8968670e627ca28ef1361452ec338aa09528d8506116528d0f08124e9d8590ef2ac6149695e242248ca09204a8c24d8ef37a164154ab3025c41cca70621343182117eca87d2ea1a826c328ab2763bc87a8a464938490f42ce408b721e368b18a312629c958ef0b235c9c8af0fa43c4f92716e104889720ef2548693d0c65645b91925a1f41a8310da5144f9712640c20031542686b11e5d8259560c4ba83e8ce1566b85904d8c21e93713229c28c339031b4812722bc4f8204a70368fa514618d74c4790552dc1272047d12440c4c8320a327c4ac9b10e46c19c3d09b2dc07ab09322226183e8924dcb906b90243cc099128227c20849132184578871a41b41b4349454c44514108111e1f44586b0fe1e4538b734a0c4552b24e498861255051491061ac1d83f11e6193911626c8b8ab5d4988b70aa1ec4389f0494141a5a50420aa8897d06905ac284080a1642685d02a2ea1293d10351422c3d1052e44ec205451160641890f055604c296128209426c2aa22081514b909b0f4248ca104524585052642295a0ab15a1644985d13e0a2578992b20e44fd6116e21c3489b2543e8cf02a1349e81907a514144a08a0a8a1341e82113243c9086915a309710821b489)
(br 92
(k 9 26 0x49836a064c44c45509913616d431de1de5182d9360cad48da0ca4549317d39c3bc738671ae1cc268630fe828c08e214522a4d8329461464588f2ea1b4534978cf13645c9706d29c550ef5b44552720411498b220aea0a48c1e91d204c094335a524ba8af16e27d4108e88b1461149d91f2da13431902b284103e89b10307a4ec4c8a324e4b46d2da0caa69026148e85916e594c88620a25244908b9731ce22c6b8f721e4084d0813bcc29491314ec1545b32222a5f48e84913e1040a8310a25056116e2bd551031032640a84510e27c5b8250822bc188552b457428a3291f302042b28b2b0a0b42684513d6a48e9752aa3023696d1313bc939021f4c88410e23c83c90221c9d8b30b21cc45897132ae85382f88aa7659ca0a8633c6b88b12e3683889a0aa1947f05511b264aa9de5b4186368cf0f22ec4fa4e1321c45786b09a27c4785f17622cb287a1025f44c9ce43c57c8a89f0b235c4c82a9de49d0506d12427cb715a88829c5f81d20e27c9589b15a4084102a644129392ca1022cd0523a0ce53c13681a4623c5b887a4e2f622cad0aa93621c7310325c5789f149594126a7a3615d20a35abaa9246cbeb8223641599166475110988da3889901a8208aa1cc26a220843e88f16e2cc7383908a1c44b8af15a2485691b13b20a57d0323e41c7b87113e2bcb2849504222ae9a532a4f4c48670f62cc4b893136664129310aa1444c8711023291a09b1550d)
(br 62
(k 4 11 0x2c21e4950e21b65b85ba824545c4891562ec2a931)
(br 70
(k 9 39 0x618a707e19c3d89f10e2dc5589b0d50518b31de22c25a7620c5b8631844d8ab10e0ab1846189b0761f84d86929c0f21c8d61ee43c0e99e5682f8a20a71363490f20e368598e220607e16c3c8cf3543506195a0725692a2ac3584b0a320cd485923a21c3990d17e309710b31b4b29592724843893d39c0ad0f2308a72624849521a1641a95e0da1849311d0a315a6b4de93710e7545b83933a435412b25c49085113624c578690da1e438912292554c491d0724342c9652b24f4b880d282484288350f21c45d0988b3654c497d23a4449096127a5743587b0962be308871165c44d089073184918c323627630ca315e22c4d87b0d61e48e93d0840e2146309392e2454d5054092ae87924222c4102b436a621acc890d0b21e4692824749e9592ca084268150824449084e48e915254909120d41904a86d0d50e55d076064aa813c218c217c1d0822248e93d2ca1ae2890d0b20542e84d06a0281e430c612aa569b5332504b093d22a2420486d21a2ac288810d52245504092a2624451531212aa089b2e25f4398872425649c8190a2474b28af21a4f42ac890aa104388ca1ce228818ba8d20c26b93d21e39c3ca0a22e2bc2547909a0d41e4552e21143286322a5945389f0422ac67905082128075491562aa8e91b27a164518db2b2434b88510da1c499)
(br 56
(k 5 17 0x8ca1e368b720e26c1249f1712fc1b4890b30844183095608e2286509f16e3c83d06d17426855)
(br 60
(k 8 43 0x57407f40c8b8f719e6aa422bc0d68baea41cad2aa10428812a88902ae8cf1ae3dc879b134247ca993713b4acc893304a48c355212b42a81c8822bade8aa8a25c54905682d1469085917e2bc4d84b0ae21c49851292204611711145c50d1751aa8e81554d0814849791b29233c439de29a485190c32aa5c40e8ef16e0e4ae91d134444328252649c93d15d18639c9d86319e2dd311115943545d17541423c458990a4976614ae8253221548d87ba424349b1ae136879070c347c5f93b14329c5c4479de15a5b8931b632c2884551427c909490bb2049393919e1345f8630aa9684f8aa96e36889)
(k 9 37 0x351850304386a7390220a2d84508167435469093aba9080d2e222a888af02a02dd5d1123087b312564185412e26a8568c31de21c558450724083bc731ae21c4b80d2ca1444986a1022e8348814b414f184b725a175110d50ad21c354a725615c418db13e32c4988b16e2bc2e8fe26c9501fc568ab2324092a414ba85d25a2dc578510d22c83084586a26c0a80d0842081861cc8c9022bc258090d20840a8395d4ac8412c2444354b726218c82827cad454778590ba18815d24e24e3f8bb0c218c490870e630c2f8e72760e5152045b8af02a35427c204c310e2fc4b8b72420ec3d8d5112348413125c48895a1122885688a12a2e834a5a1684730cad176524818e71de1564d9052ca15d1aa56b4a3081505a0842b85d0a2104438cb0e618c4989f25a0c45786919414d184449550ba1649c9490625c4539aa3bcae88713e13e8289702a114328b713426c23cef1ce6449888b17e25c5b943156a28308890645048a84588193e829712422bc2fd1110e5540a830c5990f23c535192861cc4389f1366a81aa414c323c4d8a712e27c438af2e20e40a8220c4208b70f402d2dc448a713645c678a30825c45588b1412e26a851844a06908652b412aa092d2ea4544784533236c6588b17e2ac519212b22cc309712925148720a24c108511022a85784a11115e2cc33841a625b8c30891643d88c94e27c3f97128228c6d0a188293632c4986711e224258151461946113e13e35c8897e29c2ac8f92b26e16c498db19623c458bf1ae2244f83114e3f83695d29a434c8a3223a5242d8652ba4ecaaae2166184870612bc348778b228646451032a9220807461064584ae86d232614189710944442d0568ab06926c6b93d23a51432887184184bf0622c22b8512e222426ca713e0c2579190f415646d051741ce5689f1464643554d2b24b4539710624a84da4e2dc99)))))))))
(br 100
(br 144
(k 9 31 0x15d23625c818d70e6236232518c31ae49d430ba2485b92710310b2c239a864645509b2d22fcde9192e24f4b096d0d41553f08104946c8f01d49189f1ee5682b52b4bd430754345b54d26e143254568af17a4b4a696e21a3e886a360844f45b861236302469370aa4bc2b59d0fa16e968a6a1ad485b8b317e8c8464518292545e88d0e61841091e08d28c5b80d2318af6b49e8972765688f2e20d6a86568c221a3e9591264b44a80d09514410ac2ba846c610ae8c2175610fa1a4a685933a0828682e8620848c84a3125d45d5a50954f41893f252564a084ec950625049495a24c8f8e7236a19a927e23dc129a10315eba8b20f20e82085192a0a84f4952042c23084a2c2269190fa0a31252d042c28574491141e8534a324e14d584b730a176969190d75b45748f12e4bc5693a09d079106468931761f4691022c23d8e73520f61049886904a5b49e8bb07a0aa3c97a0d22c88f0b74b41a856862a280f2568568eaa68451464a445c4d9b12de2cc5fa5e6f4ac96d2ba2ba23e5b92a09b1762cc692ba1d41885b0ae4088193b5145344d04a96e2a8931450d423c4d92f2b22ec538af1461e45d03c9465e847c9d15e24c5e9271ae2042e9031f4584408bd29aba85d90b21e216818d746d0513b16125e4dc2350d40c3f821a7ba86498234bb4c412d2ec308790fe28c399ee85855d0b35c0924695e28642d1710d46c5b8a18f721a8f8ce88d16e87826cbb2162044791f166124082e087f2fca780fb0a2bc1e86113a73813a209ce40c8584ec818a72fa4759d21a2c88d49c0bb5349d464d5)
(br 152
(k 9 23 0x13d20618642c8195a1ce1c45d93b16d0f681a5e0ea6783d90b3bc2542551b35a11b2062ec3986d254e719e21a779156542b4e30b90aa2f48a94d0712b4b8a8a1432764bc3d95a2acaf8ef1262ec1ed0b2ca7b825456a5e2bcb89450aa2f4a689793a828818b31c657c579050ad4bc5597e073a8640c50c9b15e33c8fb2a28640d1b1ae4bc2b45f90b414554368e72ba9c8859c607118641423c512540f24a93623420a618da33c718d709a2bc5c8bd59435c568558da4e41c8410712340c88c89591a42c618d7124578bd0d72161449d454a305512e28d1b15649c9525e29e26d1522e133234f70f72e44354519504a8e29d8ab42c4e4a78f72b42b4cf0a2a7a7182ca0a28642c8f8ef28a4ac8b9050793dc71ae2095a2a388ad0841c4124e727238c7b91515612a518af1441261f45785933a38c8286d0d25745114d1248f8ad04149c1089727439c518bb22e2acbd2dc0bf39c8b96624c4f8b714e2bc4d8c310b276978ab0e70409ce4694628a3e83d10b27421629c9d97623c2b87f0da2dc268832ae39c998ad07f2ac8f8d706b91a518af3dc39c39cad46cd5)
(br 160
(br 48
(k 8 31 0xea569c510eae86d092c08af0d22fc2e9392ea0591464a4b88970d61745f88f08a46c5691ae083aac220639c49869674a6aaa1f41a8810ba840aba1643690d1d4b925e0faa28568a312b4f44351b16e2fcbd07d15a28d851810228bf1026b5552b42b59d18146c6058529a4bc9d2320e715a3dc8192f156095891364ec75481036a06ba8e091a2bc2345d1264e423ec08b91ce3884e8d215a5ea2a08f114baaca08243428c83846a06ce8ab095b3a5b847a4e1468d91909d26e47c599ce15a3888c88d59413a8cb0235cd5)
(br 32
(k 8 31 0x2343a83504f8a32b21755517e4548c9610871c45508a146369650831462065686d35430c3892639c454af1562064d98508d1a43e92d09d8ea0ea5b82d17e16c4f8492562dc77aaa15a8d8711ae4bc7b8d5032438572e217e1a55f03551f554af87324e48c8190b2364bc5f9071b49685550302c4e4399032364f45f90724c49c9b075057124ab02dc492cc4591b136738598552be2ac4992d2ec092398572be22c4189f0be35c4d8ab28c9508d5142dc254a31ae2ac568750fa1648c8bb1362bc2500e95a434574712e44ac8192d07505924e6a89b15a13e48c3f89b2163dc8692a17e2b5151431aa96b8220eab886a361aa8c88ca5e594a283a86d17e4bc0a96d0b26149696528a114b90819550da2ac978af124554a3172514b283515a5bd6127428c3bc8388313624c124bb1464a97a0692b43d)
(k 9 31 0x17641c2cc8d843106818a31032ac40cc308d2068584393608340cad0ad10622c558b316e23c9497f27a3dc7f0ad07f15cd710315a4a43188315623c2ec5bb0a12a4d92d08715c469de17616e594418a34ec43863252154128818da718cf09d8b307e4a8ab10e3545b92615a1fc2548b1765949693923612a6a9850ad2fc4187311e24c5190d1367384fcab1660849486319e39c478bb0932dc7d0552e4234b08bf25a0c45d96d30a26c558ad5142548192715311649cb717633c30c8d27a3dc258a30be12a6b84a8fa12a2cc5197121a4545d98539c39d2d0952ac5c818936094498ea15d4bc6a87a16627c4fa8649c3184b10612a2cc5523e26c6b98508a33ca310e13b17a519ee17517a2a86b2fc1863bc4f8d724e26d0719e1fcab1552760fc2588725218c7384a86a6145e8519562fc6788b2b40712b49525e0925e83111625c3e8931363a8438bd15646d650b315a18cb088b12626c519aa0aa27c3489b2ea2b43f9650d606a4983119e4684645988d19d5855d0aa5943e8b0a5a17a3549691b1641908d5144544386a93e1f43a8da15a1e82fc590872ec464a308c976738b2a5e23248d6119e1466b897a1615a7185d9ee1452b46905697e55861a364e85848c92725aba9550ad21c8d8691862ec4588d2ca24c4d83d4f41246186925a5944994517e2ec1e8bd1363548f05505e8e70aa369465940c83d30a5145693d2e481)))
(br 176
(k 9 29 0x1051751329d883a5a5c4c282045530a274b912923a4f43891929a5d49c9262342090d12d12d11a22e28c555541255d00b4bc4b54d055464a1966aa966a19462068d8ad1562dc9789715553422c691761075549591b20a65455055464710691022ec4991e2722729d84c92f4b53f12d30a4ec191551c646c4d9a520e2b4518b71562eca698502a1a4251032749508106d4144689a16b2545d83d2525e8879232162ea5682296e17a9791b0814a45d53913d4142f44e86d0f42550d04a1022a8348823a820e46c8e8b715a2a85191a6155527a4644c83697a1449c90d0844649e83909a104d297528e53c348b90925349d8c18879231b4a793d2360e2d294d23a4645384baea25a4e8bb2542645b94712e42c8d95517653c4690329ab889697a2b24f43d21ab2842c388c314e2ac8c84097f14e4c8a316e9687d06d56440d1d21a4a45684d11a1049c9aa03552b2864c8da234348bd2ba2b45949d1de614234451c611a9e90d082a28af1550ab1862cc859aa2aa8183512f2b4275850d51146749910d53440836a3a272b289ca322ea14649a7a0af4f4b904527a5d4438b31ee2ac5f9390fa2642dcd50632b54503ea8a3dcae9851062fc838a31320d49e8452525941d5392f41f44085ea364a446c5b8714f440d7130a1721342aaba1454ac9d23217a578c086923217e9c83e97a30c6d41461)
(k 8 29 0x9918643c6aa5a1864a94629c4d88f22e18c1489d17aa1896830c9517218d4323e5b5070951fc4691d03891d1ce114b39751aa4ccca97d554a689d2b4778a6b522ca5e48f99d35242c3c94d46c474838d54645d450c8b9072545d50b2ca0928e88da9a20e9684a9323123683d4f44650507ba2a4b4a1a5211f4b4535191c612a8d8ad1572aa8a88ca56236d484ca5228a464ef0564b75144a9292462ec21d1b09528c13ea28b32ea28d4306140c1c68a9450c29c8ab0a28f25684d89c92a828949391d41143d12928a434ac8a31541364a8550f75154d04692a3e85946a92a8c81aa5f89ca321ce5b89f05f28c455031b44d8ad0f24c84549929a2b4468a320417e2cc7322a2dc6189b08a1f4a68bb1151549b9031de146718a19025141e84d0ea968e20389469690d0a34644e46d056064155150a323c188d50351aa4e83884f28a0643985d22a0d45183d062274990d512c5788d97a33c308a2b892f)))))
(br 92
(br 136
(br 54
(k 9 26 0x1551366d82aa7a2bc4b99923a41c3888701d4458289362341e88593e0aa1a9b6aa84790e2cc4b92f11f664810510938938ea43cdb30621c2caba25c978393324e840c1887510213d5507a25c555393321248e828c8115e42c24a7a0e4204711674bc4506180f54336c4b8409de1de438d686a0555533242c5bb2a1361462dc13623e3a80e40cdb3060c457aaa13eca81d4b393b574858af1022784383aaaa9e8288b24744b92f1e425e4f4858f610e5193b11e16721c958ea33d4917a2aa23c7790726e584a49410564f436c859460ea8187107a1cc4b8b3614468b712e42c1d94923a4a51f13d26c2993720e3bc5381130a13c978590db35c478b32641ec14e3d8939463a9371ce0f2338ef0db1064386d99e2766189e87523428c4696e10e28c718db2bc26cb30519031b63a93e25c16c16c8126423415016a5a216408731860e45e8b316e2bc4c88d08703c3383b06225c3507b1c4b2aea18626c5189924e10e13251885966146619de2064f84da4613a8f883091a4e42c7786b13727ce308d08738c1e87b0fe23caf89f1065b87191d13e4e4cf1270e347c38c9c93116c4789b10633c9791d0a335c819b609917a23cdb15e51c6b89f29225c9b8b310240d170db18635cbf91d2724dc4ba0e8a81c53d27627ab295f0ea704438af13d664c5)
(br 98
(k 5 17 0x4685109a024358a530a194968411460aa5e8190830ea1e84504a21c16471)
(br 78
(k 8 25 0x829651321b6048871d45e50517e6743d879155234b092f16d0745557d03ab229381ecbb5344554f06d86a05412aca2d65bcab9470994fc5952709939cb190f16d2b443c7b29a1e46552441ca51151c41491648d07a40c5696321e694ca92925a5541649914a1e5ad0712924b819c510ea22822840c498650f6a7a0a1263589712b5941ac8b16511e4182ed1520a0ca4984991f1c63a90e1264ac1d50727c4aca193120e4152303da0a41c568971e424c8394a11e1de4988b09f20c9689928c15c418b782ca0a41c978ea07a6d8288aa1941e449028a2a9684107423e27ce312b40c38c828bb1664b45919e15a978af8919b69883ca0e3bc3f056a0638c9492311f36ce70a322a22a6d85e4c8a3e828829de13e498818d61deaa8e20591c45689d9320d6738329161264d8a301d36c23c56893114bf01c42103611e8283a0e4128a507a103264598bb25e1ac3c82a8e21765685996e2c80508d5d)
(br 30
(k 6 31 0x414ba9023a8338e215c318c307f24c22852a7a1cc2f8830520c44b8168ca1025f8390b213e5e8490821ac438b315e0b21d4990712dcb28ad)
(br 34
(k 8 32 0x52a7a1e48286b0791d48104a1552958515e124de9392ca13432840845c9587e3c8828a213623c8b0b719c04f1ac9b13423cbf08d16c2351509f20c1361e48d1160949308d12426d650b725c8381363c92323e1c64f8d717e205051c44f5850ef16e18c8a89b0e2518bd86b595390862fcb093b27e51c4c54f03241c1aeb291b1c6a69850d74f40291f12e1643a9410560e47788d22a32840c4f49b17641c26abe2be20e57c2686510e26d3d11ed083ca5e0794f4719410924c4d097e1364084f5035542fc7795f24e33c5850716e26c6192f11e46c26b6e13d40c778a31ce33ca6b160e21594a0e259aba11a2ba5f95a07147c5983508220c8286b09a2dc568650c407b3bc31923574938db29a4c4859412c25b44189b22a2b4bd)
(br 36
(k 8 25 0x1c45b8c30ce1fc4390b1661344780d20a29227c1e4bf2baaa9171ec3889796e2cc438164a54142942c85523c084a489f25c8d020c458b225c478e72349904b84f10e4544c8f627c528fe468b70e614c2886b20a1c4150994b41c82c812079164bd15e079294a305297a168050bd6142f411623c578bd05a3c8a51061085e8870a218c5185ea7a16c5988320a19c11036c7b0d641c9688316621c5917a28c3388245445c3986722a16c968a3264388ea20a06b2ba3d87f10e1443891d294208390ea4546948a88d10e0e4678a526465)
(br 76
(k 0 0 0x0)
(br 42
(k 9 25 0xd617c1485320e33c2888d1de1fc1886707566428c288bb27a13c7135a25c0bf25c17c8d13328caf88b11e4087515d0ea03a518932663c8958d60421894a13e22c28c8f10214c338db0a320cbd02d90522e1044b87b0d62fc9f17a8a88285dada3bc8d12649c6d92b5241659903a1552349e87319e30c810a60478b63c88b2f41b6654398ef1d5632be11e0c86d85e11e0ae3d94a27a2045292b22a8588a8498831d41894653816c4b8bf20e5243d8db0a623c810a511e2628283b08241c1a8711e45e8830408ef23d750d619c1c5151552349b04d85e94a3c8618e242c2f4db332106468312aa454b708d0e20b217e8a9312aa176af89b29a20c22c1d5742344543a96d32235c878ef1ce6549595f18f45ca6aaaa481648d0e4ad02887920e4f55d00a0e41897d332524b68d71060b28a8468822ba4544dc084a3414419022824f5b514d6a415d1e49b8d721620c459796552d0829023bc4d9430d620c5309e842097085051c4164a09492b420648c6190b084a689f11a27a5f8d73522b42fc591065b4208db69465)
(k 9 32 0xb2a682503a4cc8e82caca0d44b97d27214a3bc1ec7525e0a2338529462042947f1360b741c3508120c204db57420e1eca506a1ac4989f26636c4b8af136704be91d2342684105914c2947111e5b44f45289f164294b70a619c5188f136ae99d09c8b2b693705a14627cc889a00759c411396b44ac4fb0a0a5164469371ac4f44790229e47c41ca52562dcd699d2da2bc859370d44f48faca1b66b86b881474272778db052a46839655344b8715d41d42949b0ae30cd68630418ea3d85296e0b4468410e2aa8574a50a51ce20c5780911a0b44090e1c42046509a5f4b68a329a6f422cbd35a0d49795a09b15a2dc518712945e8621462ea4d8671ce4744f95f28630c859bd17a18c26c8d19515e28c4d8c32860e68584f1763d810c7507527c5d4a30512349994709a128b395a042b28975241445e8aa9022b40d0618e323e4ad4916e5349e829ca48b24ac3895f29a2ec6d85b81235c194a313629a4084f49b14e14c8f5740d4aa86209a09a9e8938ca5e8bc95a4c505)))))))))
(br 152
(k 9 24 0x246818ea57c9389cace39c1d5531de0ea5254323256c45cd72162f429c8104f2cc48c464c31b65d8b989ca9e9d847cdb1ae40c9f0db0c5272388af0590db2ec610db114aa8aea7a11a3689c8db1c64f47389c87b57467139176b083686211a6b82887d2f440c6b9552042bc17a6d91e41835c8f1062bc9e86daaaa6a364ac20a1027b95539c2d873a9a5249c88295f4bc458d710347c578184a525e414bd07b94d25e0e4619055143883d2aa4542486229a4e45794938cad0bb10227c0bd585671362ca389572764785f11638c50d2b05d8a222c328e30da9c9552fc362b296d27a57457cd29152048d9654ad610612f422a38b3a0a29c852862524368575391392562890b252624790c510d2944903d96136c8308190b084738e30da1e41c4492724f8624b08bd2942868192f17e42c4ba2a52462a8e272454d700913620c3092d13a14a18c8589b1e4598e31de1026ba9a03893b2564e5d513a978bd41439c948bf15e24c6294720a4ecb090b29a27ca4aaa17a20c38850ca5266408312b4a30c50ea19d27227297aba272868a227c4354721615d1c486a821551c4455390ea1e4308da0e44544e5550ea4b46788d0f259486b1211a1e4aea7a1451b4310ab91504250c9eb5a164aea5212628c3c97a2ba0f2a283c8aa20c4e83caca554a0a9a13d5745e8f72b44bcab939414b7)
(br 24
(k 6 26 0x2281e848d4329471ac2514550a55345851b20a2cc3595501b42956150c839a10ca2a9052324bcb292728c14aba8f21468e80d12b264813224e4568b708216486849)
(br 160
(br 48
(k 9 26 0x9d1ecdb25e2bca28b33324f51b2ea434388810da27a3a849a9211e9c8c509c91e1d49591d2942bcbd08f22c1ae9792e11e4bc5287123a4acaa86d12e1c66291215d294779490e336c1ac4e4ef0925e84185b23c0392948701a08424891b1e42c4e8c347c0b68186d1c411ea191d2fe3bd8508313a578418a38ea0ea8e8451764e43283ea0a614e717531e42c388d71065f8528bd2ba2bc4e90d534096358890c62fc479391764342fc5d8e22866b92651814cbd12b2945949d09733a7193d15e1048c89b0390ea3683391205b2741d05e8b22249309593a1d4452dc1463e8c788e98a0b2cc8bb30a30ab094a33a4084edd140c1954907514a4d825652ac62242c88312e35c2297a0e25941c44133a1249d071aea35caf1030bb3dd3713d272a6a0e0409464bca4aea1063a89d03f4548283b28a146c288293d2dc6049799e1360a350c3294520a28645902224bd10514a128859495bc20e2f44b94a5f85189d2bcad)
(br 86
(k 6 20 0x1431d4590cab38890aa11a5f8750e24bd1520a0e2c285189d2bc07411071114674a50710f4574a488914a7382d91f66428cbd17508440945)
(k 9 29 0x19e20a8d9bd36a4541e89f2860dad68a51ce4b4c296528a104089071461f41a867166a188d12e2aa2cc4d9265945283d28a0d75848a8518ea8386ba0a1ae26c4f86194a1ac9584b45512e1e93b4bc23c2a9ce1664bc59082ba8af10d2dc27d391051241245189b17e6741c80d11a0ea2a9852ca2ba6287d28a24c4b86529a2944782122421a5b84a2ba4b4c28751075245b93a01ed071462dc9d14a5356103f47c274e71495d42953921a1642dcbd149075274448d727214a5e90d18a1648f065094408ae8a318a0ea5284935a414aa8b323639c1f4528095d417647902146124b721a2a85245e8815848c8251072343bca691910c0ea4787a2ba9685e96e1aeba8c511217a5291d272498ae83a86522a4e8a517a11e1e8b71ce11aba88921a0f64091d2724d83a89d22a2f4af09b0ca5146288113a5d46d14467412428c755541083a82a4b41c85908d194105851156441293d17a1f45294520a23ca68236cc9ad6040e9273225b49e92f072164c290504a2340a84917a2dd751454e58909d1ee5b46291921613a5b8828c30b742d1f12b0b6718b30b725e4b87d08f0c347ca507526c2aa3690514a3143e90b06d2dca30b721641c4510705514a554a28652ca0f4828b640831421a0e5eca394d43423c4b90705b4b4ef07b19e1464ac8394a1648a8b093e0b22ba4350718c224870a341460c4690525e3a89e9550b22341e8650ea414811072ba1f89589b115030518891062342ec418f614a1645d94508a2cc8f20a1d50303f10635c971363151b07d1151075948f93a4145144516625c2958510209d2ed1b0bf4ac47c77aaa0ea40c1d4ef14327471821a0e286b290b2c221a6297525a6144594612e5b86049d1021e93924c332b28275b13324dc438bf27a6746645909f1b4a3aaa6f4a294d20a5d44ec2aaccb0225cde80d2fa194c296528a0f4829020b2968479054bc1b53939c71)))
(br 134
(k 0 0 0x0)
(br 156
(k 7 27 0x369322948a9321cc358510bf1ec418d718627a5186d1de5e84ca3a5540ca5ea0a20ad688f0991d46847d0e21032f4ad05b024968d296d18a554968514a446854c9793b264d69570ea1344994932e1324fca490f25630d431de5b48c87125a4a42641d13e2b4468095742521444f8835748e90522a594579033322343687d11418441)
(br 176
(k 9 37 0x25a08a818da664c288f09aa29472562f45990f2324b49491d0388818ce83a2a0975148e8ca09f41c7b0db04f41c9908a61423a96897a06b28838996b42f4a52aa0c622a2688597a1b6aa93d08a1d41d45e92912e1c4a5115064a30a30fa21e239450662cc6b83d0a323c7ba164749198109e4643d8b309a23c519290e65748a98500a5d46d35a55420e4c8711d4228b611228a5e93d2ca8d89e92d2aa1ec8d919292a685e92b23233c2b94d13e2fd052040f42288d2761284115506d40c828a52744b4b710503a454aa94506d5941a9990b2a5a256aaa0628a8d91908a20aa482a97a0e22f54d09693a1084d23a2882049e91e4ac3dc3887b41c2ea2328290259462946236aa91d14a05427c3887a0811c4450730941c4890522dc4c84124c08ae88922bc5247784a4a313f48d2f0a34748b90f28a1b618a51a762baaa88e83bd1d12b42c87a5e28694a7a1022945e89a0da0ef3dcbd2dc25e4d89316e578858a39467184ed2f2062f5370751c4083275152ca4dc8e93d2062f4a288a1ae4ac3d8932e643c40d3715e186aa8a78bd4142051d14527a35d651031c41029e8a7aba4a43bcbd27635ca30d717a91a36132132818c319e2945b82053d24c36c5b12f48c8f14925e4ed1901c44d292a18a327a4643a91506d2861d49ba3a31458cbd1150da948389631f42ec3a91e14524c9e8c52928783695e1022f4d741c464a493d16e41c418bd5346106186191b08a8189599e2dc264af08129442c8d91529e5749194925233c7794d2f461189154204710af35cad)
(k 8 26 0xc320e21c45452485a92a494623c5255350c50d5d08716636d150a3264afaea0f4750438ea3691715522a8d88d0738a31848391f2941572943e8c21b5190614a401441c794b417a27c41ca5534b69172164f48a89ea361fc469192522fc550610a694a9e9291754542887d2324b436b0a2524644517529a0f49686d5941324ac83923624d89c130a714be97933a1544b43c8ad12e236b28990c2a696d292454650bd15a674bd94911a3bc8c8a6aea8284f44d8ef0fa25ae08968baaaa194b6915252a1899a0a20a5f8a6b322a8d49322b471))))))))
(br 152
(k 0 0 0x0)
(br 68
(br 144
(br 98
(k 7 19 0x7127c6b91b11e2948e852842504cb05193e1d46b9230c243c41a861960c52f0ba94a164b08611064748da061460e25b8f214640cbf09f19e1845585907a20c4b8d710e2d85187903a8aa5b87b11e13c818a523a27c3e88d24c2ac584a513e5e84693611e26c4985b11d32c2f87d0b227c2dc4909f14681824cab35c5d17504b44940ca30e63bc38cb70210641890f236184af)
(k 9 28 0x518790792b465842cad4fc274b71ce24c950a192a4fc3c8621969683d09a23c2fc12ea28a720618c4784d17e2be4e8af30a568d205b1243901a450d2707a4b49d4fc399290c6134ba82a08408f1a45517414e27c2f8871ae134b88819461c640caf02123c4baea0640213bc8585510e0449384d082ba8f24a4348ea1f42b42b48ba365fc8fa8a7148788328e39c6d8931362bc2e87550c5156104a54519e5684611f2b52f02ea8a478a30af0842547100b10e1a48fb3a1f48699523453429c5b8732562bc3f88319627c308248c30790c61fc309ae33c5b8f72e21a41e95a26d7508f4b446c0521e514bd0654512545842114e0c4409a511a17423c710ea32809a458db07332c492362fae285689e32c4f8e7126ae93323a714a30ad1fca286915e11e15a4585694646c28ccb0c31fc868af0ad15e2dc958b22c28e8c20552b4a28622c26152d0612fe58c574752564b42b45bac208b1851b0ad55c42ccb10f51c3f8af1614740849f60443c4b45528ad88574be87d23a3995921a5e4c28d2b023c832c0a8cf21e3bcad26636c2d87513e1a4498e725a38842cad18636c3883893e434196c2a9a2ac3a856a3a51c32c4913d4b56f15d09ea9a558af21a6c44f8a1a3a4b50302b4cb5744f46589ea864acd88af266d28aea1a4752704fa9a20613e5b89584093e658ab95613e1e851a8e1969e961081a3a1e51b0a35344782389d88712b1cc6b11e11e9384793e29c7512427a618e21961845f8308a18422acb083129a32c3887528c3f88f8bd1964586585f9561e8be9a145c28caf0a31e43dc8185917a0543a83d5c466c8596123645c938a717e17e778aa2322bc8191b216618658d256aea1471562dc9b83a8b66c45f9631242c85b9165143f8538a693e3c8712565c42bd610490f42f4518e618595038b0a0c2b0903274a5))
(br 160
(br 48
(k 9 25 0x832f46a87116c7b8418da196ba8550d540c3192909539c499450d72f41c53d2ac47835cc512a5183549755435c5e89d2bc156628cb1ae1f4a192f29a23c4989d15e1e86b8bd16e3551509d04d96e42cc50e097a8a88b1861543888a94616e6a88f1263386288f9ae19c9790b0c621c738690ab24c4b87b11e26c5e97e08d0e20f46282113a558af22a23c9e945194354518ab47418a2dc858ef049a721e8631644782d0152343f8a32c20ca144254498af234618c528a0ca108778fa0b41e8690ba8c55845f8cb25227223e48c85b22a29652f45848c8632520b53d08f10e39c4acbd204670950ca2f43ea9a2564743588f18a6a4d693d2aa1a4b083d12a2a81f8e22743541088f29a27438a1a5281cc30c3f04198640c8d1ae2ac5f92a23c1e82105189517e2ad752fa6b4c89190e24f4a69810aa528528ba9561692904694a32c5589d1ce454c094908e35c9e8b718c2dd8519e206254255073541561f8b207f0ce1cc5f8d71060757512e034de85faba0f4bd069514ad)
(br 87
(k 7 38 0x2b493887554618cb25e4646b8db1ee46c7793f2be7547393d23a2ac953325c4c289caca064868b68c52f42545e89b14632c0c96540c02c5e97123a4349f903032595bd0c50f40da30c739031052d0412742754d0414540732b43f8922ac3d9071962dc4d8392321f40688d3a25349493f2ca0f4594c522a1888f11929432821)
(br 94
(k 6 27 0x1ee32ca51245f8312daba85d06595a41c951ae1ec6d96522a1160d64a95624c4b88308b27c4d85596e13e0a8650a251462939)
(br 54
(k 6 19 0x826285f13f32cab06598a4f88398618a4b851a0610b21c5b0b71a449c104c50d242c310c624e7387d0cb0410412ac6191b14641cd50d24a4318cf26c27c2ac4d87b90e154b088213e5b8590721a49d09f23c10881)
(br 82
(k 8 32 0xad206144658931c4348050720442b5911811cc21a02740cc30d2288931965a41583919cac80d27a27a32aba05507f27c328930a23886908d0a2338439564a827c955c409233a5a0a30925689f21a18824a3a2ba1087d001a2344ec3197e21d7528c0347f1754b419c7b06715449cdb1243485d49f0ce618650671f401595a014490fa1442b50725e584348cb09e08575069575ad067186e480fe338929e88f956408b88aeb22a282dc2b251986248d528a0843e8320491ac6585f13623c3481d06211c30c6721a0365b87d18a3a815a248c324e0c4349021e8124569024344986912a4e48b038902534ac90d274092354558cb1ce2b4810d25149c8310d527459)
(k 9 33 0x2542f88d0b610e7393d0c627c5187525eba9d522a5145f8151ae16c96830c2d41c2549311e2dc551031862e84f8d761432812a22cad5d44189332239cac8f716e23c6d8bf0ca1746797118a6a843820cc30c3254458d506b1aa398818839462fc278819c60e350c678b7116398aa0d61649e87532cad1ae1ae558518398718b641c9e8ab25e46cad0ab42c10e30c3d8832b4b88cf1568188d99605f89219cad25e5c4a390b1167386aa528f92d28a1161ccc50c524c4112d156181254ce8592922345506409e6294d22a39d0d09f1a433c1cc1ccad354738cb05a13e2f833816c7528c2a80d3aa6748701ac3d8db254618923f88b11e0e65585192e594968191261a4a28652040d25685d0ca2048687a1f421a6a93608730226c6b9d5354b292d29a6a427c5182b47b1560d70b43493b1c5270ad25c4186725435405a1a48725230c9795a2ad150249aa4683f87222ab883d00d65690e4a87b11f35c2b4e73920e411c691364a4318348d713620c7119e0aa5585f92e2341e9020e23544696e322355450fa0d7354358cb0fa1a44a84089223c5b89707a53459071206868652745d4054439151166f497821c95332534af8630622dc778cf0c35ac6b88f5d4574cb1aa568b295639c3e83d25a19486a721464f47789b28a2ac3287109d2341e842186186558d711614659cac92f17e1f4478870fe5d5270a34e48e86a8b212a5b87518a18a278628620ce1e8730d224c51))))))
(br 176
(k 9 29 0xe25f86b9561028a93a1d40a26b98a25a1ae6286213a5b8254551023482494e13407517e3548114e1ec478b70a232c7328e1024f88b0fe19617e4085b19c1cc690954e44e94a0aa454254d514ea483e90f27617c468a703a144398870d21044189516e314528d70ea1245593207306b21c6787f1863bc4688b2042a8a18d2104a288a90327412407c7135c4795a14a26c6b84d0a530d0d08794a27c2893906d0e66289716e13c4c91514e498af05a5752da8580d0fe48cb28ba92a1a43e9151154a41175d53d0c44d91929a132968cf28a20c3297a01245b2943385d0d224c3f90317a25c8128a0543298515e5c4a48b70824542aa4093a3143683121a1e95523a3bca69292320b6a29150aa4082fca32540f5651362064e8b70ad12a294690ae96e2fccb0ad524558454ad2bc4987b8ab1de5e825452a1e628878fa083a760f46a88f0c6178e309a24c818878d22ac5ea1a11609b2562dcdb2f44688f1390a2314cb2920a5254af0bd24c23cc315d38c3150309302f2bca30cb186568a689495a2a817a9c9452e24342a94d28e17c5794a328568af1021f45188f21a195150b718622a5f84795a6a85183f16e0ca5788b14a22a4083e9964e85b8af0ca24d0f19c28c4e8b71b40be5b8cf21e11c7790722a30ca49031aa14632caf06192a5685190215e868578ad0f732cab0d51344985b83dac65346d97a0d64f44f4c523230c8e828a1a134408559aa3290615646c9586310e2046a92913223a27e1087b2aa23ca187f0c61a44092925e274cb1de42c2bc4c97a43c3bcad0691022a85e9862162bc9335c61)
(k 9 31 0x922348c87d0aa2ba0c340d750e213c4c8cb10e0922864ec4393d1de45ca3aea1c44c89e8c21fcbf23623a3a94a2864646788d13642d492522924f54d09525a14a6193a0bf3551517523a254ab08388f13d464969b110e4a44e94a27aa69ad0a532c3a9150aa1c43d01f51d2fcaa91b0ea36c778872561ac4692927a2ac618da25a2e826c3e97e30c1fc8c94a206a68ef11a1740732dcc503293e01a29a86945154718cb19e10d1e4b70312342546110252832cc512e534618529aa108519ae2728d8751060ba4c9151c43145188214a1e81e8a30b71843544f97e1025288f94e0c24c93a11f0be40c4589f27630c438950a28c227ccb1460da9c84ea9a3883887a1648e87516e23a52956b892327654c8196d28e53c184818cf15699839d550c41eaea1d4779ad27e6f4b495d0c30c61323d91b1062acab96d11a4ac8e85d05f90e17e1cea188d19e41c8e94a156b783a9ae24a7a087254348e72320c4d683d1aa8a88aa5228a14aaa9151451c4ae85d0d72545544a91923a5f92927221d7114d27412a2861848d29a21c48c7f19612a3481680a20626863216c08ba8ea12a9e8ef24e5141ea9209a2c81893964451479095104ad15e123256ba85d51b22e0144a9692ba43d3d33a2928c9710ad156b68ae83212b2be06487b0248db1046c495d43108ca7ab280d07a4b49392909545454d450ca5e92f))))
(br 136
(br 78
(k 7 18 0x6ab88832b28aaaa1472bc828538b23286920a24c5197e20c3290e20c4587925e414ad01b25e17c349de2ac59a921551652d0969472bc538da03a0c282a5206529c4548295e1e4418a20b25285945294d574710870b241481)
(br 54
(k 3 3 0xef0d70d4b721619459)
(k 9 41 0x5b42dd3d21625c9391d29a0f40f48720a0a71741a8970351d432cab27ea48630112f43281e85923e2f46b89f14e5949495524e20c9c83920a2dc255495743f87911a248ad012a5689f29208aba29c578b7252474b288f9752944685d6440e662b520628acaaa21c318791249396520a6b41eaea614be9693225c4b094925226c4191d15a1940e65243a88d1950d4b48871e40e9712b24e4949750b2064828ab2ca2ccb083d574410c50240b20f4a50ba1e42f89f1ae20c4d81c95a19481012a8f94730a46ce49692164dc298350b26d4be981554a79610412c2664a4a7a594525052b20b28e94d07aba8555490a22dc558b334a164b089315e18c3487b034b88811392f44d86bb222b4310ad14a414250650a50e64a97506a35c4685d11e4147103bca50d21ec8596720a12a9a25c939951395944156d2fa5a41de52ae227a6b85281a0bf2549b89724e4e5550321442482d0ba17e40b4a0e40e88d05f855877b4a2fc338631369e84f12e49ca68388fe0a25187908f0242b4812942541d13d4141c96d11aae89e88594d694de91f2725e81a4ad1ce234be84aaaa0742e83d2725944106787b13636c4f4ef1ce42c408aaac210414a9e8250e2328d76948f88d6a45c4478c09392fa9e832aca5a40112553d554c50a52d25c4568812c2614aaa3a332136ae8ab10e2bc8e8a311a59462a922aa12a5ccaea724dc40d2b2d25c433824c5903a1e45587b11a1d85294633285845ca55844089c97a3228282e8672062acaa875524314db062a0616e718ab20c3bc71a9a322738559ae475750414e3574a19850718b2aa8cf12f41c348e71b635c5185d11a0745ea523082945543a81d44ed031b64bc288e617d610ce628920641285e87a2aaae93924e51cb88088ef644408714b42044791f2ea20ca190b1562cc2ccbf25e21c6d8b709204425ea187531e20c2f9752b22fc6d887166b0840b821a45847106228d15)))
(br 147
(k 0 0 0x0)
(br 98
(k 8 34 0xb76742ca4a97513b13b2544ad4915628c4ac4394a5942369c9491065e852a1a40d611ae0732945909c93d45c4ad0b1c63bc838d75741a50f0bd4cc2f46b90b20e6ac4b98546c32d9d12b435612ae47c17ab0a065d42c9652d2b58a4852aba8c81163485d30a5c5611235248c8bd14a1643d0f22c209ea3643c919655849523e5255523a30814a17e9d90f0d2b08b30bd4bc2f4b71842bab081d17a564be9292aa9c8d50a51643ea8a6c409ca763489b1ae2724f4cb0f247c6123a464d89a117a164289291041392167148c97d37a4ccc28ae8bd524d29651392325243d5846115d0e2524d289f40c4e45e93d23227c1e95909412b5245e8c22891f23a4a58110d24c2ea9c9450c4146188294311cd2d)
(br 176
(k 9 29 0x1665f90f10321c978db3543a81ea0a2fe4a94d1c63bc8d8b8a324342752914613e274a38830ea8a8a527a1262fc3183f2be16c6b5430a20745744996628c7b94322a3e90320a4a4968da4f42e81e8a31c616c9e85d0724148712b14e5e89502fa0a254490a717a3f88c8bd11636c8785f20e38c419550a32cc730733bc29c5f8670c61fc0e83397a0d4328711de5288c8bf06a1944a9451de4a48a87323a4f43f9072ac5d45e8e32de24c5986aa0643c559364087b8a321a2fc4115e018c730be4644e8bf2862486b92a5148a82490e354528bd1361c43290256939023c41a926b88f0d20fc9b1162ac204b3025674aa8204230d4455710f70d2ae86b8ca2fc4a95a28c4383289523a1a44e94506a5284a86589b2b4209152062ac4e89d86a12a0a86910e2d84dce31ae6942d91921e3dc50c9d29a4a49e91b20e554528ef2bc454328711b44542959d434294558a49664740ec8e90b06a4a86910249843ca512a1cca390327221c3386923a20c43c8e95e35c82aca15e143234b30e21fcaf8a291d42c4e56520e2ac254ad1436041fca691520e2748e86d1ae8c9aa17e4e48194525218c216434a1ace0ca5793610665812d0b0f65687b8ef10621c4990b11636cd72f4611292aa4149b91929a4f42e8a310e4e43984f12a14320c45422c4d92a27647945156569050da27412a568932cc6108f1161fc5594512e0f43987d03a434a525a0c4b7)
(k 9 41 0x2e24740bf1c5711b4a68952ccac81d34217ea486321a5b4af8f70cf464538db06ba32249aa14a838390659aa3f85f91a3bc1ae3690d12a1cc3f87514e1eea490728e20c8782529a19c9b1072f41845984a8e26451b012c811aa564a6905464c88831ae1d4a48f20b31853925e05e83543512c0286705a1749493d1b4779a912a554389021190e24090f3424e45110641429c490ea17c6b8a50b897a4143a9551aa14a599a10be4346b8c2094c888d28c4b41aa5392f236534719370c64f4839431061941b49b1493bc1b5a10be21c5c4b30e24093923264452b620712864093e17e14e2cc7d1813dc2fc3f8ef232528a2ab2094204790ca166828a4832a86464a30975342051b0ef41c17e5c4810bf5651509f21c978692744b4a682563987d12936c7121a4743551929a1745183894a1028d8ef27227239c955c424907292558af0790a543c3985d11a12c4189f07a24c438752dc12c36824c3887f3548122a0f44f88d02a1644642c8ef23a35c4691b28a6445b90729a4e4a493d2ac4186a8a206d524a7171292d08251491d42e8125493221649791b2724545b92a2bc828bd0c42cc188cb1041ce0c24a96f37a382b89170495548d91d2521815d48d8ab0ce2f51910e2fc232185753aa1d4d890330a6748e9292aa528652045d5a51490340c24083207912a4086208ca3e43c8db026f4d291d2526a8250a517a174538e3514256a480d252515a1081274515910954e44cc4d9a50ca4fc9593d2521c465a0a25c1ee2ac10b5258113a45d032048d8cb2aa2f4a29393422fc9486915e6a482a2a02f8c25559d15e2f40a88d0621743a88712a2c84a8cf0ae8c22748a9292aa514819022bc348590920880e619c4cca517ec092928a2928a8712045245913e0d7524d515e054348313221e84a8824bcad))))))))))))
(br 123
(br 93
(br 72
(br 134
(k 7 22 0x9da769785f17a4c41ecaf11e1b64bcb986549c41cab29a2868789b09346436ca70479968b8659ce28649c9b86322e56c578e71922f49f18521e4644997312e39c5981c95e45c8e8479061565393754c28e5e93b2e220c4d88392629c658ab22e9589586da5e6b865a26196748838d714e43c9d91d2de25e4d8c5272262578cb0a8a3a7384ed5113623cb29310b939c65a4e0f659465a2e6f4256a8897a6226c3a9172e2584ac939454d5)
(k 9 28 0x3f1061c41ae2cc5b1cc5684f9ce1de4986a8f615a558628d53244dccb0ad4542742cc33c8312e29c3a94617c4689b0fa14c2e828c553244bc74a2a28a554528f61b68281d4a32e40ea978e90ca32c8391e0e111a678872be568958db2164dc939232ca6b88182985f36c3288f07514e5c87908b26c7251701d17426c9f09b2b41f48d354811421aa1c8812743e84d0b99aa2a9050d52941e48d0d52da9c85292711a388828a54646293d0c505309d15e2aca68a70fca1915354879a11d24ed0719923c749790e245c8ca62564b693d22a41c9c8cb2820e2599056b420427cd519e1f48288f15618a8b8f6174204ad1c154418a204a29aa464a88a89d22826587496641432d1711e17456b0a22a41ca10e91172b4e10a51561025688d0a619e29c9687112d42cd50ad35c3d85798a18a4f8b59b623d711171d242c899071b61745093b286778b213e23c3d92322e1928183d94618412323cc954c45c45ccb102b78af0712942cc23ca31364ec57917534154204cb3a429c6509f2744b4519032ac48c8b9ce35c1ec8384f9462aca697327621c4085194a39c579b608732cad0a39611270fc9895f22e2052d04a2566588995e26e7384b49c8cb49c3e8e92f25846291740c23c20cdb13e22caf8250f21cc8b90f27453c29d17051a9e9396312e2b487a1612d5848392f0fa4e51d103102584399312e213c4581f13145c9b127544d52540a651816c2cd235845089b2260214654f12e4f440d1709f43c938b092f27e9b82e9395bc2554d09b09627d4523c0c52b05198a6584dc8f2461463986dade534528611964ad9d026c8f5846d8e719e35c148b32322944390220e15323c399460845453727228414297a0a11ea283493612e104cb1070ae1e4c5034206838839de1646b9172560ba5090b2ac0d2af8810aa54c9589b1de62c4784099e12a579072b4bd))
(br 135
(br 116
(k 8 31 0x1ae4389799e254cd9832ee54ca793d2721c4aa8d526e3bc6287b12f2dcb89592be13a594458812aa1545996b2b629aa1959113384a49913023bc5c8c54b4a38484630732dc2f8908813544786115a08f2dc9d17216e388ef01ecef24cc18c514e28cbf08b33d3b0b0a5a4dc5989b2aa5b4b28e12b24f4a4831a5e4349c95e12a2f4e705ba763bc4e8a88e235c4d8529c239caa9420ad1362745accf5145c89594a292aa89f09d93a2b4bf3422c24a85f8a8a566a82f5432a28384f8b93152315927253496a3214a35c4b8871362dcb289f1662545946118a3551d12b149514aa88f33a17ab293b1492ca4ec5395f2fe27c4aa5e4dc8e9610e211e594bf1210e21f4b898a1de5c8a49450c24ecaa9591c24744f8b928429250c5993735c9f890a764e8306a195f27e4bc8e95529e4dc478a74ecd518512b5946287113a8c8398811aa2e44e91d39d0b)
(k 9 36 0xa10eaa88868b90ea30856a0a359550fa134128b325a22c2c85694250c5387b29414a5087a33a2b43107219eac8690a20a51e54d0519b62cc8690511a27c968aa1b627c579aa1461946a85094acc8674a15242fc2e4a314a17e5696510b3543d85d0e2408518ad4844bc6796e12d144c512a06925225c4d87d4146288b20e25452835102434bd16115a0e248c2dd6127a4dc4ecef2a62cc898bd20a0e65690b0ad50c674c50ad18a5194207111317a5288741c4792120a28c284ad0a52524858112f39c578756241854d13b3542a89214a1b6838d50f227c9694915a9c812f2849335c3bc43a0e39c5289f0a333c8c8b717e3549d2e20a329c1ac3888b0ae39c4ac9f1022e44387b15e17c2553d0858a647853a32a193717e12a5985b95344c13f27a4dd132554d05998a9c89793948c4ac9f8ef07e2744b8a710e2e42686930a2766289e9422bc5e86141c25a4ec8e9392da41ca8b8242c628612ca25641c8990d18a27d610951c45c84d15e39cd53241069593b15e25c438cf14a274978c918a0c21e43e8c52ca5e84093e0a327ca296e17aa6827d3723c4bcb0a46256464b08c914a3149c9290d22f4509161372946295544c2525b92b36ce1))
(br 144
(br 116
(br 98
(k 5 18 0x3d94a4749e92d11e4dc2686528a21c2e8a28fa14a388ab07a504b089f)
(br 112
(k 4 9 0x246a293b1ae2fc579031952f42e87d)
(k 9 39 0x2fd3b5744a96129a528af2066746b9490c24b418c388084790351c41c4492740842508214426c650792dcb09511812942e24a8620e2308ae8575732a23c861434102ae9952a2624da99d3225c4b092b42c20c5749b0ca5449b90d14ebe827430aba49c5b8c0b6a5c4208510624343287a0f28e9aa1342e80e4c69023e8ce9372462a65288f2fa2ac1735c53b27e4bd0d3424c4b093d2da0b29687d09a1748e83d6943542e8812da4745589313a5684645b8ab5742e83c8ca23c6b84115e0945684525a26c1e87d2f4092529421421492b41145093a408bd0bd194ca8318921428e8328e20bf1243c94319e5444d8bd2942f44eae209f1e450861092354b70811442dc4d8bd5054514501d07a2fc5922c3d08e1f49d88f0e624c5b87b3542fc6b0b30545793a01a3c852b2a1041885f8cf09b97e5283d15e684408ae9aa328248a2102438458c20b40f44d09b0fa35c4384f10614a5b8ef13e1c45788f0f22285d0a49aa26c2fd0315e4645b95a13a0f63887909a1743e8b30bf1944f8830941164644d94a23c1963c8ca5e84ea822f2504a794947412e17a0e9891262dca53aa6f40683d29a5048c8250e29e84f87d15ab684f97f09b33c6b88f2a62dc8e8831662bc5393d2329682946511e074e284534227c498b705a15a0e6c686855d2044787d1242887104a6243543193a29a42ccb0ad1842c91d2da504950d507d294c082517a1aa18832a7a0fa2283c8d094d32a4fcc0931354952da1aab084aa5a0f5a50249952944789d14509d204452846907110205a2746348182d316084289892e239c498e214d604790ef11657d3f0b20f4a508b184b693d0a55145151d08123a514ad0a289b256474a092324e3bc49902a485d145049294188fa05a57438b3a13a57813622902184a114129a174c591d2926549e8154b428a3c941342128b084d92b0958e2a0830a466a8d70d52ac1296d1421029691d25585)))
(k 9 28 0x51429c22c938ef0b63e88f25e1242042b95f1a49d16121c17e4588d1de2ac5985d34a1f4250621aa1f43588f0f65b44094f14e3c93d654468ef26e4ac979712a22e6a681a4d55848e86aa1a1aad287d2da4f450c87254578a297a6a411ac695d27a4b4128793146744a93d13d5358501e54325e2dc731021021743c9aa5342586a8c2518c49950c28c8658196028921cc2089529a4e84e96e081274450320658424e832c9d1246114d094268750622563c84a86a12a5185e8ba315050ef052a161ec2bc9399212e498b099e0f6628679ce658498d70fa33ca312b0c24749514320a1267785ea2618c50d2714345c8687393e0e24a8ad2dc4c49b83bc691b6478658530ad414810a55644dcc50c5131414c90ef4a42dd1d0e714a25426d3729e8689b8b74b435c4ed0b26e56c3bc9ba8612a3189b29e29c9690d0ea234389592742745988d14e1d44a89f16e36c8e95914a13aca87934a15a388c526e53d2b4bca10c48319aa4e8ad0ad3bc9391903e942354b71450842b45d045094114150a16944ad950648cf5158509a2f41163bc3eabe5cc9789b0f64b49b8ab2941846a86b1361445e88f0ba1a893a9a1aa23c75061314328989194142b4710f40d25348b8ab11642cad13e44cc0897a0625e9d897b3a1e49687d16e29a6d82ad192945148d1912925f8678ba20a6483c97a314e1))
(br 81
(br 60
(k 7 22 0x1891961dea69390fa2946a92636c9785f19e2dc3d8650db2950d0d53144e88d15a1726484e8a510e36c6a88d08f2049f0ae93e0ef294289b61d4144d5131274ac8c511a2b5910411424a8204d510e33c4f8a70f61023286a98a2742e8392b22b44689552454d710314a11cc24939096154528872f417e27c9d11e3024c46b9722b46289892a2f44ad0d0b910427c4a8e219e509d22a62946d852a523525347497a2342e8a994217a3a905192314e1)
(k 9 36 0x25674849114249028a94d0e644c9e93b10d5946047094a14aa88568620faa0850a620ea2684ece91c42e86533c4689502f8954ac8995f09d1067788f15621c869ae103584868630f63bc3285d2522344a97e3146a8868cf11e134258b310d39c4982494249c9685f206166709920874544e8e108a2b4254568ea1c4628d50ca3a4410bf12a0cf1c27487d25a5288699224c6293e0b32944a9030be1945b8c51ae26c2e9491de1f42749d8c9384468a20711f48a84b0ca21c2342848122a5344914a354db09d9923853909f0fa5243186d84393e4e8a09de1925982ba3894aa88ae862166508ad1025c85c8650411d4288e111a3246a84a0ab2fc678870be24c40d3b103074a624996108139c32228aa21d2aa83ea7211e35c738bf1c4012a48e94b45542527a1021aa8a9612525b44347d27a504aab5a15f2fc1949f0be0ea478ef0a51aa4989daaa11d5d1151061d4858d71aa16972102b884110d08e1f42b8a716e17c478870ca1046a8b90a24e833c811ec23c40a0a0b9274c90812342065c98a2b417e9595311e3bc6d9492062b42887d1ae294950810ea5f44792918a354204a532c14e8193d09a2fc9d8db06252447841272174628ad11a708aa0a710e59433d1520a4082a8a226c3e8410b08fa254ae93d11e508528ca4e41289f2f458481850d0536c2e93921a2725285f8e22cc2e452a5a17e738cb1053244684095a20a508708b31921425c98a18a4bc6497a0bf2e4319aa0812166a85f1de384628bd15a7482a89d25461))
(br 162
(br 45
(k 8 26 0xa088f594a48839de20441c610612cc1c5311921745b85b8933842c2a7879382644a489f1365e907206c482525a17447881a2e4dc4bd0b0bd44c4e91518a1c49d92320a6c4a13060821c4650970a12f45b88d070a5e6b8a50e24744193917e41c3bcb929a5680cf53ca14f43086316e26c438550cf2743284b32c36c50c52a0614c8589b16e3148b88193a744958ad3542b45b9ce20e166958a8a46316b894105c8928e8509493842843bc812062dc4395a19e54cbd1491c241c8e84097a1c43e9410b943423ca102a10e1a93904a354611492469882851d4b451c9d94f26e50c918cb1aa54c9890b44c43459859b0639c5c84b4bf40c6a8871422dc830bd314e9)
(k 9 26 0x274828550a12949483929a504284610ca1743a48a8650c61541c9315241a4412723140ef624a10ca42c6296707d50494972206504d507923459c658e92b41842849d0f21f4c91a10a515a31432ac24c4968390d2174a49b11aa0c25c85285d196a093929a0c2294e96642941c49d0f23a4510a1065142388748f26842e8658ef1d25691518a53464b0a08193a434958ef166154268c511e1743294915a7488d5c416e4e88d0612b4e1042ce91922166593a1965b8989aa0cb274790ba1342166593b19e36c40d070c24146a8793422dca50812b42e49891a1723a4e718529243464aa20bf29a2ac458612b46485f9d24e42c87914a2dce113114a3a4234693141de2e92327a2b48588d2b250c2dcdb0ab1512162dc8699614e31855a0e27c3088b11a2566d94a16e50d050db11e7082dccb14e41c730cb1c241c5b89f20a1043c94311a2b4398b94541f42e9053241cc4688f15641c3d8db35c384a798a508921923842a6858cf14e26c4991716e12ec389f286958ab05ba56868b091e13e4bc869434dc2945688111e3252309710212ca098912621c4d8730aa3851511307948d070b72e66449783088b2b43e88713d2042b5512e2504d88c94a4142b08e90f2968d48709d2a6850c7d4e4bd))
(k 9 31 0x5a2e44988720a254509362cc4f8871262543483d15c328ab06123c0c25095a1421882e88211ea68392b21072e4810ad1965ac8395931229c4388d06a8a82dc5844aa0e0f45c8af159362528c520a11e6584152925e4fc47b124f4599422ba4a45c8bd1841424195a534438920e2288818811de29c6b8bf15624c4689f1b61725548f0b7314a48979432b4a6a6213136c4f8ad061204b09aa0af1364fca11262ac7785099e15a598679025345f8a510e27c254438b313e478d527435427623c814c4568aa5c43545288d13aa086788d1aa39c1eca72864bc4988710727c3548391e2c229d0d06125e3547110510d49d4d07d2ac2742aca792a778534ef21a60c4383109639c658cf08713c4f96e20e2843497a25e598868bd05d4b46a95e648294ad11a1743247525e5242a8408a493a5042b8db13e234a9a0a2ac479650b733a2fc598ab13624c408c923a20cca88d454629c219e1065995321a42c9d84f8a540c454ef0871025c84d0b293a40c7d09f21a18cd509d2dc27d5104093a5085d0871de568bd0b917a3084798a14a0e24e8811420f25e81687d15ea88478af2ac1848725420e528254bd23c2f49f14212a8a8a18fa2e4554408951aa29486919072564a08e1274292348b929c21c1512b1662dc778e720c3544113b2bc8e84798a2481a42387b1de23c9d2aa10252879136314568a70a52545b8a49412f42944a87d1aaa8887154e9))))))
(br 87
(br 109
(k 8 32 0x5e9224145589f2f221c2494105e8a716c2394625e3483aa9a08f2f479029a48a325e8ab2f221c464b327a2884511517a3295511a0c208f2452f25425e1d48f14649c3e87914e11c3294a1321224a88714e2e82cc6b84514e47c87a5e272828652823d84649138453c5191f0ba2343d88720a2544c8612242952118117a434244a533c504254a39c2184468990be5544f91d2dc23c9d05f4a6a9e614a185b08a21c3a9721441847914e604bc9912922744a9710ca5849089735429e584a69aa0624684916e4f48286513a5245987919e5c4908950f61a452a6222a16e1122a25c8ea132384590d235c4e4912f42f5411394c44e9213bc21a9794222a2948f93d2321249c84896f22a47c868d708e26c8f0ae1ae3289c8e62ac9484891248443449d2922e4bca1103252484aa848a1a8e82553114a47c3c8b7354cb)
(br 129
(k 9 30 0x3fa6e659270f6504c90b94743a88f0b9059264d50cb20c7482864997eaa8648d513145c9e92222422e2ac8293d0ae658992465fc3589323a2249517d2a61966a90d2e24844494a0a348c164ab22e4149091d2345685c85f921354828751220c6484c90f621c529161173545598a15a5e8978bf2cca389f107172194a692f1324f45286b0a39aa1ec7f141224544cb2c22b45e93116620e2244898a0ab2444e88d27a20e5c8c613a25a898d5106af859a426783688b9062644389d1161564a89109927c41c8d15a50c59937172554478e92842fc5089911a2f44f94725e484599361392fc4c8bd23a27c2e4ad13a1a415a9b89697217a898e913a29c910bf2244345f91a17a9089b88b1514e43d92f15a6486489f172988244bd2a23249089d2da3a4b31432842cc3f99e738a091527a664a79492e2484e104fa4e4749988317218a34a5594621c9891f29a08349ce91322264989d04ca4e44c4f93123e4746299226e324ad10745428e7489d4845982ad3b2fcef)
(k 9 33 0x64a622f48f89109b11a434a58529051422445c83986d0fa21c969292642b5171754f48691533c56c8f11712628c4e8b923a504529de26e2b4b794b142264c2867a0a1944e8a522a3d85ac950f62728283db024a44e55522a6b81fccf09b2f4e903d97a35c5c8e913a359752a60f44893732645c9c86b13623c324e71d44e87395341439ca512a4342f4e92de455430cf22c454529170fa27448c991d25f8868a50d626c3e96f12e52c4a89126e22e778871726296641c1226b9212ac28d3b1173545b85c5291434f4b7894a4241c9784c8910fe12c3d92f19241cd51434dc1929096628c26459a6652445ccf08fa2e2454b0912aa26c938a12762dc5188919221c6b93a08945c48956132143554a10ab2441a84b11622e9888b9190fe12c4ccab0632644e9920da2aa50d270965fc978a51ec45cd59660c65184593333d0d32c165434678d50d54844cc418ad29a1cc7b10e4145252f1466586592111a2743290522a4cc44a5221a9b8b917a1cea989893e384498ef1e4294bd15a5b8830ca1566787914224439cb313a2344d86d0a54b416e64a86114b68d70e70da2cc3c89113a2b4950b72e428c9e8b312150cc51515942dcb0a0e13e324d51432fc324cb0c55542e2658b716533c628bd0ad0cb2dcc90b728450c5e85b9d2a384d88b19625a489aa1554c4a38a1242196568bd49d1706b18a2626a8355312e4a8862942142658738988f64885347362458547091262938938d54845844854d1722442454b5d42e432c7b142b78ba891264534970d514a1aa308cb1222e4509173a50d0b9262224b08ad13a2442d89b17e2826b84c99e254748b320e32d150c912d41c324a38692f43c89114750cb884aa1e156329550c911a4989d1662862f4d70d72642ea6495a1323a45993125a2dc5089d2942b441ca3166274988e91428a8648a31432b4bf0b715627c9b3bd13)))
(br 81
(br 129
(k 9 30 0x2f44e462a0e4792d26253c9e92110649caf89092e47c18a8fae20c547cd536c1726d94e1aa8e8838e104b4742ce9c889142474671aa24e485430d618a419711d24c450c6aa3e1728989d1fc49c6293d20e5347493113a44d5525611d2ac6a8a508923ca189b11d3144750b10d4bc1fc8313a554539960739565e8e111a1ec4988f9aa5683142544491e32c5085d36c4c88711a1ec498632562745f15f12e41ca991321a2e48f8a71c264861d0b22647c6292313a2e4b301c4b920a21c708ab36c859312b64ac6493e0f642cef04793d256434bd13214a3bc5085f11a2d8830e25e4908871c24c4284b322618a6594d1120e2244438811c26485e8b30f64ac6586509f454ad1312563149ea0a20e3bca69532741926286296b38432c4894a4c42048f0e15344e87095a284ab09906d314d533c3a442c448cf20a48c46a5619327c9594a4f49c8868ab2541164348926c8e8242529122cc459392b4584c50a09aa2f8bd1a932412a1844e8e91cc338ad16627c4590b1211f45e882192585510e713b2053104495612a2ac2f86118a648a51c42164091d14a2cc208710be44c7389f2e24f44d8610d54e4868c9264544858aa923272184629d21c4649311e4204584630c924c5e818f18d3b24d2b0632561789d906095a2a9693324e4750b08117a4ec4e95a1161aa408318e24f85454115a4f452836a3a20e4093b1de42cab0ab0a539c9da62286665052e4bf)
(br 138
(k 9 25 0x44ca189b24e51ca492307792d2e229d6110b12e5b92715f54c7391f2f454d391392ac7493b07797e3250711328e4bca499e192524cb15513e584a99492c617e57d4323247c9c92f1222865995b20e868508ef35c39c4991f2924e4979aa19633c51c5997e13abe89f23e16e302a197a4e42fcc92760b34bc9c9432aa20ca393b2462ac5f897aee4742f49f4a45cc524a392913e4e49797a2723885b9394b48984fa6247c4886494216e20cb31294ecb909daca4bc4f91315532d0d05f4ab10653c749432725b92d23a4a4829552e642c91aa62e644c918813552b048840a864ecbf84ba5e29c4e49b0b90fa4c97a25e6a8830d727c448938d70d7332c897126226459a3e6b92925a4c48f9550bd4aca98892722566a85ea162565586aa7625c931ce25642ccb0ef13e4e85e92f13e26c4489d0792647396e0ae97262c2e4b32e2664d721a2641b53921654c739472762dc7111a11e32c524b333c11e252839190e65e8b327217a5593b0be29c8e89f1065544688913235ce10488e72f45984916e264448d70be4744189f254db)
(br 147
(k 8 28 0x22615a8f85692b2b66447088b13a4c49c8d5266678a704195617c539292dc4b49c9332be4c4749672fc35d4311317a35c67a421132f50d12d52450ca125e15654c4a5211aa9185b87497e324488ad10d2e4a48ab25e7389597d11e2f4aa93d21a17c5394d2864a4978e74ec2f49589d97e85874850a1a2444597714e116628a097a1562b84592b15a4386790d44c21a4592139c2844892117a17c2aca510d39c438a718c2566a85fa1a4a84893b50c1aabd8c5122978be8649aa85996264b910e20c8f95511a2549d95321a64425e6b9512844f8ab19e17a5b84c93a23e6a8408bd0be27c538a505b3549110716e4b81026ba82448354979729889e84c49b1fce704c52b23e5599614d32c6a8bd484204238530be27c44883132274679c21121221d4ae93d272544468891b46589504d434559491591e44bc990a09725e8559420b9505551394c4908e1314db)
(br 75
(k 9 24 0x2b4408b317e2e4649490a52924a45c8990f2114bd1c2216508a883ca924c4a098a5049d949262534a9824a0e1223297d25e29a3c89317e2e494baa20e32d5558c2f414e408ce1744488d0ca2e46b89799215541c978cb31442c434e92fc245590a524c3108104932d050cb1564a4859aa0b624c648b31ce292544bd04bd9515a4aa4212b3bd050811662f4cb081354654828c51aa6d87383397a294679b52921d2629050c532c32a5e8c91964145294915a6d5210db1026a8978d527654c55865a2643c90a3e16641cbf09f0ab2045e8db24dd50c513b5445c94d10744c858e7097922434449962565c4ad0891969084089f354534898d513e326a9a3e2427485e8cb1b635c54ce723e18a3e8529262fc3145296e15a2048694d5f454d050a54a4534b912b41c36cd54cda51544bc6586598a3a45546794218a18a508ea232484bd10726425665895a16484749aa25e326b0a0a368a489097a4144854723247473895a3e2849d81565ea5623c598e729a62c8f99611a8688591f3542a2a988f29a5248c90d41c32caf88f29a33c859b62a217a2cc4ad4f2923bd2115a2948c8d521623c32d1f11f2e473a5e0a12f423e5599635c2566599214a5f88fa5e17a23264a1a0ab58474941314604aa972256838a6a0a2563a4d50da25e324738cf1ae3a4568bf0bf16e39c9791f294294b90cb2a65845f89f3142dd050d719655865a0e0e74748f9aac9a66ba82cd2f21617a2944acab15a14a9494d1292cccb1720ad53513085a5ea389590d2525b8898b343c2648792917211a909aa17e2e4908c52623544f890a8e254868b30cb39c509d22564ec658db09343c2e54d129284a491941c54c4ed1312b3a46a90f47d5d)
(br 57
(br 192
(br 78
(k 5 18 0x2ace916e264568b91ae1d4898c91de21ab29050c9254858db14214e42c4ecbf15a36ccb1210bf204d5)
(k 9 30 0x892ac4795310e29c468b708a27c598b08c51ce64832c81264264659390ca2ac478c52f450498baa5f4534958bd27a948aaa92414414ad08943414a33c3194d0fac68bd15a384e90468db034d50892e42f43152d20a2b4a10db16e0ea678d72762866585f1871612acbf04097ab2840aaa27662890a0a17e8381d4bd3bc50440a3e1c22844491e23a324a68648ea8681890d2e447c325213557505f8ef2246788d18a0b6708e70cb2f4868899aa4c442c9186297a2644690d3244842fc8147c4ec628ad17a27642c811c274852871112264b90bd123254a157417ab08ab0e23242095312311a27c6284095639ca095314a4a9490813bc324ad11e36c314b90c95f42e47d0b91942e4468ea2aa17a528c510e41c6588d14450440a0a1922ac3e88f18a2b4969c221a36c4349522642ca98438e13146b8ad2242252909b18a50c858a724233c5f8b7196234648ad3545505f92a33c5b8db20a2b4134c51721946a85d0fa1d45e85111a3842512d0c512a5e88f1960fa4c4748e723e20c659561c4254a9912112868aa99225a414988ef28417a4e4b28bf26239c41955694868551922b46b97224233c418d71922b4aa8e909925482902192154d5099172204094bd21a484648969392a250c58521314ca8649aa414ea9576f465436c6598a41549062a3e0ea8993912a2265e89da1a226778cb1530bd36c868ab0d544ca18b707395665a6621a3bd070ef1aa1de5e86342c484b08ef13936c4748f8ab2dc474cb2fa4352b5d418a1fcb30b32fc678d70bd3bc314db20e15654c9515732c4aca0a1a1964152910f1026a8558bd166554af9071722826b8c6ae8c20b9314538919ce35c2dd1313b246678bf0bf4a4594cb0a6a424344f8ad3542945e8a998a5546588f12a2426aa5a15a314838e92b650c2f50b17e7785b92309b36c83891a56464435491964f444c4ad954a4534ef20a19636d0b57479))
(br 201
(k 8 29 0x1361ce59816686a6657487ad6196c18b9aee196a4889ab6266af84d8cb50c19631b4624c1965fa761965592f20e2924ec6b8ab48c56cef1c2544d798f2fa4a4c385325e65c4b44997217e31a461c29d8a721a2cc358a117a26c27c43cb32dc41815c932464ec2988325265cbf8872ac3142f9963bd2b050cb918a53c4195f2aa1acad88f21a3bc679ae39c5b89591f2cd530e717f1cea985b9de57c568d515632c91a1603f0a523cc513a2ae23cb905f4ac498e70ae05120a9c8652be5e85e92b19c474979de13323ccb08f9aa43862895a3e4f8a783eabe27c4193b33c25e87ac608f3144acb948c2dc5ca0e07d051244409721e4a889b1c2224314a111a1aa4189513a33c659ae2a63bd0b09f2acdb)
(br 174
(br 135
(k 6 12 0x3a48113e2cc4bca996e3bc2745ea160bd2cce712d12d254d512333c44c5ba1a2f4c52c21329694d1aa47c4092114216124c2e551242384d710733cdb)
(k 9 26 0x4acad8bf19e6bcc7929276166918e72be2ac32c91a3e08947c748991c22f4524a131457c20d2b0c948c48ccf17e246318979074a4654e711f07e2fc508cf29239cab12342c48c9f6dc4bc5251912f4ac5f8959aa65c4bd8f29e2a67487390d50c5344ad3147d630bd21a4ac98a260bd42c9492319e2fcc78e92be4344a51309541c3146592b12b3545e90b2aa35cdb0bf0e12f49f1412264a4314db1024c4468e92328fb0e25647c89931216778868ab0c53a47397d2a6534598cf17a3843849f1420cb58491879156314678b711a274a699225644cd712f13e44caf8ef23e1e43289d2a61d45095a14a2b529073a4632c6d91323e6aa421b619b36c5b2be3248c8ad2b650c2385ba162cc5f85f88f93e63c9795f13133c36d3b216918b9898a467388391f2ac2ac5f94f27639cbfa2617e2dc48cc51722565e8958f219cbc98f06288f1d45b93936c504ef0ef44c654ad0ef25e19d0b12b2e648cc90e70ad294509661722546294927c2565284c9aa504a49652744a45c88117a5f41c4cb132828134c2ac2654678cb0e13248f9311ce594508ca95a2266b8c2a824a44c4d51392cabc8a1afe1232acbca0a24b7a25e4c44c5430b75045055329a25e9d89d95a39c4a4bd1530714ac5994917a385391533241e4498c9132384408e727c4ac8990b19e77b1a14315a8595b11948c948ab17e4348393b0cb1561966d89f17e50c91a56252aa88392b17e6b8918db47c216778cb16e39d1361d611424bcc897129a504678b71663a4aa89593b2941c4ef1b61d25e8509c20aa5c8b093212a2048904a90212a448b9132284751413542869598b2fa524585551aa464565410991924f8cd9c21c22244c94f232b889da1a368249191d247c32c89172284ad12d25e2424ad3d1ae48cbe90d2922a6bf94d0db5044eca0949554615d557))
(k 7 22 0x5c891aa65990d20e29c4a8ab1ae24c9d8bf10d32c6a848c559aa4a4868868d535c828c509b2f45384f90e4bc32cb30831662644f8890f25549696e1661266baa6958aa92b3bcc594f54c9192b20e594bc91f156434148b71125540a4cb1ae2b225e48c24a5a19c828cb3140a46584d96e6a867836972544708951962a82dd0d1724ac8fa7618a2cc5c8392a22dcc48514c4db))))
(br 156
(k 8 24 0x3326d8288da4345f8aa9752cd410db4c47489911f21a73853cdb54c36c36d711e417247c1323898a20c0ad3136c738ad1922fd3b1230f2354930678544d536c515241b4958b727612a6da5a1b623e2e52b1ce2629986d8a74ec1b46d9261b6a48622aa23ce1047cc536cef0890510da5242486311e54c2e4db16c4acef0551724986a932256648289c21263bc310db4b4739561120fe23c950ab1b4458a70992cc4acc92922b44353132c488434b315617e2cc22ccb0cf4342ac950b32dc4b5490bf0bf3245694917249a5609548d5310d39c2e4ef06a8994b46586a9ae19c3f85c84d0f2172488cb1325251f0229aa4985c89139c244cf0b3384db18424448c8c830953504185611920c28786d13e2b43c8911de21e8297214a478529751967484c87f19232c538cf17e2acc087913e23cc50b90c4244e104d8e1132d286d092044108e713e2b4189414a4bd)
(br 174
(k 9 29 0x838b948c8f97f2625848593b36c5f8cb1921725990d0cb44cb88599752b41ae979de1b632486a52246435550d71752e45f9191c210e35d430a50ae4bc990bf2b44e8c922608736c6796618a7486291f21a4ec4657732c54c5f89d15685a5620a2ac5f8b718a156748950821ae6584e8be1ce4d874a1a0894ac568b31ce23e658bd29432c52a5290867d1f15a21c7488b081196324418b92ca2b52b12123e4ad1315539c5b90b3544348f10e5c94f2b64ec5f8951c2464899211de5347485f99e2465e84595a19e5995516e15a6586ba5e2a664832d0515351ca79652264c4a489794948c50d0d14735436c559234ed2b15f07f1dec38ab2463250b0ad28e42c9784399273aae27617a4848f84196e0aeb9867a46958b0a8623e9785f8d7254254909aa0b94ed0d0a198b4ac4ad2311a1ec738bf23e5989191e11948c948b316e32c6a97f2e24bc41cd723e6d81fcd71ce254948e12422b420cb717a554648cf27611e59aa620e4bcef0bf1292dc6794d0b9354294cb0e721c50cd70ad2f5130e10a5584628bf2a635464a16bd842c4a94a12a5e8458bf2e4478c90bf314484949133544ad0d0a113212941cbd0833547085291e16e778529666d8908b31b64f4898e935d0f)
(k 8 23 0x17214a498109d2384bf16e17a4a92323a5548f8aa9922466b90515561252324388e110e5348f9231662545b02d98a414cf064972224869ce18a0aa39c8f8491025c9b617234a6d881354484408c932c4f45e93227a4a4a109518aa4835c839214ac868db081116658c29d21de568aa8cb2cc2dc951aa4e84a9652822049090d1334f48e8d52922f5bd05290547c8996112a226a69470ef1668586da7618a86886a3a1723245989548c36cd50db0a52047787520a3844f5430c9534748b315347c7390d0c9284204d54842649183fa423a48385ca26226778cf21a5eaea08a1614acab0ef254b8850a9239c6d87491e50450c33cb754c204b90b08b9282959532265c46490f2f429a87a523552d))))))))
(br 78
(br 101
(k 9 26 0x161224748c92dc295192da156af86a8aa20c1a4ad1452323388c8be1aa1d45f9892f65b4af89915a388439222526b85684b9663243d84895621c6b82d96e36d0b08c966478af89597e4d81ccc916e19223c408750e23088a84acb71849922626c2642647311652864942096464ab0a516e4482acbf0fe0965990614e2324789b25e1fc910558c26b85999320626c8a89716e1ae2044892f1844a95ad5835494a865b95f292318b5a264cc6250d12b36c408c49561aa818a513b2b440d2f10614a3122b4ab41c16c8c8791021fc339852f21c45295529220c868db0ea0d298a9a14221ce912b26650c978a735c4c88188b262284aa8a51d250c7390d22e17c978a711e48a4e1fd0329a504949131020d50d7414539569386d85e1b64382ad3f2547390d0e70fe5984ba2e14e9781fcb350c0fc5994a13f2ac8685592a8c85688126c40c599072264cc9584510625c2b86d2324345086310e26c4aca517c1223291e15a458b089991325433a9591611e308484c958c22e64aaa0a2258890532b41f43a966049284559b607f1c4992dc06158424e4587f3543396e1564085ba0a1e42dc5595522e23d0b1ce22a748711322165281d24094a41c4c87f12a22c830e72b4bf5fc584408590f21c44c88929a1943a9050b7083284db0833a42acbf1aa2323a4af90d0662dc4787510e24c3994a0f6488648a522c22a8c937292284b187f29a20ca29052cc2824fc64a4e8188b882abe4648a93b2b4cf)
(br 95
(k 8 24 0x3bc8c88d24e3549312e1fd1324639c8188310350c35467093121354ca92711a40d0b0b723c35c5b8e22164084f8812b420448c898ad354b289520a206478492821c4328d22942b479024d612dcb90b910220642d710d5524869321033541a9211ce20c878930d544c9b1832be6048f8b710313e558a0a2a102b39190b952449c49d2b2269f8455414345682956126422d29089ac2524ac9453bca38a088191234a0e2c25984ad4924208a1de679662aa8b8a49aa116484e703d29448c8595649c1ce85a2a11621e598e629239c2ac6116652c24d191454b44b4731654542ac528e721a1a8b924e2d855a8e09342c1a43991649c86a7647c16c4f84192e1fc2aa4f97122c1c46715a2162942d87f1de49c81132172308b313613e2b4ab0b32f65044f9312e22ac554ef13649d2b40ce9)
(k 9 30 0x7f0db2dc4c86d8da21c4084c93e6786b0b70fe6489735c9357cad85ca662249d92123238440895142324730b72b43d81b4aa96e2aa6b88d2ca2aa514b28d741c2dc9544c3bc6d89515a4dc4092f50c05b4b49f24245c868951de4183e9551722443890719e224418679b62544c895a0a2844791602e4931212621fc8b09323c4c96e18c409920812924993e5346d88342c36c8f8a119244c24cad0f62542b4ab22e918778b72942166492f2865382dc9329248c9f91f0f6254528a721a484559d219242ce7023a261fc3d91721617c478ad0e6524918839b62943c883132204488cf0ad35cd50b720e116508ab29229c568811ae2549b03544a87536c898248d53245689b1421123250d10b27cb70d539c4c89110212a6b86794a242284408971de35ca724634867833c9911e1ec388a524e2b44b8952aa83898a9a3848589b2863a46aa0605147f3a4558b726612c3d8751334143091333c4c834a5a42c52895a0625a284db15712f384778b726636ca48a520a40c4d90b26e23c67049a1a4c44891926e2e416e678ad44ca490b1b6a691f0b68e6738949231de23ca491f0ea4148591320639c8b0a492312f514a09290e9294738498c21ec4784587f2dc3983a5234b4515331331cea689592d16ec099e1323a852867a8a89856a06077a0643cae8b933c8a8b71ce2444ca0a1de6d8b623ea189512e554b3)))
(br 101
(br 72
(k 7 21 0x1d29395614a6a90e1d4348c221a2adab22a1568c87f0db29c4988694d2642ac6a85592a6485d4954f40f6558b20959326298508e1fc3893d192a285393610e2acad0ab33c314a108ca1a4ec858a295a2160fc8f9561754cc5d47522a294174db23c2b4990a5314bd07517a1343989325641c2983092a29c2f8650fe20c4d9551aa408108e90fa5541a4712fe126568651321923a8859420ca11e36c99314b3)
(br 144
(k 7 26 0xc90bd0a11f45f942414a28692dc38afe0fa108959ae17a6789b025473216504c90fa4743882131420a5091214223a4487a0a13240f5614f44184343996e2ac4506112a114ad0a118a2b47912f0c91022ac8eac229c1a84483098a4a90b27a26c5505919420c2c89495a4344788129415a648650a09372f50514a3144b04d9564a452855a3a23a819891ae20d2708115aa68408cf17a1c444855a2e534514d70d7284e90cf19236c5389318a184d5)
(k 9 29 0xac97a9390b282544989190e21425b85e8ea194284950b75548eb1a0a12f4890b726c2f53d0508fe538bf1561120fe508e931424c3f9313542ccad0c512a2f45512f15624cc18285272624dc8c92929a22e8993b6345449886a1aa5685099e4f4c906487f27642c419551364089607d40c508b31aa308a50c90c517a47c731ae17c2f4e90aa1323f8204530e2644328fa1a44d88e83096e4485e97e0bd584a707118a6a83888b2b4544308f205b23a0c44187954418431449584388932944f421c58462a7a5e81b4b72cc4a47d06d0d41b4a706d41c8a89592921a475510bd2944f41146d1661e88e841a56314cf12f27ac8845d6114f26e4a56b12b2065252f0c547449883166308599d217a3147902496e1fcad2840c52dc648310ca4546b8691665345297aa085b8c918a35c3c8811563a45f8d529a19256a62a285e8b30284bd15a6489925211447917099204328e90bd154474a51aa19cc98c217a1886b8738aa4a8508951024484a4a10932644acd52620c4a695536c514a891d21a604328b592a4dc2f4ab1491d4aa88316b2b4284890baaee57cc695919e2844fd3b25e26e8e92958440d070649562dc52a821922b4528bd154205310c918a2b4528992626a8868952a2514308b71122f42dca10bd2cc978c53a42242b44497a28445c5e94a17c6a9310e21e8474a5156264628d523219c989b615642c748cf20e4bc868559aa6b8921421424785e9022647484c8e219445d0d15133c2f5190b34dc938d50c917a1d4324950d533c2f4c509e1544d8e711e27e839560a1585310712fc6d0a506d28a5094d0c24c44d8ad1e533)))
(br 116
(k 8 26 0x24cb91122dd4525e2545c8a48952cc4f8ad07d2241843535c12a2a96e0ad16e858f224231e5997e2425c4349731125048f8b71c251c6d2f44688593205b17e5caca13629cb991f1722428994a05524d550899262b45282a96e2fca488b33c2924a8cf136508679130bf42d1505597a43c514a092f13eb29310e21348e88f9de20c539491662fcc505c89b2425f91514a4344188f2fe41cac8a114e4bc5149798a1ec4394d2a651c55a0622e172558c524419c8589f23e2b4498832624744895522a73815a819412fc4a8b719e39cd5)
(k 9 33 0x2f4568931191735ac6d96e454d58a513e524b293114547c5c8348fa23c8790d1332aca290525e594c91052e42b4910f220423cdb0b72244cd4906110219ca5534113192a68ef1261b48a8832dd3b0b71c236c7b05e9b66282b52f11e2043c86d9221665c9491564c4389364dc2e65b806a36c4a9420fa5c91f10e24c8788915a5b97a4ec28a5e9de1e41cc5d1451c44089129295825e9995f0f61e4b2949534419471364ac3e8db18a6b81de4785995a1ec4f88b226122499531022acbd14a29235c4999d36c16f12627ca48d72f52f15a234409550ca2944188b18a2acb90e212b1725baca2569d98111939d0b0508489ce56a0620653824c8aa5e5243d8a51493141ae2e448a5e0ef4145b9661666285b94a1422e45baca1262b86d8f61ae4f97a14a2dc690478e14bd1f043cdb11e978b92ce56c9b91f0a62044887b4ec295131061924585991d40c2dc8a90514a29c6d9ce2661fcab26408f2443594910351c2f47b0e614c3bcb921e3244f83995a979672b64dc1225e90309126d130c535c40c831166784c4db1ae33c4d818a4199e1fc8b92f24e17c648ab1362b490a0639c9b91f35423a2569d87b0e22544796e2449988115a1de648649721ae4586d8384b72f44085e8ad51444cd713e558649061652f4868b933a2ac9b0b71b634855a9213e54d1f02ac99a765b8d729226cd514e2c235447899292534a091540d07085a065046795f0fe4349392923e1610fe4cd032828390f28e1168b93109f4847083088b2dc3582e50b19e2dc9b0f62ccbf)))))))
(br 93
(br 72
(br 134
(br 116
(k 6 23 0x2065344191325e5848797116626c478ef0a54ec578930fa1de4e8329c228a3843e87928427c4984fa46658508ba14e2881949d35c454b9)
(br 106
(k 8 22 0x17331a6d93713628c1c446d2f18d48c8e9ce12f254d712f1ae1ec45ce732c4e425439ca30971c55d0f61ce2ba4b8a737aa78cfa7e2ba478ae93eb38538a343c38cd0a625c4e718a2723153b10f544575072066348e87d69428c818db18a2e45388f2ce2ce6593b0fa1c52707b0db29c204cb0c938c2088b0e735c55020c530f61295e26215629cdb0f427c57a2a25e0c62546b97121e0f48b9515945d13725618d5c51b2464741c9150a2324978551e432c2bc7b22a30c5289f10226c7193b21e40c49a2614e44c7391523a1d4a68c556407136c51840a5e63436d3b1565c4e70b91675044785d0f229c55a0e56449d2b0551595451d0db45489835c97a9a4ed0f1151061e48e9592a2534295a52bd9d)
(k 9 22 0x1030a72f45399d2722ac739de518aa88f43c9b887a5611e91849c8f26289887a2e1171ce778971ec464af13315e24c739ae09b1ae5182aa8a614aaa9a0f622a5786514a30c0848f18a1929c8174d70d72ac1ecdb1421049589b14a28c5143da9a5e85391718644c9b8650f625c73a760ef39c9790f2763248992718a3885789716626c2f92624e4bca394d12611e6d86d9ce4ad0346c29c4e4ef2c213eb793f0fe11e578aca6e53436c5948f45c3bc28ce72763882e92f2262f50f50c28c73846cdb12e3d852a7216c46cc507b45c618af38c554a28e30bd50452838d1717a144c509f53413e818ef11525e4793912625e578a730c59d5101ec9f3bd8304f8e22f4e708f35c5343a91b28e22a81847a7229aa08389564ac23c50a761441ec8117a174db0084db5843889f1554e4192738db60c4ece309f28e55827c4b8bd276b09272a2464328a55342ac2849714e2f89c94725e654559de1b66b946165564288bd15518a9c8a11922726b8f28381023da5e0c69192b0e12b25bcb391727c5044b94650c8d84b92623c384d70629ae8988b91d09628ce3038a0e25e31a7628646450d270974ec564e324647427ca339ccb)))
(br 94
(k 9 37 0x1ae859172ce564618679de6248291301a1ac419425140a18ae508c318a9b947246b086b926464108828778409ae3f95a0ba23811ccf29415a57c419ae24c408a521c14a67a060679428d8a536c0ad1cc5092f0ea464d72ca2954d0878ad35c530690aa11c319360b60ba3595e15a11535c570fa2bc298db2565581422bc678470ba2b8c32325347b1ae09515c578db2ac358832562cc4d92e27c2765586913b26e4b481a2e0f69796518636c9186b90e15a678508a62bc4f991136838246a191b20e4540a85504a534ad055a0e2b87339c35cb395925e1f45985595e28a438550ea1666d965057314528569ce10e8385688333c4d89f4e446409457c33d05514458c346c4186ba2a15e7787794a1ae21c8111725459d0715611b35c7788325c3b07d24e03b0fa4094d0f61d43585721e41cac92e2cc46ce728607b33c7788e0fa5593908321c1d43e93e1de46c7318a518408cf0fe0fe4650710725422e5948135c254150a339c2544d9851cc1cc1cc870942047507320e8a83998a27ccb0ad0cb45c4389f05e1cc2982b9660ac418ab186173514659ae11751429a5a1175152315e1de87859c9e85921e2ad4532a1e45147791b64443a0e107514db14228c9391130a0ba2364dc4b8a616122e48d9526256811d851ae48c36c7f41c36d4f03f8bab286b99624e9c92a1390aa3bc838ad0fa1d42892a8c86b80fa978722e8c90b20a43c817986254438129172b436297951316594a291b22e48c07d132a64ec51a8610b174db07d32c15a19e6ba5e36c8384b10e1de51a7222641c6791756440c42cef13941c4c4db445150c322625e7782ea4e6843bd1127648c42d1b1234e415caf8978a68783bc7b1865784f84395e45d031390972b4888ab2369984391736d051071075849e82f12e2cc438db0268d20f4a12322c242c3e93609a5189c81a1463989c90332c28c793148f)
(br 74
(br 119
(k 8 23 0x2224f8e25988f0620f24f8831ec30d3b07102e06841c9f28c23830c8f17436c9707b20e5584785d29c5788882393a7382aca146c28c81047aaa2ce24e838e223a4b498b2a20e6293d08f4bc8299218646c9b88295623c8a84793a5043293d1362bc4085d35c1cc7191b16628c828630a222c4188115639c538c30471fc5794a13e4dc7389715e1fc4789d0c31ec20c4798a05a236348a614a11e628e720a4648a91b13a174470c511e2785291d2044ac4e9ae14a289d226e0b6889332363a4818a31114143253b13635c5786522a2ad39028c4583130c238711061ed4307e14e4e89ba7646c478ab08f13a4546910245cc285f12e40cad)
(br 109
(k 8 22 0x14a17c458a68a51ec23c7f1661424449f08f1cc4448710714d38ce70a30e725ca3aa6508750d217c2d8970692cc2a83910e144d707119441c8122a0aa0e24788393e0349d9031ce18c9d0c31425383c86308f21c61815236204418970ca0d25086286207e25c4f8a70a3204a50a514425c4308735ce910f04190e839171ae4553912d11e2e823c7123a25c539190a512e23c5f13e45cab1192bc2ad5121e28c8d8c521639c8b9334441ce519ce2ac3292b2e630ca70e22949d89f4c40a65388f1a439d4d13110e29c6b94d274445032260ab35c6289f10739d410988fe5785783ea0e25c478a71ae1a48b92b2163a462b1a47429c1f86294627c23c9d1072ac5790b4b4d5)
(k 9 25 0xbf9690c2454829ce46c888e915a31428d2b04f90725644c719234fc5193d32c42c8391321e46ca98e349c38cab0f607127cc309f23c4ac85a5e1423a4518ab0fe2b48d844cab10e2568d9150aa14662a220ab4fc978c516c3548111e10e6587b1ce6b89f9274ec15338c9f22646c478ad1ae32caf0a75ed114b4e32362b47394d0e750c3f91509b47407d310cb09d1c49c8ad46439c4e4d51424446106a992a9862a0a26226cb092b13e23c3f8c5226978314e34f4355270cb2d23548993d0fe54d0b0c51aa8781ce988830fe6a91b11e5948391115a196408c52261aa3d843a724149e8a122a6b8648a79ae55a2e1aa1aaa8843ace314458a111e11e4e9511361944b98b0a213e6283889710e4741c49b3542b45189b1428da0e136408438fe618354cb26e17c2b8a32942b55315315e23c9185298a22c16c870fa1fca70d50be46c3f89f18a3d862862a767186a89892727c3549b14e2bcaf88745c38c4449392f2a217ca38e91462849f11729c8293b20e54c414c550c35409f35440a0e9384f94646ca984f0be4c449c5194e6480ea45c74a222d28e927354828a514215a6191512f28c3253139c27c538569861d27392b42c49c1aa61a0e15a218552c629c8a90b09e17ca788322e0e213ce32ad03)))
(br 44
(br 184
(k 7 22 0x4187119e1ac8c89710227c9b88b871282354564e732c1c2529c60712950f0570571ce4e94508238c329660e23e84f8e91b644c3543f31436c29cc51d26b865832c9f3148d8830822ac3f8af1ae1f42a8cf22a3d815cdb14c1c4628628f64649c8653bc315050ba14e35c3d9852161de7394d22e236599550a51cc7189d28a0ba6585290222e6a86b8e722e204872b4154408d50a21348f)
(br 174
(k 8 24 0x738711072749f14e1048a838c9f3544199614c27c7b09d23c32ca11861072946aa722563848589314230c8788ba266285c9ae0f25693d0439961c45c89d15a1ae498a113d44415a284629ae27c144e321e89889a16117564e722c31505067a5639c568cb3a402b2b46511e29c4f90f14227423d050aa55433ca518a38cb31130e23549c9551134c4a18a7a6e1ec33cad0a610433c5c88f505270f25a4bd8a0a9a4b449d511422a28a86791a50d0706794a9e832c7093127d451431c27186594e0e262829a0a0d518a619d20be38c358a112e27c988b31061aa679ce81830c44d152763843995a3148388f13a15a32861a0a13e2b4559d218a5288385295a1ec508b913a194a092d11e1ac8293933cef)
(k 9 27 0x74aaa0accb0d71311165389f20645c3c9aa29e4ac599031de45c9d9791c6d086a8ca262a6852a325146b5410a55442ac598e91ec6b53d09d14e4f47180d09a2342a86514a8286a91e1411d22945388722a3488d13a41cea95103d1348895a2aa534195172a22e8889c207e2b44f99622c5688596615a818659c20ad3a43f08738c2053d0ad30c27c7b0cb5141c4db2941c48d0fa08720e39c748cf32cca88d14e0f6618529b635c3e8aa111294679412d64bc5551b2da4e42b5450fa35cef0ad0ca444288a618622e4f84d0fa3845787b15633c888a11020e48f049aaa204888512ca5c85d056ada554858ef21e46cac82cc43b7a234d2a7a206a2840cad5343a56505315a1fc0a88d2841de889c63224bcb99ce0692b51908195a0d2be95913e9c821cad295051070a522e5b51112d0e41f87d0e13a4298b90ca09738ccb0cb1448c88d11710728e9ca8a2f25b5a108b8e25083d8598e2a0874a0a628222858871d2314db08894e9588b95a22e6584099e0b936c939ce0db44d0311325664c4593e1272bec8845b3a2cebc889b263a4bd96d34245c88a0e12b33c988a68a52e620c4785d36c2caa09551d254c57817a564c46babe42c738be3224e489a1e24e39c2e8c896721ce3355991191050e12ccd720e1ec41c9f18a20e7193b127107306384598e927c678d732c4fc839331ae15a8791b1aa73844d892b2534829191028b8659512764b4958a88a533c226a089699e938a111344418c3595113e1e4e30a138422e888e131433d051113a50306b95a314528e328a9e81f4329aa454ce92d27a0f6889510e214a1281ed111342954d1050a73549d081464314e111e2225085d36d85)))
(br 64
(k 9 26 0x27c444d714e23c4b85112f1d240c6d8a713e6a814cd54ec2066a907062718538ad30c29c6b9de13421c3bd1720649c538e320e3288b8831663bc4f8db20e1f4e70aa91d28a30cd51ae0ca6789f1de36d790e911729c45cd71c223c4b8e716627ccb00a46182cc6524d4520e554ad6a40d6518ea1aa0e9354a74b41ce8288f0a250cc294d22e4ec6189f0fa5946d92d1968c80be1f86929c6789f0f64142b88715435c739191de27ca289b07795653435c558889ce2225392736c9d873a062982ca1091536c8889b2a2838518e710e068439c613b3a4c310b39c3e94e4dca693b10e16c9788f0f244c8183f92b2064f89312e20e39c9b1c945cd50e92223543549b33c19e2a92f27a1fc6d8b313e1e47b07b13e2cc1943f0d6468678e71ae1d27788f0d62628b86b8e741424c73105444aa95a5c80fa839192ce4f8a2a161ec5c88311e4541cce321e33c45ce702321c23d3d0d63bc828978cf10e43c4794629a599921ce20650c898e923239ccb21638c828c308336c1ce6d9463bc39c658cf2cc32c598f613b2066790b1c629c1ce67a620466a8e918619e4ecef2b4a5)
(br 174
(k 9 28 0x12e33c718e7186594209150a605240c5c8410e314caa8753541726a99214a13e539d2414206388f6196358294711920e2469422aa2943288321e1cc718b91aa5184586b1464f48595514a25c7191321e29cad0b912d27242c4b9313543c87321e38c5193d0c33a48d98a20a2b46a8e90d239cd70968719466283899e35c3d89b0cf0c33a4ad0a88752b2414968c68a8ac942324ef0a50ad1ce678149421de648b90ef314324e32cc12e38cc517210b29d030a54c42e53b07145c294399172ce4bc9691b33c2e4d70d539c2e46b115117314b30550d71c5110d513e3d838959284db0e90a719627a6792f2620ad1fc5c8a706b1aa4dd270b93a44d88d14250d0740c08740d0727e684519c61564786a92e14e628478e943c222748b1a2e6b86189590e2ad130e30cb1134b4959310e648c5ca2e1aa9398f11a43ca98a318644421e8988f0f654c438a327e678839d212f32c629391722ac41cd51073a4a18838f611e6786794619671a061961964e87315628d0b11710b3a4e727c1864dd0323225c318979ce1c41d8c28a533c33c3a9422768b8739ae9794727635c678b9116144a097132a614738a713618cc48ab13a1c52d09f19e8884c4631c639ca390b2560c318d4322e1c696913454314c93bc21c1953d18635c5385308b23c44cad1ce0c6658a320c33c19e3490639c2228a9ae2262088a99214a7483d89ca2e6287794d0e2284738ad22243c8a8d719e9796611b1729c82d2ca2727088d0a34ec5588a8e225c0f69c94a14a28d8908393e29c9d9891ae25c690b08a710e4793a0e23144f46291e594a10a113e09f1d51508f29c439650090551111514a284e705194aa684e89694e21c938d712e534859111ce2225c8a13a43148787b2161c4318ab22e18a4185394a40c3f88392e35c988529ce14e1c43187310621c878558a735c748888fe2224785398a08d505652e4d536c1d)
(k 7 20 0xa699e20642c29d1b15e6b9de0ca50ce7081a0a8b91b30cca8a730a1548b1c6474ad0ea594aa87493b15e29cdb08995a6a8598a70be15c7190f1b60aa4b8d528c2cc9f0a50cf40ccb0cb1de968354e31ae28c35c7326e26e748cb0cb24cc502a996146738cf20a3bcc9)))))))
(br 116
(br 78
(br 109
(k 9 30 0x3494239c418390aa5c42c8708f224646c7090b1453bc0fd1114f20e2945c87d2b21042990d0ca938aa9492bc8188885ca4e738920939ceb48470822bc3990d12648c958b70d23854112308152488a621c2968711850e7514358b311e35c6792f2e624e24e88a0e28a8a8b0a621c241c4bd4524e2bc3bd3116942c9d92344c41d0316924e11c4792f206434398692fc38ac25c4559052821cc13861142444a98a8a7648c6b8a188e22a438678bf1429389395e12a53877840a2649d3111324e184408af3840c65f8ef42c21ca9857a8618cb714321a42c2fd272465c4539cebd8858a08ca3852b16c54c5c83f2162cc538d728e4347382da464ec8d87789323c254a108f40ca30812921ae19c9310b3542984995e2228d8898531663d85fa0617e359230d70f2478678e610255825c3da264ac5596e29e2fc49d4339c42c7388f28d330a19ce0d239c42c81292a28710d744c21ca70d52dc194e10e74cc29c50ce72944ed1b12b292354478b72264b88da2240c1a4574d549c23ca112720657a4221a4ec41cb70b713367493a56087155490b723c3285f85fa5607e534d71ce8582fd2b41439cb30908d2554b69231260f6509050aa5c44094d24e898a78932364ec9987912d44c93921082204514830b74ac25c9685529e35c7d083294e11532224ec54d131264347388111e25c2552713b41c5f89da5646c4ad0b09527c39d211950693846504ba5682838869071674a53bd0f)
(br 107
(k 8 23 0x8c90b12f216164b891b3bc25d3f071434b2840aaa19eaf83bc8991b2ca32c8c90270843ccf22d0553d5325e2a689971282292af94707348c86891aca19e9682d23632d2b0204cf11470a420820cf484712161842a87d0f2164a493f2566a8908499de1ec57857d452324ac67a1e5942048796335421e59a0a1de9386789b2be34850a362c64cc9390b2be7384ba7e166102778690f24fce111e1f8498958879361f90528e44c0e82395a46c4841f9ce1948692a0ef1c2624109424642589314f39c5f90d15e558879212825946591321626c3587788a1cc2587b21a22c7096e21e28a0c226c954841a52d0d51e45c8a321c2041f8a2a5e534208a127e57d07)
(k 9 31 0x18b11551448450d0b03ca422cc3993608150c979112a2535230af1ec0c6818c215a8788b0812828c8a18e26a8598444bf484a5081895121204d50d61ed2712f28611c998950d629c3da6e1364651b051a4217e888811431c44a8a70d653482882a322bc8793e2220e29991b27648c5190f41c18d0d06307e20a348229164cc2d9271361cc57ce715e20c25e4b8e724c10540c3c87127d772b20e727d470a2ade4c49696126e22c5c8938d29d9de0e7107204bf04929c8d89710e48c579132ac5b8a11372624646050d0ef45453cd510e1024649890d48c2946a85311e25c4387b26224c5090f22c53c9783ea8e49ca088310e354869231669589d8e721a0e2909311aa504598af46c1369086128221c1c4a52463289194915e1945293e09b39c95aca11608e464bd9372de194ad88b0e65348d9de4ec4387394a1645449f14949c6a8af222839425841283521e2942086108e154328713224c4a89712b216419cb33022bc43d650ef444295272821666aa2624e2564f8af0e626cb29190ef39c8d92341428c1853322649c9090f2dccf0a2a4626cad95f2ce2de2d21025f86311e9f890a622429393742c1634fd0b5ec25e739454ec5148b0e72dc48d0d0b4a32598a086711e284988b328c53486a664142469094526667822d0d0e74fca796111e2cd1b0bf8a327c5989f90295890a5a090a162429386111625e919832fc418afa7e28425c710bf28cb894d2661ed0309f44c1ecaf32c26622c9692b0e64ec898a283ea2a46c8116e4844ac9b2ca102528cb33c44c932461164388f14e2bc32c9f0832ccaa857a0642ce1)))
(br 60
(br 92
(k 8 28 0x13d40c8d98126e19e958529025355d15d5949992323a4e40b51525a056a22819aa2a24f84444f94a44c8d93329a3549191d25a45440b0a25ac882562a8af21e4cd1127a474a688719e4b4c289f2ca45482a9214a6d94505508b5741294529208b20652a224b45789313e6242945922a988514ad13413e0c451a2a514308fa0454ef27c4188389f26c40ca50ef25c28c9314943c24da109322c28d3b2042299115e104389511940745749e90335a18c8288a48c8e91502528a4f58525a0c42694928414a409914344c4c5)
(br 94
(k 9 32 0x10d0a7524a68a32ca1ccc30ae24c508b713e0e630d2b29e102484988d241c22846c310e619c65039a3244456907142694195216d427c250252bc3e81cd496141550d2724a8ae88ca421543e8a11020cb5748187d15d19531041a32a68a69313bc8884a96514e32c6787d1424456f028b4a654509210ca86848450a9a1f4c8939262a78c691961446c398ef222484c295a41ca501fc508112de4194f10e32c3bccf16e2bc284a704a0aebe9071694dca53aa0353d05294721648ca485bd5d2a28c9394dcc69112da615bd0318c29de26e8c92a96828828aba4340693d20e28429e4a902154568e123c236ae93710e2bc4796d2922ba9e92d12a104309210b732c8398a27a10246414551574b49bd0c207d545111511645698d0b68aa988b292b2ba9c885a928287085130a44c919912a24ac3092112627c208a104bca128ec487f09223c7393718618620ce110e1cca49390c2144b888a142568408cb194624988ad206154b886b2264ac678a78ad2dc3f8509de1de1de879c2144a50e10ca22c6188f24232cc50a541d45)
(k 9 30 0x206188889de186116328d511e40832a62092185645450cf2b4c682516e574a10a11aa524578cb1262dc2bc8b20665473a4208a2049f03a408390ad2421690723640c3381692627c2b4e730a137574cb0ca1148e96502d0940fe4d8319ce06c478af0e732c8982d14d1ec24cc30254fc8393b13e2ba819aa02526c578a22ba82830cef0e25c49d85116e40c65a2a4a8b89071de6281a4ae85c4d520e8893104a4748c92a1345792128a06a2045d17e1944391536c042508691f40612545f9452b44585d19640c439491b624c228510fa354408aa0a3aa232c8199d232575892422bc9c9812aa6541a840a9a134328a6ae24ec289150aa86842d150f624c1288b27a5346189f31a574b290538426e39d3109542c9395121e0cf1de43d711443bd6f17146c5f4e11420aa2e2aa90544425653c5088136c658bf20e4fc81aca3545c43545532a6048d8bf2ca63495a1a2562ca8697d46420636d5510d545ad0952722846350d4741336942561443489886886aa6128a12224dc8e88114746c5350f2063152117d19e41c5f8e70926d41ec654f435412b7a1032044ec26d31594072124690a220462971484838b2aa216410250a1a1035c48392f2664dc9c9313826149e93b2423887792325e46ce151410626d0f2262545393f2060d557c678a723251c21d372fc445070bda0661833ca117e4e48c94320646d0d0cb13e4bc4193f09f40c42ca292f2fc32d1109322c8788da0e41426ccf2a62be619ce27a42c9792b21e2fc8199d12b60426d1b20e444ef05f8a740c4390731419421d1918a33c5f99d2e64bc708710bf40c2fc41926236b2873a1e2768984b8b71de9590712720e4aca136d5d294284285032921449584f9b63bc4855f05094f2ca654b48392321449514648435d850b4285150e713e26c8119e514988204453842044d1451f43285518a21d2d)))
(br 48
(k 9 37 0x592acb91050a339c2287b0ba44c418bf1aa1ae09e28273a8a354a393b20620c1166b97e5685145e9263542a84e146338738739265593708349c21e4d8d51568385c8830bd24259c1590719e5342f82f06a1142da8a2b84d90e1053bc268d51ae1c2908871b64343e85523c21e24c530f6124339050ef2e497082a8a6587782f49323a22c568452226b8e714533c3991909715a4d85c9462fc4796610e136328bf11e464938451463852d20426c298a30ce1f4418930be4b45f93b194458859561561c93f07f36c8686323238447821e4593659c5f86711e1f41993b1b61243d2041944d04a054434d508a1362eaca2ba6342a86a9415147092d19643443897554578b7023c83883a0626c5e95a134598ae9ae15c3e902126318971b64b44388b16e2bc0a8250aa3485189731438817c074568c640887a761448284342b4d700d12e6586520636c9d89f986408510ce102d289320e5e88b09b0811aa4eca4aba4dcaa9390b64748c90724e23c870d52aa2b4b7054c8694d2c253c9390711621ca89416349b8592722b4598b72f4550fa136128c50870d50945695e1261311365e9021f48e90d16e094629de15e39c128c30af484658d724e1aa839690b318a2d92b0ca0e64d8a34b435c5e9561212ac598ef21e1fc4d8551461ae39c8789b11471254254348969062e4558cf07a07f1143188f0c4a3623c6912ea284a8c368418c5e8e611e1a4b705712a634ae87f1c45745546925a1065b93719e352558b0a3a054c683d4441147b1050ef23c024ab0e62ccad05e8478b3114ad35a0542b5952ca6a48e92d21a1c41e9a11340e21a5450b44b4b28fa25a4dc3e98d15a4841e82d0d4a1)
(br 86
(k 7 21 0xef33c5e85e90e2fc6a9ae1ce3bc5f93b2941de2d84d115284a30e717a358508cca8a30c5388738430c4c4778c339c538bf40c2f44183f94239902154491261ec2086507f0e617a4088887a104708a108f10e598408e724e0c4208932223850f13135440d211551864148a8b709524c3d82a8627784797e09220a284812423543d88733c11c52841282204a18b71aa41c5f87b14e4c44b89b12639d451a45c825)
(br 42
(k 9 36 0x4cc938cb2564dc3d95d2de5243389e94e48c12f26c77b325fca187b14325e53a8a076288a281d92e2684b86a0a24982c8532ac26c879462923bcda90f111534ea9a52544eca292b20c4dca29614b4810d600d0a712a12e4dace20c2981303522c0cc730332ac0cca327640a6214e6295115312e2ac438cb1c425c4d8ab146604939191455250d024616cd720e39c778c30ce28c2990f08b4349d89d95653c8118a5e85f0925446522a3541363f95312e35446c9509b16c498328bf1aa1fc7b0d5092a284342790654c9b92f2664ac888919272564cd0317a30c41ccf0e72cc434971030d521a7393608649ccb0cf44c25c9b8c310349c5e87b2560b66594526626c51a160e6206248b39361142c85f09b53c22ca72767787390d10d4cc2d9551364ac838439075045550508747413ccb254811810a30f64444ecbf10d354812b24e4c889343c33c33c4b9023145f85b8d526c25ca309b4344445b0a32763288719621e498c69a90be22c9d85b23a24c4390f16e4aac254420e6783f90e2a6518c307f25c4d90b0952725c4989231060d2628bf40c5b8cb0b30ef41c4b93711b23a4a89b0814bc33d3119609b474bf141262938a8891ae28c93d39c25c9b86192a26c8d88719e35440ccb444712945142d84914e4649383512a1c41887f0c528ca891105d2dc6a9151f4282155256a0a1a664458e2256a492d0720c4b0825d8d0b253438a2226c20cb307d1360c4650a309339c539270919ce4d88f0e725c6787309322c35c6a96143c0fe5290f29236c6b8a70ce2ac454a792622a4b88f3bc3bca284f1aa15c3388b28629c938fa141554d29a11265248a99508d8c66aa1a408388a4862629720ef2f4658b71ae2fc8e92d2aa1ac4784388d90f2761027792d2064ac6597a2dc5fa8a1748a8c50fa70841)
(br 80
(k 8 24 0x458bd19611c578b707125c6b88f09e83bcdb07f4f4918cf1961de3890221645838a1a384a506b9024a8ae83507ac6848caf8732364ed4f554514514ef1f45749eab217840a2a08a2e83e8e21f42f0972949d851a8e05eac90504707435d430ce2a636c8d89f49c0e66d96e48c2ca54545195485130951055145d0d719d3bc5198612e17a6b84724e27c0bd370fa2e45583996e20c294c30c35650b07d0ef2544f90d1668a8858b732c2f5034ac1fc43c254e75745792b16e474389151c233c2547d1ae0f49e85847d10238545105134531a50ba14a4f4939690e21f4a490224e44cc09552365455d2b228c1758d1152922a2c691b23a19c3e92a2ba12a959ae07a5e8a884f57b2ce4fc4f8cf25611cae90d16e40ca522a1de2e83e86a39c6b87102aa2a0e17a48441)
(k 9 36 0x97827aba35c4789f09743c1cc2d09f1fc634418be41c228711811112624096529a5055500e8bd10640b4a14e289590a731a2f4989612824648387101a5544f8d20b3634388ca10277834a724749515e1344c54f1de584a185b28240839272474908212b21442fd1115e2824f84702a29a5989892129a4e4a08af30a5848320e1a4484868ca07136c658bd90f1b64a840c711fc458bd2d20cb1ce4a83509a9084184219e2fc2fd0310332c6183f88597e7385f90d13e30c838cf1961c5192041c41a4953524145e95517e7785e8e71661ce65834a0e2065f93b10e32aba12122c4187f04bcdb5745e93b24630c574cb20e43c7791d204a72942943d87789a22c5386a95612a339050fe23c5a4970972f4578110a51142085e842194590fa0591022f4a18bf294988cb27612e538204a51de55850487a1650c2c89f14e4384b82a2061a8598bf0fa4c41a8450ca828989aa0e25b94918d54413d42c205430425447794119e09a1a4652945b8679aa14e3545f98502a9d8be9950fe1f45e94d16e4742d0970d41c44501d14e2fc168350b6289491569085b91e0e2ac84151412a408ba071574c505985989397a27c27cef2763546185e99e10e5f83e8b344414e3392e0d62d81c99640822c6b0a73bc5108b10221c830418bf0e64ac9b91121e33c42ccb1de4bc598672045946b08a27c6308e1651445f09e9de25cc28670b60c6658bd164a50971941345396e2bc294779563142e81111e1043887a08b144438a518627c2683121a0345987b0c60a2ae8590438972225298d06a302328450a231a7388f1163141e8e2104b90354db1de5551103a0b41e88f0a31142686516e18cae90d1665642e8814544f4164bd2ca43c5b8af1112fcaa8c31ae17e20c868d732c4847d02a23c8a85d0ca314e1)))))))
(br 112
(br 78
(k 9 22 0xa2a4241420ca1a06658a321e15a7795915544c32c20aa495a97850ccb0cb35c8b07915a1084086b20653c3c8871c644c7785694622c7b1910ad5145751933a282578351de2948a96546c4649f09f19e32cb70a136c0ae248818878d62bc4188a28aa483d88d16c524250821265681a44589240c2588d21c99840c7d10e24c068ad28c4143e83488a194db1490d42b4819551962328b91322a0d4414ef2524b45395d4148b94f2264ec9b9330aa0d45292928a4b4cf0ad14659452915724810cb0ad50d715840e634857469206514ac8790db2849b919166248248db16622d491610d4b8832d19484308ad23c2c24844551928a248408724ecbc9910491044984a48114432c1529203ca8a249422ca30a1a1331468188989b43c32ce306935c4cc519de12732c4087914aaa84f83c9b61a4b70d71193bc1295a0d74642b4c325a40c6d8411c632c8994f2da434caa4220a6483d9421b610221a3bc208651e43086946cac850a522c2969215154d0b72e628cdb27e46c249de4bc9588999e2e623c4d8cf0ef53d1512929ecc86d92710530d4912b59440d330ef0b494e6da1619e1d4599592265553707d294414575172562dc4599611e12d36c82ad251c9192b1174cc49caf12728ce3095a0a29e4ac9996536c6792f14a8787186da5626c6584095a0d6228351731d4679b529e44c9696d48511)
(br 36
(k 9 34 0x14e2c26591b10f20c59820d6142c29d0308136c40cef574288c48c22ba4684088d2220681110d10258519294106234778bf2062bc308bd08e054088a72958d0ca1044785d2921a403bcbf19e29c2d867195452aa11549276164358a49066a4458cb0a5067514719552862765f8cb14e35c811492bc5e9192b4272514610695743c89f23262829d6110649c559110f64ec998974f438d2923a534cc9211894643490214aa2841292174868b718a1942424097a1e8aa88c852902184518d716618656aba14c328690529968284129223c9c88d079314750cb1f42c26287d3241463e9614541551a49e9593148691d05a0542c9b10ba08ba7a349992ba2dc8685904b1e41e42d12b01411a9eace1b62685e882564015050450554508d91a1a8ae8b72261e482b3a08f575110bd0b736c67881996584a508891617aa487a0c5574a316110d235150a51c65241e91b1464f54d0690b256806b45c4514e9e85988f20625c4f8959de6c43d95d2366045295104514c71a0a6b451479082a8ac683d90544c27a658a71171ed1102e91e8a81154525655425ca52226d89e97a27a2b4a32042f48695530a14c208db23a534a4867a0a3e9420695545b81105221e2c8652b2654a285d08252425ea491a0f2828c911e0cb14640a220cb294bd18a1f46a4ac869222584a295545455)
(k 9 40 0x11a0a191a33cc9867196a289724e09592f4154535c114655050ea49c85afe25e818ab524d2865b022dc1d51117a5689091146c2b488b126740455148d4e415a3a8228cb0ea38c939951462ac8890d524ceaba272d48a4a9a019d050d636c8119e2ad4925e25ca68af10e6248d8413222dc3d01e9028c96508d99e19ea6881996102888250bf38c6d85ea722dca294a06546c4387507a0d4348bd1964bc2351128a2dcc50aa83d4448291914623cce85ea722341a8fa1110af38c338a721e17e074958351c626c8c9de33c2ba7791906a5b88c9b65284d11e2062946d9551c619636c4596d4a4999712422ba5e91d1d40945d0ac86352f06d88a8d8cb05a1354d0db38c95840a7a0d482942105450bd1f45146511b17940c4587d0ca14a5e90528a35c478ef4e41b62f4a2a7232cc5077a722f28891a3c811e5092b2263c9373524cc9092f27a6748c94d1561944096503d8b72849c8650db0b743c3282107e2c824c794cc535210751968c89c8790525185085919ca50558aa9028887a142188618ba0174bd10e5645f97124224c4f8a706a294796254529296850840ca112b0fe7797921638c6d87788f13e36c719464cc5fa221de20435226434c4894b525149c9190ca235152c21892724690b1c60c4b083d16e2846599230c678671c636d452b20c4108350ba24c9d94326622c8d92d29a4441c8751962ac5143bcbf35233c6d9130ad4bca691b1962ac439191840fe349110d65646d8cb0ea5389f1550bf1ec4186714e32ca50cb41420a2fc8108d2b45b04991a2942d89f14e4143284a0e611a4990d0be11c33887156208a48a211a20c2948128c294b70b714e14e659552221b6148a9b222346b89c97e514208530ba23c7911b196444c522a12d2728a97d3aa6b48694121e5248e94d0ea414aa85e8c23e8678e332455)))
(br 100
(br 78
(k 9 32 0x3bc5386b10e2fc5790324228c4349894113b2664a55507b40c8785f946184578c29422485ba5a131125650e3414678a093125248c8d9070c242c8c89ba0a1cc4d85f1554cc578248ea39c6792725a1691256501a092519962063bc1c8af2520cb584b486114243c67aca39c96a5e25e2c21f42c8358778fa228411861e41a88d17221c4904a1547392d5142dc1c8a120621a8792a22c919272322e44088307e17c545071ec2dd2f1554b4b694106717b12d5548b9410e6414b721e7188295e1c64380699628c14141c9519643c9693e1de6782dd210fa5c4308792665b46594125e2aa5198539c1a41450d2624b46791910d0d5650cb0a12dd4553420c2548d89b01a7790717e28c979410c2092658cf0b227c8f082a3620626c5150b29a33c738e08aa49ccb077a425b8791610945183097208a5096d1214b40cc3c8778d62565188329e4c55d14d11e2c850a1a10525e2293114639d6506a41c2110321a4c515026c630bf21ce30f62d28387192e10e9786596e23c45c8b090b824642d88f11a1e49f1262bc4844d85f96d22e9b861521464108511175c4a79550bf23240890a5e2828395139c20e4fc815e42044fa620738827187d2265e4af8af12623c4090727687873853a424ac5ad2706592a40c238631164b9130952dc3988f21e8588192730cd5)
(br 36
(k 9 36 0x9a554505152ca22c3884590631439cbf07127c6784f9de18614e818f613e33c838711cc3bc6296e16d3547d11e13e25e4750327c7183512710e8b93d32c1fc3da2a54c868b490746c45d0b10b23c27cb70e34cc45c439052622dc8594d44c4ad730e309f1c48692129a4b8659310e34853b1172cc0e249c9daaa3147d06920e2f8538e307e23c4687113e39885846c978f60e25ba761f4ef0d520607127d0730c2dd0f09f09f4bc6594610e0e22a84119d1462dc21c4145421ca1b121d46255f1654648b82aa9a2a2ca8a88a24849e8b289eaaa65428d2116e4dd5d023493981704868690a25455d35457c57c208e620c9987116e40ca68ef13e2cc9ea620b7504988fa7392a2061f428838a0e0823c88f146184b905b8e24841a4b293e204478cb51425412a3aa0612a3e88f0e32dc40d1519e514ab09f0f442c25ec49ce2829390f1053bc104b707d41c5588794612a45475141044188348a21de5854d0411e49c83a8c213e6797a15d1ce4341cd5322a4dc5449e88f0cb4c47115d5848788a9c62ac474c316120e8185b90717c574ef2542681a53b05a0be2e90727a2f48b92931433c575171863bd0501042f86957495045aba7383519e3bcc295527aa686293d06a534308228e21e83082290b1de0ba628d20d27182e98613e2dc8d0e20822f83529a39c8aa8a0713144797220a0e3514b71de2263899d29a104838951ce3e94207d3143c9212aa39c234d50ea2f4af)
(br 30
(k 5 9 0x17a2e54518a6c4a69050c51f48a84090240cbc84110e614b08e36b4d5)
(br 60
(k 8 28 0x1310b61cc5190d28a33c7388f1c61148781cc5192a25c4389888d26c3f84aa1e5147107108a9ce22a9c92a16ea290508d1d433c8f07114440cc515e32d711310841c43d9720e7594aa838ae24f4b694520aa684a89f15e40cb490f2662343ea0e03f9ce40c7128a2bc518b93542e43bc738cf28a4b4658e2c281f551151314610950551ce254d50b2084b8877a625145388d20409f4c4950fa164bd0d521640c8b9371dec187b11e25c5f8c529e4ac5392a2f4d48810421648e9052da4f4c294548440c9886a90229c9685527a4145787518a614315210a21845d)
(k 9 32 0x288710ba7789512e614b28710b75544f8fa2fc45c879c621c5782f47d1de2bd031610b71960fa8190f2d24a82131440cc32421de4bc228859961de6188d95e53459865a065087791e17a30ca301f49383f99624c71254108612ca28507050a0a4749696e1f4618e329a2fcd8a8a594aa97923210428941262164ae9150e20342fe3890f2546908d94d2ca40c518cb4141742dc7d11e4c438a8a67853414495154190711462aa869720712842e88b30a5c42c94d362414908bd22a2547502fc16d550fe4eccb15629c254ef10730c27d0f0cb20e38ca30cb2a29788299e1d433d450a32e45511e2848105082788b314408b317e28c6107141cd887512a2061a96516533c8a91a0c3196136719070711a48c89b8a6a064145585f4c41746591b14e3992a1d40954c4678ba5e8b90c40fe19649c778931c41a8ab0b61333bd53254b2838c9515627d050ef5145188f0ea2bc1848d0ef43c9e86590d1c65144797e1031053bc9511e2bc9898607797a4d8af13e2ac478a320e0c48a9650ea678309729c80a32044ec1450d2062cc8b8e20a355459d3125ea692a2a98514d5141ecb91151d42fd3927a0c2084a28b70821c41891a0ea509652427385f85188686920622c389ce4688b89d84694657c4f8c0a2e136b89410b3464e720427d130434552e48b9612568384690e1ce4c438859174434252b2146908af08d30c1f4c509b93139d0b196254d5)))))
(br 80
(br 78
(k 9 29 0x10221a3d84536c204d73321b62c88d90f4ac1466b966102538ef16eaa88112e4fc4787124e46c918e71c613316e96927246839650a71270a629c7b21e104858e714d03488214c51a6225a718c308e41cb71315b4398af36c0d25954f32a6845590f146204d70db13f1ae4ec818779869890721e222aca5603c85a38c5190f15653c5947d0e61d4499b640c1c6888ef4ac53cd72b2a88839594344346d88f216186518d75249516111e1c46b8e71c690820e6d92a12a518450e31245580f4751565951b2b20858506d8b70fa35c4690b1ec2dd2b51440c18d452b425e16e8b8e32542dd2128a1ae598e721a1f44d88b2062bccb00795354524210414d8524e3d92b1960825688a5643891104628ccf028c9312a6b8ab22e36c658958959de5b86da2240c46c3c88b15a32ccf06196e49c818cf24632cb290b5343bce70ab11a5781e4444413bc22ccb04144c3bc810d725414c8d9b63d83d8cb14648c8b86721e4ace30db23c1863bd111b653a0a04144c829432162264995911e4442b4631560d719c918ab14e5182f96e14635c9b9ce1ac1c4951c622e2bc3e8731ce28c5999619e868779070fa29c478ad28642c4a89b15e8184a84a8ea08e818778b608e204450ad0e62c881a8a5949190d30d15)
(br 60
(br 136
(k 9 34 0x8a1745ed7b1ae36c479290b4998270e622c2682115a174c69210a50ec4a49f0a51640a54f494b4ade87193d05905a3f87d4144a5ad1215f41fc858c6a0a5e895aca129b508312e2481f42527a5c82285d2048e82547b0899de20c6190b25629e9b9070a63983b0a716e7189b0c31ae3885d09519c14a3d902106484718812166586d9a516961533036d4f2546587111627c948cf09a2046190b1361745e91e09316e2f4ca92f0ce4a88f28c294b9053c2d254959ad13617467895902b2a5a2faa482624aa361cc9189720a2364982991e2369e88b07320424cb914f27c12a6da0e40c54c829ce26c67827d2910346ccb15511e41cc312312a0e63a97a22e36c4ab2a08120a618b919671840aca0678e2948a796e4f44a88b0f646c5a4a9a0620e408178e642c33ce712113e42ccb1270fe43ce329425c478b71162f4294252b409f09e3f88121e2f4752d26d48589705e5342492113622c388252ca2b44d57431ea791727648c8e92d27e554a18bd94f27e2d28ba6e1de57422877b0651877aa629e5452b12b4cc27e5450524e39c85a9229e4a591094a5e574a4a0e2ba28c6187120a5c86589497aac87791738d15)
(br 138
(k 6 17 0x9784a4bd05f204c89a13bc8b8cf1d41d5030bd1a47195a1022f44508127c3890d0868bd4a48595128a0d4cb05d0c61a45e87f2621341ccad1244a959)
(br 166
(k 8 29 0x30a5e8c31852ca5e8d24a8cb07d1c4088190620921184a84a0b42685444516424c3504219622612a2f44a499b0a59c5446da1a49daf41ce29212625288688397a2e82483505a208408cb0c20c42084d06a654b29360ba236a2a0a2622ce96aaa28c0920d4a5216524349552b49e8aa85d13628c8295d15a3a815e2dcad1b62ba8386da1a1026782497a52841083b1a4a84d0fa1742f4575070462987507504513c9b1815542b439ccb4149e817a5b9070e23983b1360ea5684a10214a5ba5a30a5c85e90528d8306908a1de252564b392f2266d4b28c2a8a8394a26ea4883aaa2ba868a2a160a690829e3bc81254898a34c4514868952624845e88688aa884a82d10455481a7a1550d4751451341d4348ba14a568a493d28a828f6030c659366143d85e9ae2e4450824c4348ad0faa295912a5556d)
(k 9 26 0x1171c657cb692b35a4f4518cf0196128c3206ac955159524a893123a2e84d05a0d43e95d11b0630b21144d8cb2dc818e72959d07d23a4a8a2886b4a8386280d29234881038d0d114ca8812da5549888f10b0a51ec4d88591e1c6778228fe4ac1147d10d08d97a29e8688a4a4b707b16e18c9582f465859294238b709a08a3e90d12507077a5e57c9493d1c44f50510d4c446c23c51cb75cc9190b14e45c718cf0a525e634cb15f22e2f44d0bd40c19e22a3a12b1750513d39d215144844342dd1b1de38c388a551420c4d8b608a3f848430c455149895521a478868bd3028384a117174ac8a71b64145cc4919e23a818b69cea29b509a20a3ea42594aa9ad01a1a8c694604920ac692a17a1511244ad2129438c349514147396527e33ac08049216441962289b3025948ba1a1912942112b0bd54471867895aa28185caca216e09290b945c30e95b0264443c7199514690a7a1292955512128a4a42509aaeb1202d5645293718a2e4322624714a42953119e6843488117a0bd1c66d4178ef0c61f436d2925e60d89256204a493114aa28a74b4102aa8ea0470be20cef2aa40c2c84b0bd1964589b0a51cc4794909a1de524578ba0cf0fe5284d2041fc4189711e414750751a4ad))))
(br 36
(br 138
(k 8 24 0x2a2778ba714d88cb11e42c5b88d1143f82f0a659c398410e225e2a24dc53d31444aa90715623689861aa652435c9bace434951b12163bc618bd097a2283ab210b4ac479171de8287787796e48c3887b11e32c11a95a060a66185e94511e32c86ab22b22664a9171450d25645c8732ba97897a3a12a9b877a521021aa0e196444518b9156564478c323685822e6b9672545e88b9964a432c778d633c2f02dc6917a5644f88d1461fc95105610ef20a4345c94f2061c43f87d22e18645c9f166204519c60c308d9ae829022cc2c8408d6104418970e25681cc6b91a2dc4f8348ba2f415)
(br 162
(k 8 20 0x779430b619c3bc810a620c23c7f0b217a3088d0cb23636c39c0d5072560bc6792e0f64688b15919c2566d93b16619c5590f1de718fa08b93e33ccb1c42f45b8ab11a568348711c62dc484ad17a618b929a71a522f5071614f436c8b0c21644ec8d0e72043384698613d2dc3099e1614bc9e8e217a5688988993e204318ad1166584ac810ad5753103bd8926e2b46789f2dc8184b8cf32c50c1fc2f39c43d59484a502f9ae19c32ce70e630c5589592e0a6234a682b2663d8a19b61967187393e2522f44f96e0471fc558e31b65643589f12e1f43d9de21611ca18571861cc4589f1b61ec2f53d0bd14c6584696e47a0a1962dc5688d10457414e2dd3d13e32c1752f2fa474525591a45650d2261642dd211ae4a4c5)
(br 174
(k 9 24 0xd29de16e358aca0e42c5650f046a069e83f9ce20e0d65e95911a0b86594e2263d81c5591075bc1d8e71de2f4859430cb1ec41cc312f15a338658ef2dc4f159196718b7838d3d25650c8696f0e3654b712941c6856513d614ce959159534db24e6142f8ef30239d8921e434da8625172beaa94912726eca8ceaca17a1b63da9a12719648d8929242c7788d26e4ac9889eac2d088d94d30c4f424e418d213c5e87b2dc1a4839210cb4f4c48ab0be30c298ef1c6478306aa9b648ca491320e11a2c8b495614c0e287a561ce4ad3d0c2a56655210cb38c1c62c9652aa4acc3063c7b11e39871082164528fe888ca8ce94a36c978bd21a5241c62ca9a0b44846927aac92a0a511a1652927a50c2084d17a2543082629d92919627a229490410fe524bd1311356122634890ab26281cca98c19862dc204bd10753421e4098913b555610b7614614ab1c60e62092a4a4269590422b45c9461131963f85596e63435d292420d2778a192146c0e6c48ef27e7185b8399ae27c919372425247792b1c687838c6da1e484778bd0e31348f0168e619c7184b17217cac8bd18a518254e353505)
(k 9 31 0x20c35852830c3094a5347184f0fa5b8b34842c8629160fa1ac2ca0e5b40594f4a894d2621343e9b6b2812e6d84f0e622c269076948987d554164670db10b4f46790214c1160d6408458c2528cf0fa6589084f23c2084f88b1741ec4bc9f5248688886bada5e814c9511e0d25b9130129094f25625ca49071894349491107ac685e8fe20a4691d27a12a41c8b8bd08a2ac5b91b2a26941098923a4f48890d5942dc8d91705a43ca183130a1148e93d20e4449490d55425c4190732a0b4a8931226554468e32ca4348287192a52838d590be444108b90fe114a30308468a70be6da222f44a90d13e024109293141844d07b0c2254868b911e0f6828564956249483d97a1cc108b207311b0a71ae624a693713e398718d232c9509617c2283d6340bca50cb1468893d20e4081a00753123a33c90b1a069292220d2478a3121234b69ad1211592ac474693142948891330a28ca688112a8389085a1341a53d0fa3882044b87f19e2f46149ea9a4748294a23c2e87111a56845882832c2aca319e44447845634258ad1864087118d314088c68c21340d05a31a594aa90512a15a9e94a2420f48282d09a2f55922e1f435))))
(k 9 31 0x13c2dc2b44f26c4acd707f2f417c6b0244a54d06b164b687b1b62e40b71144d8631c425c5912919c819a116622c5e83bcc293d4a4ad083a526594a15a0718fe8394a6542985d1061f45cc9685d2521f4b70a52166587308d23c5c87b00ab0836c36c529c62285297a6542b85b8e61f4468d20ef1645e8450d411430c33294a8a42d130fa1745b8ae8d252555035c558fe624398e32b422c8f1212343e84784f0fa32c5e8ba1292f4aa84522e5343f96e1de0529086a0d26d877a925750505d06a1f4a3077897aba5348ba522945750d0471746583d129196968719292cc348bd1d411428a60cdb0fa5b432cbd6243d8b71460d56507112e0fcb493324243c3f87307f32c5785ec958a30a32acb49216249b96e5b44784f06a4a85e84f25e2924788d08b32c4a98a1a518560ca51b62d21d460cdb2a64bc255a54b424c4b8f625214a25d614f42d25286a07b29445052a5a6544ba5623429a528fe31aa88558b094a8e97d1215b466423d2d11b2948e96d0f60f4c6aca0e30952ac4848b1360f630c4593b21e47a5a46c3387f1610346349eada5f44b95106907b1641ccbd2624bc3d3142540a47527a65446896aca5b4818631661ec5e84516508ac68192525187384192911e1f4399132dc3d84996622c6147f11a25a6190307a634b6aaa0c28958e34858d13b36c8188d22e44c9fac24f45f4a68b26f42f5312ca2daa895508d11e3a87d12a8284c4c527a3bc4b8cb19e7547390726e254828e32aaa49ae16c948e311a0ce3983f996634b48350d607f255130d7484484ab0960f4168aa88a1663d8cf12130c268ad17a26c43c1ec4ba421fca50cf32a32c47a5e0279ae2ac950f630c5e94604992a2347324638c23c69136294618cf01b40c18ccb0a522c1ccbd12125d0512b22e4156557511))))
(br 136
(br 36
(k 8 27 0x4e48d0aa98d36c8283eada4142355529a1ac3c8751fc5507565438cbd8a359462820a3f91a0682aa5e07927e4bc629b6415bd06d8aa87a9220ad283f8632266b45988b1de315851ad0f452808a3c90f0eaa4851a0a4e86284388d4542fd050fe4782342287521e2c8a31c423c3550f14e0f23f83f95617e33c7394a11e82816c4389f17e4143d91723436c9d0e21ac630db0ea18ca303a8711fc4789d0721463182891a0c6228828b21235e44795526245c2fce708713e4ace35ed030e321e4acb306da1e1662947f0ce0ea5184148d23c1d5853bd5d04ba0a11e11e4692f0ea4f8a51660f44188a90527427d070e2998538778d71064cc898399b6468ab15e4143587113a28cc28c51041de5284589733ca48d715e14a828a3266034598db18a0f53d)
(br 89
(k 2 1 0xcf36ce7)
(br 60
(k 8 24 0xa312625c4f83a91e19c3d85686ae094f18d08a22a5689b23415482a660fe6a91d25a0eaa693d262859230bf40c4393725630c678679aa2aa4f88aa660cf4ad051ce1b61aac1a0e1b613a82a2e0bf6348b06d9037548e89d4bc9ea921311aa28c2284d11e1f48388127aa48711164b56509f117524ca9bd105274a792b20e292568d525a1c50f1c10831546a94d20a47499965294302d286a821c4528c5449f0628a93d0e3294a683aa5a0b24585188f1aa1ec810aaa5a8784595a08a06b0a25e3544688394a50cb29551071de618a72362f673897a2e1ce21c4f9c61aa4585f8c30bf5553d07f1aa6b8528d741427c8288f08f3bc9d07106b1ae3f86a91e6d86d83893e30c4e8ad0bf354228738d612630c438d535ca304f82b9de5288f10e2046b95f20a1025192f0ea39c678479b65346a90743d5d)
(k 9 26 0x2505b1334154922e27c30653c2c93336c898ea1c423c20ca319e44c829172caae836d150fa45cc6b5a0ef36d0f0cf0e24582ba33af63bc5187522e22c5387b266528468d50b683da0a98882b1a4086b5151c4898a09ad28c5b49c88a22694828dad4b44150f1ad6545b55117b4f4a6853ca307b27c4daaa1551464f48790222641dad25e1024688b20a1aca516d3141fc27c024a315626c8993321e2948108a10427d0511a3a8458ef2b4504a693a24e6b48155435483b2a1ac12840a0a32ace917081584998aa92b1365bc939335f47546a9950ea4556d13320a1fc590822665b44f88b2a27545b5ad1075f429d551364685f8ef31a0a2518c31164e81ed17256878164630ea3548b97d32a4cc6189d21e5686d871946a68a792b314082b693f2b64cc3558d32a2752f0c54f5490c308133c10227c5b2fc295051030e72fca30712be5244788b08a91a619de1de4ac519ae05f204718bf0811466a93d0a35542083a8ab1c4a690536c16c2c88d14e25c8b88b2742be7792f20a5241ac8d0a31d46d86b91e2566a897a0e87aba2a985))))
(br 160
(k 9 29 0x3eb029d8fa8a8bf15620e3ab622bc96820ac22ba9784d33a3122c81e91513a5742688a52428d4d0248e2a283eaca02128c388ca0e24093d0490584811544e9461041283d15e24cc4a0a20a39c5792d09a4f41c57b10e0ca2087f07a094a284921a23caa81a099892595072360a4a2a289052aa51420ac22048d041ca3154ae86520a5949685915e1053918a21a0a3154515071071464e883aba20e3153902a9ce0aa8388a0929e8e230240849ac20b2968145055341e94a08a8822c92f1464f41040d0410941652b36a0b40881d0596645284528a41411445b0a0ea1c44b88f1ae5149d1034c41e82110213a5795a14557440d490d72ac27c7511e26c4b8af14610e4bcad02522c2bcb30a51143e81550717e35c154e712e5a41f4a315e8685687d0f4c28813542722a8492ca3144144588a0fa3892d0b3164146778a2862a72838388b33123bce70924f4a69052941d41d03388a2bc968750fa08a2bc968ef1ed6109d1b6478aa90552411b414d68424085188394a2bc4b88f1160743a8810e7094d50730e226c4188191623c6b93f03a1166a8518ea19e4e8458ef20a2054510552440caf2b461)
(br 152
(k 8 22 0x15a1ce408511730db5248f13a0a224836ce719e28a14436c7f10220c8f040a5e568c540c3bc829031b699873a5211b4cc86a76292434af0818ad24e9784797e35cb28af04691e9c8e31ce2d92d08688d1c614c7f0b6464a692907a53c389b627c59830a667391305b12642d3b0738a519e35c718b69683f8920c24a4af35423c498568e31064ac20ca7204204972762063bc498ab2fc2944906d9ce2fc719030ef44c9594915a2789391b2264b4d70632744e4204e71865241c8c513a1026a93e1ce35cb30499b64ec778ad4a4a3)
(br 86
(k 6 17 0x18103bc9358409e1ae8b8e70ce28c3a8d524c81105302948c20a2aa27788106238877882042106a18f210e2c8cf0a78f24781a8620f4810d611c459910811c42093940c3bcaf)
(br 156
(k 7 28 0x1c41d44ed432ce554358b30b24acdb07b38c5389999e5286511e2ba3bcc5028b3ab284ed290db5744d88b10e27c498093126a8518bf1aa8a88ca5e17e24c7d27aa894515e4b40f26a85538a146aa9171de0f2555150d522ac88a8a661a15458121e4b48294552410999)
(k 9 29 0x14d0db35a42c8b88f19e25c538d735450d0f2da4ac455292aa20624c1548f06a42c30c9b1ae3bc45d0f12e4ac948a71e4354611290a69de1e4308a74b4b293b206518818db14e35ca38872ce4ac8c92946c10b50d2d2465f450d5d07b434d29852ca5548d92939c29a23c6b9469e90510735a9484d22a42c8e989123604ae85198d40ca28c513b6142888a9454bc4bc4a51b1ae1ae8a91d6743128aaca1024a4a29ce20e1e8164c691d2666c5031ce28c8689210d674611c4a483e8d085fc7521a184a489b1d4678bf0f657471b5a63499902624a28aa0aa9488711d28a5289d94f20e39c4394525e614aeb221491448d0cf0bf9028390f25214440d3b1451844ece314635c1b6c68d712e1b649c9790309a194a323a738f215d144a490d1161c44b89f31202449086a52209aa21a51451426c8108b13c4789f1e439c97b1214627c7b13b0e4b68410499b623c408499464bd2927aa682895ea889d9652ba6741c4e701c8750794a497b06194ca96d11e252a2a9a2bc0656247140ca493a097a765248b90708f51461440aca146338c508135424c7d1840484111a1aa0e80db151514aa86a228210b30749d09320436cd52ca22c510d52ca454628a529a1043ea5a094274228e209f11a2285f8d711e3549189599e45c8103a38c5508704ea766d830aca8d829451146594208b312408a0ea33c211843f8c511a154cc833c0935a4148e955246594810519028d8308a4a0a2482888219e5944e9ad1c4514a490510728d850bf14611a679aa8184b481146534ca91d18a594829552521665291b04990308e2cc2482506628c7791b0d62a9052aa314154a5574c28410c40e23081d0621d446845d031de17e6b46a8e323a1d443a0e23c0aa478b310e1d4cf1ad36c40c878ef0f419e97a0a20a33d1b2042489a13a0c28391b2bd61)))))))))))
(br 162
(k 0 0 0x0)
(br 87
(br 54
(br 106
(k 9 33 0xc2818db0c944c8f9070950fe51d172a61927399910352423a5f86713654c3a9c60c244c8b92d33cbc82914912440c7913e2dc8889f91908caa26d84c8db0f28e85555122c1c6a8a720796b5170464db5443110f0b31448d1ad59450c738b319e23c4d88d1b644c4dd3923e3250325a0e314744467a0647c6b81fa2e25d490310fa4f814511664b908e91b21e2344a8290fa20cc8875196a8a1a2921512265549691d2064c8cf2360a43e8c24444d91f16eb886d8611924b43c82913e4449d0d71b638c5998916409b38c444db10621c4dca7156222518c90c25c91913a4b4b889321a1f44a88209b14440c8321a104649712722aa3a85c8e31ce1d41083112e4f88193a206658955042ccc304f8468d7444128831921b635cea8452924bc64915144144a32e42e8598822aa3a89d0c230c6592d12a988554b919e5649788722e2cc2e46117e30c6592d12a628584538c519e30c7185113636c4a9592525243c91a348292274678f235aa8a2210635c6911b43c46d851075f453c6d91a206d09191494541a5390db1f451d5915126418447cdb1868e84e85c9b618461a6213a4c48eae22a2868aaa82206629d22863249b93f15622c22622cb911e2648689894123a4ed7313e9385ca5e43c36d1f14341c32236d2711a41cd708d20c50c930868e311e25c9b91f21e20c459072e4a708d8e32e43c93321e4bc43937206172478830ca2068387193e1726b9715440db29c3ea4e4c4cb0818cb32432c81a4e4e81ecdb05f32c2d89d0a19966488b15641d1708191749c4599e12723a4e58f22a46cbc92f26e13739c8da0625c5050d20e2264dc990b635c498cf26c27c584bc8532623a88f10622c49c872762067184b831a4e6d92a12a41c4cc4723e5c418d0d11a33c6488330c38c26e6589798624c8f8cf30a5950309335c0c50d1073245549710d5044353110e629220d732c43c9d0c939d21)
(br 98
(k 9 29 0x27e488ad84889ca1a6589ca0e20e8d848aca1863c861a3e81841c488b8a72818b0a0a44855a2e12140d1112d2f432c489172e2484418873a44bc9c92720a504a98590c347c9d8932264a48b8871063253d1211f487841d2d232504a493725245c9f883947434419712221468788190d4e43e86497a21e40c9110520e7499e11213641c4e5370d21864789c8ae29c468969d220c33a0624c8b97121e21c950a08bd2244a8c313e284b708291b33ad6a7627c2298311a186399852be3244991f40ccc97129221c948b721e45d550918c7a2e484434a3117414aaa3609b2ca5546493f46d430a192a22ccb0cb24e414979432521ec5b87322225c9f1261214f48c8650fa33c4989f17a17a4888944cd70a309132c478e130a12433d3d2ea2367495510d44c949112cc22223448931282898a3136252868b31d221caa9722424a4a09310a228e30844b622469690527a13e4151108911e1748b149116348b28f212d47c4f92312149c9b9075d4504cb10d24423c2245b27a11443a725544444b4b28892aa4e486a0e47c8286799615647a0620e28cb90c319e599c60ab35c7197e10e2ac1265542b86511225487a76142559391c606a438a346c2c22847188917a4a51b10e51c9cb3a10d51cc30732aa4f849d3941421c3d8ab45c50c619614b42844f9390e3554175130e3236908a39134b44dc5084699261871a0a186272708a112e46d0f11345cb713b2820c34a4c912927c818a0a5a1c28789ead6252a38a0a2645d0707b1132dc6b89f0e324438c5589141c38c3991e05e29865050aaac2851a360f63e8bd03e96e28c468bd1565c84884890e46c498d720e25c8b8ab3221cc2e8b70c24853d0a327a23e8292116e45c8391b3851102353b40c2351710313e4991f24257c4c51309343c1e4a328e2dc23c4dd471124e4a989ba3e27c2247324244cc33a4ef)
(br 138
(k 9 31 0x4f8cf22e4dc36cb314340c3851f06a0cb27ce91994bc1f453a8e09f384891111d250c8310312f25a26c8c93b22e658e941c41c6d8952dc1844896525e48c86841ce9384a49290e92241a85135c2cc8189522e4a4aa9411b6224e70e9133384ef03bc7185311a489470ca8885901a5cc1a8893321c25c4988f22e28694930c70a8e6c4ce99910647428ea899e39ca4870a222544448e9de1864f8898fe26433a83a7e0f6598708ef20e186a887f13a7484f871a3a51d270e311e57c979232764a48991b28e58486a8620e4d87790516b4fc9d89523a0d48891b13226c5596e1466b84f84fc9f38c5550d16635ccb0ab13e1fc9494713257c6790d2462cc33ce11ce3bc81a2e5087497e2262cc312cc9112866d95321a1b64c867b5a52421a6b94913291877a0e20e7184895f40cb911b1665242650d19e48c83847a0635a41ce34e40b9a8e899b658470897a860f610e4787d2267785188916e5584899e0a25383e88a26c40c8b8b92c249c7094316e23677a6e0e71b616c910fe4a4398489720d43387d1461044b96616109946cef4443bc4d8ab11249c5b92322e44c7392f27c22e8d94719e12273a0e0ce1c26d97e059a06708ef2e227c5183514e1fca491130c07b21c4f8050d223c3ca7251c3a84517216c679711ce41848ca18e727e2ac9994b24452c98a0a122898bf0ba0ea4486d96e2223c94920e6b97a1c2083932658cf284488e70f213e4184191a10344d750e12a25049886a122265391510a2264c492908e1046795f24e53846d1323c1ce868832268c847d4f2325989d1032e42844e8b929e5b8104e72f444c839ae082296838e745c2347389d2fcc9)
(br 130
(k 8 26 0x19646c36d6713d45c43d531120964584f8c340c45d4908913677870a8e26e94836cd70d732d210ef0cb45c5591328e2645b0751960e64f9c61de48845cd70cb29228c4b8e3136265552cc27c11a22a3639ca48e30db45c36d210e12cc46d0333c509ae3a4349492324c46789516640ca087493e21e888509860cf084658ea262b285116125e4643085b9d221e8894138418467903222a3850498986464910651c235c99274444a88650b31443c84d03289916621d511f4244410d74c42649f09b2ac1f5490654a451d4106b932308268108fa3482e8328f2b884c89100a448b0a425e84bd0f0b335c4a8cb1c25f89b8d719e4a48b8b0a1e1969e8910b32647082655146420690aea2fc4c4c31de6489e82ccd70fa8b94909139c39d0309b36c244e12aa22e49c6d9de2323a83247b146194c309b2dc658309121e4748e311a25539)
(br 116
(k 6 30 0xa99ae8ba224eca38353125d51328247cbe90d25e4748d90f32a22c3d89311a30c30d0709d9863844583b09636c2891730a2244d87b12621c8d8993bc30ce709d2cc9e8cf17e2f45c845)
(br 50
(k 6 22 0x1449391b40c979391461226d86ba7e5c8b0a820e340cbf0c2aa23c93109b5c44786b9710a2658a89312f42450d0612324486594123219e8391723643c4d88f23a25a6b88d27a4e45f9c217a244c30cb25565)
(br 95
(k 0 0 0x0)
(br 156
(k 7 25 0x21a16639c869223bcb339cc92b227c9e91729226d5510d2dc2e49912a3a823a5caea6d8a09c621ab88648791862f44686a1929880914f4919171ce184348e323a555751324c4b888d12a3aa2204797a564b88b713255430aea33c8909e97a2348e8e33843244511932c6b965)
(k 9 29 0x17522e28c9b8ab01b46c7509b3bc1e88313e5084a91a2221424a88d12620c3e88b1841c90d2ca041d112548f1462dc1a85648f35a1748f5544f91d1c21e44188d27a05d23c4182d8ea2225b89f25440c23c5d19c3bdb508f0632dc4908312a08c4b86711615512e6d90f07620c8190711647847a221a82c8831c627d6506d8ef27a44487873252518359431de4794e5083844ea0622c8792108f3bc244708b71b63584910639c7b30c2840ea5b8109131ce27ca306b23c8d90f2e24a49e850aaa619851551224f4909b6184a096533a448509660ef2843bd3d21a14281886a5e0469de9e94146c27a248591ae1a4488a114c8c81a8a11664fc458c289223c6b883a2e082188738d71465b8790a224446d0d554c911b0ef0a144c539232a2166aa90732414d0311b4442d88713a26c288912ca38c6d93206312a48861893a0e20c9083f95635c5984ea2e21a12a5593e26ea1840d2738c1ec50c9924e38c488ab07f27c909b625e59c2551708241c8688310d27c264e32dc13e318b71c605e3f82da0e2756528409549c9790718c4c8720ea448ba93b27a2cc8b8b71ae648222264db25e2ac1c8a71162544449113727ca08ea5949093616636d1910d0e303192a2dc44a3a244918c311e2ac474830750d43d82509511736cd7192509412425c45949d384cb0c905d4f4ac9192922b2889410db16e968839113842345b9120ab21a38ca12364c84c8921924f47188d15622424859932505030991cccf081a7a27a6b84dc8f46c3087b1460d4599710149ae888a71061cc4f9511925e8c28c4aae1a4438778f21043090d2925c430d513321441c9410922283bd6123647c444b78c923a2864758524e51c4484897a40d3d0d6932b4888a821ad284a086a25aa484a446d1113e6d8888888a652ca0931142184e084127621cef2466b445c88a262368194911226d5511b38c156678649de35c4d8e341c44c50d55434b9)))))))))
(br 78
(br 74
(k 8 31 0x920d22423bcad20636c1295925a124289310b2284c3039c35cb7284750fa1645686a0873843ca221032b49685121a48838436c911de0f22c8350fe2dc22a708ea618490b6478908ef09227c2d88920c504670aa841cad1a4c324c1ace902387930c518930e625c419191ae1c62d9aa08935c4f8d51c2244ab0d71553849b2aa8b92121a23c5197f20611c328610651fc384730fa15a418568f215c28c751b61442c240c9792220627c8393738c18d171172dca489b266485110e311f245710ad16e6b83a8d72ac1844911715a1a85b91310e13e385033a426218491018c390c316491091184c1aaa4ecb8848a2e35c4c49b11f2ac4b8732921ae3491916e484d50439b61fc5b93720e10e8190d2424bc559426583bc879861863a8a11d226c4996610e2b4bf)
(br 109
(k 8 27 0x43c610d70653a45f8d55058528e2642dd712622241d4a10b928c3543290f2e248827cd50ca23c228751862dc1d4b921e4a44c9511122847f0691222e487889142468a09360e91ae658971367088d88296e4ecd694713e444988c3122664529de23e222719611d226c598b922e2623a4cf1ce2fc778584e935c5950f0cf22e1324449f1ae39c778709612ae54467a1e82898911355492dc778690c60d42c8650d629c4d94925e23c599110d732c719131865f4988659d235443d2d17e5b52112927650c9796529e1643e88f13611e46c3c8ca22a489470e11ae26c4795132a2cd4d0e11ae29c93951166554e909f2943850f16122a6181e54713e50c2c92929223c4c9551ae104890479c23a44c8a50b25b88a97221e5f852a621d2385211612850d)
(k 9 25 0x6191510645c978ad08694267897a0a50c244a513612233d85051aaa4c82b4cf38c2b57110510730ce704392233cb095113612451949354554e90e91465f8678e32e4534b690d25a39cca9851962fc52a421ce2a26a8a1a42384415270d541c679650454544c84c961434489922422d88925e41ca186b16e7096b1ce1ec41ce90b24c4414c90cf1c66a86a8fa1d2558869321c633c910490991fc5187907f3a4988910f60d625c7d0ad2e28b8554e112e48c8993115a1644505932430caf87d2e245c918cf26229a718c943421a3c8e9262418828592243841c271a0a3246aa42658899032e49f07f0a14542c8bf29a194285050bf2944487096e2442b4449512622944893e0b25c8ab30a26c12925a22859554488ab32416e2b4c32da434969130ca2fc2ca423a44c51b3bc065126488e10ea54c51820aaa3548284bce145c0ea70a922263986592321a08493a623bc4b8419231929093e2fc4d91b35c45c5fd2f09135c498a322633c385510d71d2444a195523433d0f11546452c6312921e4d8708a138c464a190d14226c6b9ce292778518cf20a40c7197220a2b46b859484264bf03fa42444618e328228c4f8830ea1f428951354b3)))
(br 72
(br 134
(k 9 32 0x1741b62cd1b17220e6492f19738c6b88386315636ccb4e4aa8975d4509650211d43c8e70d21f5752f22ccce89337a234e29b532a614b29a51923151d0954c452846975172034b295514a25425025232748658c51ae0b4468751c2544650b917a294991392621ae32d2f1de39c23c650a15442f4db172264aa9131d21e836c8eb1e1b630c628b639c035031510944e4b919225e0baa8b3a20e40d371272fa9889893e25eb29aa13911b0db40cacb1e25c2e82ea3e4bc9b8c90c91aa5eca88c50b68989c966c694b5042066484a87784aa6e9c9232266c45d4252f420e61ac204abc83a8b60c941ccb0ef08f16cdb1550754e4648e722632cb31c609397a2e96119641cd70ef2e4254e904f9926a83e85d11a5945e8b926427c654540ba085a12e21a430ca507250438c8d90f3848c86a9362ea4c83a9ae07522cc911914a598a89752e4084518b90f62643a97a09f17a14a6184a0749c89707a0d22685e9ce17a6b8890ba3245c81a1954d)
(br 94
(k 9 28 0x111083a2a186445051054e46494d0b645c2b4b31611511865348faa64fd2f0c348c3248311122c131454e728c39c4e51112e0ea979b608925a41ce71b6c290f23c1b625c9c91e6b85342518636d6506d9170693bc30d0711601a7389ba1e0d6568899ae4789b2540a8872253729e464ba93f25e47c838c91ae47847a2e206a688b96643c4984c84a90e13223cb305d4c425d4d1466d80f688a2a7787784c8a336c879072065346182a11e9e853d1523213c2e89520e0f4b088b9de28eca873b0a324cc851d755b49e90f0a69b66b888b6a3a84ec4d9de44c4e55128e26e2e8c907b12f4dcd70c95945186d8754c436d3d0e753425c28ce710e4a8829320a62cc7398643c5746c2768d92f1392224bc4451b30c4f89313628cc50598a98fa1d4818ad1753144d862a0e05e8b89ca6e0ea9e94d46c9f88333c12723e6d87793716633d0316145c28d1327e8a96d27a2761462cc9791f36c67923077a2228ca8a26ba80d02c84a5688287a1b645c438c915a41c36d4121e35c8f0250b6b282ccef0ef46c8988311648c1e8d71366284153925a738438ad0fa41c6b92d1ce4f4991851aea697210330c9e88195a4442d8871322cc8784491b3bc4984c91b2624b43588ca263840b51f05e49c7789536c19c8d93722eb0851c8f1de8381d48f18a5847794620e2b45199e52846c9c8e71150bc8b93710740c438832663847b29a1126183d94a2364a93f11312a2266b88a87a1f42c84aaca29a4e4a503d4141fd3322e2a24e41754d39c1d55923c16c49d4d10e3247094620e9188991b1c21fc8b86724649c8f88736cab)
(br 74
(k 8 28 0x11b24e47c4e53d11b31459d751122065991908939c354ad0db5c4419861b68789f0939b627e8f91926e1b6968e70ce28c819c618a9d86723a2b43f89f40c3291b08b11cb38a321e52c4b97510639c2da0e26c24e8195629625e0ea6249f18a28411c8d87f2c20d26298614e21c4f94a24e55844425385031c64ecba8358979c21aa4393f1034b498913057cd513e9392f2721e4478672063847f12e4644d9b61b6b899613e2ac9c8e118a41c2b90f1ce2b4d714d0db1aa04a8391b23a38d031031742d89f04720e518239ce20c4d8628a113e28cb30792b46c4ab1aea982066a86a91b294449371ae41c18c9f2322ac1e43e8891064d84f98a6590f0ae39d170a19c64b4509131b60871a42c85d1ce1e45987f0fa1865291e1d44d91b0ce45c4f8ab0c328c328d73bc27e718cb0719c28188d9ce1965589b1ae36d15)
(k 9 28 0x8a8cf40c192739aa2266b84d1064143e8a511213e3284595a11b324529661ae3a49184b19e628738cb1666186783385331433cad16619e8a86a9865d4e303d16638d0f0819861d43d8991ae44c8d8ab099324ef0a51664544d9b60ca18d504a88c521e474739591d235c9e85693d2824dccf0a89962e4a0a7e1e88b8c50e92942511d5d435c3554d2a22948e93d19e284db02513d1942e9c20ad33c6b96618a8c86287d1321745098914a968748991b622c8b9072620944394d2e431a3f88f0fa20c650ba1032b4cb11a4b4619aa226172718d718641d7514203d98632cba90f1ce938db0b627c23820ccb12622c3d8ab1aa45c2390e224a509b8e32a62344490f13e22ca5384384b31411ae224748531131173a49194132c9e8e310e62859991156094c48719c22729f88da9a1869885293e0343e8ad0ba8cb322060c6af95108e45cac85c93e284aa8e12328a84648791d2222b4a193709738c33d030ab1ec2386791a528969ce1c68a8678fe1c66287193e13e14a3289915a22e739aa1321aa629aeb8831498899354508c310e2cc38c46c9e8ab1c63543c8319866d88da0e5284c47d2327385295a2342e88ca2ad689b82e5992061728994714330c7193b314478b895a18a508db0ba35c8a8993bc59))))
(br 60
(br 138
(k 8 28 0x4c9de24c6b88b9964345c8bd0898e32e48b8cb36d492062f41a9071ce172679370ba44c7187195a2dc8684512a1264c85c9361c65085090d32c618fe20614936c4f92d21a44cb91326a844446ce92264ec9495a1b65e92d262b888906b90d19e5097d2520b41a8bf1b62242685d0ca2346a53938427c3f8b9132648564e30cb40c6197117e3a42d84c92a35c284ef1492226d89c89ba225e88910d17a7085e85ca06648a48db355330bd05e97235cef1511aa8185f8c319e32c6b8e71c644d31131434b888d12a1494449910d172648969c222432c30d03284a3)
(br 186
(k 9 32 0x3429691727a12c418d70c347427d0d0425093919e2fc144bd0b21342e88d15a2e452436ca982ea1a16c2548696e0fe32ce310330c32ca3136292779420425c85111b2f444c6d8923a8a8a0a12a35c9c85d3145257105112a6a836d5132246c145392e214a8c89f08f4b48991f23a16e8b830a1a74823c5e8899b63f8a99c6172af8c30db2dc8b8bf0721b64d83a9321422e89e97a1648388314a3a8a126e26c7191d2aa2fc618350ba7783135a1f4b288d04f91d40c6d85b9ae4e44689b17e2f4950a51ae2f42fc7d2fa0d4468b93a43a42e54911a6a832c6b91b1869b91f2263a49c8a5414206528ef17a4b47189b5c5110a4ab24488197132446ca98c311f22e2dc6d91d2aa0d48d8bf3bc678d709538c32cbe91d2aa2fc6b90701a094c28e31646d48d09525a6285d0b997a8689913d02d35c4f4c319e2948692d18a5082c84497a2348e94d06a4e449192414e111d11d2948c89b20a11e254d721a5c4468529d21ae6a866cc32b4254618db14a658618d50a14dc7393e18612a8e8ad2065c43e88d1aa718284c324e2e25690312e434ef0d512a5f8718cf12e40c9791b1ae5c46a8e931446c6b90d3842923a89f0e939c9e8709ae2fc6788195a19e629052f426c8185191b1aa568e702232c8292d32521)
(br 150
(k 7 23 0x16e294ca84a9866d4b89190ca30a5e8909122e235c9913626e70835d3709523c77852986164449710a5385551032fc4dccf0a526244450aca14a142659071464e4d689b11e5c44ca5231248433d032a636ca39311de2fcb882849530ca493938c5c8c911318632c839293145ba426b4e090313e20ca389b17e174268751c633c8c8c318a324528b92e2524d5)
(br 198
(k 9 22 0x1072849521a21a0cb2844512a4dc8d8a68a120e6194a15a6b89097a1741123a49887f1de30c5694a164434452921744c8ca2e4648c29312ca2e4a4849a1a45c678bd1ae628908db35460428452a525247490d0ca384628c917221a484d50a136c464bd4142c96d23a142b295708a2e44a45c87523a26c709211945948286522ca48a4aaa1312f4658a51425548e92a2aa868149212226a85c90514d5c4415291055b48e9591335542b549065254868d55bc3bc5e90d314730c90db484328b90b230aa691d0995942fd551c65245f4c50a51726a8484d52542946aa1a08f2f42885908a3844a8889aa3248688694218a35482a422ca6148e92121a718321b613b23cc31722865f8a194e1b63586d99e16e2e49b0ef41c48d172b628665825549242434e3236262614908e311a36c5089544c434778d53142b0ad2524348c91d3224cc918c912938488882a4224236ccb08f0e1254c316552430c86aaa15a2e44c8db38c6149c25)
(k 9 22 0x25e48c7091720e12a658e31552e236c0c4e90d5164228b921a4c432c5e99221a50a661212843a4d508a4a4868e117217236cbd0d53242f49095144c9892335c2f51b23a2b4508908d53241ae6d99622646d070ef1ce618778db61c254c50db2422da999c639b021ae12a6d90d2761c28e88e8db64c1848309551c568c90e127c978a390722236cbd30e0aca317b04aaaa434a115a3545c86b97a0a153486a8e1ae1b69090d17a17a485470e93846106d9d28e87186117a48c8c91d0ca354949321b63a4779370e939c9186a9c61aaac86aa664a498ae21174146a9071c26482e8d71de2f4294db0db254444990c9384508459961ce61851a0e146484869c623e1b6778c90db24ca993725e1de6192319638c54d0723a9986a8e93147352c4345c86d9423245689f0db2f43851f0db1424f4bd9ce18a4ccef11717a2886a8ef22ec887485113e28464a2620a294294cb20e2f49b8d54442e44f90d26c314869c61929888291d1aa192658e34844846487492a61a4e17951c749372aa1d2618a10ad146658bf0654c48e8aa97219638c3288d2e24745f8bd15a33c284991723a533075324628289aa0ad3a42f4c910d51c43474a623149e91d48503)))))
(br 36
(br 186
(br 144
(k 8 24 0x28261838c478a512e49d4122e568529962826b82894731418638d4723a33c38cb71b632d5902e89f44421ccb0d21f41750519e13433c8d0b729416e6bb1206335c52a3a0d22945b90518a618c48c31c60d4ad2842825697e1421427786920636c40cbf0c20d42dcd718a7484a8898db28625c6796e2cc618a32062b427c7f14a1591d54704a9ae3a4438b32060d45187514a3084a8c65e8e328c9d92f0ef2dc20cab0ad20a61861a3a2fc3d8cb1ae1968b8a38a22cc1d4630751a46d8818db292074748bf0d25e82245188d0821842c8ea0a844877a8e2f4a50ad0d4e10cf07513b46cef16e2fc2cd2f1ae20a658ab0cb1f42266b97a39cc90c90c92b4d5)
(k 9 28 0x12a0ab254cb2222344f8d70420c424e65a3a2dc9e88d0b735c32c7f0b241c6193d0fa1a433996538b3254569422a6678ac9121442dc6644a8cb294a68cf042144188d713ea08c288905698620649ccb2a622e4f8e716e13d2848f9b613e36cd71432cc2dc3e8bf3bc9555414245c950f630c6799913e1441a52d2324e45998a2a66a81a45320e1048c93927a2b4188bf19e314a08288c5224a89d21aa5c8c29920a5184b083e84d25a5c8ad041504108c31121de2887786232475036ccb294818e917e3bc6b87f0ba14a468a11863246649c98a709050d502e4632c24f5031c636c658c344450c468db19e2e46b94224e8b822c9917e3545c95a0cf0b24bc9692319630d031ce35c2e8db0fa144308955042e5190db010495504bc92d22e818392b22848902cc7524e164448619162fc8395a594e10bf0ad30c2c9de083206308779424bc8b8cb12a1f43a83a93e1a46a8b907d33c6b98aa48db264569070f62cc618a315627cc488f07d1125c8392b21ae30c47a2215a0d5050d212e264209920c2b28254890d2748264610843bc6b95917e30c9e8c91126285f8892820ce2b87d11e2ac3a89f0d23a4a502ac752b2604b084d0c60d4a89051045c8c90c42942249508b1123a85c9461ae748c31661a4584c914423c112529b611b224ef0c341c518ab06a324e12f411a1fc8b8e741c30c5317a38c1fcb729e1d41d48917e33c6b91908f1ae62874a721321a8265393241d4d50752e50d))
(br 130
(k 7 26 0x4c8cb2840d16633c5f8c52821ec1884d0a222c328b9112094912c692f161172a09592a228c9e8b32221a44a9212f42cd4911a1f4559121842f83509a194c08b90fa0245694d166754d29512620c4468951427487503f9420d41c9411161ec9e8bf0a65245e8510ca1d4748888fa228469c207a484c9)
(k 9 32 0x3493e3849788f2724f4329552262fc2c86316636c43852430223421226449512621443846111e2cc45869314284348cb072464988d72824a98904c49481a50aaa01a9c94d6341652aa1048c8cf0ca0f4289850342c8bf0592258d21a114e915907a1a87d0b707b4743388313e5643e83498a225852849885106229a9090d12a242284819312a24644a88d18a7482c8c52cc0f4e703d3bc21a449c2089484868869c21149e8592fc0f49088d1211843385930ca51210c318a2945f84114e2ac948b30a5184a493911e5448887a0d42289092a18a6b93d0fa5e8528d70952840f45e89f1ae0b42ea225443e88d111194709320892544c83519e5f4a693d17a544228e11422321069e931062254a523a484ad08698a3a8628114c52923e8750e9234568a12e40a11ac5f91310e624a687a4f4318a31660c45e8ad132234aa9213242a2434b9262504a48690625642085d15a1924692112a1d44c9aa10e5045e828e5b91238c9192f1ce36c65874a06908479320d4265110ef4c42c84a83390e12c184830fa1c6b28db1851643d8211320d41e88909a33c1964a88920616e2c8448693145989099e4f43194a5086d8b717e28c418cb139314d71990892065e9210ba708ca8939591de2ac329313a49c91906a5047089918517a44a920a11c63bc1c8830d23a427cd70821449517e10632c6b8a316638c3d8513144483024a942a48529c214a94aaa09506132c1a4c51060b22e8839d235c3145b99e0cb38c7d2845f86517a5047088a1213145585d29a2ccc48e71b635c6591120e2224c941012156504bd2921a4229311d45045e9720778b71962e561314c90e918a3245c8a53552d)))
(br 138
(k 8 28 0x1130bd19e3d88f1b61ccaa8cb23a3548689516c1cc670cb1ac990bd1a423c3bc5b8752722cc718cb16c3389b12a3e82d90611430c32c5b15a26ca48659664a45c84ca1a33ca10ef2aa4e4870a10b316e35c5b111114b88591aa2fc6d91a6dc3bc618d519650d030bd0ad254891c20a084a998d70752f4a899210e10324645c3d8b318cbf136166678690b332c5b8c30ef1ce35c618ab0d620c598870d21f4bd05f85d40c5e99214218c450cb17a474418b31ae3a4618b72543bc58495224354264bd1262349891d1964444d8451d26d84a9c23f8324630cb2cc938889de0fa7491927235c5b8bf0ca1326a86497a2b421c6b8451325c8509c60992f46b9b6076448234c9384a3)
(br 186
(br 144
(k 8 29 0x51c51c6d89325a684289710a11a4c30778ab284d70422cc50cbf0fa0952dcbd02e8ea35c4a84a11e1267190d1362ac5191b24617a818591665fc8b92f0b333c5f88b9ae2346d9c202ad1b1466b8e325e1d45d09a2cc2c8a131415a4a8c532c2b46b8cf17e22c4389322e054288832e20e45e82109a44c6d8e70fa1aa82534598870ae1f41a90d156276509052a651c6b83a97a48c2b5271532da4b4a690345c35ca308f4bc5f88199e1426582e9ce648618a11564349792d2c233c448c91968e816f1d4d711621c3bcc519e28c59903186234a1045ca1314226509ae33d470d71f45f97117a888568b317e46c2245f9de2f42b4e1294314254bd1ce32c5082d17e33c6d84d3a4254d5)
(k 9 25 0x509922dc718cf1b630c5f8bd0a12322344a94a22262850a1a11a17a3d90d192314e10ad1322f4b90a115a2e4419d20b3584869aa10318c5e8a50fa2846d8b91928285e821cb09325c50507538423cc511219e32c459422261969b9ae1425986b887594224a507520c1645ca3a19631452aaa0db2f46288323a3a43843bcad30c5b8889ce32c474a10cb1b66b8778c31b638c869612265992a0992f4629922822cc568c514a2342fc953547f0718d752c9186b8a114a6d8529ce2b464891886a3eb88bd9661c623c4c8c915a7781fcef25e39c628e91b63546497116648cc30ef0bf254b88b325e43435cdb44c48c8b82b98644cb897a5bc39c6d8e3226cf8a391d19235c9e812a8ba968986b9661c6a085b9ce226a88a58c53bc5ec3a8992e23845eca511e2e45ecd51929686d91312e5e891b3e604c998770c1ce3bc38cc317a9392f0d548cb88cb12f0993846a9614345a4bda2e0e721a23c5b8cf17a3246b89b19611e91a4e4dc9785e8ef17235452a0e1b68bb0e17b1b6778d523e48cb88bda1a1ce9789199624e8bb2621a2f4568db1aa4448b9612e2898b363432c354629072aa89886a2e226778568cb1321de5b8d519e39c75073a263bc659921921cca48db1aa6187788f95a0ec449070ef49c8c90d38d571170c944c6d84a81631428e89a1a0ef2b4e30e30842b46d97211a268628c90c62b48f09539c32c6293923a325650c30c316e15c479de39c448991963245c84aa1aaa8899171ce52836ce90b9504889aa0e33bd054cc5b0bf0d73145b87b19e4343bc1d4c51ae39c5b0891dea686197a15a598ea35c659611c65c45991d232084449391d25942688d36c05b156708391d220c898e71c6434599612544587d0d4161524ef21c1ce3e8d71b6554448a121a5c84a8cf16e2fc5e93212a2648e9031b62244394a2321de35d1f24644c8da0a0a111a818d723a4b48293d2326485c895354a3))
(br 150
(k 8 20 0x11e6b84a956474614ef050b0a535372e21424c93909543c30c478bf11232c32cab0db4e4a51965095314935c4d8cf17e194449411372f5270b707530c4d9492e22fd550750a1294818392822cc5f9390ca26ce309946438c879551de40c748a323a20c6b81d292484e11211561f43a8558b720e3a489106749712722fc9791724643c950b71de6b8529031d26588890328e242ce9712825249c9c620638c591392067089c8e92ccc50bd0cb2aa2fc5e8e111255c268650fa2c888a42504b889b4a42f4226a098a5c8628bd29a648658c32824c4648452422dc628b9119294d5)
(br 198
(k 9 28 0x6d9035b4be91d28232459a425c49c94d1d2554a48a485d384234a521a18a5e8d51322e43145e86a18a2ce52474aaa1c2ca9172e236c90919069414b290d2625345283a4831ae50844835c63384628bf1de21e738a530a28c569052f40ceb089c97e2342c8b7232384990391326a92a1393bc898412ca4146d8a31ae254524ad0c5224314e91aa2e4650e114a38c559231b644c628d51af264648b9262292434749052841de1aa6d89b9ae20a648b31c6232254e708a16e708978d752483a661de3a47191314235c5c87d0b332c3bcc955d7b116192246a49211b62f4558d521a292508a69054a42b46aa822e4435311313a41a49483a972384568a5095354254992e22aa4345f5c552428470a42196354c914d1b682a66c08324aa8e9142142949310c9234324d50a10fa5c8828e3294b88996051b1611232fc6148891944c6d850aca11aa083aa62246284aa931226434a092a2ce7088e9553a42b451d654bc53436c75414294438bf0b22cc8688323a1743287d11a2f44a8c90e1314898e91aa90839d6522e3bc9491d113614568c91661424a48694955461462a421b638c228cb1d255446a0a99ade828d72da20c3e88d1862fca091718a5244a8469c21b6b28650992f48e8b908298a748c9070b32614a4923196aa83290f24251c8e8b938c8684c8693552714912a12ac297117a29462965127474418b294d15a9785f99229212a508b91074bc868c909935450ce90d547ca30569429883a8bd11a828398e323a434628e70c09928d91111e35474a421aa3145e88d1325944a8b29c226c314cb08d2945f4989421722844c8c9414474db4cd030941426291325e384c494d0c636c314bd13218a3a8ad14d1852645695508a44c988e12942926290f21a2b4509551327485284ca1a6a8438a521e604a889905b444b29711c23249c919262554a68754143d)
(k 9 40 0x1112848b07f224c513202da7ab286db0a528750892a24c4b896527216c9e8c51c21f45287508a8282c992232314b316514a6a82da1a644558e31b61ec658c338a6853d33a4bc5554d2fa30ae082923a4a49c9952ca27a1d4094222778db1c232c5916533c990950a40951d0e128c3f8c888a5282942546432e5297129a5542d8ad25e43c8c8972524e4328210f6b08b0a1a4842b48d94d272464918ab1c636c678c319623cb88a517e25490a0a07a628830bd1a42b46291a2c26a8778485812aa3a9a909a59462869121234868e13241325e97220a554658d517236c7d10d4c41112543495543c5687b10e20c9e919262414468869aa1f4908b91214749c9d213d132129552324a49c9210f61946291d0872346a8a684d0ca4348e8292944186a9924c45c81a18a10f146022aa9931ae888c908b2b433caa8d7192414991551c62aa778db2ca93843cdb1ae314948ba0889ae4a8ce1287d10f1054845695523a04a598a692120a77835c2536d850a51928684a90d3a4a10a50b2ac25e90d225a5))))))))))
(br 115
(k 9 26 0x38c6a8a12365547493128e18ca190b0b30b6a1a4683908e42c31838972648890c926c1de6794a1723f822cb323c50c989652aa1944a94e21a6d85cabe2ac2ac324e32423a4978ef19e4c5270228b9544af90d2921b4458ef2ca1945294312a4b4558db41c4cd3d0b315a1fc8d8811422e44d8c903693650c7793d23621c61d3b20a538538ad13257c8a8ef26649ca092d29a2444fa162724848d89688359cc29052e20a54349122a28e4b50736c24419ce92721de8389f2165597a2860893548e8e922aaa8930f21aa4349f2a24844747109d4449790727a0fa474ab2624e421a9d8d50d526c38c9d216648398e92f4216448712b44ec5552313b44c988e313b1aa13e89aca24c3551d05523a8685593b25e2648e8490f24e4a5139099664bd1491392ba9392f1364ed050408aa649725f89388d04693d0e24c49d92125e4351314945496a8e20e238838b9096434918db25a46d5513d20e4348a94925e48496abe15ab8846a7211a8e84892f12d41c2453915a46c43829493ab625e5095726211ec992303522c968db14766c48d8b30652c6723a4d85694e1120d656889936434a4959272474b984b1fc20eb391327218c3688b2b6554c913120e126568569560e29c87913a5f84454712a59c49d532be62ca58a492d4cc8a88893929697862c9b4c49085f53d474454225391d244d0d3bcc3)
(br 119
(k 9 35 0x18b25c6b27cb921a1268387f04b56c4589b2ce29c25c8888d1162043e97713620c8e94342c9382b50522216cc38510c65c88d0ad2041d87317a1128689b14211357c9791e339272e61d220a9397e13e49d7705c87513a4c48f8a15544886559c28e23aa628e2fc4792a29626297819a565cc204e912f2549c88f0ad14b4bccdaa624e26d0d0892fca705c8ce57c4750d2942e42446b0b914a4585b2a62f42782d94e28457c8f41cc315714e47c969770ad11cb399b34e0ec8e95330e0ce2d83aa4e12c4742712f41c2785f1223d88f819d4b17e12627c471ac9585f8b62562fd070761724588391e172858a585b1ec4189713262827d2f23a15a2e44797a21a2f89b09f2fc4e9132cc28e20a8f92730c4e94b11f5542a82d8ea23c4b88314a4385689790e8d813862d274ac898752be0bc7486192b11351d0712647c8588a90e2b48d8972ac20a2ac988a123e2cca093315a1ec9728e41c4d862a4e5345388738c4ac8a817a8aac225630ca14bc4191d2a64e430c47a0e38c3850d29a17a8d88891b29ac284ac468ad2b25344593d282444c311e27c8e93923623a5985ea0a38c184730e2155750a120a448418b31c2528839572ac17a474958e323611d7514a20d271512664f4bf97113e5342850525c2cc8688aac2274c28ab2642649797e0a1122ae91b262584c291d2924842451112129423cbd1115c45c4a39391064c50d13923a51c474910e21e499314cf)
(br 103
(k 9 31 0x244c308720e29c4094211eb288694a15ca7897032ca510e388489892224e42a88312e8a87d20a0872844194927a23c86855272598511051242848106329c1424695a0621c85094711c14a618e321a204538f2a88274c314a2cc3a8fe13a2851f0a52ca434bf03f82a95a8a8a88ea2fc1cd310bf2342356508d4348f8a73241864348d15a11c3e91b0961ec558cb1162cca89aa1420ce4097a22a234a692d23a224a493d0d641c5084707225c2ccc90f21963f85297e3545391f28e2f49912b1b43a85712646ca108a0dad0871047a8e458551591e42245f0724746a9390a236c4f855c712c2b884f932132a78b30baa4219c5994a132294830712223e83699227a48c838c91324ac1883d88f18648c4c8a7a622944acb346c2d88389ca36a989693147c445130598ce25c2390718623c7109f3548e922628a080bcbd112234328a52444f89905ea72a983e94221c2f45095a14a8e8629472924844391d14e204e310527448462913354132c8a1a2fa20e2b4670d659cba89094223619cc5292256224b39491d44e45eab227c414ac93154c8f83149113a28852a3a0a15d50d25a0cb47c86853354c304e48292325e474892946191107d5449890d17a5f88284c98a64a4e14213329695a2a484a088929a5249c8ad1152268282b4c354c186ba92b21a23a505152922643e95925aa38599c620e22a5092d2ac414524869862ad2714720a4e4968e30aa2645584c9669e84e87d25a224a493d0d64e4b389959441c9e92b21a51ca511b1114ac6489113223c86848d572cc3c84f94a36c4bca711b14e2cc6591623649d3908f13946c8991123a43507314e1)
(br 89
(k 1 0 0xe3)
(br 131
(k 9 30 0xa509f49c504bd0fe17a7095514229c0d64b8a72b44bc2f56121c5845e8ad26c1f447d5f46c1d28d8951425349e92f57c869112461ac9693317c2d23a93317a1ac57c932b233a9792d1364796504d9722b44e8ca0e225c658ad0be2be4d88925a4ac8e94a17a5544e97713d57c19cad0ab21c3592d306474958c949c4bd7f14714157c8898317548ca989192b24c23c49b3e2b2bf8c18930735651d1474bc9693e2ca3848d92d1360b64a95529c136294b9089274434c910d2544784593e11e558ad17a2829397e2a624450493ab26049689347cc32862464344ec8d83aa462aa4b91113b2442f52f09f4ac1cd7f08f29c5cd0d09732427d1d18147c3a4bf30c284978f61fcc504789da5e4b48e9390572e4bf85592b27c4bca708d2565f8979532b4c30b09865e8afa3e1c43f94345447c5052325a1222e53908f17230ca515f52c2385ca3a32c558b292e5fc2e49f12323e4b42442d89f21a1443f95111224c8f8a10e2479590e147423d3d12e12a8898a12a2f5850318e125e1fcbd4543148d92d0c557cc18cb23e14aa687f10e265550451420fe2b87b23e1c44697f23a5544b89f20c51c8f92d29653c9d89314e50c4187f274db13311e2261568e93e2765688708745436c9da4e29e53862a3e32ce3)
(k 9 34 0x2624f52f15a5cc4195559c959431964acd491224c4e88d0f61fc398a50fa19c358830d5256658658716145393109f1564086190e46c50449cd50fe21cb90811724c8a10db1869e820cc55cc10d32c5c9434acc90659aa56a3e27a18a4482b646c308511022946a8a10764f4359128f897a4614e65931226618532e6584354ad1364789c91f11f36ca18c92261926586112214e2e49d913136959611565e8c18294538cb3145c8a147c9589b1022b41386590e14e23865a5e18c47ca38a12fe5c43089115a4acb08ab2f48986a992a785e89e98621a9586b2c2196558409aa2644186293617330c4c96129a24c6a99218c54c6d92f23c6151312f2e4354a515a45497056a3e132628c909ca3e50c889724ece3085a4e0889410b62749c87f3545ea4e44c4455506762c17233a7a1729882e44ba5e2589592722656d570b904925d1f30c5e4b084097218c5e99212e4c859c919274bcb88bd30e24ec19431d247cab89943442c4ac999833548fa9e18613e6a885a5e2349d86315c1aa2e5271022642e51121652c9d844a9e234628e90ae5586a93b20a4984149da5e47ca78bd13220ca704452742c55d6b38cbf))))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000041000405000000000000000000000000001, 0x1d5048000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000001000405000000000000000000000000001, 0x405d5048000040000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000001000404000000000000000000000000001, 0x1d5049001040000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, true), (138, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, true), (138, false), (130, false), (90, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, false), (96, false), (90, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1.result
