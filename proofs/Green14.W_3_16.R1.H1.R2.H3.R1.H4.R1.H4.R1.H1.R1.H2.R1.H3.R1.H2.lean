import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (2, 3, false)
on 2 partial colourings.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2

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
theorem closed0 : ClosedState 0 238 (0x20000000000000000000000000140010c000000000000000000000000001, 0xf2090000000000000000000000000000) :=
(br 94
(br 162
(k 8 17 0xa892f1d642cb09512e21ca5850b4bc6c85952f33d1304bc67ace54d1350412f06157cbb11617685a263ac81a7e2169e82ed1921e9d889a7215b1535bc54d0b2ca2a5132064f4a88678a8a9287a62102182286409492a65c49fa165051d13715b2ca51ca929228ea8840d514f42ce498b094aa18c58284a88c14f56729e56ca1a161824fca89414651b0cf0cf1768994310b19e19e768a19b254549033d651daa4832aa24c46110b2a25c4408a8a62728858e51b22165446140c2e656c989521662e2a7a865455348c14a2fd0b0a50a5102859260a11de5284395a6185695614a658858ad13154c2a656a462a29d86592343c42c40cab51c8f0ef1522dc474b183995630d0b10b48c21c61a069f85290b07f2b442cd70ad3bc394a916e27654d0f44c54c2ad8b13744c4754329214950d232ed1f)
(br 114
(k 7 14 0x8c91d24e43c51d1b12754451c59444a5e4ec4c51315b26293830d272869e850aa22a2919760fe2da2dc7f5449ea6e11e5d850912282498538479762a244aa60a12ec6191331c504505a11125c4b48b79535948113d2ca5251b47c46c48c6191318430c2a4cb2260c71f440a32b28509120ca23d51050a369e99e1894f446c4f4a111eb097110223615a4085499623d4102891e27a448615450b)
(br 186
(k 8 14 0x26230426e5252324a0a4956a38a3ace8d83bd470ee8b8a3a4e1568f8ce0890ab51c51ca519c4c87a0c21a4b719e49c4989393b42ca3a824e41843c8693b442d49141262a895a2764dc4dca508f51c11e988ed26e89898a22629112a626e9291327650c3153910b5252310b1de93851d411654c49c87695a28244a2e4f88d8ab91b2a2919271431111112be51c7f54492a6e24e1da1fd1b216a085388f95a0612b4a8a16988768a39265053935c364282a18cb2468f8a3a3633c286a996142d1d)
(k 9 18 0x628d906112a29450aa228e5851d08d0a11764756130a9e854c891321524949c9821a42c24c8c20694f41564488d5649ca4624c9c8ed0bb0518c29caca46445c9b830a5e21693a7ab0815644982208a489b91b264c4aa21ae3643649f08d43c132398a8912308b0869304638a21283c93d0610f24ca2202ed1105d8a2b0aa23c86906b9395849e8c211a6083ba3a2a89c8a4aca47c7688d91f5440aaa8a2211b2ec8891711b2b48f81a4ac8aa878c49ae9e81763b8895f49ca4a508928892ca584176b08b0aca28630a474552166c8ad52476902d289791f2461474dca8a6218a9c88891923e55814a30c671392b42649194735c7f1410ad4bd6946c08150498ac2126a38979562c29c8859614f412756cb3a7a282a393946c2acac9632b62c2a185bd1b272a0a6e8b8818316979568588591e2d640c8f8ed4dc24ea09392a28984756150cef14f022d1349ca194f23a26e8fa824bc2c29b9414442ec778c51da226ad843d1b50c28eb08ed2b69ba7215a294304950ad0ae40a6223a21e628a91de1d68b88792f50c2ad1f0ad2728188f94142c45d310d717647c8da229eaa6c6854d310ad50427e7590351c2b42056113b5240e656a828589299e1429c82057d06795a284a0b1a47c4d0b6a164741025691d47c42c65a3214133d391392d29291228e2dc30c8596111e448b08b71471428f8fe2162dc30ca133c33c85850a8e2dca710b15e2cc21c8594e2dcc10c118e1828d846d0b0c747d4111e0c747c8d9424982b48f4c443c234a74453d05128209f104a91121848898a0654c487840a3251cac83ea72272449852821ae16e5094721e9e8505190894e58d3b46d))))
(br 103
(k 9 16 0xc326e2265d89188582ec9148c42c2ac9ba4698885a822828da9217649c5250b236a984d8af44ca909b026ccb0bb15a34d1f524a916e408ad91f0b7176918c323615346c69869a1e18a9182eca942d4922c27a28a9f89e93f614408a995224a4657146c1b2a98a9a4e8989f93725e21e9388ea96b3843cad8b8a9e5396710f2a29ba925984fc9b9762ac478a716614f063524b99362222daa49662e64fc47d532ac0a2a48a4a7a49a360ad46cc30518b32442a49f15928a5350f1152b459c48849aa6102569768998e1665d9310b3444558af1a44682bc691c447c57c93a3616e28d0b123069445132842464dc5593a13a5b8a711a408508ab224292444b31862ac5792209d2844685947d4c42623e9022264388da8224444caf2a42ec1dccb23656c2cc8d92753c98850a7a43c24e504cb42c22428d3d1962ec4dcaf47c49c8e93126ca50ada46186a5849861a3e29250a3628a23c5389b29285830d1b2de9b88f8611892845148115e8995a7285bd371192925589bab62721669b830cc55251b1812ca444a4936296292a99a607734c15a919568f861a162962969384791b3142950b15226e4c52332c24e9895326e56ca58a6a7e232ac8568c726e2a54108f16531d3944d17)
(br 97
(k 9 18 0x1560ab22469089194309311030a53b48f9111b24888d088922628206488d2568489320891825791f0c12342bc1a51f2b4245111321de42c2b51f0aa93e7688aa2e5085551b0a14e48e89f08d4dc4c83488fa365684f848889304508ad23e47b5a3688a81fc7695a3645906d26447ca131c18e8a93124c11e50a163b46d0e21e46c8c118a1da139285151b23145691a0da1265093222826ced27213e3bcbb01848d2aa474990ca6c83bca10859172849b2c2194468f222a0ca234d909b2ec91023c9323e1268a89e92f26e47c3bc8faa23f9320614543f88fa7a3483f88a9de5d8ba834a2a768baa825688889927215e15e3489911b26c40ca3032a6e4f8972443bcbb3154908e8b210b474c11421363b4518ab0ed28436447c77912529220ee4644986c87f077285150d92247687788f13b08f32c7710b1cc4d98a4f8598b71426b83c8c111209948c3490b0d722a47c4787724c5b8818c73b46107f1153b4912b44dc23c47c7726e11e939de2ac3ac7798e46c27644c23d273bc758c713f48c8daa6524bb2540e623c6395a1444685da222a20175495451503186224ced2b4910da06b1268a8d21511dc4794312a26cd90329da26c710a09b21de5d8768e22b41de23e0ee819170c4a50da0ef29495244890b9a3e0e21644a84a93e1760da4f9121b24683f8bb0652242cc56cbf15c35877069464914dc1c41b49f0ed0af1a442c9f12324a52922246254bb23cc51150919b24a91f2160da7687685d11a2544dcb72243bcbb08922a23e454691760ca7695a60ae20895ac5b91b0d609148c448b745458417447923244a08ab42c44c8d83091e4984782644493d23c8d845c8f12e49a3e528448792ece5)
(br 118
(k 9 16 0x14e3d91b0c512e49849899524558b71411223048f8a12a40ab54c8d966b8844c44c9316e5990b59c25e4dc44c6ba4642d5324e4f85d85b9661525582cc57a262ac44cbb27d3f1230ab1665688589b1566b82ac5f89b4c49c93d30435c24c274b74c51304ecb311626c8f216628608629668d86b8409312764f49cac247c0ae59aa61668d9a62720a54e53109f1b21b57127a13eaa84c89509d2ac2cca135ccb45c2ac0732ad1f30457855a762cc2ac42c9893b2745d9372dc1262cc8f176262b09373142ec5597e2924ec2a697a2246487857a2618a8f92734cef0812746d27c2b48d10e28411f1b49310e5398228c27ca509d26e514a909889b93e4e4489825582a41b48d3045586089228caf1310528992444448b92327d530b30b31ec5849f4dc2449c95146cc509ba4645c5844394514547c2a44ea5e4dcad2fc2942968b89ba7257ca7898888a6e9192f27ccb40c4649389c9452823648893b1114dd1b23e23e6588f84a88d2be2a54927222e8c8498ab4c52302344d9565689d8aca6e4c4910ad156146628a94e424456ca7a7659c4d92629e4c49f40cc7)
(k 9 19 0xd347c4f8919661a642cef089244894fc4e89f95a2c84511a2050309d2a43bc1de4e84894e8189315e1529e8d918c224194810ae24c548450aa1b227c8d0912bc8f3046b89194921613e54885854a3a3651709d35c9c89184ea2e46c2750b07d2a4e532c4dc9189188b236126858b345c25e46453d0b0811224695a15a204c10631025ac10256a7e4e88aa7281881856a162064e93722e778244a8a0646ce504fd0b40c40d1f2a4bf0234d912322a568c62362924dc8f91ab588f9230994653f08aa061228f9de25e4ec24429ca38ad18c4fa062e28d872a4609948d3f27427a4e952638545491de0eb1511269d9de1528da5e0a73bd3f1470ef35d0b0c70a742c699231521de2a53f08e98e408458950811de63a928f9760e509b4444991f2ec5784082053b21677816d0b0d347ca9040976598a8855ae2122b19552728188d88d9a622ea188ba06176919ca5f89389f13f26c4fc9536448c05b40c9f2a42a46708b9315c491028ca927c4f44f9663ac5d87b4dc24c7305706527c444599031cc1373bc8193d1cc5f89b8ca488b21261228b8a8a0628254a361de1dc555112620ee8e8289364a82fc5912227a88931274c509b8d927c9e91f2162b642c8f93123a4f49ca2e2ec45c8d8bb08917e21c8ba3e081514a093d0ee859ca6594a1762ac4f4eb1232262ac4d85dace11544ceb31c0772ec4d8a18d942d3f26e4f822a9fa265983ac1264ec6c98228442cad5848f90226244c9d94309314b44ca1a1647c44d370b322a47d232742cc52c9190b35c4d8bf1234dcab13723e44cc745c1512624e94518e89897a8e2aea1843d474ec5ac2a4c2a76276a1a7a1452262763997652c51a3e0c14ec2849d0494d72755707347c23a9d839a3ea28518932ad0b3bc0fe5150b11626c5f8bb16617e558568ab34c2ecc7394b7)))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 0 238 (0x20000000000000000000000000000000c000000000000000000000000001, 0x24f2490400000000000000000000000000) :=
(br 103
(br 120
(br 139
(br 105
(k 9 23 0x2c52b0e91622964d8524b11d2b18458455592964cc774ac1362852b17c136b189693922a958d62b21ac8330c2ec2ad2b25e26629a959155649d97203b9729d92138c2768a85ca665988c9471672cc51c4e44fa6695a4e2b2266a494b2ca2444ecaf47c4745988a8b33a47189c93b14b504a4855aa65151f0e90e947d5909113626e35a5e1494bc968969d228e524a2a2a95a1250c26c22a4da864cc26ce31351535bc8fa5623a272272348a9294224af25430c12e9991f2b22cca512a49c548598a94744e84548d222294b93a50d09114a1221b4999621164842c4ab0771167488a848c8b4e44b49997651c9591912d28e4cc909566185949b52c39452c958ee57ab212b25251c5d92122c41942264c315224c30cab1252442c439422d211525293605294722c5596226a484bb2e42e54b0408bda6a589471ad451390a528e47ca48a0aca454e925a51494a1213228e9c92a8388e8578913a423a4d4af28aa5826a4c9592522346b057a6a2643f8913a4a104d83495e5089523a90848894895242578a931411a28a508a293b2ca2445d03947ca4ab21272441dcc301c9225781f43b98650a6a1c62bc8f90751c224b72c5010a10b91022ecb9936162a48989262f45cc4d818aa690224e5885da524d5491672e65e8b99334b4b32762b228a4c52926a58c2b25893152454d27094a922e48e8a5214494a691d5cc2241dcb10564409662952708126d8d0a6936998bb4b40ee22cb31761fc4b84b8548963584fa4e5e84245cade25d3b4acf7)
(br 113
(k 9 20 0xb31562dc4ac558b749c3985291d26c4048ea7625611e9d88b13629418c4d95624e5b92d3d427e9a911095a4e8a939080895a2a7aa8a16a3992d12726c28a49c6907f2645489598a5285988a9012d45e92d47411a7a9270b540448a76ac84889b0a122a2345e9ea2021329a92d24e3d4a502867aab2525154ec26c4eca51273d5115d42dc23a4da1a17221a5089b2ac2d4559ea122142558b944425a5b93f16c46d3709f11b26d0f07a8b55cc8784fd1926a4ac9f0fe2762e4b70a10b758c9b0b92025485a8f50852764acc3172558d605ea32224618c527c0b64994229424ca916e04c90a5b87f0c52a44893616e2a41f4b52ac5d09103596a7a8a515226c0fe7a96e16a16a7a9564aa5e0b49ea92822c4da4aa48928408f55349a8b2ab22b6a2a3224e9c8a489b24e948509392448f048986628459660f549c58ca49165588c93e1429a8b702aa1e26e7293624e524488da21e3984643d5491a44c83e9722925084f9564e8b184ea6621eac91b2764ba2209b2e425aa296313661851cc32ac18a4f86b1862ad3b41c5ec4d91b474284938458974d449c245394ec5b89393612e25250854a765291d04894526a2e849cb52645245b84b9ca4d54d08ca8a43c529167aa025888791b28e44429287894a029385ca624ec8e84a49a91b43c9f8879ca5d44452518b5145652d22a14522c9691b41c8e85889d96a46d0130c4d488825c4911e14522c565751749284ba22588224b110a1fc3996e23a444b913b11122cbd13f2765a9ea90909)
(br 97
(k 9 17 0x3146055b0508c214227c425813144d4d944459c525634a4212b7894ac68785088d11d2d42525a932808b9a7623c16a59c5c89496623d1914213b27c424af3146c4a6880aea9a85c9369b8948810b50e51667a9322e45e84595ea188d84b85a93517a26a5c8d62242bc5589728425c3598a95831446c974ac5588e256102558be50c129284550a110d2950929246c4ac5298a1769982aa862749b4bc404999190b0a2a2244782cc4d94a2525345a91231426ca688928501135465430a187aa525349aa0213627c928809ea5991956c4044047713508d23cf517b2724d88e9124653713910124651ca9891ab645850c50ab25792d0bb4cc8da0e908598959360f6488991f44b8244c526c0bda6e4d9765085f07d12b2444c8c512b2846b06523226c26cf523c6449193907a8ceb1966888728b350c26ab18b184b91646c3687a9ca4d892819c8b4ac2669a9ea2528c96687823c484f512b2724d9160e423c26ce5294136464564a14ac7708b276242528912cc14323247916a384c84e48c8ee2cc4ca56166a1a6a80817c509161dc11a4588c8ee3145da461163d8464808bb4dc8f07b17623846c958ee4d89588b08b2344d9568396209113e8892509b2c246484ab613631496856d4d28e93925041a4e2524fa6a14a9d90909b17d3149a93b4552b0912b2464bd83bada29a3f93b2122342cc9da6a9b94309a96646c58441a8617a8c88e84494a4d8448bd31a36456ca52de106a389aa2a95a1a26a0774ecb302948b20c588a109b2e659a860a11229a89a93239420c3f89b1351dca50b115e294c54ad0112b09d94a1368aada1065354314d1222bc9098a136454ab0c546446c8c8528af12b22cab13b56d3541ce9)
(br 93
(k 8 18 0x7a8988a09eab0898a72444950a3a6e2cc8fa3a99840423e398bd45488935232999ea2bc43d311154749556456d1b04d8c61060a559c6713e1dc4dc2348323a5791108e8ce27c3f96612d294889360ee9792a9585b90109d43c8f91109341c22a7a91111a4792f4ec5644bc5584bc1ea5594d59c634ad631060b315e9b89b21ea191b1ac2948d84dd1b43c888a2a0e27e27eb08449ca4b4584af0af142c4925123444f510721e4449b4842cc09aa6e958c62dca193305b9ea41d2358c2cc405634744cc4cc7aa6e16e8f891a0e10748d4323a46c73039a3e07356d071351ac1dd2b07350c464879112cc41c464f523d3b1530632863588fa46578878879664cca18812364d96205993e2ac4184d4830b62f626a98a4657a560831410816245896691891aa6ad85782cc238e691a862624ad1b02c5351dd3b02e4234f54ed4323647858d2b26cf7)
(br 89
(k 9 19 0x262459ee04b04b5055b0e90ee459390f547c9bac62c442450ca58b190928aad9311632ac18aa6892a869c9ee162889222762524ec98ab68784d45b2762da9382599758c26ab189c90f16d7313b4dc9f04d4f515e80894a122042d49489f4444d51d13505d17a7a82a45d4749187a9021392ae1b2a2a024b4a50a99168784d458d451ea14a45a022745792d52c26c454968d913a4f94123e8892a2221153d45d2461195bca29152528793908e8f51743f8911354e45349c94a80858c9127626c11c4d8fe4f96221a292a694956ca996b14a5052709aa2a43d3b0a54244ec849195bc4553123a11a5342651d08d4d426cb11352ea21410693a3a4c41fd4d2950108aa62949d21020be1572349aa8a13e4d8a2ac65285053122a4b42348c9430fe22d450ab26cb904da8a31452a1216213e244a093650c26c8b04f9362aea18fe29a26ca094b2349a84d94b14150d633d45f422a5149b05a906b1ab21164d4a52a68e84584587d52c2349b10a48c2464c8a51234d454d1d11a3b852846a863148c91d11d16f2953520caf04755952c08e5584a8beb189897d1022725155912d2b25142aca550452d3559c65c294ab2e6ad8b982958d2b256d6754c0b1534ab5ad273dd2b0889ea4c459c49d111272867aac652c3d41ea4e92b4449c96211944458c4f9ea4749cb3248449c9893b131222a693523a2c623a5ca1a748465114fc2224f91d21a9689885592958c26d0d23250cb8898898a8209b262b6a524b48c858cf54d45645353126a93a56122122a6848a8a9c85f57312b26a46567474f74cc2e69295b222149141294914c49b856ca98a52c65594b15b4452b12b43429a4853125280880a7629a24298a1e42442450d0124a43c5b8ab10112710f50ce910124aa58ba96e282534a99333dc404b15cc2da4054b4dc52d354751b)
(k 8 19 0x1d214717caf0a14842bcb10af0588589ea488489022242048890a16246ac621a28417ce948c59cb18a38b9881081294f72a6938938af1ee8c88e813eb195e7b8b94d424e7a91d11d2bc5287a8af2349511d2121b25c9d241812c830be2e4748b14cd2b0b123c1d224e0fe7a962998294748b14ccb915e10649d5307a96207554c9488d2bc2bc8518c17488874a662842a44b9721ee4184198e16918c8895eb193607491a52c8c90654c1ea4c49511a1723d4b148c4249595217317c3996e28e58c9c8a3ae656c959532661ad3b47c26c284998ab10c9182c4889722c4ab05f2bd630b154c3f8970b74dc4782146915ea18588ee3182bd43057936ad8e609ba66162399363d814b4dd632b654c2dc589490b72bd4326c2dc7722c0af47455936424930749090b12e4ab41d1b))))))
(br 145
(br 131
(br 97
(k 8 12 0x4444c95326a09928a27a5ea5627ca489c8a2a569a90e2c64f83a97643d0d0b5142a489c9754d423ca4a7a0be9594614515b4d4a1129314a183b83e8508ee14245a560ee22d4909123ca997a588468969450773152b12b31c1dc2944b52b22c4e4c7095a524f8914d44ac4a4bd27a4d553163145143294bb0a54ac9aa1a74855cc5139292a2886b1eb7a5651d455d450c50c9e8e27a82947110f3156d056d39286458af49c0ee9589e9753d42ed4534c3152d2361614e49e8a298a08b4e5434d521)
(br 93
(k 8 19 0x12b2a44a5350a4962564284624e54849a97b09d84696248477106ab95e2764884949a9621d2a78528b5484564f713529e438748b158cb912111e2344d49589f2828687f1ca4d4e91064844d49089521a162728869213a59f12b2e612ab1921276ac890849a767b94a2424345c8f71022c4730f713e129624e907f1394d45c89517a524479623e84aca50b947c4f8484a53a44790e2454505b4a0a42252a285ed294e496a862f20ee4688f12b50d5f0951414845e96504e8ee469a62521425cc2351f4e42c5490459625ca6a7a85e43955921a4b4a303e97a2f62825150d294e90831461fc43a562562f4bd9453dd09)
(k 9 18 0xa493524231c11914731454ab6848b60af4e52703957b52cf50754244f8a71065788490e2124888494a10226a43d7349c54c909351ca5885e843c7f2c4469ea458ad8af14113e1425896315e56c469ea958b99491622a41cabd89f31e5e8a498e1020be4e57321e9a817c8b10e95a7616a344908748f72e43d4b10a524a058ab22f8af2425c886ada2da23e9a9ea06715120c5f51416d47caf9169da561524649591126a488484b905ca424d44c93e2d40e2518b53442942bd352540632bd2b24258893851a1263a7212a11a2a428d3505f264af07b8952844850d1d25284a84aa1a5a8448952c42c42c445a4e479ca5584a825a3aa42458a913524452c8d8a39165e90d0a497a435630872123d45e84a8c48ee5783dc749725582f8a717a21d4511f0ac9165c8a315e58a5608f2f40bd22c9595b424a30930ee1462552b2bc58858956729a624e11a53c3955928e26a314b90e65152109f24228e116938a52f4294c50aca4254c728aca725789092746c9d90e0485472e451d450a711e9389093543c8b12746c2444d4b92ac4d53b2c425a528ab11927248852a8a09f2ac9d87289122caf254e316312210e7292121a12711a7287291f4d4264d10a118a90890a1a579451491492825190d4242848494509495e62a561271f4909353d4cb)))
(br 135
(k 9 18 0x538c705f086a12538b60ae21c2dcad93510d49ca722c24e458c708b47d431431169d8594348be10931c5b8a285eaa242487043aae4ec7747c55c3bab65d80831555721c848928b19ea4c49d94614e1dc589169589085444ca7a27452a8621cc30345874ec398b09862f6939570588e606722d2709f0e62c59713d11a6389daaead8545270ada4ea589393d1ea11a2c56322ca710d26213b2c53d2a63b8c39270222af91663ca730e18916d9718908b4847756c2dd1b62c49c5148b27a4752705294e55c733a424e459461461466383b96e9d82347a916474950a48b724e4593b2c44744f4b746c54463976b982555927a58c31cc3a7654c4ecb11a72c6a585daae8f82348498e1fc5889f0ce22231d630b194d2862f89f65c4f422d211623b85298613b1dd574acb305389109f10d29c48ac64ed1d0a726a7a89588eb163b8a48c54241dcb1aae0ce106ab98618b18c9489aa7a56c6887493d3945254306897a9885e8b11869080a35ccc356484a1a9399618e1529386188b17224c2e4a715246d2112b1271271ea53893a3a14349cc322c50c732ae14e22c7713e5883987298e0e6539274bc1ea21a528939434748b08b32c8d92a1472725bc31d43061d1d50c50cf55ec4f4a1a4e5ac9591611d51ca28f514349caba962968482c45f30c50d1b21ce3)
(br 134
(k 8 12 0x2ac2acab95e1861fcab394394af0c32622949f0cb2e68ea5e14a4748b11d25e12a5789f986958468639860af2f527093ab288850c4a95e2f51d11d1cc54a4213307d544950c483b92b4bca55140e64755955c24cb5254af0931891dc39a122e42ac4acb90ab2944247751c831160e65b94a14a5c88f2ec1f4cb3a51f04c95e26e29d212c612629c65a5e1b215e24d2f0a748447a8e14f4845b9472ec26e5951d11d49c32d471370b953cbb3a51b022d4f25a57814a57aa24b5590b2a8e2bc47589189132a08529021892ec73424a3)
(k 9 16 0x5047292b0b92b28e85aa522824f4a4895ab2584bd09516e2e23451d0e52c44ecbd0ba9454ac9fa321563954147c27eac9760469ea2e4b313747423c1dc9f4ec4198b16324e5582cc688bd15e23c5c97617672a8612920c5c8a18464f555c58d3f26e5984184c8a112a244b35142ed3b024446972598589d28ea567b8474b346c12f2f549048a92474e90b146458c9d91d4f42cc8e92a0af27e2dcb35c44dc53d1d48423a0ee528c34dc8c9ca12b47427a9f8a8aa24fcbd1372cd1d2ca8c85c98a1474acd30b308b254b70488b74745c98e1ea0f534d650b15b49485b91d504a788e96511d0fac088eada29e529635444e4a5852aa29d9ca08131469a928f82cc5892218a3d5394dc8b1b44887f147254ab8ab96629d2b1471374ac18a95895a8e4dd59062a561fd4f27c4ac9398e26e0ea214b9095ab26186988b3d417262a9e26e93a421272cc3e91f47418a48853c8f95e2dc8709529410e3e88f16612a8f93225624e3d4952844ac8f8a798a24e50850a929789593718a9084ad3911e0daa489d1492444c9292c4e538d1104587493716648853a961373a4525712a63fa364acac829e50b5e24a465790928e52927188f14e464c50509ca3445e9961967490e28c19c6385b8ee1cc2dc6889d98e18e458629961525d8bd8c70cb4ad2f21c18e29c8d10e18ea092f0a8ae22cac49a224a28e52d89137282ba95b1a64bd5317521c4691d28e9c8a8a4a2b69493115b5042ec958cb4bce505e8e55d49c84acc54454928c4fc294bb13f2f42f5530874ac24a548c511a2acc70bd0bb2a428ca50bb34c29e5d96e729d28f89c94d23249498823a494b328a27c479161665184ec910a1514519769b8262a996623ca4ab62621764f8204488bd0914747711a1ea4dc9f9161fcb30468488ee598872bc05f2cc8d0fe464504c520c2ccab0af10e1572cc5f28d2b3dd09))))
(br 136
(br 131
(k 9 16 0x13d11913925a53c93ace24e5597b39453c93a6a31c2b251cd31261a651a420b114647d352321470e918a4f93921e9a89a98e6189a8ab59c1392bc618934d4cb0a3232146629ca9d83e8699461ca5589a89d0e55442ecd33d42a25da761212ec5894a21a1a69097217a31c3a50d0c74f4588564d328e4e52130c4d44d84d94a49c954cc52cac8bb04d9962b25ca6628c1221165c89393658893a826986983196b49d630ada4e1fc5d84a956528698a896b49caf06586b28c2925884e4ab28c7d14220c2ed6307d34c28c156a090628269a3e7a8a494b06951c28d410e95ac9ea1212a11662a7616f1564d95b0ab0ab435510459562b2ad892a826983a5271624f44390a3a44f87d10621c869360f522c4d84d902434439a6b585c8a10adad693a6a1561732d2bd9a64d54709f035890ad6ad94722c4390f0ee62822cab022cab4d47118a43d3b30d2b14b13508a8855652110e5c84354730c4cc2b6908c726a9c89aa961362ac2c49115e11ead8458ab09952ca5395271252b684827258a4e2bc618b91391724a49e97a1ca34d490d34356302bd7b2322ac529273945ec2ac9f18e23272855a729a9494ece3)
(br 135
(k 9 17 0x31c17d3708fa6a5d8475350a728e4dcf503ea6a47d2711d09b8fe2552759c2f45a89a96616a6189b0a7136519ca1351c44d4c527a0c54d5190b598aa4872a3e9d89e8f5136909962761ea1669389b3955b0a5852d3d4d44d861a6e2963956714d56c2444f4c309d3d49d8b9524b30a88c34d44e84891d16b3d461929394cb0b308fa6a4dd512ed330b107f2c44f8ee57c538c72cc5d8528ac8b31516242a24556727d8f15166d270b10cb3d56b05346915924e4f9665acb918942427c2ccb14ec14684a5e0fa464a883581ac6710e25c7d07d26d6706b0fa418b189485526c4e909081136a88b38ce2a225e9a96d1c49394210e13e2d45889b1463589e8a6116162338588fe6585296b20cc513d119564ab8a8a4e31cb330d2b02e659a764753514e12e4248e99626c5248c9ca56c4ed1f11d484424a6a568d82849a84acc522a4d4b913d2b25987296524a4d4b130c564a50c71ca07f2f4598b10b35255109517a25658a320e54ac4ad7b149274658a491613a2e44e4a152c265634d44ac8f94d24a172a894a7a85444ca3247c484b91621624d88f9372951d0b918e18a5989b4242ccbd81ec9525eb1859ab611663897a6a172908a6a56256484a483ea6a4a4ac829ce55954b49ce3)
(br 141
(k 8 15 0x2561ca0b34d4728ee0ee9585bd352a24ba6e27aa38524b312f4ac18c59a1a38c9085e921058a92484b32ca03daa274a1a5ca9e09a8ee9b92b062a56162624a09772cc26d710954342cc71a423954f5b427e8f93d26e27a2dc2449ea6e59825ca398a17a69a9214a4fca492a0ea29e5da420c34dc8f9193953b0c31490b329a166196b0a6a48ac657cb594d28e588748ab16aa08a398613563c30d473364b54b4ac51d3f1474340d221c3e8b529ac68a48a6a962ca4a92f1d24649112b2941d2598e31fce50459c60458ce588912cc4389b9864bc4bc599a69ca4e26e594a68628b34f43a49ea7e25e07f12261a7a5052b4244f425490af226a3e830c5da6e17a6589b3a44849e94b2a22f24f53f24e09b4849f95153cb313708aabe74871a8e2a2598a70b92d52b09b14f0b9504a394a1265a89794f2824c85a92a172a69514351d)
(k 9 16 0x8e91924a4f44747a8504979ea0fa8e9ca524908b2a7a6982ea594d339490872a3a31c599261351c46284dcb32b28c84fd191731669a89a9462dcbb11d0cb11e1dcbb1664989c94713d5242cd3f0a30b1146b98b339424caca4269a760a492212272a4e29e5d83e8cb08c9969f88c8b72a259820cbb2962aca54744649a8b33d4274464b312e5c8ac91d1ea21a5587a91d16e5d89f8b30ee26a9ca7669a6615626649c4cc71196196254a35048c8418a31568e822a939191c49a828c712768e96614a254c50e924e4845ed470774ec5053d1466985985511d27627e2952728e698204b310e25c6598a5884b8870488d62c64b8a334c5da5e9585a4a09ca49c53d390a492f3949aaa25642da90a6e4e45c52f1655b45954f24e2d22c4c6a76494e5292a58294122528b152ce514b31c9a9594741622acf523a0e552cac94a1565c8974cc2f4a582ea594b6af6a5957135272b39ca1ea5652117b12152d6b21a24e0f69d98ea38729351751394d49796751c9e8b38bda6aa78b393527aa888e8a8ae2a585784ca3a86824ea3a1aac8938b115e2e42ccab26aa4ac61411472c4122338972ac4d10917231434cb160421d2f0b14a42724a8b125e52853d152424e4a896316749d3b045a6a12ea88c506920d6b4ace3))))
(br 142
(br 135
(k 9 17 0x84a6e47c4e4544988b11dc544a709359d730f54942dd4d2fe12559d631532a25649c8bb47c2b272a6e59a661661ca4da8616224e2a23942948b1264d84da9611626c6b14b14a54c8308b2ed431574ec136a194726a286a5858a769b98618729ca385b93d26a65c539432cc2daa58a596e50ca3a6e8d859d5111642452c50d2f3941a2a1ac64841744f449d433940ba68ace2ca86872a42be834422ce550c90890986a385c44c9a25642b2688a3a5272a6617f28e2a4e54ec484186a39514351b05e88c9330fa5a85386750ce50a91672d53109147c13654899434930a589e9632ccb391f06727622d432442c48a8fa2c64ec730b31321225e84c9626185887d09930d5108fa723645489918612272a661661162c459a865451b4d4cb0aca6e4bc2f48f8f628a136a9b160f526c26d5126a51d330551caa18989430f5058acaa18a397a17a8fb1626e51c2f54310a10e498c493947d7b22c28eb39530b11722625e8d1286458a389348417a369452ca2d4264934d42cc4a8bd0bd345510b318614a0964996a47c4bca696225e5e9ca4254b0990912f4a388b16325c4bc9f13617a6184889929c50cb196265890859a6a43422d4346ce3)
(br 123
(k 8 16 0x26c0ee12e26c7d2622f45650d4acd30999211ca4da36176b382b21cc2951b1dcbb14626a2945e84d97269a6e0d30b92f45a8af05796a5186994727612a2244d9465da561368d8d60a98b92ac404868b92ec12aa39532d52b26641821aafa361dd512ac5fc8b176a982951b53c435635ccab96727e14d46d371272de53c9683185a896202364a520c2ce3644b0d958c699576bc2ce529590b794a584b3851567564635cc55c9684c8969569a84b4ab49c9b893ae624e5ccd30af14a49d5154c2a63b8830962ae4d84dd532bd9b4ac1b22bc2b2b98b39096cc12c8495e53c4044049b58ca991963d2b0b517f54c9ba36a585b85b85594ab98bd055afe49a66598868588a90a316321a978b309920d590831569aa560e928c2bd0d236a389592127e2c69aa7613b4bc9305a9060ba4d4b328e23649a963022f426d3f4cccb)
(k 9 15 0x14a2e4d1232658544cb28c32cb31562865d95328c28cb515327e57857a8612a528a9a5e71a1a08d0bb1c5591475a409554d3514a2b25d54713f0d3156a29d21c634d2f4352b05d8499d215625e5d94a1a6a09510a516725eb9897254294a343450d594cca589f8bb28e9d8458e30a905b9a27183b97aa581222e4d138cab0e32cc2cc344488b938c9fa7628e54c5c89d8b3294bb13b0a90932f54b32c1c4176488bd51c4c8a395210621c978419d252a568489797349c9d8a38a72ac4b887116166a98b18b30b528c831572ed2b05b976a18458488750329462c64d4ab1262cc99099234d112b2c412249845a6a549961661d22653506928a2145a4af122549a680851cbd0bd4f44f4d12a615e2f52b0b714a5986582ccd91261c6a38a548432c90832d2f3645d16f25e63c485471ac2a44c85a912294950a787194a2a63b8b9a7e978b95942be4993528e1354e4d90770a932c4daca74a1a16624c1d45a9a215e2cc95093143196a389faca10e5a9522424acb1069a6e50c7189b08726e26d211665b80b726e96a424d84da561265385a9c61221fca58b1161484868b52cca54051b)))
(br 151
(k 9 16 0x1a614515e9581dca515e50c2dcd32ed0d0948a754c0ee1ad3b2b65d81ac499ca54d4b0d32ac12e29cd30ee21c5044c8bd102294438a728d2b4242968492b2864d4cb07719654ca194b03589714a518cb4ad0105ac959ea2445c935454e31710b5acaa489b91f0c31dce516916956d3f09e97a4a452a5614a1c6a383fa1209b4fc84a721ca27ea0a622824e4a395358c4dc3b97628e21258d734ad0d08faa62d6a4858a7e276b88488434a51dc4c93f2a628e95852962a6895852a1a16e9f88484b8ee49a8227e54c524529524ac594a4a9a4846892d4a50146c21aa193306316326c10d2857317a3d49d9a61423d49d840a622bc4d94695853c959368d8b184aca9a6e5d9331263b850c991272a43b84c9a24d5434ad432bce527e2569d9210ee1324a4d104887d12e7a97a8a849895ae68d826a50c754c50d16317a1290c52f52b28c49a124cccb3dc4ec0f559c5890e31c4dca330c6b09d8ee5da5624c30d430b9052a86618a31620a5424a297606394a544c310928c1dc9d13746d2b11b4cc9b14e16b3d46882f5352926187a891142186244b514e09158cb10bb26c5509a8aac3898861a6a2a46884ca1a4e89a89892226a938f50c32642443d43727649c1c4499865e84ac9712627d29394186b18932768d86181f49f1522844aca32f42525e932849961671672d69a90d2a6b18a509306597a4f8618bd12a294b510a14a688a354458c3b859cc32d63f83194e28d2b16303f8872f45888c96a7a80d64f8892d4589860b64d49594a1862943fa4e7283445517331c9b0b118616227a4c89b3d45349a94a4c49d0c32e65251b38d0f)
(br 131
(k 9 16 0x26c9d8ab127136748ad8ad9862aca30a34cc43c08734c8308b1868793b2f438d0113b1c64f861a36a98a289e8bb31ca9068c71a7656c38ccb2a60472ed43266b391b3442f45485357d49ca285e9ea152928938c726c3d43d54d28a17a4292530c17a619d2a484048d90f49c32c1f4bb4ec2729d89d9472f64e4a19c61c69389daa646caf0879471434e4bd0bd2727485e8b11463a48b05e8749421d2628c38ab59d3b0e954c9993e618b38b3a6634c8f9433d5350519532bc2ec9d8c09a6528929672764547493527a2ac454454bd5642f42b2a8a1e2ac69a8a6187b85e9a630c15126a55ace1fca328618654c4fab22b28f8224ab1164dcb11394f4f505e9a628e5b434d4514530c34ca989c986ac90e2824e4a31451ee2fab48a915128d2505d18e116628a288d18a5e8a94f5094ac1c693826c418bb294a49a64b4256a290e10113e7192b12b34caf0bd05e9a611ac4a865097627c498b112b28c2bcab0d354c34d331967a85d8ad95928a49c50d4722c10a515434b421e458a2a8e1169c89f54c2b296a663561452845e9a69586286916229420c3497a5798646d21)
(k 9 21 0xb35147a93712b4ec276a792b0a1116908c75b4589ea52c34c65aca296968908b151432ca590e4c44dc2cc9aa5652a3e1a61a650d1f11f4ed2718638c62432c32d1f0f54ac991861eaa6a321ca1ca3f94d0e55a44c4395690c31b5650b13145289d8a51869089e96a8d872887034899394a98a3a569e82a4e513b2563942b6729531534b495a965181f4a951418a2842bca50a931c1caa596e132ac9c60a6518bb2364383954b14b28d2509904ac99514a924a24a6293909934c3d44ad3918a4948d4f51f1270bb1661424d85e94a28e928a94ac4ac1429588f2f49393b34cf74242d613213a2f44391a21220c9f0b314650caf08d26c32c599629589baa608332d2709b46c12e65895a6e13e47a767b8e34544cc3a4b314618e29616529551116519c64f438c3a4588e32944ccbb196a285254d0c514a29c588a311629a3e852a72718729969382a69385498e14628a5298a136589c646c870a512b2cd3b043a5646c10e8f85098a7194b049a7a6587292b2ce564b30a50cb3949284fa564eca342428c26a9b89ba325987291927a14d4cd491674d48d828ce52429d9960b315728490a962f42cc5ea7a21c292458b31362424b962294e30811492ae28ab384094d2c56b06c9625286c850b02524624b597a32d35058ac64f44f55914b27a988c0aceaf89a88d26231422cb34ed2b30d0f)))))))
(br 122
(br 139
(br 140
(k 9 19 0x4095a274072aca5a866965275110af1d422453497945634b297a0ab3953523a4885a830cb521208a30c4a4bd604810e33341e444c4d5812d25945c52928a3893a129594710721d4e528a1132d52d08f02f9023c859a264e81c49d424136728970e64b431aa6889a525a89495e11d2d4b30cb26a22c9d185610b30ab4d45791d16a2f49105d5432d459838c4e9ca8185599a19a49c99a2612b27e898ada3e26623cf7166a289388fa7e55ca6856aea226a2a12a08478e513a2dc5984cd7530a6344cc89865a4eb296a8893205a5291a43a95a166888b51290912ac1ca595450ba52430c4fd7528a15730d8156428644ce54a44dd1d2d423c55a124ca0215a2744884787b9134ac4885aa8e081494668952423a8ad50415a558b3093244898c74742744091308f12e1664f96a949b204c8b50f2a695958420413640a26948bd09797a1664bd352445851d1350ea4241a42f49926a12240a8a3025a85ab320cd1d4409b2a0851d252da0408ea4f8970752b53501b48927c27c752f52118127e0d2a4a225c89a8b2b325a418db109a8c24c8b4b12494135644ad0996c41329ab1250492844d6b13f26426523102a692220210124430acaba84d4bb0ad11f1329a93a09943ca29169681ad3f12b276ba89f8c614519c8798611f1c6ba95614723c578ba8ee658a48952ec27c478a69762ad2d2d413229ac288a6344b4acaea51440c2ea9f84f90f1223c8489167184888f15a598598ad4b44a5455242cc514e31692ac45822c994b5353344b431aa4a4a24a4d44e8b75a412b175892824d54513524a5c47104a9661fc4b8bb15623cad17f1654ac5257123aba86584f8ab11e598bb18615681a9a6c89285c9372bc56856a661eea28928334928b527c5dab2a485a87915a0558795645d40575484b1)
(br 91
(k 9 22 0x1012124c56326c06e559ee43c6691525a4242ac6d1ac3182c48b08b3dc4a8ce0be28a4b4851164d85c8ee1161dc9d05c89d5cc17c93a9624e8782e81b9273dcab1fcb307bac62969382f82bcf758c2629ea4e5582d5011a24a89b20c1b2a5a860f712a4192126e1ee1164ed0f1312b42b51f10f50c0dc32ec297317c9da5659a460509ee254448d90a148c831624dcb3855841a8635820d2b0e63b84452310642490a3e0d624d3b2ec1092b43b89707740425ca1a3a4d86705690118e4d826e909368e8d62461ac7f0598a2a864d91d2763980c74754b1ac2b49b15b276809261a22843e8358c71024992b21203fa961cc6b2cc8309b0a29122840ce508ad1b2638499531532f52920c4a52309b08906d234508ee1fd3713a5da261152225c88988112e06d10289942848951292262e48e856a129089084ed132568491d2242528a889a124c8b10990e52949082549907f20c4284c92e5081cc992d425cb1404e3)
(br 154
(k 9 18 0x9b8589c6b48f2504ac99a2641421f4296658b315a4e8792c52905999a5c85584c88f899ace2441c4b15a5112824c4ac9ca0b113a408a5132968658ab176132176949ca1665c81fd4512e1ca558921ca2a8728c21492752d0b31ca3c82cc558b951491344524162948ad1421032bc14338d0f28a6193272a020a15644dc3f8972c480812e569622cc38c5588b0ada26b894b0a1986a3836a021061e44687f2eca10a10e268a5213e4748785849f51c27d2504ba8647c4695a5ca4210606b43cc30f72ac13e30c638ad15e21e5d906a187b87b8969454ac830559ee49825625483505232765589d0752544982a9020f24193e1ee48c5791d22c13a458a5102254488e62b640c205490ab1294acf710325630c831032568e8fe2564c9662c652c99873040a8a2645ca56256b38ad92630c5d8ee25a1ee2624a8b12742ac811675149482744f95a2c457881252a184085845510f18c9d06712b274ab252599962860ee32cc34dc0c740d7b13310622ca193b1862ec732468f8598af1262941669593a12d2944e88111ab089296126e2c2b192b122404a10bb0752cc18ca511a24c20d452b432c32caf1062cc9944cd9)
(br 147
(k 9 17 0x10920488b16296b397d0472ce2a6988ad6bc2656714a0fe588af44c222958a5a5252459d314cc0cd5b14b2824054326c5047b84714d2841728987d26c4453107b9569988f20c3dc8b2460419532941292854d48c56d1105b59d130831151061065852148c2462fa949068986b08326c242418b143d430c715651ca088494a44454c9b226959762ce26214aa097d175424b58ad8b122a88a564a41629886348aa92282b4a222826c91d2422c6474ada5299815aa5a520832054105f4a9a82a5a5616d175010a0a9688a2614d52498921163176948bea1e2b6888b9a829196611616222c9d088ac24843489520c1622ce8893a4f82646c9212224a9011624781b298ac211e28223ca38ada4641847a66c58a488f59c424a08bea3a444b32ac4c44c4409b252450521202a2891898a66083294a396b080906be88b0a52c491a8608b13e5993359c48cb3847a9689a526589185090f13a292444a3962294484b90b348c8b1060914442447289913a5884ed110a151c52a02252484b90cd27a84956242172849010b924213280852965284ad05f05d14a3f96621e2862945f13a262409622921661625584aa9ab195b0b151d1126c424245492621429485ea22222394b10b30992b4588b09112ad0123ce3)
(br 161
(br 108
(k 8 13 0x11630ca39232c415aa289932c4189304f8e62e51d065ab2408658d113231c2c48111630d2902822fa56598908bb1664545cc87a562964798608311625a061862465da263f85c8a5a3a0d64ac61a5222c1a44f89490265827d1d15e24cbb11d15a32c5d8ea23d1312a2427b93309d43c32d0304198641c5c892a0623c8b094a66958918cca1e5d94a0fe27c2bccb0cb2964789708f12932c8b2c4630ad12616320c9f9150d62424553721e5d8458474809164185c8a112a264588d61372ec8f30c2ec2ed2908f2c44dcaf0a28e65689d32c8d)
(k 9 17 0x1364484d8619372465d85dae215ea3a521ca1c64a54721e11556458529083624bb2f4454a9959032d154dd690478728f2b4866a9271848cb5a92a288a93716d28a9185d8cb3dc9f83348a8e54dc59a6618622c598ad52d291750b51ca43c45847976ac8aca820e28e89185a8e3514e50bb5b451d755649e91d1755048907f15a11644a92091aa6ac8e31e41745684d88b394394918ad1c4a391d0ad52529484b112310615924abf96127c28e528ada825d8468bd43c504ad0cd27e52c52d450718c326d1524622a24652cb34ac908408c314a48cad11551c22a9b85090611a2c4514b348c27e9094a5da52045a5214a25245ab24fc2ecaf28e90a3a5c85152b12b4549093b04da521ca47435a4289895a461062bc1068e92152c5993b40c2349093f0a49212344a49097a12a8eafa2ae24291a82252b482352327ec38a3a6e13a4848ea1e5d88a8ab92122a9482cc8d17a13658a8a28a4a48107312112c9d89b23c2bc2bc9b14723c1cc974dccb3444ac7184c8e326c2c4cb25209b1fc3dcb313e16650843c8d1372c4bb1372bc0f24c96aac89489493216616a6183895e2ed590ea258514a5a5214b4a42ec6912c2341cc9b169534b15ac28aa48b2b32534264a4a3a0b5454468878e32c4a59370b54742ea58a42ac8ac93d19a26e8a9215a43344845d8b53942cc6584cafaa59370b127e485694a45d0a5915474296568b54a45a494a8215e2cc5a93243c930be842ad25845b4b0ab29080c34dd2128238d5909b196b4aea2442ec9b84f50f38c4fc9098e1861864d8cb23ce529501))
(br 182
(k 9 15 0x3342c5154a42e49482e9291262046b11e095a92589611674a515364624ba8478792b42ce23cad08f294d90b1156294d106b11e5ca421221864c8cd0cd2c4334588489760d6568af0e41b25692625252a0226e11e2ce358b397689830c6b4ac172359c62ec838d61768988311e0c31ac89a6e0a0a56359c61c61564dd2b08f20d290ab48d8b424484405591213642565e92142427a848d11b2a6890a2a18644c99838cab16920d2b0a2a2691827ce31160fe5da6e9494219aac90117a909412921e44c8811492420ba20491a525888e81e52b4a4b905d0b4a524289113a6883dc9314d2824a52312b1291e435902849661662b41ac8950490a124548e821250a262d29593f4a41025350923a27e948950ad484d914123a4a4b1040a12176909722a650424d451214a501094a125644254122a91a3e0a0a564049093f25261830c445090c34a52b58c5d95b08398632c558e30909c6a9865a9619617617665a6e2224a44453344c4cd570b127a404e302b501162898bb266a9b5e47888894836a1217c61a22998619064b52b2420c34dcbb12b56c4cc8082bc99a52908204ad15e8484a4b4a664851144c444898889720da80840529484444b138ca11ca8885899643c9990f38c55ab626e5d894a5624c2668884aca14249098629a2ec4a4c30ab4444444dd0938d6310f09ba127188a90921e95aa60ab4ac4cccb52c344a08a294b4842b4508af42452d1144d670ada024b4404404ac94545484a5614d424a292d44c99858d0f159454a59094444b427d0912b3dc4e8731452d24b4a0b3661d29055a6640454d1321e52d212cc9b)
(k 8 14 0x47454c998ad9c69488a94d44427a7193313d44c32c242a2a26226a989995362d3723c0ab26e585630e624d8b2229ba024a4b085ca7a52d8b2426195b12144c6b11313d4444f44ad1129a848b49991154f533058d0910928a95a26186ab8428cd4cc2d295937455290a2a2627a94a422224cc5652113742426e849572424552938ca10909452821769ea662424a4a290913356cc313d1151454cc18ccd1ca94899a821864f494a12958a692123a4a4282ada12718888a28baa6e5650925e2529991d11d28a90a26b388a80f265831a52588a14cc84831899996b982c4b1ad2266949212125d851451cac94529a999292c49090930ca98908ad0baa7e4cc9094d252514b138d31)))))))
(br 136
(br 135
(k 9 14 0x16a4d49d85a9a64844852315b2dc2ccc3135079122598599a22e24d5310cb18652d670e526a508918989962eccb16e12a5d85d93e2ae41cc312f2a2b3a5616a2ec9d9233456f07d1220692442a24f935204619661662545454907d4d41e4e52c425e4d9353457d2742d61424da5624e25649c59d4b1f435858a626581352423894261a7624225e1426193b4ac1dcbd16e698ac84f92111f1cc69a764ccbb4dc5244d53b10a5b9350fe13e938bb0b320d2b02d8f22742ccbb4cc4ac3f84e9394d45989ca326184f86b04e9510f2144afa5659859a424d856d2126e2929d91f09b98616697a562422cc5eace2a24853534cb913b23a4bc534a49762322329d9862662cc518509862725bcb194b4bd2b31c24e1025283393a0ce4c9660f230c394a524218649d2b26a508151464b314a488699272844c94e13d1e44884ac79055244244815444d49e9321a649d150c6a724f5212f42921fc9396625c1dc9b061a564584d92b232638538b315b26c4ba4212b25ea8895a424649f1512423344ea6a5c823a90895122525511ca24212a56ca89273949b0791ca48535151165275192c4e3)
(br 131
(k 8 14 0x408408409729089985598b4ac9f06589c9869591359c1429c8792542ece51210e5242918cb12352c2429b93329648d1305885c97632c55abe2a244d674ac7f0bb26e196a58afa564ec5e4cc8588fa0faa8827c7d3948f8b49730e525655889a9650a669a8a592315f52472a465ac4184ac550b5a564089c92b5cd330e5256ad94b1512469d9561ca2669083ea464ec2546392160c60c91a265d84e890a6e4a40feb39561563944e89aa524857932d271371373942e54b0b931ca48c30509861863e86190628c2842856b44d2b0b10e523c6386397214727c2ece52ce13e30ca38a5902958ac94b31ca14cc9b167050a461265e91d175205211214d430c5589d1592e4a59271292f42722f44095126661ace17227294a3e10e2b250a429584dc4c91e2f42f4910bb2742425a9020d2474ab394d3)
(br 137
(k 9 17 0xa88465514dc948949ca2ce9789584083f972a88d15044a453c992b65344a5511729a89589599a27463ad20b933419a274baa32162275791510812ccb92444dc5c88c8d316695835a761666585c9192ecb506697219a8c95931c3344c85993718e48ad22f213a31c9ba6a564a889b84c93a205193953f09b0a894226d2b1a20a14ac5e82852b5444acb31a293858c6593e29e57c2bea8ad69591d59c24e958bb31c1321329ab3254423c938b14a45944ca6e0bd1323b8498ce2a293a3226eb48b389b137464a889b962ac84d49114249c8c98e72a6614a19a0d69b95e1274a4bd16e2525a834c9f96a478b312b18616e29a9398e16331c4acb34a431ca5a6a7292f18615e4f857a6a31c3941e49f2f45b9c616e2469b93516a9f89b8c705a9a62f4e523ca10bb16726e9584f96a2cc5e85da6a4882c89f8c32f44ac938b71b416727c528f2245350b3a7e29a939352cc1429a8a515926cc72e41ac979271274dc9a8b71325bc264730bd06b2652909b2e4d14e4284418910639724f86397624e59863ae218e5e85c812e27d672e46b0c309b1c62049f28428427cbd1f452c4a4b713a49cb30b729e49cc74ac1c4598c317624e5443c8812f44e815d3711e20426cc713a12711e9caca509ca13e28c3f8afa5e1722cc9b12b2ca26c5d96e68a1206b25456425c4dce318e4f84dc478c727c5bb3626e26a5e84d8d2619421425a84b84dc9f08f106619425282ec618af93e0fea784faa205eaa24f8a8986ba93d04f97a9a9424747909b16e49c24e4f8e54a44a447ade1ca0fe34826c9708f1fc7912a9b9621ca25250894a125042a2166af93e34c418589ca2dd592040a114a20575544b093d26a2969c82be3f8f22151d07f15126c26d5f1512ec474d30852dd592e411e508c716e204a091d24d21)
(k 9 15 0x9c89b94b29e55d2b21216e2cc26e6997a23c4a8b1484484292ad9654e52708c95e1225e81fd571421dcb314f2dc21c5b8bda4e528484a120434c49c8f16e2b2bc8a12642dc22d492b25bcab94b2661c4b139417224e4e4e31569584089d1726389ca6a1c62ea4c929099274409ca0b9906938bb1271769989c8bb4644e42f4558af49c4a4ac96217b5449c8e5464e31331334645c98627e918aa0b138c99899a7e0e34ec18e5da669a8a893312ea88b49562d2a59c65cc5da561091514e52b2761c64dc5c8c74ccc32462561ca4e8b916216a5e89ca6a266638959234fd190c70bd11615e72895a4231ce3063956998bb49c711290d11232549093518e5584e490972162949662569d84e4294a13944e9150a5142848849721292852104aa42589c61624f490851a560d2419765b87192904dc488f22b25ca7e28c9797a17ab3822ce30409161161e5990a74bc9a97227216522d094a462c2cce31dc38c979292f52b0598f20a12dca30bd2021164c8c18a32853705949952d290990d256c3c8a11222965a49c95129a9499a1c64a52f3942b25c947051d692b250a761372855b04dd595b54b0c324d2134d1f))))
(br 148
(br 131
(k 9 20 0x34c52899102505090792e44289d081364ab8615095442728499a172a28508bb1532bc48c7d0ab59c2e5433dc544b112b186057186246558932848d041a8611a698468ab48cb909c87908d214b90691231fca10852560fe919b25282ed892c444c50415ab6a86286a2850d4128ab391f1429581a656a864cc515231454ac65a8e1722b4852c240a4212356c1c4a88992742e53912b17266850c2d49a9569589a89344c4d4a0a4609a95626ca1a56a9b0a0a12e43dcb38ab14620289b0a2be4046cb320cd4d46c90154c591432024d44d43349a95624ca11b42120b12acaface0672ac619421623e899a6a50d2b2043346c89196259d490adaa22ac544998899510bb50cb930c162b39962262be5445cace50d2b24617610a618cb2562c48b16b08130c559330a195a95847a46668a19130851531fc579361064586195b08f4ccbb1561452ec50d392c24d5231452a25652b2852127c30c6583dd452ec2762b5151e445821ca314e23c4f8af12322c28e2d24f4bb0a3ad29c92b50c5855912650a4222a30c991450da15f4ac8910258422c28c5a4c3081234a2a56508b68a294290a120c62349a84784588f20cd315e1fcb92f42d60f29989994610928ca19331265053b2ec5b4b3828445852a5a90852ace205431011729a8af8af96726c57d4326a958468b92129d98614326c2d69093520c242419764ac26a5055315349c5b1354ec1022945693628c5d93b4dd1331c1ac9d84e4ab48c544235214ac48c2862351326a9d8589162ac044962205512ac9184191a50d2b095abe2ac7f28c28e13a9191a2d4578ab12609d2349f05507f4aca10b38a18ba48c7114225a4547d0d92341c49d2c42469389091550c5083091a5e80e2a293a1f5352ec1474857913324e57c57d1359c5453532cd1)
(br 137
(br 104
(k 8 15 0x15e0da5e84f96a3585b88313e2bc2bc6b09916e3e84e96213e5093616a31d3b05894a31c578b74ac1f47f4ac256af8c616c2dc588a12864d89308093618e49caf8d627c4552b5ac4ad231390a7a2a9588093697859c9b12f2be3592b56c16259c59cb51c44684046b2565b8409429d946055234394a3234428b590616e20d4b126358a58fe13e408a887b90631ea584189f48c2dd5f4ac0d65ba7618e162728730fe27c40936598a582da9e13e4ac970e52e225d5f05444dae2a5813ca328a1cc5149f57c66c7f12d4bc27c5a8a515e4bace2ce4d45156b296939230af08d25c2bc9b11d1cc2c45a8fe9b99608d0fe59ca113a05e9065b861d594dc61d3505bb1eafaa60b68bd5644f8bacd8468bd24c2242be3591a1464389d043abe49a7624e2c44389391a2dc8f93748cbb)
(br 114
(k 7 13 0x2943f8a318e528570a51448904c95a2cc5d19a0fe49c564d31265a85ac4995a2cc1122794a348568a5234176a191f0958fe598a88bb0939769191e1462cc9a8d61371947b88724e2b28a93658830c50c9b1943582d8a69361aca30af9368a8c5a564088f93725e0812945344c8814dc4384bc6b25cd313608f62cbc86589b936b386589b25d5f08929a14d5ec9949d0905d16509b13e5a8b318680a8a1374b5611434541c53316549cb493254519)
(k 9 17 0x1060d307f2dc619421a65c850a2a2c4424bfa822da9595a02055f59c1e5374b49c8284b1102081284b914109b2beb39374242845a9351729c8b395f4cc2ec1429b93620cf74ac2c480a4e2043589310626e1e48f0bb15ca10cd0f710a5087bace448af9352e440459cb90af16a5090e27616c2bc6b17232c970ad08f2845c88149c4dc7b82e93607f1e47106b06b38c9707949cb14849f05693948414290a0205f11e0ae419762044d880a96a985082d89991557c9f11e24ca5858a4e3384042d646a6a2b6a98809361422949a97693b0e126127484af92f1ac57c57ca325e9584ad5f26cb70b111917d336b3869a8213559d4b29e958a0893a962041fd2b54c25613ea294d286b78958bb54d231350932ed5f2be23458a864e4ac95124e2a299895a9e2bea085daa60b12ed23484f72cc142918959611769392e1ad5912b12eb7854cbb1f4499425c42e495a821422942ccb7126b38568a305196e49c83205090a8a565a84993b2822045c84b899099abe48c9b94295895893a46204b14549a8a28438358fe24e418970970fe4f83588f1865d834d394aca112723a2c24e49f061a865697215a284585092044d427c4d4b695a475432b258a425e8a188d24e11a48449c528932844dc939021064dc59c6b17b4ec28441a565b85688326d0912d4d48c847441884a565b8a50a9ac64ac8117a17a4ad3510909b4b5212e421213696a42274485610b915a2941649d50448420d7128423495a6a136409b225a0f23129086d2842948505b96b1749a8a52b4668b5404c7)))
(k 9 17 0xab4ac294c31a61214ac2344c9a61e41e4b12cc112618990c326a9d8264b12cc2d4669a6728508c331c2ecd10671261562ec0a34f4a095652c28d234ac53c9193b2ccb70a096529695aa21660a3224418528e21e4409ca05e9469c9454ac5152134c34d2742416d1a62dd2b0a51422565b98e14223440a4215e2645288139419a59866a563941e54b0e521c2b44088d485234245891d2327189585988d1612f4a105099a408668e5265150be92750c4dd3b12116a33454d4527295827d2115a2d4264b334c32c51cd110626c4f869966172344bb0b92fa142598be93209927d1917d1666882ccab26e58a561572cc5c8b11425d89314620d4308362c2ccab09f4dd231371720be4dd23256a9827c689762ac2e4d31964ad3b45454c5f52b12140499a3a14b2cc918a98919769b85d8504ab09b2a2a58b18fe156469662c651c4dd591375442244ca822faa7897a96698a5aa62a62cc8315716634c98a469582f5631272cccb12b1a632d3b424f7)))
(br 142
(br 128
(k 8 17 0x1763ba2629c44cb31863dc4550705b40c458839a62264d89d8b38a69761a24854309f1a24da2622c45450d0730c17668a3e13269a6e0a753c2a265b162064dca592125a4ed0717949c25c4ec5450341ca8a064d45b92d2a69593709d946938a759c4d53112f2cc41c206979660d92444d84b14a2a29885a96e0d91a4588912cd2b0d94d44ac1ac89484f709a88d40c51c20d531b24b52b47cab0214a54b40b3294498a59368988984d95aa19270a547c2be51d2b07952d033645d49092d3442141a47925414a9f90724e22a295032441e4488b71125a98e11540c1628184f5031034ac9911316e8a9512d444c58a5a08191256a4249ce3)
(br 108
(k 8 16 0x14e13e658ad1369092b22608b15a9085d80ee4da2614e8788997622cb354c73113176121272898bb1169b85893324626e8989b976878176a1a6e2a63fa0e6886888b40c21e294b320e09714a688689764d40fe59a42898484bb1364f84f986256246598879864648b03b94a2861061648b27c5384b8d6116294b326a8197216707b8688635452f0cec59230688d6958ab83f9233dcb311947c464a70569622e44c91f11a2953540cab044d71174136878a589e94125a3449b44c9d850d1326a2ad331132429583fa06528136ba9072948d0234a31061225989b44c9884da1e2268385288d28e2829aa065684e5130d126a455592922ec9693544c6193324e4ac59a824644844851343c30c28652a26838418b340c51c912e4c7)
(k 9 16 0x1131134ec5d83c838840c792b5211215244d541226718878ba8389315a444a4229aa4a6e0ad484819561592a24b50302dc952d5130f24dd1908983ba065a8ab11326e272559222c216a389413949693225a166266156b7a6a22aa195916e206358da09951d490bb15626496a6a0f2276488a19165e881848a26454b35842f48a89f850c9140c465130872269a8da1125aa829c8b10a48206528a22448a97a05e94a3cab22dd390794d55110f12b40c14a89871a0629c4d855a0ebc8a393509b41c2ad030a70772ec8188b136528b759c43c3583593540c13635a2614a9c8819132ae619660d307311661a0e13613638c8b15a14a5989f1628787192e15a18e4d8af8d625ca593b0b72cd1306985e9064b8b31161060f24593e17925c5994a81a86909720b926e0a992a24c7747c4d92b12b172564918a1a6e8397609197217299a1e31cb314326651c8a92332c2869c8b989727613516e9c8155791669daa62f22a69ca42398544bb1362729bac208d27c4d8b710611a2dc489665c8bc84989516a9c846a822e4624448972941b45a8e516f4855931d1305252714b32c49a0e272454938b34ec4d48a92748c9995604597224c5991a1ca20e3f82248d164244b912b20e2cc992ac0da9c8468b357cc708f972091234272488b9544ab1c412225c599721965289308b54d4340cd1)))
(br 151
(br 129
(k 9 18 0x28a2265189325638c5c8658b3a569091527a4c4b112529432d4f0b90b117a909c60d92c4196b394a2f51314b0b917a408a09622a652a3e1c6204344bd0519c6588a3972365431c422a809452640b398635abe28c919470afab21b24248115651c9199629450c5e85594a598e305356732c9ca262462b29090952c4ac848b30658ab65c28cd116658859851d4532c484e32f44848794a1662ce65a26a88fe0a3a4232c958f228aa48911324e4272ac92d06b50cb9038d0f39443d390a14b42ad1f0588f290a020a753c2ad2124a24665865a1e18e28a91a560b34ac61ccb44c2ac28c7113254cb5a3e6ca6a0a890231cb3043c3a9395444889593e599722a239863946166498588a8a42718908d91212853506189a946638b110911531cb30b11092cc6510918e2b8588c71cc2ccb38408c744d6104f9662b29a9470a250cb90b138c6b05384546b59c9aa5611531c1fc5714e59815c6b14e8f83391f03faae2b8be0ce719561510fa688992720e638c454ab4041ac3e9b20e34046ca866591a26a4e42ccbd0b58a50971665ea425094909d15625d411221224c85acb396612e2ac1fcb34ac294a708712e89a120a5244424814c4d3)
(br 135
(k 9 19 0x5b84a9192122b2729322022022645ca9a5988498e3449088a826561424a88a11092e425aa69513646893124240832cd91021668486c92a3945c9729583b98e274b30d31cc498a307f30c1dc4acb325a8984e5011ca7184855f12a4b44c8899a21b2999361432d42d52116665ab212125aac89e9b24c44853912140440499125425710d112b404848618e331c4c427a71a02534a88d13956529428aac94d0a199638c51827519119664b31991315454909d22a5149892a95825692ab25242cd0154c44c618939c6728598c31c608938ce50f228696896a929084549b07f0f212d28c9d32c28d231251721e44c966689620a34844981f45b46444c1375645b89344ca114c9887709892738ca70958fe2044c8be92214e0b63baa624e4ac90893a967182dc53a561cc9da8a5988c83c9a21514dd0909138ccb2f44cca18a58a5a022622d6359421465889d38c6989c8a2a86545131135ec149395012a21ca1a2a4a6246413a31cb33645ccb3a722a269a5615a09f274488919b2484539452c45e83c85894e24e6c8731131dcb31011b24e49932d35)
(k 9 16 0x15915348c2acb70a28ee28c564a2986132294ab4ac4ec30c1a2588b72ad2b09091a50ca084ad232dcb345454c5c884a422564dca997a2f62e495a326993513728a1669585ec5b9194ac9a9568085c89ca46282584808bd1728c8b138c0848d655a5621226cd308c9311329589597a5042b63454d2f44d85291a5c4464994ac2e69194b2b6a08a5a9e84891a860a112229ea9a1226a8c88492b29e4c9a64ccb30d12124ac28695859a923951926a2129099609b2325582ccab32d013dc21c2f850ce530cb383ba7e1cc2c45182f85b8a617ca326a9b94213f30d6706314671a5612e0974ac3b34c31c2f49724c2dc498b3a5649c639660772cc16e9d8c712e1dab624e15e849191191593941dd092f43953505c94259c9f0b115e2e4d111912756cc714513b1dc63840a4e598a89191a628c9b887167146718c712e958b60bd31c51450cc75c44041e539139364489274d42e49a84249731d5b080ab24644d5432a22c42e663ab6728464934fc5189fabeb389726e1a25b84248d1192f4c7139137544265193953b0e32b22049f1a62a24e42c51528d3705c9a6438454a325c63831d3922a514454e327e5b8698408b72e4639661a6395354ac6b1591391192022e54d4fc424c714d4ac534409a21b213e84880a5a26e4b53929426427cb885b8c74e456ace24e122404c716e59866d67109272ac9014ac5c54350413e9f859a56202689624d84049f1393449b86c93910127c4dcd15c44e48491926a5e82749ba12464a19013949589589fa123943945793526e688a28409a25e89a83a9a25893907292738d0159c1dc3984d52720449c9d09d15cb332d13)))
(br 132
(k 8 14 0x1031032842e4b30acb1a68875564458d110228c3c8cd12272822ca107947c62c34ca114547d0318b52440c4fa7e14d14d2dca29427287b87b9222b249c791465993248449c2dc102b7889a7e7b94f0e349cb307b95724e59859972468a38b362c2346985ba5613a2b4e50a32cd1f262a08285751031a292895a424b498898a9a1a22049f87b941226598519ca2829096e153262a6859a8239490a4e2ca494a68509ca146988b2a82146968baa426994a18d41d072ec6583fa26b7883a8e4795b1131392845652b1961f51505152b34c8c89596e2b69387ba2a59828aa9942282394a994520495aca22c9394b0b94aca79660792cc518c328240869a6e0811fc518939165088394b16544c12cf723c4645952732d8b16d0b744c21d191a628d1f14b4c4bd)
(br 138
(k 8 15 0x618da13e409612922b4579ca2ac59827e8c93240d390ab1725244a9221ca40a8211f5049590336411a5ca4209950c939a211f2768c8b311332c4ed7b0ab2dc99504509211412326cae2028d4115940d192564c85b943344504d959449c5d43c9431590f2a4a420f24c8504d12b25c82dd5928616e4dd7128247ca49b22e22e240d3b11f51c11eb899613f494bb09f9492cc1fd4323e95a325889d838d5912b2e521159204488990b92c448549069972a0847d3b16f0b15148f15938c2c42c53b204b0850d2b1665ca3224e0e69c8b9344bd)
(k 9 17 0x4d41dc56cb30b329c49ce35244b49a9251c6ac89a8cd09e942aca7214250c4e44f4b92f427a718b09729a8a29491721ca4d496ab22b4b148426a909650b9262ac8484a728e4c4a19275242ec27a5997232c51a726885249d199143159205614d432c458c34ac4b5210731864e450d210b32ed5312b1492ec4b41fc3c8cd4d4b327226a909726c82cc51a5a2d42e42e4b70b927e7b85da4e13e7188f26e9c849c719452ca9a88f26e508b1093a8226a9c8958f724e1729c9662562829c82dd2556458c8792b0b94e535344d909b88f172ac84f95b5045642e5392f4598bd1722b45b2824ac659022b22b2272ba92d27a52941224272a09590a5624d105d94123426ea18b92942e43a96625a4ac8136450c5685983fa8a2843dc8f62450caf2c52109c8a29393942cd2b2644844c8e52f42cc4ac813641664fc9aa8a52c938a188f484b14651308725624e272929a2139344524564bb1865c9451329c8579caa18bc8fa1a28f8b28c30992b2b08698ab54c17a5ca8a508a49629a8959493642e44082b4c49620bb49d411473448f01848b1755646894a2b44084797a116172a09b22562ec2ed590bd116254c32c54305c8bb50c4083c9629a82864ac9caea34d590ac97aa293d1592729a94290a0e0894845c814a6988d26a90ab22641e490a9226a2e54101d490a6a26a484bd06996a5297226498a722824e4d107715747c958599ee166658564b10c6538959211574d47f03b8f711f29d35196468539574c4d909ca6a51c4ac438ab9ee29c4e54713508716551d4147c99089172484bd1710812729a9473645c44c52b0b33dcaf8b892b55c55d1f0cb51cb146503))))))))
(br 123
(br 142
(br 101
(k 9 20 0x3144c8951262ec4d8bd0991b25682549b2c41226c8b12421a424d1914a2a2849660bb166c195f26622656889ae60b344d630991b2234568628b32940d65692e81856899abe3153b09b1212cc459623989d87309a8d914a3187b13f1cc15a25d21073464294549b2c18548519d29d85153527e648a29211834fd5944ca583d857d211cd330732568484ec3b95e045a76bd9462be599731214cca589da562ba6e22e15e958598bd1cab18930e64ec48458c549514ac7291928c4653317b2a263c4ec13ce50a959c2a4630e514a5eabe1524ed2b09089957cb309b1528ba26948598a896d18a8189318c5791618cb330621c4d854a2624d4b1174cc22e395734ec15e31893166b184d88e51c2c6a5903126c38568c90912945a85e9d21ca548a7a424b85249a9211dc5988b4dc152325130b32662fa1265f58f17918a9da2622d210a920e2cd490e918f5048394926222d350a2a02524a3889a5a4e49a9070b34950357d1b01ca49d1711718d7307f2a54b11b58c20c26c95152146b1a5613f25e809091592c259c3995745c1fd2b2cc59c7493126a1d28c84d8971265485491924e59a6614620e4a899a2e0ce5481528b90759c934ec2c45445493924411215e548ba2544c8b113f465791350ce2d4398a904d1fc3648512a234b30a925a424a89351f446428e9c94b26a83854a566483e892a6a0e2424b31525288a9212024d46c8b109e9515f491232988152488acb2e9788ca66192122122bea320d654a7e11a2a4a562d032ac2942d44b8ab15108b4d4af136234d9099464908226579324e49084c89b2144a8bd3a426426c5ea5624d0910312f42451c499360fa26c5049bac695880849a42534a0a361268988d133090a8e2e838ab24d4af04ba524048489591b12e51d21294a904b94a22c364394990469ca5295e08d2bc5289528c2c23e83b94a22ca93250d)
(br 131
(k 9 18 0x729232360ab4e49e91b40c4d826cd90a33242aca28bb2a2848a9a52958699034844ec4ac242a79351949da2629e398b902bc6b08e518932ac106558730f624e4593b54c2825589352c1812a45c8c62954714f1fc2a53b2ac2ac8b13b24c54553035956a287340d6709aa6e1265245192112d2921f49a956919630a48bd95e55aa617613e22680a6a3953b0a995248cd30528931532aca90c93949aa360ab4eccd97b31617b51cc59131354ed5313b5144eca28d60ab2bcaf8919268da06bc814693891a6a2a4b197654c1cc1dc51a469d83992652c4d8282958934d44d4958a90d69d92112352cab0a28ee0bb52495ac61cc14d531268d85191b13626a9589c8a92f61269a9454ec2f48c8a79362ce54854a765da2612d4d41624dc952a62ad2b242699d22a627654c7b24640c1522bd2314a28c8b12d1466991b31411b40c46d732ac4d89c90358c939370578a0a06a38578a89212ac834ac24c9593728e5d8256256a8881a82484af2ac6c89305a9212a255a36a98a990334d0d)
(br 89
(br 137
(k 8 17 0x749191152e4712822a44a531122264a892120231e8c891972578548b92142525044893128a54490919194930a9835a8a488a913215226a544914ac3d89b92323251850494a964349314b10d56452cb70429721cc9494a4dc9b36412a9b8528498b74a42dc9b194136748d951426c26cb11b23982eca512b48cb94b427e53cc18b61acaf8930f61cc53d0d40c5bcc68b528a2da6c9370548569b29a84d4d929463cbd09513296863d4f2dc29e0f9260d953d0357d1b)
(k 9 18 0x464ab27a1561b24da9e9984c92f13d2946c92d4bc9294112f4c48c8c5a7e5588b0af91913117d4653322e55ace818558be8b197208312c458528bea7e14a97956a7849ac229ea2a064a4424d352c4cc9a8584848bd34d4b1332946ca6e0d94342be5444c8a943493055962484544af9b2818949312424b4b70d914a1b29aa6e8d8a48d91092ac8da4610d04ca1a6c95652c5149c9511b22621b252951162be845ca515f5241b252aa680826cd92a62f4b746c294bb2b224e404a590d2922962ad1712d4ccd3097853d1b29620207f244a89b2464ab5f44050d17446c5c819a962122446c81947f2025495652a061724246c8af24e1190bcab17b06ca1255a6e0b91169b8a92a24949e9312325d85451546d2310107f15ea986ca9e09b43429e3a50d2ad3303b97f29e5451b0ca4654b07748c935cc2fa4d4991522345b89b82953762c64d5729254c264d94dc2a68691625ea595e3364dd4f06ca4ea282f46ca9e15257a522b89394b29e26c5cd3746c364a29290ba11626cb714928a9a84d8a484596e28286820d2921a5289614a4245b8d918c232a28af4d58f1732065442ae2444b292be8bea6a2dd2f0b6909294295511a62dc524424a549c5253554c650a903f94a6c94906c90a5b8ab86c94924e1524dab21b2528364851365ba2e136968a892729226eab8b3a5a53d5317d14a8186c8912069a95627e091156849310ab3642ac6ca06b18a49152bd230cd14917aa292d046aa2868a78488d915225a0624a31440d452e6206baa5e26248448a2a22a265530a2a1248498849d173644c50d0d912d4c490a0652853d2d08526c26cd913214a5e8968d92c6b996e2122922a22ea6ca7e55c4b0772bc9b846899455232e52b))
(br 137
(k 8 17 0x7493b0f64341cc5b0910b946425a8c8e68c87321a2e55115110e26e4f891a323887488734c21a3991a0865482453508d2a4648f65d89a92e40c1cc2d43a51b1521d8a29762368692603ba7629e51851a46256a98761622761cc9b9462d91b02244a95e1d256a364985882f49724c255371ec15208693e399920e60e6a29213a4950ad28c53c3b9260a93a42385b8fa448b92ec5313516e0d91d211945d29152329264fc2964ba5627e5d82b45b8e60ee24d1b1674a45ca762765181223d9762765789d9469b8d60818bb2bc6c85a92686814a74976435450e52563652902bc634acaf8931ac36457886926252518b71763d8464748d918a4a45ba8a2bd4b04c46b256818bb2e4831211620e52bc5c82a4b92629687309c98a86ab20952c4548589010bb3a45caca12e2c4632942a45d8868a92bc9306d0952bc9696e0852a42e4a53649b)
(k 9 18 0x1171172bca48d92ac3b85588e54c458a48e9252358a906351c5285e96e5c85ea1a12a5583ba5a4ecd310d4cc4242e4d348c18c2ac51c5048cace5784fcab58c58c9f11621c2fa55a7635a0604b1f412a5787d2ac2dc3ea5251825cb71762bc4f8319164ec0b9162ac93510e698ee1a65186983e9465592314c2a6b9828a39a6a2a53b09f039aa65d89aa766984fa962c68d93308a97691815e58cab24e2ce9d88b0ab09f4ecbb4ac4ad1b1ad370bea9e4dc2bc17286a8e29458cb718c15e21a5b8c660d7313705ca1a36452824421aa3a665794925a2c66c8c61fd2b2ac0da5b9171cc21a45ca48429374ad632ec498a30691471569588a85ca1a15a808a921428a958a32424dd2d0428a94ad331266993609f14a2bc4b40c2bc4f8c610ecd827d0315e4589b22e54c5d8629030a514940c9097216e2e4e951417245a521720892bc5c85c94715e5285796327d0319b28c4d8529761a6a98d94342064c4459729185cd0d1d240419280812cb91353250d1353a4af1732a6a482943e9922e4848e94b428e848a3a1a6c8938394a522a2e45a95e22aa48a989f26a58c939b20af4649aa5a1724da2e29e15e86846ace8187493148cab4ac83)))))
(br 139
(br 101
(k 9 22 0x398c508d92ea19330ab1520e51d48d8ab121214434c5143454af0910ab40c1d5432769a85d499a32408a1a522364a42b4ab2c426650c8111b2c49b0a6a364348195710d4e44e5330e54a49292110d4b4a54c44cc1ca949215f4a089e96146c628a1a0656c9aa024b4485312562828692529450d3b0811922c51951423c1063d8ab2bc20c2ac91116b985a8c615a2b280939041ace2acb5a564ccb308dae628a22c18c4643324a20c8f22a48a86045a022cc8f06ca860e540486ae64848310d4cca513317320c3d8999561621624a5330cc162b994b18c9b49c266a695915943428a4d859d452e6939331614fc43459d455045b0a096150c9db0e2521caac94d1190808ad5f56513b17aa0a8a08d50c2353b2829092e16109326a3249d0912822c4349021252ca488b1515191452564f49ca0213628a2d4548694049284b88f4652952d130b29412925143252d1454e54b14b0a518a515412d61065ac55aca958938b30c50bb595132d69f92f1730bbb66598930e6ab896855a562cd5b11908f0e6ab89ea5e818625134ed09)
(br 137
(k 9 18 0xad17216e17231817c3312e578234af14a2048304e90d2bc7709994a234494b12422969482052911a419420855142967289f4cc2bc832429693608326c09f4b4b117a2525793516ea585789b25ca98f618a2b22c423c9494228a628204c5294569361ec5b04f8852862665793654c3d8e64ec4844d93327e29aa193d4a49c93525a2522744784f89b205191651394248d02bc5aa5232a02a58418578b38b54a420cb717aa58f608f1d20d623c74a1250c4a50152c2bc549364354112d109202a5aa620213e90a764984cd4d27e54c05ea56a2a124f44a52d26a28a16a9485b8814ac2de95a6a5042e5394642824d5192b258c9ca4a26a5150152c4ac2e22444e8949022e5192122324acb8a8a28a80a96d788c84786b08ca964d44b5271ec52d434e4ad8252a58b680854d4b2b45142b52d26d8709ea9653449457a824d42043653516e958cd9530d61ec54ca09392e266c4d58752d2d12b09c9592c64054b2b6a088d08c90152c7b63c14516d4b1352323da064182d85152b424908a585e8489b22da329196604897a95903035ad617a28446a56274770e61422449992d1ec0ee2d896840a963d87327c2d41ec5092b2cc5c9060831429583f87625a52c7b0e65b818c4656b5149993f063106a592114b1ec8192e085252408514b2a52204a1040a5a588594a125a5293613e4044ba76698a1850a462a628691847aca5e8af084a469d854c9193b61d2d0731231dc9d8b79631ec1ec6b07726cd30a6a4e564a08cd98b4fc464c39090f6ad847a7608f49d5316c344849391722722a6909092bc434849251236045152107b2ca9a94225617f5053f12754d2d20cbb)
(br 89
(k 9 19 0x26623228aa59013344e494a125642ad310a4a964056309ea66156b596317652d5708093329a504b1a969380e69e840a926985ba02a984f50917113127a2629a94148c4d5334644652508c95686852d1b26a236a0a02ad8ad852a6220293855cab15722c938aba7258c4951b48c49c2368aa46a994b1310cd4648492d24a18a8aa0627e262a9892a96272938a5ac60fe4d9a621a534aca66b98808be94d13927a465590732ae5d9722962725caee1722b28a9220a12e49b1232bc4548690158c282565732c629a504ac89c97658d4914923680a4e20229294880a724d4928a088da4a404e91014342c5193342045051b08123694880891a36528ad891a365886993698a8614b404a08bd24a4b42ae48d2917a4a52321a52cb98aba5a5246889ca823643146052504caae2c51526622a969d2ac8a29491413645e8af09f16296a325c8a0852a1a4b48c829aa2a325888c8ab94a5253509b4543652911509f4a4af4c41ac2843653506b14916c4297305b2845f1fc12c2d89a9a64647707491a2325894122c20252827c4694294880962464a093628226c22cb14b42949188d08d16caf3343a44346c8b14e44352d0b99d28a8b9a620b9a1a52d594044e49689a956515410ac93e2f42ac4b56b2e6588a2a828ca4e1b222a3146c945264136a28a09b255ca5127096204a088695e5e86c96d0a1515294252b)
(k 9 16 0x5b53313127626658c0d94c4a52bc27d3506326a468a9857ac65d8a48bb25a5cc2e6988bb65c1026c9723649889e578a59732845052d2ad6749c830be24e10d212152648990af0af20d3508308350529063234ab58c458d62da13128a4b94b18c2bc369490e51424b43a418cb94353307f15e419561025d9360594558d627d8b04c484acac59062597294a8a2844041aca1604b98594b920c404a28b9a2aa483b94142422a0a1514a59414246b2f56308522a4cc9c88ca8a28a848a0931266968a588d13222a588a290d2945652d2849b0a10588b917c9b09a88ca9a5046b116558b38ab27c16a5152d1425248317a9385da7669a5617625c29681820627d19296a297215e95857a4614a1162045b9726985b8529492ec918d92e69390614b2e628252cbea9215249a361260cc419422522c4a0842846292485ab05da5252ca1086942215730a5152484a292669846c998da244908972bcab936a18398318988b940c498bb09b49c9993b12717291a862ac8f))))
(br 148
(br 137
(br 157
(k 7 15 0x4547292e19c8385310754c3442d4e514b2a45f11e1ca26a96872a4249408eb3a720713941c45b9a214223cbd0a52a5711151022ce5e8a90573942728c57c3445683d9cab886909aae25143249c8e50ce13ace658235671672dc5497611a0a959c931350bb2f4688f6126728c7854ace6589e09aa4228659c47946b88af96f11ea2859d432f612126ab38b3a8aaf9264f84f827d3716159c2054f484549a612e12e6586b1372eca284b8a334d2b)
(br 199
(k 9 18 0x594bc95914b2b2988b1ada282b08a584b54b584c2aa61a65b49aa72be94d2a61414ad4525a464634316a28d32a6cd9932c617641a4e25634d3312709caa65db0e1890cd1ad1907623c394a0840a5625a2d8a29394d44d45c5191a23d96626a26a4988f32c4ac4cca29ca4d862c4da8a4242bd8d5341ec4d9a6a5ace2424d4282b38b5a8a959332a68380bd126594e50e50e52cd67464514cb14532e9a8368d126c69a962c6272ac85989b16727d4b4ac52c52ca954d6f0729361668d8318729361363d86588f25626c3d966a58a997626a5fc26c43a5619a256be84cc9b5ec9694b0729361ec514bb14693847a32cd85b5393124945857b61c5b0810af5ec2049b2961a22052b1ca1725985995a21a6c9061015ac418569361665d94b083041aca50a5669a9e26616646c5daa65c44842a659ce92324c54522a59492902242548514b28a2a02b39531674846c85148d07f29509109494515153440bb5148aa422cc1665daa61d22cca995a0fe2ed6714b1532cc9f2f42a424cd10bb2f420c9f0d952cb5829a362963586b52132c454d6953145404b34d453426c64a9e54d0d14b0cb24c344988ad1625983e8a510e32d1b041a9e5fcbb13128a4f458857a9e1fc5fc9f24a4d8a58b314b26c52c5146732d673955f)
(k 9 17 0x9586593529a2961ca9b8d913e59ad626aa984dc2825aad686850d3709f0c92f4505531532a295ad68a84f8971a6282a9853d414854524a0fe26e32c59ad61422b4d310661c3654b4d429e52d511623340bb4dcaf54ce50b30e52eca69352ed210b34cca28a78a79662ec2cc7289f20c930b3266b584982cd434849a8d614d26a598e552c24c404b314d48472a362422422428a8499ca578d926c3945157b21a4d4b38b1121504cb57c5aca982847f1065983fac612b1ca4d48cade2425797614554d8715357c13e2bd2b52d2360427c749011424e41193449f1150359a28c95a0cb344c909f404424a959c1ac4d862d6713e498b393732ce50e513e8684dc7b0ad2ed530972824dc4f82d9671452846990d26c4dca794128c3646586c93634d190a354ca58834ac54c54d870d3176b783ead624ca5a460b726c27ca29532ec5fc1ac9a8e552c20cbb09f16e2a49b09b4349309320e8d81989a9671763d8345671ca434930930af3944d8c665abeb282c54b29e2964cca1b3613612626c7b11e0f626c470a324e1a215e729361ec998b6b3828c7b14d2c4658478812021ecb34dc16ca5a82166484d316726e059a4eb58a916e3d8285872ce41811eb3a4e1ed9b13512616a5147b52c0e65987b29624d1b54c5144644641ed270b51ad4b1194dc5149990d2424d82cc5b13669ad62ec9f0579460af1ecb303e8a51654d472a964982e95909f0d952c9326c514b88729712cc59c5094532456996126a98658931368d8908e526a16ea984995359c4f976af85d96f48d2d)))
(k 9 17 0x4d8394b346c2cc4f8bd34c2852b2a60518b353ca1a5654c53d1b12149caf046cbda8693a462569d81ca5591e26c2844d8d34ac2a648c1a457a5646ce912b27211e5692d2c4b333448c2ec52495923276909022324ac4189b27c236a492308129248d2b04ca5620498891a9250d57099123234af25a5984b88f09f2cc8d97a5c815e6582cd2f2ed4312709f1270b354cbb34d3709b13719a09f4dd312cc0509064c4ab131394b30b31ed4f1311312bc1946889b294cb4cc3941a4a785093114f2ad7d2a6156a0859a6e5784184cd414c49b94a0ab26c20cd316d2a2504b30ab26e26e598b29062a28c8429a6ac88aa625c8204b31160812ac8304da66b2820d6534ca9857a8266a5686849c8682bd1932d43127484a98988ab99a51428a66a32958a187295353c9885a99a2862cc2cd530e52862cd2b06594a68a8a29e28aaf89b4851b053d1b32c95a7680849ca5a9e22a16648d5313f494a5892a769b89b12727627e979962fa2fa8684f4a896634c1fd852ca1a64d83453d20ca509b2462b557046aae4584093a2f4b32ca2ca5d8b38b334c544cb276a28a89230a11664183688358c26ea894616628ca90a128e52c2856528a4ecd349417a2ec658af156be84f8ab0814dcb309da6e21c4b87f1a62aca310654c07f2f45796691a2a95a120af4840fa519332c650c41a56256145424ab0ab4d451521149465230ab2124985692b26c2f44dcafa8643441921041ac69589312b28c27ca49091434ac9a8a2a329197614658c434434ab28a9991b32c24614a969494842e48497a434286286459472ec569015acb188088354c2b4a39394cc13622aac972116a2840a122f52b34d07))
(br 151
(k 9 18 0x2c611a4d490aa69b8958959452e684a462568d84542624251528c4551b08497a69a563588483991b1dd5b090aa64ad4f0d350c4543989314650c9984f9a60d35249f8d14249b03b93326c2ec52a8606b2ac136558262429366984d946b295707716526c5ecb995e55cbb4ad0d15b11509917a4dcb928a4c4a785148d3224c50d12312326e2f42bc9193252c55ab284a561569983452327e0bd15615ea0a468a93305f15e17a15e17c98ab28a85c51526d2b0ab404534264a288109b15e529155649989597a12b2f4d34342a6a694113113950453cbd1415150d0808399b25289129e2bc434a699a2728c8a0a2ab8a36b988484ad4f24e2e4bd1625048d88da9a4d45142c51b4054910d0a09491455c51b5cc26ca69352b29b88d92729e5655b21226e494a7a96242a1884a461ca99a5a59815e264a911a558b1a6a31458cd329e17c19a869312461722bd150ab24652d090ab49442446c8a9212629c8ad1caa78a88d318b11507742451896918b19235cc24ac5a962bca7853c5292114f4247f1091acab4acb308a8d652c9d835a1aa1a060a514f2765588198a3945494a34440d4924224c4c4b346c46c2aca50974ed2b40493893a3249412e9889aa6e0c94c4ab10e2364ac4ad3711b40c4acab2bc49d4512b0d150cac9368a826a3647507b3253112b0a140464868895952325310a93949689892b4e4a50a507f50d274340c921a518b1a822f52b0e61594ac2a29594a2564096624c0c525d0d12520414a4ba8a22a494ab05692e20455aa2818629270a32a53b424cb)
(k 9 17 0x2ec5c8ab17a9385595724e4b4a5087564524af4842764aca305b2cc10223d211a22a4649761761465452b0a50bb1ca5e92b14d5c424cc94844849393725aa08ad93b12b27e9292d26e9c82ed2112628a4dd3b0874b53512d1214ed313a51320615725651d45028e818bb51422cc52e50704f8599452c495a06504cd058ade28657c4fc204b310723c595432f4bb1392bc5bc9fa9628a1455bc5db1e4dcb985daca9589a95b146282a58933651314716513527d131352c440d414c414550d492e6286395650e544c59847a7e365274645644646988da6e28d2715613f2accd1412b21566685654925a938504cd0bb5645788ca4eb996626e24e68a7628a4dc2ed3b1dc514324b915662c830b19562ec3b84f85bc4e5632aeac9725981dcb92bc9da5613e0fa5c428a2bc5b5bcb307f13a204a30b928a4185982d93e20d3f0a2aa24e490847946146afa7623216274937159494a08a9841a7e276bd95f50c2b49fa725d8af83b89d4ec2d8324bb23c9344d1501215356f15b55ca54c49f84fd412b68c8b988d2ae9282f46894a13f2ac23cbb4545d42451527622a698ee0bb4fd251412ae1a69d949515370818962bc9f10e2dc830a911a20cbb0af4dc28a3b9371564585d9a61572bca308314109d4c4509372ec5f0af10213f45455c5593f26e54ca517aac82f8bd2341b2b792d26ea0966958598ad8bb0bb262b795f26ea9898a761452be9d8af81dd5f2ed2d48454c1dc0ee5e8d928a4b4b310eb781dcbb18ab284f90617a519414ac51496892a9659457c2845990628a9097615f2ed3b4fd131210a6a42528a68a540c95949121316b684b5032924ad650a49762742f4b90479724c8818d317652834c5d97a508909560bb2f4ad51413ea28d314662822cbd16517a3152b08f3442b54d0bd5252541d09)))))
(br 116
(br 128
(br 139
(k 9 18 0x418358834e420c52a121313145050914b474c489ca6a5985baa622aa184d50d49c324588af14a2848882c4a92ac15ea18e60af18c3991610f1564243253123a4d90724c4743345d13921a528a4a4e136888b098a23a445152cd1b08491b1431ccb34ec3144ac50c9a90d2944d44ace54a4252959629c89a89aa1a4a447a4e14b4a49b9354844ac5f4ab11e17b4ad3708f0f24da2a13922a9a89ba8623c23cc524e9d841d6d0b350c17450936296498b6a2208f52d2746cc3139143474295092622724a44a4648a55844844f56152d270ab0ab0ab4e4c313949c94a5615258427c4fcb31ca55a7618a14952c9fada292a18b2a8e14a1666288e9520d2a1ac226250c61ab61862cd2746ccb09b12926a23c63866a1a9c84793721a4749a95205791a0fe528b14e49a9ca21a6c825ca523a2c24e52926a23a9ba4209b1372a54d282152b28b718a29a4ca1226a2b2a594149d1303b95e22c4b89f2c44d89f15e2dc4c93513b13b54cad1cc18a3488a9352545984c82b473475535f45a43989d84fa568a93907343d6f1111fc2b25787f12e27c454b326a1624d4731522b8a484846912a57834a761cc2bd115842261b57b0fe49c878a113518a9085990a9485488896212a5788896611d41c9346c135234949422a50d0cd1690fe2d2a4842aa68a8b4a7e0fe8d81fccd1ca4d54b032aca15a8aa122d246c255391ca4249108a9664fd3b14d23a4d5212acd3)
(br 136
(k 8 14 0x20e2521ca30d0723e9d8668c709f14a2ec4eca311d25a4ecab0c331d070b70c72a24d4ab47c21e72a521a649c61a1a9584a89b10a22a628cd2549549c4dcc303fa4e599471a69584ecb3614254294b35c45246198e19a19a4a84a9b2868488c51492ca244a79621864c8669422be49ca53941cc4f4d92d231c244d34fd1b14d18e0c711e9f90d169534949ca061a4e9baa221a14a9a9b219a39486a3612b1b20b726cc725472864a6a1ca1ca4d93516e5084a89931428cb14b513)
(br 142
(k 9 16 0x14a2ec14a14a6183ba6e328bd93b1cc9525216e2349a95603b92b26a176a98ca2acd30ab32ca9143186256a983349534d0d0a30ad2ecc70a716625605d26cc70ee2ccad053a8e6282ec5d19628e698b32a431c454114d921a25454afa22c990af94e15231d4f0a932c31cb321a4983154906512aa39620630732cc244954fc4dc59851d6132c26c65a9e9085989399626e3ba560731521dc850fe28a90a1a52855812b21469254214a1a422bc31c9308511610a4a9215249b0a1a4249ccb06692a869928d84dc4ed454d42c24d5374ac2dc9585b8a92ecc704d84d9b2869370d914f66c5492b31c2dcd30a1a8a26a294d90cd98e9685ba6e16ea99760e634d3b02a50d59c2a53b32d3f0639264fc9ba9625643432c9712d31c49a362ce166a281622cc5b92aa2a7e0b09764ed350b34fd370255451714d5372b2958a2864a6e1622443ca6a4f8958bb13f26cc745428a9f84aa5a0e69d8c384aa9e2a48714f12921aaf94b59c1746492e0792545488512d24cc705d0b72345c5350bb324584a294a9ba42898498969451610c35153b13b2ad3505d46c0a94b4515154d56708a8ab4d5530a31a62ecbb1a628c3f85da8a1a6a388494a14a458ca136254ab2520ab51c6487714a8d85d9132a62f6698a31352aca94ac5145589597612aa994b0ad34c1fca289692a8985249515a314514a546c4dc558c4a3654a4215a1212b49aa2622c538a30a91925d84d8a34ac254c311b09354cab31d07)
(k 9 18 0x734dd3b10d4ac434cb18e12b254549562924fc1ca618254c32952b21a1623942c4a95c4434930e521a4fc9913f0c32a295a822a64acc90c92a630cc7036541294b346c93884895a3629a59859a760c628a4991b1661cccb43c4ac16e4d44995216e25d2b5145f4499352b224e529ca1cc0a52bc4b8b72a64b425a5da6a4a83d9529b85d89309325c394619354dc2953f0e649c9f07f13505494a49c3653532caf1360ee4989689b14a5b82147712626cbb05ba5a334c94344dc584968e6434b31590bb1366484c91f25a39462a9a1329a98e898898b30c54ac57d3f1275241768981b44d8c331c18a49cc7615532924fc1621323c8b344c8fa6a9690d030c4f9130552cc8d98d2947928a2c41e4c54e413644c08a3698650845b2a2344ec5151311a2bcc90b691a2b53511b0a31869389ea7610a89845a8a2265994a14d2345298a9084ad7106985995a228b71921f409b27e2295a4288951446826d1b1074ac4f88796652889a1a11a294c53342ca9d94508d3345282b4d3286618a784494a658d321d2711e2641a51f28612e4988d2b4264c508b2421fca50971161fcb146c33423e618af2b447cb114a23690a5643452c4389708531c515270294cb276a28a2a4eaf89c9274dc2c44c84c92696a2613633434cb70690692cc26c49a261364c95a11326cb10cb2950f39529))))
(br 131
(br 136
(k 9 17 0x4349a9461fc08747423d412f4524b12760be9584247f2ac424938c7172418628c715649a461352ac93a6626c26c5591d12723212d28d3509118e39a761275cc830af8b58fe5cc24e319514dc9da56b182e6a891953c2ad3504a9623943957721a4d4a0a4e1569da6611d1fc5348e90d13e9381dca88fe49c8694a1ca8ca465d89d8c51364642ec27cbd84fa2e9d89aa3a9b886ac62f626a4a91920c1229d8a8a2a424909561474d4a4866a1a4855b028c4f8d66286310618a4247109da6ab9856d6b1492a241a4e2761c4ab0ab24e50462841aa24a49b4ac2425252712b3144cd1948cc30a51094f4275410a54852b1272429b84092152c8b22a09e98a959151b4256968812663b890a921514ad3512d055a5a454848969169584984189126d4745c2849a91d1352e4334a54340bb49ca50bb2742944c99a29c424ab0a5474204c51272c4e534c4844849998a25627d5121209f176bf92b133245350958c722e99aca13612a9093512624230c498d35fc26d630bd18e26cbb1510c6146628d30c50815944a93695a5a12b31ca593b47452c2ca99ac20b14cc939231335949d276266638a78c729a2c4a59514d42bc27c6b11e26a544a693b2ed3739513)
(br 142
(k 9 16 0x2561329a85197a24c46c559921722a4bb05ea4617a898668bd4d42f4bb031d1b39429d0f19a4b4c959412a578c51522e4514bd0bd0892a45c976a385c889a6a24d1508522a9482ac328418d2a384c92622a46c9c90f19a2329d8ba15f514a992b1ca9185788d95664830c69a725281ca4289359c578878c952455c214348d3524cd05595e1a41cc5594a14a4991608b176498a489511a618628e6156519134ed611151162ca918855246298e18a8b85592629452495959254294e50e50bb49c9c82e93b45535644910c29b225489a5a1354ad4527252c55ace2ce515090bb39444c0e21dca5074a904fa8a13e528c284da8a54896a6a071294e50a91124a89215618c62847c8d134214548e52942a472af215342472a7a28a46cd90bd152294bb06c94a94916055a56548a997a256c283bace14a8b94912a3953b50412a4ec528514954d45154912327d3905d92a4ec89861a2e26d2d07713516f28e245451b52b09d89aa3654c4d49d95e0fe52457a562a6ac92a1372bc2ec9127d150a397628cbd0bb13622c529173641472551b14513646c578ca09b46ca50952aca90a30652ec558559132bc5285591b26ce52c410e2e5231520d948c395572945789b1452462462865291609b50d5309f28a11652a5613651c528b7a563148a92a6194b1230c35ec1fcbb13652c30c919294aca3153049a9e52439a4626a619561520fe5288b14e28a2546c8a50a530c30d2d26c54caf15f24654ca594f24c2545488b12655a3612b63ca48a50a3a92348529264b4d31290a52f42bcc78a30af23649ade29e46c9594b12959d2d1452da2a6b394b0a557cd944d21)
(br 139
(k 8 16 0x242504b1252504ada5a8993611315952c9b0f69993b04d8c64251b0559432664d8e605ca262424a4ac95e42444ca126c8311609c92d52cb28b2a6625a94a262ac93066852a1215a4983f9722c45f13e1dc2a42949323622c8f093116398898b920d231130ad09b284cd05692126c4ac4d9212723f8912e4204831092421224c88990950458929083294af09c9092e48b13928e284568ab24cd304d858a323152d1333642ac2ad2927a4b53916346c4e44d52d04f94266a1a22626a9ca422ca26c4f4528913148ca1203ca769a823c8d099244408b156456458d6116129250c9a9422c529454c3)
(br 148
(k 9 19 0x30c48c61976528c521e2b24ed2b2ca4b45043685582a94224c23e418b79414ac8794a908991852c545090a5624287a9210f51431451c958bb15aa685285d91e4ac6997254c34a5a4aca995a4d89309b29c34cab0428a52ec9598625662a8a14314224cd34552120428a9c84e4af23e28e96a429a8af80f2afa9e909371212725142729a8ab4b5232c6066d5f2f6a7a42b3889857a6aa981b29197625a4d85294526a24245839ace6184daa6a18a89271574b4a285288d15628458a729d88a85152148c9da92176176a288b08515f454c3113276518a8a6a145454909569593e0498af1414b435ab612d4d428d211ed13051a269d92b11646c4b4a28508b14d42945792d09f4d5212ec49c62845885242a283654559458490a6a27218c3229aace27cb288518a26a90a5a6197a19a10643d530b924e5d8ab1391412ed4304ca2a2844cd350a1334454a99332143349c94a618294bb1562ca6186499a4d5230b916330c2ec578ac9868aa568689385da6a09d4ac8784e9768a8c527209d4542268c8a2a8621e29e8991b26c26d5314509d4552b20444cc56042ec6683489f2e48d82049a976458931352ac2043889c93549c3648d30c24c958a292b30c50d131454cc30c5ad13266969365084d4cd18a19a26d4507949c2045d97211b5149c93530d2104d889b0a2ad2d17f0bb484b192b5149c8c5504c7)
(k 8 16 0xbd0489cab294116230c23622d4514a2f54514517ab78a7aea28a5c92716b44c5149c8e55b5410409729683352d24e648628b914a2ec61862852a821765e854a8e545451491b22f461a4e1761769692b18d284a8a26a685d84f97a3243249315728430d2d4d5210d909084fab2112a08c3294538a926a14a2a4bd51414a5e93549c12b504a525a4d4ac8c92ac2b2428d925a0a913a528619320e25ea8a4d4b904c8c35642acc90c94d4cd43451421a20454a8a3141a4e55045948d04ca8a14131c484bb3954d08727613e0d2a09760fa518c30c3314bd1510bd2a45042ed391452f4e50e5282a68a2957484534545591732ae2f469a822ae1a6a294d5950d29509)))))
(br 139
(k 9 17 0x5ca8222634c659521a6888499474742a4bd057a5617c59830d7b09d44c9b09b11332c5995205722c47c8311126c4f4b334c5344ad4113d5d42e51d2624344ad4749ca505a49d9a651c4ac939312b23f93d4444ac2464cab25b808151ca4a22959362b42848d0ac92215ab8a3a8a84885ca22262408225750418b3136a696e2b69389d09b1962dc69a7a112474a084193a8694a2a85788315a14b53452a3e9b95310d1025052b052a1a419a623c23e69869a5691861a360ad34c9305789e9429595b11e4ecab0579a646c24cc326c232b28bd26216f13b594c331a56c4c49b0a90fe26c9313aa6a2613d1612f44ea4e24e57857a3212243c49952659ca098aca52831d2b0a939541098a7a32c909132f4694b28b2a822caa49592e228e5258d13d6145957d04894aba96d4442645853709948cbe84e8995c446a2a2620bd31d410c29322f5114b446c4dc2945c8ee0fe8d9862364991f0b920c46c9b0ac8529669b9a611b584cb474c5)
(br 145
(k 9 15 0x1732ec2f45d94123c698a70c72ad3712f2a65e88d0bb5944c8a50bb4448f0c729c594474a734d4f1152a25bcad85251d28a54431d4117aa785bcbd0a7ade8e88aa229b96623a1fc4fc939660b33143f92739456cb295226e86856ce5484cb0aba8a14550423c3b94a2341763ba3a548458cb0a11525d8479462e4bd4745e96511a0be1cc832acb70409765489d92622a4ec92946276628a29866393f116a28931061763b89b8932aea982a54521c1dc9b96e1764e85d8bd15a1466198e728958831592a24c88d0e517151c5d850aa2a68a88a317611a5097a14a8e8519370ee31cb28a796e29eaba8286a3e29214956c9094e28e868a28989ca28a8689894a1735bc23551494b30c70be0b355c5d8ee1454ecb705b97628cab90e9586390d0a34aca99450b71065d8cb47d0f0a326e18e2444ac4553728c3987605b8774ac3b34c1b2445510c70c74ed6f2cc4ad5b0439ca49a4e4844f8b31214ec8693f0ee09346417a7290f56c4e493946638b7a561ca2de9588f4dc5b12b24ea5826eaf97a26ea6887902276364570b724e16e5285eaca41847c93906106b2a822422ca7289fa4a889760991452f4548889229b88893a28a408a892718a528a293f2424ac8732d13)
(k 9 15 0x4ac4dc3944dc914ec152a28639225252b05ba6e2ad4b5c434c528831262ac5d8cb1694ec5ed535042a42b491145484484c48d309128aaf85993d26ea094a0c7a7a196a0a9e29e9d92630214eb086ca8218695a8e8d8a48bd27630a39462a8214f51c912429380b72ccd34ec1229da3e26c524a9a362361214eca532c2f48d8b911b2cd4b43c13730d3b1492ec2e65daa615918a61a56153204294a99524341ad2b34c51420565081126728958b30508921fd0d10d48459472a7a528435411ca468394cb14a196394c31662ca62862843952a297a29222a5157110d5849085956151c4acb89212951d46c2645e8295531665d91b13b24c5389593610d2946288d88d9264ecbd03b9669599614921a4d93b08113b294ac92d2cc959a6878b88b88a92caa28b2951194628a68b33941ca2842dd255348a9392a24682cc4f856902a284f91a3154104e9ca49447d0d0c52a22b2b98d923ea28514a90d30772ece510f28a8684d96eb28435651654ad4129427d511022345089730c394b38c714d1dc9314110218650ab2196528b7166126284564a90932dc1cc1dc7f12621ca52ecbd44d2f12b092a561327289594a598958b328c4dc4ec40966276494b934c26e959760830b731c2dcab4ac9b8d313d1ca9da3e18a18a31c1752b4f418a63aca2a2122474a395f27e4ad49454126b28628bd524294d3186115524b30a513aa09ca32a614ba8e50713152146c53495852a4225ab28b296f12b2e42e52113b31d250a5a62544594a6a7e24a9793b16f4dce544d11)))))
(br 114
(br 128
(br 136
(br 76
(k 8 14 0x20e38c8f9031a626c2bc8712246c4f8a734c6387196e2d438caf06b1c6558cb1590e35cc52d1b2cc21c8349c2cc418a30e32365b89b127136ac89aa761fca51370b54342952916a564ada7216a4355114b26e9a94d09ba7252d291ac4349b92925c146359734b42d51b0b331d13081a6a0fa6989da569da6eb595911b4344dd131812b29483b91e6286283c96620c3e85a99623c71a4e08698a9587d0b51dc4791b1c63f81e4488628fe23cb115628c9b0519360fe899350e34ec1f423c7149ca503142e922b29810ab4ec0925aab224e9696d464c3)
(k 9 19 0x262598f21d431cb2846c938ba2269aa325a830d151662c849c61a921648c8a218646c2c8898ea628a68a682ba6abc96929449c598c506998a23c98aca0b323662a9a294690a50754bc2543e88985921c28c9b12f16e52a721242448989b13516d0e35952711b1c6bc85d96e26ca50d31312dd690d314a26c5bab21131272ca9c8b729444c9b09b334451e4a48ac90d069aca26c62a9227e40c5b44da362ca898315131c653c9b94b21eac93b5a42628d85ba762d28b85ba3e2d244d2b5342542bc5999a565151270439a626e4dad29686997b2bc4d9c616649c66a1a10d44cc51131fc5b8bb11e2d28d84d95611326cc703fa1a26c26cb7295391a4a105592a1372bc6184791b1161fc559361c61b43351b21ca486192729244c1764d88995e9892a248910a70489a68d8c311b2cc244938b70874d4599c606b1662727188da5a4dd5b14f1fc9b04dc6b26c718ca1362be898e323c7912d0d31132cc4ac4a9869b89b0bd8d32269b8ca1491fc5250f16d1494c49dad208993127e4d8a55a43683f9429c83156511e4884da9e8d826ca693928422e4da6225426cb310f1c44784884d8f22f69ca4e2dce307f06d20e4d84d92a2ccab1a418a958e303c94a1c43586d11b23c629361a60f22262cd5f26c62a9a14e9a83c9134b5292c40b1564b687d49c5a81f4ac96a26c4a4b144c49c3a84b4492541c494962214af0638b71169c83f8592564ed29294d1))
(br 139
(k 9 19 0x8980931a6668d223e618af2b45a8d104f5692723489eafa32c6293116b44c690932bc5baca2ca2b49e99a08992632d0913627266a8a549354a42844e4af1d41223a89c942ac86193909095e508508b715e8485099a04791a568ab136948790ad34429644c46a1211a11a2d9572bc1c64994716e6682964f469424234cd174a91221422a448a6aa6815a3486288d16e848358cb0ee254af1364d4a90549092b2468950a933491504206578a18558a116a2dce31a62bd27069a9a0af5354b14d2dc38c2b4cb23e2bc69a520d32dc57ab20cb24d2f4242861361fd472b411e569261262bd2915615a1e5352b227a52c5593709320649c38c9ba72435590acb02a2941093ab247835857ab29496a6189a89a8910d226cad14229a4d49312912657861981252244b5086986122478af18eaca264c84e4d31c62ec2b4c30651432061dc988a126a718b49592bc38c9b2361352bc819312ac3911e0cd38c4c50324e1228991f1031c61128f9862b211e618ee2b24d8ba0a126c34caf2dcb10e305088f23eb682ac47a7256484a8a1595b4a0a1a46929044d0d242b68b68fa4a4106508794c40d25891e4d81f4e313619638d0d15623c9495202f84738c55ac613612e658bb44c44c504e309b4c483046a262424bd5b24c38c5084d9262ec8faa615e24c6598618613689a960b712671a761c62ad035ec106578acaae15b5f4ab94b2e66589e89e88556484855ccb4e45cc9ca6219655c55d4b4a565276196a0a4e0348b7595312420588694c56529a19aa092162c17caf106162cc828ab48835944f49da9a29a909121734f4a091326419630c515372061fcb9aca20d390931361368984b89b1062bccb04c996284ab84d962479030cb1065dab210655c8f84b88332c32c1e4c305d186498852264c8458832bd2950c2ec6386398640c1265484987711620c9915928422d3908b2c4e30988ba484ab4d4a5)
(br 148
(k 9 16 0x9a820cb3296958930870ad2644649391214752d2b30c48497830c9314a51d4b1352962953b32c2bc1a48914d16e6684998614b30c519326988f94907918e1c630d2f0c731631452d1f21c2b45a8a528644aca0a547cb10588da66847ca911209347c669265ad4928e4ed4b08f8cd24d9114f2be9782e8a525e57ccb5142b65ac5249dabea2a42127294558b29312142cd3b1810da28a4ec9915634c930cd17d49d494f410e5354509914a4f458a4e0c752c979210a52c4c304848922c548790a531ccd4b51b0a912e31c5145a8a30ce2ce2785a98e4c84b91a0b515a4c8568b5146618a29621622a84c8b124e579310970972a47d4d432c62885085344348b15642cc264c719a3145184d84d99628c1f5350a2a4e5989708724ca90a92ec5a80f29693b334b11742be4982795e24e18e278b392719c2b4870854dd2d097a4e65849a3e2ce9d852d6718e12eaf9374aca544c2dc2cc4499a11a2dc26c4f88d1749a95a226628b505709b0ae5484292d38ca50e30830fa5989b0518b32949d9090fa659a216e0f22244d95a12e1fc4ec93931226c48ba2942944d8e22be10e38c4d8c35254d2c429430c968969a63488faae0b10e349c695242dc564b3214146898d31869d8a694514a34c25a899862a65988fa9610a71884a5616626e89a762d84f5092260966195907d2b29a815d2b14e13c5994a659321662dc528c51450c316e3488f90e1f452c9b2b228a52c8d94a0ce0c526c3590e25c3da2623e44d3b2642a48d24d0f)
(k 9 17 0x1891942cc9315251c658ca1529a8578b32362ba9a2365589bab226a564909c615e2a4499452128688d96e093ada564a12321562445b89ca6a2544e4c50f2a6816689a6a2bcd10898932bc619123a84dc4250d1c62068a82ad4716e8d9271a246a821261c616a89ab2046a26a68465592cd09024d5944caf07f2360fe4655912647c206ac98a6188d96e27e32c126b598638c2a261a0623e5645b95e27e93a821030cb38c87063a26488a285698e1667198626e578ab4d49905da3621a618a30aba5624e8d9662365381dc2b89744c57d1b1869b84b89f12615203b44c428974349a8ee21ccb0a72060fe5995605daca899270c31768f84996546c5398e14e1372a513096ada878898878fea888187f50c10e54a362dc43c1424dd132649ca6a156939c65281128f98612d2624e452854a6a5653744c47c47cbb46c0d6a28a740c19a8d84e51b294b308995249c62498a1e15e21d3509f50c28d2116e7188d8b32acb1))))
(br 136
(k 9 20 0x12b2aea8883ace0cd41d1916734c8b8a7030cb35449a86b2ce1a623a8c94e2ce4b91711d26a2ca5452b0554ec46457a66838508b149445c9182e6a499a0c6aca5620e9d8599862b24ed190c310e92841d514244cca69652a22a28c89f935495132757d04ea320cd2051323a4e8c50a72645e844d1925e5a88c9664885ead213a1028985a8a71651324ea32ac84ca9217a0d6264b5119226598f21021663149917a848d1091102424a110905e9222cd1313333444cc323c146628630fe64832cc921226a8383f967142958b4a620cd264d30c91461924a89d0952644cca399a166618619028c956b084ac970b292e9789793129c8c85951953c5348c92b57c53c4bccb16657d7722e0c54ad4746c1514748997a2a219a4c4ab16721e598fe09952c50931106578508958e22bc2625e8af4d45513517a2446304c84744c9a2a395e12a474c90cd15e4885794e2ae264b311d0fa44c578992f519020caf2f44785789f2844e84c8af0bd13e5094a29c284ab12f2ccd309510f29c4b434d3929e508284cd15e295350912cc1226995118c479621421661660f623cb14c49105899a518588a79660ee41c9f13225d1d0b144c244598970bd2644e8a31f41472449f1261dc45845869284418972bc28e57899424c538c14a0fa4ca3a44c1c450850864a266283d9a65786286984c98a509190e21e44088c89f95e6499a18a54432d4730d0d)
(br 142
(k 9 16 0xb32ac43a7a929390e2434b083a84992a224418a71661f422c44c911131f44a88f90e152558ca1dc4595e13f2bd3b0f219a898690bd1f41c447cb39132bc8713b0934f452c7926627a3353f0b544c5945d13328652c95ab2489c60f2544504cd27e869320e34e4558690b10694348d95212e2a4790b11c646c914c423e6185198a2365e8618a70599c62ad81151071434a51451562bd3f264166718c30c546c1ac5295e2ac5e9220c51661fd1b21a122559712a41665285995221c2a4cd5050906b0fa3b91314e2ac4354f07d14a9589108b18a2ac8cb169883e9192f2232b38c5a62a8848a360a75143f83e83599a5585951b2324889c8e21472ad311672629985584fa6229c6689c9332bd0d07f0c64c5515842ac3348312a46d4104a956588a4848ac24c42ce8ca8214a24466887544334a708794b0f6488a894a22c2948714e18a20c988a728cbd0468894942255107712a54444a9a1c4245410874e4b138cc908988b14686825665932035a826592225432c0d6658991f4a90a88ba46832c7d294ab0910f214b2767182aca909138c6759c4bc53cab0a34355708d055922ac8991525396605d50c224a50a303e9562e9521222e2122ac8ba8c96a04591a719620892b2a189c8174588a55447107d564e30389c612a24a488ea324296096488d622c990f68c838c7154c5484a8264548931ac7d11222e4195657828e132245512b2578a50fe28e5383591a718a921cd1)
(k 9 22 0x1961868f8c91a243931030d452368c8ee05790e8ca2a2623348ca1a0cb1661664accd55c11e32c51454a3e43a9612509894a868ab2a6ab946848464cb262262848335452128f8518849863350d51c21a8c8a510d2326482451921a6684385252b28c2ad3b10d50428465a8a27666a1215e58a0e2a646c262b6853d892ea548c54c428d1315e8683153953444c66a8a16d38d510b4a62514a6ac21754c4a8a6a156a4886a5a0719229893b15e196898ab494152528cd15ea099215e44c2bd250af165295311514b42c4a0a2a68814e8d94b1561663ba9e14e49567055a2a27a5251b0bd49429c8aa1a65846c4097a17aab85294e13243452ab228a45432d5107f2ac3599214e324aca8e2cea0a5624a4e4a2825c81544a684e9150c8a8aa89530a5435671870972953d44c1a62a465a9a0815c4295452f432c434a3165314a89921a619a21ca915aa0a3e84a5e24a44c2b67193b156294618af14544c22a2c4e32c264a6222a6885e824440952898c319a13e22611e44d6114147c4e8ab30c44c5e8911f4244a099a4c854854a262acc90ab2824d46495e8c89c91f1c644c234514bd0915049eada226988478af3145349e84889ea626584989c9c62964f54515e8f85053d41c4fc5154b0fe899521655042f53d2b23251942517))))
(br 145
(k 0 0 0x0)
(br 129
(br 136
(k 9 18 0x12152d8753c2568e8b4a5e4cd6713b41c24a998a543c53c9e93321a2824cd671624b8504b910f1569793314a17292895a12ab852c9991359cbb84f8a7a66ab855cab2969782f51d1662950f1fc474b28b294aa3836825cb90a1172578f21392a252c794749889883c9728a8508b3294276a89132743245ccb905722e5585c969192a58a3a1e6683245099a19a166a78a7895a5e5097214a0f2334b94c453c8391744c7f04589094b2bc9d8cd2265089d1154c415e0af53c1e54727c979422ac52c9695126633490962262226226a793e56c97896ac64e4b90cd43d7917915b29e4accd23a06d27c5189325e18ebca2614252855a1a22a07d335814c4c9154334474b90838faa7853d0744c3350d05899a22a5ca6231a6a2721472444eca3a960bd2444aaa28e83ca62032495162a39610b11e51d0792e52d09aa764e84194b22e22e4ea2607526a5581f53510e23cb108f1e42ac4acaf1624c8599221814d4b904e8fa06222c910b32e5253351904a8ce29e4ccbbaae18e2bd4722e44c598a3244849131722264c8a11262124788492d2945b10710744c4cd170b155c8dae614612556453d3d226a897513b212b486d10a2a24e9150b1484971474bc2ceb59073064ec41c9daee24a31d2f12f12f65d5712117741c20ebb93165c9ea8e1194ec4ed3106b41c4ed1309da3aa792b5ed4b04f91513a3349104f84f55152c91151294968488a522d1d09d0834ac2d8969511ac458525314e4398972e50f31425a256bf88f2c6a38958a5850a8e8d94e0674bc27a9790e52d6716744c5fc21c4b8770e6b38a74ec4ec52d6713b46d7709692123aa38a58a72c4164ab41c4949e941059ad2a494d12f58c2425ca8e8b8a38a3a624744ad2f43cd3)
(br 142
(br 100
(k 8 17 0x13f1225048690913b2564943e8928bb8ab306256b3a9e21e2ad2f20e3f85c8b147d5111514a1e4488a592f2ac589a2334428428730f2334558b1254126b3851a3e5e931544710a72762ea1c4a091b0a3afa958cb25c05392219996b985c9164b422cc5a1e03f92622c658258d609124a525512423349f8c6bba96a185889c88aa8643850c792e416223e3c84592a438b94b422c4e4a88f23e84396148450ca5055af211a504b12426685c8528ad33490a629a84fcba92a19a92853567226162ac96113f335450cd17a1542c49554433422c7d162969094642441ac8491510a4f88b039949244b909f12a4b85289128c9084589f07b2541cd212c4c5)
(k 9 18 0x992bc599a60e227a5c4a49252c24892131421a5283c8a327a52c9d947314568264c515aa49215442942bc295392c2484c514e2ac568528ab2343156d22424412a6693928a24413e2cc91314564a28a29224cc51c9aa7222eba85d4a2ab251d3f2d499464988286235470c7264ad08c8ad2249a95e2cc132568f2097a8a448cd2125283a96115a1c43f8578a51a64c96a2924644a82e96a234514990d312a524ad0b30b22648494a48a0220246490866a922324e42552d149334464b51393145253104ba8654425cc5485471322d43c97a5d41dccd2024b42453112d5244644892a4e45d4a284b96a90ab20992325a87908b132668b2a724c45e421c578f290a6a0624d4a52c44245645a822a4ca7248822c5d2bc24252d7d0b292f52d5924c484ac857a2a4b4870498871169c94a03c9414849721ea3a8610951c4a92d18d25a4981e4955d4425450795641811745e922928be8499322f51513d2b2057164a2838a862343b87f1664892d2955114327652c594a2951296025a9621c21d3b4e4a6848932b3a8e2a227251499162be82bd750fa24a5143a8b52448492d5651934427c4c83592116a10e2643149f0c531c27c4ca0e258a705a8d64ba961ec0f6988d15ec53c8f9671674bd2b1072ac34c908344910698f20da488ea0d11d50919ab28b291a1a64654509f122264c508c8da244265491a21e49096a08d0e48551c096a593b11a2cc262a591611921c1f48b11a5384847511a558564b125c27e8a8cd26535098845a5a214791392c44d4b528234421d09294b9))
(k 9 14 0x5c8a1a820f21262e4c90c92441e4bd4c40a193e3c9729c8989a21721629c82e4244732c44aa8a25a4f53b0c90934e44f86483d93e99a26132478b315622cb114d24426458a8e1752aca292d324cd46419a0e612223d3b2c44fd13465250ab2ea46c3342e49f4ec1421164f972258548be0c92e42e4ad1cc56d1348448451cac8b5a72588174914c44ec990214cd4c4c907927e5d422d432365282a489a8a4ed354044f44c8a0a8a4541522ac995944843354d204628264b35643341229e98a1e4a50a518a11a464418ab5148a9928485a846d492420a933449a6212628d131312acc90a30a344cd10ab2bc3444c820551504ac93509897a14e2ac812722725649909f2724ac14e98a1e50443d214d4b91311561fc50ccd09f2a206b50c7f2e42865c8b5a264ac4c4ab4d45048d089a1e629928a819652a1e242a59410a528a46850ca51fc2768a8a52640952b4538ab0fe66992132296528a595e22a55aa214d2345882accd3244e49126210e1dc2d8b321e52845c89962534a38930790574fc10ea5a362729688991b5d45794a12d1f44385299a64ada25632c5793b50ca90a8a1e14f52caf17344d354052f)))
(br 139
(k 9 17 0x4d8c3254262548b72953906192a9089090a1115945288d9115d446c950a512a9c89caae0d359452a1e0c92552133419a484750a916e2626694a84893959159111244950790a149ca526212a34a5d4a50a544c9d95213b09b0ee23d652948524e6988b2ae15a524a6a7e2b66351b05292a1d5390c90c946c32527272ba99a09508512a4d992136948ba9629084c965026d7b14132ca916e15a27693b0a0ba6894a84814a588795942451913956410652a52272564992825aa7a052a52524a694113f282899520952b29385296a14a9884c9869c85283495214a6499a2ca1e4284cd29a524baa128684295919614d2929f850c895942cc9fa76668568b50cb5d52708505992a9d8cb16a5d52112119a5d50947432c5645593b17344d390b9a72ab84a8508992d452a4e24e878508cb0d34ed2113f27214a899529a82649c93522c2b2beaea1626989ba7e15b30cbba3626e898ad88ea4256463d1325e04fca5534a90e62445a962658a184a50f58ca09190b1282ba8bd9192869f89085ed215f4a08b723284aae2fa0912644684c90aac96b17d16b61c2d49910a5652908519a19a4749395a648649592c49aa922261521264c90a46c458a12944898e12a6184a9560a1a5e4dc8512a27e26d132dc08b2a4a52921b49a8a116e5886184cac624e8d83ea3a2365289b9434fc474d32d421a528ab08914a56894949284126529520ba5888d3342ac44ca94256505293746c5583384ba36c3850a124fc50c50cb134c30cb185ba1222669ace23626ab1909066b026993f2cd3b5145245a8499a22b45b81268e8d324e2dd3d1414bc30d592642b48d08d99a2dd110aba222229394316e234a109d8a488d284c34d428626c4995a12a4289911a15a254a10ad4240ee4d8952224ecb732515)
(br 135
(k 8 18 0x214cd272b2842a7a0c92152d28e19224c6918627c6988491a49cad0a92c4116aba72256524990932cc2da6485698e2cc6990aa28968b307d1572cd2712d1526384b5472ae49d0d0599529594a12726452c6591b294b50368b51e469865ac622696a6a17322a2729a8f21264d46594558c24c1a24d5392c6334a58f2b28136868f24d4a2a920a6ada8692b2422daa491946c152454a293558d5705a957264264cb1921924c54954432450d450c92924d8a296230c56c292648b326d2714553431249d0d28621a4d96729444c65a6a96a5e09b1272a2528f22144891508d92a166508a51626684a89594a1629a91530d11)
(k 9 18 0x29e959270588a11464a89a92743463a5a12d2dc52c4d98e21a4dc34d210b726e9598709aa6ea5ad609e4ac4f8d14ec27251496ad656c2bcc79092c6958b5a9626e26a514a91a29dace1872dcbd9450c75b49aaa611125a688a591131c5494549d2927e25a16f4ed353164c46390d1374844ac16e95a5a52ca98a69451194b53b59c242659532ce4dc5b895b1e1a216eb39314ec2969698e9fa3a068a764346b07710d6ac9f9360af21ccb05493b59c4d92712731c26d630cc15e3249a8932a41d48a8b114a1732949a9522b4d1093ae6126ad98e2d84b5352762ce95a6e978a2829e4eca95145aa9212d53cc714f16a286a2a422cc12ea78c78c0a8ea2a5610a31c5a89ea8a4853f03b85298e86812231c775353f1275245144852d2ca0c95154927e4ad4b093a8a13221c5984396e07321465886a5a4eca561c31cc911c1453457118e4ac90a6e9782d54309508b26ea1a422423b84d89f85a8ad52451d2d50c4fc9696e6382d49313f2945b96608b32c5b85c57719651c9693b50c4b44bc90a92bc89f9271494dcb33441325a825cb5224294c94351d09b91914e16952d2716e34c4ba561922846882552f24e598b15243344b8d34351146c2842547922a057a269a88522a25a938a53444554913714315b286458458619429a8b548416a90a92242a98335452fa2c49a893514514ab15e4dd212a6192428b514a5488985a96526a162a2857956b395911315e909a294859d29157514a494d2864dca982d5292a6a08458c34d4a598e06d2c450d150579325a84a84a8b51434b48916712d50cc94842547712119a2948b0a4ac614926d4314925aa58a4aa61435251b31c2929d91b2960faa98a5a420874858b12115a22a4892d109294a283696215e32c1fc932d567093ace2124b53b2acd147507))))))))))
(br 136
(br 97
(br 120
(br 137
(br 108
(k 8 17 0xb305faaa13f2649d937474554464a8a764bd2b10e0b55546b8bb4a48112b09d165170429322e4c70aa96631c16631c9fa5a5544b4749025288ca2eb88204428b90772d4b72da1369388d052aaa4e4b693d25a14a5998a908ad8554a5038aaa5aaa2106ba92d024c8511e38a7a24eb688d23212d1225184692b2aa12f554912bc4b8aa94a6297a27e2744c9594fc8d92125a1329c95b266c185bb2a18a2757101fcc54dcb397a17a34a4c92349c5c4aa8aa8c54e449cbd4bc2a69c9652c2176ac92545d0d)
(br 98
(k 9 17 0x544b288c9224f422c54c9f8ef0550d227e48ae22c93f2664893910a116589ca0749ca5988b1de1142d0468b20d65c8e94841d24690209f10654c2453f1de2c83f9191de122214592043a5210e93945153427c4ac29677a7a594b88da12525e4f4ef077a7a0a127d514ac5909113e4641652b20452c544ac9194fc9c9ca0b211a5ca4243813e228a5242968e50ef09759c959731334fc4ad3709f25656d1913f41d4d15b1392b67293f1394ac39440aa2aa83bc958da4853d4ec2564e411a2b2348a21ec42972a6a1a13e08114aaaa5641c2b64cd59159544590aca5609f38d552e428c5c85c93e1025da5a0e224448cb94f453440a3212284827c7f03e93e0f6488ac91a9382855121c0f69ba7a13d0dc5448708726eaaaae24e2b67184395754455d3d27e1169b8ae30656c9d95341d392f460c1364b4e9296b28b78494aa8a5a5a36aca5c8b2a1229a8c8b893b2425643022f6ac9571422e52b5342e4748bda7ea08368909d255d2d21215952cb2a32ad8a69750e55945958305e942245554e45f4595590810b2394434b95344ac969d22ca8c872a7299a2e0ac97a07d2f45f52b0a11145f85e94a38aaa1694ec529512669281ca9da4a4e4b68d20a110627cbd1571a44e8484712952d0691caa68104e52c427c5ec5a9a90a113a2145ab2aaa97d099834a6e72aca25a274a514b2669284b52112d54427d335b44ac25ce50e54dc1a48516a2ae968d7232a69021de2f44e43bcbb1aea99710710d22852b4f529)
(br 113
(k 8 17 0x9589e98e45c908910a89325e9650a127c1325c85c96210a1745905645915415529162408588b94849e942949591622e44c89f3bc214a8a4e5eaaa0a590aaaa1a1092524e410a274ef5445c84f8fe1291f49913910693aaa2284f8b29722c42e4bd19454c9985084faa21028ca5613e13e55ca14849789492f25650499a2e2762cea8891a9614d55c2e5670fa9c85f85b4bcef045877976508a893e2ae23c9095e5e9ea04093a778779621573bd710a69de4f85c98e25a8b85ca424352508311e4346382ec815549c91d03fa524f827d2905b9423bc4e8d22563bc995c44a44a4990832e4bd10d14223c4c92252849c8c8712bc4341fc4689d9de3e84c87d07d1c5271331164794a13a5d84a4710af24c1842bd512644889493e5e816c9912911e4698226e2744dc4dd292665293926c12247822d3706b16c4889726c23c8d2c4e5)
(k 9 18 0xaa95720e9d85f8ef1673d4485074e409b5ecb6a7256d1704db2e272839195344e52f0bd16b2ce41d6d25e1329f9170534b51428b84da7ebd82a29fa3a2ae4bce522e17a968b3aca8c82d4991425ba6627e2f4a98ef4f425e0995548ca6e534e513745c394ef09b92316aa882055552c1654d16729a1962d5553952b09d9371ac838cb1571554dc2054d4ac9f11721a24ab889684f917534204f524a9584a4b694d45c49c52c9793b59c4651719c49c5739533048ae216a22c5089f96695a7a4e84387a859a663385a840a4a554d71220994745b52d24a2d211e26c959d25e54d04c8ee22c3f84690e4bc1321dc5d16a1555914a27440aa204fd514757911e2f25454d08d56caaa727281674cc4391726c3a44784e5171dd731ea2fce513722d650ef14d12316a33a560ca23c22d4b26e8b87f13719c1fd5312e21c9b07b0fe599ca1ca535210bf2f422c136469ca2f5394a4166166779211ae3685a97a9e96217a534a984192d45c9188ba5e2463bc2dc479a69d85345b87d3d453441cbd5545e4589ca595390a50729ae978b704789b394aa8959533d45aa6e1ca1ca2f44096a1371dc438b69f89193b41c1427782344e8e22c4e50c11551648107aa721427483ea325eaaea8826e8ba9a5cc2f6b29592329f89f94d58427e9b907544ad8b891755c2f44fd174bc4fc8395716e45d3b4cc2ae1dea9895a2e9c855d174cc5bd3b25e15726ca983e852942958b50d308b54411a45ca15b43f9ea465374a4234368b883691a284f50b15543d43d4a12f42c45ea421192f4b54f4bb))))
(br 131
(br 88
(k 8 15 0x34c919ae22c9c8a3a1e1495344392925a3d4a115b4ec5f85fa8e2e42fc438ab1f40ce5099608d51cb78bb121146698be0ce0fc439364584c93b0d32a2918ee9584b8458971564d89291a2761dc1dd5b4d44549993534c8c851d352663185b49b0a9a2a6993b2b62723ac8b52426e22c699769089d84dd8358cac823c671423a462a8e176aa8285350bb34c4d8c54ac2ac4acd324248cd709d9254fc3a5152448145c25c4584d47d11e4e4aa9151192d4911421192443d0d3062916244aaa72156658959192d42d52319c1429a8509a626a8c9761160fa9a8c52328797a0ae27e48c8a9221161564549151c244aaa722762729589d840a6e5a893a46272758ce28e126a98a88c14ec4956316f16b1ad2b1550c154d3912548d0f0d31696449d81dcd3276bd85088f43c4ecb5047a2a4d423cb52ac555392ecef)
(br 113
(k 7 12 0x58c9193b09195e2ac6297a54c5085ea6a0d6638aa893aa6495471565ac4b492a76778a98bd27c2f69d9572a643c4ed274d44e44ed5909758d1713d48c8712d0a11564589b95e0b94d42ad272f405e91625c9f5644d89c95e25a5d98a908a5)
(k 9 17 0x8c896a6a142294d33bc9d8ad94a234998b510f133484748999062fd3513626651cd31491d246490a469483a50d0529de94aa2242246214285331224d4bd1332325aa7a13b2ae56d350ef54c9f9332da5444d828d3334d15050a7a10e10e9d89e8a14ac4f4b52467789588322a8b89595927c2443bc9f0455591f450850a7a4cd2b28c4ec4ac9a9164cc54cad93512b10643d291554f4ef2fc58d0d27448435c90916252ad8a895b4e42c643c9c9de2a64349693d2f44e5170a3a5a0d756d4d27a90a461ac2449b0aca426589f85ea1a4d43a5171394844849f4cc27c3683691632a909350a10b21165c8ad8ee3a456c51ca10d24cc9f53421c8104f48d26a388a114a16a40a522c6564849390e94cd170bf0a11223b8870871d24f84895e12e21c359465ea5614a28e0b5204879de27c8bb5a05295e2445a9d214a22cbf08d28c9ea6a12214656c9e884939244af0bf2940b64f9d2204272ad972146564439421468c97a9d98a1594ccb1886a4626a9d92b034d5522a1a68b8aaa76314315235649a90e2b64d431c274ef4ec524639354cc9189a89a9162f443a569e8234b90b926c578388629725289488114a5e8b503d4d3159315330a6a8e958564c548ca14844d44ecbd2aa4541c4c504594a14a3497213f1a43896a2043145a8a52444b44a48a93d4ac919332a24d42529a93d1355443bca8aaa2d48aa7612b4a49b284e92ec13e26c4c9d22d416a3a52b232518bf117094a5645cc509f274408b214a1594ac9b040ab262852a4e2d5210b09672da29454c9daaa14a96a4e4f445c27d2b2a62764b856d3b28c56d3309f0ee9183b865294c50b525a8c97a09b1213144ea9a10a1212149f14d2d4aa97a45c2d499434d9)))
(br 119
(br 149
(br 113
(k 7 12 0x2ac4184fa9623a5f85f9270a54dc51cabb1613e51c5652352c56c52d8b2729792112510f3d49a9392c47d02649d2bc0b24897a10e2743f97217e274b108312f2965c9211024f8408b117252aaa535595549697521c5552f09d4d42aa94a422942d69092f26a8a80ce5d51728e4583395e0ce43962508338458ce2f49127c244710a58872524f91a13e4283584dca58d65c8bf27427c8109088b122ac848a5e21ca1155077244b10bf294c5)
(k 9 16 0xb893507d03e956358ac92f2849e82655514a5f85094694820c990518991f4204bf2744d84e91a2fa43c9113d25e608564990692747496a10e13255ca884cb161d2559170a32f47f1ae2922f5552e428c1f52f2851504ca7224e24e4d85f90e22a8b88d1551dca38bd9392e46b49c9921c45d2912926ab789caaa2aa2b8949351534dc5653f2aa8a89384d88b19d5b05a8ce28c48c8751c488fa11717c1ac8722a56ca384e52928e274578b5136338338ee50852445d5527a8a88aaae52c21d3f12727645d5b0a310e0fe46a8e2461cabda5214a1f5513a42422aa369362d45284394224426c771560be2724383e8fe519ae5889e90915349c21c5ea2a45c4ec4ec9f96b5448a8d62765b4ac96b4a415c9789496329653458d5127a358b1a2ecb819c3b87f4dc58c8713d35c2ae21a2e2ae15c8309493b4dc5e858d8721cab8ac96345c6b5bc22e27c770af0ec5f83f92728c234578c092930e49cc793727c6b0730d69d89b8bf03593e8b89db1e26e2fda71175349485654d252b583ba4645ab609f1fc578a107f19c17452c9f1ac1fc22c9f08b28c27ca104593e3393b56c534ad96a0ae21c2e8b54fc5ec578b520c0feac8ac90e20c27d3b48d473141dc22eac8aca2a0fa5ec9ca52588508a318aa384e8911629e84f81fc57af627d470b5a529b8a38285475358f0a51472844fa76908928419420832854714626c31c8b094a8e2ac9f08b1229b822ca115e2944889f4ece90ab035a2e4f89b97326c27c9111710922e544aca6e2ac7f1551155c41f55127a564774bcbb))
(br 145
(k 8 13 0x1ea04190e4ea7a17256c56c930509263d851ceb2744944e89ea9255a2a26e4645251513b2329288a91e5e5471ae56cf50bd2429e84fc6d0fa294b914d1ea4644dd3d24a598a114d17a2828b94b2763b96229a0f64ecadae615b2e63ba6e2b613e244aca6eb092d05653725a52497ab651cb0a1a1634ed250489462bc4e82f4912c53d3144dca48434a113c13d3d02aca11324789bad6156978a517427a628524c52e42ac8f1322325647d142438878a508f3948e9252c4e3)
(k 9 16 0x4e451c51c670d71dc2d5732529d96223a2524e9d607b56c60ca385f8b0a6e16ab9ab69d828d512762fc27d5b52c28d293142747f0ad95524a759374540d6288eb0e52aaac8728af116274bf0bf14752c830b14742f6a58bf24229aa391d0c409969caca6e1222c42848352455492a8e1ca8c8ba2925549b84ecbf242ad8a4a8e155525534e4418ab51c489771ca54c54d732ce58cad921434e30b9a8e56c21c7f1261365d85d8ad8aa91d2c4610b14f42944988713e628498bf4a44a44b53d2a24e47b4ec244544c50c54a54b09d27a10e2444651d2c4498bb3ac5cc8e85ba1a25a5d85244c90e2444987a9369c81fd4b17618a4889d27c1ac75b0e1211229d89d85e89158c27d5b2ec26d3915918e27233ad627658d4b4dc274498489620fe544992fc27213a4f90e2848695671a5e2f649c2422fd7b4dc5d858c5fa6eb589491909f4dc9c872a4213a4e53513728e4d52752c2c42a258a321192c490a7a24e5449d1473144f48c89eaaa94a7612151c8c8a6947252a493d0a49254a44a43fa7a26a51c4f93938d4b09ea322924f52928e2425da7675a1e1362c44e8bb2722a62b62c5471212325d9d624aa582852109093524a2b211e5aa322fc304adaaa4e5472c53b092af64e41945f81d29ba4255c5aab64e53b13b52cc50f52722724dd5317e0f53ad7b09f56d2913908716351c94ace4dc4bd591830ab51d3b0a3a4e4ec5553926e5889b8ab1492c55b05d21a4e43987f1372764e57b0399222755b09122cbf08b1592766285248b2c52138d17)))
(br 117
(k 9 20 0x9d1213644e4b1099a369e8939392f2544588464d943c4ed3d22ab98878d90b3a1a52492a8e16643d3d09a97a978b286ca8e0fea8a4e24e245331494a4485150b326a43c49486a4e4e97e24e25a2969a92927a0d945d3f1194ec45c4fa6612913a4fa4e2ae9c966ad89c90f1270fe2344e51911724e8796647846d4716713b43d352961062ce9aa7e28e9989aa5e13f4352310d46421a4e92528e4cc8a8a4962939960815242f490a7a25e45c2751b2b611a9ea6a27a27cb724e1722428b855a4e2444d4a54942fc9c94712748451d1b22e8688792725e2b64ec1f52f45c6390d464e313d05c8d6284f509d4a420cd90672c4284bb09d96656490a2a2425282e4830d65fc7f07d1424383e88d2f420c8b08b2fc1fc8151c3d492a7e0fe2fc43897092a1ea9ace0cb1fc3b9670a38fe25cbd4bc25c3588310e2ea5eaae0bf19c9d8338bb2f43b85e8774bc27d5712921a4b85d90e38aa210605aaa24388b2c43f84e8aa9420fe528529627182749f09f24427cb517e32e3b83b94612551c7f3641fc5990f0ee0c38c64c89113a5f88b9068aa4e05f52c21c13ab4932365670a34342aa545972ce748364e905a8af1666c9290fea58a589716658a2e296296b3a1e13d25255cb30b317c438598fa24e3baa624e0b2a397125255cbf15b05e97ea389f0abaa24b90f1769d85884b85297e8ea5e9a821d510fe24e1d22c51725ead84d4b109f4a4e30832a256cbb05893a4b5334652b)
(br 139
(br 149
(k 9 17 0x27238c0fea4a2a094a6a314e359c554b382f90635d4709b16738c38d6f0913145aaea13e5645ecf509a9422f6418b309a8d68c8bd9369489482f9064942524094222d4712914d302524b9171464468a11dc9bab2ad856d595bc65d471594a44a5091acc552c5bc2964255b314314ad976163555291354552f1410ad856d251294d43156f58c6b17518ab6a9612f3148aab26c81c55b24e24e469470994548c849cb9127364848fe1b25653309a9b2948458918b52441b42b62590a1fc4886711622a3b93e077266b190925c2e44082bc691024884891a3584b8b508d2e452936629d21a131413a2444257b14a62ab613a565330a3a6a302ad9293644642752709124e5284589d4d4e30af1562e4628b51361024ea2a5f8509422346b1ae2725c81ad152666983196625c1b238d350974cc8a8ee2522f69991526c6549485ab025d4c50a5099af64d8a4a2a155292a698a1a696ab2135292949472664b51916f3122de51d352b64653b07d1161fc5c83b88126c4643f966284604b495931a454ba91a7a82049b1551fc51c7191609b4545f90e13618c2648aaaa3b84594a9380fe4c8d71422744ba6a26c52c275333d418caa9222aa35c3b97614226c5994a13625c4898a2aa2b69a929159525150993224e4e55b4b1)
(k 9 16 0x4cc7a89c858a6a5351924a0bb43427c3650d065314e9584aa9661dc26ca5896a768c891a4a1622964d8bb3d55b01d29d8b129659ab651c2928c82ac58c913a4588589193d4b30b324e86a66b9856459d4b0c52664b4ada768c8a3a2a26a0e54cca3a327a85a52916528e4a44ea92aa85cd151b25949495308b56d251652663650d2fc176b2813e94a964d8a5ac62b623c1dce916d48459a4608f56c5249b2ce2ed732b62924d84eada296b081ac9f4b41623a4e5292b283592d1628cab213a2ec5b4729627aa6614b5941022944e9ca51c9c8914cc8497e1d207289a976244772c43156158c08d5b49a9627a8bf46c60c5f91911910f1225f8aa949454c508f1664e8a38bf2326c8468775bc26a5bab60ee464ad9769da6e09a9b22ec62a6e1472fc14ab09b2455250bb3d459d1914724a24a94890a76454d30b1058a326c95b1ea26e5d89ba2a136a9ac61d21dca48294e95847a858a3291817e58a2a1b22fc628b11152b64da6e1b23a50d14722a1625d9ea8d8a48bf2445589b2764b4e909b4dc9f874a8254c4dd4d04d9d2ad84992f04d97e628bb4342c4908b6a924d4f54ccd719d2764bd3728e56c54d2f08f4ed250b159c1ca588c556451c9393b21c4bc21eb192f2f62f69da6e21d5509126e56497a920bb2723953b0aa98aaca4218a56451d270629229d8ada6a5f88d89bac6242ad89a8559215244392f2341629b89ba424d890a4a0bf4d49088d9634a458d2f276aa8508978b4a364855526a5b9ea18a28eb393b24e4bc918a4a660bb2cea38b195729a87939125244b105d9472c55b13b2ae5244cca3ab64b4bf4644e449c8d9472fc2ad63434e3))
(br 135
(k 9 18 0x65a66196b0865936166a984e97119622cbf24612f4d4394939622fc909c61355546283394223c25ccb13b049aa652d672ae2924d448c9335c0bf1cd352465b96622a0c14cc9b16e0bb35c71a6a6388e93b4853d08d92109f4bc4d9c622a9d8a982e5351625982e5352f422c58a429e89e92125e1724f4999394d56713313d4244d4b94942d42045eaa210a5c85c91a2a22f4b10c117a276588b94d5493d41f431d672e22744585e8c509e91e5887d10a2754908f0bd59c9d93e29259c162bb8b752cab9272361335253b2cc51c38c4a49d18aa586b8a397e16616e5fa9618e5184ea92998bf8c54ece546425e4b88b5ec4f8a58a596a659ca0fe4ecb30458589962de47a7659c5997a31c11627ce509f0b113e72a9631cb3ad609f5bca382f44f996a5ac61161493953b17690847862a422424585ea6a28e728b346c2945089793e26a46cb3035a9613a5f92f3941ac4f8a5a5e6385c8a117a909c62523944d93d1460c5144ac8718fa1c6598ba0fa564b109d1160f69d97ea985895314631c1ac59c4797e2dc59c9b14631c2b22dc9b54ce50729464f85882eaa62a23948d97e07f52c65b0659a669b899849c8b1ca588465292a24ccb6ab213549cb697e1628a8a692748424aa893526613517e2ed512665e8b3858a6624e71a9a17e294644b694b58c849594a42fcaca2aa986b4455591aea896d17e4d53d03192e1ae4389a93d22c18a728c709e9592a2b79162cc6b08b18e2a26b97627d3b0438b19c62c45d9092b24ec38cbd5442a2b1959364142b88a8aaa9485ea7a1ea1511ad6f06b58c58ce31761fc545594552f0b69ae54435c8748d2b)
(k 9 19 0xb93145089496e49c2343152f12f2dc2dd4712112f5252713c13d3d06291a0ee5e89b8c54f43952f13d54427c47a3211e938ba2320be62827cab98a264770771f418acb89d0fa2654714223c3952721c23c598b72561223944598a2568c890a4e58822aa49553a42ce5547f1a7058a725356b56c54d154ac4ace30b72d63a50d0909ea49c1767a9211b2aa96110917f13359d1d0b1176908489ae9e8a693d4641b2938bb2422ce8ea1a0f559c5351d24e95a7e0631321322fd271632ac364a994b4750d10d2c6958ad825c3f9552fc554a4919245670ad8628930feb397e3b80feb78ee2fd2b1762ee0ceb392738cbd05fab65242c45549d1ae12e62ace1623b85a88c93a6582745297e16ea59c625238d2b3952f1491354f417e4c84e956534274630e91b50d05597e1b232c17d4b0cb2c45f90d22c9084096a95823c23ccb52c11671a462565586292e11e22c48ce356c25c95ace10e0ba958509962ce908959d2418489b22d43648f1192c420cc519c21a478ae2a63d88b1260a54ac14a958ce54c9387a9163f82444788b2bc2d44d53d05946499156438868b51624b97e5e85892b0fa1762c4d70b5071594525550b54ac9c90d2fc274274ab32ce551c2e4628d904d53d136509152ce52c2f4598a538c27a5e98a0b3264d90c51c62565d886936978ba05797a628349091725289b0424a51665e8fe0fe4c84c8911366c97e12b22c2ec8f0af166468364a52444b85e94212b1666c95128e4cc993a42765990d2745249a869c8b25e9580eea488f2f2a6852a722aa5e4991d27285988b26a9d81771dc9111a5787f09111a5985247d22c5248f0730734ac5a92e1724e4a494208f49cbba7e5e84b89d94a2765089b484b14dd1b)))))))
(br 119
(br 113
(br 132
(k 9 25 0x72898ae25281fc4894a4a84a93620414a8f95522a5249905d936264c10831825784eca5176628485271214dc5552b26212a969152841492844ecbb1745545093d2941747913a24a0ac95e2e92a2844c89d3042345291d2e5910bf2c61174ed3720e43c4f49d8b1a6e9589dae61224ac4393b20ead8e612a0da252509027a9151760ce4d89317e1424a8ab0f2142578b32342aa454c111a4887a86092a4c8254a11566484d84ac6d0ab2ecf51172568a9721152925c8ca0af2345b85792a264524b908b9165084a9766285f8aaa4e10f49449d5520e45d470ab0812fd310a393b4953d03d8ce1165f8af4dc17152caca8e4ec51c834ac9d11305752c24c3b8af2fc9e89e8aaa4e47495294252608ab12a3144c8578598ab30464a7a1922651d0c91372554d09b2ea5c80f29eaea5445d42553d474948728955349294a17e2543ca2a18845c5093b2ec5f84587f122304ab132142254af11715e628a084aa3a262488b8a4a192a684aa7a29a5094a2e89d92b09da6e2422fd5b1371152fd2b45c878e6bd8b382e2a392d52d2b0959422445594b56410e3252b1372e52114b1372542e5214ec2944dc9510e4842548a956838554928b752ca98a6a2e8984b494ab24ac908928a38cea58a590e8793e0f522a156369425c43c84f491304314c904a49f1b4558a118a5c8e502e9ea16d3d43d5292ea4746d0aaa7a8a82e91d314729322f22ec8a89e96e2cc5548a830915264ba9422a2a68bc94d25a4f4c90af31447d1d25539)
(br 131
(k 7 14 0x1511514dc192589232924890d544368544c11e45448517b21ab4a4e11d2445893d04a97a2b25085083ca9258aaa12a2f49493d21a608588ca18220c878ab4d417a919173153909ba4e4f49d0ab16925456c9d8955649e89da2627691854460d3d254cc9671672269a90d3242263e8950695b456c9b13a26a5c82849517aac8ab3052d09ba7212754d591374f51515509ca463255b17259c5242ad3949c56c94935226b5889aae23a0ee27d5b4dd21)
(k 9 18 0x1290284558b752d1f22e0c52f44ca5e09551c97917305391170c94bca3854cc925e52c5e850a528988b8b189d4bc325233052d1551922546289189522660a421061324c4ac94d0995244095139450864a720da324758c74b43144aa422a62649c95514d17a265510bb2744bcab15b2961429092f4a4c10bf1592aaa58b18eb5442fd491494bc1552f4951173145fa7248a4e26a23ea393111713722e4d8394929362c45657b51c26eacad626e9eac6098aaa5b4e50b114713660a4a4f44f5510910872749f08b13e304b69594844a49a93d098982b4893a42c884889526a51c62a72a58c884754724ebd892a5a25a9a82963faf61ed3707914b4dc4a93e12a4f4629154e5530528b11425ac458ae19c2c6b5a6e2d66389396321c21c9b82953d55c294bf1622b2b1a2e9589c8bda7a27aa585654b25a4844598e13131d6b0874ac5243ad6f45c25a2947297b15552c4aab22b2a893d2722aa90a8e15551ca5a4e91a1e10614295847cc12561fd3d07f4a43093202b87590e2dc590632ecc12545443487918d057304bd2521354a45e8da5082847917a5ca7227a42844c990c22540d657a527289593a0bd6344a8598a8942264c10c122e2649d0bdaa25884e44389d3046d1511422648504a88711e588b308b1325292313e72a1e02bc41a525248d1840ba21ca115e0ba4f8f20f23685888d20427ca4845879142369720af296948aa972142a893d2924283c9592a22b25892a0511024a8ad93612b214ab1512725083e8952c4c148405d484989422fc4ad3d13d2342752f1371324a8509022564dc5093d0794bc4097a1211171e49f1562144e4a108526422e9e93a0f22144e90e5c8958ad92b48c45d492621329b84c89d12a18c3ca7a2720fe4c89b4bcc1454f5)))
(br 98
(br 129
(k 8 16 0x1a4508579924f44e4729212c412242464ac213e2d456c2bd1527a4884894a9b848a1a19244c1ac672743254d0a5122408b914451c4e52315708b51d2b15112b53486a6e4d41dc545374bc52c95a5a25625e8495926a5c93724623c4e9222145a92d4f44ac3d895a0e4dd1509ea460e516a1ca48ab29b935033877564b5a5627e4acd712b42454d1356c9904ca7a296b390f20e2845fa725a49110a296728a3a5a28e9584c8b925a1722723d85ca565a42e49bab22561ac479324888e925425510a326e584a98bd8d625623d6b4542629c9230bf256a885c8a3ab28a895a120813a4b49090a32645ca5aad97a25a1264884896a48460c4853720e17e4981cc5ec878d6c1ac2a8854cbf1632b24f483845a5616a5f97d4dc91ab62462d4ac9370ce41c22d2b51d3b)
(k 9 18 0x9693f5cc9089683b92149d5b48c1222e4b98ee3249489952c2ceb8832a9a2f48ba26226122918c92fc0c9484a8a464bc8bac212113152cb989eac6296b5a461ac5d95304a46b10eb085091f484544604990672453d0912c42745248709d4a42ae5b9161223997e9d89e88bac613d1fcb6aa62fcb59211210732429ea7695a1e22a17e51c2d45452d2724a89693943c4b53d12d13a94a7605aa5a31a9ba7616a4b5271534e48aab621e54d6324216a10f22c398ce16a5f84892116a3b89b89d8e6578a39461692720d6a891525228d3728e4849f4ac2724f4910da2744a44a5474b44eca3a1e2564e4b509f13d1924753704fab2a38aca5690a4618327654c2648154454c21d5111e5c89085c9222d449c8f12727448d2d56c55c4ad2112d5a42755127294a268384a4a3099296748a588714b1dc839420f652c5094a2962969e8a591e56c9112d107174348174a11c423c8d04914243ca50a114a254c905c472a6e4593226e24a4791d1674f4294652443244f48d13294a7607b2962b69d93220e1dca114a2925549f2e420e4f49510e4940d64fa9643c1cc1cc912fc2552d2741dc4583f93a1429482b90e2522749909d1942b64589d10e28cb907107f2344c84687f554b90ae1946d07f1464e89504548d4dc4a8ee0da3024e90e10e4182545713a13aa58b921e4893e0ae2643b8a30571fc468ba08b0fe2e49905ea2a4f4911550654f48d12a9c813a43a7a1594dc9504887f4dce91372b65184897e2b655d211592b655c438d70ce2dc29246892978e6958041aaa50a56265291225cc244b90c91229e83f97e0914f4650ada962ae2e6aa89eada27a928bf5ec9d44d09))
(br 93
(k 9 18 0x1641eaac87709b27a8b8f22c29384d87727a7484d87f0be9783f8d724e5887a89e8ada4258cab86b45cf52ac47cd30ad982424b18d38b547c96a6e16f31c9bae62c23a5270f527a16249a7a4a93a1f45089f1621ea47ae627a8c84f82549d1729e8a61354f45a87a96226e4f8d61731b42d5495650f1391ea4945295110f4f42744253d15943c9513d2ac2744dc879822d49c96213554427c55d37156968545372d4e941c23a4aa5e9d8968ab0b9454939630b4a2a4942754d5642b28a93d2f417b51c9a9564f4aa8939475358f1554a42b68a88aac68b8558e94ec27a8a88a942156608639372a64f49da7207f4549b9620a12d6948509561372ac4a9820fe5ca427a848863850a4a978488a128c115285591592749515515517aa89153a4564b793b25a2da94a421224c53d05449f22e4a89e94a0a24d92917220c294ab1fd09159129129564a8ad64f426c3988314627c4e49e89cad2acaa609e8ae2f84f05731c5b8a893e9da1e958a98a992731e4acaba9a093aa2a99572f454d3d04ea7a8b856c9d91f2aeb992f22e198a695b15354418e839574ec56d1727a2d8a88bd9692724b55325e1063d5572b69489a9292de4f49791727669a2623e13e2b22b63a44b4952850723e12a8b850893ae69093d1622d89384792755c41d472a61272764f48f0fe51d5b0f527a8f816a4787f56d172ac45431cab4bc9582d62acb9a0e2568fa8e28e60d2722e41811e9e96f1354a44f4b713e9d91f0b5a0e5849e89dae6a392b0f524a4ac23ca31554f55343ceb)
(br 88
(k 9 17 0x474b50b54ac91aa226a4a46048e96a256276a38bd992475514fc1565355103e9568e8b3a7a1174dd551354a5391370ab4ac9493912911e3044a879325210770ab08719c5195315951c2ac914ac2ac9588f3ad1514704b1ae5f46ba7a4d4ad9374e4b52d22744d45d53d24a6085c93748423ce516324a24a55892a461caa68a689298212a9eaf60b317439523474395391574d55114726256c1225ca7e4ac21c9d09590e9188f09595b58cb69314dc55c4750715351c9b9568aa0618204e96a9584ac758cea889ba3a13b48cd709913ac089bad20874ac898a4a4672a7e1234a424694a564746b8a393b23c1ca3495627a1e4b5172908474eb0ab394524d714910222e4e8871592925585597207f146bda5212a2ac5185c8ee91a568a9ea29654ca387a85647b1d622d3d20e91847d6f4ec22a9881e55122a1822d53512551d53232408a8854c19d4b2769e8e522a47afa0954f4a394929a29658c7aa6a27a9889593d4ec5349293b27a2769aaa62564f49a92526248c8aafa4e89d89cb1a27a54491047d354e46d09b06d1025181547916f19cb19228a89e97d2624d4aa951274b9047a761212a29daf62f6a987295152c276bda5622a2aa95a7225628c5b84ac670be12b45c7f26c47831a765aa6e0eb1594ac9d8a3a2a4f492af61d626a4552b1554ec9ea72182494528aa92b3945556b12b455234a50f)
(br 78
(k 9 17 0x132b4a1e10f46443d2b0994fcb51511555d52308316943c7304d5194fd0d0b51194352712b42409524a20e529222aa9588c8a52920b25c8529324d50f10f10f294c954412b2e4c12321e440ca893224458cc95d42e46087a90312b43c9910f08a4d4a50d25a85a8a50831924c48c88a2552d0329494942565c8993d4256928f510f524730732940e6348c9255094f443c5648722624624644d0d08694a7592505354b2da7589594a24aac93b09f4d50f13f3d5510f56043042464d53b2a687841d2351c2268393e14b2269a90d3252d052d3112b5650f15549c869ca14210628427d251b427d710ca07913e2c94a25627c5588309b93e4ac234a1164f50284f5050ab292af62948115b12543c2fc20d3d25e958e627617e15b555131554ac3257d29abd9ca84a522e60a31ec4a52354c48c4f95656c234848690b22e215e8baaa29227eac92f1062f65f9321062451f04391f5645553d25e60843c914c447c2fd492520991b5550fa0d2989352e44bc468a3ab250a5621e0a14ac949421ac8f841a562e54712b4b5590a125456c939231474acbf1474c42fd2f10f17e9a8a490910616420c794f4eb12b09e8a8a5e8482c8ab2460d634ab24882fc870c63c82544f487564a49820da1643189f2e425a83835a564f44dc2fc7d172aa89b96623c9940d15)
(k 9 17 0x1a42044f82552b1065a87aa5231c4789b0d32ac990b512b0b62049193e13e2cd0f1360bf2f4ab0b5264910ada462465584dc6396a1325587d4acc11491232b69e9312ae1d648d170f54dc9382f8490e9109234ab13717d5549b2a2212518910d72624fa5626e1474ac9909f12b26e4ca5e0ae21cab12b0994dc15cab55d030a99361022aa4fa5609b21ca30a32f41463587d17e0bd5553d11e4c8519d68797210d16aa58a30572ac1f4106849292425283989c91610e5597217221ca30b92d454d0f4ac43c2e45a94625628c3da2a10e558a394a918518bd1092644848494a2d51305c91a22a4c8911921565e82de2e873424ba885122528558912cc2648692a0772e4a33ad1f0b52122e610e7a87713b54c8f16b0833ac43cb19734ec4ed532466387589f89fa423b9194341ea4249a832a5a4c8834ed090a334c9185eaa24fcf509b1233d49da4215b41d2d1071213d53528428eb690a10613243d2d05542443c7487a8c7136508f25281467a9327289d85508d4d42fc2a8878f2394a50a52464285289b284c94a410231d030950d61323d97a16a11e918830b543ceb07aa4640c4d87a8c728e204479073aca145493))))))
(br 122
(br 88
(k 9 17 0x2562522651709b97643c559292569084c88711527e52c5951543d594c41e5752422645a52905d8d65a54d4cd17394254a485592b4850713f1211ca8b89090e4bd1303b8a49662564aa2a33422e959552920714cc8da6e7283951748425432d21116838157535333949489944c08111b2554909518459a2a1765c8598774852b28e2ec808408ce2926b8f229245c9099a1164e85e54d24222e554992820b31e48a92156423c91a927291ab6829a18cb35e42363c83f8f23f91e35d1b2f413a87a7615627687a5621e4bceb13325683a92142ac8176ac8671ae5e8e213a09f8e25a97a35c25c4d8389ae22c2f4bb4842ca8f88991e7284d8e51ae59a520e60732f4555151e44e972a88608bd87917b11d1e5791720fe254909821211e55169422c2e5511512cc9d08b16943ccd08783f88b12621d691a45242cd6905f8e343c439175ecb28f205d2cc99099aca5ec358998e2949ca9a82743119a4541ca2cd1b22a4c86b8e514d5a44e9352a24a88108a8879020d62cce51a55908b0812cc46c2d28d93b2465f9ca9485657526a4f41f4578a10e294a421165c96e25608111b4ad7517a5a85d51721e5448d8baa7e1321c646c8716622c4cd172769584ad1b16943c9f97a07a9a982101135274b333519)
(br 96
(k 9 17 0x1162dc4d9350b731c26a6394223c5584ac8121c45a2621c5116625443c810814649b0b317212a5951954418c9913f34c4c42c87313e27a3688510e2124a88f92b204b70990994cd352742742ca274ad87223e51d1b4649e822e1ca3280915043d1b23223c5513aa882048ca2e1174ccc708ba968d90709d07931c4091b43c9b09aa3e06947cc70e626a4e8b290218e2754109da3e8a96e08f07746c838812f44e89f34c930832722544088b13217a2844c95e172154970552ac17a45ca124c2e49d13922e1669281e5174c48d850a6e28e5b4559174cc13287a5e21e39551117242899360318ee25cb313a09995e7289d25428e4a8b31569584e98e132202598b9156275350b31568b8578ab2f51912104aa6e51d1b23e0c695890a460d62681b4810b9214394359322755512b2364e5132dce314912b09f41c8f90e16e8b84d82e86d22d3d1ca02c9092dc512324a9350d32b21f48c97a0b926c4f8ab07d13e2ac6309e97a5445591728446c950692dc2843ea6a9085788c8b711710e4d9c624c2549f09f2324789b8b746c214b906d275132ec1dc2ed5726e27a1cab389a96760c31c59c9ea56202728bd51c2ed210659ca31c4a8b89661c65ea5e8d8264b717a2124e8639834cc4dcbb12f405130a389d52c418ab246758598b714d26c254930b521c0d25988125c54c9f07192627cbd1011c64c89a8848515c4438959324ea1e12b26e13d4ac9b8d75ec8da2a11b2dc2dc971662ace309b12a5d8b4a6a13644c1a5352741a4564992928082ed2b0ab8ab5d4a39692625049aa662025a54b4651707d0950b945c7293223c5e8bb0991390d32651b12b46423c6b2d44e427a63953534465170eb2365e84a9160e345c5e92e22e4796622e4d44c8872742cc478639062ecab47c7f)
(br 92
(k 9 16 0x2567585ea3621e59887a421660d69e84d8f24845f85f91e8b8424bd0a325c438b7424a88b290217a8a8b54ac21c204a30bd29434cab4842729098e2429a8458b68834251747c13ea4831c6b11e0438a26384f91a0f2aa8da09b524b345404696e9590f1060d64f9491b42565248d5b50912b166a882cc4f894af610e2b24fa2a13e66551234528b213e11a59a6a4e88a82953921245852430e1fd7b1154e48d4f4c706d44c275351460f22d4368850a89164684d84dada136234aa95b28455a2e9089584548d5b4a8890a264641e44ea6a4f9761512524f8bd1362840d6508b70baaf64d823473544544ab21426c5082ac4ba2e46861d2927c27cb71b413e0fe4d48c97a26a528909363c8994e445c1ac22e4f8879664684848d2840d63693211a2924dc7f2056d09f12117a3c8a103c9024b88554427c4f52b2425ba2a16d52410e4f8b354418e9e8da4d49d07f0790871b4a889593e2cc6391a14717e27a8b91a9084dd1708d4841fd0f2364d85988988327a6383f93e11a1291b49f484b7424e3)
(br 80
(k 9 19 0x13d24c17a4f4bb1029f88d9331c62ec2ed090529262ed294844e8558bb0851765285d88b10e5e8812022752b05d9011c62a25e8ab4e41c60f24997a94810236a5205e8aa9c969027c33a722652927a368f227680815539544711391266689d4d418448448449a5243c369260ce95a7a1c635a122144f424d290d6184cd06698e9c89b89318e1268b9214542528489ea2e44c46d2b2665a42bc4f48b2129088d9214e4bb1153324e5010718aa1154fc17a84a565d8848c22b24289599a1764249484390938d215444e44a4499394845da6a10e1091b4c726a2041cc63966116a893a4685590104fa565d895a1e38c9085d4264aca66368cd2d24247184e90226690a2e176272ba9210bb4fc848849c61024ea2611326e5544544545d4f46d12b155454810558da9c871845d372ed215b421e59840a7e23621e71a42a893601ac519029488b89d1b44a88d863a260e64ea7a1022751f04f24c25427c8d2ed09047cc710e9c92b22e4a44c8812d42ec9e89784ca56aa9392a611b2052911b4fd1509e9c62ec5d49ea7618e10246d554a41a494a2a9084fcb3139212958408469c62ed215442729089c8da9a96e09fa725a83b8d720e4988789e9768488d95326e41d1513f17635847c8b08f35c51c41d5908b20e49836a6e1563e8368b51dcbb03c9764a51510721e4082f5331ad21051d2122d2b11327c4d50110f274d3)
(k 9 18 0x4da2a46c4e48a97a19626c1f53711f54c2f51b1569582accd4d422a408459151364cd3704e47d47d2911f23c559ca09716e20cb305b88311e8a847a8e2929993e34c5951909f1069a84f92b16647c879161235049a88c9354a434c9488da6a9f88fa2643c27c2bc5587f45c4d47d0cb15c23c67119156418b34cc32c1acb31a647d153949d0b3072a661fc6996a1151ca69935136a9866820d1f34c8c8aa96e26c2dcb322a8d828e69a360d311b464b519a9991523c4f416459a321fc69859a6a22c9d06710609b46c9188f13532c26d130cb2ca8c9ca1964588c9661ca6ba524988d8b70368979ca46a2a34c5f48791b46452847cb70f29c89c88988aa2ebd94916723e958505670a09ca9597112b5240babaa2e8c847c9b92b2764cc8990f394d311d1365996a02752f34a8791f3024e4899ca9aa0204cd190e248ce513e19a2fc9ba6a5787f09f2567292b4644199a99847a2a0d68493924612a8f9561ca4d84a44bd353948494a22a1ca4a96e0e516e4d49d23226cb30aaa722962348a9ca464bd38c99)))))
(br 117
(br 128
(k 9 17 0x5a89e89792a8c8b38b71390b32aa52d671c69390731c05aa4e24e8ca9259af61671752aa11e8aa4e0fe8796612a2f68a90f0a111e639c641d53063a3647c465495c42cc9495315343c718a9a0e4f89e91d09913e1c616e4ea7651c4ec3fa928a85098e0fa5c45086396a13e3b88d0dab28a491604192e2dc52c7710f22c5452d18eb892729418c4b49928e15e284871a50fea689989717e4bc8796e32a9382dc9d1c69d89da324aa562a24bc4789788d08a91a9592d2742fc4b5072ac16a4ea3226663a0614a025d7317ebb94747c11aa6a56a887196e28e2fc1dc5296560c2546089d09d294990a54a429494aaa11d2b24c929156294b549d0d0c18c18ee255832962c460cab38c6584584393a2ee869531565f871a5293838c6595b49cb3a8e0951161665f89f0ee938719969d8604b384f90e54460459d2d5c427d4d51c94830e5faae9d82753b49d2b0b114a49c25a71aa61c627c5cc9d9662a2b393a2622cd2b1394a50f098a5612708743c9513e718274e354c4acc715b2ad2f0438ab2546389392b2668689ca528f82d51507d17e0d24a88b2de0b21f55327451c2bc4e92d254458832ac14759c9d93a54c9f0991674b44b4b118222ce30ab31c27d2941d35)
(br 129
(k 8 15 0x22e3f86b126196a386592b1572fd3312b0fa3a447aca28ead89e899a424ad0712b5544cd0d0b109d20e9992b115256ad858a8e2c24346b08697e2428382550d4acd90a6a0e4989e8a482ad674f52f1674ac17a2c4cb51c7f13d0b913aaa90d04ea7a4ac83a4a27a3f94712525613a8397512a1fd3313d24c5d4b11c5510cb1872962cc9c95545c8795710d51d7365c1666c8be0991966c8ee0c92e6ab89ea1e5f8ab863828cd9435474ac0cd4cc43c559623e85f9d221e2c46b07d24c8695541d3509f93a16213a4aaa20c95d4b385aa7213a2cd1721e41c8e92b364274274649391628b8bf09d1562c50709d166ab88396724c9587f4cd19)
(br 131
(k 9 19 0x9f890ab62aa9d84faa62b625438c8f8bb28e5586c89d2650d1291554ed2b0baa66434435411395a413ebaaae2ca848a9a1e23e0b15d533256908a0939276aa84e5170814ec45c90aa610261cada568a84a84a93e27612b4a49f20428eba84aa3a1c6aa89ea2a0e327d2548438c4984c9b217e4ea1aa891a0ba8f22da2e46d4842ec5c84a9629c89489f1562e45898233417e9995127e4e85b51f2a651c74a2a19a2bc3257527e2745a45c9821262c53905da56a8a7613e2ec718c11322c42ecab47447c255330e91725d83484ed2d61ca884e95113e5aa521060da4b4419262745fab61472d44889f23a4e4ab09097225414a6693271859cab0ab51ca9864ab64acaa84a91625c254958bd43cb11c44e4bb88b66c5f8b3a1e5cc5d49c9155b4454b9af6a385ed4745c1068ba564fc2ce5b45e8ab12927d4709f3244a52b1572ce2ac589514e5330ab12b156a38bd4742f443d6d0bd2da7189493a21ebbaa60e92549c8b9097272bd8a8aaa4b42544fa1e13a5fa762a84e9551674b459c2d28689f25a2c5471514e533177083266a391730e5d84f8b0ace878a3aa616727a555811629f8588e31474cc15671a7243c5251509e9565da7613a2de87915176958c69a827c43a6a20445820cc7254a985fa7e1568688a9334ac2f42849505095120c4f9d243c27cab09521c518609731735445ac94a7e9097615b434458525592f44345eaa61066386089c9422545ca4271821c16c9f4fc2ec5289f8f228d2113f1764cc20d5b2a68692b3642425589495310e0ce5597e22a479629384e5272ae16b0b52ed0d24a4d43251716b27c56c8fae69f86386492d45c6042ed9b4d42ca4d4a894127d0d10d09f3069aa7299811f2ac952c24a53511604f93938cab45c2acc74ed19)
(k 8 13 0x1470814844849f09f13a13a8f92a54c4acb30b35242948f89194723e928a9a2a5e89e88bada27e5f8978a8a8e52a765c8b313b2848b9c615124a9493d15117e8a93a14a2548a9b20a61ac544832ed2b08ba2a296aa84ad3927a4a8bd09710e2f55113d2a225645d6524ab385544394712ea8a424fd1f23425411f554a50a3a562429fa4a12b554950951214ad3d5447111504ba7a52c919c64945f85081b529102365250b32944a851caa92a2942fd6708712a12aa8898902ab9c62462848797615725c55cbf2a651d154acb7))))
(br 116
(br 129
(br 98
(k 9 19 0x1171014cc48498a8e12241d230b329a13127d1720441c5f8814ec5e84588104ba2e2fc9b13d26a4850709b22e41d1354c1cc4683589f1468383b10120e3d84097e0e622e5a83293e1551fd7707b48cb30479171ac144b31172fc1448b84691e4bc16a47a8e3d8848b18848f6479132657b0bf0f623c26427caf09f28c398d65e85e8488ae578ee25c122358258ae5985a87291a4782346b28c28c4b8b60770655dcb517a11e2e8f61ca0651dc3daee1ca40aca2b6092a2e3bb2e58445d1928e4fa960e620447820452c8f65d1729a51c5846517111e45c4b84086527c122598a312ec1ae60ee204478528ca25a849320ca0e6478814640e619c8b947163194914f43944f97a6586c8589ca4249f92d24227c22e3f89f25a48c9918b10756c56c730fc0fead97a45813e529131463f83f92f0ce15c359322465e9330bd51ca6a56033a0e2f613e2348f1ad470e616a2b85794734c0af11e11e518d6bd83d96a22d834ed3702349b1624884d9922f40ca1dd1713641c9f0b309f1ad2b11514a2d4488a31362880d64884893622c64a2ec184284d491226a884f96a2928492d2641acaa8c928e4ac4fa765c85857712d2624d44d5490bf54c9ea2e17e24c58d174bc242a59352a225ea493d226c185a8398898ae48a7e1ca5e825a8b93611e46537256a38899374ed1b)
(k 9 17 0x13324246c91a92554978a4a621229eada28e27c559a60d755c55c45d375244dc95a8e9a832537091a6e5c855d632b2959351235dc4ad4723613297aa210726a4644ed674cc2044cc8f10731c8da2e13341d5108f0d731c8da7a2ce9784350751c9306b97e17e13751c4dd490b1a6a559552b22fc4cc2fd370bf1568bada0b915617e4ca6e2b295aa23f84dcab15e2565a8a134d151ac35c1f454c25a8da8e0974d53735cb50ce324a884d5511354944d56509aaa2ad8545354cc9e92216327a2664dcab9ae20ea38a4a76b6818c8d0951fd51051c7f2041dcb50972361ae9b953136369a61920774dc59ac610e46c5251735c2d6b1a5615654c9ba769aa2a17e22a4d5372fa12a2ca23422cbf19717ebba6e26c2348f54426c1369988b2fc1ed5154c26d470959360ee9aa36729622da16d5249e82bd332345b5551551fc9ba2a08d14d295332624bc4c92b16d2c49b9ca4b45dc7296a2ce25ea389da5625e99895a0e11eab85b52f1fc3345085083099a4cc8d0fe26452a6ea884c57529624429455c51cab2a68a8c758c28452aa20ae07d2d4ab08b156589ca26e2da638b54b53511b26e4b45a84b4e51c426c7909e9592d49902c5373948d9512442ac524729222bc27c3e8912d4cd03689a96a27d152a226a9694269a021655441626b89f256ba95509594626e5288a9628384a93227a17224a28c2149f2f45889904f97a2c4555652555116a3889992b0a893d23646931242a38a3aee15654d3f1471324ad2f26c26c256a38808b29256842942549948c5345e89927c684aaa8e242b6a6e2aa97aa23f83889501264ad752c4710b12440ee2e5752944116d0d74dc45ca98baa7e46d3113d0634dd3b25620245d1315c2e48d08b9ae51c8092b4cc0ca2546932a0fe528cd03b8febb8bf0bf4ec3348d09daea334898911c4994d417a958b513517a2c4d709290a4f89990725425491464d9))
(br 128
(k 9 15 0x3064ccab89ba5626e9d8b6aa62564cc4790d5444dc99a9626e2664dd7312e9784c89bb06132868439531372653504d9ca4b52949c24e9a8939ca22c49c7298e0734ac4dce518e8a89994129a2fc5442d4bb24e24ea58ee24e95a1a8f831d271594349ea824d452a6a534b6a6614a4c85353331429a9996224eab9ca07953569072ada5ed4d12e2345296e11e6285a9a649c9e99a16a2e65053518a49cd915916d5244acaba6a266a9899a7a27a156a99a617eaa84dd2b17d54caa89ba7a26e5f88f4ed1545c04aa5a2ae8a97b12d2d53b12944d3513503184fab69b96f13651c9508ba6e2b25589b8adafa9da2a0bb27d272529589698e0334c55349527a4b4255350a31272d45598e99a0e18a0b3454524aaada4f51712a4ac12f58d2b2a6a889587f11a0a51fcb525a2da4da1a1622fc4c96d1762765b4b31562942644896d26ce50b389b3943947711f54c3952b1371534c49da2e698a398e16654c254a49474ac0fa4c4b50b52c42d49114a728989410b5525170b0932132a884ca9245d0d49d1b)
(br 131
(k 9 16 0x2124848993506ba6a17a31d194cc2849991521248c204bf4ec1dc8b9a626a4848b0418d32d49b1152922445a93515115e26a26aa89224b44649389b11e2acb525412e8b8912044ac8b02ad3524e22c91a5a5e96226e26e9a8528b5434254529161272d49f0aba6e2d49f4a53b2669a84fd3331c2d44dc55aa234c4da562a22a299a1a9684ac434951554fc9aa5ab48b08c709a92a27c6313634d150ab14a14a4a8bd42424c899551271364d4a5096aa24a89a9a60ab4cd1512313544c938d32d5212ec2948a90d2124845551314d24650419aa6a662aa9f8a989b89f4ac27d3f4ed2714713e4ec12a535372524852b0b512a0e24c92b11a86aa21174ec99896a1a544435270b513e9fa3210d4cca98294bb10d18431c9320c1329597e21a2a29592e4d9b221212a12a9685da2a12a99a6a0368b499a54448a6a9d92327c2044f8bd59c12d2522e45b4ec9b827d3b136a98d30bd4cd3f0bb0bb25a4f445a4611327ca699251c48c458952268ea4226a48c11e48a8e11e2763593e2766486489f26d1704a9622de5284a95e0732549488708722ca307716509111a1cc408d627645c8b4dc9f0b789f1dc2e4532524b83688109f4a49b4acc5)
(k 8 14 0x5caa23940d69b98a0b9315251274b43145553725e3f8528c5594314928959212deaa84ec91aaa2e5510c72e2b29b225e49812aa889b1422f4bb13b0a51664c8bd31418a598bd2425f81dc5c52b1362fd5515118a9e89e83153d294bd3642924f56722649a3607112a2655b14914956c91554c50b2931314a594913751c7f05c98a96852a9a0c514a9891324c052a56244c53646b9650bd8b91b5554f44ac6c8aa86d2925c85c9221b24a85b92627a2544c847859a36488368a49225c98a2851545c2465e91b07f0c528e9085ea969e89092a0ee5b4c705e863a46a989ea7e13b1cd210b75957317322a4f51705eae60fe528bb077236629ca22e4fc14a9b9ca0e54dd3b236484bf0b91b22ec62849cc718a2e455a3a14a0bd1ccc52ca31d3d4ad1f))))
(br 113
(k 9 18 0xb38b730e2fc2327289c8e54acb8aae1394ac5b9512a64d53713705b9429582a29b8b590695ace394868534c71b29aa5a25a32a31c94a6a25226aa994b43495826d8309b21c488c195314b2bc993952704aa6e49c25e2cd3709ea5eb392728e9582d2a39274ac8b0a4aea16eb291513724eaa8b394a638a394b0a891d2544e4a52645b4a8ae25350d0870c7524438a514926491106938970fe26c5b8588b751c5242dc98aca9b9193951b14b24e5b4988ac8588a12549892713727d2b0972562c60ce1fd274d418d1514a5985983693210e2cc9d09526a508b884ea6a5298e14d2444c88d14d1272643c94a0a52649b09127418c4787111a1294c49393658852d2721c4f9ca8784a8156648b14b42c5390954542265098e12723a4e4953053515127227c8aa92838aa9350ba9412761364cab224e9491939453472ad2141292939193342dc4d52736416ea68a50cc94127449cb1aea9a8b69952ea14a8699a0b7136b48791324a41f53523272a6626646426caa88cacab186c8e55b4555270c10b33653543c16293815693b3e4a823cb1394364c09550792c467d6d4d44ec1ec2647f1169394a162162608831325b8728c1135284488ce14a28446455563255370950b3264728aa8950951333945b21e2ac394652c4264a50aa8aa509369c86089f08d1925d817527149304b3093af627c9d0bd93611a2ae9c8da15911a93a922922a8a492a5084c9311492853513527250458d3709dab2aa84e8c14c4b745517)
(br 128
(br 96
(k 7 14 0x5448d8a5a4e1622a25da6e18e9a8b19592dc1628d865a9622e8186ba1e22e2ea989035ed33236564a89274dc13e9b8c724e21c5551744c9b0a68d62b25b88d9620d626c9395607f2ae9c855ab25349aa2e1569d8594b709b5349aa5215926cbb4ac18c49c8993245c4c4b7026cb11161364acb713b27d371940fe86aa6166116938599362565b98e1361fcab10d2ed7302443596ab28558a4a364a4be881aea3e8b283e9324a96d0994d519)
(k 9 15 0x2748785b49391a658454ab3342743b8ab26e08d554bf0cb29a95ab20ab24eaca1a069927564ab1462e84994a0ab2361664e91a22e4d89888791b5252710d17e4ec4ad4d13a26c2a646d4d21a29aa4966628a50bf4d46913106311a1fd49136136a685a9a60535e45a83b94a9a8f20ab0a4a364dd652a25a89a8d21412d4ac89a8d28b84ea7609f23c514641742523e8ca06527c9107712412b15c8b12e59897913089946b59294344ec9596e10e25e3f89146c44c8f1030b327c0aeb08a324e1e44399630258d190565332ae15e93ac21469591944c1ac938a8a268693aa49412a22564393b25e44c464979272561968789ca26ac894895855a064ec89a72c084884dc914640ecc0a5610e21e40d81194244774d4091564a8afa6550d10329644d2d2d42cc46ccb10625a5451316105721aa89352762dc8d8ee22605b44c6106b98e3c8a326c29a9c84e47d23e3f92913a0fa435592769594a4c82b69ba2e2668f89b8b32b634c4c49746c4dc9aa260a6a2e9990311b1aea387e69a0654c4cd7b2522dc5054b2aa9c9591654a4296cba9a8ba6e16a2443f91749c4dc9886ba9a4b4aaa1e26e2624dcaaa2e8993613126c8f89d96617b1814d4651174e4194989595345253b4dc40c6b8b32ad730b508d0951162e8651245289d1222ca388b4844c8f11746c55aca2929a8d24891713b24c4d88b08b54c4788d02ba2e2cc9d09b18c2744790e3c89391b034aca1e53904c5490ae3caaa4cc2952d4a4bf14d13710ec588b9561369489c84e8d22363889a94d4a448846c9b2523c8774c42442449c89b46c46c491320d69484b83b932244653141ac3b89d47c1ac4c894a762acb34acb1))
(k 9 15 0x2a24644d89927609111a358792262653709b0f2a38898bf2620d64d93545c1c49a8bf15c28e3162ccab4ac47828e95aa222e4d8a6ab61795452d0bf4d53714926e928bd94d15634c9a92b4c454455845cab1512da0bf26d7716d45c6a4ac92529246a6e359352769996211906497e132275131ae23d6111754d3321a232a39261a62a6989611475242362b2a9a6243c9f94726c21c1fc2cc9d2aabe9612361aea3a56047962a480ce5583257b2728b8992c49b08b8ab5b47f02f47f5d43246089960c4252f07f2c45d49b5441225f84e93213abc8d712f2cd350cd09b1ae13a9896269a6e8a88d8aca6e0e45654909311e09b4dd171a446d3b035a922fc27e2e6b492b1a41444ac695654d17b0d29d821a9b93b1442d4814644941453b23a59413a9d91a8484084655915329a988d216484a2e48815c9123246c388810714e4bd0970ae2044d97908f5cd5915925e335615544089d12f27e3283b91723d63159159554c0a562aa9d80fe95aaa84a6e12a2cc2cd371374bc4bc1dd5926e5188f43426e4d8979654ac2569ba668982553712e23a4b4ac96a3344782cd3744c44cbd0968ca2b2869468c9321460a32c22ba6e11944c45ccb2744d84e97e2c44ed1b324c5))))))))
(br 100
(br 119
(br 129
(k 9 16 0x12f1fc25a989392926384e4c74d4aa863ac212155414a45a5a1169a9722aa53c9a93a23a2424d8d709795648d4f4341232749baa239429e9b8b90b913b4dc2e52b2a646c1f49d545350b913524225472aa28e855a4a58821d3509f3ac4d88d92616122c48d0d1262c4a756c29c51c5795b48c4b92f021e9d92356c2bc538f6a985f8ad94e8d90d10d51c9311321a27448429c3f2961d24c91322c51c8327cc504e96754c1acab0ab46435c62ac20bf585550bf24621c6b8ab46c22c424ab4dc2944c48e9564d44d49d02f56131d550ab4dc29c4d8ab43547092897a6a254a709513129e9a88c8b2558558d709a92a9887d2c429c2fcab0ab47489a1abc8aa898aa64dc48d1b21aad9b212a1624b8c728e4dc16d2f1360bf1671cd2f16229e59ca512a27418cb12fc50a761772fc5892e26c554256b5a3a54c8493b29c8705392f31c29ca511d2c423a8d95721225e8995b14908529429c991621224ea765f92626e44c978a997226e5e8244b117a13a544b90aaaa2172358c525c53a762624ac90ab60fa2c44d897835a964e8254978872f4850aaa96488a591616290a8e4f81fca794e3ac4e5310934ec26a9784fa4a17d2d24b51d1674ed4f21c242b392e2ae21a5396712ea583585a54f21c52d5112a8384bd1d2769582953b17227698898a5e9b82e48513a53435835a3a2a62c4978428a74747d12d4c427535131435472ace3)
(br 134
(k 8 12 0x9394f29a474ab0bb0a6156a7ab65bc2ad1f04a9b214e9089d13f4a48fa4612746cad91f28e4a54b04c4b712f2acd926c11716cbb04da7216d4e49307b13e9394b24294855c4d9172bc46c4d84689d56c4184e48d22c4c96e16e26c4a9766c82ec7747d1302549b2425592311b1552723952f0a68bd4e45592a12a90a3a14b0ab49c8d85597e4884952f26d311064ea5a52c8d9212dc2dc970b72fc1423d84196e5d85d93e898a68a392f4b493825a55a4e25a8994b55c4bc969275a42ac91294e3)
(br 131
(k 8 16 0x14727a1cc4b44752124e918a9a520bf2722c43a449ae615b1cc6388f4f53b11758c419762a64a4a393605b2ae1ec5fa7615c3196b2a627a13e5da2e21c9182fc731394ec4ecbb15353c4ecc713b15356c9f1530af23c4e8c748c9344cb127659c898830b90b11729da9605b48c488b624e91a7607f0e6aa8f60f65094e24e16752d3b226478588d607b27c8b92e17a2c4899261272c48b8b926c1ac27a3d8919269d89b31c51c4f489a765d8a6848a722a69293d0910914e51d12723a2552d0b948425c4b54b0954845e53d424ab38c2765d8a384e8c618227449c532ac27c730bf13627cd954c4d4a391714f2749489f20c1172c4630f65aca9a260bb1622545709f23c2ec9d15e27663856d2115b4b49c95649854c5e9130bd52c9f05454b27c3d8934ec5d84849f45c4ec58858a4e2722b69692a25a9e89c89f52c908b38a789493e3e8a151cab38ceb)
(br 132
(br 113
(k 8 17 0x25c9593709511f12a558b38ab21c9391354cbb85592609f44c27d2b11d1414849292d2622a69494b25660d4f09716354d3723e5b82fcbf18e2dc55a56ba96712b050a56aa9252b6908a6a964e416e7593e17e484a593143c2949593929e2dc55a7a2569b85584a91d0eb21c3d8932aa31c21cb75ec9ca3ea385387308712b1322844e8e629cb716709cace8d91f24e3d84895607912a5b87712723c12e5b8c60ba4e41ccbf21da702ec771ec3385590e0f6638aa89913a2acb75ec44c46cbf09747c559260bf21c5081265297e4b846c7b12b0e60e618d1b25c1ec8d9265b89b9761262964387b29c4c4ab53c44c4383986d0f2908ab2ce24aa593e9d8528294572ec4dca08732a65b85ba7229a5d4ab13127c4f45d47513a2825284f98a9682945713b26e2f6a996e13b3149f0c516e4b8bb895a8e4ec9c97e13e2ec5284a8992fd4155517)
(k 9 15 0x163254529b22743655308351c4f529041a7a8f89b95311721e9e89790f24c25e9e97b27253d731251514f59f125055aa69e86311720d2b13d2e643d8303ba761262ad7322e5f89b91f24a4f495a425d847421d5312a5b84ea2e14a9789e87b0c513d254485552dc2544f55545c4ecbf1531269797627a272262a786ca9a1763989d25429e1cd3d2944f51d1ca55a3616e16e6c91713e27a23c16e3693a4842544c429e57a5aa985791e6c85b98e18e8faa63944e8a996e15e628bd17e27652872a5e9485f894a9e2764bd3d15531c285390c75351b24c062a764991f2dc24c9f09345c8b02b854c5757d1729e1369792727609493d26c8d1292844e96e15f4a49f153276252af8f65da262aa0a54f5530b713e8992f13d1a21294bd134944a815657c4aa5ea985ba260e62a689a2e22e4197625a1229285f92b18344d5513d25e1569695513a4a85d88708f2aca509892a55426d2527cd90a52262ec4ea3e12a11b15e6caaa090a2eaa90f2ec4f489a524bc4bc44d2907711e9e91d089a5a4f889aaa528474a529a5551f24ceb))
(k 8 13 0xb70e611d54c2e42b63d89f0c6a98638a706354ca54ecbb031c4e94a23d3b1ae14a2a64da3a4984d83197613e4e82ec9f16e27a4e8e613b16e3989f4d427a4e8948e610a29553039aa64a53514f46c2545891e49830418c9d0e627a96aa6929d617117e2544993a1b24f8b148c256494eb09f4749388e86b2c45297e24c4785c9362ec53cad8932725388e8929d64c44d54b27d4712114e23c4989f12527a5887592752c4942c88ea624f46297e918988bb27a24e294bf45ce3)))))
(br 117
(br 128
(k 9 18 0x6b90e1764ec439c617621c9d09d1462c49309d12d1313051321e454b709d0734b46c9561c651c255530bb4bc22c2542549b2f64e92906b12e718a98e31dc54c732dd2b15311d0adaa696a2620e94844d534bc2c289a660792c41dc43ce343c7195141c1ac3ba2a20c9d058a0e25a54d13106398d906b12a20cc11071c644d2910707d38cab4d41c619641c9d4d46689a982a48418998c638c38d530e32be5b8418e32a626d470e34ec2624d8a109925e4ec54cc11dc418e31cc94a564f846cab055a9e4e89f09e92a46cb704aa625080d64f92a10e5285b97610a508939561b42ac254b727427438cb717e0f252a6a9682924e8a512a5589313e22613a4d96e66827a5b9362745582dd2d28444c1a4a113a1429785089527c41c98956ba9826387186693500fa71a6a4f89b4b454c4fa2a5884d4770e34ecbf1510774bcaf025c418bf4d49d12ab085f98e1064cc0e246453d35164e303f88ea322c9352fc2a24a8999d24b49b096a0e5084bc9b27e989568182264f9762bc1b4b102a82a8fa9a89a9192544d93a24e5284f89b08f28c2763588713e54c8f88f2c426caf1328a89684eada2956916d14a15e3e90a14a0fa4a9152acd1)
(br 129
(k 9 18 0x5f82ad072264c55308b86b93e2ad35136294b91071560c131c0aa4d9312ac45d134ccad92626a31cb0841c9893655a8e09b4b49885447d4d42c4559351313044ec91a4a26aaf866a3213624c51d3509f31c5f84a84d97e41c419352ad2d4cc9d09b12b2622be54c9a95e4e8bd17e24a0a126c41a0e2fc9895626a2a21ae3a53511727646a0e20e4d95507f1511d52509b4c42fc5789d87492157c9f25e26d2b2e426c508bd0e92625581551fc9f4ad5f0b913a2ac5fa6a63a2a14627452835c4d53154cb10a7936559b215611a4ac27c558fab094d2aa26c6b14213e23426d1744ca4ada49427c558b14c409b47496a8e4bd9705c8ab162988a113b25628490925235890899364b4929311c41564d8fe1132565248713618c3d8aa828c8d4ad4708391a2fd3b10724c4bc51c9da0e524ab54427c358544bd0bd4b55504e97927c5288712e24c7d182027c7d41d792c44bcab97e0fa29e9295622e51c1c55708b305314d455c56d1709693359c55d792b65453b464e3)
(br 131
(k 9 18 0x17238cbd05d97a2742ec951c69a89a89aa7626aa9854cb108f28c4ecbb13b2bcd10954843b851ca32a628438c9d82857b272a9a525e90e176274c711913f0c64a4162b39c69a9210d154c3b8719532f44ec4eca531c93015338d7525a9397a1369f84a967254a98830e212a31a2a3044e84e8c11f41764a83493a304590968318592a68a91f2546d02a92a2c43047d4853511509fa5a939191151fc8485895312a1645093a6888a9272521065cd1f073276594155534ccc72ac2ec1fc56cd9055a3a484e30bd24d5305b55125c6c81c635d3510a55ad61c6364991532f5330bd21e23c2a69994f2ad151151624cc484d90a349d7712b15326a555211d244d2904ac9d58422a41972156518931511694cd2909b10f4a55305c84b49d19a3e83491a0fa2749512d1c452c6b2aa9a89b38d471152960971291549f9622755309c8bd27ea99b22ec54c9316b51c51c4e8c71272ac398932a61769f92b5cc4b427494aa22ed1357c12e36455a6628c27455a2a2a611e5596251c156519762c254c639262a69480fa55896a969a866aa271a764f84e8cb1761265789c95524252c9f09518e22654d4d0a9a42aa92d09e90644ca9a521068a8ab57c52c4245b53916d2aa4a51524a468ab1c427ca4899a4231c2c54b0832542d83192e09f54c4f4950954cca49564d84183b8832944b84b972077274af0732ac52c4b8ab09538cb1093055a7671871a522b68984e9610fa4a458a664fa6a15e2c427238d892ac305411352b64e46c8e32524949f46517)
(k 8 14 0x2ec3188985c9c64f851d0f0a893e9592f23e09f14721c6ba5625e638afa4291891891a628b8fe2462fcba94f0aaa7a8994b4a539141485550d92544bd3d5b444c8f84aa56b284189e91e4aca502545f8a9a5e95ada22e57d3d17a8a84e84f84f94a9084ea7e1764a88a97aa882e4bd25e17628e8a89d27d2523413e6384f89ea428789f85caa631c90a5e2be8d818c870a393e2ed534ac4c4ab0b914a2be294bb13138cba84e8e32544b49589f25e5044f454c954c51545c9b11b0a7a7a2a64c51738c254d717e25a2742ca718a593a11a6caaa4a44e53d04aaaa2ec2ed3d09b2747502553b38c5455315357c5f86ba468aa561b24a4a895f08b09731c948ea25e9e863aca2f429e9e8bb12f5e44f5652a246c9544c48c614b886393b2352b1234fc2ec71a4213a44c8b0d9153454bd494b7))))
(br 116
(k 9 20 0x9312d56c9f09325a9489da661ca2549d0932c44b428ea585399a266728a88e556c31d3b10f4ac5441c49f24e9694691829d2320c22a9a9332ac01ed3744c9f57c4993309351c2524f89b9155446386393a09d4dc4d4ab3944acc284dc954d45e8e518e96a762261ca938555275444889d12717296a465d845c4a4b112689862aa62ac9b0a689f4ac4a9550bb19612a26e2749f09f26c254b709f2ad2b08509b17644c2a68996e4a98e1562dd0d028c951422c45ba262ad354b40ab12721d1b31c25431cb74ac46d1714932c1764aa7611d14695855aa64fa2a11b1512364a89f2ac21a5ba2622c44c8b90d24c5448994666a0227625a8c9510a318e5a418d652a226e909312329a830896aa24d84647b276135244464cd2ac3948c83daa24d84d8af17e668a11569a8a512217a429210cd09b2ac899ca2a6a8926998908559314cc29ce50bf10d24a2a29a94e22ccd1fc2ac1f42bcab0e62e48daa20aa3955b0e50e52ad330da1162552d2c43941369684d9ca538095334ab12d4bc8b9364ec468b2a322262daa787f14d57c8c93b09b2a64ed31395330b928e17229e29e254ab3353313344c9daa24e8a79311360e69d91b052a7646c4b53111b2a68992625a484b90a3262295231230ae8b88981b49114a4e87304e95e26d2d12d2e42e442a424f98a226554534cd04ec6d3142648692f26c14f2ac988b126c6292a96836a6a8088b84bc51893156a795e0ab4c5630af18a5447315315b45c27ca393153c53d1b1171226393611a4381ec4da9e136439171062acb9026cb958c9b826d632ac29c234bf11756c2ad375b4234a884c55328e0f29791b26c0fe27c9b2be55829c7b17d24d3553ccd0a712319645d370830fe5c84da366b8628b112635c638498b92bc18ca702355326a4991b2fc41c538bf2ad3b45503)
(br 114
(k 9 15 0x26c6b1425582ac4ed0710726d3322646c93086926ad814226cb10b21f4ab54427c4ac97925584a79371472c429e50a669a89d84f91d51d1911d25a2a2a9936558a981ed19066a32232989562623f88d51c97a1a1368d94e22626a16d2bc3354f2629991346451c8d08d2c41624cd4713124c8b93607d2666689b1312fc848b11fc9d1372662628b827cb15ecbda6214e9991724a474ab08725e1364991713e4685f8e21315b4978fe25e4689797e14ea390e0bf1c49311d1622349f08ea5e3f88e835a5e5583e93312d51c9b5445f8ab1f45195513a2c445ca126221e5e45e53b13b1715942c5471375e53111355422ca129428c24a4dd7907f4c420c632ac21c24d312fccd4d4043a8e8e94e27c51cb18a3a3a45c254318a3a3a9d95608ea9629c910912fc244cd13b17e4ea62099a8e474ab26c2fd13464e312b13507f2ce95925136559310af07b13e5183f83d99a5582143a87f2aca895f26d3709a8a109b4c4ab09b2a29284d4ab0539564da6ea98a884bcab3341375e4cd4d42ad092622a64d9c61064d498a368a8579092262762765794626c2fc4d85792f43444d530af15c28c534b138c29d1b24c24c57a4613612626caf45c4249783ea2626c29e718af0459c6898ae2760d620c338772bc348951464e90d27cc5)
(br 129
(k 9 20 0x17a10906d2e49704baf6838c70c51dc9ca761fca313632c2a24344ed3724a4686084e94a25e484b910d3353513126c4e51929c23a9d92f149454908978cb06b2fd5106b49412a2f5511514ec7102d94e2fc554658c751c6305eaa23f89d8b117e3e89914a28d1d06094e2945f85fa5eaa8a107d24220e96915151274b90a3af266897a269a89093912512a44d2f26c4ec51d1d08e93b24a5389b1f51921c2725389b11d08c89b25a8e85c4cd4c54743c19a6389b2424e51b03899a2a28e88d1313144da5e42431c4b89797e26d1309a85097a2942551931c4b414a9c94f4d44689a88d25ca70528e22fe29ebba6a234bf0bf07725cc54ec930144c529424408b1f4214a5122a38a7a5629687a3a44cbd1531361ac484898a3a965e866b2a28e4d4992e451c50843c7d14244c87262314b108aae64dc12d4b136226315714bc314908489622128983583e8588d63188386b2f54b14e0a8a2633448418c7d2e5350a88d618c8d13146417251890b022f6898a5315374ec9f0438e2071214b905e8954749109502b92a41d6b33412ab5a122d69d825c712944ccc5883a763182f2369720873047d26218241c9d89d86089d09d1fc4592d53ca710d0c64c49d87151c53d3707509f1556310e6684c4a311619a3f94a9a86895112f55c8384352f262a783347d1534c5370951332744887510a3054726c19aa389a92b474999630b90b212e3e84a93e2f2ab8baa629d827d3b1754c537464ab05ca2a16d2e44c4b117b27c3044f9564d82ac9b1fc2e41169889893e668a6a2612f13e89aaa9a84c54d14d5d41f53524a8c85c93b0cb44c4b8909362265289696213924cbf31517)
(k 7 16 0x4ac8b8b2a8e43843a5e2dc21c6588b4d4344ab11545c45c9b1494352705948743c4544da2eb689692713543c14a93a36a788b88b96e4ac9394921a4d5310b4a362366c86389f1368a8a512b0c741d2d47404998e27d350951074d53b08725627d511371a24da5a171276968c487d26255d531b21534b5512dc27c5b82dc60a6a9da660d126a1ed2f49c2d2ad95329a55caaa2e8984591713e24e45c8c98e43412a93956544cd))))))
(br 94
(br 120
(br 91
(br 117
(k 7 13 0x54cbf0a12aa718a312926a878a6a462cc54494859a2a0a313e126979420c20ce27d29265551552ecf512f3a45545f88d9c629c25451a1e3a4234b311b1665093309f94291a7a15529c598a8a6609994e5fa361664994754d1d49c908aca5a50446d392667186ca2e2ec15151c778d953c71a468681643a90e508b914a26452c9192616694a720ea6c85993309538d1d0979c61c69493e0b24247489992925a4249793913d48ca12ed13)
(k 9 17 0x2360aa09724c3d84f916ac90944c22c315094e428c425390719422cc9f4ec8788489f14e07198a18a4f59515527a5aab20ea849425d8419131132cc538994742aa4655901ad591d41548d906071254bb44c44c8f84a8539429ea1217e38c236719de3a4918264e344c44c29c8c97617671871953053a9e9f95617638d3b47d1d21c22c8d86991f2765592301c46b13946c9311689894835a7227c4a89491a204e3093129146918a991f44c698a58fe4ec2aca347c8b8a7aa62768989c88346c47d2338c8709c9422542721aca10e22a62d5134f40aca3e4a8e24397608f93246c870991c446821ce31a62eca112c48c4e4ab07f12f29c47c9346c0ee698b34ec139284931168984185923226421c4ca7271844c4f82491a508508d628c5384e4a11c4bb1ccf507a9424b447caa87a8e32841c49f12d1ea97a521c63141c4b30e3254538598e3139254a11241dc32883113102599b20ee1769982051d137535230d90812ed133a434c2144746138c44c418599d26c8194d90fe9484194e4c94a226226418ef0ab8750c211f1c53d254529761328a81647114a23a46c4f51908f86b21aa893d22a4855905b04927a164711329c92a71852847d1d2b23a48d36427a4dc9791f08329493820cbb1c6a79230439761ec4988b10623420c855642551b1c41c6528c26295e11d0a7214284898ea27c879461de10a5391f46c2464287f10d28c54d1320c44c10a899b23142fd1b22c28c46ca70d623e9985288e88522c4b8590e227cd908d13e1c44b86d10a62835a2a5988b8750a105f8e6116bb859d2f44c7f47cd308995528444c4693e08f9464194a2aa07a1fc3a942438368a8a6a2aa8a9321de1554bd1d11b48453d530ce23e44c8308345c47d470c548c8538cb9))
(br 85
(br 143
(k 9 17 0x2146caea2ec5d4754ec23cb516d2a2a785a94125e2825d48d3ac256b593f15e1492e49f9291769d89f96b2da4a5270718a4b12a385a5a94e44e4a897228ea0814cb127a27abaada336b892f3ad3514126654c5d5271755b41ed630870f62e46ca761d69794a0d356453c53d3f2bc3bc468a0a6a758418469c6122106a3ad654c38c2352b15d270b697252a1a0ce21c56454c5055949c590a4a8e13d3bd592a20d3564909892a211aa4a565c8a48419472e458c8f176578b185793b4d4939b28a8254ef095aa22a2a48a8a7a27693a2a22a6996d14a84851d3926a25611a9a89595b4bc5d553176a884ac5da82b68b896d1532852915917208d4aca9aa28a84a9091222a61c48d1292a297941046a5e244a09729e8504912525a42e559135464b13d413b246a89723a421cd908a87aa8e9584ad1548c4bc3bc8712e3a8a3a6a1723a429d2f2943d452a7626815c848e91b252aa610e2e49c93310e364338e214a9a93921214a21a3e972a884289ca6a25452ada0b33aca98388a34ac1fc5fa66938a881655156493838a6a1245448a8a8a6a5c89ea723a44ad092345649585aaa658c598a8a4642448d3904315e15ce31474ecef0a39334ac59d3927a2729aa32b5820c7190e31c1d44a88b2a25397610e4d4ba9512a6135544545752345d446a8e2560495642bd5148c5453b12e7782cd2b49c4ec3ac958498a62fc6590e49c46448cb5947544938ce388d34fd1d)
(br 131
(k 8 13 0x1723a4498bb086a82122a481c47d1429c9090284e34e4b912b3a4571394a54728d3b0e348ca5871ab610ea9875a661421331d4b929c3a450a7a2762b25247d1428a8f61d6948eb11e2484a4a10bb1c4f515e24445422a48a9214e9c8488a14f4564214a34a45913d09e9ea94923424454719722127491a28e2564245c8b39d617299a2a22a0c6454af38c5648a9763a41674549696d1c43d4a11d29493e2763d44e40927aa924789d9220395247a8fa13b4d51914717648c959d20a39334d4968fa1b48a88f2e456445499a4e4ec4b48a9d62464ccf5284b1)
(k 9 19 0xa39c66c838d3928ea78234d958454ca390d56c1ea538a39c6a486389384b8a993949c9fa9e1b286893ab61269d8126b38b29e9d614249cd31471a64f54b149139129295531474348c8a3a960b123c3fab605ca2a2b24e4f523a4b54f14f58429c93ab61723d5490872c69e88ea1a9785252716721ca3a76718848398d64741acb907d4bce327a2c41fc298a15bc38c6b058b1614271a8e0429c6c58731425390e14255ca38ae1461423998e2a620c638873a41f4970a315138c5651508a8bf1752c58b2b2a38d949d2b3bc12a868a11d21624784784ad5153c22a3e8748a6254418589420fe0c2244a138c1c6a391e778cb21c23d5703f9ea0e5524524f523a2b2869c61c64bc1f4b1465270a131c3bc1c6868a3a9e7585ca3223a4bc3f94a4244644650d49c1164ac8d2921fc8c8608b53bcf529d2312911e32c958244b12cc53c52453c4ba568a82c45d9d29e8a7ab61d26cb0e17215321c97926252252438fe0673d419cbf1de1ea6584f491126254b308723cb11191ca1225885c8cb4ac2e51d25c2968e94f119256af877aa60ce97833a766cace21a0872fd6714223c14c41a9e0933d458996a38918a49191ea2b61fd2b5442c45f8959ea8a886a8e2321627aa529385f93d147256454b926a5b42e56310907526a454b90e912b29eb390e8e88682551d4aca513513d47456c3f88d51c1534f51d10d1d4ef3ac2fc2be598834ac9792349c11a25650a5213d285090a3a924248109786d2853908f1425c9ea24e26a7aa3253a3622a2c4454244b12521de5d9ea2fc27c23c2ccf52c45f85c827d333d4e312d4bd190294e30d951d270244e3364eb4342cc21d150b11fc3d49387f13b2b28a869a8e4a46b0b11de4bcbb13b13b2cc2cd273643a44a8870a12ec830454872c64bcb91ea162939c615e49c8488b14a4a4bf4ad17)))
(br 79
(br 117
(k 9 19 0x484f52665d42929184546b14618c919334ac28c31a0e44c29648c979131fc9992932c2ec358d922a3883047f1b218c38966af89690d29e4cca393b29227e5252f1150fe29c14e3f92a51c25838d470ee25c630a7116a98719154ec1fc71871a2a978338e319725e1c6339b21dc38c8716728e8a8e295814243a5632c434a712b14ea78659d252489a46a885550f29e1b28681ad670e62ec95296b98630970ee5195319629645c65d4738c254a39062be116a994e12a8684a8d9162598a58419b274a561471c658860a660b959c5a499454485290b13a5074d4196a3835a2641c598418a32462cd150598c12c5330359622cc83a5212b1221dc4296653c4ac8315341cd90c10fe1ea53d232b6182234b329d270830d622648c518b32c42cc39ab61625449303fa722965790f07519c43c4352325e28d510a14b4e31390ea4244d495aa22a2969760e22c41c43a8990faaa8850a1294305350e32265c52d4a449c4bd5112f4d44d52912f56c1f43a4a30d625428c4ece35545547192323a97a5615149d0d0950591543a8978fa2952d3644d44d54710f22ea98aca524b457c4ba5e15554c718a34ac4ad23454ef)
(br 137
(k 8 18 0x2ce29a8b9234e446495aae2b252caaa6e1729092f1591622e44e45c91931450a5a16234c2c51911712355cbb12e49c49c49d4d2322825551712312352c5cd3b2be8383e87307d564529092321165ca5a2aa4b98aad86985353912f2e4c512d4ec3145cabe2644741723aa5a8c84c8b923217296962998af92f48cad92b0d61412ec7f03ba4671891ad61c69793b07f57c4bc3b92627699aae12d54c978af9190fe16c1552355c55c7d2c454c5bd3b1262329992f25c2c41092ec55048cbb154978fecf82a98a0850fe2a9c60bb1cc528f51720b948cb127654c71ae613b314718b11554bc6b1194cc172628958fe464315332a64ba6e21a4fc2b651aa60fe91886a664bd275441621ca3583e85524eaa87289392d296aa9de25d5907112d2c5812121212725443888555433e3898ab6825e3898a20e49856c7138ca506985aaa25083e96218d16a50a9a13938c993d529)
(k 9 20 0x45499a562569187a91e4dc3ba322551d16223a438a11192444a4a548c11621c4dd173149a89aa325c88c841a6a544f538c4348b92628c0528e916295ab69d858a662327a92921226e22e4dc3152148ca59c6598418294a391748c484f511d4bce334c0d62b6266b998a2666c835a5206b4ad152cc45a4e0fa3d4a389132c14e14e7a895a121ea4cc8f2ec4988308c9622464ec5d8975444dd150b1a66172a89094ac295291352a26c9662320fa2c44c89122a7a89583e9ea0fa53a4e18a84996022d5328ea79721724d519054d591645c9191322c4f511918a488a885ca56529c687812a1151cd2b5644dca30a52127484747d2129797652c14b10c8703b95e9b8a3a4e2cc4b428caf05b49c7aab620c0a356d270a51fc5c4a3a9e22a2cd1d1ec52ca714924c9da460874ac0e24398a15e0fa8e9620fa2c52f13b24c5d9a60871464b4b9139123454910baa562522568aa5e43c58821c4a8b114695aa27a820c5d458a6e52d2b0d657820c96a561154bc96a6e25e9d83d8b12569183da1e8e9c67787a90912325a246948d90932464654722a4ad5924212d05c88f276628bb21aada4607f27627657a4652c84a8e1b214a628bb4ac8a94624649c7aa66048ab6939330b1252454f532c45421ea3877a46a78a58872469d818aa69332e4910a11724a4a538d07)))
(br 73
(br 157
(k 9 17 0x89855d1354ca38264e51d28f88f9134fc0fa728950a30bb146b695112e2c4599ea0ea3944a95e2a24f5152344f48781545997e0aa7188d0a31c62ec5983897eb982a92e8f871a2e0a8aaa9c94927a2c42fc8f8b14a48b9ea0f532c578a314b38c748bb41d3507d12227a84832c8708744c4f4898e650845d132cc588b648c478bb17e2cc979172365240b138d4723625d1f0b6aae45c8394d15338c2453d1628995e1d22445094a62846cf503e8732425089109128c1c64895e2e638ca547cd307591f51c8b90748caf10a25c55c41c41c7522e6c8e516221246c9144c2fc2451329450844ca11b24f425a509c66385f8439422c4d30d927a27a3651317e5a855c570879d24bc7711f31c8991720e5d857c8b91f15c27a8d91325c2ae2b91e22e2c4672ccef072891091314af16a0a39ea4f45a9220fa2d4368912ec8785d8f527a59d132c4176898519ca2447aa5e2ee2a252d1f1d223e9f93511f59c5dcb347519)
(br 117
(k 8 15 0x4cc2553d0a0a12266949393d40a6898a48bb13f4cc2352932c1fc4b96621a41ca757c52438d0d21e27a14e8daa605daaea9a2610d32c27a9fa3e10e8994948d510a8a3e418832b68f94e0a720d1b0972e66584191b38ca5a8e28e9988384690729c998b357c1f45ac45a3e2cd0f09c9062ec12a578d61dc5990f45c32c8fa5e9a85cd0705b2be25ca389aa1ea984f4bb12e97821ea38a3a7255c9f93d12eb595b47c29c2cc9715e8d85d90f28215e9c8579394b44d4969392cc97a2e28e282b68b6a3e1d29e94948cef)
(k 9 16 0x4cd6759ca39531d28f871a322da14e8ca46132b0834c991de46d5507499638c32c27e8ca468f88d9de4388f8a984788748ca316610e5d89799627a3988f887a7a8da1221e1a638c9992347c2ecef12922a52452d1f27a84ab2071a3e43c9988ea4641ca31192c42a68e9192cc2968f9152849112311f34c2ce9e923045a8e8f92f08b04895547d4b14725e8d9c68e95e25a0612646ca3a5282448b14220c5d821cbb17b2fc4f49491f52d5705daae3b8909292ae4b852c8712eb384b4c508498a8f8ef31c4f49f93941c2449e838c7b29432c871334fc1caab89756c55c639769785d8b691f31ca8821d3f4642b64bc43aa21ca8c8ee3bc55c55cbb57c1dead92129655caf89eaa683a460bf1c69c89ca661c6948628629062969ca5a1de122628e353420c9195f2c25d85892f4651744c1de0fa5d8979a650852821d5322605d1d52f28439451c5a90e408520bb1caad91a142588e32468a88b0d34fc6588f92926aa589a8839a69989a89a8368b54a5550d326a9ea361293bd1326425e9e85451f46c91851c1fcbb2852942423e0ef46d530358724691306b1a646d2f0ef1a65b40e61c91a919421ca12c1b42906d06b0e66987d284990469532462aa979424889e8a304c8552845296d4a4264af2a238a72166244848c107d2c5490af14b28c4cc4bc6b44c8d8a590708f48c54c978af2928d9a6095284285131465d88b88ba4659848ca332c5913f0554d44d52f14d4e429cb38aca5e3a89793f5442c529464f5)))
(br 67
(br 145
(k 8 17 0x256a792723e71877050a56232284469c65386ca260c115e394458fa3181d65091f29c458c51cc1de47ca723253c839131ec15e3e8a523e2844883e89394e75906072a822c4485472bc3d91e05c9c68f88f18a08a91a292729c64bca131c08f0fa588861ea0fa5790925a21e3188b24e464a709785ca2a7782988b2c43891947c1842bd152123948c81844353429d2d31444c41c77a9e47c1068f89118a9e91936412b0ea1948b29c07a458e508b474758a622a848fe5188a851913314146b78ee38c1ec8f34c0fe8f8a398a0e24c8e312a2921d64a88f91e484b10a31162d44ac8c8ea5249094e11f256ac96d13d22a49cb69d60b248909284cb0529061061068f8a31f42d4589960e20fa8c8ee11f364a704892a29c4b4a52126283f9193a4314468f51492c46991923cbb)
(k 9 19 0x2998a05ab0e898afa0e47c54c51a1e5d85d9162fc22628cc506b23e5bcb111b20e47cbb32c44c519b20d614c6583b90728c54c589272fc779d607324e44c58ca35cc0b15ec8e90723e7791d4e441c6329e5786394a28451a9611f31c5199605522a394911131272263191f11d1ac478912bc2144894a5f82d97671859cef0e349c57cb3a264545d9a60fe1f49696f08d8af09744c6b03589c9325897e69829a3e29c15f44c7723e29cbb058a2627a508a70bb14e398958bf47c42489946146699960f61ac5191b0488d6698cb14e1721392c43992227644c1ad1b2bc4ac8d891294658a72fc34cbb13b2262ec5b09cb5e0b646d771551468fa960733d43d8bb24e879c61c625626a3595e1cc38cc70bf25c38c4b4ef28c6584b82c87d23e5f86cabe8982350f2be5d9d697826a3bd1f28243c29d1b24e4aceb2a60af2ec8d045aa63bc8f8a62561de4ad5318c49c4199625632ca59271de43c0fa8f84592d41c49ca712d32ceb28c4ac8a8b1272159314234848b14ad0710754c9d88ca4e2728d88d9966989598712146c47cbb2765cc18a8d8ef045a369397e2962fc6b0a628c3d88317626a90a3e29e8385794f10628c8ca4ebd83ac4b48328c7a82d8a0906578418a32841c4bb0b69552bc9e9492325f8ba23e11d4654b1354ec2fc8fa4e29629c5da360b6838838a5a3e46c834e425647d4b14b49cb984888311a7585b11914e5f9962322364ec93a7241c4ed7b1966984c8a514227a29ea494e4bc49d630b914a1ec5d98e11649ca343ce351c38c5d8eb2262c62ed1f12923e1722ec529c61c6698718509a68a8588a115e75b2208a9094ac899a647c14a5d9151b241851cbf25617e9d9351a61625d9c60e638c44caf3ad7b0d917e4ac898698b10a9a26508419767189582855544d290c50eb4d51f4e443c758832d517))
(br 61
(br 145
(k 8 15 0x1222c490a4e122474b31723ac69847884a0e5d87794622e1de838bb0bb23c364b32bc2442644891e14223ca507f2e4758599961a63945c9460eb14728cef0911a64786c90622e5995e1b8ef1228e90914a2e4758d30b322c21a4a99620c2ccaf19c15e698394b32264bc4a88f2442542364795e212509761162b65994a0a5544578ef3ac254589961ca15b49c8c9b232e294c50b94cc65c898a547c284628b323e8a848976518ee1222e438c990c517220c779466387793712115921e58cb90aa17239a7a4345287489e9de47c869d61d620c1d6a3a2a93820d0d20e2ec9c877a7a9688f92d42438c4e4ef0ef47c57d211214dc8688f90d54443519474a7)
(k 9 19 0x119232b98699c62e69e87747c5f8939de146a783b8c743c46c6992e1deab9130bb07711e7190f0a32fc4ba0e0e547c17e6293d0b33bc7585f9c6ab87189091b2ec2e54922a2a687a6e16632c34d1f49c44c4b4a30eb54c2ec529ca17677a0e0952ec6598e2b84dd6f22a4f48395b266266395130aaa2646c778eb3642a64848d8ef4dc4d489a0e14a63976af832c4b9624f4908752723224e573232698d90a33ac4f4bb47c364908eb17e28c32d15072966122658b92c50f05f88f9463b8488ce23c779c623e2cc8c94f11f2bc53d3712e8d84cc630bb28c658e341d771330eb28c49ce31073143ac18e5f9c68f85ec7188f47cad88e996698699dea3823e2fcaf14a488991421623145086b226434970bf27649c5ec5f8adaa611f55cef44c3bc7721e5184b99629c10925450a3621224450a760774eca508f9225789ba265d83b8a11322522ec6394a08f932528314771f4489460991463f8c72e428423a778fa1425294e7181fc54c973bc54c4ba262265d8cb07718e0ee5d9c61334d47794b47ceb4bc46c435271072ec46d090af0fe1dc8c84889ca321dcb30c523eaa8bf12e1371b25d9168984d444d5547c17486857a72628899762264cc44cbb5bc2bc554bf51c14a898a10e64252917b0e68a9a617e1669d89dac60b34352703e9761761229c94a899c607792a28438c7f161234bb12e11a20caf3ad17))
(k 8 15 0x24e2e43951323c22c3bc8f2bc23c1374acef28d152324889517208f2bc9914a31ce313707728c3f88b36426e3b9072ec264478478518ea364af1643648c8b904b2644747a8a322c2c42c47521e4788316d2ec1461c68e8fa2c94e1221dc27a87883256538938a74cc29cbb08e94e162939c612a4742927a8e5256588ce23638c9588aa7614a28cbb4dcb308f14a0b92c47f12d08b474d912d29c9e9d228e0ea2a24a8a538c2545849b92b28c4acb314e6c8529768683140e64a8a51fc3143f922598554b318a2c51309512b2cc528339627188988b11e2262947a8912cc29459a4214a978948a51224244a48493944c44d2f2843d4398eb2c4bb03f96622c970b321244c38c731065f826e5d8731168989584a97623e9c966578294830c50912c48a96613344c8492e2422c48991612944cbb08a92e1dcaf34d17)))))))
(br 119
(br 132
(br 79
(k 7 13 0x14d5647512f544544e908f44c24a4892d1321665c98a2a631489ade1760ea5588311e2e5470c511e4981fd4712b25e2acbb29c11e1769594b4b41722ad2d3ac4ac75a3a23a8184ad372de2de3e855a8e929b21593ac3d51327652c728698eb2269286291330a968285254ad29039a6e4a44bc4bc952b25584c89782852f1cc478f20fe438a334c4c464ca9a9e52428d4720e4aceb14f2b654ca388f156142838559374ac4ad5940d15)
(br 167
(k 8 18 0x147028d032b646c5382e2ada365991311b2265da5e3d836431c315532ec4b48d96644c2cd0328e3da760bb1612367589e92d4a457c5fa069796f08141c8791318908aa5e4a4eb28e2b646d0316744c2ed6f20e2364a50f54c44c5bc9eaa64bc8e86c9022de2eea8a3625a94a764988d84993d12b4bc418a99461428d89493d44cbb08da7a454b30a725651c49496860a7a5d84b4a524a6c82fd2b454eb2dc35c454a392222a9c83e97622a31d752544c4d91532d61a24aa7a27a9485bd3d21c2ccbf13d3a51b13d4fc364364b34dc46d4b13d2521766c8b328e9d87592922a838599531069387483992a21c364a313118b54d150a310e41820cd922a22aadac69580ae3aa2a12e5388ab061b229d5102ca2a2842e4838fa122294d91fc20e8a9261754c53d40cab)
(br 156
(k 8 14 0x23e1a247c5d8c111f2453d2a20b31460f4991670934748b887244508308950d32645da5a628b90f228ca712613d47cd118a13d314989221a24aca1053868a3eba94d25a4a8488d1129285851d428e12697848a762dd1f17728e08d46c94aa62369794e0a12dc4889e92644cbb3d43d429c28cc5264949ca039ac654c418a312f2a628c7f2ac1fc54c1e47f28421cb1946698508d315f12f54cab2c68d87a88d8914f45f96627a2a68d83fa6e4ac2ce14e439634f49b9314bd030c72521428d8be8a12ac5d48d0bea3631c559221222acb911f256524993ad15)
(br 189
(k 8 13 0x22a2b25d85da2617675827a474c51d2b49272a25d8f69d82ec7b1d640c41a8e28c2a24f4a389e9ae3943ac254bb4743ad151ed2f1130d92a631ceb0eb454698578979466290e22a2565184184691527a398899465d8b32dc25435c870a320c4785c91508728415c831151f44ac72a5223c7f08188190e0a34acd34549d8d627a3a415c14d5325434c6b1060fe5188f2ec2064ad1524a27647821d1524a23c9108711e5289585d9030574ad3d254d92ac51c438d722e14a8793b07911f1d29d83ba5e5d828e8aa621069e85597347c879d60ab2769ea061631ae9e94d44c93)
(k 9 16 0x13b2b620c8189d9a618e11e558559ae1264b8770af1464383b89711e21d3b07715623d170d717617625d1309320c20c8713d0752547495626e698aea985d8ab1463a42ac6c9021264c87494a27a4549150446c5393b2563ac4aca30a32ec0ae4986b90e1763e83e92e1fcab4bc12f4f493054c934f529052a5ea089493d1ec46c5d8a145c0f65d89e9269d85d84a9b21a21f4611d230447c929152844f460a8255814e3e8b71462ac4f43e95e06b8b29e91d0fa4683e8a093d1642ad1d294d91250a54a48a8878baa3e9e9a218e22e478b71566086292906b9269e9320f611535d6123a18ab692d2e43164434c4f48791f0ea14e31cbb06c9766282cd3d2447b10f23627a698af8a9a1e7588da061761426ba264986c869852a368e8a711b294a4a3a29c33926093474438ea1261ac8dac613d0ee498d326e5d846cb314e3ac29c9335c3ac69a56978d39530c70749ae61d53046a7aaba5627a4ad0313b2524553f035c50ade3a55315347d1b02545754d3706452b62c9893d1ae12a8dabe27a059244244bb1722851511547c13d5d49524a56c1645da2a6c85987f1262ec4f49292d29ca50b6a5694a5e55828449a7628c176a9a5611f0812ec53a56558b315127a4fc9d86c896a5297895a2a7585388a9b23144985097627a87a365b8d2854d2b0b344c2aceb4b44b44b44f4bb2566c89ea52528a682ac2ad2b3653d5d447c958b19767a8488d311b2ec2eceb0a9a7a27a979494ad1545c73)))))
(br 122
(br 138
(k 9 19 0x9207f564592922c4545290a123e5c87284a49b8fa9589c94247c4785194230448a721465c89c92629c244b10a71aea4851a525583f83f92641a4613e1fc4bc5785c9469585c87f07f28c5095611a25e438d61421ac47cab24cd3027d23126ad81f4c11225596615322e2ad2b0b112245d3d2ec54c525170910931fd2316e12212430429cd11229c9690a14a45884e47f0b1244b92ac25c5dc2d56724c4bc9e9565a4d30b713d45cbb46c31c948ac90612725ea894613e45cb3094aa21668b90715149d531591532e4245391322a62e4795d454451c8108128c2a2948e624e51c8b97225e4c49397554c272a891f24e55ab614616e2ec2e55154d2b0730b090216e5caea0fe94850956918948b913948c9595e053d672553914f2fca489896214f5d52f0b71534bd510b9246246a4a7a8d9d625210f24647d590a9aaa978a7aea9c8a792f4c44bc46a6e10e0eb48c932364ac9b83f8959469791712b15e5b89585652b2923c93e4c84bd4f1592649b851a924084989f2462ac9793924414e2bd2322e2725b9490912925598209c90e4c80d69e8da4684f8389560d65f8579464884f8af14e28c792e4e3)
(k 9 17 0x8d92623210e979c62ec28c43c9352446453cb90e65585d8eb12638c9f021ca748c284106919327184ac9b89ba5e43c56d232767193e2b603fa52ac9425d838d1d25e35c46d0f2762a646c2b8a8aea10e89857d294bca11533440da9491f31c9309192624616b56ca8a5e25e48c6341c5512acb938c1ac318d351c26e97871a4657c146439729e84c53d2be27cbb2453909e8f228423649846c93156245391395641429caa24651f054d134e44e53d2ec4f446c24cbb095a3255847a26a881e5515644c9625a838c8caa209938c58814294894b1a54d3921e4984e52b24e4f9171e569153021c5b9c62ad394f44f96912f0a715612271a7a27c244756342548997617644c8d848a7a47c9785592f1fc057244ab14e15e4a8165392dc4e43c94271aa2048a462cce312e1ac5d89f1190fa559626081294ecad85ba364c89c9424995111b29c559470610979462b69ca5252caf12b2363f8911236349908da52408a08ea14f49d510ab1221e44c9822b227230942718899592ec28e3c8898a32641e4bb0e35a42cc8fa362ac38ca8ab20991fcb49571464fd292c4e5))
(br 131
(k 9 18 0x8194b22a4a4206a39c62ec28e8a810e4e41ed4f51d031390754b456c6ca9e919460914ac29d2d2ac0f66c9350ab4b4a58aca2a28eb19c65c85d81e52d1761b221c365370b62969195e15e489c60e340c4d5390e94b4ab0d90509c6969729d81569d82144892d2ac8707295625a2ad5b296919c627c0d909f4b55b48c559462b28a8aca561565d84a4c50a338c8a9a69384ac4ad152ac4989c93d25a3652327629e4e5672aa4354724624c51cb11474ac24cc50931569e8a39b227a9da061a65d89d8969b225a9390f0871462c4e507b2a62ac2ad3b15948d39055a729e843927454e347417e9d98f0ae12643857976126b595f09c9262ae5d94b45c0948635bca34e425251a5a0632bce313b13b4e4b192691871851a52252498bb27d130e30a720c43ca322a4a420d6b086a3a2d64ec9fa5223a969261474b44b50f29649c4b5390b94547b1392762ec51c9357c51c4985389322a25c63852c8728c7909308751caf11d4fc60aa60c125a44d2915b4ec4a4a9a8e2aa2a6b3a2a28e36451d2943443c9691514752ce327c13e51c9590624c4a42eca116c44caf12e52d1712715e21424e8a8af2442052d07f2849f83e96a0ea4f45898225a4a4e92aceb)
(br 129
(br 138
(k 8 15 0xf21464c89197551d5b16b4bc8d8969514ac4acab04388d2ac1464f85587921d2f4e4b916712f17d4f4a088daaa584b92d24887189f8a7a5a0ab2d69e89f2c25552f12313e316559554acb95640c621cab062d2b2ad5909c96a5a4af58c4fc2451b1371462fd2f09fab217d2445f56b4e4979561372449593e09f0d35ad2f09f2725ac1ad472ac1eca389f54cb94c426259c7b08727e2c6598af2625583daaa2aa27a21d2f2a257d1b05c91b1569e9470b348d610531c620c6c8b30e315521c8d8af1ec364ab1590aaa5eb4898a724889791b0164795aca31912621223e8e32ac55c5589f2ccb953c5645585597248c21cc70c396b156979c61c64fa568e86c947053cb348cb112324c2e49f35c2b25c82e56117e21d2f01eca72e52309ea462465c92f54c7185c8439426386c843a722e4919472aceb)
(k 9 19 0x13103aa5a4e4a8a9e4649585aac221a0f25452d10a5c821e35d531554bc8ca5a16a1721552e46ba463ca7217210a20d5316a2944692f3a414a3c8a990a4c8758ab3053d13127a27a27a46c4f4ab13d2621f57523a5a89514f4d5392d226e2ea9e982262728494911721229c89a8911e4464c1544b10518c748c9c8a8a5e28e1469784cad2488ad9233942443944293d26421a578b11429c8474854b44b4e924c1370a32e44e50d544a388f24428e56d371227285c8854b49f3142763aca71724349b92b09f20c24cc713b1d61068e84790e55852c7929e3ac4394614e14e2949311d28c4f88e91b24653d1b25e25eb0aaa46444d0d13b4dc1d64fa562563ad256944ac4f89598a474434931372958d14132a494ab04b95651c2e47589729c6b84b8b927c4bc9593b19c434930b90d72b2918919d61552e52f12f474898fe2aa14e35d2323625e8993711d4ec4bd2b1cc4ac434559d644cc109f25e5c44dcd712351c27d2b125474795d41ec598a30a32e44f8ab0a7a3a494a522609f55446d1d4ec855440f66b89b953554758a992629a4384dd234342d424d7510e1ed3556c2465985ca5e28e4188d90e0b948c35c873ac11d46ca71ae15cb08294a731c4ec8f24c10648841a621222e45983590e8e84893923a759569e9b215353c53c8d9265dc4b46384748708725a9e8698f61224e4ab59c52c2fd515dc232498558f6ab8558af4dd3b1672ae4dc2e421ca52fc55cb30a514224cc712b17223a2d94e17e758364b90fe55c438c71460b6538eb1ec10e4892d12d47472872a7255a5e25a2ee9d84ed37137564898a70eb0ab29c2e5374bd5115b2a64bd5727c1066386385097243821e499d61d64ec870a79b2528879392e4a712b2724bc499460eb21caf0978af59c214a704294e988a112d23c869561462bc364a51d62e41315d4a892f4d45455510f474728f21ca554a59224b49f51ce3))
(br 135
(k 9 18 0x27a9d81229e9262a25885b94e2762ce6ba5213d4ed1f46c1ec918f624c589ae27c939370a69492b24e52354c1cd3b56c53c1ec52a36a589d8b701ec8529c58a4627cb90a5039a3a49820ca52dc3a4236749262ccac8538b34f44747307912a16654d590b53a4a54ecbb0d703993e52a56056c5ba2a27c29e8a92d21cb913129429c968b1149454a5a4e4752328c07f28c49c9f4542944892627a28c294bf13e62852854479244bb11b13123a3e89390e1422444a49335c28c48972589a60a515b1ed1716f272294a58a748c244a58aa9621cc5193e2721471ec9f04b55927c564bf45c56c2a6ac94b27d4f0588f627c4c4bf29622a1e496ab2919722b22723d8a781ed475ec8725652c14e4c4a78f61515554b48d2704dcbd94f24e29e4f53925aa98f62a628eac8a4a9e5ad231372ed1d38c4ac1e53515b26aa38a386ca9e9682a2364794f427a3ca2a56c5a44ad5161c5445b4ac8a54f456ca113212b54453caaab64f4d94b473039aa61391e5231231222464faa20a72152d0a70fe5983d87f07727ca32e42d44f4244409492b28a8aa2465445a452492aa2a989e9351721724949a931455991e56f0a9aaa0ced28565511471495649892b1e51508a8f29c85f841a7a15b53ca34b40a713e749554b44f4d9296262b490a948285291062a65d84f9666086c9312922461b25b97e126b384981ccb70a98e6918830d92464994e9e91f1230b524cb146c4549695127a30412627d870915442cea984f90e968c151c1b2304a71221322aa539312fc2953d04f906a584a96213129c9348c1671e49693e13e5893d09f2cd1738ceb)
(k 9 17 0x628bb1c61e448c9949c48d3f0a9a928d84f8a317e5c893a321720a115938d5563438d290c697556c628508e307745c8ca3e12a315470ab23626a9391313ea892211d2541668d98a4ca7202ad2726e4fc49aa215b4bcc5055aa28d922b4848c899d60b928c25225226547544a98f29195b13e7591b29c294e3031c74a2628e284eb1e43a43a5131842263c8a5204bb0b93152d055a722322851f09111f1e55109392d1d65d9d21231849911f29c45c4b523176a396a0ab14e9489491338c1ec2ace316d29d51053d2944cbb3042ac4f9550f6156968578b952c9f8a98730d70fa244b30ab2e42dc5596f53c2453123a8d89186b8a8a3655893a96246579061474fca888e8ab46c9309126210624449c9b89327caf23a51849853d2f254bb024e518974bc7b08314625cb70b72ec4e4a5a2e11725e9c89caa225e4e55b0b70d69f856cb718e8d9268988d88b91b24425e28c254ab2452711b1223992d0930731265ba262461569391b2bce316b15b2a651c5f85f95693845d534b43a45585b97e8d8aa88ba8ea585ba7e05735c54c4c96e16e3d96b12e26a8ba260f612a558a312e8f89394b12924ab094d04aaee28e49c9f11a54d551474fc5551d0a5a8e4b452d6f4c5233acd9))))))
(br 122
(br 88
(k 9 18 0x2560ea23c40838c4793e2a97209a1d42a90e0b92041dc550faa489f9260cb16695832d1b5245c83f86b9351474f48e8aa0afa7a948478b3a3a0feb68d752417e1c68bada93b1a0d74a427ca4947544c0aaa30e2561d4878bb2342263f871545594841268d821caf88e926258a893e26e2e471a4e90aea3c8c681f4ba87217413e35c8eaea13e49ca88468e65558d4847907a125690c686b21c4b8931ae1f40fe4d4931c4a884383a9462ec35c93285290d75d425c4a89311a1f42ec1f493055234ba9271e5494844c8c22da2264fd8504a891093aa22a8a88558923fa9256443c9f91b03fad28fa320ca4cb4a11b46446454446d1913e48c795244643e932c683c854c18c439c63c8ab49d753042ec4c94915626e46c4c8bb156938aaa5246413e87811e5d93e8991b19613e18c389d61191423c92623655aa25a82a6439761764f86307f1668d83c89483ca365d89924c58c8394603f86b1e457a5211a5c83fa3675811aa48920fe244b92ac1fc6444c5692b25d8839462e4154ab1c42522cc91aaa2ac0aa5caea4c42cc758870b348c124479760fe51824956a485988713711e4f8ab5a5270930b909f4ac4ad291262aceb0758f28f8524ab12924c5ca36a8a2a1661765a4598498bb46c4d4939c617649c28c8726a948f210255808f1fc438b357c795645a4598a311e1463883cab20c60f228c87524564a112438c5184896622e9387f264e5)
(br 113
(k 9 16 0x920ae2dc498a89061a622c6d0d34bc4fa5203faaa9a843a4e09f24cd30551290ea69ab20a31543f89a92927c51ca99a649c9189787f21d391e413e2a64bd511e454c4dcd34e4468a8a5209225645c919374a4b712f24693a2a1a612f04f8f23a9a62dd591154e430844d59544e50a713d2dc518af11b25643c48d2712b4bcd311d2ea2928a88aaa649c36897a6a4644acb74e46341f446c872b244c45c9f07d4bd2912709f10e698af4542dc9489f226519ca4c84bca314222c43c4ac87aa248c9f04183c9424f88b8a122c1e48708b93e13e3c8af12928445cab2342ac948752a240a420ab23416e419460d62645388715e16e21ca3099146698da14e3c89b92327c27c87847c871e421ca107920551454b90a9a722945d8b322a29208d2bd512bc978a1272958a8a762722a2878a89d6a988d9ca11f4e450a4629225ea892345487059a9226451d1922a25e2928ca724989c9150b597254cb491947c5244bd3922a91956089a5634a87aa21d4276899ca21e8a93e0ab172938c6a328b9221392dc02c86d2dc291531a64c96d4e53d26a49c8c81563ea721244e47913913963519139484272438438a152c908955a475028e4bc18d4b21c9511e5784bd1929c1743c9422362bc0ee879662925384e5132dc5251924c24440949091464ab54410e6983f9561563185048749c264b7454c1)
(br 93
(k 9 15 0x8986d0398da908368c215645c4f53f0a34544255115448445d1339423c8b84981ae909372dd1b094a665651715c91aee2421fc4848d23c6391711744ca38879ae34c9308f08f1dd230d722612114c6b8849151dc8d0185092729090614e11a15c831265182a8455094dc4e51b254b70a3151266ac80a46d48446d39075394ab54c5441e5151152a24a8909174a448d070478f2151155091372469ca264f85581cd2315627d3904faa224d192d211b22649c47cd354ca089e8552344dc9f42423c47c9ca264f48c84f937156a8946055a1245d3d151146a4a2a4882445d0ea11724ea991b26e3c88702b8849411553d2a215f4f45ba2a4a8438a12ac2841428d8f226e1cc9510722e21c4f91e1091f43a956908ab8849270874e55316e13e2a65085449f1ac27c8f4dc2dd1b44cc103cb1a11e0f29e844c794dc0f29ea362ad3902346d4f41b4308aa9391f44e4a16352108d0fa1b41f44913e9489e8558aa23c1cc4a49e8aa0e65b82a873234a113d11e2849891f29a4a854d1311a252518fa8488983ca7a0fe09f1fca11a61c52911349cb504f8f21f41374f4beabe27a5b92a4a40f23f8af0558fa27c509a62dd21454d1)
(br 83
(k 8 13 0x54c91942163041a12a99234ad1f0b522a544728c14cc30493aa6256688ae4640da5084f4a118e848492341b44247f24254cb90b94751b02dd292668f84548148c23224c6311a11a1fc8e95611a2b85c8909821fc19c49a5e1824a96e8d89f2cc2b64ed151092728389193b10e8f8525234cca3043a4e0fe9783ea6a25e8c84793e11b1fc8c93225e4cc8e88d2524081fd8d27a4a41548d08745415535344cb15107912314643a4e13e5c848d1d15610e1822852112a4f8fe05505531c2494210e18e508c2212408439321263c84f97246890851a2a16628c9187313e508a996a2a646cc12dceb)
(br 73
(k 9 17 0x23414211d1d54f2624f55f1e44f446d5f4e424472a922364c8838b39562928d9a61321d4684e527a9a88d98d4641d644ca110734c1b49e8d7284b71021e44c83f93d08d41c8985f96eaf8a99a684850935212b48598a32267284f8b70a134c8c96a0aa9063084e513079226aa88f04fa6a34d071071d66b94290a522722523c9192122261492449c9194cc1fd0946c54c69919156608a48971ae51c949d60b31aea9a1ea888b87595126a4644d4909a6232919562421a66084f48b1564ec89a121092ad69132a984845ba262d29a91931c2342845452f0e523425e9e9a225e48a7228ea98a98a113d113284b70484a12356d0772a669a122a62729e9324651b020d092a235d5311b4e41b4688552340d75a422650aaaa988d48444ca59ca121554a88e52324f52f4a51f03f89ea668b90f0eb4ec1394bca49662fd1b0659222847590f544146468ab48c53c6b91b03fa36598509d65b82d4bf15325e8f82d51b4ec46c6ba660bf54d0f11f48c2ad0734d15)
(k 9 17 0x52c2844a8a304694b1ac4bd2b14617ea99a61469184590916346d132dc424eb0a321c15351c54c83122505091474e46089ca4212221c244bf4bc4bcb50488b9134688b5474ab0b702ba3617215d2b11b18c2668b93e59849cbf12747c2369396615f1cc57c831462be45cb324e958ba8509ca47c608a792f46d3314911b4ad512ac2468d9961729995320e4f9230a135c518bf1172cc4ac43aa223e11a5f95613e25427ca310e146508b31472ad270a11462544ac992dceb0438bf2dc2e4a311e25c15c4694211b14221d472a648cab0958d632c58cab12b21d2f13e6984784a88d88f1ae41d5f04aa4646891a4e2e24e4b49590a31722448d24e9588d88daa6a895617225646c27d2745c3045c9512ac236938c6252344608b92dcb30558fe1c43c88112210e2ac2fd535442ad2705993e2ac27d512e41725996e758544911460fe609960ab21c1ac4389707f2aca10a123c25caf13720e1728f94627cd31d515))))))
(br 129
(br 117
(k 9 14 0x5ca2a21c1e425e3583c8aa48821d2f19c2554738c454d71152c40aeaa8d710e4749e92504fa1a21c9e87508b495753644e49591d5d45d53912b424a5a7a25645d5b10d0cb4f44552b51c272ba90d4cc4544ad75156588b389310e2664acd705995654c6ba7a12a588339c626643ca70a7256a389593d1c654c53c9c95651d155447f13905ca0e2fc18e4fa568a827c831ae2fc554b911d2acd911307b2e45596212125e2c28e84aa56ba82a86c9721c6c585cac2aa871a4a0a71c69588112f2469e871aa625e51cab45429c7184b89f1566ca1aa88364e320e16236471a9a09989f3644cd475d4a08305754ac91a1a13e2764ac5c9c61b25385ca72aa84a8d90a71b254c1d4b90e931c71aea9eada4684887f07f41c4c86b91310d41c35ce924c2625c85ca2622a958e91565880f68a8ab2e4498b51829e8a89552c48992b166434aaa722aa969691393044744ad151824c9c605549f38c4b91365c27d4f07190d27c4996611728e20d732ac12b27c89a1a1165c88b9666b821cab2fcd912b13d0a98f2988811474acd91531067484189d8f62acb915509f1e4434959b21ae8a91a09f1b2455471072ac7f29d35)
(br 113
(k 9 16 0x9b93212f544d912b4e41229c8aa98a4d48c84185f8a309127cc52326ca6227a4e4968e51b21a61b222c698c389f4543c8e52448ca62ac84bcd909f0989b2265350fe1b26294a2ad4f0e50a3a56a88d921c28e1229b9075a45444d4628629229ca9e0b14e5310a88c5164248488f2304394b15644ec545371a64c84dd3b09f09ca6aa39628c95e15326a06c91a4c4a72ce9d84898e27662a9e0931562bc6713e2a20d69e92b09eaa2b390e0fa21c6c88d15e13d544550870fa3f94e97827a16c9308d21d3b1192ad070464c5139236418952bc2bca301c4911b26293e1224e46c956296538a78958959222c5071b2a588327c4344f94e0ce29c7b058982558fa1394f44f4a710d5446994a0b212a395191851ca4693515155427a839a643a8e8e859c06caa2c3a76a7953151232ab90e051a9e9d8488874bcc7043a762bd0726e09123c6389c84894a5f8529268b8588698b11229c8394c52645cc9baa24fa2611621c2fc488a71662bc51a760bf1a61225790e29c5184ec8725639a5e29e45ca892d1352ea4c462a72a381e4a70fe0fe8b88313b0674bcd310e10aa388b18e14721c5ad2f28c7b08ea5a20e9088e9b20671166c92d12f45453d3b4ac2948aa7226a25a42a8e12f4548e925244ab08d0aaa96629250a3a6a4943a8f218a5b4555172a25652112b25e1ac5553b12f4c44c49dab28a85448d08b0d66283c94a0aa9a925052aa249419d350673157508d26a8a9b20831e48a8a386322d2d27cb9)
(k 8 16 0x29c4649c95914211a4d4245194cc75052ca74644c90963412f4dc51d192122ac424a129d5109913951c488a8ab21ae245332621ae3c9622562442c44ac9935c98895840922ac84891b4644dc4ed5b28e2650908f1225798a16213735d3909da6a27c47922262ac82c95e20e4ac9909f2360fe5584c91e2043c84eca7a5e23c34c870baa723c94284a2a1ca29c958b909d953544d70d71fc54423426ea8a6a4c48391929d47053aa215529ca68fec68484484d729c29cb52129e827caf08739444d510b535c5c96213e13e9684fa4214627c544af2668988984f8c74b47307d03e93e9688d10a544b914a16d2e44bc4ca7a8498a18a246ac93e4bd5149448c97aaa0410ab1c48514753d3d13d11a9d89589594f27d352e433216652a6a5b48c87d4c427c4190e28e0fe4949f25628e14a95a7a84841a2606322c5a89a93d16751c7f01f49f1c43f94724621a49aa210e27c49a322aa2142e535234d7364e9)))
(k 9 18 0x4ac72854c93276948499b22ce1269da66072a3a44c49c6294a0a511d315212e4a304a45c98a4aca34b523090a463949995613351c1268e8559ae2bc5285296a3653b12913e4cd131331ca14a27a458939ca315211274b5232ec28e1135449514a2a244d252ec2dc7285b893a9a5b4610ba96e1fc72aa28f82ed2b1969e84ad5907f4f42563faa2246a68294b712347c54d1349453492a4e12349c9692a234d91170494969729188d12a2464c93d28c8d83e97632c4b45ca2614621c5788d11b1f4613150909f063a3e13d29c9502ca7a2da3a9b224692aea2461469c897a4a54c46d3d0d745c8fa2a13d4aca38a98919134944952b1535348eb4a27a123494a4a8e2568faea12b51ca9a2a0a754c4546ba4614a7488aa6214a89abe27a0874f41d51f07914ea883a9b2ba9295b47f015148d472623a8959254f44f4a529c4bc96853925294504a8828e5ca5692852ac224aa7aea0fa988a8a260b32953d3641f4928929425d89e831d3d2ec951171ae2fc9281fc4bc972cc4384b9462fd2b0a98a74ac5f8d748d152dc4a4424950da10d1729c89113323a4e44cc45d394349e9b223e8489c8e35557505389f5d4cc88b1824284f55322e9085048684fa524e44357323aa394b2a60a5a4241a2e4ac3044a4d91554e48a9170adaea554a99172961069fa4215328d2b2344f494a26af838cb10b14a41725882da748f20f2aaa529684e4588f2ba894875162b482ace90e90da1e452a524e41e41f5292c407d1e49f0d72acb94842d22c43e8f22724c896a524f4c109991f4e4911750e20e223a244b14e4b505cae6524b08588a32e4a988118e1723c8559c6ba863a5a1391c65c95eb38488419726b83f8504b95d41e56947d154d41415cd152521295ac57c4fab65591326638c3642546086321c09138d392ac4f84f85f95699a7605d4ab2aa9c9c64cc5d5150a727c28cd954d2741ceb)))))
(br 88
(br 120
(br 114
(k 9 19 0x7493b0552da26649491039122aca260953a4af31428460a722ec1d4468234af5241d4718a980b6898ac8aa102b693e8b8b726cc50b33d48e8a51240930af27ce30358911265785b2a64cc94896abe4dc9f1264da2662838cc52dc26644c9f12e48c5b966102558bb1a414a3b8b698a0a14e4a88e91464a5130b708f96e3f9132cc9591b05190e07f3a453c7496e4a81dce924c0ee8e845c775b48d13923c2463b83b9421fc4788707720e498d211b2545b48d52423d292ec2dc4f88b88ba6e8d92b26c092468ef08d23cab35c21c47c8b95921e49c3143189b4ac5653313546c1fc4d9352b25d8ac893156598244e30c62cc9984a8f62364cc932be1261ec9aa76a48d20c5565130899360998e345c7523c4983490e13638c8b0e31942264ac9b12b2ac26cbb0f538c811491664949d4a42ec23e5d91d24c2dcb311d2364ecab3a423a29407f295551135b43a9790e3226b2855a3a4a89223a11b5948e88fada4a83f94a348b6a929c97e13608f26c5e51b24603292a5788f0da25c23ca738c49c7a89b2acc104689b0da1a4c12cc4893215923432847d1d0438655b44591d0ea1424d8920b32343a83a93652a720a44889b84886b15e18a6ba9247c0ab1b4d708749c49c9f0a4a76c49424742cc6295b2ca8982d84d8da2263f92523ec889a84d55328e4fc4d52135c4acc8a9a13f2666b84f9429284f9912ca89845c97a26ac824cd71362cd1d13b1220dab289f5256904589b14ac8844c9b0528fe3d83f90e24c4ec9391650845a929c8d220e23641c87107534ac89188749c46c6b86ba0e2446309b24e8b8ad91f2a24cc3152f44c244ab0a10af0ee628b317b2fd3b3a41669d84e8d72fc295632b213a9389393609713e62852d170f64d84d96689a5216616e3b89b264d3)
(br 139
(br 107
(k 8 14 0xe62924dc6326c3064d8772a61ea26d4918c3d48c9562dd332ec1192ed334ec2ac136c892f1911912aca98e632226d332ed2b056c8d16e4ac8c976918246a488393b1293d477ab65541f5192ec4d92614d314968c117e14d25a5555f1392dc7791912a5da2615624c2347a935081464bb0910953043f93e1261769990f26c26c8c96e7589a8b70bb5943149293613f2aa508a49268a8aa9632a68f8a6894a6a0fa31448a920495255509b1227489994d4648107b1151dc4389b1152ac499de2560da0f63f98a1025249b0652442924d86d0e65087d27cd30b191f5242568f8a5554634f51294944841944a84da4a36ab60f56354d11f2421fd750d94b40c2ac634ab4a926049f9414d429489949534232c69ea998ad84aaaa16b4acba848ac62828d8b6a661a64f81dd631ea91a9208d2ed3b09d8b1a560ba5f8b5aeaa4a6a2be5553f454b3)
(k 9 17 0x48427d3508b22c918969360ce5a87f44c9d84d89f09f05b19c3d89aa724896613e44c9709d84594a38c9f08ca264890f24cc506289544c44c9b2bc5643ac8f0d64ec3b91f13512a294b32265d88f86b08d2e459956052966089a6e4f845a7243c8d9366284e9c62ecb71491252569386544789b2aaa49d612965513096915644156938959662ec554eb525590ba8396540e44cab28c823c3e8751a48c8a68c6ab209da2a4ccb3524aa9022aa9a85991925446469535264f530424412209152495916274e326693848a362661224ac2453938c4987796643d3b05ca6a1fc8c88c95e26cbb04e84ea1e0ea46c9706322ce31560e65988c8e32a60ee25533099a928d9762364cc598a49c6489ea2b2172aa89292d08ca5ab69552ec5553944cbf07d09f1943b8484b938c95895a7226a8c848848a721c65d92b13ea48454aa83ba660da4cc7f1221760eaaaa425cab224a55438c22cbf51c4f8a3a5648413e489194cd270aaaca0fa4cd2d14d18a25ab29552044dc27c5d8914cc4cc8fa7e1322953961425a172aa8ea27d2144cd3))
(br 119
(k 9 16 0x26c166a893e8996e9493e47c478a712723e4e427d3b2cca39d609554c5991306b2dcbb03186b4ac7595607a9324a4ac8ea0f62acbb13512a9c84b8ab4ac879c60812923e87713e2544783e9d60fa4e4b348c1b4578ada4e057a764f8b714f24e519c615e8d84b8af06b27c2d83a89128d1309f09f48c0ea2443090e518b72764584e44fa7648c5b9662762765788992243c44d1b24cc5041cbb4ec4ac4ed530a33ac1ac43cbb38c9f038d371f44d44f9722552f07d20e26c479260752e4ab0a548c2ec9185c93e5983a84846b26a5c86511d2263b8a71665b9b207548c182545231ec3053b01fd230da5ca5616e4ed1b0b71230fe25c898899233047b023caf2e4a30b72cceb0c52aa18a518eb16649846d0f24e4ac3052f1264d83694903d9222363688711b25c51a6a06d525232ac57c5581ed730934bc4788f9569d85585b8ab27aa9a364dc1669d89d926878468a34ac24c57c5b8662aa2d89c8f6899766b88988996e1534bc4bc55497aa651c9d9d63d88b10f0f60d64587d0fe244b303f8c62ccab09e9132728e90f24c07d20e4987b4ec59825449aae8991b2ec0fa55a5612153c8786b2962dc07b236aa92a4d44d42553921c21d2107b5253b0911392ec4ea5e23643c930a710e1162742549149cab38cbf0ab23a44c9d84f47b0559ae9a855a7622a49827455ad224c5a51514618b2221c12b28e8a8af24a5581b52b0f6484d712f256439131371ae1dc4b8874ec47c8a926bd83a82448727610ea698a087122ba8a30550fe1d4ab1269aa721514740d24a5214ec102a8a26276a581f4d72264bc8ea7216610e14c534650ee6295149c1dc5b493a564751527c49435c14e9e90e27c52525126628598b929435c9e9631494ac4ad594542e42e46d0a52051d48cd3)
(br 89
(k 9 18 0xbb09b2fc44cd723e31443c21e9a89e9224749c8d71021aea4a3e44cd305d8d734c4aa423d843d350ca2ee7a855d35091065264d71ec35d6709523e9f92b46449c1dcd312a0f6608499ae25c8d02728d91324e3d90f2444b92b3153b06713a4a49d8bb0673142a64d98227625c4c84c8810992549faa20ac9190fc4c86312b1ad5f069a769f89d92e9984092d0da25c34d214a51311903047f0d718c4babe26d2b05da564eca98c143c0fa1fccb129305273ac9f1190b59222e4a988e8d34542452502f9224948a9ae0fe2446b9ea2551f12723a3ac4ac4f4afa3a8a84b87b03ead68a9ae23a4ac276489ae7a8244bf2551b2ac19c254d709b9214742546b86b8d92529089992927d1357c12a8e8d7035a7e4fa7603ba264ec8d8339169fa4e0950ce35d3b47c4f475a1e24a3ac9e9372b62720d734d7b2b627699a3e23e1ae21e9d8e68da6a12944c44c4f92709547d1d11f12c44d390d311f46c2fc9ea266b8a783058527a9988d93b2fc2955913d13d252a79d687aa65b81158508115334ca509145446c408da1224fcc50ac902464f515f22629e9d85b9322ac950409a6464468318da0fe4a81b4a72ac62a5615621e0fe27cc11767a8c50c52e4614b693d29a236ba86988d494d752444c6284aa7a45435cf548523)
(br 144
(k 8 14 0x1350d728449c7a826c938d31a4629ae43d4911b32c5b8c52843d5790b52f22a88d88d9eaa486b8a4a9a454d30c54b52911d2ea5b41fc5aa3616e969b21ae5645a46313623612432d270692ec87a920fe26a348aa9764753907531427a554555791366b83f8ea2aa4549a9764b4d92545c85f848ccb18a878469131362dc529760aa8e84a85da6a5546291d4e42549a89b11a6c85d82909caf25f85d8d23647506989d97651c7b0750da1763490e0ea44c9183aa1e47c1ac8d0d25b829c751ea5597245853c878968e348cc51561c65b8948a695514d4e45543ea520654a52d3151303e9d64dc9990724638cd915f26a2dcbb0409160fa578a31751fc3684d4691131fc3e9426584a4534aa9252851334c9f)
(br 149
(k 9 16 0x1251d229c2eca51ea06338c6984091f1d228453c8998a918918da0d348c5648998a2fd5311911a31469a7627606351ccb2be196518d307354d3521c28e0fa5382e53b24e2f829d2741d3507d49418cf51425588c8e90a735c18d49232232978c538c54c732c644cb588e9191152ec176a391a315230c50732fd9511b13d3ac8992306324665875a8eaf85d8d717e38c93838d350c665847ccb1672fd190369962925d91a19662a764389387d26a18c4682666b81cc6710e38d1f20e9a9192ec46c9b06323a35c4cc9b2fcab25443c30426c39aa60953042be609ae285330c148c2e6359767583f86b8fa1dca3026c6b1aea884a97603587759cc114299a260fe2ecab13538c1560fe97aa21233ad4710f4ec284b18a494b2724cc878ab1fd5f089ad618c9d94749c3a44aa3216f44c2ad3325e4d99626e0ea5185b21e146918898d71460b6578af93b244cb11303694251ce30871f4539160968da2324aa2643c9b3140368c557cb5b0a12d3148112f5551334c9f)
(k 8 17 0x2a64cc23a8ca4631424665a4e2ac20e7597634c3142049b23209989357cc512332d65040a765bcd309b2325d84743e92a22c4b84a8aa2744ec4746520469aa20c51a69d89d8ea2be25d5313b2655b44c53c32c93857ccb3d49d8bb0a71c675a1e1720ca758c106b9561374eca314224c7180fa329d62854b32c5da0e1b207306b8c655a3647c8c91f24e41cab0ee2fc3fa6627c35c4fa1e1ea47c6b9266585590f14f47c7a824d1f0b74cc21ccb0e935c9b8998e925a0d24991941d3b06ba663d41ae3989341d5b137156b189d83d88716e26655a3ea982fc690693d46c8e92320e69ba365d88388d89ca3e57821d5514a9388f9394744f85551d13e8784e9ea7182fd3b23e2767181ccbf1961822925f8aa91f32c47d1911a718d721c47d33065a8e18c4651d21e35c41c319761961fc9924c13332d070693d48c93e27a5b88f88f97e1768c88d2aceb25535)))))))
(br 122
(br 91
(k 8 14 0x11716627d69071ad290846cbf2b2728b512b4546b84d4275592cccd16913a2547297616a10f2363999a2366084d9ca1362d28da6e095304939c61662fc9d2641542a2408918ea13e359470b343c2cd1f334b90a88d722e2ecb5038c652548d89d0951f43ac5991b1c64748109d4d4c1135335190bb0aa9020ea1466ba421a25d8c21ae2be8d83fa4672848d15121204a88519ca2644f96a0ea1fc5a88d8e33944597e0eb51c2cce52742428984da362422569a84848135ceb07f1ca1f4a892108d4d435c4f951204b333529)
(br 85
(br 141
(k 7 15 0x870651cc3f816a6ba2a4ac2cc6720422ea48e508b1493947f1ca18c35d1707f2cd4949c5b5210b32d22ca22cb497529a93a62262484a691f3bc4853d07281f47f0c660ad29a8d2166292688598d149c778950c14d4116608478fe3346b82e86b524e50c119a2d53d264454688488489214accd2e43345b457ccd26a9995115f3944d5691231961547f16d26a908408a69a25aa520912cc778778a4966608b50b33344ac9509d4d519)
(k 9 18 0x9b166759630c138d170334eb48507035d211a23bceb47c1c68b9ca1a22b25241f51d27a4a46ba42464b1a461422cc77846a3e1f45a85987d3052b13523a0e31ca8b8839531ae38c59a5612b4a4a38bb16a8f8afa4690aae29e26aad92b23e4a4d135c6325623ccd12b304690d7264202a49292cc334b90d147d53059a3eb182028f99a35ca31012a22a68f9294ec2d2a99172424ac75976256658a083057511d48451ce55241aeba8e559439490a52918274c10c109125619ca8902a481ad493342fc5d48b94930466895464304729321225c8909014a43946097671a4e24e45c137524afa2e29c6b847c5305b17c18c45cd126c5d8778a71723faa606b1a229c6b89557c254524d126c2555123e3985c8388a10fa68946958408d71761ae8b8950bf3bc2e49493d0ef11e8b91f276689d61d654c47d3b0913bc25254c9da92505172cc4ac8b8b332c2825c93d09eabe3bd5914726e9482351705f3bc19cb31aea4823c778949aea48a4a6e93a468a8a885c8af0a9a0e2d55107d3045da4247c4a89888123e0c147d3524248cb31211592a20e6a48939514842649541c2e4b32be958938cd26a4845785b49a93a5d50709947c5a9a213606b41c3f932524949ca1ca08f1361ad270b311e12227c810fa3f86691aa483f83fa929a81d44e9a24d45249a96625434435d69394991652d24d45244acd11764d56307d13e5784789b3942bd2112718157cb54a415f3348a9364845d84855f23457c5998212b26ce511516a334710cd24211a72adaac83044f840966ba81f49f3349a89546427c6893515e484b945d33))
(br 73
(k 9 20 0x54c3e89d1fc4d51b1c61350bf27471038a6a8b822e728c14d51b1330731c61c6a3a6a1828d8c6b482928b9821822d52110722638ce526c08ba625f9ca4545a9de09b3043049d16a13623a779ca335590d10a99a26686baa211d234334d14fc43c4f89e889aa238c6310e2a29da42153236a693b242136989ca0bb4842a65f8e31767287191b32c3944843e8aa608488719ca544cd4d446c56d2108daa22747190f2fc6b9de2a216613e8b90221e7184f90f48438cef05daa61de5a9a21a24549d09991e274719caac8a388da6a38c46c1c69aa421c68f94711f4cd5309d2369881dc9d2362364c46b8c611a718a993f26a26a728e224238cef4ec51c23677a7613a19a71a6a26246ca69354cd175a4688e516614e4d94d1215443ad3513521d1b14d4cc54d0709191b57c166af89d18c43a1e0d146c48c979d6778242658b346c32c631de11a46c7793a11a46c77aa69d89a8ef24643ce30b697657c2ed6f07f2da17e77a3638c4fc2fd532964f4978a5a6638c9b0cd4d5175247907293a1963f86087f46c45c4cc97a364d88d9de09b28e9991f2363bc8f13514722e48c97a1e3bce32641172742264f99ab785bd6943c52c43ccd38c29266a360ef5d4b50b3048a5e77aa28c87784684c8a511a204e53444e82ec4589f4848a9962d40fa9091516a23622eaf95129648c719131134cce50b335cbf090a361ca8986591312e4f872a460eb57c205231ca47cd733529)
(br 79
(k 9 18 0x939131de11744c9b23c072328692cc1e53326218c9b12a24e478878a89d621e999660c6459232260d21cc4e976a984a8465131324da6e6081324ead248c1663c89d246a493714909d2cc1d5552e41769b88f1152e5211694a411e3c894a262cc919ca1761d6779291365a9a238c2a62a69593b05b4a51712f0970794dc5250f0c68b82748789145d192a215e909c61365a45c92926c8c95126a9983e8b326e93894a424ec15726eb9a6625ce344c4dc45ce322c2cc1fc8c92744ca307f14946523135093aa60ca949662e42262cd290b32265c8d6284232398b929c1ac1e53313f4648f1492464d4e308f09fa669489384855f4ac4fd310735cd5315f22e485131c643c9b3accd06909a9822753719a4549085983491723d491c60fe28c4ea520cd4a41a41fccd1229b88b88b91e4a51903aa321c426e48d491a49d11938c3d09d1492449913328e09ba666084da2a8b893a462d81c5511190cc5449da1e1348b89f8afa424cc18c3f93a4552909d22a20523071292102aa8899191ac1f5231ae22e98a6e22e1372924a51726c44c49cbaa2e43d190e247845d3724643ce31e4cb)
(k 9 21 0x4ac524e50e535c5983f87294621e46cb307f0d72ccbb1211ae75abe29245422c5d48f2aa9082bcbaa424a89788a92a688a3a7e0bb2cc23ce30fe17e459ca93814e60853895484e31461d68a8d73bc2ccbaa3220251c22ce521e1169184543982e8735d4c12364a45c8d10c117e43c9d03992215f4f44892e20246c8f09d2368799a11b43d21048a664ac4ad1548cb31530911ca484aaa261364dd1b0eb22c9195e16613611e60a362fc579ae11b0e63e84d9190f23b8a51492522e49091a11b2547f1211821ac8b1152442fc454af0ce17e6093a5d82ce182a392138c94a4e57c48caf0909169a85a5271694fc87a3222626e8d88da5645446d472964d87197622a4a4b332c1221fd4911a2443c89935c4e80e6a4a3680866a561225c8404cd0d7455290c10770fe6b846a569196608099a598e5135166609c62bc2741ae8a91a03fa2aa492a24e1131fc771a20d24a8ef0ef2cc8f2ec1767787f07f2cc669160e349c5289393a11e4a49a88b2643340923b88b2bc2ed2123446c4848d2cccb15d1706b8af1de7583bcd128c2564a8a30a34846689b1de71838d1b32c38c38c5541cd1b32d5b0e33ac31871a5652c2ec594e308f46c2ec7354d170eb1463446583a92b1212ec4889d16a17672a2e8982ec2e62996a4d88b05d91b0bf43ce510f19649c4da421962425fa2e136236659211ca1ca47cbf25422cef38d4706b97626a2fc46c479962eca98e62a23942ed2112e15522c8f97e8986583e88f19668913176394a312117b11b1cc49cbb3044d449c90a2e6584099a142142a79ca29e779c69d810228d2157c2542ec7f45c4582e5213441fc23c38976728948a38fa2423944a97628c1f4729c60a4996182aaa8e22a5d82ecbf3948f0e3285270a71272425f88f2364a45c88a9a21820fa5f9153ac6b9de256334a38bb1ae46d1948c87)))))
(br 129
(br 113
(br 139
(k 7 12 0xcb1ca226ac996608e5292988d10992da524cd09f2e49b0b90fa13132ca11669a82ccc10c126c3ac8999613e5c8ab97525a4d4cd4642d29a8b9226234bf09ca6239426ccd09b93625cac93e09b4e44e49b93e8983d81b46b0ce1224593e25d631191264b53b3141474b44f9391ca988729221ca5284d96309b54c54c969212c64f93d15321c21d473345ec4855944c2929a8910915349693d4ecd3)
(br 85
(k 8 16 0x28e4849989c91d1371d458d3117b2a22348ca66b283385ec9b1de9b8a3a5a2668e9ca0eb51c950e513e19a2323e8b1a62a39334d4167335591674742854f26295851c871671724e48712b1f54747419aabab24c41ca8393108d51d332c628e55c989d616513554477a56a7ad626a1422cc5399a1422cce504ea6a6c81f5351352cc234e513514e3198226e21ca497e14f21c579a21de4782fc728912bc954ec27c24472a6e4749589ba660fa8394f49418c304ef24a0a715e19d6b4d41727793d5444d8b388708729c9b9a625a262928578ab90e9a8808b38874ac928a5a628e89a9d6cb8338e511a1255a4d33452f)
(k 9 16 0x29a1575351309114910e1d43c99a0fa5c93e13e4c8a7913242c1826498a6a12b0cd314992628e83ca5a1b22924dccd13158d4d0970578fa6093113134c34c264a733420e46c9aa9a484969310cd1328c98a49823a9ca924d49688ea3212a34c2a29691943c1b51b12d4842728ca6a3e89c865a0e9e82ce698fa53d2b13d07929453ce526a5086691923c8751c2962fc870bf3bc2fc44c9309318d3518a12659cd303c89621c21c6327c1d652c6990ea982fd3513624a698a98bf3bc628631d40f66286295126c314931510cd27c630bf10f26c870990c527cef09b93e29c4f49303eaca27c5090e69b2a06724c538598ea1261d47714f0d63188e8b3a7a0b6a78aba2629e3e83594f4948760d2f0698b925c1a62e4974dc4745c937122bb9672723b8572ae5988f1011824e4338e529c1191dc8394752c3149710712e0f26088f1a25786691929c26a9883398a2ce979a649825d4f25e55cbf09a88089152c9b8d317e4947d14f14a4dc394af17e2444ba622022448f18c2723e83993929e5f85f91e20223ca70af284344a59460731ac5f92e2ce4bcd321c29227248826491394c507b1e45c89d0d31072ae9a86998a0ee0ee698564810fa264730c526a35a6e668628e525c4d4494b926225cd927d3b)))
(br 117
(k 8 16 0x6b82bd171ec9d828c479ae2fc53a460ea1351491e448abe6b89915b45c96852b164ec9f11511d2cd2f10127e5f94b2ae25e3bc8709cabe838a711920e999230235072924c53909e9668c89c9368bb16075365472ac14f35d3b0d14e44bc3451521e1969593a22a32c4ecb90c12be09da2a6b8d92a243c9c9729a8778cb1369788c92123c9f09593d35c6588714e9182544f51559c59ca713d26a4546891d3bc0753453912e27253a9e2ce53c53a022424744053341cab5f40d74d4c11351827782bcb90b929c3048f4f44548ea0e1828986088713145c43cd722a4d8ad82e4a8b0a484a49ae4c426d1311523a83841d5129c2e453a6a6682acef09b29c22a77a3a14e879013444cc9784395714e9193b2fd53)
(br 119
(k 8 15 0x5c9530d748c4e490a762764982bc5193e9d9a635c27ca34d44d89a9569b89ca3a0c12ad5351c9284744a8d2a6a4882fc7948417e9b91d0af2ace509191b2a6699ae274102489750914d44e97209b534534af22632a9a982a8813e9885c966172558930ab2fd3512335c2625c8d751c2f29a8d1156040aa25c8bca6a1312e5475d421c9a97e0a746ca396a8e829d3b13e2ac68a4a6c89193b12354c1223da6e1724acab0689563046289ca6e13a5cab22721726c8c113a1b28d8ce07f2725589c90e5f84ec628b196a8d88f13a54c2fc6292251c878d724d3d0a118a2fc5789196624c2bc2e4bf2ac0af10e95923121256a3891a1e18a4f972ac829e27c87095ab25597224d6316707b2e4264c52440570fa9b89592e2d22fa4d94e55a621660d31f42acb32625c85596754c2e51b0870912ac26c55aa648cbf13d28e2722ac7d0ab5042e5313442645c98a8e89f83aa6e06357c28c8748c4991b35d15)
(k 9 16 0x4d99a2cc5ac838d61071ac92a3a1a698857891a0e50880966668194cd29c4ac9b1332a28984d879204628d75f451c2468392525a668d726244c8f06693608b2fc9d9134c453817e53a6259c8395613e2fcc50c51492662928399a25a89827c9b1569891e1364c4928a31331251e44cd3b204d754c26223c3588b18c1669182b24da2e34d31091ab60af11e8b8afae6bd9ae13652d130cd226978578d7166292918a72b22d53b1ec57c23c264c11130793351711357c3341e5172040af8f28b99a6b9361c43053509116622c4b4989172b24d81d44793645c4c93b06b22c6908f524c50298f61dc5393b0d70914ec5b1162be0f23a8811324d9a64f847822e698b6aa65ec9b0914d5310b34ec14e508b30d61321fc8f0990d6ac8478d2669569b83f8809221224c49d8af93621c6b85d58d51d4905f8fe3c86b83598a9c84d8438a7126698ab2d410e898a515326c404d72b61aea38244933156946c39426c5393b2d44d89f26e5a96910224451ce535c46c55aa227626c4dc9f89d96a6ba2a09aa628088aa364ac26a26d313942362cd1713326c3949335c4ec22c634dc2664ece515e266959565f89d848aa28984894d09f04893e45d372bc26a0c648a620672bc9510227cab11b1564389894a0af0ee23c4da2e10221c5188f48c3649f35c4dc4fa266588b856c9f25a8988395b14a44d3b044d4d13245c9111311327d3b08b0f60f69d87311e578a54dc53c5a45aa762264c9230e545d1b31409a9a8245470630aa95869a1e09718c489ae0ca4fa2a071102244651351544d45589b23422c4688a1f4d908795134c9d0814b457c0c64fd1518151cba9a627c48813e9f87b454c50914d46d2e4e9))))
(br 128
(br 114
(k 9 17 0x19a2ac4391724e5589d96e23e3347b0994a44784793e9985591624c2a64a53309894d4cd170a141c9b043cb72cc8394610713a4dd3b25211e8f85591f16d26e2da98a2e13a52a665d88b8ad8ada6694826c94a2e9586b95b22e1952720e0cd4a48b89347c136a384faa615e8f8bd89f4ec2dc9d8d71ec838b189fa625640f69885ad591aea68bb4cc958aca9622a5a53b45d37093a0e20e4a46b93113149c9b0cd29c59956698a680d34c5653349aa1e52c29434ccd4e4a793b25a0874bc2444588f15b26c21cbb45c9d8a0956938968d324e839c65f95312e29c9b88babe1d445c7b13316a5d4b70a995f24c9792205a9a63049b2ac4c46986d0fe15638c599229382d52725a534b694f4ec26c5d92729453c32253d4d5e42442dc698f2b28b2b120d343c6354925a4cd290a705ba9a3ca726684d84d90f26e25c6309b9362dc4c89112e2b628eb690e0b55cd3b34c314b68489a69983b81fd391ec1e49b2cc0da4692709b34c5a9566ba360bb23c3444dc9b4a434c9d0c52da25a9a85da4e13e2ec4588757c1162cc4398a25a9a92715c41c938d718c4b49b94b23626a49d391ed5308da9a1264cc4a5394d42669aabe0931669498a2724d44a49baf63d84e92927c46c9489f26e69a7624e27eaa85992957c4e57d05fa72b686296d4b4275354bc26c2ec564949694cd4d0988c54dc71a7225226e4e44cd2906938d4d27e69823c71a721374e4489292966995f55423c7192949c2767195316f4cd6d0a6a5238d3545d13)
(k 9 19 0x5249a82a64a46d4b49a93e1a60348ee35cd315614946ccb45d15066a5626a2563347d27454d3f032d2d1829a95319a19a95a5226a558a991e12d19a41c898f621c26c93274274731ac24c51c791f41f42fc9d54c4a51f1190a712e49a3611921c47c9311927c8f14713616a8f89691523c4648f93a559a27583689c92d4d44fccd2922ea4d4d115325a13a4f8b71353055513529418a4f8ab3a48b91627e11f24e559a218213935d351393444549954c1249d0a997645ce90a113a3a52b046455893344938b718275a364a84dc2542447b1268d82e9568a83ba262945249d09d1290972522552b13623c9f05714e35c4549754c07d3046689d54c9496e12e2dc4aa3612725a9a868a2a22a29268a36254ab3acb3027c5d47d22e9a89aa922cc79025eba9172e62cd6d4d4ac9a222e3446d12a1a225e4d48b8aa15b1e58529225445c154d11b5550194d10870fa28e276359a29a9531e45989509d855a56658aa9a2254598da968594aaa2e1392cc96a6a13513245c392721249509309526a8b89a9564598202934425a1ac479a25244e449c688ea52517594344a5334e3))
(br 131
(k 9 18 0x26c2764aca994645c918933141291369593e5d8395232fc3942545a9ae2669195625a45c555152a6116a488ba7e0b545d3506b91d54c8b82bd174dc559ca698139344478a107b13e2447298a919464ec48c9313624e4ec748a10af24e24e60a462e424e9197e2765d9562a6045d2b2a6bd8a9a724f5592e449d630948aaaa293a460a3a6e91854c7d1363a49195615648cb9474d313b0b948c90852d210a5aaa9193b53c2541f52118a8e8314b912627ab195943c11e2723e956063116258ab0f62aa53a46939c628224624694a7258c4ad5f29e03d94618d2354cab89c8e352c9d89c9262721c6a593e2722424a460a46a8838c94a464d5270934fd133bc46421c7512d43c5d821e51a522e44a84ccd154c272a59c69a856d534fc21c272998a314b38d3527e318a984a4d11ae51a5614b38c5d9de08b0b5252a98a993a26a26a43c4b92a21e25d2138c2d4ef21c99a8e2422763bc38d2143ca98339193444b9261ae44c4eca312726a4e89d895a26948ad91526a0e6608631a2a9868868ab668a763e95538c335530cd2844844ccd123c5a80fa9a9c665823ca30f61fc4d9722a660a96121133454d719a1ac2522846b071554d10a1254970478cb0d6518948aa93509b4b4ada8e718a9a7613b5cca99511c63984ed292a649a1e4f83982e4af13ea59291261131266892e12ea98aa9c68b82453525a26a1191f4a49ae26c478a13345d8c104897e4a88a8102a99ae5c8a39162ec22cbf0bf25460a4203f93527ccd1761026089a91625517045a6a0c65f9de1212ec8a91f0adae638c5d53309f11ea988b88b22a8fa720ef0b91329a95f2964b47d51c1f447d194745646692d284d12aceb)
(k 9 15 0x54c4a84e94a4c46b854cd717309d0775444faa69d8c613a1269497635ca992923a9d82ed3b29454d4b0a892148c4f51513a5c853cd709348c35d170bb22e3185c8d72dd1b2cc0a99ae4c49c8359665ba3627c2fc9328e4d809121cb912b4e49893d56c21d6335c21cd10d71724789d48c5d81ca6b89ca4e918bb54ca303c86d135304b70b72741b44e93e0fe1b227a609510b32569a8c6a984d88f2d40f20c64eaa68a854cbb07923c8d8b513a4984f8872a229e54cb728e5182fc22cd913a29225447982aa8a8921294554a316a146524aa89d2a22fd15126919d609493e13949d171292726b88a9474744e46b926a993103f93658c4f8d715b49d2b03957b2723d85a89c9220f65289d2fc2d4ad94e45c2744651b252498438a523a4fa761274a45553b2364c449c9893a0da12b28d1512254415c9d2e52334c4745c862a7234c5f8aa93524a58c56d4f2a60bb54d1d0a39a27593e11d54c9312713d24e12a8e90e0eb4f5830d90f2394554c14a43ac9f11d49430459a9a9184e86c8e52722b64da622624f47294a2aa4385cac62aa534a493926a9389c82b97627ceb45ce3))))))
(br 120
(br 137
(br 139
(k 8 14 0x12634c4d869937276718a5a525952726623ea995b252282968968a084d8e312699ac6a6856cc523e14126d554fc1554a49323e4cc4b4d952c8309b0990c52ca554a114a7183d94b0a51571ed0d2768f8a5862a9a998a685aaaa24252a522ca24cd94e416626cc10952660ea4daca093305291a613625a26c26d4b2761fd5b11613652cad88b4a411a2044592926c25ce32763584dc9b27613f26c968d69998a4f85287f12d1822344a8a124c464c50eb4cc53475a526b826c810aa92a21a4d84a90624a469820e22744096a1361dc204d721a0e24a94a26647c26d5b25226e08142452aaa2aaad9c612a59484ac2252534f5284bb)
(k 9 16 0x24ca112a12e2325a8bb1a69989d06b1762a606b266cd953126af9361269d98a0d920c364314315290c51fc4a44ca3e23649906a984e54119c24c0774b49f94a6c9ae13b07f54cc515f4cc9f02149913f2e4d91532768fa3a598b38eb1554dc52c4753929a60c9983657909325d3f14d4dc5da762765ec499571064dd73252204bb04d9c62ed890c508126c5c8993640419c64d98a3643f8eb49c20c20c9b97652d1f54c24c8f84f53f087254254a503ba7e9697652c3653b02ece354ceb48cc70a118a29ead93f15b4e4294d92524f43643658325a4f4a689ea5224c284e3045af6254bb0d914a2aac68aaaea4949e92d12d2e40f660d55176ac98aa984b44f4bb31455c9b9ae17635d8913d2fc5353923a34d3b04cca12525d85655b1534a4c527a1ae5c85c8b3077166528294c511a4084996a6cabe9089d89d9c69c97e9d92d0e359d5111b1764ed3d0a9aae4e49ea521394ec1d49756c2768e89f38cad92e27a4a483071a765fa9e11d25c4fc8327a4e51f05d90611b12926c5daa62a65f8ab8f6aa8419aec182aa136165711d4bf0bf4746b89f0aa8758a31364f5711d48e92e1365da5e2722720d671a76276aa894906a58285291ae16a2944b4929821ae9e89ea525d896896a9e1769e8a7a5225a35c6517e628528504978eaaa9252c61268e824cb511a5d9b2af83149309360c314a686ba7aad8afa5225e4e8a79c62b254cb195b47d233bc2b62b6aa89b1765c47504d95b1d4468934e42e42883649b8bf60c5355b23e3a8a69c61390b23a8e90c5364a6ae2a98a982955338ca893318c23a3a94d062a6e4b5710bb3641ae3a94d2b65ca46034a722a68e9b2274a885185f9268f85f9c61b238d232640ac8d2628b91324f91d09335c5542742149b12e5c88d1ae264d957d0d))
(br 117
(k 8 16 0x43cb310f2464f827cb345c4d448ce910f5543589c966494ef09d4641d44288108513a4689943425e4d4254f5166a785d92f464464296719de35838c35a5e92838d4712a8682550f25e12a91a7a14e2ce929190594f41c6554ef2548730421a25a93850a7623aa59c64f4296454752722eca38933bc38c3bca148c45cb331c2344f4779422545a890828d2949c1569e94746c9989c860a7a1029f8950a34341ec9f48ca7054cef4bc9193321a25e8b976116116166428a310e5288d0a31d24c84684c9468684289790221cb50a30b91d51909191a9e9b222e4cc918c112a13530442a7a4349335c54c54c77a9e4842749c8b9a8e868b322a4a5530b94852711d28e484878a99de2cd4b12712722a9a86c9de24e90a760c14344ea6614e9f80b2204ef54c274b321a2a699859a7624271871a8e8d8aa88e835838d7155475272779214bcbf)
(br 141
(k 9 16 0x4d53721a3d4a1062902608b90a71c634c558949424288e9351360d32e50d1ea4684d8539564c87a92626e4ec8685c89b9b28e824c469421d4f50bb0b7972628aa89b1166c8aaa52a783d426d3721a5288d14f2844986b98a27a4217624c62810a5c9b213b53cc514290a7a14b45c4dce50d7212474ef0e54644ed210a39ca45c304284d34bc599213d4394aa8bb1332e44bcaf1ae604365214341264ec5a9de4fca38b34f46b1530a723223a7195506d26c499de0d23bc53ce30a109c9a62d55512935cf539435c364629de908779531064844587297624d1f0468e30ab22c9a9721c6608b513a1ae4c8a14f48710913b2124f53910921c424af1361231429c82849ea72559091666b84245913916626d0f266272b49821828c84987f0c10fe5386ba3e454529324a84d89991f1293d4a791920420cef11d12653d0d08114a1ca2948510d2741ccef2ac136998932543644d84d9064587288eae24d451c950ef4ec4dc9ca2e484869c60933042649b05f2546287293a10a274a52ccbf)
(br 113
(k 9 17 0x5f94a1ca424870a547454cb9043aa628d4717e4bc4a85288e90e1dca33945552116615e86a961ca484869830c71ec6b095166484ab09e98e23a979212ec3025545d95325417e52852aaa484b311515342428d3707525c90860a7252cc714f0bb2aa4a92f0c11ac908a790e2aa294294990a121d390a5182274bf3953b04f4a11326389093e29e47c9785085da3e2326292a26e909ca2422942955327a598908954352308715e2425c91d02fd3b296528214ab23a2429d97223a4d8428c10b931c5281d4a32745449c929284f54bc07b5553b13b2969c82845c8a552d2f151474304ab03d9214ecab9760f62c69c8bda96435471910ab28ca592f21aa98a593913b5452347cef0950518831ca1660d27297e528979768f89b4cc464106264bf0bb2544ec872944bc5f85f92f4ec27d212e42e449d332c64d89c93b0954dca6827243a7626eb1aaa8487295513e48c4ed532c626e4d8aa8b31422555b1372ec4a5213d517)
(k 9 15 0xd913f27a56c97855aa62648b9ae8f84e97213245d2711d0ac9024749eaa62e45651717609b2cc729ae87828c6b8bf2b28f88f97218e1ac9a8519ae48427a5ccef0778e628c90a6e9784995b1461ae8784988b1462984a8a310e0955450f1dc1d2398a34dc1cc6b47cbb0b31ae4dc5fa2e0d62cc146999ae2fc9383593d3bcab4ec1ec2755b15b0f618e5289d2543d45c91606d2e44aa7a17222c29c6294a3d52106b91d47c285090d73bc081294d724ead8a990d1de144b90ad9722941dea595b11f294c509929c2944c9b22d8294c515e14a474d922ca30102529b25987791926e4f44f51f3143d49307294624cd74ec4246b89314a1066086b9b222a0a314a779b25c89d09313a4a8748d712a5989087784396a434909ae5395622e254e54ec8b8ee29e419191ea12a294ac90e14a564869461735ec86a5e4f51f14e5da460b94544dcbb06b0d72643d53b13b45c5c84748511a868908358a3284b312122c4247a9028f85f93b2664f43592310e6084747a83d97e52c9da3e2ec1468fa465282ca48c5993f3d51f1724e821a4a44e8ab54c9993b47c56d1549cd3)))))
(br 122
(br 104
(k 9 17 0x1212344ca362365a8aaa5e2369d8d30bf46c358991162aca5835ac66984f52f29e54c4c84e52f316698265531cc4aa560558969594616a2ac1662853916a2651b1090b52ad2311b0cd48c428a10812d52924d1f04a9562042cc8f9321563f88da7625e56c8789c85fa36499a610634c34d1b16695821d230972cc2ac8d90615610e5089f12a958599690a7956919262362545585f9724d84c8bf106214438359262364b89f34c754541822d4ab12b1234f44f45c8811534dc5bcad9692729d9a60d6a3a1e0b30e6a98a31472521d49589c83992f4a53b0cd09943c234a3242102728b554cd30339562cc51a468f843c90923234234669320da2cc5d4cd09b2545a8a5142265390a510a20421e184cd234254669322b85992113643c4a4b54bc4545a9474751b29c28c26448d2913920c4849f0c14749344c44c44d27024c8b54d3913f22a4e53b08d2722645a9a61a62649ba1e16a0fe124951392648e84c91a8da0229a44c3948a855424608850952d445415d21030a124683aa7a50884846c5aa7a12a898a2214508921131d44388d1460ac8ea5087d484590570552344289f4a4bb)
(br 96
(k 9 17 0x3e9351ca2ca27c9501c6499660fa4eab22024f8ba89eab24a8b21ca2744905da9a12a27eb28da4543ea1209f1b4b90e307313ea884b8a894e27c29d1509793622a4b9c65c89d0a894e2a2718595272a247d7504faea4ea3215522a594a704d22a594538ab47c254b291538c17e9890f0b24ea1240823647c5d82a9c6a685da6a594164c7255390a08b20ce1640e4e32843e8ab0a983997640421ea893f27459075a726389c95612e25472850a72454e35642822262428f8ae25e879230571429c89f165790229428b91f13e18e4053f21e4e43e8694c291d4e4951642489d5a424e0b29c9c623a2487309546c474ab0e52044f89d4641061cca11a62265988b10232e5589d095a2a4f97212611520489a5e1022842cc9d15c485410a99594f4b294d2544545d93e848ea1de4f44089f166069ae2a385910213e9a93a27a274930c711706b3bcab1392365049e96614221d2309093e69a2a2ea8980ea4b89306d2744d09308b1265389d4fc20c4ed3944d1f08301ac631d48a93d2142686d05092625d131650ea26c8984d1f426c498971414548113512b18c8993a718236898cd5349e93527229a2149e822a7245444d351d4394428fa2ea4ea0222a27c4d85089f44c2146b10e26a4e842a7a5d8d215748c8f838d394ac4bceb0eb43c534b196946c4e4505574bce3106778eb13e34c3bca583993938cb311f1594bce51ac3945a845485114172718a71b448c9a8fa1de4e91d21c2cc77845517204275352fd5509d2023ac4249c90146c49c8d8d31d6a385591b1668a84ad2312b4bc9a89aa4e26a8d848d3924e46ce50ef54c46c8aa2e71838c1de71a9635877a2a03e9ca20ce313a13a5390e272808369354f43bc9a871a2e5faaa3188d8919692ccab8b51013ad3f09c92f38c1d63faa624c2129e93a27a8e89f09f93954d0144c99)
(k 9 16 0x4e40fe8d9ca13f2d4bf1c64240a338ce510a1265a89f16669843c4bd351666993d10f4249d059a5e10f2748b8409665f85994625515095a5227e9b88aa7a236539130728fa1ca5385912b4549e93a25646c3952911b27e9a89522645d1f334990bb07548410e52d691315d41764aa2a27e9e9131151155d49ea42348af810e348a538c2ec52875404e50611650ea3483ac6123428c6d4541263480b4692ecb54e444c1b451a2a5a45a48513b04190a8d8b54844549d4a411a53d2b08312a9e921234bb2de1134ad6528e17613c4844e8b38da9492666ca3a561654ac9713d2764c51709744c28eb9a4e256256a390627a9b9c613d07f554baa564bc54d1b2268f89782355521c5189e9372551542444c1544f84a4812d5210aa87193e9091327a3685545da423b846d212729f894895a3e23e4f52109ea42719010958da48428d5345428c85129274b30b307527c9ca6a10e4e45a838d2110e28d2315510e2950f0b525e155264a31394851f394d304c901394a88a3a422ec8a83985d8a3534294872760732d4990e52ad391550a345428c55a3e1a64983e89512128cbb42412f424ef03f9662952104d46d484810a32d41a69093e949ae50836939046d2f276598a34541fd2114d09f19c8d96309b8974ac4dc9f13d20ca3a121429c9c615623a1463aa2a22a3f88aa2e4e4205091165f822d550aa90a7793529c27a13d4ac4f835a2a43c3a8da28cc726a26aa893a23e1460da43c938854ac4ad15272598106408aa15547c555151594a49e8da9088a88a9392cd3f05993a9a9a60b31b426c3590247c2cc2cc204a312e22e4ca3e3ac898fe0759661668f90f13e4684688b214a718125627c9d334b9)))
(br 119
(br 134
(k 8 13 0x3a83d9ae0a7a5a5c8d728c364364b92ac4bc35d4f18a2aa5c89323e8d835c9c9b251c94a6225e2bc529760850ea26c854bd1b2a64c88d96a6c85998a1568f8559768e81d49d15b09313a8d8a318922c25e57cb88ea4d85a88d9392651d3641169f8ada5a2a69c89ca9613924d1b3145343048f90653c26cd92b62a6949768986089191f2bc4c55913212a9c8792844289d12d3644c9212368989694a1328e9c629651c4993913f0a70672fcb985329ca59211d547126494aa8d713e9688e8771269f8a5a626ca460c117e9184fa96718474e313e2466b8718b91423a86b9260f627c9d44c53c1d4d91ae2be54d1d0e32744985f8e329d1b1132eceb)
(br 135
(k 8 16 0x5c9161591d2484b907b35d5b05c93a31453ca723e9d89089314e529211262847b0c11094848d0a70934851d0a525456cbf46c1ae4747b13d14e47d1b54c2e42e53929e14e47d2352c54c4988ea4225446c52852aa608b13a2857312623e11f1a493255094ec46c12a9e8a1126a99ae5d8274730a9874a763988b294419311ae9582424f44e8bb5dc538af9268d8b1a2e0545092ed2b1090c11b26b8b31d29e94b54ca3936053d2b0f627cb948c0b64ac4f55348cd712927a84843a3a5182145188a8852fc748951322845a94e11654c9184f84fa4608b48ca507310aa989b12e14e27c1a4972a659972246136a996a2564c9b224c2d42948110a2344a8909425d81e5350690bb9531cc5711a22ac5851953264bf1764e82fc4a86b2740f6aa83daa65384689f09493e539532cc4f4bb304eb)
(br 137
(k 7 11 0x1c606d2643148d13a9e89f09e97613e4ace313947c95071a5613d20cbb13e5285d87193b5e4274a78418ea9e83aa7227c52c9785293e94853c4ca7a4aa5a2a654c832be5d84f9831764e8628bf24c31494aa22a650450495a9e1269d9b21514ec9e96708d13e54d293062722a69ea2e718504e3083296a98a993b5cd1f55458463857d4f2969491f0c713e9d84b94b38c18a1d5550a32be5d8a7a561426b89f54d25)
(k 9 18 0x1260e69b9530ab1420771cca513ab9835a2e25a4f4ab89baaa4c49c8ac8950c14f5530bd9594dd630a5a8e0ab5ec4a89bac62f6a586228215627aa08aa93d1ed7b0a8a828ea760ab4eca08a32ae52d390a0a3a58c5d8e68f9c612645c14a49453d154bc49531052a5e3044aa7a22e9daa617624d3f1395cc27d4b3ac26eb19732761634dc27a9b97357c5189d1cc28e4092920c5a428c4fa5e2b24a94f09d27657c419d24f55316322a1764a96328c58d252e69792d12f4f42b8830a3a4a394146398951068a91a176a0858cd906b28c8a8bb4741d414a5197622a8f85d93a12a53aa65584e8a717651c454a88748bb3645393d28e52d530b79b22769e9475cceb09f04b06c946a983055318d711752a613969ca3aaa4c81e5534a425a54d4f2821cc9c90e28e4749c95613e28425cac9371e45645089d132358ab15921c2acaa92a18a4c4aa9572f65fa762725d451c8717e12ea0a2e0960954ec9928e132a9a7a71a560ea47c94895a2a4c418aa98719d61531b51505daa657cc74e45bc9c93747431c5da9a173344544a109d3646286c97e22a2ec6304a93d54c54cd92425cc54d7720c25eb483c9b2b1852d2918a14e36449a7a0a53644eaa214e8a966172284282ba8832424f49509e2aaa58344951215c4948f227612e9094b21c12e8e97e71a9e0d12aa248a897517e6c82fcd947453d4d06c88a2344e8469a29e82641acb913a9e84c90e5a46d0b30a52844088d03a9b22aa719722ee6085291d315211cd1b))))
(br 128
(br 117
(k 9 17 0x719428d9131593045295525a3653f22a0a11824a89db0a4553913f02151b4fc591ccbd814e39a3643d712cc13a9f91327c2be8986513a254538274d90d912a528cd1752622aa4f4753041b20fe6694a23649c8511b2558503a99a8a96616612a2aa59a4e38c6244b92744cc754c0a51e5530a10ea07354c7190a5994716718e51c6b0c10bf38d3b0c73a41f45f88522a0d21d246c8d04bcd92cca52526682cc96929214c116a1664c8528c131c31c8a942b885083c916294364428991422a6609662b2334364a5132285850a50508eaba98e2c8968b5043a361d4c113a1462744394216a304990e909d304630c14ec304304bf38c954ac2fc1cc4c87d0719b23a93911a294b312a0992d48a9391666389393315344c958baa6260a6a0af99a5994714f1ae59c718afae6a98a304e99a2d2749754cc1324a8cd2ac57c21422c7f0c12542547b1551dd532fc4cc5f84c8b897e4a55309b11654d7312d18214a6688e8e906b166504cd4cc182668e61b23a44aaa60e62cc1cd332fd5f0d919a4ba5609928e6c8b515f0aa9325f8ab3045946c99a14a50a362e229ec1813a3a89a932c194d5cc05111a3c8991314a4c10951826682748b36426c4a97e0d250abe0cd57c9744d0d)
(k 9 13 0x9b849c20d392ac11a558cd4cd2b04393210e509a6166a0a1a9992956c4586988aa6e9d8a99294ac294bb47c13654cb30d313aad89b9294ec25e59a561a651a1e5289b21e6698219a4e4590951c43051909490a4e4690cd14a19a4d8f20d22944d9420a549c31c9b09516a4bcd72641d4508a54c51b08692a1a21a26c82656731c3650d4745d4b38a7a5e938aa86ca8212a26c294994e411b5553915b4d48745c45c4e89e9173040f2295172853106894a0d12948a93523a938af4ec45c0fa5288507d08527652a5a6888d0d910a2662a69caea544990d918e4e855c4b52f27654c792a2274a11172ea07d4ac952aa22e2724aa6a2ea4744a93534422e4d95325663982899c603baa616a9d88b34c4549518e16a2742549594a454bb02fd333344ec6b8999153344ad2734c3349b12b0234cd1cc86a6659a2e17b3942855b13e22c334a68a113272a663141a49514a598668a689b04693a294cd2cc51a5606910e4ed2b14a5da1e1351946289f94a2664e89514d0a7a664a9292a218eb2899a1a668998a507914a8689a9325a83650d0bb1b29aa4e0a3254628c721a12a4e8a126a0ee27c4a8992d52d44ce9))
(k 9 18 0x2ac4dc9e94745462859a460a131c176728a798e91853d232aca585048a9760a52ed1d11d12a5593d4ad1f15322e12647d15023555454a88a51154f52b1766984ec274c72ec4ece522e2a2296b29250bb4b49ea562464989e93625e1fc545232cc47c9589097669a1e04993629e4f85989b32e958b297662831460ca520c2e495a4a35c22cbb364534534c747d1308ba2a2ee3993918e4fc46cb32bea994f167236a394b039a2e9da7a27a2366ba5e04aa42594484a54f425459a2e878a78b3296928538d72422fd2304c94a18e4a8a589189493d304afaaa3a8a99231421ac4d8c127c57cd90409264fcd711710227c284c72ed131132462cc5f88112a17216654c7f05098e28c8d12a26448c9d17e8a83a8a10b92045f85191a2544c8a513a53845d5729e27a9d850a4612ea384a97e7182844698e20421c9d2ec0ea4080ea4097225e2e47d27c2e49704097224a594529292e22047922c554529152341d499081274d912d0b291d38c5daaa3642542748d4f423529147147087474e317130a9484e8a74f47512f2a61c6a393b494c14aceb)))))))))
(br 139
(br 97
(br 122
(br 128
(br 91
(k 8 14 0x13b4d4508ad11225e4685645652b264a684bc994d4664a18a6ad2589ca2c60d21c422c4d9321f44f48317e72a522ae1b22c53126a286b195305298e12a4d49d26e958c58aba56256b1858976256a98aaa76a2a1e12b12a137504e51a425489095ab223e2b2959371144a9321322861329592a2ec5553b4751513d4acb89191552348a84ca7a395590728e205d294d909d12f39499504334528e50e355d4d04e8439ca4c8a11129484c8a52550909e8a1a6a2be948c196f1829b9762521161cc09e459e2a1af628a16227a5552950c50d3556c4d42c52923a71822cf12c24753b4841328a8594449623642c4c49329e8728d92122554d05946917eb48d94c426e44a4208d1666c88717e0d916ab89322c4365210b52551d08311633422ca2a42136af8a297e242638b34a51b)
(br 154
(k 7 15 0x359662fc8d08d2c4308bd9422c6296cc9570a55844689f1424e82cc992ae5358109d09d14a55d81695330550b314a4ea1e13217e2549d514d910f163276a295702ecb1515333041d41b48d1b22941563a91930415a3c962908cc827c8993a15a3ca661376650f07913ac094518226615a4a4992b2589ca15e2cc6083a85d91a1744c9420932cc5789714228a2cc8d0691324848b077394b10e5132364a515708b5eca589f274f1)
(br 140
(k 7 15 0x8e878a9a0790771ca609321d41e250c47aea1e4c09ca424991749486081e57528a2e82eaa28baa482e945484b113a14513a0f21142e9450fa729321d4908979821828e896ac82ae4c9815242d4308b12548e8a4a520ada8a4c9652d2504e5242a384bd1d28240c2650f28a0e214550cf14a405aab2504e512a4c8a09624753315948493)
(br 161
(k 9 18 0x6c96a8e84a85a966394a29320991e2a095a2842924ca9a22a474668a494159c9e81e5691122d2504305492544596211d5d4394b119aa6884899909335290ad1822845a84f5712aa474b148547072a1e999c6454a293707d3c49b0e311e4a96227c24223c790958fe1ac5d92a08f4f4e50952c4b509f16a59859899284132728b32341063c8c10ea254468a12521361062243589b0e522a3c83588f2563f96a284579320b33043c88d07f394b10e40ea1324e95e11a274bb0958e50e526c4a54b264b503a86b2644696625ab208b2c412c5896a21e5d83485d182424394948f250444844a3a1d439419cb50da2cc9926c2b42b44ca521730b652c87916194b10999e2254669095047105095a1e47289d12a15a448cd0e5112274b111d3648d24c2826c9090d914b2129784ea2611658ae227a0fea68d90d95048e92a09b1162b2588aca3aba92915a5852108494d14d2c53d13266418e44871932535591650b1564cc9094c425e2124a9322c5411211122c49e844a9a1123c9610aba1246c1e53326529394a5)
(k 9 16 0x1741caac8c105aab216a16a3fa822e9322622565a4e52664843949092f0e54ac1e531564b10609211745647909751d1d0a114726612f3c5592640da4c8794749089628e1ca0e5451e22b20e5091474852911325e25231c4aa964848e9310c714b1dc4f84c8b0a524746d09d25490a66498848f11411594ccb095729a4c4959ca133564b09094841ca8485fa6648529294504256a093351c2746c8f11ca212a68b4a82ac88a9451ca5884f9594a43344e8b10f119a9492622a3651d11d2b23340e42e9629085c49d1ca528508478a388a879564b51164c8728ac8772364ac45a925885f8b11332d2aca5212f1752109d1492421dcb10894742cd29052c772d4729324989e8aca4252936b68124b1095304a08ac87512c8e85a90925216a12d59264264474890ea0ee0ea728792c43954d04b962a384ca822e81e50f112162224752522644843c9425286681e4b11762564dc4ad4b12c9981ac9d17652d610b1a923954d5644842bd331332acb195b15b52c1751b0e50d62552b51c33458847833a8e578acac22b4564bb0e4274728d921e5291a0cb22697847a421ca1b52911b0e515a949611b25653308f17e27c13c5090e18e3584854b13146c3285a9e23b88794b19c9b24c4bc2cc5fcd74cc136cd84da369ba3652a5251c5254d13129a59d591595055b1372b64a4b39595ec2cc3949b132b9825299a6223656555292b18418bf12113d2ce728d92125284cafaa9853456d614cc2d4ac966a582cc448bf2ac28ea5899ab62b69b8d608935c23c991664d85992146d030248d614a4d85d94b0f126c9b8ba0b326c9344c55ca689486b1624d8830952b22b258a6208d174589292cc2547294a2b213e5294759d2b1fd5f)))))
(br 132
(br 148
(br 91
(k 7 17 0x8912e0e226c6ba825c4b08b317e4685c9ca4e94d19a08d2e41b43492111a4495a28a10625c57a422c21c4908970d23694208d19d5647108a942b08891722aa284555614842854d07f116274ad01ad41224cd2041060c25689b394172438d72262b45989b0a59371c444d6114b1161fd411ac668bf1b4508aa8389455c4a693d1e2284590cd0ea409321c62fc4489d04f394a5)
(k 9 19 0x10227a48451c8138c55cd093a11315aad89d2c61029594b5f428559083a8e5d8b0856a9a498204792422fca502fd472b23684e89b92b2844490215a908409721e21133c4591423223c4a39412c2112b88931b41842eca111324c7897a17e0da9791319a40851424c552b448cbb4848d5b43c45084f8e20e2334508ad132498a697d0ad24c90895ab212b5647120420e136bfa561368da8e13609b59c988f22fca515924244c668bf48c4ac102b393706b4ac9b1062fc44c9192b26e2fd551670bb44c8f0f14c448cd71fd5f0a505690215a3a9722425e8f106b0f22745349f12e294891410ad5845f8b08812e4204bd0893c49913e224a6a8e2e4b884c94248453481089167242a395a28eb084494a04908b264a11e2ac855c285452b64585b54546ca58a2a5613233444ae211e106899769191a15a2644f45f9210ad2254729613d17ea39720f22aa908bf294584908f156463056856af629427d2128451c1d44695a294b908b14a1fc38cb92642e4b8aca32c204529124d80af48c5c8ad28e4687513d2465649922c284234ad24c1765088915a2e44c93e18e528788991552b45549197227aa39ca07f2b4508b914a408e2a18509471550a517650af611614a4842948b5ec5e9720e55049eb220a51fc0f2529c652c5ec9d2642fc73050a4259c484a527c4aca194b27a294a69122be44c56cafa861d6418bd97e4987881d4a11b45e8e50715c4285610a12c290ab20ad2423f89087f29a4b4e31260f2172908e652c2b489045a862c2a5945274112484ad166284cd204ef))
(k 9 19 0x1191494542751f1b204193a1a84512a38c368e55841567783196657c0ea1b42e9122cc4a96e166a489b095464c105ba8a5549693d1c42c28a9e210223436825d151d4498514591027185b9b250846850a6e2ae9d88125a4c42845c42348113cab9313640fe364729329e85b847a32234285811ca2322dc60ae24c51f0899e24f4bb5341324c4e51311424a8812e21c69687893d102ac851d61484a503f8b72921060e6a985ba8a15a478ab16928a9ba3e11a2aaaf8ef0952dd1513708319c5f84a96626c44c3a8cd1232748a95a1ca529c609b45419ce325e33e232a28eb47c932645d89b9432aa11a13244cad38c454c114a2ecf104196e1568f81fc9091a50c4844a86d47cad0ab4f42dc46846a5e15a66a2a08d0b711a369324e8264cd0ab232608ea15a28a4a976242254a52241325b84e87127a24651ce31234540ce16e4f8aaa56d68752464c8da0994f44f4e3176a48978a3a7a72921072a42529720fe14950c9086123409516490aea4b4a52320b20ba5289d1325b9b213a2e49d96d11a286b89552b42b49d2562ac5c8a5224604b895913a172b69551d42dca29191562e5650335432624d866ab648c2a6a1a763ac5ca2a23227c1748983593a3340d49911a5b83051908f234ab0b72945c9b22aa10e2dc8312d2945c8670a3963242d08968b72862da9091209b3344389545426c55543274ad01fc893344e89912121c5c8a508f2542ae9096544c9f175242294668b93945d52b38c8150415930489a9a09530446a8a1824ac98aca1e4484a10ac9de0ea1753bc892ca27e2ed6d5042b2a1a424c42e44485d9562bc304994651f0449820b947c7f14229a2648d4f450451c3f92350c2357d13d3bc0fe4c9610ef30559454bd))
(br 120
(br 138
(k 8 16 0x968468991365542e5431425152b27e286918a1a76143504468286c58eb555991caa083bca0aaab89320d7504d90aa943504b90e32561722854308125650cb8936ac826c6b1432b65b857cef24c285594a420449827cef1431723fab25ea5e15a15a8e846a5215a508bd0ad3942868e97214248ca18bd2bd2102ca9495a2ac8112e26c1649d1611de276a189b2641651b4992e426446cad1562bc4b8b92f4bf0928c62b207f48cb3126a481fcb31140fe59a421de11a0ad52571282485231360ea176a4ab20a14dcb71dc2eaa084dc4d82ea5644ae2252908a1955664252b88d212e6c9590ac97519c19cef0ab35c1fc4689d2b44da924081dd412b22b29582e8895540fe5c88950c2aa4a489204e50a10d2055234b908d4a41de47893049235492f4b1)
(k 9 18 0x4743bd35047a868c845a4a165524b097d0bf03056946c3596213aa584ea569a89a89a8c12c5450b1292a68ac8ac9432c4296aca322251d09d4c53308f2424cc4397626e4944ccbf28a23613a51c872920a52fd650a48be1ac5084588d2e42647d2c5350a4a364752f04dac608b50d3525e4cc95a3211b2fc8ca620a1a8e4d48b24613550d1b484e308111d5c4ac8b191b11627452c830b12cc22c5997e9a84989d26a27c2e48d5249888e95926a909b217225a4fd5923209b4b42ed1d04ca3a2be969262b22f458a329984991911d141484b89764482345892b08d2ec90ab22b2534a2ad212d2ec588afa4aadade1194cc9d0b48a28bd464a093f4cd651651451375951916528a9995513f5042663e89f8b7554b3a3a045962b89591422f48ea420ef564624b70a52e4475194b4e315925625a485711592da50ca0965474d90af13a7288b5a45ea9629629672ab6504394a1aa60da17d50cac9553953325e142394a2a9a1162d272a42498508ad13296852c4784495750ce505f4e550d2125a25a15a9089d04f3949b1332965e94a2fa5642143f8a5b564d83947f0d6ab831c6b12e0d63f89d09319d5b0ad09b1fc4286716c394394a5a8a5bc52d2d26e11290916056a8aab8aba969590226e12d09d1644b46d1ac0da8e9162b620d7152c08b2b5875145d82248b484b714d08b08b2b45da86176ab855d4548496a4694a2609311626cb10ac8bd2d2524b108144d330b14942c4448b4959172224bb4842c42c5335946c860cb3a6a26aa489aa825642c49a88d9352ec6ca4226aa189aa5aa38468224ad2945e8aa9424d413620cbb0ad24c4f0a98bd88916aa1a4228e54d6709d4ac2da9092b48c87011a44a862d499a423584089b0a29de4587797a26e51c1d49714548d430a124a2344ca6a5889984da5a083176b693350c20449a8a89835c9b09d4d428ebd85547128ead89b50c26cb293546cbf4a507))
(br 108
(k 9 17 0x22ab88c09714a44556111d2eaa085857116747487a4226e27a2b690966149494909ae1029588ea2624646c9292113258410295ab215b40d414541028e97129a1595c53d2c216d15ea0959141624b0a4212146c46d1525648c2acd75248d09f2ce2846b84c8fe08f234c711b2565991311318e38a5222a21e95a62af8a491b08d234635249911aa9ab2a496211a2852945411aaca7a2b2102a48714943042ea605591755046048aa9240a3a2924553105148127aac88aa8217227e52d490e214aa0a3a10218c4684096222aa0a5214a98b3213d5a48e9572965149f941252b884cca394a28e43c8d0459765c46b9412c413e5a8b909893e3888d1262ea5885988daea52a3a18751cc68c6846a8e4f9711ae10a6251d4a52105c84996627c4a84f9491322552b09f2ed150bb23627c4748b484a582754912f162989152422960aa458b34750f1fd43056c909662849f26e2fc8f84a89b91b2c4908a113e294d714926247d1d14913a2622920fe598b92c4508cd09d585690588aa16666858942585810b116527a2e4b0933694332588b90792845293a26619648cc0ade59ab20c157c51d612b2182ab8a54850f05ca42121254484235452845297618295a2616d0814cd4929a16f4ad5930651c23a65a2696a6a282182a48a0813e9ba3a5a8ab1412e44e9024844a84a840a3ab8822c2e4b315e27c274951563a85d09312d27c4e9029a8204a29471371d497156292504b88b92d24e8c685144ea6ab49892541aea294324c13a6baea588a391d09b96a878b95342e44ea528c8ac85da820a12ed2d08b52c2854513b0772ed212560932c45085098e1122e4588ac93216250902142264409411dc4c45c44a52b2629793e2ea4749d8609762bd214544948a8a395729a98840a5a1421653d09593120c5f89e9669a8ac84c97eb08588b2a6a8c86b89e8c1236a18bf0d74dd2143cb7)
(br 96
(k 9 17 0x590f221e4b41a450d4963426d992ea514b126a1625d4a497a28e3bc1fcaf87908112a2a638c792f42aca196210223a3c86926c5bab28a827aaf93320611b26a194e508a23c7912a26aa49620d21e41a4b11d40fe3bd5909714326a25c792c4bd5a43bc4b49f84aa664f5352860b3a5a71896896a3a5544d54547c50c2c2b4a6a2b29682ed352e53308e9434cc5e9354f51309d1372a65891f40c21c2c8b104c9c612355cb1a8657c4ec5d96e1c650c9b6242f450caa88f17a448e50bb14321c3bc5d92a57c59564264564812e44cc718654cd13b5d4b2a86286afa928aa8222a14354c89195126a483a972075554a39c61021c64cd4305d0b9ab25d5434541764f8b31d41368a827d432ed5f05ca2a5ba3a0fe2b613ec687507157d591131750718e2ac93d038ab25049ead2a1912143455492f42f456c24d3315938c5c839a3e4f4754d435c27a779435c423c930fe0c64b87350caf8775642b224d431deb4825c478e217c9b13d2d250420471ab25b84542250f0fa1365d87556446d3d0568d7225410ac8e217527aa18ef2245bad210f5648a9452ea988d21552b4778bb23a0eeaca920e225d351690e50fe3bd5905dab24d9351e4b148448426eac9571690b19ca256a2ab259c97aca8789da5a4fc2ae8e8498c697aac83a89326438d35175504634a2975176b281d5351324e83b9650a2a6a24d691375d4b14cc3942047192b133275130bd2ec2b448cbb2c55b0e317a52c26e1c6a1ad258860d434cc27418cb140d4714118b55c11d4d47d19)
(br 92
(k 8 14 0xac89a810f474e52041d53538c5dac22f4274409620e54942868a850d252321c55915a5e82c221492976ac8389624f4a504f9c6284308569252c48f8b08e52aa9ea6a0ea2aa50c8112e2ac50c9f93b0f28a82ace3224156295592ec5a42d2969152b49e9492b258a3a9082b5150ad22c9688aa3a081214e50409ca1ca58a4a28e26a2c447a5a26a9f8e52ec4847287293a8ca821ca2f6a084d861d5522c5d8b48aaab272a860a539445ac215a2569095a589161624d8bb3941027296a215450810ef294918ad96e4d42c54b4b426a9693a1353940d6ad8bea964ac8112b1672424d94a1ca4ea6617e48c25c3f81fcbf1251e5590bf64450d2f2042dc9788150418c5989197a15a4084096e5885e94226e2c27288e84d84090a728728aaa184d8eb2b611a204851e43949f95a90a2a159454454b11152142f49aad22462ce2c5350b1204236b3a92968b508515a2868e83c87789b4b422d1b2ed2141d29)
(k 9 19 0x14515939460d3f0394b528a4b442ac22c213e204b4a6a4e825a9aac230a6616a334584409ca13aa2a521452051f12911d1c62748f9292d428eb08718ee11ebfa8a2ea72a8216e0e22b42c2778ea20424c46d4726c1d4b74a41b427e5d8894a48d0112675552144b5614a450d4721eac89e8890f225a2d426c89027c79584429769494a1691354f435c610ea3889491a2aaac8892f40ea2b49f88d04d8b72869fac21562ec5695e94a2a50826d1d16e5049a8a119616e2847312521e1e42ec43d25284ba84d8a11255909e9591a45e872a6a1268e89a85d8d71e5990e550414a3c8922361e426a349cac48e227a504af0f25d47285ba5a38c4f51b0afae239545624aa805d154e515a2d5712aacc85543c90f22a3a856c792ec56cce826ce322a929331555d462454d252aa5b449395591551750b51c55927a8e9122aa35c564bb11543c1e51d52427a2be2ea0c22ea2ab88d22f457c4f4454a287297abaa8e2945d4b75943bcafa3a0fe1a481a6a13651c12e728bb15f1de50c790ef2ad150459de2c64d81ace550c1c6729332743bc9987284d8f2534e313357c8f0bd4dd0f56428a454454baa8e48d430ef62411b63d151155649194757c33535525311320b2a660d759444d5b5fc535470ee0ad4d4a3ad221e51ccd242a284cd451595d44d52d2425a45d8879450bd5a490a8e56d3713513f2d42d41c49a9592752d2ea21e668a4a4271a3213a14324c4cc2ca5c523102a1959136136afa8a28652856849a669a9ca0e5102a296a09b1165691d1762ae72a5a0e211d22cad0712bc2aa5e9ca11624672891976aba4215a2041ca3184997a49415abd8339122d48151c19c11a568a11253bc810ad24a5e8aa9431de72a4607f3942b45093124a56c810b32649096e8a8a4819c8112ea28a399a28a458b525a15e15a4082da919472b45d916908458204ad4844e85699a3bd351371022d44982b52148c1c5352f5074a4b1)))))))
(br 120
(br 128
(br 82
(k 9 15 0x3f8226a294d264d94745d44ccb128a14d1a45f90917523a7487493b28a28644962a08a10c4265291592521b22c244a3a13b28a4482a89d9a528a458d215e6ca9a0a18d2ac86ca3a272a6aea2c20d22da9c9291072254d0d92764595546d2112b1ae48424c469622561dd4d16658883a421ae20e908838b328658a72274690710694e4bf04f04e9665f9322422fd2912b05538c418b336413b58c770772bc15e9c87316a1fcb30958aa458a195729649d753a53509326624e212a2aca27444c2782782e8ee5084e93e9784e450c938b68995e0aa2b24d49116a1fce90af2ca5fa1a0e9234aa94314149c388bf0bf4d43e846829a9c8418bf5053314d4c426ca1959485730e317e9a92616d0be2fc9b2be17e14b535131312ecad8ee29a9587189b50c2725f9430773a5351432da1d29aa76ab850c5f9261ae1225f89911250d3b08d26a26c3f84da86748af94313126c0e2988ee4ed135941d22fc8313717e52c7712123c4849385688950d132bce5)
(br 154
(k 8 13 0x389062fcb50ba1a45984e8fa23413e3643884f84e8e25d8389664686c96a6282fc750af13e15e394368ea2ccc50772d42e92201dc93156469d20ee24c8707d1d44e9820d641c598469330e911621d2b4a40dc484bb1dc18213e9791a718244d930255420c718aa9811dc175375649484ac8741c752841f42d46b12b05aa56358e320e5082d54b1424183886311a464b30af0b515e34c770d922cbf12b0b30fa1a43b8af18c50850aaa4a4e92643144983a4bf39456c604aaa7659834846926a489583a97e1f4af0958350aa458d724e24e719421164dc134134e30995555b05788b2fc5d537166a58ad93709941c22c4994d122a48319553a451519048aaa9ca761222642bc634ac35c22c3494224cbb1dcb1)
(k 9 17 0x4742d499121234264578bb0e32355704ca86b283a88691a0ea90834c6b20e38c9928428494a9208d2864745d8a19c686848a92484d905785784536499091314474b504c8ea1a44694217e08a272468c5045554515650913947723a18a1428a9392ccb10e44ac578948ac9321324a54b23a1c85a95929a29a94856a3a748a68ad4844744c97e276554b151c2ac5684c9422d4264b88b524211a1222654d1822d53b292364234a10eabe8718514c116a3b85a9b215aa3a3a06922c5096212121a5254d2ca3942845983b96a4c8314a48d214522ca1149149504b2939232534a29211dc4ece52c41dc24ea29750ea2d499364264304588b555d1d5645d1452821ae3145049b2869784e8a15644845245652108d395390e50d29d8979393a44846989b22422c4ec978ee8c96214d22a51543086a5e4d93b1a6464994e4a489ca263a49087287498aa08b50995642b2a0a2a0fe504698e529aaa82d5551d42b2292225410d348555034d6d15b564908ee524a1a2a1191dd450b9a82272a6869a7618aa29ca58a664c45142c6a2aae1d4514c50a2943232136464e317eab9ca0b1515490599621d5551132b222c2d45885a9322b4e5292b2a5205d2d426cad0b526426c2ccb50c11c42b45aaa6a184d96217e2c4d3099145165190ad1621943a9152351d24c16a8e88d0995d415aa291506c83ba764c88d089132608ad4740b24689d132a08a2a52b88a292911516a3651d48428a8e94125255422c154890d29084853b18c454a29552ccb111b0a138ca182caa2a9a5048ea26282474e904ca3a5fa1a0d21623b874846962498588ad91a948418c08ee564990ad1322c4af394b7)))
(br 134
(br 116
(k 6 16 0xab4d414a2827294a21440aca2244889916626a5a8b297a14a4d4a122a9992602e932ac94d09947423420c1dcb095b2864acb30912fc994d42b246885135474b9055095a2a468852842f4a685c4692da2f5352d4d9)
(k 9 19 0x95ab627213e8c857a569a8ad92b50456c9589f2f43149a89309339496a660b7a565e9331334742f44eaca316564a292d1754e49916f0b4a561c84ea6614d4ad5b4d44d42044d5594aca10a1a6a11aa685aa3ab89b21974ac23caf0b093a9989351c2f456d6505cc77ad22d26b94927223a35c779124653324c46cad9431394cc9598a0b998250d4112b264ac87797a8a85d8d72866c84f83e833942558b70ee0b7304558bb26c2849c88d8fe2444e489294e30a48a11263645e8af50c4fcab19d31e143455734ac4ad5b0cba5613e35c9f9b2a58b289323a2b65c4a5943272474d91414b4a482ad632f425aa58bb15638d454cc6b0bb17a4b4b9809924d732924d84d97635d330bb0a53146baca0994acd91651332b658cab0b61762ca4fa1e2b61425584d94ab99c627a5e12208524a4891b136b288111d09aa864c85c51b1672ad4736418c62a560a19326c93a13a13ab282649b25a2968e85a4a55949329212625c558992f424c8d89711b5942ad3f25a2744744cae26ca662862ca4749aac21264b55529228ea085991613228e529335ec4d458d59085272529471325585e94128e4b52b38c2045a8b911b15e24c2c29a9b22569693214746c4d43f956236aa90f02bd592452b2f5152fc5a45954525a136a594527e4b4b996517eac852a1229a449393145149f8848893144c93924c214314a691a25a5289927425a4954115b25a5d93960c48c2f4a698a18a969395bc11a1264c85094a2728eae61264743944e8bf5a45d8a6972b289c97a1325845ea5a9985151d08d2ca5e933046a56ad9b218a24e4d830533272bd86c92d25e5d81369c92d54c594a28c524a2a698a9a48c97ade0b2ae63645eaf6116c5a7e2de958928b2a8a266a689912d5042644f97a3655b38d13))
(br 132
(k 8 19 0x10711a15a5e82042f4a1514aa8899ca28651426c408728ba989551134b4a556c5944b4a508392b17251c246272ac94246a8a083aca56495844d655d5452b648850a5a5e98a2aa3145293a28613752c55d2b17a2b46b20e1454acaa8514bd1028390e2620812ed450932b4bd2d25c59d157294c08a189b2622256514517a594534af3940919425ea8a56440ada09955c55ca114a0e555c4e95eaa8368369571d45285297a17640a5a898628b28a524c2b48114b4b42ca4c97a5fa520359022f53105e929204aca561422dd370ef14313617a5088f1613155921c15a2e84c97a2442248113a5f84ec57893474969312ca524469d28a8958a50aaa9a5048e8408a513a5fa7609da3a48c2fd2950c8c840a624985f856902294aca5a16e28a629550b913129a276b294a3b8918b2a6209b55d2924c514224408ea18e52a5a8988a8498da22a408a5284234628bf524e3)
(br 135
(k 9 14 0x464a493a2569488c8a6a52b189a91d2527282967789b28458c2f471ace95895a9228ea18b398314b59438d47464464274a1939232718284e30b913a394608bd1768aa56ac90e04d98ab29290409368a8ac8aca521766c85252914a4da5626a998a19425248c9364d43d84d49f3ac21cbb08746c58c9338d2f1350b346c142a185ea367187191b232458e311e1164989716a14a56a86a38718718ad24ce513b4544dd294844ac25d3506ca5659452c9593b4d49d08a93a1169493227622c4ca3a13a52838c8b18a5944ad2922a5e88e89d0e32942664ac854a424c5a84595a5e9ca26a262948a3a4a13538c6c9294751b2fc1b28e93928a3229a890aaa524a49352f46289a8c5284454a69b22924853b0bf2dc2848a9369b8485490aaa8e4cc8aa8614d524aba527785d86c8c61812920d6ac9634d4565230d9295290a125217a9aaaa95851c51cc5534b48a6ab21022746083a916b289d8a3881594ab8b3926484565495144a438c97122276305331292664e8a1a8e18a275654d5190c11272748d822c35942142a38e358c256b1840a36119256b19166c8e5494b1)
(br 144
(k 7 12 0x534534a52ea2b6928628ce85a92633aca9534a461d392d2aa95525a4558b1561695555b1355ec27c28652976454aab1a0b15549aa72aca724549495918a4d44f84a49c98aaa8aa89b88d56cbb0459de4d462a8e7582725e8d922c5d8aaa7e2ea54d471551762aaada5a08d4a4a994734d4513309997626662a9a143294589b2454a38528c09429a831c45a5a1166c8698a1136a49694a4d7)
(k 9 20 0x50428ea6a322ca314b79454d44655725629a8d84d53b09aa76a38a3a364ac4ca5a0c151451d5312b58c9684096346d2902f53b2562652d2aa2569a82869486b25611a594bb1b22526297a0b92ec6ca92a2871850ce3126315291293644da720994ac2ac4c8bd982948509432769aa2aac8a386289d25a252569022525149909993b286a09475942ac5cab213a204514b51729a84b52929426646d291354542325798a1326c97a5f8948699451b428a46a8626c494c502eca4a8a5088d2d2338b917e3146d0fa0fa7583e8ea2453509b0d3524564a4a2a4942761266b9762ceac88aa565544c871a729a8ee2924cc2b6a4a4622cac9474642bc174d914a2924548c8ee31858caca2a5348c92506d4e4625450eb05da92245451394ec99a6a7785942ed574a49684a496912a0851c99847a5ab28b49654a5190489252da8c941119534d90b2a8e494a292329a4b417548c92aca4b51912522a554569454a5491151825341dd2d0bb465590670d20ce94862a321d44649108a8d22668c8932526ba6a408b68284a4a8a1d45a83398a4b5291390c54b427224456a761225d88b5144b475464264778c52924e5550a3a9228a9484b89911e285591268a8458c51721d44e49109c8b52663389728e50825d295542524e4a11225da6a5e96218a266102a3962272b28529590eb2b646c931121591555b4bd2ca6282c4eb18a2724acbfab29aa5216215e11658a6a2524284091209b22c5798a9684689484fa5a629b20c54d44ec28ea4aca08f2443bab2588aa9352ca28424c58a920972c4558ad20529454e904b5290aaa52b294524a368a50b4a7e133604275652ae94856c514bb14d28abfa52264748b69b296899ab20a6a8a588a295725a9495946481062a8a0ee534bb14d4e411a54c60a8a4ccaba5217613e24d191a629427cc54b40933bc699532b294896953315552f513))))))
(br 119
(br 132
(br 113
(k 9 16 0x2b22051f0d22b23b94912622a5084b54d0994f4a282555913d2444f4795844342b24aa8a509312942ae4ec50932204a4afa12228a26e489312945344c4a5204554c15c414d5245353b49c276394a2a9a8f833a562565285d54d29248537137149535712340ee27a9d89313747c990a518a3882549b94a1d48a8c122411f394a529226c295372441dcb909f1214ec1351f25627616ebda6e18a24e8aa9224c8d1750ad122528cd1dc2645b126aa83349084889ac69ca2ea4490d0559822ea39a5a1223345f9594548150426423e448932944093b071099204cd13b23e12612a8f9125683b9722762e52104d09323e5687709507747c5f94a28a315492451d12129a0734f49393926eb989b92b1dca285094d155484a293913949c958ad92b0772545ed211569eaae07727c5085b8b62fc2744892623c284ab4ec0ea4584592a5146283b94a156294bb13e1024e8a294143417ead93709d4ac2953d1cc142254750ad142aa84ea8a60a5a1594acb19432a61d6b993b26e2725589ca1a8f99213220c20ca526e2ac26c7592617ead81b45148b0f23355715731452981159454a115b26e116ab866aa6102454c14b529)
(br 138
(k 7 10 0xe626c890da1fc5a4bb28a1423025eaf617618156c56d692e6ac8668b750455c2ecbd5ed4312f0af2ac60932ac8ac902132b882047723e2bd1d1472fa2045643c8bb284bd15711d1d44c8a12452b091102142ac8ad9530914f417650ab25e897897a5694856c87504eb)
(br 143
(k 8 17 0x2960e60ab4bd0d07312d4349327210d29a3b96d2aa3aae60fe15556c8993b69c28a49a725687584cab64ed190b904d5152b095a8a23c9b8a2a7652c55a7a2561554e4ad1452ac49a5244c4a8b7142a29212b24a44bc651454f4244750550ea1024a92b142aa8e5050d1d1fc3b8a695e529760e92ea4e44ca7a08f4e45c9555cc2529c9454ac2443ba1a628a2844c5b52b1135c44769c4644c4650f655d4d21a4e84686506b4a42ec9513d322674a517115a8e8528bd27a27a9491d18d23a4f4a296d504c504aab25c415e4a8254812b54112128a2b29e851d21534a506514a948559454741d29e838a8a474c56542941d44dca51ccac851d3711d2945704aa6e4082b53d29a478478a512a5585e8ab1428684a8ab13d295455d411a29521132242408bd1714745149139489)
(k 9 15 0x534728489262bc4c8b094a52429a968c914d2425284dd4325a44ca4a1a2ce4849d949226a28579ca28250ca49211434dc9daaa25628a0af4dd6714523c255554ec3245c8e517a275810a2992484a0a5a23aa4a7a14a55454c6054325623a4dd3b08f274951274ec52943112b48e528a4e45052d2929e8a691d161172a194925a51456ca29d690a8e5d84dc4dd4514943559262121554ab8aba8aa085643394a6844344f9922f52d0aba820a53acaba5ab884a85295e2642945991e11e6484dd411942945e97214a4c49d4f44aca994547421ab089b88f5d49e8b8a721451374855927a528295711424c8ac9392924c57d086ac24c4bd1490ca23c50d0d0a52425ca8226e15e4356128a2e490a3aa398a29a17614355c933943ac2b42aeb091211e649ca304af04499d26249a8a0712424e58128a27215e38aae264c50499165c456c4e493136898eb2964ac39499182aa8408c51434845e90d11310e22690a8a272534a192b2dac09421d614756cc50609713ac90aaa1d60c53ac8952c4f5450990b8a8a4e8bb1212945c4654a50ea4484c921315134b529))))
(br 134
(k 8 14 0x31872a3e56c19a8f89523c23e2fd390a0a729785ea622b68997225e44ca104d844a9625a225132e44b4bf19a9482ea5a2248f94b22aa093513a12d102899312929488a8509c61324e99a13e4a48994b113224bd11512d0719125ea824c44e92a6088f8e505099a226489470e54a5390e325247cc11492b651c1134e48947d450b097626cad8608cd13a0952ac4e8da7184da1e22623e51d8b2b6a2843c8b0e35152308fa8aa5a5a0d60fe4d8910a099a5785bc83095272b394925e5d8668e508995e4887f1192754b0e50fe15e4497528a1364e93505b254c14ccc913316a4e41422d45ba722acad8eb1414b44e42f52d56489092885224604e525a948a49350a113244a2a25a2b68f8648cd1363ac489390a53941caa68a697a5c49a89114a5aa662aa4a51524ce9)
(k 9 14 0x24c2c53b081176286589531314cc292649c6276214909728e898871a4296854c54cb92ae2a65885eaf68e94b2569484a557162304908a1a92285250285712c4b085885d89b1422c53956409b4aca104f97a9893d02463d97a2ed392c4b91390cd30427a5d89b2b224cb152413aa493909b2565f9310cd12b07f3354910e6084ad532ae3ac4ad3324658a5229250c565574851504f4a293a28a58a76292132ac8204934742fe4e8b94d45e9391452c53315715752c585334a451c1a49b17f2c2998bd1264ace34642f4948214e31622449e8cd2526485d858a26908e351d332b64a49ea5a3161754b49291eab82f4c113316328e47962a28c5a721c62b2a3864a7a25aada420e30c156c38d474b455d2913b4e428eada420b10bd565452fa5b4ba8418bf1629a8649394f53359d1913909512b2f496ab22045653505da82b182f45894110e1629aa722fcb9050972286a0a9228e2fc5242b6c097255c524c125aac85099a94830430450976a191d0a13ac285731620af3aca084d8aa9422c5594cd214542841b440a524845e89516a2944542b255d5b4a420c949d64ec930aca2a4a48e8b52c43248e8bd95719a948588912524851506491e24c48a6613e24c4a93b4e4c53a507)))
(br 128
(br 116
(br 100
(k 7 12 0xba8568ba91232d1b0e6528baa6a3c91d1cc4751b252276a689b9754d42b4c715413e628a11352b46d26e3b89f08f54c564a4a1a2ac2e236a360f211a1dc7f2541842a98e8a823a276b6aaa2544ed490794c428559454634ba94ab48908aa8a691d5d48692a4f41fc484934d42c42547f13d224ac88e88ea925648d454c104995e24250846cad16e2ac9515f13650c2344da4246c435272942bc4ec4793e2924a8ab14211e46c8d454cd)
(br 82
(k 8 14 0x4e4aba5224e3f89a8ca13b48473044a3a5d43fa3626a29a4d50d1622549108e8f24341ead2091564112a688e8fe0aa245552545545353108d8fe8eae211f1fc5349143455423d4d485091430b20ee9a9270774344a52113e5a85b91d4753327ab89390c50e64a89ea429b89e8458a1a7aa0a3627a4853507f04a84a4689a9665589097112a479b226224e4a832a9a18a2b92a0650feb8a3a4f53713712a40c9c8b6aa63982551d2824f49ca360e65342253711e1a52107f0e255807f4848b2243c8908b29482d4b713649c2c6424931fd0d3342242bc26c934345884c8fe24e26c2f88f89b22c2d49323c32c55c22d031fc129224cb0fe47d4308b0be9a8a1a762b82b23f97e32c5793b2ace5)
(k 9 16 0x115224c10ad1264a8598cd15a488c505691219462935142348368ad19a31472856a3a2282cc484ad4742b45a926122ac8b71442da2ac81a6a13b524584a493b0c7276b6a6a8a88a85245087d455995640b54f55923a4a5810950c70fe8a8c512284815a84884adaa08b70c70c75b53503ea6a488244b55641f5293027289b84f431d352360794d5494544d50d17416e9a9490632ac651592923e840c93a6a454869812d4434565352824a9b24c86c89ba2a304728598c128e4a4479120d26284a9b21124a46c90d564af1592525089489ba6a568721422b21ca9a89a84d454392ac22a1426c8559824853519a29a4d4558a099a7282ad35086a2a4dc732ca23c2ac579caac85648f06d3044d89908928459850a6aaa84f83288f2bc8d98a2581fc668c52cc5f82487311e568598c11351824f88b0a68ca668819ca1ca4784b92a558ba15a1414cc8f23a4d423c395330ca9486c9291ca4548ea361660da50915434930c105522a39913089a6e454938ca22a9d84751518a394aa87910d22d5312113955c939334a4b723422a9b89ca522b2182565151494e42929c96a2622ca9b93d2aa54c40d1b3942de18d152729a8721313941fc9511525c2acc10e512a5a8a091d1b42d44e4c108f3948a82cc999391163988a91e395531391032d440ce52ad59115026956b7a6a2e80ee8a894a72a989c9ca2661a650d3b16909b555310e55049491d46c4543f92905f39457cc123c931390949ca0c68a8ca1164d4732dcb1)))
(br 114
(br 88
(k 8 14 0x40cab09ca4e50ce30315371372ad031c62e88984d92738c9594313aab82f87711a57a8a4da621ae9c93b0e362450d1f08f27638d5909b0630f29d95513747c390ab2bd472521ae2ac4e89c89c8ee2fd451c609d2fc4e4e356494a6a0fe2360ee718f22744784cc81936272938a695950c9a8d20fe12722c3189b23c8d8e322447c4789b4a4a51392b24cc4c8a291b1dc4ec1ac9513625ce314513a26e9ca3e4a41dcaf2dc2fc8989b0894cc2b24cd2915343c8f0b4889aca534aa91f4a44593b4e40e4194a69655a4449590328d2225290b2a5247c9951412959444ab62cab39432768d81a4568710aebd8a68f22649d13b1434a49889ca6a2862dc9aa4206b16c9b0bf46c26d0f38c93)
(br 76
(k 9 19 0x948aba7a5d419653509276b09190aba9a9c82d447922a085b94151453449ada0c218e4bd410aaa269494a15666443c91232156a29892aa4a535026ea292b425592e26242b4628b709b8b75145794d56415aa6ada1962bc5baaa2b219640c9b15549c1fd43295391134648a86387d13a2ac2722ad2f2762e24e513294294b6b526241f5191392260fa8ca8a26e44c9588301649d2d471996aca6a0a532c2dd2f06594a24d1314b23215a4989b0a532d5713313555caf0cb15eaca52ce8274cb09d84ea9a4d47913d4a4b706b06b2862e8b723e24c0d68c93918950d3509307f1222e91e10928a8fa525684a8898d60966587711e578505392e2206226458c715e0771fc0ea1227448ab24a440c638af1162b24889b13c18c5b82d95e4a82543b89b5649484d57d4e41fc4d8c713aa68f2528d20632d44784791f2b54117423c932260af4e415a9ca823483c831a8a5b858c314224b55143c926948a28a09264646654724422612959cad514514912e63142acd74d44d47d057a726648c856a6a2ac1e44eca591b4e4b55b48485588f15508f40c0ee25ce311e4a4cb0ab25223c4495e5a89d96e16e2524d92621a2724798aac846d553324e41fc8da862721dcd71272724789d92b25638c7f0b650c55a721266389593918455caf25450c4a857a4e4d54b0ab07b2545a8974bc1c49107f08b26c9d9030ce31c5789788f2d44bc9113c2564dc24c8fa522b84d98e15526e3b89a9262729d9c63c855d291372be3329a92951432c57a4e05b38c9b94311e31d3944ca559427644ca5a8a4dc20cc71c64f44ac9b88f18e1264eab20358cb5148f96a9484f4cb2ac1964ea9a27a4d48a9292725789a84d4830e326d5903caf62721366593b50cb683ba6a9e82ceaf95911b2dd3913950c29a3f9595149529581)
(k 8 16 0x9d95a454aa9450ad1c62ac27c9d4245355904f4692621031fd59047a6e4c50957c0cb50471083254ac87191e126424ad50c13b0feb2a120fea08478ba276388ad49ca50690ba9a862a3212a2564ec9e95517450c50c715a53d2aa33aac8ad2c2b28b2a1a26e13635d5f11a0d266495a865b411c6b92b2ce50c47a4e16a1c64d8c70771fc55c38ccb49c86ab29c88d89b9092b255c9da8a5b5710cb28a55c9d96d4842bc2b29e85aaca3a88f93a2b423e5689d1a455c5f81e53914522ccb15a2423345f95e15a8f94a9485686685d8ba26eac85793a468750910fe272b684589125628a818af2aeaf86594326ca508d19a2b469926a691212e27c5587d0f21592244a5195948a82629496a9e84d4a291f4a44a4791452245549aae214519a4d52959423c558e35648d03a87d5645d09c91a0a296526a569260932b4cb23e9484d96e3484487513912924c4a5431ae1ae9a89c8b747c2244a9134348d534c1)))
(br 154
(k 8 17 0x2de2ae8a9333022269c8285431b21422b24c893046a666c93a4e424c65856a4224e4e4a1050a42242b7ab628e266a1859927584d91e5991730790772c45096a2ae4e85093907925e4ca2a10e26e2d4950bb1669785984c8750f25a97e6cac60690f22b44aa2a2c432d4509919624cb50931969084589d2b655c4c57d04c96a22d2709d5144e464a422b2275151564dca113319622c58cab0aca6695889899ac6ad85653355c1e450a420672645289d26ea2850844c6726444ca54e4d95d45f4365452ea2ea8c8bab222c6515291b252487834aae11d26464a2a15b325215f4c8855d454643b0a4a2a4849da6e192232ba8b09b2142cc88eb1228a5d48ea924a4550ab0c62928e93b0b114d4853113124e32c8e93b1e458493a26b98bf8b3afa16287a72262aa82ee9992e166254458cb1768789389c9674cc4e57b2ae50c1dd3b17522c59ae61424ed5517327655937564c1)
(br 91
(k 8 13 0xb508d4844b8609660c91e4a292ebd93916cc113a2d49502daf64cc5a93212e12a4245b16a27c49c9c864a2a42432458a423baae15311d2557b02d92a485430950974842cc5b4ec4c42d52156c4c49d94312e8d92627286820c8684192a8489d0832d425641a7228a28a84886a722e2ab9321922b2b8a2a046aa656c8d9062c459d2926e9082545b15929a5cc5555720c16c3d92e13929ac09154dc515294cca11410a50b51dc8aae208925d1d1661334bc9f09d2262fd0d01ad332844f91a12b2762864dd1b5c49c94126427c45420ca13244754d484d9)
(br 140
(k 6 10 0x588ba84c8b24847517517529a648acaca07749d1d254242b69752ca27aac96a1652d54913a4c84ca522922923045d126588a489915627c5349d324174224c96642f6224c12fa5341dcb548545)
(k 9 16 0x21e9892924226219290aae4dc9989e94522a4c4535390c929a9089baca2b64dc99a5229a5143253d272ab9420ee1b456d570b52665152115b51ccb089a122cc3b89e82ae9091694b3e1b23385152f4345642b51b5942651510d2aa8e89491d29422c51c6d1332ae4e4454c91dc58c4f5150b34249c91b24c2644a4a38da2e2455311150da565331294e4a10b50932c4266ac84599250a4225e19a6589494d2b2508a9a268688e88a8553242d45d5155644994714746c325635249b5b45142b28e8458963a84a85084d9661660d64d87f11625ab24c84544a9475249d8d90a293e19c8a88712a5091a0691424a9621321660c1067364458792cc995642d45989515a32d1d09c8aa88d4845aab21424a96213218216a4cab21968e80c64c9662ecd95f45d08d2f632c2c44a89c9664544744c890962b984595a2d83889911a878588589661624692e4985353112a2ea5a44aa360e21e453415d3b23a4aa1213e2cc5095712a9989ba7219a1e45ccb8a7a26e474950995542344a891534590a10a13350d2942c45045ec5ed214f44f5752542550d23a29a13d3349523a434a54ad494a44793709d2ec2ecd909d6043326c94a09b43d5727627612e22c4da6e55c43ca4a564aa8a1492765697d0baa92a0887ab2182182ac9428a85885899611a4cc9794214a212484a15cc47497a761169baaa64a8623a2b44a8b52aa284284b108d0cb3044e8b514213921a5984a9560961648696a4c85a85aa4258ab215612a2e659832cc155428aa496a434990d91361b223a5a9322b41e45a942be86689516a095264d95041424c8ad16aa384e559159514909622e855557196145305494a428a6592923a19686850aca55c6c93b29432ca489081dd555244848b15428a2aa1a27a3a8508505492b455a2a21a0f23b94a2fa2ea5f4455595ec454891494345f45f4d9276a294123a26c9532527))))))
(br 129
(br 116
(k 9 16 0x8f8fe22647c8914d14d47d8d0aa89b2be4d49356c47d4705ca6a204528bd25a534c502949aada4ecad09335c62a7a14a26a236529ae27cd90890ab5644dd3504e472ab258a7a2725245e93510211e57cbd82fd592e24853756c4d42d56546c2444786694a2051f17d2ca5c8488ac9ca9e98a0a53144f4d706297a9c827c772b62fc9ea6a6ca4a11a172b289112129456454d4d0e54f415a4a8409cab6a3e18a10727aaf8c5234d94242b29693518e2c40c14b49c96231cb0a8e0c14dcbe8c74f45c47293514129a4d4ac97a1ca408729920c14d44a8b52c449a3e1392ac488b30ab13524a4896224a5042d53527cd908108117a23c58a6e62a322b632c5f896a0e47c47c9885688d5b441d3b2be1612353d081234a3855ac6c988d99a11a24ca10814ec2e4995245855705081dcd93048d102ac8365610ab56498a7e9a8698a493703fa6eb886c9820fe98a6ab284e5370a38635a5350911352b46b8a111b5954909112e24c4789b2ae9889f8a4a469287283f97224559047ab224a72aa628e46c468d32a69d96224a26215529246ae2b681fd6d276c489289ca924dd5f0935f42d29b9310ad1fd350839724dc26c9f15e46cc532515)
(k 9 14 0x6c93514547c5053707947cd908d325150b323a22a5151f52428a8f84e86c96623ebaa2a3f8455070c94dc364838838468b34dd1557c1372cd154d44d51f4844e45d48e848ac24e4d91071722729b88f484c5099862ab65986c89d32c3148ea3e0b93149ea429882e4c549436441d1504a921294584489592f441c3b992474c50c516617ca289c91e1dc8d47c324cb2621b22aa3f93d22a19262a6e1722048e84697a24264a0eb6a1204eaca2e4c505653726a9e8b911d2caa29620c931458ab61920fe56d371352cc8e89b9234f4d902c4812b49c89f0b1264ac827c9c9662e683a6a20e4d4c90be95959cb08cb475330b114d14510e588932b455d352b228a4fc52cc747418aa69652b218a4c93523a488a595913556cab89fa9a64a3e8c85889ea2a47c474a089ca3e28292892915564b904da82474b091309b23e3152532447c2b2629392c41ae5c8594b90ab4cca396247d1d05fb2226c26d3d09b564594ab85cab654c9c85f8b9564b113919656c5c5370bf2ea46cc50b91dc9a9928a84cd7b1261723a982988a28b909d94544c2651f24c16117e999264dc5cab60aba968f8cd2b2a383f8934f44f4282b293d0b09ae9a9322825c51f09aa666493a13e15926a2b29b88f2d499055d812644f5252624e41e5612e4c54642645646491d0af5c49898a069a82568a51192e44e84089d234274c547c26e4c88e9372444089e8815843253115347d15424e5))
(br 117
(br 132
(k 9 16 0x4845d92a34a6c850aea0d912228575141139285651d456491a522522bc2b69089547c23e56926107484bb5545948693a2e2296a0840a1a1764a4a115b48447d3d13d41c47c485414dd4511d19226e94a2a2a612123cb2ab60d927c43a563643591513a2aa5da5624c479062560d6b9a6e0c93640912944a9b22fa8a83a483262a49554ac498fe32d5f047d5509e9924a84f56d51423ea2a52468a51c412a2ccb28a58b33641ad150bb1dc1ac9489d1762cd6f0771fc4b5474ac4ec4549e8ee0ee1151dcd913a25652c6b60496a6e12a0ee21a599b2b984848e85c89525c52a7a48c4f42048712a9583aa621424842853d2b29b9c65b84a8649765d4204254995944745142ac95324d905c90223a594751452ca4c83051d13a4a84e8953251f0c915a2e44ea7a8c88e8479921d21e4a516e2e411e649212842849929215e38c3a45291eb88244c90349429489d23a2641e41e53d1d2244a529215e2c2908479d2b889e8772dc8b1614342dc03da8a9bab24b44dd0d27a528e9052ab24c8284a513924498aca24211ab08e9161324488309328e92a1492441d252ae24842644884894a23412a48a1a485590a59323a452a821720f24ca525983b8a109120c2848b0fe1424385092925c468ac92a24c1e49904ba8e5c832c4e4775849583b8cb504504830959591dc2549728415c86922528529411315f44e5591414acb32f4c5)
(k 8 18 0x2522aa90ab62ac4846ca3a2721b2585152542c54511d1154e4454ab9654a445446c834842c4cb07491d4ac908d6af8a2874a72304949414342767193d0c12824e4c90b111f455210239625c92921a1734cc4a4b1129122484b0a2a1dc4ccad8d674a6a1920b14a51d05294512a2c51d2b69089c92158412a6c89b8b1484484b9272ac88a92119224258a821610bb564d94342b22c51525a23a2c5390588a52042e5614a41026c8b526aa084a8af2b614a64a427498a3025b4ba9871924d4a0a66b292d27a5851d11f27a20d390ab66d6714513328a55d675fc514ab855ab2c5814123cab17f366419594cc2ac9daaebb81069992d2b261d6717513b4b55760c2caa2af62ae20c55a7e13b5642ce9993f21aa494d13555d7309c8ac992bb8bb3165ec4cd734dcaf86053f09a992ba96917f55c5345952917f5649aa5a12d3258d1291022ec2ecb126aa282ea9e941324a68c528a4d52156d19))
(k 9 16 0x47c56d214a459494a722ca8da864b4554214a516a4d8468aa89b25a94a662fa2c24854704db02484c9091095305594543029485650d12a969390a548415a40a2a698559752764a44b49caca8c88a8aa8b1a2aad889a5a2529c845486a6a50c0d359d6d286c58ada329989c836a5256c56c8fa42458555210c923a8a8a0a664d51b13305b4553b24c4d43682551d26a28e8d8ac91d4b4c1099a5a9489a9190ee5a83487712e20424c4a5630955645f163067564a108d1374d53b454b112d08123a588454b119a4e5292321024556108516aa081e4a515b27c4094709715e64a420b11922343486d26a9c8aca2a4898a25a25a948315292729991b05297a9e86ba4214d2344c92916a8682c48d16d0a11022b64fa86948c54542329d91b2be4ac564a49411154e44e4a52ae1169f84fa4246543096a82564409213151d364184122868bd102255650a53942953d11e31c29a2045049912b2dce50a595a4ac5e92a1a621a34d6510d1062e543294558fe1561222b49f92a286434b291d27a5282954d1224849e9ca4481b4a102e87f304304930771262929d9021264ec914751504a97a27a4682bcbd1664789108f264484ad88f13717a9e848aca5285e85788913224252a82282b2a362821224c972628558a395e24415b50c9d9472462454d1194b49517147428e2249ea861025b8a18958fe0ee5ba3a27a9394a15e2625289591d0a0a7a5289112a9b88f13e11e968b931426460447559204304475592351536509)))))))
(br 100
(br 123
(br 113
(br 85
(k 9 17 0x23c5850d023d774654527a2848a811e80ab654cb190e2d621c3bd530a2a324a4a4ac628e232504911295846b2c25d5332725248a89559c11f292255195150d10d10d20c4589549d1d048a3ab08819822c4aba3247c244475454349088ea023e84383e8a0a3e8ea7609e83a89627a7294546413aa28658a13950d2448a9354c40d24789c94d25a4ec8e89da7a4a84889609d2543f8aa1022547d0ce88f25487021c9d4642844e9de4f421c9513d23e9da8a2762dd154242440d6a290a1d425a8c94d1291329e9ca0b09ca8c93d1414ec909491212149891f1214b51d0a142425c93a2a5c872894ac626648cb1a6a1414d44b13521c20635827c7d11e13e0d65c83a8e523d7712c23c3e90e28a2149a8e20375dc8092a1351ca3f87290a11e2c84288f1523888712f16227c7d06b2556346423a9a88f0e29d89e8458a28fe455491b24b49d89e9010fa43a4e6683891d2e258421abba72276a089892d23a5052911d2829a84b48e886a824c4ef24e848106548938fe6c90928a08736535404a5)
(br 95
(k 8 13 0x35906424a90b60fa424bb0e622a2649d92a33472866a6a548549763181f48e85c92e318912c408b2a4588c612d22cab97220c3f03e88f8aa9191f51d2c466909132498778cd10950c335352b424418d1d08ea1a98831848a3aa08469351528088e93b2722728692628618c5d8cb27627649a125282e43f88f18c3348495210d23a404a08fe52850c9a8ef0fe529260cd554ad12c0e64b88f83592b25d09046941276358732e412d4245ca564182348e8b1a828491b24cb7)
(k 9 18 0xa98548ce07d20c84844c8310922649c7706923ca108f2c40b6ab94a2b82542551d16c9688a88a9061068c90927444c93893a2a4843150948c25a93890a02276848912a450424509252404a521c0988e65244b0570da0ee6289aa32524425152ec41a4622a21c528b925a0a54255712c8988720c5545c8a484ea32918b117a2466c93b1cc5249d8c69582e439aae0b91cc6ca5654c54d031132ae36442444c77b16968a18e65242f4898b926a8ca4621c8b0aba262e46b0a1a2a18a8e9010628b92263582e53b18d6b2b620c40448d1921a2268e916b993e2560ee2b40ecb91cc142225492063648b073226418424a90ad1a42a4a11b21dc212a28e522a12145543121464b91ac9709d8be2ec276276468d613e0e68686ca0208361c4b8d6958284832ed1309505b0e60fe3e9322564183993e2565048a91f25d1d11512e0a90fe418ab87348c364974ac20c4f8a913a25854ca112e25425c8716c21c3585b11508d0e6a28a0a424ba7628a27cbb4244ac4e83947f1064ec6b06914220c4547325c2422428e88d1ac2588e9064284284fa5a319725b8898398a182dd0923a4b8d61de91ad622622d7b0b623a4545cc2f96e0d62dc1125b8c1152295410b64b88491516e91a7646c930a909391652873047152294394588732121062c4a523c630a912c2364188f1225d80e656ae62c4548418a1162488a524c2a4528910a94248e88e95a4b8524514b12744989513223a2d8a090624e5089717a2c249c49d132125686c82ba122768e88ea5a23a4057314525ca521ccb)))
(br 101
(k 9 18 0xb09451622354308d08f49c578b99434242051d20c25c3b9354ec514a0840a3a4a42ec9d09d0611cc4788c91d2044d4772c403b8e6a288f4041cd291454748d44c27423545236818a08ad16210d44c4bc58858a262a858a7616248a6a0730bf10639491274204ad464464a0a120e624499846cad4d4434a5474214274a511e424a90514730588e68e90d44c5149103b8d91528090d23a5291a4987290d2121f423c3b893242528434399414f4454690912828c91ea18770a088d434464614aaa82478504d92744351d44c8184f4478d20ea8c81a4494ac81846919274832bca28122478d921a46caf1266088484c8868d92748e88d2bc474a5083126a297e08d10e127234af0438af49cc088aaf6a0a865d84588f0930af23d291211195148104c5015148c93a047a268092b232b784492b2be8d962318548b9a4e11a14208324c25a62425770a197320d271212124b89091652854841893a961ca48484845a8aa188da06528be04292126aa29092947309308d2842948b0459412949704693a5d8318529262423648b2a41169488f2c5131770a522c2949308994a4b88997611a398459628e88082952120228a58a2645411a58a3a16262852a120661162ec630bb20d2721c0332a4af939256141424584a0a1a24e94819aaea5a2656c0cc23c22d2910c22a3448f17e3186888b17e39a862868d85ac7124e2ee4783991a12e25a660da4249096140caf15c10d1f441817e358674748510925404915c832765295221c2e68e8871544c424e5dd4b20615e95ae64ec630e524c3982ea5289524e8e895a1a5148a8e20408ea2fa21a3aa6640d7514b131122998be8af4744749313140c439ca0ea4244392a16b08f4cd7d10ea2a32193474122254408731611f51d13d295331334ec989274d4ab)
(br 93
(k 8 14 0x4c424cbf1412622bc2625788f2450d20225a08354cef4742bc98a4227a5243bd5b0bf1ac08ec381268aa825fa869d85154347c20c405571090358912acaf08323e4389f58c15c318ee1062322dc504ef2ae5585b8ef54c730a992720cab8bda124ec2764fa8aa18418938348a4a82b1956106a18a292d2a63197e95895857a3e11f5051908c8a962498821c4fa321728a88aa1246d4323c47c162a2a3248424c18aa2a56848ee1272769e8a285ca2a958515194c44c51f04993b515092fd2312d1dc8ca462bc48c671de15e2d84089d11e19c8309d0e60ee13c8b21a23cbf04e8ee6241dc4e9023122384b51923c3590e08e24c9185894527a4784789d2fc3308f272a990d2463b8988a911e2c52d10d2024e85297a07723c23cbf0e61acaf0af1092423b90113d23ca10a911a50c7788f17e22c9315c28a142868950492a4830832044e8468d65b8c093b25a21211e8ca46246af854d5f3bc0cc6b27d13)
(br 85
(k 9 16 0xcb8488d928aa09150a2a82948272ab91d0bd515672febe94b09695715e8e89114516e5c84d47328a4fa660ea214728af0c60c65c8ab88ea66254b703e8c6549155cc51412ac588ca8a818a29262dc9d8a947c2dc438a515227a9a89a9032bc1b24f8454af54ca28399221ca24e8a9720c684840527294465290851ca514424911092942bcb913121293a8215e4cc94848b0215e294d91532c6a483948522a134948a926a12252aae26a2a45ba3e8ea56418364830b71731fc930b395b2dca4899a6a398388419525788c86c8c64d4735049aac655c7306b2bd1d4cc18c5bae622c1cd5312d4c4528b9212a08514a5ac65cc5ba3a2da2bd5320d2b0334988d2172a0a3219a74874a2a0b95148aa129183f82146c89e1b23f9062e62e641a6626291a4e2b646c584939535cc58c919534ad3b14917f26223ab088eaea2eac09592625054559c2fea2ada312474a09ca1454cc9f94b4b519175131294464e52a48a93540cbf1150af4645144653d25a4248aa3e17549d1b23c2c24f4a09450835245856313d5cd1d0505734eca29311069095b153296534a49452b68682950925a212b98cb973464948489092a618554ca508fac63643a4988d923ea9a3a296949060a2a124b5311d231a561411352bc1a4b913d14923ea2aee1725885cd272624fa323a43a53b48cef)
(k 8 16 0x10e5c82e454c54c4658b22c2e484a964f91b20c23641926a184186b0fe212a1880a364c4514a1a6a13a584588af464404358b39451d24054b1351cc22aa188b4ec6306b0a513a2e48311b2bc14a418e62b97e27227c26a11a66a9611626a4195e2d84791d08b27c4e8a109715e274ad0911552bc474e512a548d609d11a514948b98e61a22550d1ac4196e0be1ac3b85b8ef13e28a3589a8ee398778b70b74248112123d3b03b9161ac274a990632e56c5844188485ca324e82e48913a315451ac16c7727d0301cc4316e15e2dc4f09309c0fa498660b1514b08b90fc4b8af1cc4e92917243454d7b11e52c6322c95824c8b16c08124cad8b622c832fd13)))))
(br 119
(br 132
(k 9 18 0x1b29e92908312f23eb1929098a7a4a48faa69589493d24c48468890a0e15624c93a7a2fc2869095e09b92f27d5b0c187311e9ba8613a5f8ad95613750c358c60af1cc24d430c6a9a762a64183f83fa862862869e8e613d54c830632fc50d2f11f15956d634acbb11b1472ec94936013ead8b657c26cbf24c26c8314518a45a5212612a514730a293622d2906b27c6293a25e54c20c5f89497b57c54d5b15c1249096e2be28a4852d27c9d9761260a12ec5b85d906a282eca509325462a7a25e4a50d0a088d2524990d22cd902dae620c4594b12e8fa261562dc262a993e156a284a94506b12a9e94727420d2904b55314a2a6a288ea76399762728f8b998a1313642ac5793b4f43652912927a4e8c61614a454d310ab4bc4f53b15b25e25e988a289d0ab25452a7a2aa948e6262a389785d92a4a49f1294e45ec55a3e4984f4d902753d60cb712f2ec21d5b1872a655c55ca9af6498a293d3144f45da7228252c9ca3e1265145d8498bb4b49f44ceb15709e848aee4a8e513b1ca515210952946913d1315ec515392ea4355306912a12a2a6a29522a64e818a9eaf62f62754d1375148691a1422645549d1ccb709309526c39423e9e92a27aba89e90e2b69090d2ad4109116e2944da3a12615612a6c87714224da728a16e8692e09e92a4ecb692d18932a5654518a3484a8869562e417499055155254ad5043141dd5513d18a909290ad06b5ed4521a4681cd3b25a5289689ca7615a6ca3a5f82ac4845728a508508ee1531d4a09210b73145288ea8a968484a10ab254174a53642ac4788347cbb09098a25244c388ad19a9493924c4a8568629429092b0c51dc55aae2624e856c4e94a5142564398a2552d0a50975344a92d09d554a282453731455a7617628a568484bb2564a89088731426e4a9212acd927ce3)
(k 9 16 0x11309317638c44c44cbb2e438ccd1d6908668968bb1269d94b0ab48c4b4a589f272898a592d0ad9c64f9d627a1629a97d13d126a0a668c889893232136668ab04f9d2232969392a6272484ab3ad2909d9c624c38d6f18a2c2948d90e32761ca4ecab1134a539071a862862ec57ad62ac5245792d2e657ceb4840fe286418419265d8949362525584d9c68da3a17626249846c6088ca5a5da6652c46ca4a8611623c3988e9269d85da561d216e54c948e628e4a47488e91b4f456c9e929464933ac22c49a4607f17e2c4568b192e23649a3a15210e5888f4644d8ac935058a32a28a28c54e44752d048a3a4a89185ca8656d21058a3a9284e8b1962484cd06b10e12c4855b1251624a49b3949f38d0f15b0d909c9b25d81362fc4f9762e2504509269c94b24e9489c84997652d1f44c1ac1ac579121dc5f8968aa95e0b717e56c9312f2751326c27c26c6744c5b85720c26d0f09b4dc1825051360c5842bcc12fc24c4fa5e5da6612d22d2311f08946c948bb2ac4bc24e979220914c4bf0912542ac2a497a622944a93613628252a8a05597a47c9129223e728a29b28e85b89690625c09730e5bad63585bab616c152969162fc2ae5b95b0b754c4f9768980771749f09b494528572a4cd38d0d))
(br 117
(br 129
(k 8 14 0x1524dc5151f11f2754523e9691f2742a4951551c63aada36451c9b38c25eb6a261c69891338c52955156998a2a3e8e8205332b64dd5f02c51f38d350449364d4e90e349420e4f8558d913a2c42ac950c70cc95a4f85f49d2e4548ab5141724f8b11569aa6612111d2544dd3528a55a3e13e2ce2ceac9571629985149aaae3e84fca0b16ad82c49f2662b6a2a622ae21c55c8b12e24d1f38d190b689719646824283abe4f84e8b92bc5585885694141c41cb906313e9289989b9492847489b9332828395626e2acaf0ab13e56c978498ab5ec5ed534c49b1370e315b2b4aba621d2838ac94928a55d1f4d51503b9961164484553708d5844e95e41c7185792626cc5)
(br 132
(k 9 18 0xc27185d92944c3f8468bd28e1369492611a25254a3e25e48489840a326c8a583655f08d2a48c8b744c9d05b81b4b744c23455ada71826caf88d44cbb04e9c68c82dd312261768c9b21722b455a3e0bb26c5b4608ad38c2569489483693a7196e15a8faaa2a8475610969c61c66585e97636424c9d6244c5394f411a262464ad1426caea1071c62ad6d05088d262204e32dc4f48fa425c46885349d2eaa0af614216ea08d16242e44b4bb5b42ec572ee1c609338d730b74b49daa6aa82ec898b9a7a32d550813655f0e315a8c8ea11928e4e8ada9a47444d4509d0b74b45151913e2348e9c615625e4ea3e1520d20e6a993a4bc31d1d11a13a3f851d8309b54c306898d625e98976176176c488d06932c5583593611a1749c96e29a8c9c69e82b4af83ba324f841c9f1834b49e97629a559b24a85487909b15294851c49a0e4ac9b9132ec44c8393d36451c55c9b23a718ac8b9aaa8f94a15a4f457827d571961564989589f14526e4f55313723454d2f5b49b057aaa4bc54d3712f4c44982723f88d5cd3d13748d5f04da5627a5c4a0937262718d72dd1508f0a0a7a21c97843a3a658bd1720659c624c91ac210e10e548e20e32a4a09311422f5392ec1dc23c9324657820c4a9761fc32ca91320cb2ec9d0504cb2a45c91e1961ac4995e15e2263087196148448857a622e48b0a51262bc838e325c570254771ac4b89b2a63064585da46161274932dcc5)
(k 8 15 0x183226085554554a519a9489689494a2542553d2c415a2955f1526c8588934d424cc512947c2aa9f84d52151c26eb6a5a4eca989ea3626a9c85d98a7189091a27c54d3957c5054916d4a42bcaf9415641211a45e92d15324d5f62415357d8115326658857c99a92908b3a824d81e5211534e461d295ec3024891f175095524589a24a447d211672925ccada822922be9c9412426ba6a15f24c7198a8a89e89309315e27c8d0932264844b4aa9154a44848a84ea92a9849a664d8a08c10934842c5154d4629d222a0609523451d18a9c94926a50490a4a12d2049c84a8ad1529089c9221254fc44d4b11f4e452d3507513a9986c9214f5410309390972e53513525414d255212725d53d159314b1024d6b2e69f855a6e4ec38d390c752d1d0d90adaae4ece31671354b53314d27e4952927d19)))
(br 116
(k 8 15 0x2462469a821889899962319361292562269993650c9d8d625226a558559623989484e95641813e2d8734855b2964e5130d74cc26d1d1234ec8a9261152528e93b11d26c4a44758115ea18c546c12e3988f18e0d64e835a1a2523344a49f182274214c70c72540aa60a1a4d82bd1518252cab05089326c6292715e4ed1b031a421dc9a8bf13e15724e4ccaf1364e89089f314214a509f2c42c44f8a1a2a4d4c115665a020cd262999470578a54cc4e8c50c547d4d14a4646396912230466ab64cc8fa6a23247c9a84f98a26a58a5a04397e31c65a3e26c55a4a0bf3344183f9312ac27c4c4c715e27e0fe4bd312ac4c51b0ab5f49b09f15b26ccb08323624cbe93735c0b118c1fc9f26c8d83f8852acb901ccaf2fa31c559261dc6b9374ed151410af262aa8c51131554c49d8aaada3152107312131d3509b9ae524276a4ada15eac84d84d90a2c446cc50ab254bea624d51540503)
(br 114
(k 8 14 0x9dab23348984d97b60c26c5898a26232d1f11f058a6260c8f9c62246289882e69893e2ace31135a44c5610cb47d33474314266a19c644c2c455a6247c0fe4f8af15692a7211d11d50c5c849aaaa08475415a4b68a0826d2506b50cb956417271a760b115926e4f93646c979225e8cd27c4b8a138c54c8d9261366589b8b92bc62ca98cb09b4dc136174cd38cab4c515020cb91131724093e13624c558989412753305c892935274474890b931444cbd27c282548b92fc51c4a8a2947334474a3ace559c61728fa3226209d32c57a3e26ca384f9262ac2e44dcaf1561569c9594542f64e46595224c20c9f13617e6284dc9f2e451cab38d09)
(br 128
(br 82
(k 8 16 0x14d24e28289955065a4e94826694aaa98898927434214174898871624344a93610ea186648549c214ab94d2aa25d3f32c4989fb024ec27c4c4cb40c32d1b2a54510309b1a42a49315615c26c9f11a31a5d4a689eaaaa18bd8c74742844f4aa9964ec8ea4e15650c9d89f843a8654a8a8482fca907f2825584a8a926c0f2568a927c1e42e24f93b2b427ca950ccd0acb32154b18a0a7e9a8548849311352a49f0a910e6582a56d24e50c9aa7a29a50c4c56d26a4f450d6114d214bb056a6a8e820ca92acd9)
(k 9 20 0x242112274a088b156a28aaa7a06d2ec568ab45413a2c92a1169a8079484ad1b24542b4c11671625f90e06593b50d2122a4f89b8952ec5144382ea4f8fa6c846c7d24cb708724226a8a90d24e55a3a10a9889085485b555484850c10c12922a8979532a40ba9790a4f5450ea05d214388750f21564e8a495a8a85243ba2a142aa895044a924288a99619b32c558a131ea282f8418ee12a43aae938558771260ee6084a8a18a293e2ad492142144ccbb162304cb1150a195a4a95528a156608b140d1d26c23428a32c484a29165493e1966084f8832ec27c9d85889f32c630b124c11a3589f0832ec3b89d8c62764996e19624c514254a2aae0c11dd212dc21a499522ea2a44a89fa8a1523c93e4d85093b2ae16e32c9d9570caa7660cab849996a2a7e0ad5145f96940c2ae5b9453644fcac89a89b13f5b55513f5344f49a94d28aad8a69450b73053b09b13b5344f9451452c5574847309d9454849584f52116eab8a926a08b32d2721d1305b9421824d89f13b2ec5f89595b286474a092944c8c95928611a54d2b55c2b444c730fa27cd90bf1522acaca060d12dc54a7616e0da56820cb70bf5b44d91a2ae54a4215a2344f90ea284ec734f421c5687917e0a1514b75d455410d5d4b72841a4ad10d2ac751190a91572dc4d8aca4ed386385b97618c5f8730b726c4849312b06b504ab5ec2765b89d8a695a5546b13614d3648e9762ac9f11d4349505088d1761a256a7a2ac09f50cad1561674ecaa8a12dc9512b2762dc9390e0e65fa2a84810e5689d1266392712712b2548a850a1a558609362342542244586d0632144ec4d86b25412c22d531fd431560854fc4ea322349f03b89b11aa29552c424ca28558498ab2557b13f27c5ed552a4cd))
(k 9 16 0x15a9783ca421566084d8ab17e488870c71314bc27cac8970632fd3b0bf25e8d84389f26c21c5f956484b90ad0e626c2b41cc3c93656c4dc56a764f89318214906324c24c9d0fea188d2fc5ec9a89b84da624f9566685f84d97208f99abb9560cd4d45584e9352e4a685ca4aa084888719a2725c89b196588484164a9122898514a926c1524d47d12a668899212f45585888998a484245252e49f46412e9d8931312862c44545890e03592e58ad61724c8a52fc0c69f91608aa866bcb119a2444d4b907115a8a8c5173122232c397ab58d628e4593e25a1e4484ad10e1064f8c518229443cb126c0ad50cbf46c2b2316b4a7e59c8f82fd15136a185ac9f096998468244b126d4732c36447c8716127658c21d474645dd6d0874544bc8c9631fc29a22aa993f25ec588726cab47426e4d8cb06590e24d431452e42745c8951215149f093142608898952a426c26d7b1965285549f119242ac84fa5a474c50ad95a2aa468a9143294234c51414b447d1d2fc23e4749511f514529560ad27cac856c9d97e2841ac9f09f32c4c49b2b2a1850cbf234558c545509)))))))
(br 91
(br 123
(br 113
(br 92
(k 8 17 0x4b9021d82591d04b15548c7312e438d308e8732764e4a0aaa13a24e418a14f44e5430834c421c264832aa318a086314120c9746c1fc6c8234d15149c92d26655c27c3f8d948c25cbf023a1dacecd92305f54c3d48f8d912c2655720c27c429310b3a3a6c8aa9ea14525d3b0972662fd4318d2b14516307d5146c92726655c2b0fe129282aa93923a8d9661210f12b4454789092b2b591a1e20fe7288f9e22049490a8e8ac9294548483fa824c8a093a08aa561d4d31065084cd130a920c9f08e90e9d834559072a9a464395591a44248e93208d4748d8995041a4a091d0d12352925c6b06d0a2aca1e29990a48411c41aae252484a10854b49b06b11d36447cf11451b23c4672324c43189b0811ca18c9d92e20c10e4b89b09b18c2348330411a294409062123d46727212e7295217a1275144c5631214cc3953d0994e46913d2564692f09711aa0847c6b1424385353327212b49d410b35151d1fcab)
(br 82
(k 8 17 0x21c4a9564ecf11392a40fe5089d83da3ea28a925a8487a84691d132515291411fcab0e60e68d8204851292247b07b2368e9e223e9c83d83992e5883d85b1568483d9012124e4558734ecbf0f116a5d884897059a123f83f93a6282644288707b0ad21d2915278825446c7f3c5392f44c44352909914324e2ca9891b4a45493b3c42aaa293b40428a27c731521fd090a90fe46c9d89b4e4d109709f23a20c849011ec4ec4b09190625d2b12312720d1b0688fe1cc438970a18e69d8598f6474408b61e21ecbd0b32acd9)
(k 9 18 0x2c62ac504a1a5615620c58ab612a0fa548419322f8a39652762caa195b5141265884fa622f449a3227e8f88fa724c44a5552e64ecc124227624d0104b9662764f88d162264d911f0951264ec4e455a3e608609211626286c9212b417a35835a3e46c4ac9d98a4c90e8e84b54d26a4e44cd3d054c7d4743046ca020469a605f254bf4cc918b1aa64f56b1010d925c5f83e906ad8f62024749c8998a988d3c48e8d90614e47b08092e35a7613a11a609630a14b49c93309736411934480a8a4e4968d92ae12e9d8d62b658c48d5723a54c8309d8d9514365392664b4a98c69580bc7b04e8f623878a4609a9423989510e4189193e5da2614d4cc5093d2725042853f0c113d285310304990854a565162505270830c12e62c455a6249816cb125296828a464464f12144c901162b2858d3f0b649a3a4d8a192b1754ec6c89b09da8a23e285150c12544ecc510d36425454aca4c8184d113a1362ccc115211f126608a29a24a8a289913e6ca9a11a2824a8990991d41822ed414548115722a4f49c8106aa91a11f5548130430565040aca3444486091a1652848f89f12e4b44daaa3a855d552b45481d5652640ad3448d2ca265454a415625c3049547c3053b0c504a9829d9324b41a45f95a09f314608ad3651d42404b24c24c9486c8e68d85887316c2144649d16a1025048c9322a46b15b23a3f8a395b20c0371ac3193a21451ca90634ecab2fc10e1fcf10870f11fd291124644c85d87f0958fe2243395624ca92f42a42ae485591a46c94509d07525c3949b1662324aa8210226c4aa9a27a23e50c59a8240427a9185f5152325052b136ac878901119142728d94d43944d4aca025052f2641362cc8513227e26481099364448a392a4651d09b1121f426c5d91f2aa438b309b236394930e65885092112a112a08a911d2642644a893464bd304f5)))
(br 105
(br 95
(k 8 14 0x20c1eca50419724746b0fa13a3983e91612a20c224a90612644e85889d0da4848b095a8a484734b4a99432ce398a9ac65eca584748b0e631658d2b12c58cc58d617b294398f68f82582c5450b14848b0be23a1d80c27888144c7b0a291628a4041f86925c734ec0d1214a51324ec2c48b16c07312c971151ac458528f60733c4848a94742a41ac9901b46b2422592e0d615a468a506b2647f2e4bd0ac90d28a474cd04599a39866a6215a47452d6342447c425434ec93)
(k 9 18 0x10d28a28a5c8868848b95944b1451cc2e56316f21c4b493aa61a2504a29414648a97a266968748b5a4e43931074a5a25a5c89497a8e89684aa3a66851425cd12825ea123586692714a10220c224a54b45f02f835a8a848a994a0811323587307617cb92849d84f4a50949764aca105da5a4ac458d208b2e45d8548f61f43990a0ea25a2a4811290692d69693210a1e24a8a94744a48d0428c65ad7308d2d64a44a47b2844343495a8c9210f121ca084b8aa95a2644aa3a24e3d8a2a120f63e85156b1ccbd1ac4a439883073106234850870d62c439a5a1ec5f0970f69da2605088ca8a4c4a097217a514a0a1249c1a42342f42f4ad594234b2942b594144c6b12611a54c60c176c184b14a42842aa6b289320c9da8613d1132a69682e52d52c4554309ea2a2269c94b1fd8d1420d60f64f52d13159ca185e8b92a69585eae612b2e48993d285331670bd113474465592122b2424a10bd49d6b4844a4898a5084a522568a84b8da1724586052922a54c7f03f9729e97a0f12f48c82523597a4652b2141165884d0b92749e9094b5452cc1949597304187d28a2525156312d0912b11528a55450c418b358c90a123984ad632962f8a0a760814242ac84ac64ed311291764ac9c82f8a994320ca5a1231617641a620e68e8424b30f10f15148358c9d94a07309352d8b06b2ac62c8b0958be2321a2a58d6119246a28e6b193b3342ce3581ac5f1451cc5149191523a5cd634acaa82f8258d61196356352c2ca399164ecb901ec835ec0cc2c64e4a51091f47b116a584187b2ec1cd3b44d1f))
(br 93
(k 8 16 0x156066898529430528af50daf11d10e256578234d11cd97052aa6142b1afe2c649c2bd43212b385083da5254cb29426887892a2d4234ad08d10254860a3a10252a2641833639a26162a18930634ac5ec4fd6315760c2bc3489350c50d1b2b64183048316c9b00da1e24a982578ad1312a422ca5087204832762ad1f07306095618c4da561534ac8308324c2bc2827a906a182a61a47b0fa1ac2847313a238931530cc28254c8681b4c14a48d12909b5048112b4d4564a523a03755ca2823aa63d9068981ccab4ecef)
(br 89
(br 137
(k 9 17 0x1b212aad8a911a24c344a103b07f0dc3393e28a0a559cb09b232e8f95b0ad94a78ac627a4648093a13e4047306c85f8f68081cc3f2b45143f85f9b255caf8a991d11c2ae54c471ec4bb1652c314398b39612aa5c880ab6418554c519c8b07520216233880aa60551b2808584aa97e48d3912319c7b0730ce5684f4b08f611a2aa4596127a5fa3a12d4cca29232a655c9f14525c1ec1ec750ce1725851d10d23a3c42f5611eaaa8ad1972ae4fa96b5862c4703c51d5ac8f94125c344830c5172274d927aa087b1ea2b41d44099a1326885093e16b23a5c834a121f4bd0cd1a21729c8f121246a962d625c731ac3d4ab9412b611d4ccab8932b6af89492d0ad23a27d4514213eab93352c2ae808869291d4bf0f525c9b0bd06b4cc2e25654b2ea282b093d2d62c24355b09c916a99b206722c59ca98e64cc4fa5a18b2a6a593910a0e61acbd24e4cc508fe06722c2c425c8123a2b422c9914a6c896b1e0ad1fc3589f16311a4b8669167a85ad8717e04c9eacba460a53648516b30e59d2d2a6398689420d612e2545089f1fc4597aa282fc1b8e6116238c48be1190cc6b55c55c238bf0bf1cc4b8a126d2b)
(br 145
(k 7 14 0x4e44c5633c427a8c94525a12b3a529163454cd0aa93d295271324646c89492b2b4a09550ce3983fa4e15a0fe2352b0ad2ac184938ceb186c89398205f34460aa61a22a48d20c5549389489d0b69593e7a817c4ca564e41ccab0730ea4ac8b11b11b14d56d632aa28a3652b11641858c7327cb91730b617a4a458d410c113a17c4fa8a9587b02687e11c8b14b49d09)
(br 141
(k 7 12 0x4a44c40ce4d926999271421423f88e89c8f12e4bd1291293c4809ea2822c4f51062b4c091d0d140496a5217a305395143d41ed010bd475211450a0a026685290149c1cc4988b12b2651d10d08b474b91290ca25e959351621315351d3d4d9)
(br 153
(k 8 14 0x40ac61824d826d633c455c55cc113d2f49691f1b2558214a50a52f4214529b226c7304d94b474ad818a8ca3ab186092d27226d2b13d0850a53651d2acb90c125cd9474ab17223a7489e97d4642ad351554a44ac4da1a23a4652d3340ab2f44e85f2e40972f4b923e398608c791f2e56304297a10a8f92d13a528958a511d52cad8ab0b192b25c5883994a2744f9726c842835a7e1ccac91f1592529699a25a2323c48090a23a49936a282fc9312d66c5084054113d1728e95654c12c554abb3614558ca1a8229a232a09562c6a9a5616209b5043d8b12a652ab6988788c107f2e414a4188ea9611927c7b09f2740f6529566c85c94226d27)
(k 9 19 0x8b15352c4b11f0504bd13a25b1e11947cab07f0b917f6249713e0fe468b11067a86086b2856325a1092f41fcc11621025c9810f5182604850bd0bd3d4aa8b12841727aa320c116b344f50c1282464bd63c56ca993d4b42c6d995347c7308519a19a588c110913d5652d1424d8a9835956b58fe9c8b927a50c558a191d0dc5ac47131094a12c4aa62fa9a9191cc182418a90bf2742e24685c9323584193e1822d8960bf1cc0b6c5ad60664196309616253494aa62f8344851821192146089d0dc158a28ab272b18428c1232398aca864d82382f44709d2fc730b126c3f916ab85e94b1194b4c7a4e0fe45411c4fa5a2622527a89e92914a5550923a465570c59322e4608a91091ea2123d58b262474a08da52c4b04b9723d41ea3999a4245f0a5a3e19a424f50cd286ab8aaa2ab189c88b0b9464a187a91d2822c46d26c4b4a085c87f1a25e83f9569386089791d2822e4a9a3e2aec08b1068a522c4264c13d412eb18688b0a12464731825e8399531a29685052d49d4563411696896961262424a99431314e49a94105ad8711955ca9b662cea1a8a3994b01fcf552c8485ca721ea9a8534b90e655d1d0358661723184b8831721063987d12d450f528a52d530b90a55041024b87f474214990b920c1fd2f2a655ac62821ea2c54b2121021d42e4b126a4e87a95228420ca510904b58c529322f84c8bf2e61731fd4b0a521a2048303f94a264ab49cd9)))))
(br 85
(k 9 15 0xe626c262779061ac0a51fc832760fe24d6315b28a57c59cd195b54c730b9a3a4c45cd632769997e1821061ec2b4730e904ea4a5149aa6262d632fc4948f8a3a622345cd410f5282419de2324c4458bf0e617e4c4ad0e920c26a419572828fab69188c8d915e12a578d636444a3a25c59430457a3a4b49b1362e4f52761023bcc10c12bc4c4d913b1b25fac60cd10266a6611a25cbd1ac334471de2824cc2e69eaae5149d97e0508d6408358a10e9504bd15b28a5f83d4811424dac63983f8d9026cb528a318d911d2fc284bd58c230bf07f3d46c83e89b14223249c728359365c82a46b0fe2742024a46b234bf4cc4383585c89b2044586c9de11626cb197e17e12e2846b2f4730cc3bc1d23045f9293bc7307f49c99aa613211a368949521124087a8af18c152284b914a22cd911528a4b42e4398fe47c11a1b9b25f90610e132163364b920c2f4730731068f820cf5212a98ab9090830e6349532825f88d48d2b)
(k 9 18 0xb90b54754128a23a9988ea421e24749909391d265011330af18d310b124e58c30490a3a142a2a721433d42e2a18b8aca4ac475672d6a285f8d12d450d210a2a6299898885165256408204bf3d425e7a943345634a40651fca2850c730fc2b44f2420ad13d572fc4f8670af9432aeb5817a8ea664c49e94114309995a27d6b5145ad2117f3169f92e3584649a8b0a3a4e413c9f27a19c6b17ea58469060ef0ec4e45f0448d117c9e9060434c12bc3e90609f2f4468d63354b04192e1f42f8730732c4bf1ec13e13e3590125c918bf4ec4a4498b10b14a49891d1b41cc2344c46d4a57112a66860866a120f5305451454845090209f4a5610c12024e850835262254205273c404988120d5708d5ccc14343d43043a8b11b423a60a1a0851ea424cd2049097220220c2045146909921486a5a16257886881284c50611e249c129284f10fa10a4093114d27a504a293125da709f24e24e95893a7286857818c8321420cf52e4184588f11312e48687611a0a125c7527219c25cad13e06166c831ccd10f506306889f92d2565c90a10aab8e62aa17cf51d417c1cd2d05f3d48308e8409061b84f24c4c4868f5404bf26d13))))))
(br 128
(br 113
(br 122
(k 8 13 0x4e91b09d4c45881ad6508d2c49a9522d64ec2a51b0a92c55506b06b2c44a4528b14c42c5553942d49506c8ea10a2a47705d1fc214732cc1192542b24a8732cd1d11d1a44754d05d05929a5647709789b564e515228e26c8d92a27e2b2645454d49916c9d91911d46c9a8b64644649b2362254511b4ac9384c4770772cd5711d484b130413a294508ee1625489b92a27c1e29b91a11a5589a94112a294832ec1828e9452ca08916a8e89515a2845d03651d2b45089d1d42a54d09513aa08284751522548e89d4d444c9e92f10e27a8d927294c7)
(k 9 15 0x4ca8651d2711b2947884f5274fc8a89f850c8da52938558bb23652a8a0f614a3c5292b226c60a6217e3041144c98e05d3049504d98286a3a0ee5ac42ae6a693d2aa1351dc5cd591552fd270b29591652152729539554bf127304548992321ac4643052930e554855141522fca516226c26cc14c42942fc9928284aae10d2624d91b26a22616a8d8305210c146c9b0f121d1d09909ea425051d42444c5883d89b20c2c5310588f64b856c9b16c5f93555c4fc2551b07b44c44d31131075162264b508331c2d9361a225454a12b29262b221a4d82546b1352b23a8b48a90835644c91a10d5649b44c9882ae5152b1454dc992428484bca988d0f627c69a26152938a2a1294826d3703c9362d89710e528359272621ccb12842cd692328e87327256498899890a6e898589353c44c91d242439311211cc13e398a10950ee2847b10e899a60a29822aa34c5b26490890816c499824aa3a152a0a122942641cd130fa0b621489a66135294870a08a293243a4e0fa464398609321e51d0c4a3a849a223a1092d224ea2aaa474871330b510a3d84b88516c5594a0772949c966166166528e6135295312fd3b0a0ace2848681dc4188759c4dca14d42b64c84c9352352726214544c7d044c99504a6a1215612e4481dc68ace0e6358b321a2144dc4ad5929a3e93218210e1f4d12342e2a194113231c10e689431ac988b313e5681211749f1f4b54745d49a8475431434c49a93b24e14255a5e11d50c1cc41a622868493507710693859a769e8214830e64ac2f8630631fc4b8688f64ed1302853514550c93ac62743c90914346c87294d9))
(br 122
(k 9 13 0xd723e0731dc608e62c49d3342948e98e4a4b30a50508d6254b320d2b15b24c5141cc639292cc1acb794718c4193608309b0991ac5d48342420d2714519a598aca2a959212ac08b35c30e43d3d2be59d2b2ec43c9350c5ccad85357304a58956cb9aa66b9370a9906958b2869594c12c45cca9a3ab485156523a4c847569534126a6a12286c184f34420c8e98e1166b86897e2a631cb4a569493626e28a23aa19374842849490643cb291a2ca534a51694749ba7a1371dca184dc8926c948399ae589760a92342651d28616912956d4d286252a2a56145265152cd1b08b2be4ec0aa56c4703988e11a9b88e98e358909424d831d8328a4fd5b18e3583346b22c1ad3b2564b845845aaa5f83e89309b2848f8ad8d64185ad8306726c23eb587f55c4f884aae9e84da5e4fc9a8e616226c6ca822422429493513f50431ca09571ad5b05054513a4b8bf4ec31c949454acb308e88e0c1484b18a2aae2528490649c14a6ca7e0aaaa6af8f10469425548313a3b89f8d91294249085095a9b819834a3a26e4689ba762c46b2ed13)
(br 116
(k 8 16 0x364558358c514a6c852877334b323e21223e294ab20c31d2714210657a5623a2ac930e51422de21a55caf9274cc4cca12cc9b03f9b210d24c50a66a1826a3989a8f22542347b2cc56c8b1269d84d92912117311a2844b9364ed55094939242498f61324a4529060af26c909162aa11a2649514a13662825c629264584c98ea684984d84998e9993709b3c49f93b4742844a93b1572946c8c52cc0c74cc9327e49c24d214d5130e500c2668d24a8a9474ac81fc694d412a34a822663c48a839a1249c4a50f1812d499050cd724c24d3315e19a47484a5644c35ca192b14d334ac88aa1244d1f11327a4dca191f137226274770774ac5f8999669d91a1422aa8983da3a24c12a9c9152662561ec9d1e24a4af11609d5bc5a4f126613a5a843d694dd3b2c4d3)
(k 9 16 0xf25292109d2c44cc850508bf5949984ccaf0af20c1aca14ac4cd3b2ac21426d1b276458594b99361366693b24c3044248d0692bc126989620b14ccd70499ae4cc55a7613335c9d94a5d8534a104a88d1629583ba7650c4a4832bc2bc7d058a6e0d613a58a566686697e2522748d93b21c264264af0994ec2a5651434d44e42649ca7a2725f8a28ee2e68d96227a2aca10bf4a4d734c112ad93723e0e63582ac3d9662b655425e559261765089089fa5e6c8598771269d9ae095121214b31312849b4cc2cc2849b0d923e6b927276a98908b10d71062ae4d9761269d86b916a189081dc954dc588998d616ab195e54c2bd431424cc9b0475212ec830d71312664a86ba425584c4832124989d8d910924cbf02954d1ec555152521b2a09668d8af55c9991a20d392663dae627e4a5af30e2b61ae3dabe07356c971092fc1dc5781dca11a2358508774cc16a868c51a231c93155242514688aa92a2d2132aca1aad93618a2fc4247b4ec126315210a997e3f8c70993642fd3b22c5345049d9ae55c284468f623a5542c44587b276a28e626656c8f8a1276528ad8971422ae49936598348a50548d2139364a511c11d290a09ae468508af1b255c3308e93f2349c83da9a13f15e8eaae18d2342b54516aa08508909b2529061422ae5955f2c41a41422a8ad11d3648d2520d65883d8a28ee5281dca126d372ed1312727650c0994ecbf4242553716647c1fc2ec1d425c56a8a5551f13a3981d4732841fc8505da762848744c2a41124aa7615250c9d89924c224498ab11326490a3e07b47c3b8a28a91769d96223e4c49d93a1122649a929284d711b2422422e623258a766b88304388e92a4193b50c15950d3b2c68f85552144caf34cf1))))
(br 122
(br 132
(k 9 20 0x3492f2a65d53d25a0e32fc97a620950d212aa9895a7a1b24ad1311323e978cd16521e5fab24c8528e327c132ac91a09947c2944f44f3643655728e1e23642a49e93129431c811322aa51cc138d4d0c7047c8944c5f9c635c2b42b52136444c95044c6d2e46b8bf1b24e88999a041a268f85f8952cc3042257b2ae1fca28e513a71855a2a3ac2c210445364990909123c44e9761660955d43f9c61b2484bb0bb3945f85f93a52835859a3e55419a8fa462aa898959d623247ca1913594365470eb454554254c713b23e595131b22aa908b90e52fce320541049a261452ed2307f2cc5045054529a5582a64a8608d22245848d2825d83992b44c59a7a246126286418aca465d8eb51c4c49b8499d61d69e9591592cc1ae75a820830d6a28a9a7a504bb454bd0751b23345c84c93a19a2264c90212e2e8498992f426c3ac8d8e624ca1913166978164369322742743f88d91324d2f0eb12638c5e8d10932845d0498499061fd132362cc918899d617271895aca4082acd909b1663ac8992618e71824ca12ec5949d54c3304d8a992689889a561669184dd132ec226294c7176264e30b33349f09312e256898da48427cbb2844585093a1f42b42845d1132748117e3341062e8bf29418e3689d17e294f104f54d20c5988707f25c4f88b2f456444c5faca4f44c54d0bf09e35c5e957584a902e8ad2849e8a69ae2944e83097a334891572c235c39436a82156668f11422f4991a416624d5516b0b322c20caa8ad26d130ad11b15a51c9b0bf22c6b821c5f936418b350c17e45a4626e5584dd1317f1133bc6b91f20c485232ec27a46c20d6b31c1ccbf1631fc2a4bb13d2ace30b3050a8e1666ba7a1aeaa9d616911325ea289795648d410831b235c710638da1765e8811525082e8bb3452b23529)
(br 135
(k 7 14 0x2564e91b2c41fc2ae91a764c4565352329589da9ab78ac85894a14aa689913ead89ea3a6c817295ab28a843898a7a0775652311b0d70e61b245a8626a5652348411b18d431452a69583b95f1e2919625d8a188da7a45454ca19210d93bcbb0d7464930474b11e24c51b2324d85d8608458732429e9624542cc172598d627a908d72c21352c48da622a611635a6e6c86b955136262599373c45342cd5b464eb)
(br 138
(k 9 15 0x1434c44c427d7112e2624844094324cd9169242448b913b1234ac364989753ad592d2aa93d2c22425c85c98228613f555211624ad591a22562c4c11763ac4aab22b531075898a424f89b8932c4594ad1560e3484aca7a16627a718eb25cd94742842c4f11591626c91a2aa2fc12a718b301755546cbf47423a4ad5926e594b484ad594b49e8a1ac26c8d12644fc4fcb915e0b191d47d5913f172909370b4932132acaaa7882cc908bb564564893046884f44ec71a4250a625e855cba95509daaa598b09ae9189b0ef13635c364b3155264242aa9722aa919d613708348cbb50c13e5e843982097304156609022f4890872422fc5589092e2746097212e27c484ad1766c85c8a191f21c1fc5a92a1822e4a1a5e2aa9e8449b24c9c6a082fcab2aa12f15620d4528e9589312b50c1ca3449196215e9097605c9368e88d14527e50c871661a26684fc9b0d751448cbb2c4514aaa5e8d82e4b32a621c6b89899a2a62ccaa9312c49b9213ac4dc1025c8b52fc2e4bd112041a365f9320972e4568409326c850cc71552f4a10b917a2fd5907897a54c19c8125e504968e521c09b50ce50a14dd2138d29)
(k 9 16 0x4c86385e98226a688508639525a4aca7a125234f12ec2aa908608ada423c4bb2c42ed6505aa3a2e4126166a09574745d9e24d43c5450608b95043c4bb11d3452d05692626e2aeb497690a3e1823c458a321350bb4fcc10bd1824d42ecb151447c8ca5a26a27c2f5590c15048e8b14841629689685da3ea096529a23e928b3a321592329fa3a789c61411ac4b52b13505946b59d2b0ad0d63987d1427589590626a2824d4ad12b163504b882754128a0e69a95a08b2b45652b48d5b0991592953d2cc5049091910649813f47c175592cc49a961434fd651572a69092d4744745485491a28427a9094a2b238c48d211e24dcb112d11f11a56893504bb364176a285e94526e15a1168e8a1976c389d15e1362cc4189f234234bb28223ebfa8ab182b4b1a8a2c65daa6788cd0d915558c8b54c5889f5149b8369451a2a08af3c4668a28f127569145020cbb2d6b18eb0d126c4e9e222d570cd09b2d256856b1a13620c35ac61b21acbb056b0e2ec4ea8a2fe4fa4e13e2c45782a493112136578b155428652c9b9168e8918af2ed2115b04d962aa858863936568498e3041936ad93e16724c55d1f4742968e95f08e98eaa84993e14b584aa95b20c38d371ac27c2e458aaa758af83a86914a4194d26e48cbb4b529))))
(br 132
(br 119
(k 9 23 0x1ac2bc5588b0a536425e514a09552ec9e8a9a8a4e5592825bc9e8bb2ae5551f116399734ac4bc4f53b13b13a31a86052a3e1ac8a8bb2ac2ad2920c43c9306b15927a5d94726c598a690d0a69761b2468990a99762cc49a3a2d2a0a7a2742824753d31427a514bd286554b88598d909b2ec579555051514314354caf85dace2de9882dec0aa6959554a51b06b06b4f41b2a99672c625aaf93b2ec2ed1f05ea5247c5041d52918a4f49d8da102908949b249a2608906b8e66c8949152746283c93d06ca5e4f473276254bb54c5042f5311554a48c86b97306b2f462a7a4983144ea2a2324f48a9b213926e52c79086a964f46b4a4b318317613d09f55c95a52af849ae618a4b94b44ceb04e48a98236553039a7a4ac8d11511ab888a90212d3ac27c9e9b214d54d452625284ecc517e1a4314930c547c2946c8812ec4ac4c84b8ea2ac55c9b0ab9364a9821022945d952a085f43caae48428a468c514a2d25155313e6c8688c51b24985c553256312b596947c4f455d1318b59d2d4a41366889710e0c54ed210909a23c8bf0870e62fc908a193d1e4d9474e3)
(br 116
(k 7 16 0x52915093504a695907f14ab288ea2a54d1f0a694a51c8908ea2a2953d34c5044a8ab0a68fe5291548c48c9d0a52cc454eb0a50a52cc1375bcb348c4981cc5994a35ceb36425627a9c89f2cc419472ca47c498b2a466282243145690d24c52a3e36513)
(br 120
(k 9 15 0x438d70988b30bb4b4a52aa5c4ac89b844a261d64d8b3504c50c55bc11a6293a11309ca26ac9262a6598aa8728950ea147224a5594d308311915a145594979532d23b97a5d8112a28ad17652ae2aa88b2b4919762cc558aa9452ca698aaa7650c2ec898b295334ca18a2b0a226aa91228655424c2947b44c5553b1565fa8217b1760da1fd4b0bf4ecd31562cd1d47c4dc46cbf0ab1ae20c2b46b1662fd1f0bb0b39762944485d852b0a8f852a62a282fca555413e26d5509b2b4688ea0ea182aa8c2a8a25c4e8a517e2345e98a89a522ce1d62cc5092d17a9b886a5e276254254bd2529882865da5e8f8a18c2a3eac88704993746c34d3b2fd150a08b38a150d2924e2b29c8628a0860a3ab38b3ac29d855a5a09d265190c104ed375044e50d28652826eb391f5048d09b14a4c8868a08a1aea55421d194ec4eca9a5a07f2aabaa3e8e84c87295211a0b6529761fc294474d11823a850a2a145284969413144eab24a8a18a194a0f6a0855a3a2528d82049714a2a44e88e93256414a7289d5953b2fc254aa88d0bb2f655d1f08d5341ac7589b264594ab92d0c53ac1ed3b23e14147c31d2d29a5d94a0a11d45545094a2aa628b391f5152944ce3)
(k 8 14 0xd905da5625625a31936a98b291548c4984dcbd0993144ac4e893157315291152544ac27a358e646422a3ca1a0794ac9f364b304c98a27a5281acc52f45944b54117ac185d87515a6c89c84fac215e28417c62926aa818c6b4ac57c9b97694a2609914747451ca9897aca44d453642548ea7a077504c51234551528a54cb294712622a9e8499232ec454950933143149ea265e82ca9e8b2a563a85e84c91626c274933144c495a8a4552935c28a594a12b211a4ed4d0a12264c840a5a0b6a089e93924c14a4f8811326c8908d94745144a5132420ea4753d09313a2a4508995544642eaca1324dc9e88ea9a4a9822ae2a65089eaca27259499096ab25949e83d83c9651dca12944ac2952d12b4ec3053d4744643b88c90e48541314e3))))
(br 120
(k 9 16 0x1314cc2623d94b12523a4c51b13659813146cd9296314b320c2b654cb322c236988d724c50cac9452625d850cbb2b623235c8da660d72ec9891b24d3b0a18949ae09f4c45894a28a929669182b6988ef2aa1dc931360c6a9846c734dc3bd230929352966c85e8d956c4a88c9622b66289ba2a599d608d23a2bc6b9a62cc758598832866280d24989d172698b092d23a4e4eb4cc1c649c6294a1762cc8ca622b24d826ce323e2bd1d1350bb4741c63aab24542b29c9193144e44e4628d2264bd3ac504348a531213a2664491f2a44c85da726b92a1151cc1de5d91f1569989992615e06b2e6999ae6984da8624e0a13949c89ca62254a508506091b14ab29362551d38d2f0448a594a274499a62e624cab08d8498d66b8730a09ae5588d9729988d8730731ece308ea364d97e24e45417a4d4eb2829984dceb13647d591a62ca4cc0d31569989935c931360a91666c9d62251d3a42b60832a53f0acab696841ad25d91d13a4e42623ad1d1764e42ec9c97a6c85d852a8a2b62b6bfa7e1732953913f1594e4315412f4a68b88d304094a5d95524eb2897a3a71834c71ab235c4e4505550bf564504aaaca458bd869a96116b5a3a14b4949793725a2822f6ac860aae9c8f62b6474399591572bc2045494a5da3e2721a65095709324c933acd71365549c8bb07b0732ed1f04f9824e45d89d55c35c5ca5aa084d8bb0f61421768f9a61769694a0b95549c97a08911a498b29c62ae5d8758b49769f8d94753344d0d)
(k 9 15 0x5645da321ae26c5da2a1314ec4b4bb4753318a4753d22a0e6928a393b12915b54d3d26ec984a49360c56c9da3213d24d731370c113aa588c93d4ec4a55315325a8e8a9a2a599d60bb455430a99764cd2b098a521473ad2507b4552309e8d11712d2262a69b28e85d94348424aa995528a5acaf94b4a4ada3623a19a758a52245f844a322325d8949c62522247188e872a5238a721132ec71a622624e952262262948c527208915e8a83b98a47d412e418a5c94217a12a7589499a12931412d26c8338c27c9d0a293920c94976898a292946418a4a4a391525a28e7190212a5ea62608508948cd13a498ac91d0932528991211d2249195951c44c99a3e2b24d5153a44d45652929a4ccba91b04cd4b29a51c9c9453ac10294a26b08398af15929a758b928431429656cb09d69a88989ca861291c638aa68e8a129a16aa28628af2261d68e8474eb335595c416944d291725349a889a8a6085c92f23a2724cd131193343345c9132fd313650d))))))
(br 85
(br 123
(br 89
(k 9 14 0x1fca52120864f8949ea25c4984887b23c1d4b9081115244204778d309711e3aa122322b25044888125c4784649127cb90ef2942448cad64d42449314a296458ce23452c47cd31674cc0d6b19194ac7792e04d2444693e8e8961020e94f49594a0fe102609193d40b211b3bc525353645889c9e28e8f50429b25151924422ab188508c8ce15c9109123cb90dc3643c4388810ce2454514521412e9589f4543643f94a2321a6458488b91d420525078abe34ca50c11b21b23048c9229aa3a1de4ac408a505152b5ac514b1a520fe529a6465090a11193c43c5351192926090911b2a677884856892469ea3983f88b12a23aa09192123f88b2442b88491923c182348a510a1e21191fd612442448b2b42e41fca502fd614348c9224953904682d9222e4848a11fc474a083f91a3583f94a9585c84d4f116346421ab19253649107f4a45045ccd90754642448c91622a5c85892a8e84345151924a488b94e44ad090a11723647894a3382c51912b364948959722569a9091353d44652327d27)
(br 119
(k 9 16 0x18111925aac9350ac9e2584a08e92943c4608b91633a57d09690929450496902b985c90914a5092911d1f47d51450a5652c47491078a524b4a50958c11422448749c9d83f9451454a4488958b1a3e4f4a54241fc4ac871221591f51d11516b214b91acd316307f2b63983a9252720ea5c90e10e9d87b05893d46428a8ca824b44e45151949408c3fa52478565452924b41822c52b5349c93b0c14947d1d2252454928949ea50a460a148c4b53b24c12b27c699531cc4988f2ec284928e9078a9214a6c86c9d23980e69d9d2a084ad534a41ac9346c2323f87110a22a10e388509caac85148aac63582726c9412324885892925a4e47d081122214b947423a5ca7608f232608ab9353c412c1fd450a92c272a5225258447d411292cea493d454f51451b223a1b296895a527894a0870fe23cb395b3c428aad847ac68c84887a9e20fe5c8c590e22a50a920913c46c848a32474304549ea1ea5c8a55841252445291e2e42324f452ace3f88750448d2949ce3)
(br 113
(k 9 16 0x139292a6961272514f14349e9415f4c496516553448d6125e0f6564c114d2c459c3049ca66a0a321e28a8b193d094a8e232ad92362c08f465471f43052b15b284a990e0962041ac8709124c58d3532246a3e43447d393c4928b11124a4908fa00fe99896488875ac27e48881564499350788fa16460a8e8ca3a10e0fa26a8fa3a9d823c6348fa724a41fc43a56252549e2364a50850e503c44b1c48a922122234851ac23a2582390e4581594649294722a4888c902358259163384cd451194aca089191d4e4465292424542d635a7a13314158c6b5242b23e8a54947f12b28428a8c8789454749291514a8f97203fab2534b084ad3529210293a525048e9153c449cb9047a826080d651d293c46096127a494a905d9520ad5252712756c9293516d2b28fa420d612b3c4514489ca484ad90e0d6998918bf98b55cad843a4228e998ab89f2b6bb89626651c11623c48a8e59d4549c3c419c35a8a11e2c44496a29a5487f07d30563464f5)
(k 9 18 0x78ac6212464535211650d62e53928229623d4540c28a3d46b1429995327608d1acbb1631762da9ca461535cc24d670b99414349d8f527a998488f522a244b91022c44e4d94744e5251d2276849211730b3902358e923ea088e89da4a0a2ace35a320e24658b1411224e51f5649aa060e913c4853d0ad0b12825cd3947c4e47b1732be4d44d4ad1cd232fc23c3168c8e908f47d23039a3635ab60578969188e90904695e4a53514a3988ca4e2c61229385948ead62b25ad45163604b90b5a327a83895e2121e24e44b0e92723653508526a3f8368910753c4244204b936420458c91425191cc24a25c968a94641b44547f122142a2a1209124e3a8b928a212564a4a2a789a623228a998999ea34c1cd09069ac20ce508b1a825c83953326a57a5235a5611d21a24e1cc7d28a4ec4848c9ea0e64849389114252a664244749e87aa325144f49c91f4250311d11d24452814243a5652c2848fa76849a60714cc9d87a891234698a90f54644ed0924ccb))))
(br 134
(k 8 16 0x419d68f9231a6083152759450d62fd3317645424c4b44a84aa464a4d90952464e51f12934c58d1b0eb2ec2fc9188d92a8a9de061142364e90ea2ec1428f95b3bc94875a2a84817e4e4913bc4a9c60699154ac9981fd2b20c6b1de41c47cb312707d474529c623c3644246c9274ac2bd0708f23a19c4289aab223445891364eb14a71857a320d938d65093ac21a48483490941c8c8ea4a83f88e9b223e75859d1d4cce908da2a22ca388d88524c4552b12b47c2a4154155272820aa8e88b244e32fcf1)
(br 129
(k 8 13 0x1071474d51514126a2a51f47d3949447d652662622b53d25a1614e45688fac651d3511f424e91250871824c44a8d11628f88f89aa2a83a3a09523e84a3208eaea2bd33023c98a6e588cb51c2828c8b51824d49088e8588bf10e8c9212a51f0a0ac627aa3a2a7a81a65c8a126226e9a8565353051505f97226a988e911523cb13944d41314d5153941a256451c43972698aca6a10e6089a846a3e6ca3a26a4c4f5058858ac6484f52a409319cb127a2b25f87f0b10b12449089da7a9884f49103f89619c8b13e51cb914709e9822ce9d860ab28e872aae438728b19472a422cb1182484f5464e3)
(k 9 17 0x1960ba296778bf4ac758748ef0a11234a4f50833ac2b4a54bcac9ea95821cf548c35ceb0f520c8908d139106958cb07f48c750bf2cc224949a68f83587a906246908eb0733bc564d315306b34d2f2ec23e294890fe21c0894ac5d8d73bc758e91cc3ac3aca9a3e418399669e8978468f515225e77a3e39448ce91531ea0d6698e94f41528f84b8ad3bceb0778d74f49792112f0549ae9e92156cbb24c2fa778eb23247c116748a54ac4ac750ef26235c8c9262be2a62564a84bd2b2943a424d3146cef0b197347c5f86b1d29d9191cc12a778a524e5988ca466c8698930d321c7587793d0d35049504a9de23c658b327a1de8fab212612b5849e93734c5acd70d73ac658b34bc5f82c52313113124c23d232fc4189e9312525252b0a09226b88e8a49452c6949412cc4cc65899a5658c2fd5305d0b5292409661422445c8c138c5d49e8a497e91a4e0734ac4188f0eb25659ab22a615954c4f4832529589588358c4c4a4926084906b987307354c589d612946cb30bf0a49e2ac83fa529183c47f12210e609c6779ea4d51508487f54c454ac84aa1210e21235a524f4a59a62322368e9264ec918448930d74cc4245886b9262e43f959276919d222a22a498bb266728162a388497628a94a4645442494a362129593304b15e1764390608a90e2386b0aca2a47c94a12699e210615b4845053d09097684a461e20871fd211261268d96210918d28e908af05fa12aba4628e35c32c359260ba21c5f9068da5227a10e9593b4545b41761d4830d72c4a4a6a15e948b6889090a3694926999ea08c90e5c85c8a985c953514873c44d45c8ef4ec2729da3a71827a086224874547485b48947c254bb11f0a13a47f20c589530418e92342c4418573bc16c2b8832a4075164831d235c2b4b14d49308704fcbb13e116a39e22d4608608d1475350fe10e2c4609de2a4e33ad07))))
(br 79
(br 123
(br 113
(k 7 13 0x962cc514a5139292869e227228e488a39333c5192764842429d89d83b4ac4593f44c2564a4f10a39768c92108f22c48439a762de2a64ec7b0552ec550f62a43f87355c4ec930e52a645a2611928e7891324a4883652d0f14a49294a91850c778e60965997233a1ea2e41fd1309ca869d8d65ec524d32b6126918919131234e49691d22d73)
(k 9 17 0x5289a86b57c1988f0a10f111e314552529180f551d27149424a287a9234ec48d1323cafa8621209a9425543c4c548c770669589c84b55f26a8992b3bc2443987894a0fe24509058d451cc12c7f0734ec1cc5b09193b44c7b0bc1455f4504732ca565090731e28e88e8564f11745148ca462329aa264942ec16c39a561ed0d0849492aa4d4f122a4943c51d0734642eca5a1a778ee69812751c8f2565d91627611926a2a43f8f61de1de3b8244ef0fe3d85b07752c3b116055109245450e22a4244244f12528c8951ad130849de1dc9d84d47709a9292862aa4616d132ec930930f524a52c29645a261ec8f40c0f525c2e4af24e0f12445b1ac4b4ab84a57f2a6cd8969452724d425c469274a46b44c4cc2e953096294d3089a8a2865ca06272555230bf899aaa4b89a83340c1e27a8939091550ea7aa4624a48c9a91944c5b2c611948c7b56c0f6294f11192445784e43ba2612d0d14d21a4b4928e9163465270750899e2b3a3a0f11b2258096929221fd4514a5c8948b198a4746ca12a5848d6d4fcaa9612ce232af8afa5218aaba2624e2c2918d3292a986b149226464979573bc2464651356c34c21a6092122a4248c8e628a11e2d86707e9186b50cbb16711334c0ee0fe938d910a528939ea1e24883ba461e2578b625216228a8a9291b29a8a29291d24e46c8b91414254303b9b22e519089a8a4a448891a121e2529a63983e85b115094ad6a2a6a2a62e92e0fa4240fa939133c47a929172198454711254646988a91a10a9483c46710a2c22e4a08ee1b23898a258a094b10928a61cb982597313559d4b6cc2263d53566c16c3f84b85d11d1ea9a8e61725785cc5b49c4cc4b5ac6b4acb3))
(br 122
(k 9 17 0x12732c1944c422d3723c22cb940c5641a52123228e246a28a39e258860a1226e1262623c55b43c2b649d4d4258d09305891e485232244dc11e49a1e11e918b35bc43c41d2316742565093a8a48c48cf144cbb0a287298e8c8d108ca2678832c54a624d48ca263c43c559282524988cb0f249847860a8a2327896658840c728589968c9120f1232504b11611264744653544c1e5312ec5841d431c891625245caaa1122c575119172225410789268e858a6a90a6624208d48d070448d150ccb0a91769989f8f113f2a632c6ba424cc978b1246758358849962be5649a8a508f48c5655326e5d85790908b58c2bd3324c26e3582c4bb23c418cb3951312715e15a3c85d8794241e4b52cd290469431de5d8484939760e60fe5989484cc7f48484976be8ba176a383ac959661662123c4eb3bc9d8598b950c3bc57c9590f2ec12c6087f1321de2e96639ab2166176958ac9750bb4843fa860fe6b8ef0733ad2307f0ac8fe7581823f9669090611e12957c9193b2ec1ae398255090b2788c73ac930c11622345c9090931d63fa060c1109182938939222348f18e65a2a12622622654a8a135122899ca0ad22c246c69521125085a88b2c5212922420e622c22d372c531058a7e2328e872a8a504909e22323c406924a54a423c43c42451921c8b0b131a2d479022d694644acf158c22c1169089621ce543c1269793106917290a2a0f21133c4832424cc45490a462422428a88b4dc4853f4a4e3)
(br 129
(k 7 12 0x424b288ea8e464e502bd192126289b90924ab285891218a499d21353a48e9071354dc92863a326c8908398b911e9895524a50c9ba2a11511346423c933944c5214cc2c458513162565311392444c5411328e81225651d10e5883c8b12e42629a88b0398f62e8be8a6a6a5646b12689a32051d6b2b64597227654cab95b44c75a421314bc2e5214544bc564979212e450c9d87b4742e4262b5a3a458a5098a3a41ceb364e3)
(br 120
(k 8 16 0x2c4870fe26a978b11ec258eb38c2d8729061210b13ac4648738c479160ce4cc60966122294262719d6498989760d30c556cbb091976b28594d115a0bb5152b4a40eb1ccef26e1452927788334c59a2a0ef2ec598468e526256d29131454934242566c93305d89348c998b2884a2a6983bd612567580e2365351233bc9f9d614a4891d38c950d303f8ba26252852a3a1ace30ef24d2f0770b34ace90548548755649c9c627299829465123141145564a538c5c98a89a1a0a55649d86b091a8a5d9090bb24c4fc48426e5daca2ca3d98a12e2b25da660431769189b8d624ce309b97648ca98934a44a41ec2352938c8344c22691844d23094a2658d37062a26529c622695889a7620c1f49322c26a2d621c4a9c64189992125a6c8459622ec08b3645490611a254e308a90638c7f10c38c57d291592ed1312912e4849994b0b12424b56d0951d22c53509757c933ad07)
(k 9 17 0x5056524241c878918c5364a38b112125a9489591312b0d94348d1131665d85d8932a4235151212724b46cb06af93512944ca9820d154cc4e436420c4ba524cc8d10d1d22c53524c09320d2909744c44cbb0869266c9332a5070b312932d0f3ac22a9a8a938c13159509162728948a19762524e51304792699849a2a1194b426e9689da728e9330b945420ceb38c17221c21ceb4543ac24a6c8b910e1764ccd15651d1152542543649110e8c8698e317611e0f6719221665c8a2859a2a7596252c3043acb13a50f13112a4ac528ac8aca8e29a0c12552d56c8997612f2ec899122264b40d124d13256a28e54a412a69849a262c25998a0aca562d8698e61ac3d88307324cad84c553126758499668aa1225e266699230c12128983648c966ad81e4528f6474899c6141304305390914c41824892f15e6c899a322264bd092ec1b224450ab21b25c8a3a1224e4e49993125444cc13ac4b40b31a4c128624cd93a4494304489291192ccd918a44c0891ed2934d4b434ef)))))
(br 73
(br 122
(k 9 19 0x162058a42448909a216298b123c41765896928a45478859cb11e25785f8b12b42423c94294823cbb129176508948f122657ab21e24a49902e9e22c42c42c8e20554842c4e51e42c4994d484815344c830af9069990f078a5225284a4626a8d97638c0d72855f31c4d47197e4249991524228a2c52321e5d841a061625f8258d752c44c8b0879761cd1b05f91b3c4609c6a184bca11292c44a4529a224444c75982162305690c106e35c4552910f3ad49212598fe1e203f9e2508b10b20ad166788af162308578da11272a52244090a2a388d1292588f20479eeb18d721e18e176a389116643c6b9421125784488a92256a124681168997e38c6b8204ad32c3c4af109252598a28911e216632c6b8ee20632d692c41431668e9e250431c911120b628a879292c4bb4641231068382c42b91ea18479090b1194d71ee09091e56a265d86b1c605d8e319c8c89e91e252449210842d4350438da266339820ae3898e10935c23a6ba422c48c89094a1c64882b8acaca4a4978b14c4cb00cc8f2ec358eb10746c1ad1306b22caf2a44549493123221e44cb1212057454899092bc6b88a85689916223a949193c4849662a6454232a2899a2a1d68491b57c3c48a90923641884a1e2be7b8898a6a662628d93b11943cb12ecef)
(br 123
(k 8 15 0x38c34c5da3e1a617678a1a4849e8d908c89a9cab188b0578a5164b30c10409668c92210d1e23a88c8f1244294489ca5f89085494b4e4cb02a5534a446916584f12421628c88c996568af890894a464b4f121a15e14148c8f1231dd192ed130a501dcbb44cf122a9d81dc7186b2b48681dcb11f43c5191624e42b4d92442c44c8fa14b2767894a5f89ea362262268ca328f9221643e91b21a608e914a2a4cb0a993b2363b97617e2963593323640caf0af1820d92bcef0fe1e227aaf87891a488364869222bc788e34d40eea590316338c10248a264f5190990e31de6c8459d2529668e815a3584ed1f2963b9a623c14a9d82b54540cbf0a69a650c5788f48c2bd1304ecd31dc48c9108f16c1dc91943484bb0a123a2b45499609ea2622a5791a28a8c8ef2cd09)
(br 129
(k 7 12 0x16616a2c4162438910d94c4bf07d2cd1d0d9294b110247c8a8879c625c5786098e2be2a40d6638b3315093ac17e5884896644d190a110e2fc528509ae10e23e8488f2a42a4af1821314e4b139435c26a284d731c4648991e18a31d091211061212a4d717ea98528af46ce9)
(br 120
(k 8 17 0x1de0bf4c48c850d1b474b303fa261390ee8990621c50c91a3e106528910fe1acef0ef21c1fc4394b1dcd30a923c2ec3598e11f1de6984893944caf14125247434d652b651c8d8c522a5f82a6898a54e44a894a4612a8a919139314b342429446c59a3a7184a8ad92944ca489881fcb33bd0f0c516911a568598ee2a51f3ac2b62a4832ec4b88f95e14311a579b215262a2605da72898e9296998254ef1061ac14235883266a59a61132bc4c97e2128d862845a3e21e3a4508c54cc4745f43ba266c9152cc17e5985494a1a62fd310a944ce30ef11d2cc23a458bb0ef1d4878ca22647cd10bb12a3a4770b3152719d6868264a111609134c4388d92928491a120ea578918b14ec7185292d10e18a5790923217e2865785fa72235291221de15e46821ce523c48c772be5da2615e2da2a40ea57a6a28421c898a12ec8306295e52c11a265351de2a48316caf82b4af28e514973ad07)
(k 9 18 0x63a5a839b218a8f8ada5218e99a26035a5221263a26a1831c84a269d85093b1162cd231134348d85299610259c8994b51422d2927654c2c440a361762ba3a31c1ac284830c735ce90a10b51829a87f0713141e44d4e92a50d0a28a920c2a4772b45d92928a2a5070a50ca65841ca9196af85d8aa0bb20c898fe2cc2ec154b297523422ca9050abe2cc21c94952a2897a2a6b8a08830af5849ea526b87713d0ee658b316116120c9197612122448a3a236748a989110d1dc9904698e54c2fa6b922504328771662ca98a7262a127584f4569310c5262434cb3ac4ec8f2321d65986ba862fd0f0831527186584398e4a48791b3941764088f1c61d694894a2a2263ac44c3a9760ea8d85fa7610e71a3a16250c3642245aa3aa48949154e42364a51d075a3a4a4b14c42ec698e3464236759d28784bc899524c4166988eb1ae2bc44c1768995e46c2a69c8bb3ad6136443c13335d613ac9c896a827485f92f226464549222850d0af27225e5d9290879769e89e89e9769d85ec7b0e50f625a2dab628451454c832be28a9697612e9da262d61692eca2a520952ed0d1454ec15e1cd3d1634bc9d88787f25443aa62e610e9790f0b9a7aa1862a768d9a615e0ea2a644c33142af8578b4a8e4183aae64ec5cc868832cc4a49893d43c15a5990f25ceb424ef)))))
(br 61
(br 123
(k 9 17 0x588899e226484848824e8c91d244b138c23e08f5644c9c64ecf12123a4a5023c52922718728d92524849c8788b28990923a5481491593650d0b5a728ca4e4882943aa721b2514465351392327895527a4949144c3c44c87f16713d38c4b1253648c9221a4399020652648b0c10fe4686c92112211f38cf129429438c749024aa3a04b23a48cd311f58cad89ea0627289a1259823a7783997e4ec2943a87890927648a266991b25c02451938d5b1332fc9d94b1a623259a4e08f3a4869411224644d4438bf4e51309717e38c434910e60911dcb30e92425286990322643a3a23a2728191311d2cd0932c10921a3c48d9222660ba2449a8990552951312346d3914b14b4d48d87791b1e252a3a5995e1022949a884a7632c8c84a4a08ac9412942953d1094ec49c3455914a9c8949022b649d3544d870a546c49c28444c9116c44ca90914742a4a538c2949a87308154c0ee899662a677abe21215b464e324a11e2121e23b9024e42123b93d2aacfa261292944e50915e8fa460ee0929223b96242408144c770e6508908912125482aa5892a2265490e04721ca534cbb)
(br 129
(k 7 16 0xd91621fc20c9711f1625785889184c4909ae18a84a6e22a4195e21c172578a3a124b87f0e90c54248a98e758484af0b243c6b91e15e21247c2bc8123e55c974645098a23e3f86284891f2bd5b05788f31465a8e04898a5785788934c314cb0fe9e823caf4cc2e4244af4542625796272852847a32152639c62324f42324889993b474529c62324789e9ae2bcb3)
(k 9 18 0x18a48c1128f99684826e998831525d8c712e26a314468d72bca982944b854d292bd1d44c2bc44c4184194a5d8548579132942ec579470af35d2311328432c970bb54cc50409061ae2ed230bb077205130d646a1226e879d611272815e5cab22368e93b0bb0b14651311948c25a4e4a29732a625d1d22a758508a538c17e0f26c871962166294bb474176548474952cc4ca32095364589d20952cc588990b32fd1515b27648c8d90e0950912c4b31ae2948f12e8784a48316614a8989c97e14a15e102508a294a8989ea361025981cd374ecbb08f95e1fc514ac85d14a17ea3929314284578b345454c294a9a7a0d6978afa2612aa38a2a765d9a6848ac84a92f34cbb54cad8628d31b2a58504749d62ed330e91768d8aca460a515e5d89c8bb3642944c9ae176698698fe8982251323c454bf08e9d64b844c509762324889912a23c529c6065123464950912fc2548d0c138c314358609c64c87494a1c650966869de2ae4dc2944b49493912d4ec9ba265d95309b8eb2ed330909761421d51320c25a2468c92944ca99160b111f2fcb917612e25a6292944c4844895e69825a529211591412044a4a512d48c9d93744cbb38c1734c44d5370bb464b30d920c4645d9de2365f828a93858a3a8c854a62272528458b318e122294bb4dce30a13ad0f05497e16b2fc8d88b29450821e489b212a718b18488672945c98a17e8a96625c23e38cb311f25c8a9a609936434cc50c544caf0af22675828454a264742a4a512f2bc304579d65da1a2962cc2fd150833ac0489392fd650a5504ac913252174d303b966918579d6628398871a64bc358831660c79655149dab64b49c868a3e0ca3452944cbb424f1)))
(br 43
(br 82
(k 8 15 0x40c40cd70a9a0e638bf08497e4182fc73025d09314314f111240c8309592e7b8af11669820c5c821d1b07316c9d9e25f88f0f121e11c7a9167189487490308ea129098a3947a85f8898909451214cc4b25c3b8a288ea4240c8b04254534c733dc22c7a9c66582442650911d3a4c501cd3d3a4d908f3bc3148ea062127a85f9031ea71822ca591b4e4258848911d41b246d39122338978670ee0d91224b4b68e649d530961225048b4ac1dc4a884922116244788d92651d3dcb3058559284408b08a153444c8711620c50ac21ee40a521ee9c841a8212a3d5310759131a6205072123dd210f71613d49107f0e31068384a91310920cef3640ee2a4408710a99091fca144c08e459ee142978248424c51a4408711b24a83b83b86988e43ce30e320c873c4bb)
(br 64
(k 8 16 0x871321fc1d24187f40c3997e1120ea40c8990623c46c6985b2fc970419a6458548508819520992d4bf20c132438e61e23b8439a60e63f8839160f11627a91e71838ca912e758c143d213d47587301f4a923cf710e2542a4f512c6990910e44c3992e1d4424a107a9523a47188194215234c399ee44890929314226548730a922cb132c2a421c44c8f0a9244f104188491e549de0912a4f7077895424979211ee35ca111d22a226788eb1371a6839625d8454564949622d4524c10d7106909ea09550c8f85887f3d477a3a0b13d46092d1b2898758659ea848819d22564248987aa3a2ecf10789273643c4bb0eb454948c511d38c264718bb17e77a1a1ea24425c4583a8e311632c7347434d0911d1550ee48a4e0972aa3a89144c49c49d091ea2e425c3d4a1132254469351cc12c2852722c4a48492726a89a56122254bb3dcb3)
(br 154
(k 8 16 0x1062ec3151308e92e2bc2c4508af0d9434bb06517e2545c8a12ccef0eb08b434879c639412e6c9073a44bc23a6c95b23e4545d9662668785f8bb1667181664a8599d2868732662ec719d617e284a59a61c610675a0e7882a4b91153ac3ad310bf15e17e9c9ca0b92c450a4209538c4b8bf3643144e46b9b2272589d28181f4489761c6999591c69092912944c8194211a658bf08325c32c991372bc2ec71966089942254255332ec43ce3206206578bf0a932c154a2966589ea11311d25cd32061427182c48b03e9524745092e1cc2ec7732c1b2868bb04b8c112a264488b5a56399ea5dc2585bc732662d69f95708b57ca584ba268e848869848abe52c7712a0fa2448b49cb303992e0e63d44c9132ccbf09c91d17623a22c52d274ac4846ca26599032bcf7)
(br 163
(k 7 15 0x1ae02da764782a4f532c57d0717ea18ef1d606b9421de14293899174f51d23c424a5496b3ac25c658a112c8305882c4d72a4cb06b11e5783ac7a90e63a0620610f31c5491610e4ec8f07891e1ea21c5b0ef08b162254439ea3ad0f26e1d63d4832ec2644393b2fce305ca8a7b90306b41c1acef1c6438d71961c643c819061fc25c2593b1ae4585082a4873c4bb0ef2bcd3)
(br 172
(br 37
(k 7 14 0x60a3a4247a88e92b244b308d2e4999ee4dcb338c4589d8e32fc1c62446296669822d1d2128189490317e38c1b47a8f12ccb90b30d621c2cc973ac344849964c8bb03b86292e2342349910323cb30778f1424d31331a65d95e11e0e542421e478893d4cb05f9311b281897196418658e33ac578479161311e24347b9c64dc23d332ec252848869e212e7b9a65481767a9c62cc4ed090c740c4b825c8a9333bc879072062ecd30e932ca1)
(k 9 19 0x869132063a440c3b9d61d6778728bb08b244f71130e532c758bb4242ec778b31d67a83ac5d8771ca898d32065787884e4b33ac4347592210d26e89976099554779ea1d6878284bb424122588872127281c67b9763ac698c749c0ee5d8758d656ca588b07aa823acb326640c6995ec188189884acf734c730752120ea398b290621a48832ca93951306994244c458849962ec7190e0a92ec1dcb33ac4a4848b3095966868c70b33c5270ef1962ec4585d9667a8598d32062269b95eb585483c4bb0ef3d44890f206478bf12e0899763ac48952458788bf12e698758d3206578819669d84e4b30bf4ac2723d4b31ca4ad1320608b38cc712734c45421c952262a448878a1a1de3d5090c39423bcf72ec2ec599d61e22ec698eb1ea3bc8195ea982d8672cc4b8874ac1d88312b1065ec998d60eea587ba0612b12b424970e638c3b88706b18a5790f3ac2be959a610e25c7b8b30872845899613f38c4ccef16634c23cafa265d82d8509422a4469253d4728f71de23a30e4dd1312743ce32ec81838c8715f2ec31c8311d25c5548e93924a5990f3ac20c3acb352c14244cbb0d625cd30e51763d48e8469d6152848468e665b0615e16c1624a8489520fe44ca10871ee4348491e0ee3bcaf2ec56d030bb3ac3bc74820cbb3d40ee958c39767b8eb0490494ad092cd5303c4848d61421ccf71064b8af093a56242434a11ea124b30248e50f734c6b40c1a223cf71623d45099604aa564cd931ea284bb0598831121066587715e8e881a721a212a24976758848f5196196818d30ef3ad0f039996099162358870761626597e0e62343f88f2cc3d47b91d2ec20c2a4873ace35ac22621e7a90920e3bc9b97640c7583597e176698970eb1ea424cb09b97640c3c4d32bc095424bb27240cb34ec39))
(k 9 17 0x1d68a8e926232c32c31c7a9c634c0715a4f51134243d48489c98a788419de5d94218e4c81694249089134ca12623d4758cb25c21e719071ee40c25c5d903424a91131412623bc2446ca4e3a50d115065254eb0eb40c1fc779ea13240cd72cc1de23cf70bb0ee788899d6226848454ef34c3dd0309712a22c4c8893d4af0e51073c49e89926215234c5da1223e41c49c548d317690893a5a212988b354c1d6909622127a84b8cb1761553c4b343454caa9491534c47a86ca2a1154e47a949264264508cb0f72ec40ca942449c598938712bc54a421ee3c42ec284d3152848e91093d44e48a897a625250d1091ea39487a423489c8f71213c47490d2921e298898850a427a82eca1425895f43dc3c4d313138c7590708a8e34c5030899ee17678a1a1d6262659d22d2226939eab284acb31822ec9391331c20ccb1661a631497284284b110a0a125c8914319638c5991e1a611e7a95e1ca1c6438599d635c35c939ea1968487595e4c8778f108b3ac718719ca54a520cb2a424425cd31c6438bb0d3176578658e323c206548e322c3a4b30c10e312e908f10bb2442ecaf0e427a84869a9650834c97023c8b40c3dcd30bb17e718479961b238c832a42564748f92e38cb30e32423a4a16244248184f4bb16652c7494208d2cc3f88a9a64b840d091d63c4868719ea19638c699ee548d20972bc2127b88b0833ac788e313311638cf52a418a0c1474f725cb30909ea4f4749429489e87aa063a42bceb0c51d25983a4c532c3d4e30e91e238c7a97e03c46b4ac4592e23c57849d7d12b4a48e88491d34cb30f138c304cb3dc9912d6b))))))
(br 93
(k 9 15 0x9fa2608d2b4528a9113315091534542c214aa191b1234ec75a0e1472ce848359074a52b0969b211a9493b054a524b50944c08e2a441a128f9e2106246788898eb2a45884a4a534ce311308995a8483894a72850cad0ad44c44caf14a478b111332c44d2b07354c718a509115a162898588b510c2444a8e6152424a511d8706622a1c612123d1949c52857a562528f8514771454ad09050d293c45943b8b1464514b2a1289a460548eeaa8c5196226a1abe1090c53c4948909c654858860a3a3c48492a1e2529a67b8848959d624220d4311e878224d1071a8e2861a5351130c138d19060a6a48826a6092124aa48a3a32919292c48487888d9ae11271848c2d9c64786b0591c45888616c11c10c8f1f43586092121e16291912a189093d20c2b251d4308f48d0913511e899522764a42e860a6a15216ce304b0cc24a7190926a8782e906232425131091494844d4a90b11121e484889952948908f12828ca46568242a1847a0e4ad2306608d48c4a51b20c28e46d430ee24241aa6232564a08aca7e4d5132bc2a42a4f1294f5)
(k 9 15 0x710d625c4094512c6388d8a198e8a86b90936426a5648195e1123149a854a06638508a925225c2524495e0ca0ba264c71e26288d8f13648307f08d1426b87aa6a3bc733ac1ac494d922a5f84a4af2460a91b21ea588548ad1627497e2bd0310931c7b91647c8326a41942464304a914a22c3d47583653520c5491940c2a4509152062945b24615b16c3c48b43c2947a88d2322c42643c4ad0b911f10258a060c21a42e9521e24649090344c8b05b2360a9232ad9ea41826a5687a9521228c8aa919265030913c46b11b08ea36879de5f87a87a9032fc284818bf1623591e7183bc3c4c542418a78877a528389088195271a324a4a384e50324272872a0e13240d150358734a50908498a2c4f12fc1154246b06b22a112455090e677884a8e40c9704b051ca14244244ad150b5afe494a18ef514b91ac9085c8a122cf734c2466288aa062c426a2848ca0624241cb114a718304b10e3464688890d14a4848468399628a9ea2062c4629d216223c23c330b12042441222d9161ac508a538c2588489914223c528e614523c8e90940c3a411f40ca1a8a8c88d18a4b8848474e311d25640afe1dcd33dccb))))))))))
(br 100
(br 145
(br 123
(br 132
(k 9 18 0xee156568474a8a6eb081d54d41c41c558a18feb6826e3b97623e11e9b95622612c22c93276232558a18a2a264dcbb27d3f06286d4fca913113728c8a89ba3226e8f85d91514689848841976a281dc910b716c369c60f62dc56c56d5514d2548a94623e286899372ec2a44b4bb16e534e354c0715148c93723e5d85b2760bf24c7189f26e4648b4fcd108ca8a2944f8bd0d917a2847f08713123e4596e16e1aea99192545485055528651d2d2ae4e5532a212d09698a4f8b755c97ac210218a5ca3a25a558439471524e42e21fd7b55d2918b09f4a450cb695554d150c506caf6aa8a12da2ac8ea6e5186093925a0af2445588715122a21ca36dc3057b08117b4a428c9d06881ccc51dd3b0a14a41dc4f88d2f5451450e255b3a5d8a10ee3144183b8389225d8ad27c5145289f21c55c7f0950fe1764f96e1762dca909493e0d927c570fe1dc4391610618c4c93b2fc4b410ea1a8a27698955155474c594e23e23a12a8c90e2dc9d8a92ace34ac2529d88b09894a4b49b89684592b26eba8ea5185050725a558a998a0c54dc254ab47422c21c54c730751571ed3711e29a5c89b86ca5694946aa86083f93126e464ab18aa28284b912612608b5149f2b45f8a296e1822dc4592a08b554750498fe558a90a9314e3030a8a2f45494d09daa22849692a17e234475271292a4a50a3ac24c458545314514c12ed210d70830a92325387321c2a6584a70af41c6b9371ec13a8f8a9a0e49818c4b2760c6459372fc1728c898ab62a62e50711614517241a564dc9f0508c52625c85ca0e4648f89d83b1160d756c7b29a9b803b17e39aa24b49512b454464b90958fe18c752044b44dd15274a305152b14e28a474bf5441fd0708317e5484dcc5a2a25423e5c883515192ad03)
(br 138
(k 9 16 0x9f05c93e47457a564a483027c5fa8a2a24848f15f2ae94a265249e91f4ec13e2dc5f8a709aa266b98b24c7b08115b2740aabda6e2b25c91f2de09123c264b944c6bab62d92913703d94e4dd5b09f0d10ee3d88f44c4a4d75ac5eca1847a425c49a8398910962f63da6e2f650c4f8909ae949034ec2dc204871374ec2044e8aba5226a2b9370c62dd1304a8c64a44089113a474439ae2ca43a72b794708747c2f52f56427c6ba5213289894a760ad0e2a88b7474b94aca308317e8d829c5fa3a4f4ad94314921ca194e2fc26a4f8aa94e9591f51449d3705f28a0be48850c8123c2c55717aa98ab93e0eeaf88f1cc4aca993a0ee1023da6e898ab889a4e4ac9ba520d113e3989111e274af091068a3e50c5392b21c4687489094e4ac4793e256146318a114e0e24f9025c8a9a365d89389389391e27a9aa6e17a19a49d3715e8c92b05b89f3345791d14e23c9391920c11e4a84192b15140d1d06d2e423cbd15e8f84e88f1372562063949590a2f4b90bd19a2548ea3e12a2f44792217a54c8192b2bcbf15b1271514640635048f214bd0bd4d44d44dd272544d48c84a52b1354dc335196149692727cd72ac47c23cab0a1a4e5385388d0ab254ab8a293a5d8bd8bb44c11e8993e0319764f8c1132284498bf14e09f91e7292b13e5591b2442de9589103d93e2b427cbb16e898e62321061fcb717e1a25d85647f08d0e24a4bb1064f85389d17606a0fe2c93e3182c89c92b13e509565c8558559ca23c524a70ad0a111e9d87b0a12ac9f334e3)
(br 129
(k 8 15 0x14e28c08b4dd452623149d94d2945c8538a315213e6283f8c5272909390e55246291623e4ac832625c88387b08147c47c8b54c22c9d811653aa22fc484c54ac1ed1f5142be778aaa0e2725fa360988428a89ca3e8ad3bd490524988faa8a5611614e28a778bf5451f1492821ca9c93b41c0fa958a492b2fc295070bf47c2c4952a4ab4741492046289da62156149545072c2a98a88ab4ac1ae47cb0a92a2a3a2be58424457d2141c585311ae56d1b26e9a80fa5cab24d44dc4dd350af46c26e488cd53446cb94c42369a8b935c1f458887122274538b293e31417255a6214e6b817e5ca8224c4f87b15a2c4254a733545018cb90f6418a304094554466ac209f514314439724584ac538fa08b0911caa88fa778aba620fa8381b24293919ac594547cab47519046c95a9212146d071774c428c5ca3e0fa4c45850707d4ac2a6549351de8f95624228cc54752d)
(k 9 18 0x1511761ae49c2b25c97624d211c61ca1213a5352ac1725d8ab1ca968102a88629724dd2b0a8a420e69b8a49212565c9763344d47793d07f4ac3945445793d4849c85452b1de26a90a5a24849ca99791f46ba921353a4cd1392a28f9561350a3524778a89352ae5ec77956b0a761760e22a6318ef1525592614a26a2927792129c176b089daaa4dc9f07d0bd47c24d212ace3474156524525751435952712709ba921721724f949565653949a89c89c951093296719ca23ea489ca6a8e84d4ab35c1352a4ab0af3947799a8c815caf1372762e4a325626e2e44784789327c8b05c93e3045888738c2342358907d0f662862a6210e409760da1de4f8a32562ec27c4b4a31765e8518959767285e862976176478439722b42341ecc51764f8498bb2dd213a44ec3b9530bf22c2545e95f28c234628b726a2f454d612ec27d3b17ea28548f628c958a98bf2562b428d2122c3a4515212ec176a68934c40915bca31de2dc1764f89095a2441cc48946af81f52155c54ac24084ed212720a32763b97624231815ca322d37051aa2146628b72e412a4389889da422725353f26e242314315392f49f0bd264514ad09d9265f84f8992dce347415228c579ca1462a45793d48424cef14b14b28aaf9372b638d3506288f1465e8d90a324c1ec4fc932fc23c9495e14657c9f95713e438c58731724fcb722c2b45882e5211ca518e316c12a2a4d90c514635c5f97a0b6ab8af0a321c28cb74ac2f45349c9216142c44981dd5727c1dcbd5144e45344fa42514c50872e2b284382d8b28ee4f89493d28a3d9ca2424e4a28af4d4bb4651309a85d8ab26a31866aa65442be5d8ab2a25552101fd792ac579553bd1d1214a435c938ef4651b))))
(br 119
(br 134
(k 8 16 0xa10b70d9234a08c513e4585ba521126b849c49cbf3643a52d0d925a948a089f14e365210609d24bd1f2ac1814a41825389d4b4ab04495643d1f18a13549ca290f0af4842ac8b364998f623a1229792146c20c4985352107b096a8e4994ead824c488bf1169891d054ab6669b214b29e5ac830a9a9eada662b2122a38a3a3a2bc5c95607b29c558af089232335490ab5051f40c56c2252923e09108952caf0fe2d844caf24c4e8668578934842891f0a130214a908ada5a948578a09ca304991ec2fc1d5210931812245852d17e948285292740ee3a4a492915c225471412dd1f22c4b4608e52422523a89d2acc316105585e98ea294a14e2942ac528bd2fc4f86c8ada5a3ca6248428a28a5592217e294e514d4851d2c24494925224429ca513217e4e89698213224ca907b2844f99a0a131c4589f44c1f4b71290e528a4b4a513a14a4c89f0c12dc51490860a5a41cab30ce3)
(k 9 15 0xaf13e4ec5bc7b14712d4742a28e857a7a15e929622429495611d29c949331b241847492922162999211352744749d98a1354e490a522662ac8ea5a61817255a424b4498c71272722ac272a8a7618e968aa843a42244554c746d1d25210e1564747d0bd13d2ac8f0538f66389313b2724f8498ab29261a327182c54924205ca421169893e24a5f816292a924b4c338c17a9296b12530d290b116e2948d9261263143149e9161ec1ecb10930871268f8d944c21c63893306a38a3ac224a50d5914753460d4f22c51c4383648b26654d7b27c4d4a48c714e53d4322c9c9335ace304f90254c9f2ee49c4c427c6709f21d47126718a9858aa25f8a89452dc50c628b7584eb029d4329e2fce316f2dc29c930b718e24c53a7a8da3a09693a5b87f08927c5891f0b712d1292dd131454c444d21236499d28785893315615616213e3f9864cc4cca73a413730c8b14e14a55a3e3645344989a94e2ad210c50c747c53a5a1771f420e3e8fe28aa38d709f04fa426198a2a61532c4812362ac6392626253d3313b10e51c4184198a0f22445154724c14524547242558a7a66538bb8d707593ea98122a88b15149093129c1ec538539064acc7053aa222c2fc838c724d1b0988875e4ab36429c30c5797254c2a62e55912a1452724392d4bcab0d92724b46698e8fa3a1720ab4949a94517256cb104f98628a498c714729d330a6a8a272638a29394d4728669728f85485492612218e8e95627424cb108e8ee494a706555f5145593727cd946503))
(br 129
(br 116
(k 9 15 0x3f9350ab2748f85f83994e13a558d71861162741dcb907f2ad1f236063244a28e508d274274a52c5510a513a2fc122394c31725189b8a29964f8a73145444693509b9d62e44d43b94a29c2954d3152113516529a4848398a96819a498b8a3e9a9472be868758cd17224c2e2a493905c906ac87724537334ac81dc5d5146549d2362b25caa21d6137544450ba6556d12503ba8a0c61324289f2e48daa24e4515595947f13711b5444c93b0b6a6e758618639ae17e9b83d8eeaf8619210c35442745392120cb923428aa49564696229c2fc7929e1425693f5c43345887293f24453ab213b0d7335492b20cd154a730454c28c1fceb0cd29d372360fe335455440feba850ae290a6a09b9467584997e14627c4ad592e45398a8a8998a314e23e2fc5149a8a329c28a55933504cd0a399a4f8a296203d946538514932b44f8499626b821cad13e26e5889b86393728a8f9563142fc1cc41956999d61322ac58858aa20952c5330568fe27c0fe7294612a58a2a18e2b456d1513e2c49309317e28cc530d19)
(k 9 18 0x1452ad1f11f1dc658a99ae2a69883f91f4ac24cc71450ab9372fc1624f9ae9985447f07f51427d331372acd90a3266498a68c713f514334b947c30c2e4a312662a321ae4ac638a2a3ea389591926614d464d94840ae2422553730c2e4a283b8518f69b8544a2a6e3f82947f0c720cab0ab8a527ea290e8f89b85547f18a8f88f906a38988558c747c9312512b13aa284ea6247c8c85689294129a518564908ee2fc8b4dc1466baa61452328f9566ca122e618a51d2b1960ad0c62c83184d57525e5547f07f314a39461ec51caf12f2ad37031d474ac9b94208d15c25479172518fe1732e47b14220c2e451c7b2bc4dc9d10e1426385893e242a289335c4cc35d4f055a8aa3855951126ab8335191392ae9a98e15514655cc315e2ad3747d150b995e434a0892a6215e3351913730c464ab8519551969b92b0ab1652829ba1a19650a2a21a21a8aa8e10723651d4f24c2a2454a117e588658868af12f4dc5888b27c4ec274cb1064aca317e0ad93b1dc3f89f07722d370a332c2fc28c588ee9594730c498579191651515650941cc504e907043a5a5c90d26e4aca311621a21a5792608117243827449896a58aba5628c9b97e10e6582f89594a24c438af1371dc5c8499621161dc9b97e61a3e728a7))
(br 131
(k 8 16 0x4846393b4a407327cc514e21a4848ea561ae2949313711d584544545354a53b08713e2424752b10d23a49894894ab652456d2b4ec4b4842f843a5a23a728729421caa88254a73348986688112d484a8a5226a2a29497b2929d8f651831c9314e14627456ca71ec29d4b2564191b09107f334474c113a2142749513512aa88589ca5581824ec4498e948464c747c1469098a2763143152d1212249f11f1268689a9626189c84281e5614d44e92b0c3305290c146425261a1a272c088e93923272894aa21462849a8948a68fa285270e510a25a629721292e69394a14a2a2938a130c0fa5e86092d43d1d484bb)
(k 9 18 0xa19370bd5155109293a28c3889895294823d194542bc549431154651f0bb08747c4991a152152ac9c60a8a6e3b943053ce32549782ed151c631249a266382a51314f5b4af94334452c50d130e355c9b91e0932f4629aea98899291734541322ae68a2651d530d935c54d370930991a24c4a3889a6ea99c615e4651f0ab9c651c5d8499a247c62952bd838c21d6105793a28e5d8d918a2f4bf49449430d4b183083296548a59a243a3e0bf38c6c8c54649b8ab8a28a92da152aa82fc8750c62a3e2aeb082ed451863653712d53c1d462a32ac8498b713e142274a089f2a2718b984c9022be5daca2ca1262748d2865451f18a365130bf18a51c464d94bd3f0419b24a471838c8331c3f8d70e351c2a4e314a2a4c70a09524e855ca93143f827462a3e28e719161c64f8af8c50ee6582a49d2bc870d918a17a21c7f17b47c9b94610f15118a97863a3e57c8715105ccbd90e92961302ac92f51c9b9761c62ec28c4597e1fc17e5d8a3a2a28e7190e17e196365554dc454a88ee11528eba9ae3189f89f0a30418ae4a8458af21c4fa8e1dc15c1dc2b9161464082748b1c64382387727d5704a8ee1fc2542549d8eeaa84a9429b8ac82f8772343f92f31cc303a8c509f274a311504f8fe6c89498a398898a591327c508a912a21ce30ba8ee274a382fd593648992922c1375cca7a2657c12a5095f095315592ecb74ac28a5b817aa2aa251c1e43a92a28e529760a11415555108b4a44a56123a4b4c514d1372c250c4dc8d5142c29483b8952529baaa28a16eb094315f4b4baa262de5453119529a8c9b229a4b4254c38c72ee29a2354f13151d450a3aea3a8a288b1421d537053c9f12a5b97705691a13e5ba8e4dc54aaa0932a4c538d21)))))
(br 148
(br 123
(br 85
(k 8 17 0x2a62a68491f20e1ac23a54cbd152242779011ca0fe2f51546c14c3594617a3944d4938a94eccb0a2a2a1ca9d90921ab188e82fc6b9312a493a1a127435070d71ca8c89a9191ca8da661270fe0ea5f90123265953212a58b288494613728cb6a2a5141ace5086a6641c5249ba2a0d68489f2ca8c8b110d474c38979155f4a090104faa284ac6b588308494611220e4353308a93e4188b2bc4248713322a6ba8e0a926a51829cb726a3bd7d1635053b02bd4b4d45b89b907544294a8a82212514ef54d2b07d2ca15347c9b93b2948390108494a8691922a1de212a288390a14a729154744b480919096851242868fa4ec2950722a21a3bc9087d425270a48e512149c49cbd45427d091152dc484ef0e5464b91351161352844293e06d4d48495222a4ece5334e3)
(br 113
(k 9 19 0x2945150122a14a2a5091351a239441cbb9de4b92f0e521a22ccd0a72563bc20e3bc9795719b4aca716ca588311625c12e9d99604b9874ec3b09db0e25d2b1065190e11529c4548718f14324ec394610a204bb21c9b94b0a52fc478b084394650c9705390721c4b8bf18c61d770c390e97a76a984788e880845a125190e10e424bb0874bc5fa8e14610e1ca4b89095220e2a4a713552c77a7620c32d4709fa9697863c14652aa68997e498a991308090922a18c3faa61cd37054454a6e8998711541c26a9092d4042e2778a9424a2a761b2109364498498d65688a97222a4292e20e44c284a3a564182e439a2a29486a5e4f84ed550a292e276b389593b61c41a264bc18212e8e96544c8093505e92144c8516723a4d5190a149c2845348d15251496965424728fa0754244b51f23623a8a91908327646d2715713b25c03b53c975ac2ec8344c28a778a923a2149a8e5232a590e0a2a3e2849685093e5950923a46c28c85097a560972144f8a34ec215314542f5192e4b7)
(br 101
(k 7 12 0xa585293116720e6b9262869584392b45426a4b81cc8d57c5185e93515f15f4d5211ca49895a3a898438d14544ad090813955110117e08b4049590e45484a8649c294a94ec0fa8691520e49c2a44d53d22a1d21168090722a468898afa3a729274ec7b025d33072a964544b92628d7b0bd08a92e2a48c93b29649a7e0a358c2f5434ad2f)
(br 93
(k 8 15 0x20c54c14284b0e1065796e0b614ea993e26e9789b88494614621c28c9a93e8388491513e1469b8bf4ac4248f92b17e3bd5315f21c848b622a9b868a0226e0d680a422fc8f84549f1374245f8c60b94544384fa123bd070af24e4848f9012dd434ec3bc4787797e49854c5b89090e368a525e15e3bc908a524c2e452a8a8d85285f8ef1065782fc4195169c548be0ae478af8a921c1423884395223457cef11e1de57c9315f4dc4842be398a524c4789d14611e5497e9d89d8548a3142238514518a60429423988711d53054cef284458931524196e15f1f44089d8e62e47782145328a448484af94514ca10204284398aa9b8b91de2994554c4784ec8f16c1ca4d4908a328a2ce3bc5b4ec6b27d13)
(k 9 19 0xa08908e52c423c8d0d72ae25d2b13702a95a3588904ea6a6b88f27c4d4729529d8b88478d703d1ae9b81ac9f25c5fa764656b0398398a64ad3710625c25c5b0bd850d8561c61d6f03b57d3b10643aa611920c0be5f85f95e21c41ca10d635c4f8894ec7b0214a109daaa4483889d87b1ad5f11c11d1aca992b61cb90812764ac4597e2ce1ac8f95f1091434549989f4ec3d92e1164ac832dc0571ad6b1161164685157f1a2a583d866a9620ce507b28c1f46694f0d126aa58a5aae29e1d8869352424589a90d50c52d8b01f91627c57c15c8b3bc112a088d0b3a2a4f8a5a3a35ad60a791abd845ad6c196e17e52c23435846906afa362be05f25d4105f2fc27c7795e0e24f94f57c28aaa8c094f57c8f92e17c478b0841abecd82f87116e3bcbf1ec1611ed5708b07b5957f2862ae2db0e26a1b23d8429352dc2d8364af0bd21a5b874a6a28a23c9f5eca8a961b209e5f85155f0bd52c970a5aa22aebd817e98afe13e4194d2ce35c83abe3d8a88b62be77b161351aea58458be11e16e5f8514bf3bc3bc9f1ed6b06896e0bd2dc778a91b42dc370b71422a452a421351214746d2bc3bc5f9b28daa61a23bc7283e90706693e358a320441c4385149f1de5bc971351deaf8e615f27c13e449872bc59cb706b52c14c5b89f08959c214b09de0d66083bc732b49709741c3b01d96e03f25caf2962f846838a6a2e27794316f17cbf09d2422a42c2408bf4d4d70ef10e27c5494b23d3b24d13)))))
(br 119
(br 132
(br 113
(k 8 16 0x8684985149f54c8992b5545292528a484728bf30c2a689889a8a5b8ab55c554126528aa942a98878aaa0ea38a994731444d454b4156a984785a455af64e4870ab24d4712e2ec10e548a294224a558972dc1729c8b894a24c2850d0a12dc4e4ad15661a3e2361552dd6b18a4944f8a503c8971768989f08121c5593d19aa985d8a713e26c4c8ad0b71763a8ab12b5145c44394a14a92a8e6c84dc27c9741c4c81424b9691b45f94b514264c294a2aa2aa24ca713e72824c3cb3a28a4b8990bf4e4c50ab2b651460a7a29641c629274b41526288f15627c2a468a0e9284685c96115a4b84b92627c39499145294484ab4753b)
(k 9 16 0x7d14221c8f827c6309f0f2a988f27c3d846a7a286b389e92613d1ec4dd43126978ce862ac2908c197e9d8a99065d80f25d9b22bc9b0ab0a596e25e5585b99a1561cc8f85590643aa614f25e23a4bcab64c9c93b0cd27221c4ed2f54c93053d212dd4346c0a54bc7910e1555349da421452aaa785593b41d831610e24e53d16921e4dc2f4604af1b255c6049b0a54b53d09e8f295853d4525a26e52862a7a2d292a5e136a5aa60a0a3e53c8db0652c9590615e14a4f857c9f11d4eca089eaa69584f45f96e8d8a3a3e1763061b24e8a113224a4f8a51cd2f50ceb09d16b1360a7aa657c4f9d6c191f2dc1422a63d88d15327cb72ec15e4f89b21c4b41ec18a3d96e758bb0b712e3584d93e9782aa3db3650419ca2ace4bc2bc3e96e31d3b15706b1ca2fd2f0b70550eaaa8a5504294a08a08a0ae2aa93d28a27a2ce96a5e9d86294510729425ce50e514aa684086d2b49f09b0b0a764c4a0aaa5b455d3d09e93234431d612aa9684b5551573942952f1aea6855d4d29ea2831541142282aa862a1e9c88389f0552dc6b95aa992689850c62a0e15e9591312b132728498aa8472844f8bf09a4e902484b88e509d12b0d6729211265787f55c09d2fcaf15527a41c9317215e478499452b4484a14ec2844982fc7313e1c48694a1b42ec8115a0e629452d0d27427a49a8a2c22e42fca5132274c54b424c5b45ad554ac14aa09312429e90d47cc3))
(br 131
(k 8 14 0x24a24ab385452544c2a4cd2b25b44954d27a0c319a2264fa5a13e608b14d43341d6a3a424b427c7191315554c2c2969812a29d90aa095119a4849684847f51c9d94a2421762c55530c27614a9090a2a4ab0eb0bb1c69d84e4e327c4e4ab18692843c24d3b13e898438af3ac27ce303ca4227cc33151d055a3a13a21430ccd0c3485550aaa424f4aaaae23ac090a2849d8bd089334a50eb1131264286146144f97642a76176618499569681425d83c926b08b10c15443ac55896986908cd4d42ae24d2127611327c3c8990eb12630caf4b424c9d314e90bb02952125aa19530b699a999862ad0d)
(k 9 17 0x498538b128a9d9470c1a76bb8439c61132ec998899d638c3652527c10aa28cd14926a5445c52d27427d2530c27c4c457c9d9572765b90a2a2a9a26498428a2a2654ceb0b70a2a264f8429265d89985454554ce31470a2aa25855311326235d3b2942a242889a4261813e8994f28e46c930b72ec4f4588a8a26a984989f4cc54ce313910a6198a13e3ac27d330bd11f2dd1309b46c61a4a8e82c53307b13b2944daa623a5b8a993e3063065b96b1872a22c23152d09d09f2ecc154ceb0b72769585d84d8a524d1b09292d11d514b707b04fa8a5d85152d13a5846693924d530a292628a126aba3a9da2674854c9309f4ec1128f95326611f2254b11327c2944e85892618a2249f4ecc31132769582dc9b46c23e294c325a29c2149f17a28e498438428b91ec4949f54ce33940af49c62a922fc4b45d84fa4e1424b46ca5e25e25e619269985489d25e29415e2d93e24e1b297854cd925a2742be99a4a5b9362a64bcaf95715343c2ae5d8a9ab666c2fd2f09f5052d06296e9085d8af17e26c338c73949306289ca3e44854d7f2be554ad94325e9682ec24ca513a4d52d0b6a5a44ac216e5f986898ab11f23a25e56ca58a3986668a5829d5313e52ccd14730d0f12f18699861861a4214a26c294c34bd270c38c125a5b83055330c26c498bf4bd1338d0d)))
(br 114
(k 0 0 0x0)
(br 117
(br 128
(k 9 16 0xc342451d450a290a5b9462c4578af9561d44b4b728e8d93724e2bc8faaa12730c5587f11a26ca512b25a4ec508518cb0e6438a698629e4998a90851c8715528a618629262ad4905b91f4844850f12128a6095724e275350b71262ac9aa7e1472f69088b13b54c4cc41d3b09b11671842946a48a3871a869d946979474ac9f9491654d428e4296554c870388c55141e52105723a4c485097294514a99214d49312113f29448535097514484b2a365581429589897e4296e548b492125a24e10f26c26d271c60c115489484182ab8284a91864b94716e95897a7ea2821422c214c149c5792d096abe89850a5e90aaa152286a28a2a1228e20c838d714226c47a424fc485272941c40aa514cb15e3e89392107d43c89a5a1c649c41d1922641a6a4f8a284bd4547c49c50d1f1362a4a511f59447d572920b715447cab05505544c9f0ea0ea30c5baca1865294210612d16c7d4d414aa791923e1d44652f054aa68988fa6a15654d0724c16546c24eb2a3a27e8fad21272a64bd652264ac3049faae47d4509791f232a2a9228e2a68d8368a3a929393f4b411b515490ab15f26d2d15549c24d1f4848531c2262659d2924ec2ec8504f89732c4f48523647c4fc9304f4855144ec5793f07b46c2e90f2956908fa8a54d8d1134d4a913509f2145f8ab16228a4d49905f90a52a5a15215e15e42842952528578aa10a2a54512d4d52108d0610935eca189d2942a875424d1)
(k 9 17 0x4fc928b29a20388c74b5811a213e608a94d454c1ae1fc6097a2f64849c89d8af54ca91a2438c70bd15128e9094918e4fc9d92613f50c57c54c8521ec296515f25a49ca8aaa28654442a42aa8a194a12ea993f51c2beaa93f1212152b13f4942c466a764f86b8a50a524a3e89da3e55a3a24218227e8c92119a4f98630a2f44855509317a2c53512109f55427d351352425598e2420f25e89d19a5289098a1650454d4484554b42758118a409d2050aa615e438ab2f65e8a48c190e2ac21c23cab142a98b692644c5452134430c68a5617e142334ab0e924c504c32426381962bd514ac4aca117a0715453505d0da1d2a4847aa6588a4a821021c444c5d142214d107917a234429391512bd2127d151451454e42868faaa45450d250bd56431d3d41c8d8a185c813ca124cbd44c35d4b05097a26d3d29e585134bc17a8991611314a314932a444c35cbd27c4dc2344da2641c5496d08390ea19a2a98898870b92f41565e89f41c2844998e26e2bc47cbd15726e0d65ea2631d715ec2862ac618a947c2a4af85f96e30d3d26e27a1a250c494a921c494bf18627d070c50ab2f54b25e9f828eb0b1609326ca123e30a17ab0a861432848f8fe0878da4b45eac227a5498a1363a8a986592d41c9b91b14d47d55052a9a25e30cbda3e4f545023450a261f4a1846a3ea287515260a420718baa391d282282554a5a86276af89e8a159451d5305b59b44c9d9532869782ec4eaaa5940e697a8a0abad252d434940c6af9060bb1c44194625e4c4508c3a868a9131570a951ce327c18c4841e48b3641ac57c8a94550cbd15f284898e31130d7364176409361427181ccd72f55305bc9b54cbea5e090a3a286978978ab95f17651aca358a1a8e54c2fc909c69d96e10252c29432c9f1e4284a31252fc1b53d0cb4bc13eb0a421421429092f31cc34ad09))
(k 9 16 0x214485371654ac9a8ab92115715724d6d1094dc15a96a6aa9826eaa9354844d52d30c32cab84b5532dd27086a4e12759c5489b21a9685152754c95a5e1a226e9a89b93e9d8126a294910a4b56d24e2124b4c28b595751547089926304295474d42ca19631c908d112d27c52a8ab68528a49672a6b2a4e978594c708b4841822b4c74d48685693e127424a530d0f08509f4fc0aa4fa420c34853504f896a6a294c310a1ec5ac9331c2768989b21233451ca52a50714702dd452845547531c28a499a22a450c52527026d1d4b40fa54aca5b854a764286393f2951b14a448f623425d530c321c3149308d1125ba420a512715a428c50ad4d52113a4f85542b535136315214b42ac484a992730c9da3e12d26a27d1312123e52a1a11630432c4b416e45a8a89a424350f1432a612157c6298649c55a360c34b44b4a112d46c0c325e49ca109b24296a2652457c2aca146d4517b24e8f838aca0bb26c2b44da262ac850a112144c47cad4d4c709309a849849a42af93e17a1462bc4fa42a982f49331c2c4358a99264da2611d24c95831d1b54c46452a6627c13e9aa765582422f495a2624d5f26646c53c46c3028d93925aa1a3aa385c8bd2a217a172408c74d427d3f13922a95a765d88a8908850c12424ec95a2a408a505da1a9a822442a860d69a8545354ec2252b11d0fa0814d4485151b4bb12110a334a527c4d44284989a97621a44a5a18221565056912669810a14e42b62848104091260921454c7025a36a424ac9f314c341ce9)))))
(br 123
(br 85
(br 129
(k 9 23 0x22a514989020d60e35147d153424244cd11f21c244a3254334a50b5a3e5e82294110d57c4045acb3a562563e91f1534c48515f2824c4e512f11b4e45cd3123e23ea0a2a17e14147c90aa2528fe2ce2129594f2622124a89c8a8a0e4c4958fe31866848a1a12a24456a620831b4af07f0e25282769ca0e38ca892b20212298836a423e8bf94f17d4ac3650d55c1b454d412c68f82450707f182404388fa14629e54d4147c874d45ccb38afa7e13f57c659071cc32c870d90259c632cb095914e09162cbf282b5af22f2b98af9454353320e05e848b16b58338408967183694e20d3359d771b11b2b185ac53a66ab85385fa66a782a25049c88359cb9aee21a578b3a9e1b29fa964c42aec5829c9f8fa4385393e2ae8694f4ac08e719312ce0fe0d643a0e58c25a8395e12d41d4f08315e21d2b51c614968ca92a4d51f46421a9082fa1a84e47d154914d45450913126a224569753640ba488690e220447ca50890892946116214a21cad0811125c8489811624847d5142249f8450611629a8da07d4ac2641746129a132b0a9207f1853912b2042f230951504276489514c4589ca19505d2c40ba58aa6272449221124c4589ca4a8b0897975544a694928232a9f8a88a7a422e69591923ea281ac1ad494ec9587d23209a989ca2a22be2569d9474852d11f14a48443931364853bc41c4b86709515e12a47d651144ec2ca3ea561226582e9de1624a9ca1312c2488a30991142c4952fc106729010d220296880a4217e202358932bc3bc870bf3648503e89c86708faf2a09062725f9211344acd90c212b32c28cbf12141d01294a9)
(k 9 19 0x5f89a8849529b89aa3e23e7785ccef09f28c35a0e1ca2f42241cd7307d14f29c448a68689b877a1a4cc6b09995343416e49c45a1ab98399de5f8334908d9434d70524778d214e3bc931495944d4d94344546ca624f4830d921a2542dc35ca9485010530e628e2ceb982bc8324c49c5447f1522429aaa63183f89d922544276635534e453d2114914f57c833bd0746c26a9d8a3a3613b0a339490a0e4f49891f2c64dc28d0121a1061cc4d46327a2be3f89eaa249d1b59c06b1c429c634ec4ec9314720d7b049af63649d8734fc29427825c5f87f24eb397d4344353f0d70728955f50d4653332c2dc7490d0951491fc2551927a0d946486ac614e4348a96e3988084aa122a28a9631510d764cb191926a1722bcb71aca30ef11928c5cc5196e146a8832d635f52f0b2880ac249d4505b9011ac6ba9a564a89574cc4182bc93a021ac418711125788a9220e25284291526a29464c6335c2947f0830e22dc8710d49c999462623a459c8a8e9127434455313162c85190e2a26b85790d4cd73072a6660a8e0fa36422a3bd731cc848438710d723e938a905c8d65b90928d3b0831ca14a3e89516721a28e5f91f0632126ba4e10627c2fc20d674548488f8b9aae838389aea88b996716717ea891f2dc22a90883a924c416c5e85e8fe3655129c1f44c50d0691b22bc9891520c6b8a595115155d074d4544849453bd534ac0a29dea997b0a522a9f8a0a565245053547c4543bd1f292bc8a092124e4ad67096a5647c909371f41c42829aaa652c9089d848aa24b43f9213bc21c21c8faa652c4856749d07093a8e28ab192b2664bd1902dd212564d47d09aaa60fe9590e13e668a51270852923652b22d011150b72e4488a54c425e464910913045e8990711452248092a12a6688c88312e2644a81a5275242dc93394255351090e53bca5434e3))
(br 91
(k 8 14 0x831de05b4ec8105197a868958a746cbb11b24c998398958b0a765c93507343422cb08870bf0bf4855529e4f4b39313bd1b0630c115e5e8991468684cd1b13317eb58e617a2042e6a29de24212e77a362c246cbf4ec9312b13b2fc2fc8b10625427617e5e8870ec2bc14c5e8fa1cc4391618728a1d9de08618c8324c0a62fcbd10e3daa612a29e4393b1532f44ecb088daa64fcab94557cbb44c2144f84292a39410a3e89323e4c825c5ccef10228c2fc504971415cd2144c214e512a09592a3ea029d8869212821828c82ec7d05fa7639a265e82651f24208113227c4aa7695a1211f50444d2112b25a2568f8851413944ec96a424a8899212565e89d83da3e46ca392f1214acef21ce3)
(br 79
(k 9 18 0x16c4d4909192aeaf81ac730b60e5544909729d81ad2b1de2c2838a28b921a60c1455ccef1451dd5344c0e62c2aa9513bd135cc8682f49dae69783148688694e958ef01dd3b3bc38a26a98b60912e42e42e41ac8d57d130ef16357c4ed1315f5ac2e69da5e3989d8af8e626a899461de0a61de39a760a91dd131730ef4ac6354d372ec1028988985d8ef4dc97822629976a98e63d88329626e1354dcd710646411354d370afac213744c5c8a75cc44a765d91606b5ac5853b4cc101262485330a8a764fca5886a9a5ac810ef08b2964ec72abe15a46a8a1760e215a469022a4318409dea984656b1760d69d86baa606b12e9d8bb1dc7344c9304193f4349893b20e3bc57c2f46694b4342b5450972e44345c9063582b486a960e69d8b9083a764bca316c51c5853b1069588983b8530fa1ac5388990640840a8a1cc7b13f0ef17aa395f15f1cc9d84187d11231414cb114e4084e49892d2426283c94a2264c4e52e48b40c2c2484ba8839de28a6294d4ec2769a8849de44c276849133148cad64bc4d436825a5e5444685512a3584ecbd3141c48c9264882590a1fc45a9608d26a20e9d8c62264582423ea6a9b89b8fe0772ec3d887314545870bb3bd5308493511a3bd3b07f0a60f63183fa56a984642f46b2444287f52c4ac869014bc17a0fa42a7629cbb0cc0872944c8853144ec0ec358ee1a44597212611a3594d13221c1ad4b1165692e1762029d84284ed452321d8a28d689899af60d60ef4ed1326651c9705d8a30e65ecc512f46477a6e25e0bd1ad3b52c1133155322d731030a531454cad20ce3)
(br 73
(k 9 15 0x10d0afa1aa58539c63bc28c52ca740c5d853898898a7e2be458458990f6538af25e8188f9460f620417aa581c4ad0c64597e1122fc398832bc22c4b88728d130549020ee3bc732ec35c3da66a98818ef14f13926a838778832a217a5fa262e62fc43976a982424c4544ef2bc14c419730bd2428983f9325faa6272838cb14eafa362a2116658bf07f17eb383bc8391b2bc294459968685f902196204a30549065d84b8bf38d470989de2925e56705f9dea78a794e08957c3bcbf0ef21d130ef2a42a4cb07793140ca797320e1352fc0eeba8ef28a1ecbf57c2fcbb10ea9a2611a4d4cb04b857cef1ad030ef16f2fc0ef54c4697eafa2617a484cb46c730a493113117eb0a0647c2a2a98bb1525f5070b11762a2519310ad58454a260b14d45490932c17e17e8996232c8385f95a0bf40c8394e8d90214b13520e2d85691a5389a8ad1de4b85248d24212e9a99629e4fcbb85b48d17729e77a0625a52d3528e47cbf38d3b)
(k 9 14 0x1cc32c2487308111f54c398af14cbb2660a52fc03f0ce5d94a3983995e2a43bc549028982f51320e1ae2ec8128c35c538898d711b29d4f0ee10251a061461465f85e84b8bf394818424bf2627794a20e2fc779310ef2622943e92e0bf254989274b449d871354dca738c38c0ee658264e340c5194e0ee1968192e19657877a3609e13738c771de46cbb4bc39477847ca30e328e2c6a299695871a9615a4bc4bd450f6538ef2aa568b151c4b9c609592e3bd4709591f544a32e44bd5f40c14f35c83890831a0e32caf25e818e30e329d1b22608d94f20c45a0625e25cb994b38d530731c620caf820271a5ea9858d0725e38cb995346c899760a70a535cb907308914f54d03038a265c94614e077514471722e64ac811131acbb0d717629d1b044d4503ba8ab98e608b2f47292146c5199614e14629ce50a74844045cd5529e0c553d130c54ac4d51f66c11c4ac4694e48449ca30a3315870389462429a85198a4b84e59b3bc0c11f4630d647c938c552ce34ec87)))))
(br 119
(br 129
(br 143
(k 6 10 0x9c90e14ea98af0498832c6a398e18e978758a29129f93524a4e48715112e214488a8a622f2b9a5e0a7244438af24a589560872e421cab17354c53539093282638458ab434c3)
(br 113
(k 8 15 0x9715a12e53c53c4095abc8465672c4a890e28a9f97e9d85c8ad51c09095a4997e2c52f0ad26c276398cd94714f4aca992f16c4191b13622c05916c90931177179262b397e1f53b1164994e14a29e2d69797b15112e4e49092d4ec4bd1b09725e26cb5a66538f618a21e438669530ad1472c4876542b4908b153428e53d0f60c3ac56475a8e4acbd07b2e69793b27c14a244244e525a9788b0359220550d13954f151167395494bc4590e25a8384bc4594e9f8bb85883e9ca4244a9514ec9092e30e10e9793b4ac2144bc1643946b0c2b38908fa438908b11b42c44389529c4ac8b51cab)
(k 9 16 0x2bc46c5844c94e2a65792614a6182945ea8a54c9f09109346c4ed2109339409524472902335452c421429c358c311313b2c49f22c4d9720972541fc2fc6b12a4e49115a1c429c7d2425587289a8ac92f2457909a94558459d391842ad3921cac92f2aa688309554842ad3110e2441ac9512f184ab0e512a2448104097290843cb91e466aa225603e90e559ca2546b89094a4482a8ad29a2547284895314f232a28a99520b3afa359ca0915f5312aca183943953922c568ab136294b92c44c4978ab0ab4850d0c30b90b927d612a6256a28578c31168698aa389092f2761126642252d063a9e27c810c31614bc73063a5ec58a8afa0d728e8c88caf650c4bd4f18e4e5451311675455312f09b57ca6853ad62650d24c1cc3d89793e30c4352117262826c26cc32044c4932c53312f057d452a6435750c73425a52f24c54c3c93e2629f85a52f13b29c57c57d2f27c2d297a3612f27c2148392612629d3b1360bf24d1b54c0b24b82fd49256359310a52624ec3594e55aa2043a8a4585282b53b29c2825697e27646cb124c1264091b1624c52f04bcad544988a29624349f14126221c1254fcbf0a74ec978a481ac5521c892622e8544592b49a89794a55af213627626c568499066385892109da9e4c5672ac3145587927c2ad0d51cd9)))
(br 131
(k 8 17 0x5798a2e48d87f1362a65585f84a9211cc40848956498a71130b930c46c9d9672ac2422ac89ac20f25c93e1612044ecab24cbb0c315e15e4b4c31722f4204932ed432a61ec1ac2e4c30f624d3b1360bb30ca9956090906558559624dc204c53ad4702a64989546c4d8c30c32ac5c96213f212559372a2b58933ac24d3b0c358c24cb1a3644c24d432ec2364989d98662a7a17629c13b2fd1b13b31c8692651c4f9b2041ad616b27ceb12613e3d8b59362c6538ab51c272524ab1391392a2758ab2124f8a490d26d530c703d99a25ca712d2a24e49f09127a0d64388512e55a7625a25a10a4f8775342b4870ad24c4c84a9374ec21cab30ce3)
(br 132
(k 8 17 0x7f09923e2bca98870b94ecc509e8a99b21b22549ea3e958932ac2bc50c1cd3d1511f4358ab1510c74f4950ab2fc8f88face2a21a220454af250c90850d3d5852f4ec2bea884f97a17a628909b216e9e83e9561868fa565d85e80e65b98f0b98f614e5b86b4ec979769e816e2869ea9e4e4bb067314869262422ac1cca78bd544a09b28d84e4c309f25e4ec9585e8815448f8ab2ec0f68d8618b71cc14a3990e6281ccc5097af68f89f24c1374848d0c51e43e8990e20f22f455899544488929026c9d6256254628438c5484b70c54f421d4702d9869387b26e27c4acab4ec14e272438ab4ed7308743c29c25cb746c4f453c638bf14a27653a364b45592604396e24c9d89f55455895a8a3144c8a536415130c4995a2dc4b8498bb09530ca50950c294a494a2a7a25cab47ce3)
(k 9 17 0x47c4bd1b04f8a515e18c254bd2ec4ca660bb24c6c8af12f13136454d4946c9b13124216724c2a423612a9093124cb718aaf92f4cc4ccbb08b47c2ec2651f30d1309f12613e364a297a17aa48a08bd2648f9c60a53649e811b2dd5123e2a24e5530c72369e85b8989b2af84093e49a261b20c74ec1ac4d84d8f65ba26998545130969260ee29d514ec31c53a360c74ec53abe24216757d3303ca66545531572a68993e25a4ec4d94309b24d471430e94ec564a889b4cc2e63e82f47d27aafa261d244c5149b1ccb72ec21c4ec9314351c24c5e8a99b24ec3652d0d92a68d825cc512a494a2aa25b85443b88128e5d8b127ceb027ceb60c4e54d04986c89318d8313230653a8e12a44c498c717e29cbd049932176a68a98d103ca8ea89312f47b07f16b58c8b0b61ecbd83c84f88b2b4eb51c4b89b0a531c2c49315329c8738c2a24f89b0990ad14a26d2d14954ce327a4cc13e4298a05daa29093d2669d8489620c5162408a4aa64f41cca2a6610e50ca99c614a63899a1a4985c8a8a322c44884393b4e424d3147cc343c1b249ce324247cab))))
(br 117
(br 128
(br 85
(k 7 12 0x27e8d9650951a24497e18e06ca8ec18a3aa628e51a4e4ccd708b12d344e316754ca593731c31d3f1274842953517b14a548a98850854ec8a85d8a9a2a9393e1ae0d22146b846c47152b38f624c7492a8383f9350b990628c999523451f13f17951c59c4fd191474d4e313b2664bcbf12f26c4bca3a6204aaa25f93528a3165148347d03)
(k 9 17 0x4b53544c0d69587712b2a418d212dc22cc309fa4212a958b7057cd712e8992b27c6882ae5da562dd3b0b74cc21c1691dd2b27d2f13f22624ca18d70fe4cd030b702948716eab85fa5e9583b92b2764bc15f24caba26359430a9a564d8d727c4ec898bf3442be55c9f16730c4ec9797e81a8a1161ec4ac1e53b2dd371cc30c26444d852dc2a644c41aca08b214b72761ec498cb2a421c498da1961ec21c30c6598351c3d8659260d626c9d8892dc8b48415210a5f8a3a564384ac4ac89aca4293b2dc618932542bc2a4933451b05493e20624e26a5faa620c8701ac9b0872a45fa8e2ec3db2a2a6498224ad1761265489391313541c9f0a1854a261cc870872942fcbb13e1ae49a5ec185689909513e438a530c25c26c899325b8a18a98874bc25697a0628611241d030429526b8819534ac9f0838a51069698612a0e64296e11b41c9357c09f2b424c4f95242854932152286152af8770a926c8c90e1431e450c870fe22cad0ad30c4dc428932265b92a08e1dc22c6693652a9a6384bc9e96b28246c93897a9606b2b46086397ea390e14a254c300631ac2395a4387b1032c45fa8e24c51c58986ca8498a38c725e484c309092d41c8993e0aab2ea59472a611940d672862962424d460a8e8391b07d29650d2721d8308518e48431c9908527cb709b13e2dc2564f98512125e8191a1f44c9491a212f27c588a312f2ec4acc312b2dc9506692a52a9a30e41c2152f06325c438a54ac5d8c31461ec28c60a6a24c9f861d2b2964f92a1460a1a0e5692e2fd0313716211a5688d90925cd14ece3))
(br 137
(k 6 10 0x1264e46896127c588d922aafa8a2628a89b2c459c7d4d4d72c58318a1261ae438573655312f31c4e56723e4aca590e27c9f9c604d4bd38c40cb1062a4257cc12a22be8a8c54d416c27ce34fc31cafa7a49aa6838b7)
(br 129
(k 8 16 0xa1aa613e9593b061aa6628930d912b276a896227654c978934cc41ca2a2a13f2a451ca323e4cc2fc112438c32b51518a0a193f54c870c55344ad5f1534ecb108c9ae13683926408a88892321194cc2d643a3e5f8a993626a05951d1507f47c49a0e23e989560c524d61043844898a564f8ab45425e438c31561523349347cc709794a2c40b489091a5fa5e26cad12f23e589530a589a88e9794626a2341c49a81c4471351b4ad28c234c70b114a4da8e43897823462946a3898a764644d9262860b161ca5a76286878588568f2244428908b1122234a9a864ac98a8e0ad21e2394b4bc035a8e9d95a15a878a3a5e5182c8b12944d443c54d0728ea189aa6225e286a3931544bd27c47c51c8f93528a8f93b13e25d511c4318bba9225e3f843a4a1351f451d6713547d070a584aace838bba6620e9fa3227e4bc9b2ace3)
(k 9 16 0x1214fc92855a3e24238c8f97b4dc46c31450ce34842dd3759c1412c2b3ad6484a1850d672429d98e1562ec2ace322a688a1aa623628ca19534bc35c2a65d8a39c6688398a29c61c66285ea6e90a1e25e54c18c21c63a7654cbb06baa66c82547328e628a182644f8c66c84f897136264731462540992f473314205152dc1162643b89f3645d8c50771764a9860c54b416551cbd90e1dc61c9f4ec51c4398628ea99c69583148109b54c2f4e311b09b38ca992a286236a995215338cd10b9a6e0ad25c2f44394671871a3608738d5318e9d8595530bd10e4ec4b8a30c554c4d9c627639820c4bace4fca9a36276639260569468a8a08a8a7612a4ed491511471e4849153442349a95510a908a087907948421ea1a7242451c9d94354553050cad52c488a19622ec41a7e718a384b54338ca9ac22a6454718e62f217aa189d8d1282485151262be5d98e4f81c43e8952c449847d5124244846c4d5470bd1fc49ace2a619a5451b5241c444a761d29b91f45431ca3a7e55ca8ace24c9393723e4ec51841ae65d86088f88a91f2f43ea6a13b59c47c9125a68825a9aa8e49d210bd4fc2143384fd352a29d94b12d0b25454727ce32ac3142ac970cb09112e2ac5d90e03990e9a92b1469691f12110e2ac851264a8b082152712e234498af4845581564a9c629258a6a36854c9b8ad2547709f89fa767185d92748438d15256112a98d927c2544f91523e1c65685d9152acc730d07))))
(br 116
(k 9 17 0x4ccb703352d26c50d5f18ea9890ace4a8558b38cd28663a9208757d3f0933142be9d93f15645a3611f30c6593b49c31d3513e1462ac2ec524969562bc658c30cb22d1b0ab12a5b89f4ac4d428c5d84d926a98a996e28a1dc5b89f4ec18a6184acc325430c1cc6b27c22a4b49f2421125b9769b84d92f04dc7927e3049528a21cb70ad4d42dc9931c21c4a89318e8da2615f28c28e438b089f18c4d4ab2ec4d55304b5731029b93e1ca5c8b090e13528cab14331c2ac932eca9a7608758c14ea9956276a188a8bb20c20cb38ab18e498a982152121c0bb59d2121e4988089eaa6639368d84548097623631c9308d9261694544996118e5d84fa029da260ab2ec27e55821d3b24213545493a562ad530972769b84289746c950318b92022acbb13b156448908558b92ec80a8e24c454c527c4ac2541e4bb1672252d0bb2141dd3d12b47c4553b09d9764998e61a0e0c10c12be4a93515626452852860a36a283191b33493a022561432ec24d0115e8d8cb21ea386190147d0d)
(br 114
(k 9 16 0x13b29e3441628385fa3ea084f853a7698817e8a89b24c24d2f0c530c5e465943186a3a3604d8c555c24d674cc8d81269d92f2044cc9f10e53841cc514b13b4c4439071674aca751d6109d94707d2a4628c30a927c13ea096240a8a04ad470a747c8722c0d64393626625626d4728c27c5893357c18a4f91f2263d85188703da3218ca708b27d3b11f14e0fe43a5e131314132628874ac1323f89714a8f8989392c4c32e429c4c94d1121651444c499a9a6284f8930a74cc1264c98a1313154d0cb30d4713929a30c97a3e868b38bf08720e29c29c9894ea788714341c4b8a510710e51a7626c930518c54ec7b0439461463147b0a74c429ccb0a490e2f4bf4bc28c17a464469462c48713617a4988c87b2f2276b390d2864c49789d8838fa4642c90d0b117a26d3124ca751c0ee28e3187912e58862a76264438629462942329d89da860974ecc514b2263e8a390e276979721514e49888c88794b4c443a8e262a097a4f9c609b29e29e9d92f09f88b59c59d2b167232a8826d512328382551919a868668abaa298a8e2a233499a6a5388392b03fa0e29c5446b14706b5452b59c0fea889b28e9896216726c62d2b1470978fea8a624d5150bc8c611c21c4d4998aa2323183e9194ed4713153c4c48ca7e0a714b41d1910e53c2828ca8ea88338971224d8958fe2d24d52f38cab)
(br 129
(br 85
(k 8 17 0x851b23049092f12f24424a979012563656b2564cc3452f59c4bd3f14f23e4b85284a8850d94048751c21d3b13f08551c9da0e24a21c21448a5e12e9893620e26c928a3a562f29d9214255112f12b2a62d6b385383383e90eb497d4bd5120e3f88482f52b21c266a393608754c958fe4ed7b0930a722c5183692e1723f85e429d0d1b48f83fa0e668bc850496a3e2689521c364a54d429cb385146cace29d770bb93f4eca584293f59d0716309521d1f0910874d4668a316312b21c8503710e4a821448ace0e26684297212d10ab38fa4c53b13f1394cc9b51d19)
(k 9 21 0x7118a2763b8bd0fe08c8b62324b88d4ec28c2947912a5e94e32c14f28e9a91929cc715115108ea693608e25c25c9aa9e18a29d2f09926ca3aa61752965445b0f62424d418c5298e15a2865f91a54412111ac38c652c9a94ea789c96925a2f6a589703883892ea18a5a6aa794606b4ac9d89c88b0a753c4b8a191a11d350aa9431b4a888d16c1545288d0d95547914324450c959165389718c38842a3207914a52d2d10a2869c936143234234b1136122528bd06d1b250c4894e184cb0164238895548f9391544291908526c14e2b53508513510a9091a0f24d89a8e2a188f8a88b24e4a189b294a351c2866387b080aaa2a6a193614326c488735441ec39a6a122304cb0ba85e8ad544551552864d83b8a725a9a89594b1434ec60c9b1e4a30484bd16911ac1b2e11c1ac7f15517aa197e9790e04b1323186383d94e5e8a18c553443ca590713547c8713f2624d855426aa5a0e59c9884ba86464a718a14e25c14e468164971c54f18a1dca317f2a22349a8c52fc0ad5548d080aee9a91918a9fa760b610ec18898f618e8d89b1212a214ea18c54ec31d4d4bc1c40c65298e2c44b812a9d8a516c4b88084593b50c9890d29e059364a510d335351390c14d428c9546419a2453b0fa2f48d29c62812a6089118e294428c560ca6936a39260c70f69d85d53b01acaa8c6212bda7653c6589b52c4ec4741c4cc832e629e10e2aa838aa8d61ec1ac970973153b256c3883862d2520ebb83ca9e50c29c8b30e4b50f173031c9b126a7835b2ea584acb19532d61e433b0e238588b91dc43ca58cb29c11d3b4bc136296244628d912e9da0e12ebb82963193653853a5e9f824287a9e14f07d2f53523226ab184c98a3d841caa8f621ea190e0c62d643a5630e9d843a960e22f42f5190ad23410e5683c97a9a808e43a6a5c825d3b3146b0588fa25c5284692212e52d7f08728ccb067212334294438f210e458569312149b51c9f))
(k 8 14 0x9a91909353c31d3f0d91325345353f2dc167242a796e1329fa360a7162908638d92425b85ba7e435470b70b713e9b8969a212e24c1f4b74fc09550ca8a428da762ac24c24d472760b626d3f1352ac4854b51c50d5312d4ec0d650cad1769f8429212ac9f09d90e27ca989a9560fe529a228613630d5309924cc741c1b25b9130d12ce46d3b1569982dc6590e28e6184c8871868995304a96e9d859d370b754c9f1569584dd4d23630c4ac4c96e26e4f8688c713e4848712b0a534490a762ad2f085043b0610a4c98e4d4908a98ee3442553b09d9a25584291643527)))))))))
(br 97
(br 145
(br 122
(br 132
(k 9 17 0x5949d86cae23945d5210b31474847289893b1655c52b2dc5584c4b8a3e698ac84b56124a6c87293aaf83c4e50b708d11f2dc8ca7e52450c8a85b9c61b238ca108317125422ca147c4546c966958514d323223ea38389b2818719caac9321c61e24c4e50a98fe598294b336410e71a9211a57c514d340d4d07f12b2dc7192d13a1727285987f1031554fc4652b0fe54cb6a3e1ca54ca4a8613e2dc2dcb31472aea189b8fe7185b9b24c84ac23ce514a8f8bb34c1fc12a44a32232608d31d45547f1d68a88a91924c47c9d0519a61fd6d1531ca4ac90a862a622c5152b0e551c908eb2dc50c8f8d72aa12b47cb73642cc4ac7f14716e4dca495b2aa9085c8b7242728a3ada2563951938c810b31ae50c1fc1d4b90812251f12b16640ca48a19ca4e88f9260e521c50c9596e1ca8f85b966718448b92ec4aca18a1a426c91aa08838564a151c519130bb0929022e4608fe4c44dc595451728c85157112b56440d4d16d54c40ca985da0e35d6534d1f1591421761fd430a35f42fc51ae2292a0827c7f07f2644a83f9261e4578899761e251a3217e564898a334d152f42dc6b80bb44d5328ea195f0a2a26b68b30bf20ebd8a58bf146b897a16e2f46991620e10e9f93e29644c0fe5c87891211a50850932368669132cc11a6688f9a62dc514aaa961422cd1311f0fe5190215a28c55d1308b33459ae21122ec3f850a265ea561421ae2be196ab8d35545e86badab084494515b28e698b708d38c2345b9760da102449451fcad041c8d0811d4a108d116448368968ea234b909f2947148421c4dcb70aaa3e52ca2a860fe10ea2a8e19622cad94b07f2dc50d2b55c1c4469454845153f16f2862b60fe38d5715cbb86710e17e5b93f0b751d7b0a1a264dc418bf1ae4c55f39529)
(br 129
(k 8 14 0x51823caca4215615a698a3166a084ed41265151470439462ad1f16610a3954115b24cb8a3e0bf204668668850f2ba8598c28a9328c828a5d541079594990994d49d26210722a909420779124e4264438751568c89347c5647788c9320e6558438ab34c55c2ad211413bc7511927447c934541de2e4558ea1214dc891534d44d49d4ccc10bc8d712b28a1729ba2a292998624892922e53d4844b44dd214d455c4dca3945292778714c40b9275451473343c8c11474841aea2857d6552435d412b251d15464b109591b1dc484cb14241c1fc659ae1ae598aa88ea423885151f13e2b6658b325617e19cd715b17e35c9e8aaa3e9b8598d724c55c5dd1f15523e9b91b11b35c7f4d415f4ad3508127c274d70a3534a389588728e5891d464d9)
(br 138
(k 9 18 0x28e28cb91e272a52242408949322540b951cab8f126ea997a1212f4788aba5295841844d5710ea9841a5635d5f11b1dc25257c4ac9d55c8d8ab2cc47427d2909fa529081dd212c40a144c77033a26478830bd2425f8b31aeaf89585885ea423c42f53f0f14ac23c9f21c19c4fa6e2cc4a4d750c8d0958a32041b2718d75c428415e508b927c5884f9829089c93b121474a084bd532762d82da5223a4a51b2cc4ac47521044a425892a05c93b176a0982276408ac9e21e25889ca42242949ca5b84dc7293f2562a64fa725249489583b9762ad2105da264dc958d73c4d30598812b24a41dc954fc2041c650c992921024cd3f28eac8668204e31266087f1462e54139415b1825b9475652b0b70954acb1040840aaea0a420994ac564c10c14fcb082e53f504565490b55c423c398478ee2e5211131714841dc43ab22ae519e224a282be9652c4bd4642323c4305395642f49c89c8c117aaa99514935d4115917a464a49391420c12aa3c57b2657113916e2c29b8d712128aa3a521060ae4784856f11d1f45fa6e1469484787d23e51c51c3f9e223e588a121c4844e8519626b9562922925c458a3a162ac8992720719492aa60ae25f4ac97a2b623eaca3230e4dcaa95f0b91122653916f50c5653f14351d294ac09950c3e88f3c4948afa321729082bd2117a508af847ab2484265292aa254b13acef)
(br 131
(k 8 15 0x40921121116254b11212726089e845962484f1045a520499162042aa45a36948459769082c521254284484bb27c4a43044f4f10bd4a4bb17203ca529083cab2334a09622728f87893a9a8e204791b2ec2b63c8479023344a96217a2c4890b11765ca4203b8da225211269c84f44e5294ac2bc5d97a26a2da2eca2a5217a9e8459624cd213c48d0c102faee5d94722c1e25e9262be3b83ba669081453c48b24221cbb08b10e1e2484894a44a49d4ac11612124d534a44e92b23e4084e4a113a4a89484e4a110e4a43c8b92ec8f87893a9a9a605054714756d2112143c999620f14e4498b10589e2a28cd0b94b4284588508aa9472c48b0b1147142ad92615b2249597290a521e22669a93a7789492b1322c24084a52127c4a82aa515290ee25457cb123a5052109512157d49234d9)
(k 9 17 0x25650979286129514bd8fe9095a394b12a609f1fcbb4a410e56c22c4a8fe909b2a1813e948bb484958719ca4684a49c9432b6728909395c495a32ab84a4588f108b48425250a56b79de27211938d5725a9781829a95721c6ca3e0ee1328c88f88f976364874fc0f14a4e50a14ac9a822cd913e0fe1ca1a6458ae5842ecaf12b57c2ec9f4a426a509c69085c4594e32be2aa9e8ee2ca4f88f4fc4fd1f4dc4fc9595b0419164fcafa422ca71859824c58a7e4592f2be9e8908ad92b1de24c8b4a43bc3653547c116ad845a3e4ac21c19c7713e71a7613f1dc26a508891624649512122cbb2dc3bc608779355642dd2b15928438c1c64c91d17a23a9e82649a9c64cd53305390b92624cc3bd4752416217a284bc8b127a7190e2dc236589ae15f2e22aaaca862dc778d351d210958fe0b3272a996e05c93e2aa4f4a547424c4f4952c52112b2342549586b966a4827445aae2a6498670bf2dc27424c4e96e26447d572cc1722393e0a692a588b91322744f90e9a9b209f1666c82ccd95e45249a8778b70b335caca7a5889eaca13e5d84d44f4ef1871872f54311e4386738c57d330bd0ef4c43bc830ef23c5149ea4232d473c50f)))))
(br 131
(br 120
(k 9 16 0x468d318a292292588a99d244d450a2ab28c854d4524e3148c90f1534e53d12928e525091454b424a5152906ca5238d2708b292a1851a326395b315594a4a88628e9294998e31292c4294515292a21d24e4544775644e4a30772c4bb04a4bb31cd721e18e9ea6a12527aa08b12b21d25e8314acab64f42b2458bd5bc18aaca8e96828a459621d26293d4d424a46858951292a285185ea8a2bcd303e976162a296d0bd17b2c457ab22b24ea6a0b690e4f85ed590cb5f4a291662a52958a48bd0e927a4cd4112d4e45255914928258862a6a162162534bd1495649aa3224a17a2c449a8a0bbab69c8c0a569a85150f24ea483a5352b21623054527a9d89aa5a949de28e26a26a5e97608d27cd90b59b24c85d8628a3a5a18aa88629b2ac84b4bb4cca30a698a4d471aea86810a3153d2f44f5410baa4e10f5b4c51731b25298b06ba4e2959530215b2ea9c89c9c62bea193d44d4d0ada9a17635d294b42723e8d715b24c204bb4d450c6984ad7543451d2d14d0bb4b422d472726285d869a6656c2eacea729aab2162162284d913938c24c2b65e98a2521294e4bd38c2525690f2c43a424d294f44ac419b211aa39162ec28e408bd18a252364a51629685d850a5251c4a49693d28e28e4991615a2c5490ad2f4d351521)
(k 9 20 0x24e272524bd9272f42448f8c10c12c49ea6a1a6314a49614ac22c56c56d490a32ed271392343644b4a2a921c44698e314234234388c52f49f0a116a17a6388117a5da5a334a284f840926234c1093544628609629a836845a6a26a224bd1623642c4c54ad2920628a10212a4c8a297a4f45189ca6a8189989da0626a8d8ee23e2449a858a72458448d91766386293527c07b2c45593309f3650317631d7b4640a1294498508569264093511a1160e29a88d0a549cbd4a48e85e8a109497aa28a2aaa0692325e90a2525a89389a8e24a825a94a6a2541c48520427c5ea3a2ae2f45448518146ca52ec1165e91d102294c509f062a3a2a293a9a0a32045288d57c1c4518a114a08344c8d4a407727c4916a13e458a52f4d94842f428a958b192b4b435d3347c24d4712d2c65445b52124e4ad290609452044a4a129a13e13e458a10a12d4bd14516a52848aa25d827c27d7d1165e84f97217a5a85648d2840e2518b5264d9434e9051c2f55b2c4718930b15648f12529a4d47d04e54712124cb79622429e8156579624ec9689138d1d25219a868998a393323c9e8488e329251462862a428e9350ac98a968295214344b490a525c818a90a5250838c9aa322b64ccb12b221a94894a42608b789a83ba3a2d4b113906097a4eca4a8a28a2252d1394d44cc9094a2c52909f2722529689da3a244c53a4ef0b69192864ec34d2b12b08121a8f9210508a556cbd2ec17c2eca12764984490d25612a434bb13e10d2ecbd51c1761768694a21a46aa204794a2824f92a1462ecbd2426288e8bd0bd0bd0e22449518a518b908d284204a68bd08d4849394a6c9d24a509))
(br 129
(br 116
(k 9 20 0xab8af9ae0d7434ab8c710e56c5444792235d7310e2d45cc9915614a2ac4c8d72fc7f035cd324cad0b29454252b0bd1261265a85149909924cad4644248c9511095042b48c8458710fe34c991090728ee2ee86aa252a8a09baa234d0911a9c877a5a08b1de4888d17a395252251f034d4d2321a61268ca8a4b41ec28ca50fe2ac49a1a8fa8e07f2b21592651908923426e3f94a8fa7a2ae122204ab0b3156af88f9264ec1fca293b27e048ae25847f15728e2255112625627ca15649945411511505fa2a95aae5349e92d26451c5f92b27a528ae1465e8518bd05f2124c83997e0fe5282048494a4885189123c25632c528fe0ae5988f0bd22c9f4dc27c4d40feb1959454849322beb2847d3528a23c40ae22be4249094a4ec28c544a5242a68ee6282555f07709522a5447f2641dc1fd2124a5284dd2127a4944ca8207f0ce958b303da425049893d24a234d72f44f4484a88a8a4a5e88d1c407742452ab2242a685997a51cc507d16a1265985e95628d1909104098e1dc19caca6e598439570914dccb27213213224d632aa5f84884897e1424357147c31c3b9374ac24c5189f14226428c8d093294d74d4d908b13513b29a21c4a821d351dd451354f49113728c4cc4d53d304514b50779221568f87285c472aa20ee394c5232a28a287f4ad570ab1222a29885e8ab4e414d24551091564af95b272a293b057d712b647c55922b181cc574ad371730d913b1021b49a92215f4cc23551395370bf21c670328a28ee2e43e9222842e255c7710256c5e8e523cd749411b21ca48494875142363b945166a88a282ca48a8a28d511ca1b4515c41ec35c7590e0bf5151b256af85f8245452cc728952ac244ab8a495b27aa384a86721c524e51474ad5908f0b91514dd5b2569da2a0ad21c34cd74b4b1)
(br 114
(k 8 15 0x998b8a3e564a891d1252364dc7908f4e411e315590b14d48f89991f18a9881e4b10ab1463f89f0a32649aa2a135495491370baaa24f44ea4aa090d04f8a323e6b9570ef23ea3a3a5c82c67785891a8a89b82b22d9de0ce46846aae8a91f4e41c49326260840819cbd454608a58cd15907f5d5151154f411e8f9594cc22461264455151020ee458aca6623c4549105b27c4c97214b1f451d59304750478871591e4518672649d0ac8b9079146489324d49885197a204c505a89d1664c8a291e1328691b24d191592ca4c41225f88c92623a62a3e05692220452a3e5648904c89535c438baa8a0fe54c49aae17a53497a6e1ae5645e98aa88628a685c88d0e2a09595449d04dcbd12f265511372442744891912f2324ca822aeaca2a09335c9595912b14552d1f51d09)
(k 9 18 0x8765c18a2b828c9ab2e3b8ad05723c5542f4a09511392c515056ae21629ca322a2848fe9b94711d09ba1a51d5115145421a3b89789cab25553728e21c5542351d29a2f56d4242e28491d09951cc504dc775c41dd3923a2e26385255721d191451574646383ba1a2325cd374d51f0c705c43149915c77055cc747c4e90e27d970a8a6e3f846a8e2fcafa5628a28e1dd0d058a8e90828d0d1fc4845ea2a26e0574dc3baa221caf8a595f1fd0904dd5f1fcab91f464cb0a282648e8fe0fe1848eaa25f4911425ea2a2ee9a81e4438bf4541d631cbd5542f52d1154d4750a331427a9a82ad47474ad88ea66908518c54c44e97228e23aa493d1472ac9b835c47c8705ea2aa389ea425c84f55923c9ba722b628e908a4a6ea0855a62494b114d15f17a5c8994342ea58cb68172508af1ec55843a562a658ab28a9311351629089d3043042b26084c99aba8758439565a93528a19a0f26392617a13d58c9912b28eac89ba6a2b62b6a08759322f45dd591d431c934542e423e455752644084ca9a4e88f82ad1f0d75148715b07f0eebb92529a4cd37047ab62cc1ed331aeaf84e54551cb1464ef)))
(br 132
(br 116
(k 9 14 0x5084dd134eca52924b416e52aca1512564955f12d49c20c1e551464bd05690617a6b92b14aa386ba3a03ba56484a511a10e17627d3b0b32647292d5044dc1ca4c879544968438a3594a397a16e51d1d31414613e4a97a0ca27e2dd4518a4c85ea9a17a5348d0990bf2ac9589593e2cd1d0bd24e485594dd4529a26e5355524a4c4770be32c5994a2822b64085d9415c41464c84094ab28aa91a18e2ec438599ae5ea266c84f8c71665c47293f13b2aa365370ad12a27c668b352431450913166aca2a16e50c50d4923211618eac88e92a5045282dc9d94a284294ab0951224ca8a9585c5450a115622a50c992da28a8c98e31452a7e0a28953649917212212a2442448b5c43b82ecb728ea694a083264a112b0ae234458d718e55a1a0fe3143b83f97211a1761fd412b422c5d89309baa22a28692b08b50c7f03f9165b94a086aca315411392828e823c8d0fea69467284484487f50c5084ac4ac771ae3f83f92614a264d90a52ec4dca307f21d5110d28a2649f8e54642e40c25c9320ee98854477294c52f51f)
(k 9 16 0xbd13f286a584948ca7e4392f0c528c47c1dcc52fc10e5e9372624649509b91f0c52fc3b97a03b98a5e93223e0fe9b89f255490775c4a51454749482848720421c4c45727c2528f97a10e07f18a4397a10e23e8e92ac3a8a4a45c84a9c608d4a471ab217c5192f0470ce13a4385147f10e0ce4682398a4597ea385e8af03b97a518aa86584a8ee28cc51472fc8b4dc1761fc9514612a4592916f0fe204bf2dd2b0a1ab21dcba8a302f47f0a52e42f48d122a382f45785751c62919264bf11d2aa2ea958a297651c1dc9588fa3a14aa3895a525fa6e2521b2454770958ee2fce32dd0d0a523a2f454c9b817c832344dc8f04a8a538c7756429450c50c955645651947c9798e17e32ca188711d4dc0ee5b8629554dd5112b18a10d314bf26ea38931511514dc65cb9a8e5d818e41a1a23c658aaa6e515291431371375554116d25425650cad0c12551d05b9429484691d314e348422a9588a88732c314d71490bd14a6292952c3142b45796b4bc52aea0c512b50c3b90e2cc868718c54649bab222a22a958d70c532ca395b12b2b29494617a594508a28a297a28a8692514d3948d13716e5289b8a091a21a2f4a53143946293a1662045843f8a11712b431cbb1414dcbd05b0f61ca65932151157564bd0bb2352b45443443499276282315711415941424690d1714fd4d09f21a31c43449d31394a538c2ec27ca2a5618e458958c524e5983889588929415e28c893142249d0ad20456456d91264e50c72f52944cf1))
(br 120
(k 9 16 0x2646c87b24c4e87f13e0fe559de50c2ed3709332c958a586394725aaca8e2ec5291b27e4cc4f1312e2bb8176bb8ee51c2ecb7156a287283f9569385a84494a2ac5ea3a7184f8534c50b724e51cd91724685d822ca151c464c709f15e938aca6e5e8ac84f9b22e51d0bb2662e4a548449c48881142265151120752e44498a778a48cb17a35d190c51151ec458eb0a535c6589b9b23b8b795f16f1dd2b17611a112528bd23ca30bd0ef1ae4985dab60b09de9992b51c14a1265e9734cc7f050a664486594313535c5e8a68994dc51d2b3641263644492b265153a45044fc9b8225732b2628e312f4ad4d0892a28e84495b22a5bc225370bb3a5711150e349c9b93214d3155f14312624428ab888eaa24b4993641329b8b998a1514dcd91372ec719272f51308d0d92cc24c8a9322b451cbd0e30e311c2f92b07b1766ba5e1493bc4555916f176252718d74ac56477a861ca4ad2f0c527677a862ec3bc8f077a862848b09926a284c70e313a72862a561ca6ba7a43817877a7a0ec2f46593d11c52c658a628e21c638be1969584e8e52562967784998e6b8b88aca924f48f28c31422c9a9b24ac46c9aa7a28a2924f4ac97a2d42853538c8a8a489e9722b4529ca13d1de458a68e55248da529089084d4778ad2ca256a6a521668aa9206ba8a95b16252bc8779211912f2a293515945453456515525430e30a13bc958a29ca9285654308738c5084989497a236729430ef4848f07b0e61fc1ec8f2cc4849a9964ac1267283f96629a9d872a86484d74f4b10c7a965ccaf95712117a31c454224c53944bd0d03dad618e9d9de498949430c5126438252728aeab8639deb783bc22cc515d2b010e6cb0e49c8b12132c1ca65aae08954c584b31de3d852c65a7a5ccbd0871ae958fe10e22c5ed270728c116c5ec8b52c4f84f86711695823493916639c60b731ca88ab97a274bb44d0f)
(k 8 16 0x5142c4b90b138c38c4b43d91f0c51629d97218a2c471a628e8a11820b9162a493d4a42b44a451c6ba924acb125a2849ca4a17a24c226c092d15916212b544bd16b47c96a7216b4a5492e44b48f823d392f42c466959524c114915f25650a420a3a725c8428b8942909d68a8898bf25a0a34544a43351f11f15e8a93211d1267584c9565a81c4308bf2644093a15e8a85f9c624c4e93219a9a922099454bd1495151912d4c417e94a4217256422a214534c50e35552112144d290a51dc9894224a2821fc225291568f88f8949128a851c508d212a3349914d252468a395671838d192924a48997a1134a48c895274c106052926a8a92d12d2f42963b8b51461ae4742d54d0a516aac91225a9485aa322f44fca292d22a55a3e16e0915448a91f25a7585989994a3d8a297a22c933a50d))))))
(br 122
(br 128
(k 9 15 0x990e3304a892a1d651c3051b0969822946ca0e1121129686b4b567264b50f21325282a91b25a58820ceb0af16e25d3720e2922244c84c96e8d9824a8b38a6a660894bca39d61124cd5711316b4dc5b8a528e9684ca2a15659d0727c12a1dd5308b2ad1f4ac2ac5c49508b35c8920e1c4a516a07122cba9621362b45242b2589121e49515611224c5688a92a3a98204495a608b51b407957c658d726e8d8e309aa6e59c2255f44c4ac9ba0e3b81e47512b2266088992a2265a88d0f126e44ca527d2113302ea560ba4ad1b23e4b84c889aa612957d2b07347cb70359e207f126af8992861b25ba360ee1b41da2616e8face0b12a64a454d1f4ac182264529e289aae5982862dc8c8ba3c4ad07d2321d42dc2dc4b8ba2ac4d8932242cc568f22922b4510b7075224a49351134643c92a60829a8d88da424d44d9b22ea7884a4794b45a94a6382c447c7916aa98a99b223e23e21c8395651c0ec933040ac92e41cab62c9908c85a932364ab5f45445344ad49276af8d71532768388394915526c6b89e96748459d2b51d1b04b4b546c132608b52ad6108c89504926cc11120365211fd7516a4b4a531d03)
(br 129
(k 8 14 0x1474e40f251d2103f8a2205511470d34854145424251d154ccb912d24c2325c8c72a615323299827c59a326384093646c699262361ac558b91362242b45589b2aea8a2a6084d82e5130b34ac9e856896972a4a4204d91260826cc1524ab0d71535253108392f4845a9150d751d1b0a304da66608b5464b103094a484534b12948d8ab0d617e5c8b11ae2b24f44bd4911b292959391475047f57c2342aaafa42388598bf06b94a2fd530bf0a52cc55a3612e6082049714627c3f94707f242528a3a925caa21262ac2ad4706b90227c55aa6236504988ab2942145298e0650ea2148114a51cb90a51530e23048108d0ea4e45294717e5c89595628e2fd1b4849b08716723e1022cd6b0ea5c82ccab5f4a389307d12663a3218e0932fd5309346c1c4991720fe5288d4d4d9)
(br 135
(k 9 16 0xe507d1364c44589883f9367286b9663c8294510bd1c45645dab227c8d0e32f452a421211fc5da9208d1361cc4b8e2589724549a88aa6e52c5e5472762c4b90ad4c438c454b15248109f0ad07916aa38569c64e4162a39762b215a58a2a4f5212242045888509b07927ce50779625aa321022e43949c9c6454205491624c88d8599c617a38d31071a722e53515910228e719ca0e34e454d1531c2c45c82d4e50a49625e8b338c10e7181e56523e4998e8c89d86b09b2ec2ec750971369e89e88124c26c5a4a4a6e0f22d244a3658813d1748726c21cc708724c4549738d2130450c8d877a26045a764dcef05caa25a4ac9ca4849a9621352ed6502b87791319c4b8224c131c930891192049a85197a2cc4b962998b49590468d60fe328752c49c851cb1116484890ef18e2f4bb4f428e2d62b2c1a862c6999de1513bd5312e1161625ca4226c87116234498264b525c2649f099112528448972c4e51660359025a84f88d2e45298e08708b2fc589322cc22ca51511724f97a718a985c9ca13b394a99322a63bc890b084c9129eae217290a2a78827c22c7f29422cb70a526c2e48d18920420c5289b12e5a84d9620b122c2e49f0b913e4d98208127c484a51629a84685a89f20426cb109b22d491320b911f2944c91b2dca48978afa6ab38a49ae1c61625c92e0589262e43991f2dc1fca513e0fe4daa659825aa189b0f24d45b4852945c4909021660852cc9308327c4d9820852e48d31cd9)
(br 131
(k 8 12 0x204298d726e3c83ca922ac1e4b58ad4a5210ef2d4252484890b22c48a85188b0b10b114a909352ec25c25c5313ea3a862568f97225a4e499038846c9b5245593d09b14950c559129085443992a27c4d4ab09f2e4bb05ca421121d45ca564ec2a62e52118ea1834c754e51504a8e234d1f3041024d88d0d713b3046388d4ac524438a327c27c588b914a18225cc70948e2458608b916a1623a846c632949b0b90590710bf50d532042952908114a8daa20a62c48d484d9)
(br 137
(k 9 18 0x3e8ad0e222427e4b4e34640a0a7eba96938c991414e45a411214a4d8971667284b8a54843949089724c8a85691516a5b96294827e4cd6738c26439497941294b08585152dd390bd0bd22ab08388a9aa207f54458515204e515308a8c240a8222a95a5222a0e2294e52c4252408518850ad22475115143085564a89023f93d026d5f1fd3305b9594fc5553738c234bb0470610ae5d94a0bd6745a4ad2c5212e4264ba9510e313f5448911f2d22652d1531128a85983a98e4ac27d352e42a2b38aca6e1668d8b911531c18e47d3f0832ccb713f2a29aa721622ec4d409759d834fc4cd2f38d190224bb07d236588c71c6b48810b108945460cab98e1a650d3708938d590e318e4542dc38d594dd3906b08738c3a9729098215f12e9f8c71de02c9de16e59926242264534499ca5a8146239122cca50a6ace25c6397a9482d4609269e8528932e239422d43294368932240ba24c89304051224a51f43948d0a52d41c4bd03947f106528872e4bb18727614b31c15d8731e13ea9a7e4bc31c9785d9de5b85b85b902295370b595325e4d85d8978b67789ca322e6a88485372a254cb71370892dc4d88e16e4fd4b1552b25449759ce3129136151164ad09593e2cc2d4ef17a16e4993212627c2d4b70ad2044c9121a61594aca98fe26c498b7171224c108504f8a31d43f96e2345e9728a83b84697a1de4582d43f88b3bc8c85ea7e4085648117a95850c528a690224c892b21571ac22d4326c5c9ca0fe24c4c88b12e59856889484b13c44dc2a63f89b9821462d44989b16213725c4d9820872d44b8b109b3055703f90a52902908304458ba94316e4b8b894a90a7e10219c55c850852dc52c8b033ae220c9916709b08d9825ba7e49818cb90652c43a8990b54a4972cc0a532d210994e53503a93612f26c2044487f5c426d4326a528ac94323226c9a98216e4bc93121171294a31211752948d31cd9)
(k 7 12 0x34ca198254c504b113f3643644c95117295857c2544c8fe0972c48d0b13642c4b74aceb09f9e23645553705e9e23644acb926e978788789322cc6c97e2541434a4bd09316e9884984c85d25cb312a58a36252224788eb5545e53d2864c844a424e498814634c6b5ac26d331565c8908851562b5210ad2c4b90d70fa50ca49121624caea4f4589511292042645d4ad2242aab49720b951d593c498a5647cef))))))
(br 120
(br 135
(k 9 16 0x6b828cd7266226359ca22a2c4bf1372862e49c9192cc122589de1de5d87285998250ca38eb1290a543410d2249494a729155941ca8a8ef1669d90a15313d1ae4bc98af689947072872a7a89a96176a19191324189b2d44489e9432c4e511621a4f81ac3949b2d45298e16a50c5f8d74d5650b127a27a38d5313d08738d43077a7a5d8a5a5e28616a27c588ad38c52cbf51c13e448991668a81ec4d9de4d44f8c11661192dcb3947395335cc2865984f5573bcb09550c135c9889e9351ca2cd190589de1622d4e515a1de5f89f0ef1532dc464c72cc4552144d3b24c26450cb90ef13344c0ef51cb3a665f9261310ef59c2fc778fa2cc934a42cc5691904c97e3e87593b3bcb10ef08720cbb0bf12224e4bd512a63f88b2264c84089a9724385284395a4985f98f2cc2645696226e26a9088c90e4f9c65e8498a305ecb3a5213725ce32d4e51161464f8ad07d2c41624a42f54522c8a8e51292d52109905f932718a34342c419c9313727cb332c1665a93503f9621662fcbd1541544c8a897a27d0d0a531c13d4ec758cb4d44bc9f0eb2765e850c998b32fc4bd63226868ce4840b7264850aa49427d350bd1624d426d212948b06516a2e44ecb30d708b1665f93554c24c4d49914a5e85989b0892952146cd9)
(k 9 19 0x5e89113215e4482aea88a3a768a8969c65687194a09339457851d3d26e2ecbd0e32cd1b09d97605d95a94a865449e8a189e9d68a8a1a4e1222bcac92d38c2b28a81d5154b49d8454bd5442ec3f8894f471850ce30912ecaf0bd4a52b3bc46c4644197a59416707744d5f11b11b59d2f18e35c5ccef11b2caa389f9132ca5ba6649813e9face0b70c12ce4fd1324d3328e4ac93aa205f96e4c8bb1162244685b92624417e488979325785f9561562dcb905b87f2649588925e2bc5589b2d41d44fc50d451454e4a893209f9323b88b12f2662d4a19022455f03b96e468234b72e42a24084092e2be4997a8982fd4707f10a2344f891146938408994dc2d493a661322ad1b03f84ca4e5f851cbf106958498ee5e9d66c82dc5852f52c46c5b85954351c9982dd1b0f62bc46ca594a2ad2f2fc2fc97a560b546d2116b07759ca59531674fc4fc9798e25d1338d0d0cb0d92e6b589aa5a0d64fabe22c54427d5f26a658770a509f51cd913528e365271354b52b0d91611b293aa608306b2cd2b13531d570d91664b43ba6e28e116af9271274346393750c5849095317126a0914d4b314a4844d4a291695a7625613e3041fc8d12e244498a52cc968c74cc1b21dc9aa5630e71871aa62569089598e4dc5fa5e0a55d424e2dd53061294b30890e9089365752aa2d458a42155364264b51652950d46c1b41b41964b599174458a54ac55cc70c11432b411a609660993049f13b25a588196a283ba2a2e84494a3652b5c41745a816e50c8b18e5291214a388a291a1450fe4495a0ee58a4211a16a4c85955f15e5285a9373650d44d01))
(br 119
(br 132
(br 92
(k 7 13 0x4dc2452f40d152521128f8bf2861461e49484bc7f0f28f94a0772949697617e294e30c539481945156294a8881a429d8b38baaa28f84a5214b40991847f06b2442447509105fa2a3fa820fe2ac31491224bd51c4b45451f27638cb705e9ca05ea5640d610ad544544b09128a84aca19464bc74a3e1491dc8f92d2ec2fc554a195316c3b91f38c81)
(br 76
(k 8 16 0x668948bd39447c47c61294334528e525415543494a3e11947ce511f21a31ca524c0952b4224ba8772aa528ab47c7f0e51125041fcb49511564ec2ea529122451f4f41dca49022bc4885791f5452b12924c3d89b1550fe1a68f8a8a862cc1dc9b0d324d531561120fea88b70ea24ceb1471554ac9f9530c747c55a068a821c3995a2762d8ba828861254729151225785684aa0e498758771262ea27666848a7a5551f2940fe23e50ccd17e565151563954938c08b0e63b849a5219a1dd0d2941fc4897a2d63ac958a391f4dc1d68f8bd4a4a311f0ee2fce30488ce49c3c9661264bc4ed1f11f4ac868e32dcc5)
(k 9 18 0x12a638e30ab1c4890718c2b89210890fe23e5583f9760ca49871a2a4884ec4483f92224d1f02d92a7184385182490e2ec8915638d15204948254af0911455051f12f1125d8449414f49484088189238d152342ea455410715c4174249024847504f81dca30e52bc3cac24941c41c43095e28c5d05793e28c24a4f8ea2891213e2b2578a324426e51486922091194e904895e27ce30a313e3a4490e31224a479234c504698a25227c4989509f2dc28c28d2b23440c9b12b16b11a518369260a2234952bc47c9495a4481d250d15206448930459128f8e3204cd0ab11f38c4950d11f08faaea88515511c695ae21c62e26290d58447c11c5151f2542c88fa1aa083892a2b418eb8a560ee9da3e12b47ca3039946254c50af0c61ece30e30e328a4a8254e33953d15f1c64ecbf24455c8f92d276334334614a42ec4a4eb04718a2ad3b0774ac8190d4843149e8a08ab1712451f3a41374ace30890752765549147c2e2ce98d29a4f40ea48aea4b49512d4a427a62849a5240d2112923e40ce51e450c19a28c890b31fd1f03a93b47c7707723e71903204a5030926126568259560491449f0bf2940492b4950bf2948112f12a12a1472ceb0a1a1ccc50c524c544584b316150c5453915a8a82ed251472d69c8b3146126204ad0a32951f2441763088f84491f1fc49902314e90b092223e12b1dc438d754c7309109128cc711f22a409291e4bd)))
(k 9 18 0x21a18e81858486a8255d330b390d24d510c0a6618e47d0320ea388fa7a21a06b21eb590709326c5592b2765a883a267182f50f4a421c4e427eb5a321568a95e1222d4a2a7623249838caf2be2565585710e9085151926e3b84a4991221330b51954513b13b3944f53913b5252905ac67524e324c2a65c5291295247193916b1024a471a328f84cc7b1151ca9488a9d62729d84aa625ea1e24251c5251523e1564f451c51c48902102308488ca3351951451d3107954d032c450c4bd3322610a5e92111928a16e9c92106d26a13e26c8118328e45890a762764c8224e52952d0a4a522ae98894a5a28621c96a421122ed3b2142ec9c8535391534a56b2622a24e4295314ed1f089ad613228d330871629d89f2f50f08509f12d2769c98a2a644c5252b4540c54852b29213ea193b2ec44c4b4790874e44b52138c0fa2f49da72484b141c244a88a38ab4e4245310408f22442724c49127a51c3ca6a2944e4a389ca3e7296207f0e528cb113e0ce4d93b4cc58d392c4af9532aa13626559121132b08558bd2444089e91f0ad4844088554451c9593f5245245ad1f50427c5585e92b1564889b4c51504ed392425889912b075484a311313928c9093e62a065c849d290a509119a4849689528a6283b8a2890a524293b0f2244245391474b4bb094a7218a90894a5a4983b96204912d334812922bc1dc579494844882496216249a2a838a19390a2a8657d2927e252a989c9624ec86a260cd24c5ea6614a132728cd47ce9))
(br 117
(br 128
(k 9 17 0x1268c84187709b8c72649d8ab25535063a864592913516b0774d4730a55141fc8c98e126949660772a231ca3ad68685a85ba6e2ac304ba9c60e30d92ac910771c6524559322341fc952cc1569a94327c4d42864a9354b459d1f15f3065eca5a926381dc71a7636465a421322a28f949077196608a883b93e304559b286a4e1560af2fc484cb12738c8b10d1dc2869b893137294234b724e26e8696628615e7184ca1a524498b325424c3b98e1163643b893286a9a360835ac544254c524e908458c7090a5a4f84ab0613ea3a8624227d7b02c46350c938995249d89089b8ee2555305884b9c610ea192a13238c9f121099254ab0264772b24a95f4dc23e4194331c1825453b54d3541c4d41dc9712955c38c5149759c25cb709aa9625cc709529255c9494b2fc364a58bea92166aba6e1412e20c61fc9913722cd910e25a25a9a84a8f226e5b93212d26475176ca85b85daae4dd711dc0e326e529b2a692954c2aeb781ccbb4dc23ec08a891f294254bb5144252904a8bf2dc27ca526a25ce34ec0b54a4265670974dc4382ba3621a5b95e21a4cc27c7f07f4a4cb18e171294434b315914a4884b88b25e1fc9910d10d4d45288327cd957c1c60e336465a8a15e9493e13e112264cb10d47c6c86c96e1963643f94a1825791608d38c524b11324345292a14a63a8e9582d4338bf10e51d6716709ea5e6593b05889959cab97e25e95862a8e17e55a8a12f514ab94747c4ec23462a8e1568fa0e1322d451cab5840ea294791321fc24444899464c713328e14d5312b12b59c639530990971466588912b47d4743503)
(br 132
(k 9 17 0x388388ca175544a08811d41d4b704a87938c0f238a3e2dc748bb07f0834843287708b1325b9b21c62fc3f91f1711022564a83f9294842bd0d18ea1824d0d24ab884a8ee43445a5623e434812062ea90aa24494a10613220c28c6b3640e3294409123b838ca52fc2ec418612545991a0ca0ea38827ca3a1a4ac6385f838c715c44082ad1f2555110717eaf94a0ee2cc8d2324884544ac991fc28a8f82fc8123e9588f88fa826392122422a44a7a20e4ac2242251f31cbb16b22a112a38bb14a4888a91f24c22c4848710f27c59c4ad4720e4855112b23e31c9089323413e578932dce32b4254568418a2a0e2fc359b24543a85d892a524544c8ad2244541d22fc35896448449020ea2048a9453648d0771062cc930832520a54ac5fa8e14a448504d91229e81ad5f2865d818ea19455c4a394147c8a81128f92e57c2565f91f0bf1ad471451432ec4351f1455bcb0953236b3aa23f97a19606b2247185590647c8d11f1c657847ca291a568949661291b2af8e2129564a38bb12513d13738c952bc38c9e87191247cad0569764085793210227cb350c38c5944aa3e0ea9ea321c609f2242bc954acb730451405d4ec7485790e1d52b12b0ea4883b9032649f92a26e14a4c84cabe1d494a1a1120ea3a49692a11281a420af1744681748912b184a5046ae2489490b72b24a894a1a12d28c25a9596e4c8a290d40c8b05849151c24486ab22541ac4c8488992543b94612a224b084c961112308225614844f41dc4aa1a49469537244a509106541c659265e85c49d89313715c2f48d10d1d49116e0f212e5f81e51f2360e6978ee26e3389790d03652b5c4792dc992ccc5)
(k 9 18 0x31c05998e498ab304a287f47c5842cc770bf25c5198a4541568c9621532c5310a39624ad21157033a6621c3face47c4482cd3f27613225cbf0a8ace978658bf23224d5712f4ac2949a95147d4504ba6647ca587727e86899aa621a205473642a28f88190d314334e30659290af5243c8a48794b40f22690224d2114903ea521e444a422525251514922a4d43ca722865a97a28e81847d03464b113727e2544354913e31c2c53524412122424d3938c21cb508911a5144988784721cb125208712a568930ee434bb04a9624c9392422a24a8991354ec4691908750ce30934a41129c8a8a424a50d1474dcaf05895e19c4848190e1c65685e92121a4195612119a2ec4a91215f2764a844a523584a4409123a89327cc114914628a4ac71841a524f8204a31432945787714319a1c49f09f30422c3b98a908518514812c4514a524281817e4b8935445789f15124e51857a423050d1471412922243884b89f1065156b50c10622471a86ac8718830ca498589021065284349f1460fa588a549c2945f8458854844389912e071484a09466297a6c8608ad16222a4a8c50bb1451629a88da5a24c28a5d88692160ca39b208d3656f0650e628e4098a23631c558b14f451463a3eb389682bcc548414a2bd212ec2051f11f3042bc4f84194a304d904095a8a8369622481b2909124f4204448c14a48f89518a6681acb7a52038a8aaf9193644fd1f052abe47cc515f2864d5531264589a91f0813145886c894a5a514558c12f42928f91631c45427e44a523649f06b24d3b3a507)))
(br 129
(k 8 16 0x19497136a98b3a7255ca39591561462642646ba6a5196227c4d88f89b294b389ea8e226b0851cb107f1563146b8ea1468f85184b96229455d3513e12e28c4f98a256a397a14a51d3b4c4b913f05c94723e9c86b93146cb152426614a4e44ba3e5c899126a0835c4692b136525152721024ac9c84d9565885ca3e11a2ac8930413923e51d0d09f0912cd452640d644d5104c90226a51a3e2562ce8fa8e28e17e8f93b4f428c4d89f23e55ca3a665c82cc4091f2641326ba1a498ab46421a32e9591509912217444a7ab5862ab209b1ae62a8e19b17eb595328a8f828d1f2041dca511b1022ce868d724d09)
(br 135
(k 0 0 0x0)
(br 116
(br 131
(br 157
(k 7 13 0x122102609410814a427d91095305690a298ab0860a023429ca6a09520224d3554c17b2d28a849a8a0ab2c5394d5490808a9a3e4f53522c28a1736554927d69282c39814dc58494abe2acbb16930226a55945252585470bf2522ad1f4ac30651840a3e2ac9a82ac812ec4998e17e1b25946290227ab084fcd92125289c8a493f205470811265893505b26e0ee408b2a6a2c4224ab304bd)
(k 9 19 0x4a90d03584993f26c26d0d62c13e6b86393615cb7aa605e9169f845a6a2528684f8932de13e22c5e8d69085691f17a24cc706b0af27ccd063916b3ad612d26c5ac9f51c1454a45e93e173106b388b21c639574fc90a7e24841ace12a27d4912d4d427d0d1672f427cc760c4849c8951212ce4f90d51c2544848b08b2f424d350870429024f9355f44a56704295a2e4c757cbb50c558578a38d91371670c3b06be93e2e64397613526e4e54766ca988b05793e2f427c20cbb3642f5475ad435ec11643427d3f05d98e27e5acbd1294355f10d51cb3a86b182e85d92920426cc50d92943642b4bb12663812663a023145892a1762c4595470af315350bb14a2ad0d12909714759c45a8611a5885da4e1472c5351451413640e252a426297a8d82c460abe17642880a420c12ec58a9225257818cbb18a2bd4707709b51c18118c90a8e20cd90c08c551c51cd92242f4b1055a8e27d0112747c26c4345c8c720c4a46393e236438ab0ab204bb59c2ac628628ab204314b909711a49cbd0bd4d4584a089484d9b29094a0a54a457ca1a8e5bc8f9350c14041cc3b98ab38608bd25a364b1080842acaaf858a922bea38af15628a455295f449143052a4e8f82ec2ecbd1452c53d0bb36412a848c11568f88f8ab10e535010870875eca185ea6a2ad6f5ac484bd9632ae1b29f8c10408a51b2b591f515290b113d2425d89082ea5a80890a5211a294608c53655f22c28c42857ca33642544c95e1025686291f121364a506b2accd4ac5bc286638498bd54c4a89b93ec1863ad60ad10e2e94d2522525e8a291518a18a6c9021574a4a548409f12eb598a2344b4d34ac15ec18b5a5a2f5350429411594b52b0b14d4498d90d92525e855c8125217629451945364204950a52f44b48091527d2157d13))
(k 8 15 0x49a2a0934543fabe22a1062fc4d8cb57cd911534c5044a89b0bd264294b39666289b9a10c5063936264d915e4ed4722a2ce49a8614b34c9d82f553292a18314bd0bd50d3f1450814ec5c82dd3f50c35d533942865b85d95a54c5598e0a5264468710990a2b22a18a2a824485b9760a2941264b71fc2ac52d4128a8c89d9a61812e23998a95a3e1b20c69764a8991ca28252a3e1362828f98a5e4524525411824853d1611022b2204c1455270ad11a29425465a5614a2be2645245292a958931dc294af85295f2869b83fa4e24cb3055ad629449947434264264d91266384c82344ba5649c8b1531451dc1cc4c8b9a769a8ab0c119a8692a24e0fe4c84ac992dcc747c13b294122b2a6a9b84882253714a2645727c295290a512a8d84695e1fc4b44c93e294264971169b890a521372951b4ac15c22ca9a6e0a515d2126a598254b71362642653509b96e4d4ad31c13e2e8b711b264528948913350d44d01))
(k 7 13 0x5cd3513e28a6389d8aca6a16e4d4d91794b42dc9a933465370b7434364498872ce5442644848d136a38638b38b1484484b302d52f3650d2dc2ce32c9750c5944854303b96e63a6e8d82554313e31c13ea1890af69b849aa61594dca99214d49da0e364c710d1dc2948b10d2545997b18359c959531594849a82bc954ed27)))))))))
(br 129
(br 85
(br 82
(k 7 11 0x17e53972988262459722253910d1510ef1a6ac8b24888689314e9081ca5392b1660ca224f75441667b84085c8c22451f3bc24c21c7f34d090b30caa88670f72cc7f0c620c2144f4a08b209728c1cc3d9ee10643a3e778418a74c447c5394715121c21d3538cd90d911f087364ef2724c4908cb11f2fca9)
(br 145
(k 8 13 0x639de1725382fd1917349498883a9e162454ef1f42c4cb07b9611f46ca561025cc9589c9de7b8932664547d1511de1de9894ec58c58750c59eea88c7109106a983a87b8af10ea89de20e3dc439162a2304304b11ee5f8a717321c3bcb93643d4a28c146429c458a34c44d024d7710e5f847106172364589de1de53a7e2a23bc538a897241c699a28f8538b923214e2c48c8464911772be459727b8338a70fe84827a27e928752442444587f2e4f711955cd92cc28e7787789547d0d)
(br 64
(k 9 16 0x6c8a74cc718869ee2127785ca3e2666885f8951ee9f87b90924283829c38c59a9ebb8c70ef55c465071ee59d3b13f2764d48720e71a0e4ad151b222a90875a3e4cc31c538d618e5184ad1923e584f713129e3d4488b38c5aae1c6a793f0f54cc41c4b84658b3dc5f94f47c4b11f11911959ca78bf3dc988e62664fceb0fc7ba8a53cb391f0eb52c11f53c7ba5625683a8223e9a91b14f16738d3b05b4ef47c4643bd1f4ac3bd674fc870838989de8a88c9154fc53cd912d2767b85393b0a74c4839c61b21731c67ba324c5330d90a89b22a28ca661b24653f2124b417e25a628faeeb5832e95915126c58c5899a327b817e99a323442b44649312b564b10f520e8aace2424cd0d077a9e26a9287ba324acd957c1212e5512d21ee47d0921a053aa216277ad22a53108923e3448a8b11820d2988a904885390aa88871525c84acf51c64c486a42ac81665ca5659ca790d1252d63451f1512b284886a426c8a8854a420974c4b91212e66ca6a9784646714e17290853a121c653c658539de9889590721220e29d191193bc87051a5641c3d420d2b12c5853b08c8e31b5310978fe31cef15112b25a395190f54848759c38c0e226826a321ea464d127e43a3e0f758c5394f07f3bd0d1311de1b24249f8d147c2550d3ad47)
(br 73
(k 7 14 0x4ec4354f13b3bc54cb5a3e1c64641c68a87d21c592424188388c9c64488c94e07b8e22c96622a8498218228a8a92d0ef4c410e3888d2242342349ea3e4342d4489151654114512a8c88aa126886089116a11f2343887d224b118b09159c09138c538759de0ef1648759c58c4fc979d64ecb34f425e2fc59cef2445388314738c43a9e11238c778eb06b1cd0d0eb0713bd3136447c838418388851212bc6b224a9)
(br 37
(k 9 16 0x2c5390f74344547b9660f7434d90e34c48f85884ad9712b53cbfa622328383447d32c4644f5313bc1ea2567b8d60c12246899620c488ce3e83e9a220c1c44591228d190cb90ea89c614616254491141344ef0cb2322c4959312a5670a31c61ac3bcb18cb3dd0d008e9f9c6458238e321c658a09061de162a89a20ef59ca582446710e718d61a251a3ea389589f9b23168a8b3a66266a98b3862cef4fc53ccb15f41c959ee2627189889f87136484a3e29e4ac4ad190e30e346438c8c96214141c9597230290ace1c68686c89e9c63bd310ef22a3043bd3f1ea1224fce347d4711f09109116a71a8e11f1c48926616a588718ef364d15643041de68ace2722ce358b3a622cd3d06b4844aca31452322329588d92b4c44650708caa215c3f93f62c6582e4972ccb10b1196232958834cc3bc124a89ea22c428bf1310ef2e48c962182122688eb232146424429de3a8212345153bc548851163fa3e23e4ac29e65d3112d2a22a2b4a3e4354704ac8708d19c2e47f544244ef59c0ce27c518831162ce43a8e1222a24b48747c51d3f46425a8c88c98209f4646b242839c616221c9e8eb17e23e51c8693138c3bcb336446404722c3f89c90e718959de54d1f0ef25a4e44643f8ef47c99b1615147ccb0a2a324e424271871a32232958ef2e4464a9182b385f8cb0fa23e4cd8b0d938d0d18b23e08959c84a3212b2a52114515127a4353909cacea08489414242828cac2256909722b246438d391391f41f52121260865c95a1a25647d8b3646b0349393040ea4292109f4e4b90754244f4a792b36425c454711de12e4688b47cb33dd6b)
(k 8 14 0xa72323bc7b8ac8d138c266a792b2c43bcf70fe1ac43a0e10e658779512c61d62e4ad2c46c88c8f51d62c27794e11a256a883e9634640913bc872b4e359c1ac3bcb909138d310b189ea2a244639de3ac1d668a8a10e10e489c68f8658ef23e29c718eb4343045450d1192cc2ccb116b2e42e454a424ac5f94f0e24f4569222e4439b21474ec2e46c94e11671a621b22c45c8e347c4c43650d08717e5c8608d938d3f048a7216a39448a324841c68a9312324844e4e52e42c48c9520e208b4c4b90778ea398a893f21c4c48a945244d905535))))))
(br 79
(k 9 19 0x4acf708712b3dcd91cc5487b96228e1627ba4228e20e1cc194ef12cb4891464232a89ca0ef1cc3bcf71b20e650c898ef20e75aa628644c29c7b8a389d9ee8389d9ae458a1af604b9131ac4594629c29d0711335d6b0c53dc5387b9ae554989430a544c8b0d6a58b588b1cc3644eca09ee090ac2a395f2461ee539164c52b1430c522a9d8a72962a252c9da663641332b2af8d67b848cf74acb30531473bc295131ae2ae598a39b21de53859a663d89981ace55449094716b454832e43ac548608759092243d5652325384c8359828a8c51b263860835c83a4220e418b3364484890a58d95446083c9525380893045492628e459ae2e60d91c53320e4bcc5ad62428984994e08ca96358b5a7e4bcb30909ae4bd2b3dc3dc4bd0917225e3ac7b9b277a1a1435b426a5d4598f2ac8a7ad2162314a193f0629510c52c47d2822c2868a8a86a3a321191534e5474c412c4d48b14326a4c53b14304b2b23ca421311e4a50909391ac52a5e2864c421e11c914e4262a587b28643ce514348441821ea18baa629c92d2aa11a908f2a39720f71d6b98258638d622d4b1060f64bc7594b43c2aa9088304b26221d4b13110f30ea18908b9a62869d61062323bd0f1ec20c7594b4ad470c526250d3b364e3)
(br 73
(br 169
(k 8 13 0xe22b438c4493114727a21a7b9520f22a471ad2908449431432a4868718a918e98a722444c9ae639522829a9430a929c5a55108314e28263ab20a620c2bd0710d35c4d443d4329d391590a715e5495128625d310419ae6998220e20c2bca89de1467188389710738c439a62362367797e0ef4e4a734434c3bc8391f14c5441d8568a6c5868886952314544ef29c27a8d88b14ea1846cef20d090a58718a60e27794620c3dc4384c4ad2443bc3bc7b9623e97e0791ee5282722c9de20c7d0aa9de50c5490e1c64594e1de10f1de5388738c38d0715f44ceb04492e1c44187b95a2c43dc0e61d9de62c4194329c2c4bf35cd9)
(k 9 21 0x31c6b21a15e53c50c50c6b21ce310d0869452be3454f2267790f29631c718f60f71de3d8c70c738c28644c8f8e321c1d4438fa10e59c21ce30e344c9105f9c63985f95e35ad60d317e9c844a422726889e93926414eb39521de2d229cbf2964c4d90ef2a213d3bd674251b0e30e331c8f88f859a7aa29d620e3bc538b59ae14e41d4b1311673d42a51f0753bc8798e09094b4cc8c87ba0e2968f9432bc7789098e1de3aca30849d648498919182344a74343644f4a71de14e8c83bca71d64084586ba96698484a743443cc75142bc1ac484a892e5388346c46c2d54b1392325645aa324e4a08892b22324841c4eb54446a96608a884493d2a2585192644f44e51f09c8b51ac62a322729896216a638bd9462f62d8262a5a6a0b677886a3250ca70d91621b24349889898250c52d1929d0f0ad0b121c14b4646b12116a6895e0fa609a671a8e2d61ae22c4390227a07b9ae41d612054b09ea8a758778e60f722c7585854b1d640b160a7a7a51ca71550ea838a79668d8538d707794e28ceb0eb47c83a1a0d93bc4247531d230d720e0a71ae5a53d59caa943166464584a186c868a120e28ca7a778394bf1ee89828a4c468921286a390929c17e3bc89ac2998b098a454484849ee23250cd92040c135c6b29e2fc8c94313d2c27791331c504908688b14e4549090b13bc27a8498a0a7304f71672a23dcd946c4e459c7b833a0ea584382a8b6518a78318ef16c59d4312123416c6ca32538b384691929c6288c95ec383053528631428ea5a3263810e1f54f22650cd90a74c44fd192fc2862b9190ce3dcd338d3b))
(br 67
(k 9 21 0x699822e429d090eb1960ea71a4209138c519a22d63dc8f829cf71b2908e3018ca74846c8d31d632c2d6688d928c4ac7b91f425510bf06b34ca98c71963ac4846c946ac9021221de848f715217e29c689720911ec759b2484a509c8eb1968f95518248448465a869a853c5f91938c38cef25622a146718bf2042fca5026543204529b22aa7b8528459ee31cd71070639c622c7b902358a8871a861ee548204e33bca71212a245453c779b227a8c8bb9431b2554e34d53b08b083116394a71a62c215a4584b9a604588e20d610b0a32728cb29c8115e1431de8491928c3dc5ecb09de11f29c588f72aa272484d71673d4a19162aa454589a620cb906091614e2a4a1a425048487b1a620c6ca360d70aa9025384b9ee47c8b1de13541c3dc77972518d303aa3641aa61de1068f8cb08aa127598e2721322c4638af46448487a9e07911c5195e1124c89512b29c146a5a7631d190c71d64b49d9de4841d6779195043bc4ad512356702444709520caf15a31c6b0d11352a26c846a42aa8a585ecc1504264544a09228c8a09d634407b2e5391a20f24ad1928c28ccb0c131d1f0acaaa0ad48432d411214b45b1512728c865ae614e3ad0f50c272488d1155264658a534ce351c0732fd4514711929caa828d553dc8107ba56146838bf0d90fa779721161165387b08b1524640c24188b29d4510954c54caf0b914e0b98f65c9de20ca311932d1f1551ee3bd1b03ac7354c14e484849d6a28d30a746c204cb1726b83651f31d23)
(k 8 15 0xb120e544bf1463f845a8e23651c5c8ef1165448a94e13b28d3311b0bf3acd909d9462bc4ac54c8da0e458d73dc538d729459859a3610746d3511b11b41c8c8ef51c35c5388994aa985785294e28a598e62263bc35c9a96628c3bca70a7294b909a94e28c529c628e23253853a0e35c7798e0a641c518b38a51d62426b94f1ee5384b9de14e598e30e331c810a718e3ac77853ca728c5787791305987292e5ca622622e4a90b30b928cd90a30b929ce32429a8718710950e2224910d94c4908719a25283643294632c3647b9662241de538b338c14e71877ab26892110d1513bc3bd6114f494365731a2225090973ac814bc3451f24a4c4b095329c4ec1d64eca7172a39de15e8384c490877a724248c94e6b84ec3994e7b83bc868969724ec47ceb29ca306b9de236204f70ef584868544d927219c29cd72e4b311f1de20cc748c7b)))))
(br 123
(br 134
(br 91
(k 8 14 0x1550815cca08a7a420fa608b9a4e146a88e2a3859a8ab99530b50b95141cc57a42a08b9a5e55851519242504958ce2be3e8fa2ac49d2b5ac5f9661b24983e8f69980962be2e54f4cc13e6c8f149cb315ea584acb91212720732fc599b22a4ab1268d80b9544f12122a24a4c12cc47c3c5332fc2424241acc15ac2cd534acd30ef14629ca997612e2c24ac9f0892a61823e8358bf1cc930c115f3c49c9a617e0fa6c8a916b22c2c22e5331ac4cd2b28c4e4b997689824c4089907f11a4e452ca712a096464933043644f8894847d14a0e22644a8499125784e4af132204264a53c4e3)
(k 9 20 0x133133166658bb03a9668d82d8d338c2425988d99647c2bc16629d4b1969787785fa6a8d9c61ae6983a94b2c234c2c2b3a8e54533059a6625e658548a49668dabe44c3c457c57c8b0d952c5045fa522969fa2651c8392f053cb34e4514ef14e0bf44d3525e8d82cd1b2ec2cd330c115269aa649824c6b0ea24aa582cc25c4b26a16652a56a984a4256848ee2566b8939dea989492b4ccd3077aa60b93c4748a92942beb58afa964993544c2663c54b38c15ea5854c9a8e35652b054a6a698908f11c6528a58d324c2cc71a669782650706b4cc15e71a563bc9b8d751c9f1330b934c07f152b3a66498b29511a652535173099ae2294a4ace0b9294b31de8d874921294a08d929212c4cc5dd5126a49a360488fe1524b94a1e29a9a614a958578a512671869874a3638c810d71332cc5445293326a8dabe1b24faa624e256256a097309ca0e15e8f92752c2124852b4dd535641192cd4b11b0b094f46c9496641c9f91f5dc32c505772322fc32d730a89195dcb34cc1194ccd724e0631d56303fac651a562a206ba66b399653c58ca788b1de8d835d334fc838b9a4eaf825c51a56224459350b346c1668d92b2941668d9262a2658ae0ca29c11aa89662244ac8512b1b22a5352964f826e849330b94e49124225629659865a663bcf1059aa2608a90b30b34ac6b916698b186c83aa7210a8f92b12c4e456426a25a3e789212522247d0712945dd4f38d6b06cab2126788256a990246c99b261391d5351354944d46087892236424caf38c1d41d50924a4e47194a9784a46ca66266a9899a964bc839370530d68d82e449c57a663585197e17ea98449c6958ef06c8a9212318a88a62ec49899a366b825cc114127212b564f1244484e91ae23649495952294cb51cab))
(br 131
(k 9 16 0x52d610b95149496334c52ce30a59c628c5152b54c54d1b0911350f68988992912921ca3051a12304cb060853a96439c69d8a28424811134a414cbb4ec17eb594b1391d42ae94a7610269aa627e27216a8c8469b2a58a394b34ce30cb0b11b25f85fa8e8d9260ca18a0d6a59351190d64d4554464c54dd47242718464e324c9581225d8a526a9d9462760b124c6504baa6948949462e44ece344c9f0d71de0e92a62986313b1411393a418ca554d7346c1aca30931453a54b096896a825193515324e295732d625a1d259d5313535c630519d24a53b4ac4244ed4b2ce28c4a51b13b4accb121135087234c11220873051913b0a549c205192e4e312b071a4218210e90a560ef54ca3a7228e8c8fa2828f83e85149091625cb9095126589ae699562562c42c44f9d22a418c3f88b07d1eca30b134c4ec699262261d25a9450a90ecb78a293b29c8706322c49976176276498f615754c54d091374843164ad092324856128c8102824847f0c6958958b65183a41fc364c52324391f28c1f49f22cb90a72420da3049c92121c5247b1268d84947d0d72c44882448c909127484a0b3a5c84f9531265483a9092324e4c114526a4eca983fa568f8a98c109c8fa30454a4215349c958d74243951962c2145481844689a8fe348a9484ac84288b09a2c2449020ef5853b0871162e46b93b5042a4b10a70fa609d2558b685386292127c484ab2e45649a8a09ca8c9492aa12115626a8c8fa6084f5532aa484a49b214952d1f38d23)
(br 132
(br 145
(k 8 14 0x1191192acb34fc2e65d84e4a328a538b09562fc15a1ec45aa65993b4dc2e6488a70b729c8c8a91b29f95634c504a308c8b71cc3d84b15e59a3e2da1762ad3716d5448c92535c1614ecc58bf28c1dcbb156464a31264ec6994512527629ca9956054a7e559728f85595314518a9b855aa2598494549562a22acb31766b82ccbb0b32a24942cc7d2ac28a5d8b335c4dd3b5cd490c5018d75254ac8b094a18b1aeafa8a2c262a6e908518a71ae204a70c528c7485da3e35c8708f8539463a48722c4dcbf055073364568a71d222c6b93e0e647c5196e17213213231aa20635bd251161612a627e459411ccb72cc0fe598bf07307d3c49f0b32dcd308f96e35c35c9291a2a43f82447f14619c244732fc7482dc7303991653818d631fcb32ad2b)
(k 9 17 0xc52ce9e865a925d85143bcbb5cd250528a31ec49c778659d2559474dc1262e62a63bcab26ea297628d1f06352c4bcb302ad1f09f0ab47cb30ee26e628499aea98a8853d1f18a35d531969784dc8faa62dd2711f0c528e29449855ae62e6315453bc5f89b9969d89b8b9484d30a31631762dd2f0a28d653c1725b8d74bc32c5b94a6983994f1751024c8469820e6568a51512e545173282b08955ac505292cc0609a61611cd5108149cb31de5b85b976a989b82c65bad62b29b96616e6985d8ac8a54dca583a55914a518a596e22c0964c8c116e69aa64f86988b14614507d294d312c54ca29761a640828c731a65ba760c609935c62cb709f172629a60d62fc34c9f28d470ac94a27e514a596e08116e49c488c12cc8f877848966528439453a45d4d754c07f2455103392a454730d71d4438318d30912cca50591d204721c8107f1aca30a508735c4a9162c6514528c98c61d247d5313734c4545296614a35c8b06b892304568ea2583e84388d1ac1ad4106125458c891413bc5044097e5bad60876742a48f8ad294358b185494634d6b0a93a454c28a544732a6b98d306b28cb74ec15a2ea9287492a2940fe25d8b454a31450c66b825821c6b1f425cd734d472ad2b))
(br 137
(br 145
(k 8 19 0x21c21c8b5bc9b9c61e222c1f44ace93a53b5bcaf8ee47c4d4ef21c9b94635c5bc1d4f134c57cbf04f0b65980e9514a99ae11c8714622c598748650749e28c8a909111227260919078a32748a99c62a4870b30b346421ce9152408ee5d810eaf93924252c9b95722c958fe232126748a289905d966608a29d254c7307f0ea24c9d82a8fa1665d9e22964ecb90b11722ece30e30c54dcaa8e922c4d416d3b3bc9f0d313e2cc0d91463b85994b2bd2b1261469d86c87d22c364146364aa8b234c458fa4385c8959665544593eb786c84f8fa35c7486c8b913e59874a764e53713b1d2af8c61572cc54cb587495727e8f8ab9612a69591617eaf849a9609351447cf11c69d8bb2dc1d22a8a984f474aa62a82aa42398909610b1224488c1151264549192044eca99c611904ca7a598e967c1dc813c455411f5ad3d272a99b223e57c3c49c95f5ac3653b3bc7b)
(br 157
(k 8 14 0x1961225183b9762a61532a529242314748d92941e24b8514e92ecef121272365350770772943a4d706b854976529a61de578748a532c3a4a88969212723a4a50e33148f9461613a43a5211b29a85187719d18a3a54f1de47c6bad64383bce91521d29a89a94634c9f0f10f1132aa8b12c2305292423e85f8c496b28a4fcab9de6c8949522da3bc484949611de13c3babe27215a5493eb381ac57c9a8a65783bd5f0e64f8cb15f1763b94b3a42962524b8ef15c4e4948e921c5fa3e1d21b22646089a9d2a285295527a30ab0832ace949ae49850454ca31162b4554933642e424c710ad2a44a9670ef1ac5d42fd8947cf115f0971b211d674842d65c477824cef57d5503592e1c6c394b59c8fa5229e2a6a59612e618a5f8d34e42ec3c45d92128a2394b3a4b7)
(k 9 18 0x5995e1663f8ef16726a1668d87493522c778d70fc146458b31ae38c5f85fd511162d8ae2aa1b22a2949661b20fe2fd2922c2ea6c9ae1414d4e957c5041d4ef0d907f0d73bc5fa52af8779c615723e9e838a5a4a49caa218217e27a544b336425ce94d4548f61de0ca5987707715c57cd72ec4845d85d92626e2ed35137294252b58931721d84dc730e92944989baae3d89f8a522c24c9f8b926aa585989b94a4d42947b1262a20a2a52778771d25d88b57c26a9b8bb11624c5b0598ad16c9a8788629c64587b52c4d41ec931352cc14c8b25d5327c2ec28c3b8959de35c1263b97638d5321c4cc7184a43656754cb309314125aaf8e353c2a425d7b14f2a6182365451e217e2cd1b57c8f8f613d57d57049a363585154d09759c9c91f05fabeab89e92926a4b49c8166bd92d4855f53c8b055c8f9661165f8bf9550b347c7b1c6a9828a5049c9352a259aa61ad6752c28c598b392e22d2b14b0ef2424b87d1ac5f9260e30d6498f617e38d530e3296126358bf18c13325c3d92611ca98bf1cc2323e8c512a2be5c94612e2fc61ce304b94635a5623e0fa5f91607d0e66c9610d95043649904294a789190730fa6084b9722362fc57c4711b25c35a422ce2fd2b2cc53c4ac99a4269ad62e62e6748a90c11e246c3a4a991b48454d3557cbb06c8e918b57c2ccaf9e2458e315f1265d92b4fcb7)))
(k 9 18 0xa48baa564ec2cc7788daaa4dc698a88ab16634d2b4a44ed3912f0d311f4e53b2462cc2a6a083bc5993d4e46b877a3e91891a7612e6982d671a6e9495608713eaa85b9a608738c5b8569a612e5985847927d210a8959484252b0a922dc62c6ba46244ab4ac28a5994716e16e2cd2903f8912a29c9412ad1b2e42be8d9230b324448d1f055a46ab84d4e3276a286b85257348c1a62ec2ccab54c5253b47c1225153b32c2cd1b504156409231994d434d394dc9589195926e32c38c4f8b9956149545231552dd2b14926e9c89ca76908938aaa5634c4ace34a4c111b16e2cc38d2307b28c1ec8f9a632c5cd3b12f28e9587196705987d2ac3bc1c53d48c5da3e5540fa7181f55554cd312f32c47c27d5309f51c38b22244b98c112d191204692a6624ba9610814bca395612221cb08644c29612ac4f8fa91a56ac848cb30b746c9d8b5859a4610a46cb738c51c9d92334c2dc4f51b1894acac895a8e1512cd2308d2a621410a9e9455642453f071ad6a0a3e559721de2a28d846ce3276aa8a88718d30a36456b071564a38778d35552b0aa96527d374a4f1)))))
(br 122
(br 131
(k 7 14 0x4fd410b14f4176608a912250415660a7a14e68a720a746c48cab2a61d62a44490e2469b97607d304b395611b2ec930ab3454717223627a4992313e2b255851d1b156a48b92c5210710931392acd108d92620446c870a48fa59cab30450cb945454c4aca99592ac4e4d147c176a18831a61a61a22425893e28e54abe0b127d531691414e53b0b49521d444c65ace16a9d88a9624985a91512122412622c69a4254881172236484b12ad29)
(br 135
(k 9 16 0x2722364e42cc49ca738cc114927268851d492b228c54a6214d2cca7853a6250cf10d30a50b13ac38ca31ae34d2f14b2765391f14322629cbb08323614e4588c92108b3c4464bb0fa4d4a723250c4a899304254c738c38cd351c48428c8a9720bb14e90a3616224429cc138c08b2ed1f15950c4e4a33c52321c2425482453113d1764cc63853a8e60a362864649885381e4a751c51d390891634c49ca5e2722d29aa32609c62d25245488f89096607d4e4a71ae31cc154c12a2cc568a31643883e95511327659877a3e1391c54326410e4191f15a29ca90b119659c9d84397619697913464f124c4541fc1de9991324cf126e2e424265a8e1d64489993b1161e27594e26e3c43c5472662765c96213b50c898609e228e18234d1554c23278aa231cbb09113908b1a45c9553c44c82a24d4712d255521292588388489692c53116725e2ed1938c9f05451322c54cd30f14ec3042cceb2621e28f94e0933ac4191b51c448898eb0b934c60a2a12a0b49550d28da7a9095115911b2a4a88549827888d890982448aca32242564d12ecb7)
(br 137
(k 9 17 0x22a22a1fca311622a0d647cb108c946102639c61c69a8549760993c4688b10d113234d150b1564f12048d83945a8911a2a894a4d48c8658d34fc23e529354e52f078a3e2e455cb12421de718579571728aa4643846cef27622c106a78cb1c627e22cbf11b3bc3589c8a8a7e3bc544e347c8709da3627647c919e254c718ee2a21962ec27e999151763babe10ea589d8b623608a996979e21e21a28a9214a4970e30ee57d5359c38c47c25cb0a662ce25d2908738d2f65c0cb59ca923227a2a4c131c93055c4ba66788c726e2e4448688930ad13278a521e21e29992909724cb117b1d631c4ed3738c09357d594544549c88a99655c5da464f8544758b52964989b8f14e457d2111b2724644a44f4a93c446551141312594ac890a526889b953304bb0a91512726089f8a89761162ed390fe1161ad4b3c51f05453927a264951120b55444192646494846cef27e1ac2a64a92925e4ed673c42252108d93b3c4b938c256ac8ac8612e44c83593b1d62ec3ac498bb564f10611121824ca7206b1c4418a192b27646cb90fa22529049a521064c8b911b2242541c5292ecd1454b7)
(k 9 17 0x2725245995505c84e53b1565b89da8671828c992d22e4ac9a60d32ad2347c1692a25253b38d270e354c9513e24c558254a18d27889192223e50d3318934450cb112149cbb155286658ac85c80b2ac8a3972559233c45b8245694c51f2924a52b04c89593e94821ca3a56132565533c449cab1262b2918a895915a2bcba8f1484252a388114709f4a5270b32ac50c9ca462a2499a224e54cb73ac1a6a18919564ac1469587593e24c5d8b709c9d691854ceb2465245252b12b4a4ab34424c4a4ab10248c5c9622521266889116e988b593d13e2a225cb8a5e1d634c5ca8e12a3acb712648c4fc54410e389c6ba8690922c45c81252b6242e5615643ac4f85ac8738c3ad231261d648cb7264f13bc1221a620c991432c5470f1204609390a1a7a554a4a4628e28ea885c9e248c59d490b920421c58a52122989560fa1ac598a8aaa27a608af929171305310bf2524f5490d32643bc9e951262788988b38ef4a4b115328e59d4324c132aa8aa9530d2b0854d552860c25a4b94a43c55108711a9c88913927a60860a621022e42cc99112254d12dd1b))))
(br 120
(br 135
(br 91
(k 8 16 0x11352c1724594e4a48a8539150a507b44cd92cc2cd3b0e912a28c89a660d92951b0ef0b247c0ec46cbf1cc3d8a31664984383b8a7a8610e2863a53d21a4c4a748c47c8d874a9e2b4a51514cc27a77a760835ec11a568e6152b8820c8b2a22b4a544cbb0bf1660ad54d434f4b584f4d92620ceb2a4627a2cd37099544a70bf14e3a8a98599b214e9b91313d2a25f8fe116246538a351c087364ef2264984f51326e4c5290951de07329c46a8644cbb143454eb)
(k 9 16 0xa789c9663b8a328e22c32c670d9176638264265431453a49c8fa1d2264a527a5384cc518cb2c46c8518c72ec89865a8e17e11938c8117b4dc2049394e21a182675370c14c53507726e1b24ba2697831ce303ba765d8599b21c6a387194e52847cb10b322c5dce315228c28cc74346391316647ca895728e5d89389e9663f849cb319c28c589210a3434215311d246c2e68fa724f44c52f29d231ec08b29c1829a93d2ec22c27a538909165d8c71351068fa863bd231230a73a51b0bb0a34ec152608a31169196712e2fc63a2617b50c978a38a746c0c6a391b0f6b58978a7286a984584594a6388c88ca865d85ac63a3e05694e2648b2362425da86918a58a1916519c61d228eb395924627a538a638d4722c29cb38e625c1827197627a2fc831093bc15a45946a1855d350774ec4d48b28e59c424ef47c2a25f8a998222c4b8a344ceb21c86a724d49e88d8c750c5389ea3e2c62728996610d5dc47c870ef44ca19c611f17ebba6618e0712328997e0ee5d89093532c2ec9aa3e27a849512ec4b88717e55cef1130bf14a47d7717725cb34ec59c0675dcb313b3a4afa7a1c68693123e7581debb8870aca6aaba3e14e23eaba622625343bd3944c29c43a7a2ae3bc53a862724c45353d0a750cc748c2ec6386383e8e90a94348c93d1dc3ac9732c32ca891323650cbf0cb0f62ce8d94e9784183d92329c8dac61fc9d8570a325c7d2120a312a7194a12e19c3bc868b5a3e539d623e38c38d190a71462ed430a720c5f8759de43a8e498748eb0d90eb4c49d96614e8c898899aca21aa892913345474848a322c4cb07b0a9aa25d89da461464c49d9d67785d88b13b0b151c9a9969b85d8638998ee4a49312f1265ad1515748c2eca544c154545350ac8aaa981ed531967289890d22691853c98a4632c758ce2624dc8b12f1354dc4d531097b1221aa6a322e629ea89314e54738c9f))
(br 134
(k 9 16 0x13748ca18b2a362a65f92b3ac2acef01ad511653a49c87527e7582fc979322a45c8254932a29c85384995674a3699859d2f0e92dd1318d1231d24dc48d333ac3a4c69652a28d8a88a944cbb05d89222ca88918a51d455c3f95154c116255230ea544a712311654465a8e09506b17eb595329c3ac91a8e17e5dca39230a51167483ad4728c5dca38ea3f8a7967272979560711fc1a42507203f94a898970a528c4d0bb15625422cbf1d42ec698d61462ec5994e5b8bb8518bf29644d5115359c14b544eb246a385d899ace97891875a8e4589c8a39a2204464711d42bc264398578b215e2aa265b9268f85282547112225e2724f92316e348ea12a09547c51cab2269c8c6a5e48c610a511f28e484255232260ab246ba95549c242bd94352c14638a4eba94d092da8348c2824c595d471092c68eaac81c849ca30baa724a83891a214591025a5510ab17e2544c425448ab2578a713eb2836a5a9351d428e3a9232bc4a848c9128ab28a2aa28c84992315932211321561232b288f89f11b0953ac8f96e0e62bc52a4613f2dc91a26a8932718998a395612305d9de3ea5e122999c625e1d228d230ab25e99838caf2dd1f055a460912465587b38d270428e91468f92f13e958918a91321c65384897e2465985452728e29cab0468b32e4b746c2d423e51a4628a2d42dc8506313e9188a23648c7b0a39061a2228b30912fc2fca72ac24e4f8a715e25c38c74a8e2cc5f84c9232dc2fcab65c48cb392675855c7b09f92e25e3b8c72464985988b0f61328d8bb0bf3ac2a84695e2e4b744cd9)
(k 8 14 0x57c4697654c5283a93e2a454c54c9f1fc27ca71470912ec454ab1d224c256a385d8eb29c50c5983f9765b85996728e49a7a16e2828aa6e8d846d290ab1469582dd1b1d625ea1929052a5e5453b26e1d295895a8e5d8a9869a5e16e4bc43a864fc16e8da6e1a62ad27159143204a3a568a9de2864dc9585daa207f4ad1548c15648d7518227a568cb0a334c1acb71532f652c918699562a648cb30a50a551c21d5324634c59a5610e2accb043a8e2aceb1fc2b23f92754cab28e2dc2a2558a548ca18919462465985583fa462a4eb29c4eca18ab053956979230c12a63d854523276295390a714a28c4a9d20d625e10e20d4307715a9da8a31c3f8a32dcbb1730a32da3449fa4613f32d430729961dc5993f2a655c5b96752c25ca98571771dc5b9a628e4ec2d67794b28eb993d2da2a4eb24d1f)))
(br 119
(br 131
(k 8 13 0x50ca9945364e33ac4a4719460b54acd328a50ceb0eb54c9d844a565fa8e438538a52ec3ad3f21e59c8d9b243cb12ce9486c8c71d51311b34d53029c5b3ac16275a8e464e30eb2ec44c2c5450eb2129e8a7889a7a464d928e21e5d89f9c69d92604aa8643547126162434eb058a7615f2ec41a864ad2907f21a24c3acbb28c4549da2622a51c1a23c86047951cb1a1e4b49d9c64f89585652b4542bcbb1091a6948434589671d2a392d0834fceb04b52959c9ea3627254c2724a4933a410924ce94f53b0454d1252a986893d12a9d9190e51192d4b138cab03f87d055a72699620ab2c48792d28c1629e92628e628519b21623449e868ab21a2a482c54912627cac9393644e51938d23)
(br 135
(k 9 15 0xd92dc27cd30d324c34c74859a729185b89caa634d13048ca751c49913068a723655338c2465888994f2a635c9192622a48c34c2e5232c416e899260f25394609b93e1a6a7aa614653d4706992353c8f94721c899c6b583a5130548e944c5713931ca38b38d30c751c96a660e338c528911e5590718e2244b114726651855cd144c7490927c272a986caa20d7364a89131393a454a6615f44ca1a5a424b72ec29c63c930ae0748b11dc4b926bb8364e32524385d8b357c1e44b89512616689854d710d94f4545092ecb746c1151cc25aa19c611324c27d5911b21cd91151b22a468a52053a36499d22a224d0954c4a44989c8689315ac969c62a614e49ae611f5ac8713713910e2fc5392d14671a86a38489470439c66c85c4ac9b22725894e2724f4930b13a457d3115317721c1ed472fc54ca348c4f45549282055150c3a5372622e29e9b20a34a4a90bf2b24f5092dceb0339260f23a45f96e0b72360eeab88d98e498638b616e3982d93e898294489b20a7214e90d709355d1306b926588f614e0b92dd6f1265246394548c14aa889102b92627c3b85c4969525ba263444a84f84f8ee5889689512627ce90a29d2849761264a4988b30b788daa26c8a89a29e92d2122543641cca70b34a4a397e23629240931212749d6109033a325892924c5f8498c521c8983d9662264dc9f34d3b)
(k 9 17 0x25249c8d9524642a64980f6afaa24a5132dca99474cc4fc27e5f8c0975564519313ad230bb2669789185f95656527091aa24bc544b70912ac54c4893144d1b364029ceb15691829d511568d9b22e4bf1714bc0e249a2617ea0a8a151464488314912e41225f88d899849a3648a5e1228985f85ba2651cafaa26ca7226612f4cd6923e51c215410851713645854714147d450814a41943c8a29b24a5393a454c1d4a884aaa6558558c728e1669b8498bb9475cc5cd373ac5d4d34ec13b2ac9316f20c5190e0f61cc499670d65b85b869926a181ed730d31732dc4989b84b9a68fa7609e9764a4a8a76a18a311f22a07d2dc538d72ecab0d32c2544b308a9022a64a44dd1524ab0868d373442cc4f49323e9d8a28455614b5430c1ad254d513ad2f0b98d313e9d88315321c5186995650d2705198a1a24941e44a8a30d14bc5ac812dc27d5308f93d2dc979473a42d22a29796e2044884f9d29d97611527a5c862a52204870102b09412a2af96e06396ea1a8e2869789493e14a28c1ccb70e925e5daa67584a8979122a4ac8518fa1b24f4e907d34412c3e9221a23a4a518906892aba85ba5e5645443a8b728c54ce947c10e1fd1512f35c35ca70a0aea8f81851f3a454c418a30912fcd908f9464eca9a5240956958408979a60952cc34d2f0e92d6a98418bb0bf2cca51ec25422a5f88a92a408e90748969e9560ea2deb393b1d25245dc53897acea890d16750c25e6293f14153c7489da862d6b3a7a49824ca8a5e2a24a8948bb0793648106c8bb5cc9ba7a0bb1732ad3d17e2cd41145344b746d09)))
(br 117
(br 131
(k 9 14 0x2ce28c28d2912125215e31a8608109714c8b0530471fca354c0c632841902a284a46c8a720c318cb14354d1b058a4212a264c111a21e3054318a718bf14e2ec8112b4a4a9828e45a868d85d88608129c7b16526e4249c8408c55845252928c34412d3453905b11a6090e4a4e34ec22cb5846c8b38c485730d71962824085796b38c584a0a1ab39412424346295e2041aca307198265a9628a1c6a084194b4848da7e0971dc3143a8a627a18a518a3ada14e9aa1e13d0c54a49a92e6b853814cc514e2d90f38d5308d88fa8a549291c63141622e6af98a252b68e354c1c6a5a7e0c71670b671a722a452ce94d53b24c2ca2a68a843d5350c589c657c0a19c6ac92714aa996b2766c874906529531c60e2518b1226548d128a44ca9850d5f304588a29431c5590a54ec4ec934a450c469690485431fc9694624c5250f16954c4a4b9a8a1392524d583083272b98a593554c5ccab9210a75d5430bb5050d04b50f50c29268a6a71a8e4f84256b1672e6af857c8d08359c4fd3b24c0b14f49491a455530388c154c498d109e90654c909d29a847c949069385f93b10e1268f8498fe1265d8499625489483faa60fa2b4b11525189485889aa422b29398224449c4e42c9214d4d138cab)
(k 9 20 0xa18a30bb204089585431434a4a29730bb146a9a8e2862de9d9470fe29ca504ba5e252af8435432a6a38a38d92525285295317628ca927c2545489704aabe31821a3c91621ca702b52110e15a6babe2a22deab84c8a757d7315116157c6b1512be5f8a8a5e3982255f1522b44b89511557cb28a7152948afa1a204978d62ec54c584568a71323055f08a8a557cbf1614bc7304f8fa454454bf09517e2523594b2245d8c6a188a84a9762420e63098a1b25f84c94e5185bd570730b0af69b8814ec1cc4084c98a978b0a2a5996e0fe2ac4f87b1212fc4182be5dac25d41cc40a4a2ac2ed0d5445442fcc50bb1dd6f0cb1733146b841a8e1225faca13f4349310d1320752a6ba945161434585432922b22aea1a4a5b4484c512b24a21aa29750f22564caa2a389290d147544628a39255cc08327c51a8e21c62a56b294e0d718a928a984f8bf434418d750c1ae3194512110228c5bc28d571ccb74ac079282b78bf19d4845196e28e55a6e6c821c176408a32dc4f85d922958d11375251548c0a548497a5614351c54d2308d2ac48c9b96e5389309f94e286a3a7a0a390646855aa624a91893166246a185152b14a17e86852a7a2a29296e6c85b859843a8695a2a12f1d23082dc9d8c22a697830a46b08931612a224c511472464bc598932443a4a2a4262a3609192f16ea88e651c0b9aa6908911a224254d3b1cd3d0d914528e9290224a24aa384ed510b296e24c6baa6524b3a7a8d86ba5228614329d471b231494a1a0a9af65b8b31465b451d4318a9ba1e029451a869190e25e498b59560ab43463967256a3828c4349351c4ed4325e21a31d2309196b28a868f627e28ab98b5a1a5b4ab2341f44481ed714944949d95615650452861114294558ca54886849aa20995149490e2de21c9d93909351d413151f))
(k 9 17 0x28a91808129ca2a4603490e538ad059ca71ec439122ce494831268d8a1a565d83f92525655a8e1565942cd23146091acaa193714551ca08a192d43c938b2a765d92b3642d224d1b15628a282242a1a36286b08c14ec1528da5e23629490a4e15695a7a14a1561565b8c548ca193b17328e54ca18ab0b78ee20d232ec4ec5599605127691926276054a462dc8113b24c505530812761025ba8610221d2b2ec152449960529026c956b882dcbb0bb152a285d92627a2244695660a3e1653142a643c934a454c2aca34ac2724b52914e1466c854a3e4f4a3a760a71f4594d927a0b151c214d92e41fca50a50792e4c50b113b0fea395627622c62855a7a4988492d0a528c58a3e0873651348c1fc2153d12328a589290af44d1b028c630b392b50cb1937049a1e58c830f68da8e1265cc95956090a9ed197b16135c39490ae60c5484a2a5610e9389e86906513d46c5590e1623e89088629c4090e11b21c9315620d6f04b0ab21d1f22c1524384f4632942584395627c518848a30c63b811c8709624c5589f22c47d2d64c55463890a8a28686a1e9184389f44c5a44988d8952c4a084998e169272524b1282a28b4853a7a12b51c8906131460ac214525a9b8246538a518c388499628d8c70c12ad6512310f0a748c528528f6a38a312614e5590210e28a558a31268f8a38a3102294558934a53b2ed07))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro c c0 c1 hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [c0, c1, hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, false), (121, false), (124, false), (130, true), (116, true), (132, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, false), (121, false), (124, false), (130, false), (118, false), (133, false), (106, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2.result
