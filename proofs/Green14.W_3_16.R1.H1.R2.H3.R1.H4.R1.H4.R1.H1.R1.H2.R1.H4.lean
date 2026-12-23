import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (2, 3, false)
on 3 partial colourings.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4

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
theorem closed0 : ClosedState 0 238 (0x20000000000000000000000000080008c000000000000000000000000001, 0xe0010000000000000000000000000000) :=
(br 133
(br 117
(br 81
(k 7 14 0x17aa090d1531e4ba8b927a335215440c94845eaea14148551494464334688c9544192908f29a8365534ec1514149aa86948494a990d5d557135064a4a6893a2a628e3453513553c0aaa0a4228e9e8a0a520c91354a4555533445ea768a851c80aa6458444909722aa444504aca8e2225da1a21aa4886a6a1a226a4f95709f4ec8688b4a52d)
(br 93
(k 8 14 0x27a2ce968408869aa5546ca429f8a896f03990e1fc4742a44aa4231831906b3848464a5225a86853a6a4f8304514d94742a52916b3065a44fafa28452abe17d2348107359c21d6f484474c90b292a13e4e9294053f50c3164a83b8a60c12a4a18c605329d3f0472ce48446494a862423b93e0771cd170ab095252408909292a419d170c91dc484bd20d3309f9672924a5331331451dd1708b83ba0a2aa94a66548b393f2d647caf94f09f51d2114743493)
(k 9 24 0x17b20c1a2b598718720c61c6b15a40443468813d50cc1474831192b480b0611d1cc9b1014cc404c593314d3f0484832f47711628e4449489109b4041d42c480858982908911cd5312118a434689350a9153304868d113c2d4998ee28e12146d5322c182a989995223a6a8ad0912c42c4d116a9f92608c9624446b0ee2c48c88d24a899212b216a66a52358770498eea9849a1a688a985aa524349b088aaa478831151531532042c52921a66942162334a50cd12919a5894e1622326695223213a454d12b44540e28aa5225a4a835a6a26a548a994a2a64d49695a6483284850d0c94a54326625289889aa65e83983996929c1ac59d2525a4e84fc908d650c8105a533274470a4a8a4783988f26622623aa61331420bd61d43514479060a194e4cc6b06b22426aa190654c1cc1cd452844b4a291e9498227e44c44d2126a4ec1cd532864cc242545351da19a1fd2532420ca18a9a42a39724f8484306909065e851c56aa61cc2989098320c12954c4393e13e4188b40421d1d080a424749330451c589722a60ad4cca38a395327e4cc9362cad8a993314c5644fc99a42419a228e28e998530ad20c4851d334ab1471164942a4558c920229818c80955192909362364fd290c915a0c64b54723a0bd13618d1d4fd4309f8d611e2a4630808a655a6616b2a24cc5e8ab4fcad82791b21ab38b388094321ad18aa93f66c66d4718cbd89f91d14913f4a48d94334423aa497a12d2529fa1ac188b20c2863188b044936a993344cbf)))
(br 102
(k 9 16 0x182509622989d21a20a27d53304568b129c14229814d5329c730408b114c8685894e2c63992e0812b43043994e4189084a5532323a44191129ccf04b56318c264832fc21c4a48d88d29ca689916210d4b49f05398a67a4615a0a927c1ccb14844a4588a513a5bd2d14525d130d923622a959474348d8e522e1d24a42b229b02464435114fc0b15152b29e2224a53f27a39ac64842229593d23619229a565550b1172728aaa8a20aa38a2a569085b4b1a7e2b44fcc92aa4ac10295a8a94aa625a0bf1524b48112145c3a4a51caa284a4c94f51308ca5a1b223a09f4a50d25ac083250d5a48c84a52b5453f1ca14a2346487516220a474294e92042c4e50811623247292d0b129a94858b1223a324e910a4fa42a19360b925a8c87288891d2e4a98a991d4a4d10e52a434454d294541ca455190e54444cca8a5209d46488a5a9a8a586494358c4b55923a136222544a1ac6a3864a4a1929494f26a8689485890251c86851d0d1629688e89693e24a649720b90b9564b107f1726490d3942c48b484a306884e9322c44f8734640a52fd514342c69f85193f26a869334443045889f48409d27c4c889a2e435195144d45fd2d09f182908909354fc27c9a92b2a448499a2e23a10e2052b10628c5684b5350814cca89210a94fc9f34486a526583a53b13528e9089da5a26d3f14a4f48d9450a51025154f26a51c9590613f27c7313b64c0b14fc51ca7a6a4ac9ea4204850d4fc8dafe4ad2915908126a94a2a09f5fca38c3a5674aa604155922a688a7a42a388c8a286584ca32ac8be0c605d4648353c4645650526a26a928c5a5aa888ca767288c9d214d4852b03057d4ac5494f4a533121017c2ca66ac89926a26a8c9ca0c58be99a8e1575b45644aa6609527e4f5592be4b4734ac47c969472964ad1d444ab)
(br 142
(br 141
(k 7 13 0xb58c18658ee21cbb126909361672aa90b162ee26d472961364f4a8941252b182a48b9769d83442ad833669f8e6121121544bb0a50af8e6538192908d95f42a52926d3f09e82fa43abe909762fc4ba2e086122304a883184d8fe2a5212ec4bace22e136b38504a9151324608909293a4bb03aabe594a724d4313d2863a4b18c7a8252523)
(br 138
(k 6 11 0x2b44f8ac86890611726c811411d23054558c1369493e3456316a3989f89f055d174a56324c16aa28ad44c24c45c9b3541cc4d89103724cab1471294eca3)
(k 9 19 0x628910810fa4f4c1060a46a09490872825c85658b040427c539825da8a0a4a8a5d9222d4728438949366c85f8438d15f44a47524d4302ac72a9e3644a49b20c9db061b208560421c54824cc14146cad22d5290c13542a46caea13e2a46c89b16a282ba9722822b24f4b939417e2a4bca521164ec910b38871671f4811aa15921cb90bb1ccc104597629c194a912680a8ab1a7e08115650cc1094b1632a2e427ca697617e3446ca0a1a22b24fa52a187286c9362d4418cb156c1a7e52d510b928e13d09b0811b25d84d95621d3f0439561ca5ca82c194720c958a0b260a49510acabe325554fc18b5ad3f26a4a455acec985289b09f5ad4729e52c9309f19227ca329e5c8970631462fc2990e17e3586082ec532e47304090e28c4fc51851aa225cb929c21a5194a1571ca29e9f97641816b21ca71522fd3f0bb45cb385293e4985f82149f09f2a45a89717d29c564b397e9f8565871672a4524ba9022ce3f88692a1d4790c90318f25c8bf16a255510c93949b50c2a44f8b91822a25f8948a932c544364b90bd252409468982524f952226518a51261cc44c958a364c8b09e972172a894304f8a694aa888728a39455cb69825bcbb19629a4982a45f8c5182365450a93548b48d21183149040a92909692b2504a8840a321022b42eca513e6c88091317e2046c93214e2025d8e610e5241cd670909023e9822ad4505d8bf3648c95112140424c484733042a451956c5858c49860ab28b8305590b1ace49841b069f8d0a864ec1464f89f8925443983ea7664a52136182458528ad16a1324d97e15214e608a52ec24cab3542923e87687759c9d8a3a3e10e1123b44714ea182d487043a42444792262ce5193610a2a427ca320c2244c88b93620cbf05ac9f0bf20454a86564524a309b14a1022a5430711824f83b88723e51ace2a29d97610e1ccab2e52d)))
(br 137
(k 9 18 0x4783e90226a0c12344645e9caa295a3142c47d0652f452a5a18a4791609496a3587712d28a458e60e52a4344b51292f4648f60d622c315452740b117a3043991611647a422ae8aaa62a6514399062520b52522a5210a94b4c526c4b4b904cd1724ca98a2a5612b1524d90148424c8f08f2aa50c8309b1ec2025883aa422425480fa96a562a49495326c488ad22cbf14328a45c4ad15095972172648b114d2a52133c4d414a4e9191112443249e9727289aa520cf27c5344449a9720554052915a688a91192f45444791126a72a5a54c1a2a984f8ad17a9481f4508ad4a45fd534d4464e545423c5489f08f1ca5e84b4bd4a4202949a2252404bf07309b23c26d2914a648204e50bd08f1d4c92e52128c4ec3948c8a92a23b89993e26a968a091945c9582a5210549ca2b51909f0528ee0ee4c89a9529984c90514a7292140545090b322421024f8b4a6660895ac60ad27c4d8d154448459d3522e26d2d4a4cb)
(k 9 18 0x4d433d232664ac6c85da5a4942363a4729260bd3a4830e62045642ece528458850cbb08b48c2f52b36521039a5a1264b51f1ca2a622ea192b25a9a824cd91523a454c834841224a80be658bf45ca90a94b453c9f1ca99a021211d29986089494143413e90a6a24254976242252b18c3992908d11522426c9691e44e868aa251850d2152c504a689a94d2f45582a26494614690a660a35048c9767284f8999ca13314c1524390626a9089492150cbb4fc21aa089094d4fc3953d1474949b0909d258c1d228290a568689112b1d24849f04da323a4ad0e92324854716325648c2a4bf09f2c427d2112317e8685f52109f48c999d25d84d8b117672a8a09fa5624227d2943454d2509fa56a289f8c90a927ca3886a56968232969a229658d0d12d2a458cd90c9484132969330d15354728c22e6489910e29a24a9690d0c9484a33942a6418a994727c4cc9687310d4844cce910e958528b13944cca394655844494a8658d0d22e1028c839a3e4d53f24a02f8da365631631cd2d16728c146868e548c10d246514832562a239543204a38a394618a434a29b29089f8749524d420496a422328b8a68ab39413ea68e551d332ed592e44042c63184fa5a3944d4731012864d48d94a5d8cb1560ad1a2949460e52ac52aa60518a62b2b38c546411e8c9da3a4404a515314a4a4749672025586b4cd3b)))))
(br 98
(br 117
(k 9 20 0x1aa3247b03d9361031ec530d516c528872a41ec46a1a1ac4344cc358f65e8898a39364a81ec5303608756c4312116b56d130d6458252808c9122474a904344f07554c4848714c2445f22c4348ba060ea4048e92a498358142258d654c80a862422c4751b22448b2344a4811211b2204bd135102454871214055310d1ac4ed330f629848487135294252a99622564148e9021822646c89a91d4644052b254254829214347310116a23227e24539202252a995212940435460a6a252a3842ab22529c91d4841b29c8ada522428ca1a4988e8455011014648ea7623a3a85153b4e45e83aa428194e1521522a69090d17a4ec53054880a562048b2428993310d16b22ca993b11e818244588a62744b09997a0992768e93540c4dc8b1ac25299899a6a4347b04d4b12424a90308c8b12548194e2940965885892121c8b21a3997e13b46c25451499a423984f49f9520a221c82a421028b9262324049d0908e69b89984f4931334fca917a4ac4848b4a411d2051709ea6a25c4f5172a44649504ba425e92b44c4644e4a92528699627e27e2e69a926081152218774845e93b05cd1921a0a50ec50d3f0ee90ad64ec7322e1011cd2b0730812422f53f0464ad9aa4a53f24c2324b49492613611a2947350d0d2762528bb0628609e498a60f61dc204731191294844853524c4d490ace23251494a2e4ad332ec22a4e46d08ea024144a46d23212b2c45289d4d48b05889708f2942c489105284a09162e52108ea422c4648b92521168ca2e1b2284365211728688a9412324748681d4b1484810bb1212c48e891115324564909152326c851454d3508b4dc730992425348f13a8092a0ac94a2bd210d94e4a09291212c4434b92f4c3)
(br 97
(k 9 18 0x74886a2e2aa8088690128221d2b08d9264344385890d25d35040caf56458881897136b69454844344349b16221cb90d919a0b94cc3a51b45c17246caca2e48c6d11b28a0da56c5d93614243a5611b474ac9332569093b0a111b25c5149321a9a83691b11e4349a88d8909362c49315b26a2429988d9264ba063b84b4b112b23a4641b44c8ca1cc8d88f2453911143c968ac91140c4ac888d92069fb3219a0751e4a29620ee19c1e45715e0ee528399424885093a1292c52d4d407740ca294a1b24d8a1057a36a095911b2c42c440ca294a2847314511126c514a115e9483a894a0247a420bb14a908484a53345fa1a458454968c921a6c8e92a21722c49aa520f22c5191174443245645328a1728e8a294a23a3a858a329087491d11d4842e458aa226e51c9a8cf4442b2478930b925c8e89d1368ca060ee0ee8b88890e1367490d2ec4442fc444b11b2458439211cc08714d2125c4844b8ee12e7484388b1171dc1dc9726d2b2042328088a99212e22c5287919a4b44b4af16a74899a220a19d2a2847a262f69983251d20a8d8678bb11d1d4565054dc46d53484444454c92421d44851d23215928488843992464bb09993b23c4cd4524229a5149d4051707310125a232a287523a11e489160e62bc474b51ac4dc5b1370a523c7b0d92323249d0a29024d88c8e91224751b40c266a9ab20ae1dd37444a093528a32496888a423b446d1d13316323a8d86b10207722d370a55142363b9367484ec2654515e3989d13625a54c874052b0829b21b22655909084ca7e9593525a88864a821924444ca328692a11528474919272096458d9176232489410770e90774848b12125c478479225289092d27208f464204464b951482915244b108692a464948b10d925c1d48f08c9b2434912bcbd)
(br 101
(k 8 13 0x1262469093b0b9a561822429ba46246868a584da1a2043992627229c4f4a909324248cc946c24d294742c439839a722d613a26a53a6643511027c814cc5490d4a44ac9989f48417c484a710d4a48c845929102394870812222749490d27d233342c4409621629493e2744e4a516a48c4096b1fc678a092a4cd2b033c48a6a8091d081464a909493e5e84044e51919440830422d114dca0a5a0c155c24d334a44648093a8b88c8c12022725a91117a7282c4548ca26c4b89308ca8a4cc8103e98213e5e85e92e2a430488902948205291cc24d1b48513)
(br 93
(k 8 14 0x39a4248c4cc90a022824049f91725a494d909f24213522ea295950c0ea4a48ba4299853c9f11a13e5144b4274e5564870e50ee1428b8f226a484e948cb9143093256256b1a8a53c9b0e524613e22c4449f484549351ca9989197a11643a9e46c9595e090a7eaa8a8a7a2e6b384fd514854d15f2fc294e92b295ad624c4fd831cc4fc868a892a45c59ca907328a9583249b15e2e4e50532f42429f93ea18a1821c730734f52b0a0a2e49ac623669c72890a56077484324549caa684383ba42c1829453a424f4728951d428e4f52103495227c5789112aa097a91a3a0e9232172728ee0eebd85f8e922c21c9f119272505170e91dc3595920a9a83a49f0e94d52b08c97236808727d734fc9a8bf0d64088a93f2324d427e8e874a6a1928c9595cc951cc3a4ac8aca5613eb389a92a0d65e8e522ea1814a1ac951cd330b90b909f15e2e53504f9d2958e6256a18e514d3b)
(br 129
(k 9 14 0x908304484b10e66693e10133ca505325c4ec46867a3a204222484cd1d44444ed391b23a4a51212f4a711d2fc065d451ad6b2a64f84d4a993e11924abea762955b0ae0731ac971110fe3da2623a23a4649cab2244564c10d20d50f60f252ab21d453469404564349d213e1d47286aa02244b107519e8895e25a29e306969251954ad6504a88b4dc9f86683f9724f8898f6af89593d04b50c2d46b027c6b4fc4b51b27ac18c187b29d1d0e524227aafaa611133422266a5a4842e433495932ac821a4cb2aa28a283d84fa1a354991212e45451b4754706728a1fc2a44a88c92527c8683544349f51d1d236c1866851c8b2bc4b12154c2a44e49b890a5a4f91b1ed4d04b8814447490113919a15710d5923ac18aca4223a1022bc9f1ac59519192554929154dc44d391014849e89ea3a3fa2e4d84849690d222528908a69174b49b09b09b4341528688b0ec50c7313d5f44b49eb1609929c810bf354324608648d95451b0a90a946c868912bd1d057c511924851b1026788795f0ec3aa6a26aac84c8d507615c398810c91b28da3a1aa8889994512d26a8c88f2424e51712111b4d55344c93)
(k 8 16 0x2fa514204204cd14c514b18e607322e59c3384b50d1d0408b39528e8e52a6498ad823a5783b2544a44a5352a567052c6b2529a88f27c1aa579161b229627d4511619eb784fa5211e4b42665a8d6ada2e21e10227d4b0af22c17c22d2117e2551b54c2bc16d4514513e3d83593a22c15e90aa62728d9ca15e2a61fc4392a0a6678404872a422a4e55312d5ac1fc7327c3548d86495254c54c8e93e06b32449a521b20aa5c84f8da88827c5d0b14448b07f19e23a4549f205212d64f4958814b4a985ec4fa429b94117550c444c892112d56480a9625a498949195140da484c185a8864f8c187b1ac4989b9529ca2e12d08b4dc92a2222264896ab240427288a420814452b11d25a4949091b534499531212b246423a8ca8a4041591acb291e2e53945ce526d13))))))
(br 140
(br 117
(br 134
(k 5 8 0x4e46691b2fcab13e26a3b49497232c23a6689d1726189a92943c2742426a840ab6548618d52e4bb)
(br 139
(k 7 13 0x15a498668b127c6184e95e3065d89c9371da2b65d889a524ec4e427d57316514ada663e82c4931da2665cd390af0ad30d3715712d4ccad93d13330cc913919256d3b23cbea7ac695928299899ad24246356f1414840ed5f45b56f524afa72058b1a2725da663654512d26624a4d4c90ed4e44ccd515b5144b464d452ec27299adeabace0ab03bace5d9594cc204c32e618626a648a28c32ec3253356c266a29394ed1f)
(k 9 16 0x5e5292d64ec5acac9411963544052917212a648cd4cc35660d1d50c286286a48d54a44cc4fd432ce828515011021434fcc14745245d8c92725145189c94550d3b1090c1414a2939504a90cb07b10e2ac830b10912ac4ba660870bf18c8350c4fc17d1f0c1192b392628c1f5013053919219266a660cd4cc8307521e59c9312921e51859d332be89899901252a193e1134048f8d50a323e658bf1864586082ecb119219a888c123ab38325150b15150107532a0e6162618a34ec43d1b11d2ac304498c34051f2553509f17632422a6490208095650d5914327a202bc91557d3514f0c94fca1a9a12a26e808809522a240454a662669c8998afa8a4fa0a908b5973099a76ce941286286a68a1a3a2024dc8492d266ac8ac8649464cd1f1334445048f92d0a330650d3b16517d324a09594cc47c99a22b383a8a948446c0e6808d90a747d7325256c2988091d252418a892912960d4310122299a7e2721951674ecc911b14e27c519454e51513910f4547d16f133156b387d0914dca2a020af4045149f146a185150117943d2913f29e56c9493309c9011cc5cc932ac1cd431962fc51a3e9a9a227e2b63553b0ab4cc8e84dc66992204b38264bf186a289d9372ac591b70c92222c91d62c4eca093509c93517e5889da66a289994562c4e42764e9921922549a8a71d432499135205371ac594a289ca221824546489c9574cd350d9192a68d523a3e81a24ec66937174b104053b2c5590c324c408569aa2663551123c5f413e80a6a26aac8811aa324a086a8cd5345151d50d03)))
(br 137
(k 8 15 0x33c3d84f84e8d606b2743248f1353555b2bc4842bd350ee3951b09f0c91aa25a4e49097212150ccf45c2bc2a4cf15a2e4e526c5e80eac79260f6252c18932b64ed172fc0d52bc8d98212324cbf19a2f48b03d93e24c5886493619e5c86797a0cd2c48b0a91ecd511e2e44cc6b1164ec8d9372bc0fe24c9b2d656c998ada364ecbf40c266ad82fe4052d56c1ed152729a89b08a8d633c2c44093a12945427c548ad4b44ccb92729a867a6e9d8274cf09d324568bf1021225e8b93942b63d99b03d86b08756c9d08123c9b8cf4ec49a0626a9094619213326e4a88113b2b69689b9162665e822cbd4e44cd2145c0bd2444b88b51424d2904897a8d8245451024a821d6722e4e845a6e9a827447a7626a4ec2e55b4cc12a2f53b26a24c2744ba66a28a895b46c202359352724cd3740cc30504a2aae57c9b8669332c51714148427655cb15e426a5f8ad17a26e8b921164cb)
(br 129
(br 97
(k 8 17 0x14726a13a22c16b48c8b2c5451722d68685c83da8e0f6a289aa1a48d7b057af69b85794516228a5684aa0251c6b058a8a4591e06b2b42a8a32042042c48f1c418b1ac670bf12c22c4a91e1ec9d0b115e28e21c9d0f613a1dc4388128c4788e1922750d07b11e5cab614622aa386493540426abcab612233c4e89751433c4889706b09d22c4b8b391ead94714708f60d372c46745aca3ace5c828ca29621626c8cf0c9102192569351672549d07d1022b61ec8f26a5c89a9454057d4ec24c4841262a863244b10678932449d0d932413aa284588f0c64895a8d84b56b0cf2049a85889a9221d28a8568338fa4e8909652ce3a867a1a2825648951c1d4678be9452c53905d13b2c47c91126a28e13ab392a8082386b474ab09fab22b64fc9c9ab5044049ca2247460cada2e2828d819d6528a21e21a4591e25a4089512ea384289d24c9b)
(k 9 18 0x13912215629c478b121cd12ac5e8c91ac8dafa19e3248d8e61d25dcbd96314356c53a6e0a333c648f627a2365890119e56c8b0cf1012acd508a9371aa9d8a3ad620c6792114611e588e90be9625ea8e5585cc2f4832acc5a6618b2acb5926116ad8b58538cf4ecad8c90bd07d33d7b1ec5349b53caf0a319e14628e14e3657b16733d4f0a32cead89ea8a3d8a288f2864f4444d910d29c9b04197e8d89988f2ce5444f5431b29d858833ca39624f499ace19e4785f94e434ab2e42e43e90d05189e956a39572461729d98b286678a28cf24c4f45189d97e434d90bf28a354578c94051d0990812b25949197e33c5c94d0b90b933c2fd0d1828e88a85499e2e4d507f2b21ca4541a2a3aca538a38ab2242bc909414f421c8a8ad11d29c4849f364276ac93d1474845199e5e8969390a750c6a8679722825349089517e564564a74dc17ea092128e8d8a1a7664a120ad2c421cd90b127c1b29d8b151c4c888860ca7242a3888a7a15e8a8a284fa8e22e929152c49b0c18c19624d8e60d915e4d88a9923d8a299e1350a7514b914529a4e85699e22a26a67a1a1922651b20c4f451cb12663642fe51cb107313e6487b1329b8444751515f4a685352522a58848a6a4e8ac9232224b49aa1a5189a93d0f926a5391d14521a4d4a689ea22475470ad14d26aa39332c44744b54710d4d41ad3b13b46ccf0a39322c5152accd))
(br 141
(k 8 17 0x588b19362ac50c41933196a38998cb4d49184cc9685256520a454bd13d2721f299b1e1f251d671052465050d58c4cd3f0914d4909861330c6b38833344393f1331ccab14758ca192309d1222c4bb1631635247292127e4d89318f2ce0c105f2c5351351dc95021cbb59c498399621263b9f21762e50d056cb12542ac4d4b12f42f4589f2458b395f48421a5d886a8e9f986a285cc6327e0875243b82bc632661cd6703995e9f9760c6244919161474cccd08fb4650c28e1d8a2a86b381dcb10532444a843a869a8a88a38a69f9862c647caf828e9fa3e619969d8648909492a25154704897a4356512153451c48493354344a68e5242918869da17e4fc4fc5f97a5d49e88f8b2a1aa4864947484484264932c67294350509)
(br 145
(k 8 15 0x2b4588588a2a2e4c8a291722c5145892a28a7c89ca6a15e8684593a12a908a18479435249a9372524f573524a6ae642486aa20cd4cc832ae2ca3949aa72bd8f613e43426e8491f3941852e49f4cc4243d8be9092c6a8884a72bdab60b1a82868f926a19e4f4e522c4dc45858aae53d2128c1462bd5b0a32424e48b24c53c39428a8ba3e50c868a2a725c847c3e9ca4351d09ca2e544255491f2434c310d10d2bc3e94510e30d210a48fe2a24884f94621abd96f27221aa28a09512b2728a283e91f58d17159159514a894d485092ec48412284a1a21a61817e5650951461845ade4cc9ca3e13a4d486929334cb)
(k 9 15 0x4fc3989d17b4dc8684dd0913f4b49cab60a321e5ec489213e42551702048f28c4aa1a4d896896972172a282c48145c2052109693d06793a9aa8a4849b92a28a2449b97a05f1412749b1222bc51a1a5d84e8325370914d4a30e628a19a949f228a159515634fc1451cd6347cb1a523545584a4a31f428c5149d156355091671464886a95e2b61ca28c7d23e5c8318728a34dc28cb91aa2ad7313513f13f28ab993e28c162949f23989a84f88717b5acac84149f22e59c81514514728439722bd7d0e528c1729aa5222e39496a6ea197626a23e4d5451591921d24545590f4d44d5671355f4951451395f44aa920ad91f255351724a53f0ab22a25a2c68aa6e1564dc48a6a13551c6785889747c6c8488408ab254bb51426a6089aa5a0fa8aa525e89a88796927466843ca397b26a4ea8a1da51ca891f1722453f1352ae9b9f261a7613e13e13e5593f2420ab27d350729567c89a8f94a5790ab47c14613e558d6588b387d27c6326a4a42447b12913e3982ac4a8735f42f44fa529d89086a92a418748d51672ac930631060b1564394bf1594847d1351ca4b49ea8613e2c56311747c53ca31671222049e8bf1171f25891f4ecb9091514bb0a293b274514ab1473a41474fd5909758c4d56727208f2c5450b928e2c6828558b94ec28d29115505492f42ec2c45c8a2902a48590814d42b42ad011920ee5d92a28a5f42ed5926a5ea2e09bab2969991222b2ba84b5595a45944a90527624466aa226e2e494ac608091e2ecb108f2644b8bd08092255848972a29f210156411eac8a34dd2130d33))))))
(br 84
(br 154
(k 9 16 0x1723d83b51322c7292d094840a5a44d2356c44c3d52d2fa2e49ba7625a39533046d0f07b1dc50c46caf0f62f82f9d228445a264989c820c8eae68d94f2762e619a578768579f2404334589393d52b05f5dc9d94f4cc2e612657a362524394f27647c9090154c51956282514a71569089d1623a417e9e8b112633cf92b6246485330cf434141474af28a15e9d8749222723a46097211d505133b43049b91d0bf2ac648cf405030af1395cc5142e48e9215cc2e459d770874754302f54317e9c9ea8d94f1462e62525649097229440482a8a0575ac17a418c611a538419561dc2bc9f146272499ea9984a5211292c44887494a1d228cb914f474102a287c8c12e490860a522868d90e0b98da908ad0b94e42b52d13346caf48c46c968bf11b29c4f83a4c11620c65f93d48c27c5305311b1dc4fa66266808969469d97619a22e7a894a46094a427a852a462442745899aa784f54f4744cc4e4f507d19a94847ccd3e41627a9224744e4a52029d85889988d92648cf50cd244514266a2a9e19e9194a0f548d3b17c3d433d390f54cc9e94104f9629083d8b388d0971f54514212694a02899961da474524c904688fa1a9c95913a474589a216a2ceba94513aa085153941411a176589393d43b48101f4b117687a0a2aa1f4a19821a286a520a30faa38c9041943146bc9762361455e45924c20a2c8419331f4a194e2a62aa9991326e2a6a1a522d624c558a347c44c9995311d50d3d48420c9f88b11d1054853709354c2351f18106d4e422d4516a9489f8b38b21823e8b9a3e2a647d292ac44c515292ea47c9d404eb)
(br 161
(k 9 16 0x17c6491b0af12913327c3242bced18c40812aa389f19a31a3a242b585e8810f221c6694e066a523196b2825f9d64188d8af0af33c28e5e8c91212a6578a385e94e318579261d65f82d93e4193b40c405552023252921e4e4485371212728e8e501d92616224c474a712922e678c62524e44a49c8761925f844d3933d5305f9021ea394b114a24c8904194e9fa3612159c6783252912959ca694144c9fa5a063192948b3a8e9581fced0cd29aa393d2b6192364932028184a4d51293345f89099243c4a51315321e32431a3608618d2b0cd1014f51d3ac9b1371293e4a49672a60ae17b42448d1309f4b45b56c9989b89f52c172bb95b2768188e89092d40c3252926c4ec3b5091094a44ed1f3aca3051c830d524c5183e93e7a89109f12118cb906314f24caf0a7026c434748496760c21c2042bc2249c90e9f84849ea3a8bb06418949451ea10659c4489b4744344d88945c930539364249c8c12828e90e1f25c8849472822f87682f9267a884824a3a578c68d8af8bea423d44082bd21236a389f88e90d51d5908715958d454ac58c4053f21e484405450834349988292124d6b09493f474b3818d2943499810d3f13e27e3c8af1472120ba9f86a992204630648c651c41529145204c10831014fd6b4848f843d5f14d59d2b3ac10e8e89095727a564af12925a4e4484af3d445c182ab96f11756c872d619e2f94d06090eaca8a2aa1553e4872b653457a1213ea7a4622e212948b3a5a25a6a82f62c6b38c614e2190e13e29a8a28a4b48ba6e13d59d1b4ecbb)
(br 182
(br 128
(k 7 11 0x1172264eca0a262ce226a0a56a2889a5a2665143ac9314654d1f10548413340d1725a2928f91e4740ba9d89d9d6182a9933256b19332a628c679da1963aca99261962b482a263252909d9331968b875a5228a48459d1d4ac27e45c828b223c930cb1d640ca993351c2fc998cb27610e9595347cab)
(k 9 17 0xa6a1a3b44e4214d90d519e76a3a21a3659108991d365052120768d94742929ba1a1f220aa4a8a23a9683b54516723e7a87d0a34748682b5451ea4348503e97644c668659132b5054a581204bd424c91b21dab39aabaaaa2ce6c86a9554a51d1552528282e48d88e7c896929133146758f92ec8d8ab14632d0920a8f8bb2fc214ed19e28c4e896a524150d0bb13620a578b510d272528b93a423caa91f0d51128488e91f1f2768514d94144250d13325a514848b94a44245c8a294a26ce9204b92121f24e90d0bb1d28e90509d1134248299e11f42482a7a4cd53424bf14659c9585fa7e28a7c90d13327e82a5225248c8989ca3628a86905175474354a2a12768e22763644dd3913946c999451ca1da2250d0d90d91752251b2268284a82e8953b5092454109c923123514958ada2e2468f89692325647d3d3e4a494104f8bb0a348cf52564e464a5226644c11274a363e42ed29414b1074a3a22627a47d1d31a23a7294550423ea0a5a0f54753909f96326644ca9b0a2266a8b39135144fd054a41d624d1f2a640c89881a5a10e2f481a4626e12a6aa3a0eb4fd29424c1046d1d33c0aca8e8e94133c890cf27458889a0a0cb226829394cc20aac866a8e2a60e42fc8322628cf5075a8e848c924610e116578eb24d291032364b4d904b92b4a4174d90a333c6689ba0a869a21122ec2bd0510527c9c92b19223a246448a2a1e2465d8c92a6176998b120a6784cc5351b224a98999461ea54c93162282758c947c51440c53ca6a464cca982ec832ac3f11d25c2ac9316b2ce54ca68b146c1d6479929e8294eb12632446cbb09ba3a4f5131462364dd030bb4ac999b210f10f24c6ca262ec204b38498b554d1b085272415330931394cd7d08d913182409334ac54c4e4f50bb19682ab2256212204bb236918c94a521))
(br 196
(br 137
(k 7 11 0x9091d5e4c19053641b29cade0d1364932b60932d41267a9022ce1f51d20a948818498a5a0696953246252959da09320a94a0246d392424b41429ea963552111d4ac3548da7a4a49b1211264ac3e8e951423c949462529d89e93914b4b48d9292763d8a291b32ccf)
(k 9 19 0x12d2824144ac9d923084a468f93d5142d4828919ea4ad29090a4642466a1a29213b4b44b50f0b93948492114f4352308b212a985c953276a59462524d86aa3a809474b48493910120c8685f90514759d2923eb188687694720c8fae656c4988e94125228a3a47c8d525228a8696f4b43d45c9594e456456d171293e4868e942455cb9895ab25bd2148c212918b928cbb11d23e28a121514ac93954c8ea5628c4a4a992d4ecab0a2aa613d24c524832567a88e92b27a256a990e1533d49591d2bc9d8538335470a7324630fe0c6394430a70a54f42fd291da4184e49eaa64accf0cf24c9b24628e12125a5284351d354474a392a23ab18e513d3d428eb1a8a4188489f93627e27ea28be58c4fd1d09c93d474af1393d4931470a2a827492127a9185cc9493d18d3b2ec2124985284fd9324c20d2926cb98514849261269694114718c95ac614718f56d6348c1295248f96758d3b32d1b07aa8e45c0d95cd2110914527a535212029f89094722e9c9064ec15351c76b064ec3555b4a42ce9090108691b4fc9c92960c51d1f47443c54c949054e446d3b080aa64f52123a1568f8a61094e48690511f45c4e51d0bb0a9a724fc86a8e2a680a422422a682a5221e47c285292a61aa2ec65a429e9261474849c89494147c4a53b13b474a30484a70c60c686aa6959d609693924217a95a8e10e265230f92564753b0f956ca70b3a3a2b68492d08ea422847ca7a19a424a295b0a32429c92b434cf047a5a484b10a085196a8e95927a0b959c86a723a47c85e84da362952136425aa78504c1474087474b92d4434eb0d54243543a4b917ea282f421cb9091a725f8e95044b4b1294ed0ab0594744795340503))
(br 175
(k 9 20 0x748b192d2424197654c5041065db0627e48494a7e16a19c9319a27e7a85360c9584fc499452ec588b919a33c6326c12b20cbb5cc0cf424668769ea4daa62721b225aa394109b4a5491174dc95ac68d823a27a7497643c538c646d3b0a514b1474a418d1b58c10d2128d8a126ca79261069599612d4ec524524cb4a49094623620236494a4223a9e855452b062ad392560c954c54d0f0c928e8d91d13b4ac5d8a630646ca392b1763184151b21a45c32c4a4c11922ed2113925252d1d11d11e4a53d24c2729488491d26e868a9a42519d60ed10c13745c9b2424ac8d8fe10f4b49d91b56c16296858a420c69593b51c22c505210470c69584597e7583f95b28e418484d91ec26c759260b997e8088d91d07f2fc1f4c13b44744d9265589094627621a4848e91627655845a5667a0604fa5aa09590959b2282678d11d28e84f52d424564474cf29a2c52112b1454745052d11d485011530d5153515170814b48d92b1451823643049729a46d214a513)
(k 9 17 0xcb14d1ed0110126cac82b87b07aab26589b4a42aa9492342432c8089b47415e3d8cf0cb0ae4586793690a2615e22c294588be1ca4242c43b0f6b18b9a761724849490e5d8ab121252176a384a52115626d4512321e4253d48d235cc5594f12358ca389b4e49f8cb2a6052a8a1567a976252484cb0cb3342ecaf4cc2529f9452724ac15c95a3a0ad8ae2ad830f6a39d62524f4919330d92469ca26418565331ea4749d84a56311d4ec4750924252ccb2a648c1213d45c9452762b24ed174cc28a998a2ac69584248089d982b192147421aa3851d5526eb98aaade2723a48e94d21ab1a465d84d895ab226ea993327622d1302a6c1a8e9090f27245c2a694a264dc8e93b2562eceb18c48c4f51308ea762428989092948c32c94894a76434559169c8cc88b14723a47d753ac4ec4f48e9d62769191313d4845552942448c4e51307b48494a6651844c26d1740491820d234245350d0f90af534ac8d521a14eaa98713d424a28c14840f65c8a314526c6a8768b399e5595513919e3650d47503))))))
(br 154
(br 70
(br 114
(k 7 11 0x137060a3a5148d9f2444808a13d44dc5095e5d8444cd09d2bc8e8c122a405030a5284491462362b8649112745149d90214548c51a9e0bb48d3732c44465a02444334b103f99a688c14e4244454359013042ec809423482eca111b33428c99ace7c81968892228432d2113934432c68a022c95611526690911159404142498a34e513)
(br 102
(k 8 14 0x17e7a8d6226266b48bcaa288846d673e4305432aa2225081166193a5152b28e4746187c9225584449d32c1fca347c13a5f84e827c7f304ab15e8a85f84e9152ac3e4a309d2e42224e9154a475040cb92ac20c9990346c2449c868891444eb0d11f248ccb0d128c28cc908da065794e1291d2508509022447c88d9032e440cc933c1e4204344754a45c83aaaa19640c559f21a21962acf94e42ac888b90b94e4819221a23e43e4ab09c91f5b5111294552b0a3324b1)
(br 138
(k 7 12 0xbf4ed332b646c958202b38e94ac9d8931468e8578c109f32c5f8bd44c2ac6084f8af29e4ec559424348ea065086b0c6073284774dc8d8ac956514950ab0772845f9020ee2542541dc73284284811f42041464aaa646c3ba3e252484bd2f21d28698619215f325112522ce80864af2434eb)
(k 9 17 0x32229e748625553e4475950819d217632cf910226e6887c8b911f3a4ab0b93544447c8e929e86b4a1a22224745510246cc90c311d46c898869d6ba82b25d84097e528c315a2f429c2fcf9344534a19232c4236688b12e545022c5c9ea3452920a14f5242c5292b22e45196244c3c82c97e4345c9a2a884f8949d640cac9920a8ab295899a2645c564a8b32226285294040f224a5c899a524ec899a21291aa7a90d20aa294903c922888c95a421e2a29991b2ec818a33e4444544b91921467caea4e8338a9a7e22c5c85896f1552264743e56d46c0d1494ab236a9830c5daa23b50d15454c8d8bd1112e4868da196156749531920ca689110a71da868768a71d62c4b95d42e4c887a96534422647d87405450458cb2c45189f15e1165f8d10498eb2c4688a317a236528ae2523683e458a5215a8d8bd12447475a1a21a2f44f9131a240c619723ca720d11cc659370e911b3246889e97a0e6404b16944045d89f09f325290e92041623a89e99227d7510135430c5d97214a3ac8984a4eb1561922bd4f1010f63a5130cf474550bd2023444e4b11f2a282ad0323617a898c311d515751842ec3a4cf1aa1729985c9110b93e474a7a15617a5d8eb0b946c2e4f91d29484a4af0bb2e4618eb2b2648948ab27e1e4474e91aa80830d5909c986a28a191f2e42da808c944cb11b5210b90af1729d865a2666446d1d1132024752108d9921e4474e907f1765c8a88eb2262a2ca8a8a3a0e954456c3a57b4a5592fa2a253d49155a51130c95445c821c9f4a48293a2462ac9d8ac895485430d62728f9d60bb1629087494261827d6d44c1429c8d21d2ca8a99222024e51d09d0a12ecb90c30e9564444910899da3a4af17213e2ad1d5a46d0359d644c5650511147c7484f8e93b42ad1d5d40a14155903911327c414a11562c5391394745648ea9217a3ac5d8458bd30c404b11132fc90a521763b4b9514c1))))
(br 42
(br 116
(k 8 15 0x484958b91222a64cd4529e2568e82b5534ec5195619e4985189697a14641846c952bc45a2613925a484a317e91815e899925145a8a507b2e42c4bd058972558498ab3042765399a8183285a8e64a4528a29052a620a8d9172522be3b8810a522c9309116a4b4205410ad1132d55122a206609da1152845184a99a12a56881172272334a505d14a2049133c28c48848a7212a2453b12322a4e5450409469682ac91116a882445792a2564b8ab1021563e8933041f45589712a12a4896a589861421da272589012442545686196215aa28b94b421a1f2a2922565510930a8a8a4a8a517a5a8a29012524e4c10ad98643412aa291d46c51533454bb)
(br 134
(k 7 12 0x23e2843ac5d86194619e146949390cf14e5599a2225f9722b216f3b4a09154e466929067a06889920b5474a28a11462fc9d16a6188f8a2a0a528a297219e19ea899a4a4f90a9a3619a8a9290558a347c245150a34a4eb17332c4a54314548cd1)
(br 143
(k 8 17 0x173090aa61ea41a360d15ccf91cd2b1112544e49115a5587b06599a2e4a79069994312948c25abb89d17253c659532862ac9d94624646c9309ca8a13913a254c11f27a8a287c9ea488518811ca5c86aa3a5d81928b90205a975525012224843c8c92364a8565172e4485290aa9492ea4eca895b46c27e8d95656443c908ac92213a668b554c50ca98b6a3623655ade1674ec2b440ada949f212e284488909292c45c97a21e5bca991b0ad953405451394848b30c404077564c1514544c924246c6a88e95614e2ac25cc312228cb905e9211a28d9450a32e53915b3265bca197b4a4eb)
(br 161
(k 7 12 0x24c5186aa3a1015ac948d60d6b592633654ca344c2529691d4ec28c24d5b48c5152b1530f91474850346c2f420460a521924a9daa39624ccac93d12d28a605292827c84ad45226474949174042c425c5089546c80a4261894945244949f220a4e859d392525a94114512a8088e9393042c44993d394524949012829697615940446c60a821225145ca720d114e589014a43445393d0d140430c6493d2664a8b9484eb)
(br 170
(k 7 10 0x9d1235443ad213242faa88e525aa48728aca5a22249491aa20c94049e8a7485370819214dc242619622ecf91334e4324968a88c91629c8998b13442c464a4208b2c44749d9332ec2b45a8a124cf946c4042d49f2da4e9621d6688a104f93a32468aa2167544c108b11346c65858858982758b54842742a2204f5242588f933529)
(br 179
(k 9 16 0x21d4116f524325511135645bcf90bb9961f2959592762de244c32ac4ec3243493a398568c10e21222749c8d229622a99880922a48249a21a22c4f9514544a49330b14e46083e5333442ecc913944d1b01d4cd0931e4cb17a13e608b50a313b226998c30c32f44595a26628cd14a452c2ac4087c8bb1cc518404648c11cc9515633ccd14a12a5785297628c83122998544cb0b50812c4a318213b2c48b07693e33cb909d94657a2616f3e42c5451172e413a244f908b4e51b13348422c5149540427445a5261856ca310622c0f92751b0bd4e445880a4261880868a9213e6081fca30e664864a425643b4b93ad5311c274484a48acaa2608679a2034ab20ea6093a355010650ad12621c2ac913042ac8d9a29c85296d2b28a85da5a153255512fa4e84e90209327c5f8bb35454490a36648b789d0ed13a8d89c89d29aa28494c324246d533e41332263a9a210616a689029485f89d1862ac5d8968bb28cb916456c19258921604769151214044843249d1013545cab206a93aa28405454b4345150a9a2690890a9a30422a589010813045cab2948438688b50732c420cb927c2c48b1821562e4910711921628089124d390808a352c9d85bd6d1456044057d1aa998b79472664055313325a9488a868a528da923e8304731060aca56998959065584184acab1cd1b09993b334cb0bb196498999462662deac84a52b13345d4513356c2ac45aa61ea544c0a3613346d3b30c32c274948d6196398831461624584e8cb25222d0144ca1)
(k 9 16 0x444153405811da56cc9121624242588c92de3b45155b1a22e5591151725645b4aca5a26e2e521145305290d109f2c42c4a31821063b4b910122c2c4930b11562e4809229c8768b111723a809111ca454444808d14144443b4c91454043b4b95d5490a51013e42c52924219a19a95866a062ed3f56d4525654c9493730c4ac8195e48d590f92425c851cf91592729984e4c94545255127a11522e61a0228a544be95b4a53b0c31591f24a52b24623648d370f92529e8334aca569c9ea0d60d66192912928c494cb1164f44dc648cb25280a2610508ba02305450814549098620a0b14ad0117515b525151774a53b0af22a4a45da9e2e44e4948bb0c1272484c33d417a544959622224e8608c9196808b595b2a68a8b78b791694a26ce851421c9d1ac8d8971010f92744ad2914e46c0d66199e4584acac98648c4591b29e418ac8809161868da2620644c9306b1162768994613b4ac4ad39058a56a288aa9e18625699ab2558b98a526e24444c872ee25244c9b986236a488a99a2265ac91a9e22a4044a4a74eccb6bca1)))))))
(br 56
(br 116
(k 7 12 0x55a0613e5d8a32e64acab12128d1d0919761da81a9e0c12e4508954ec2e49105ea064ac5e9562e4948bb4ec4ad1d0911164751b2bc2f45c8244932bc2c45a891172518254af33c3048b44c5d45d45da7219e2f5210bf5142f4b529444c22ccf3342f4204ab0c1324204cd0972e4172608608da5144148882eaa220a9c9222022a25da42102669421461e41dc4892628a5d94a09692a28c4b8da544305392c410e588950953b42f4bb2d4c3)
(br 124
(k 8 15 0x2422369589d89c92121c4eca297e4851b5cc4ac4ac872864197628a23e95aa619e8d9291724ecac9452ec47ccd4cc0e654d2b0bb0732fd1b22c1ea14a245330f550cbb23a4984394527a48424d2948c2762e4398cd0b921c5792948c5594615a2c45784e8cd2e43b48097e0b933ca111b5550308d9222763c82951b394176528ab162a288d86d093294908ad1ca8e85599a658bc8f523a192082588519722842ed451b41ea58aa2129162295214e41514ed1b23a256ac9370b14a4790a99565448693717546c415450bf2e4910afab211b59cbc90d095a3e9e9235445656d0a8a369d8acaea17e17943c9196241480a8a4e82049d04395a58891334c3)
(br 100
(k 7 12 0x294494445750954748692210d244948da4041da518a50a540428c86926079172b3836962294bb4b415a4f90112a20250982474758d52b4731aa2048d96215e488a992a1225088da3e43515092a722a28e81fc58972a091139433c4dc8694630ccd)
(k 9 19 0x758912264e84e859cf50f547c929130bb474c121aa085da2a1ca3352108b9862269091528426633cd10d12bc4149117a1a45d8b11761b43e9562f42ac6912a12a4f8349422c41649593a13a6882749524228458892608a98a28a108a142cc89d304514d51454843042ecd545427c2ae4acc112a294488c31aaa28658579828a86a8ab484690d50951626089280ab20898f51ca909624740d51cab39622545da22434444910589ea1ea889422a2608ba921050a42176609aa1864e8a98589aa688a18c14dc86ab224224258850ab20af186488bb09d344394b14442846a82ecd52a64886a8a213a354b10a11229ba020d5564c15e4790a11823442425086799a2d40d2a99222020cd54d151732665d8ed13347cc12ac182568bd14a2841da454c12ac22d211ca15668a8a14a0eb27c2422491624cab09f28a24c1423c9163996201fc8b206558558ed0ea498a130452849850a42588498913451b09117a3350d4e40c315e32c27c5d97a909152844850106a97e27c9d15a0579a2142898fa30c3496a0ab2fc5d8bd1864840fa5096a2b4810a10fa454404a883d48b08b0cb205450fa9587a88b18c1a27a9014b412c2493e4549d0da0c31f44b96a0931f47a85083f95b1f49f1e408b3d422d015149093917a4b48a8d25889d89e845ab241440986186284344930c32045e89f44c27c5d8b51262bc558bd3acc14a42ac508ed21a0ed52d230e619e48c7b10350c4a48fa762462ad3305599e2743b4a320c23e2c4ab13e2fd2b04b8871da2c4ab46c0b6518a115b46c398768f68984889c93e25c2264f93a10f28c4f9627585189c9da3044885a99e274c3043a4228c88851c7916228c9f0a32427290d2ecb9))))
(br 49
(br 116
(k 7 15 0x14e8995a8d95321c21c6905f1163e8648899824885e915182ac85da9e15a44c15a236538bd474559822c54504e4bb2d244cc14ec11d304951922f42ec678c917a5646d0951f407d46c6d2c40ca608c9244af0a88ca2bc55848982176458474185450772444595a2ac950791392b4489460ab304bd0968da30412a4388b0ee4884594628e4b9626181e44097630c5583c85da425189092e1f2489720951466788194e1222544087f2accd)
(br 134
(k 5 8 0x5786919a2449d0a0986474444cd3245e82bc9d09d3ac489a210333429cab1762fc206538bb28cb9)
(br 161
(k 7 11 0x2262749d86792948c6184ba5613330c8302748715e1624b98629d1b14b03456746d131461aa5f92630495484f523a3e413a7a8f95143d48e8954042d28d858a8a2ce96a760489f24e84e92a484578a330c14e7c8a093e2725187c93a106729725d864933060a8a80969101266ac896a821469c8b925212a28c28d01484eb)
(br 170
(k 7 11 0x16f3242fa7a92d3445bd010eb0eb20664a2214b22c9d92b1213ad530c314625a75896aa21862f453a062a69f84a8204c1325214dc334668c33e4b117a272272539413044e8609210a74b47285899a274c90b13451b05256920260864aa2101565213541d46485698209d324688fa2263d4669020c32b44ac9d0971d44ccbf0a329c4847d2c529)
(br 188
(k 8 13 0x3b8830a321c3e4998a3226488569161764cc5693e12229c4f8a30c134426688864a02344345291824e8948878bb22c808348cd12d1e432d3927c2e651c791134e48da0621e0f2809a22064044f9925888e89f25234427c5389144427c6893a176729723e83049c9010ab3447c9223242ac7c98233467a361d66884fa6e26e2ad0109310264868a525688193b10f5143ad2913b44c24c819131d62ec44ccb46c28c48a6e588494f9236304689010c920646c30cc11a28a84ccf54444cc7c91b1a294864888962344618c144c9d1ac09f2744b8af0f519a568a7304204102669452b24e84a4811f4d104e8a7204f90578eb274444608ad3343551d0af13e3e99214e2bc6796714b3444047cab21f2186998cf3342bc60a2648825c8102524428cad0873941343e99a1063a8518519d624646cbb1863949d2e459)
(k 9 17 0xcb53ca68a9a8a28ab989c82e56f53ca49015d42727683057326e30d01091ade94ab2087a2a8886092d4a42c5210a3a9e9c8a6a02129304968e51294e55909f122274b95b4202ba9110c11622f48091513b2442e4ab09146d390c10ab444809ca17240529129172a2aca0a49d69993b0a58eb2756f075a664ac9d902282564a8a26080986958eb2962669d89ca26a282bc55a6612617699ae62a289a3605599a2bc49a6610e22cc34a432c0832bd6f44c44ccf02c4951724f8a317e20d3308092a20427467a564ec8d90e2024895a094a5654c870ee588949162e42529d95328cc309112a32c958618d628e418cf0d1182106948f927218680a6655846d470ab15e2024184a9f227c5ca661862e53b1465d88e23612a6084aa5a2a25685c9021761e84a8c20c1205450bb0b9141304ed19e28a8092217a2b46084a95e1a229260911245150c919e304488b93345045042ec8145444c45549304324d10c9102948519722562a6758cb095a6689a220c9564544c11222a2a492940454496843a362365d9453e49d1642441645884e8d51e4d11721a2ac87689d32422c5e88a8f21a24e88109d304648b94a44a48a9331922e52112d15351c4ad2915345413a3acc32721d6558a99474ad334440d2588792523544e8c90af305011f567))))))
(k 9 15 0x1cc9c8d10cf17a748559f208746c10e9192b1cc91839a868d97623652c9199628c2442fd0119281a3a10e2565589587c97614c21c2661d9732ac5f060ae61422451b13a39a8a28c394818369822743c89c8e524254c8190e0e651ab25c817e43916889212a24757d2e6474c11cc1cd034ac1d28190e11f1cc59d3354cab0cf48c4a4156998e66581cd2323a10e6594666821c4b0488c146c930608e61824848748c15b24c873940e68d95b2961062e639a562364382568d8e6a995604e90e3952328c0c113a254736cc919967a8274a3156394266608e52ec19e4987488d9725585289312948cbb08d87c94a5d90321c48c8191b24465a8a08b17e818818e510320cab0ab52c4cc948a88e540ca328612928d2333428e46cab08b126a58a317632c544a5a4610624ca5853a3620651a868e813e5591b11b24c4a962126508b90ab2442e49f2ed3309354c2ce65a9608d9265da861823e44f5210a34a428c9312146c1f4aa996919eabb815a5f8b116a17e8d9262f4418b912e25220c9f0bf02c4bd17ea99161164055b1d22e41ec6b28c52c5bd331592be2f54509346c4053925226e91996898a88cd2a24f88b1152045ea5213e4894104e97214a5f8bb0cd0d629c274cb17e254b1444878f22e4558bb14a2fc22ccd0790792e4bd12a90832c27d152422ec4a962808488a991b4542c42fd155441f44f8f21d44a9622945ca4221a40422a5e8b11723caea236a28659290a32fc2c4b92741564e85c8f22942743c9621624e48b334d10a985f93a2c451a2a2724884892b24a4748f929544444254a33345442e4a30792952109346cc9046c8315b47c298a391f24c5cae62423445e92b09345c2fab389ca8a252aa93e9986585ead62fd130950a722c5683993e24c4e4a3956a984a86b09f20c344bf09f2ed43304eb)))))
(br 161
(br 77
(br 64
(k 8 13 0x14111711b5041f23a52b5150d09f14e28e9586caa28e82825d82151d1cac1866a0a33d510a730614f2ed5f1862ea678aa94f19e5885da0aa38324504bf176aa86488507f17652a3a15f4754519e176829b29088192b0cf10d4ac75a42434538a30c32ec484eb10d4ac630cd27c3350351c544524909411211f2395512ec504528990b9544d94752d1210cd0b297645d450b91921ea588bf4851b14625617e8e9d62422fd1302f8b1514484a288e1462745d91228a47451517212b289f9092428689730d29)
(k 9 17 0x8d88d94e2266785888d99242446cb92ec44d010e513921a81854480a0633d210d519a36467a5a0c94852911d1472e4544cd4ac4749f90f24230ea29472ec1412e464a420bb1922e52110a2d52903c9721726c8b50b53350d0a0a424756b0a6a4233464aa610e959d64f8c315f22e11e1013248695ea38579260cd51ca70b90bb1b2514428914ac2c4cd0b91768683585c8b12eca385899a758908cd44c9f21e4e890a36244a289d30c5d8911b2568cd0cd29c334236618a6186769451452ecb117e23a4849494617e2c50311b0b130c46ccf12d12276876a8a08548451876a8a244bb2e4f90cf25620664867a362425f85888d9925d9ca318504679212e4808a116a172121564cf2c44845ac7699e45c3e51b1265d890858a525ac46c4ad211623ad4710d1f27697e16256416281a8e0f928a8d96b2b26799a0338bb4a480b6624224c9699e2b2ad858871242404a0894ab6be88ead62421ea3490f2121628d88dab6a38a992b1094a48e9da25a16a252509da4844985199e0ce484bb434c31b419e5050d0f951410d3e4a2a56524749092028e840d5123a504898a0a2e2c430c81a029b8b4846ca69f2a890920228a404a4a3a15f4ac4f9671ca3e41d467a1a355414b414a2ec364b546c16a8d9621862d458a6e0f91d25d8b119a17667867a023982251b1d2404a999214e3a46c8528c90c933cbb0d954482a1a192404d548495))
(br 70
(k 9 17 0x2fd0d4742544f84f8d62fd130ad48c29a86953252848688b69186b1234849982f46b1ca4845fa2651860889962354688c914e33d1b25608e9da10e5392146cb585b11b56c2fc24c9f44c182818a717e3581b24fa465190608b8bd56c808b612922e5e93f1394346b2421422123d49091d09d434810c922e4148e857a1a4a86c86313f14c4386c94720cbd46c2f42f44b96251c3d446c9517c8682995e2fc2528d88ba6651c830d695986024d0d1ca57a7e4ac1513e53d12323a3e436484a1a40495046c950a112a868e52bc2b85290e9090612a0399452548320a508ad12b2c4438fe24220ca30f51213e41225293f15a4e451a3a252364204b909c9627ca8a1293e490851d212a24a8e54241cc1f28b90e9d97e1862121fca109121c1fcb10bf10e4e89d946358908870f94ec5443e45e8811ca8487c972244808c60c1a425451d2d656482a7e10e5145793b4aca701cc6b4841cc4ac3552129c8708e8d64a89d9460af4a45c9452764ac530a2a3a4a490a0a2a28693e5d84ac2ea869392aa17a7a85ca7a9089ba02a38959094ec46c1424a8c11620965e83588f27c2fca510290a0a23e2b4344344b597a21a3449bab209f514813642546899208127c908af30446c68868a1a28a40890a6e8484fd3713e80a3a10d1824f866a5614e176588af0359823345c93e2aa64a4214e182508588ea4ecbe8909925e8668a318228e0c6518c92fc2e4970b129cd14a4eb)
(br 56
(br 117
(k 8 13 0x2044c8b10bf3242d42fcb114223c8709d93e18c649121cc3f891145236438961922424a4d123c3444752b24240cbf1ac4a44e88757c2e46317a60c9f09093eb586491e23a3b49497e4184084f9033249705e8949624dc5ca420bd27c5c84f8a397a2585c8c68689091d40c9d8364809294844a50954ca30519024a42bc6c86c90e5e89591b54c2945886c97a908ac890a0a2428e8c92124a98623a14a0d64f8a348451cac93b25428c6a8a513e1b2564bd4344742e41fd0d28a9093b59c10e4a84852927c27d594fcbb)
(k 9 16 0x11d1a248494894a2e54c1172fc86a9633c418418cf21a35a062960d92e51d12923a8984154b4cca312911d40c56d5323e9d8af88e99e95813e5c84789495e2d84a4f94eca32569182c42fd13192226679268d88689490d5ec254b3a421414cc94a2e2d6434909294fc14a24d5b0992e456c5e95e1f25188692e2d828abd8972469493711f54c212a2a2e9d89492121a1421da204a515a418294f92425f84a4908ed25a4090e12220cbd0630e6274a990d2541024390d13a35854c952bd2b1210b9474504679051da8688e9510ed424414a0a424a8528930bf27421ca10bf08521cad0a293a588528a29624b9f223a2da23e438b3a8a61cf90af43457c679472552b04292a2643384a95e11252886922242106a98488c6434514f923cbd46cc31290811465151d2b23549514a408e65049507f28c49ace05d2bc5149318c27a4aa7e908618bd8c628c3542bd7b48417a9c85ea5a4a5670af2525acaca7e868418870c32541fc9194623609521c254a330c54494a462788d82fa524984888710610e4a86193a212498c617e1454a49312921c2951d4fcf909312148ca09ca0f948c1aa31853102514498870e69090d0d64f87a8a3a3a172474504419aa4356b0bd51433c5788730c13aafa5228a5cc4e57d2da2aebd96b28e61c94a469582464a8e613e3184fac630c3d4848409863589304e8873e47288115911b4744e545212b38438af484830f928a14a24d2109d4a429449a3a5fa2e04094a236167425172564a90e0c6518354872362bcbd0f923a4a445d3912b2ce9693e13728ce54ecbb))
(br 49
(k 9 18 0x33d4b28e8e9371371729081fcc39721da8696f17b4eca9a4623a3593328c2ce1ac9ba9689851caf4ac08365c4fcb3a6615e4cd472c62c64849f90e1cd2b10f23c4b451cf928cc308e94e15e14ebba8e12a13a13a768c91022245c8274952b4488339324184347c9da2246788b93a4845c8244f92425891e0912c4254cf1921f27690e13a1f2192909624349730d1b04b5034247a83251b053a36394c10d52fd1d26648c2bc15a8d9a227c5f8e515340c8ba26498544438bd4257b0f94e44254515139429c7293e9196727e0609ea998e52724745c8a2a128b84f8d927c648b110e5788109493e4487a9461921ca354a293e5c8a28af13e4983544f8a34244384f97253a422ce15e4cd47043a4261c87abe22e2e5454ac1823245ea3a10e5c8931512422bc5892a2744749c8f90f9414910608254c917a57d2129cb383a8872bc394579262444f49d42412a608bd3d51b02b91b1727c8bd2424344b44a82049d2b45e92121c2366c89d21a57846caf20a272439221f2434909466184744051727c7c88111b03b51b2749488d95a7c88b93e4ac8705c9f2254a7056a12518a08439822c45789112927c5197a2125148d9ca9d97620a40427d290f55044a50d1212020609122bc428bb4845dd390bb4fd2904149f12a90a66ac82b4364bb5f45642652928d1d042a524cc6882149f4044cd0308da3a5e88e92a648959051291762b44ba3a4cc810af8b927c524bd19740c4ac949510b95050d0bb4ec146b7aa67682f42425da1a12920cb92a64f8948b925c474ad1212c420c4a88693e1065c95e12e2bc4e84b90d254c304c90621a4e97e0bd1922c41d4b948411290a7220659d2d21e1214dc2fd29474a351ceb)
(k 8 17 0x3e461d0d13e13945c909291172e412a2c4254a51cc2fc9319b2c62944f2c64354717c9305f0e62945e89605f24c8759c60da346c242528b92121cc5dc8748c3065ac1cd2323a42417a45d2312d7711758c484182908bd514875ec48c424298918e6259630731092e48727c5ac8e854473246528f54acbb0c114646d1309c92628c24c5187621228c0fa518bf47423c730d620c4b08e92124c5b0734ad031411022a65e85e93359c2ce54cbd0bb21e32459d1d2052111d2664a8a69830a3840a5251aa614e8e890ace12123ab397e6885f88e9a330eaf853aa62ed2b14705f8b14849992b12d031091470734a42be94896146a9a420bd474a29531812f694a720908e6c1a6636621e5d481894a7252d5f4ac9f054c295671cc4190313e9091f5aceb)))))
(br 168
(br 56
(br 129
(k 9 17 0x4cc95ad6186768b690950433484aca28ea28928b2a6ebb8959f212b21a35947474494a3aa648c8d857256ad891a9e2ce4ac4312b24a9f8918b3a364849f9260bf59c7f11b1ac494908a0a56454808618cd4442ce1fca5a564fd1d2ac12a2947297d0a54f5110bf1869188492351410288a2a0d607f59d2b2f253d1d0c34349969c2b28a9212a64fd2526e4248686196946c9988a8b1485411392664b4879f218621e5c93f2724344cc519154dc32472a4a21e90a2227e354aa8768d946c3b4b90c31aa344668af4351d07b0b691b062364048493722a2b2959210609da3a444d1521a404849215043645192d13a19a5885c99217255840895b0a254928e512b484bf44451c2aa88a6e28a4251b052ab2959f22ce23655822a959564f58b167186a286191b11b2b5550473540fe2c97214a2ad0d4755f080a66266478898beb46354a988f0d62f28db064ac11b2bc95aaaa383552d0f94ac91ab62123b444d012846144a861a02236848768a31928a9d29d82e4ab08a92554c494529722c8909aa5144948aa36126514558d608e46c11d2b0558c34ac6b08d8d6a285ca4622299b160b148c4e52524247848ca2a4a4e48a843c5ca223953d13951c4053b284242578a0972242a2939434cf)
(br 114
(k 6 12 0x4749c84755f22c5882599e15e2d88f8f69194625a9d84ecbe9372a651a664ac28a958b926e28c2743e45ca8a1729b8a2a3e17250a4613b2e4a2a66434bb0898d62844790d26c26e5689b9761324e8c1192434cb)
(br 124
(k 9 16 0xa9a961292fc7b2762a61a223e5ca6633cab129058d5b48cb928a156a9855a66418a9858a461474ecbf22c4989b0ad04a99a3244995e0cf18cb90cf12b3349c8679261da8e9568d89991117347428a99a522668f88e91f4ec25a214b909f5144ac9d48c2950d056a3a17e528588bf2e45142fd292462aa90a1228e7a84fd554ed1b2ec47c9d93721a1569091d13b58c2aa9da52064a768f93728a4e48890d242a989692956c1dc274124ad1452525891613a5ac2657b10e13a948f610e1169497626e9da4613954c7485ca5a4745653d1ea5b45925ac585589d11c4f44ccab0772e494a3e08e264749235140f5444ab28a2429b9292762528e8b9ada3585ad2d17e4a55509509556433ccd4352b17914728a4fc28ec5a66b389ca6e1635e49c93b26e19ab69d217e4b474a5625a5045050547c2bc4e43b93f294589210bf4ac1dcb495aaa84a87494a122669054351b30c23612d46c793d4ac93b23a246a288f9452424a447c2ec5faaa9d89b94548d0905fa362365591123e48c91056a365145d9290912ac850a51768685591b0fe1629990d334cb)
(br 104
(k 8 16 0x3faa62a6578732b2b391f10e2e63991d4ac2a64352b20c5188d886aa6a582cea09294ac8f9052724053302a6958e628d1f11e4cd3b2ac2829086b11b146126a988da3a0d682ace8982e48492128c9585191623e8ea4613e4fc2948491d5e44a49daaa0d65557b12147c4a4ac91d4ac12626689a8a5bc5594b12928e958948c920a316a3a36b38668a5434cb09911f11f4042d5151154354112122a4e4b111532451428e9294522ab388f21a24a64aa616247c999aa2a69d8479151215548f90d4a42ce8d8b5a7e52c8993b25643428d1f474eb)
(k 9 18 0x14b2524ec998234a11562b42349d13210e106ac8ab0ab32c3045ca263a49f0bb19630c7703197648c8989d9533ac4cc459561823245d85d8cd1532ac8b111156658b2c285581cd29222588c10730833d432d1327c4a42fcbb09f3648fa3a0a11cc41a2a40a5608092d564474504c12242d4991422c440447d1d324404d913b246748a39011928a865937186186a989b99e1d230cb691d0b5264ab1aa88a564249506c97206a926759450b11127a91d172608a999e2561ea35488a6624cbb14523a91824cb116a2e5130650a12accb06590a2946685288299a448508892d46787f1467a87513e43c43ca38b1494214bb25a474b911d08992b494b691d2aa8885aa52284829b209f224156ac92e23a2ec5892623a948d9172609021b20c320255888976508891230b69b23347528a28a8789f11b2ecb11291d6424919aa10527c2bc9311d0894144a48d2ac414a10eb3541121fcab1764081d4f519a58982458164a11b229430aac8669b24251109f222564b124611f176449095044251d1aa212294469d24aa422423027494503cab2156749720b94851d0c30c3444cd0c315e0a12ed290a090f3a42ec4fa4228c28caf33c2bc5199a1765a85d89b8f23a456ca319a5ca46246a58669211212ec4c8618a2895294669d220a6c86c96a0a53a425c40a42334559728d8234b912a4144c8365050d944436499109242528519726184a4b935428cb50b90d930ccd3ac1e49c9290a5142848b508e96a2ac9932d0d)))))
(br 70
(br 129
(k 8 17 0x19a344408ad1aa1212bc404bf3243544e89f3044cc4cc17d2b1065585fa3617e2b5450810492fc4dc5709d97e4449d554474a39332224849c867a4a5c8b21022b460840ace162328571252743057d16746c4746195629a1a255a5627ea59250c14f46485590215a8da3a2b29b82fcb114e27c1325f8b118255a22c58d62421114848d9594f44845551114746d371154e4534729394942c4608af1721ec6191b48c46d3b23c4ec5249ea122129c89593913b5651511529a908848ed4943245888106b11612a558588ee204c31593042bcd507693e5ca22508424cf0a3a425c876a2228a30cd91a20b9474474992465fa1a1f230c6690d0cd48484890a261474ad151154ec162a38c91f28d8608a688730c5c93b48ce9)
(br 124
(k 7 13 0x43422d292fc8e8649269f8b188e9569c9372468d866811e949364e51b54c48c9b8498ab4e54b27619a2ad3306696223e5c90d15915e204cf0832fc2aab1855a1a4d9234ac4a44cd1f14548c15a94aaa256358919451295553b1394341ea2e4550551228e86ca8a1452fc418932468481cd452469088293a20a42a365d8a28529451451568e8b214e14eaa99a1621626685f0e60e6438b391d2446b11b47c17e48945434cb)
(k 9 20 0x2964a49d8565114cc2ec6c888a022fc28e809110591ea94b0a1da3d414e6ca3a0f52c460a524082c9d21da19a888f511b47474a921422ec91879102196284cd0cd5542ac5d8d60b961460a2619aa48559d24fa5609b99a4743248e911111142558ac9d28a84dd113652b2124a85d95644cc31967a94519e9590f15f554554d51920a53345c8c147433d231450833d43351d0a1454648559829485d91d4143ac4d899a561728985c9560b94cc2e5232ec2accb0399d62664184153354c23c931962565d92308e9d6899824f85883a8831762951f0811ac2fc578b214a8490109f1066084ac41a523648489587a9265d89f10940432c618b2508959553a48b1472b21564254d16211b55455a3a2126a89b9850d4aa64f5751561427a91d1095545d83a52b2a68a8d544423a8d94b2a631a99a0a4aa420a528c95848d211d25c82b290a5628c8288a92a6185d8618ab4ac4a97e52c36412a578bb17e26e91a121b28e83b8bf2e51b12132c0892945c97e28c578ad96b2ec484d50bf32c24448482911284205291112645c98675a1a0a597e5193b0a34cc958a990d23a20c335332ac1214a48291d276252999568d86685f9450912ac94866a423051d11d1628985f88e9291ac5889c8b1554f512b13a2b2a2a0208e94a55a1a6585182725f9ea2e52904ea52868949321826a8c90ab15aa68669094ec29a90a0211f14e28cbf25214e658c90ab3051d12113a1e4b13acd105b18b15e54c9d91d0c6434ab0f62662ac8305fa463049d91624c4d8999231624e48e91127627684891933276648c12ec5348293b13324aa284cc8a99a2b25083fa723044c8a5444648164ab4742562651d434cb0810ad1ac304a109354c2fc9d09313726c8f44ce5)))
(br 77
(k 9 19 0x4a5a717e949455545c8bda6e284484e912968c47443c1dcbb564a2a1a050a1e4594754cc304392112e408cf0ce1d2a985f8e65584843e54559c5b4a2a1a3a5930aa81b286976b388694e3a4630f91552548689694510d4e567094b4e4555b30c23aa28b91aa2845150d0bf1cd6b16754d630275631424344349b94665866aa6a584186498608b43d531490b19923a49509554c59ca9a42958a988ea563b88e9291411534144191d11d30d212041561764a8c320a12a1ac509269089091654d3f0cd1215148e8829450b5474d911d0ea2046697212112114ea3a7e4dc24454d0f4e50943448412aa395b24c2aa32441a424e53f26e4ac4fda314928a1024e5672424ac33d0d54c5244356706ca9a5152d2824a4bc8948afa56aa89692927274886a6eb187482994517e0be4a8e951c3a55b0a28c62ce23c810ee218b784aa5a678a993f10249833ce917e33482a1a619f28d8a988e9112542c456d550d6408a109f12909f444b10552e422c630679723b84ad4105d2825884fa22474810812526488e9531554447492a908588c9172474e544c54c17627e4fb0613e898a309f14222a27cc919aa9827c879622ec448c62a64585d8ee146554899532552104a4cb24c1e4b90b954c54ccd0a3aa65f82655310f1eca3434284868868e620d2b3ac2224f88989ba824fc2ad2b06c90225449a3624aa997e2367c94d10d04c97e6ca3a10d60cafa8e15b15b4352b2262569c9372364944ad21096a823e48884092b4944453f28e162908d60d68e82c48b0ee1b24748128e2184089524cc30bf22a404444b13541d644c848af94724250440aaa24aa6a6e08e2542fc588908c635a362ce6a887aa62425c8a991b3a42229292b284c913d09e94e4b51d095a224dd590ab15960cafa2a24a4f55329a053ab2958324a74b54702e48111e88888a92222729620e925a4fd112121629093d0d9474f933503)
(br 117
(k 8 16 0x17612918c62d4727c4585f84594ea98588cd0ea1292246a87527c164b90d50ea5085c94a1762e47726654ca591327c5150f1762a69588a92932429d1d0a319a2fca52043543055314d4cc82882a6e4aa4217e2522fca31962b65d92b04097227c95aa686889889a22454a38588589922fd2123a08110e5f82fd5f18ca38a74ad0305f94a0a32fc528b9182a085c9aa141454b104349f1565289953428e4dc95953454a69093242ac5184c8812fc6084f95522a51cb10c124c2c4c94a44e4a59252522968f92b474d1)
(k 9 15 0x449393444e4f93d451d0923a0f51ac59c5658b17c2b2608e619ab58ac85647357c1cccd28eb988685a5336cd671cc1ccf50a721d530908e68ea5655813e3d83da1a17e72b1607caf654c4b56c484568bf23a45a462421aa162728b92527a890a9223ea28395090a107333c94a1a849210ee21ca4886909394b912121a8ea4625251c51533123252ad9f22ce2464a91d09cace4ccf91212464583d4a29f21ea3e48b1212554913926e5150d46c14a91848c7317246d1d266172b1831858c73266b59470d91f24a45c96348d450871567aa565d851923123414ab395331294ac48d1d12321ccd10d4e4409153344e48712b46d630874dc9592921a3e4918b1335591632664748d87ca46a28889331633e45151d16746c730f929629647c9126e1421f256a46246668734241268d851c908d146d6711b4dc2acbc955090ab22b2948ed0ab4440b249a8eb38345252424fa660d38c6b188728e959ea6584546499a1232744749595a15748c22d371562229999a1260809568ea564cc91855916488444ab1254248e91b294bf045888a4a514909150f92accd2c4474418284a35dc1d58b0a29594ac8d895a3a106a39562562fd630ab2421569289ea46439728189b858a462d63948dace09b93e43c729621ca518518659265a8a508b2fc5ca4213e3345f85b0d146d531592aa2024a4a14ac24c568b91462c44f8d119e2222fccd40d13)))))
(br 77
(br 182
(k 9 20 0x4dd1d14743490917072a9626e3e93f22a948b3a8a1371f4a2a422724a4a0911242869471f451d0d17521a6795925ac587d2ec19a86ab69e9ea9493f28a56ca3acee195330c1866691d14729686b461cc48417686886a8e1763e84e85d89d116b388733cc320c455930769150d91768692108b30e9495312d51cc3326aa8a292908aa2e6187f0c30c31f4cf0cf19a86822eb3962167222589862ce4e4bf27a5dac69587692b27e096856a524089699a7c8a38cf1b2a4876a720c3204e912942425223c84902102748a6a1a5c8948e2c08968b523a1d2a286a89495a8485f8b51d24c8679220772a67491725652c9e8e50e921cb905f9f220a488813654105d9b214a6781dcf92d42d5290cf0813643e5532525ca420e945c28a11e9c89ca5228a749861ccf911727e0f945d2924c1865d92b4844a4514f9242a9831893394b146c22a5894112d19e8884a9b24040c927c4a95e2aa3249c88a93e404b10589b2528498949025f84a96a9085a8cd2121d296888874a5a4249e9011b43a49512d20454c54d290cf4dc9ea428b88089089ba222bccf0c92f29e9ca8988e83983595b44c54c634ac3242c4bf0c915327c224a73344a85f95e2ac404a517611e5ca421622bc2c4cb16a11154ccd1722aa5da2e08160c489110bb1726c8a311124209f2e4d90912565faa6869d62420d622a22a8d84ea5a484b10b1254274a308da8e4ac8e9212e43e44090d2425285889124cc314e0ed22a4044051d30cad15e0809f2474528ed11d51cc32d42e4d510d11144c8a895a422427c91b10154c29c769152028e84e88a96240476a2e5f89088aa8e25a25aa3862d2b21e9ea226682e48aa2257cac8f92821aa5884553745c8091d0f90aaa2a8891d21a1b251cada824052b1531724352132503)
(br 189
(k 9 21 0xbb02528e9768a8cd1b223a5393921e3183a4bb2025ad4514728a0b95653908694522d210316a3a422b69cab2ba8ad8bb61c2ec68cd91622d25545f51c2ac6b1472744549090d2ed594fc5144453921e2228a8a39291562e5213d410e484bb06b4544554717533d1d08713921a5144351533c59c5148704090e8a976b198613922a5d87f1ccc9a5624a5195302bc630d64f95b1550cf4745155f2b25341e457a52908888618b1484ad8ee0fe5bcad9162565148111154c4f4948aa90106b4a53906d2422965353733c2023f8cf13711628aab8814a50915756d171210bf4046491d22272a262960e614e9089f090a1a31aa602b15b21a23b06418ada2e11717e3f86b44c1fd2b3ac4346a9010ac90913d1e5472ae54c4f54f15e909131532728b8a9890a8e4e54518311527a0d69c835a428b8b48baabea387c94e535370ed16222e8a8284ed1374455b0b12b626e4f9b219a4dc6189b992358a749469c34e4dd9b0cd2ac7f15908d57c2ea618cd2aca2a8e2423246a8ba986a68514870ee19d5b08e94718ca74ad03)
(br 117
(k 7 13 0xbf40c2e52110354ca3a064dc8995323631894831a069f843a560da8b8a4840d494b440ca49134ac334334b11962ec6d0d912d3342e529196868a686c85c9923f8cd10a2ed2127c15b4a5170d925286889a6e28251c8ea06364879724a4658bf1921928a8bb48454ca49034ac8106492b59c4b4d909eace45451cd90d69089094f2ce5249ea2240454c9589693a1626a884a36aa88a9211b28692a10e25a2fc4ad212c46a8899962b48b)
(k 9 21 0x5d85f85c8872ec630f50c64fc3d5210bb43c8e83e4749723b823a565214548792d2044dc9503ba6e4a48b045ab28684391558cc30631cc474948484b11f24e4c92523e43e4d916a17624d214744748697227e66b062422ce45c2d2948909b22453f60c9ba12252a285f89498f28251c319f20f95a46c9454fc28e2ed4522c504589372545143252908b0c62125148f51c9ba422b62ce5d840a5224c90a2e6188b8bf28eb182727491d58c908b199a13930c90b66252484a49ea95a3612113946c969264ad4b1461673d442455484a72272668f51294fc4e42c4a712633c7292151458d2b46c9b80c667a36a5aa62522aa26e9e92d424ad94b1411414b48aa5626e1d29592a25a2b24a52b282b388a85ca2ea98514678588f528a9491520432c8b0b1254236aa92b11e24cbf0952d44a45c93e9088088ea4219e889ca898444a38f92c451427d2510d4744849599a23a569b216208e93e5c9b224cb51151532265891b12d27486876972404c911d28e2743f9210870e51fd3d2ac1131324f96a5148484b5112124849e9726a8b1823833a360ac91e368970d90da338434c91dc40886c198b0671ac2aaa39212a6d58338c58d6958455411414b446cac9f21628b90110d22a565471591f25052b56c11d2d47711b0dc33926618588e90a28da55c6c8cd06d2d44588621a4748d90928a358aa860d37494908a2aa652c8e8aaa260b912c55a5622a8d8fe2121d4296b390d474932fd03))))
(br 70
(br 175
(k 9 18 0x204c314f0a2a4243ccb0e517b22c65a6e4ed1312913f30cab08493f2f44a4f91ca5d8898c326e26e90ad60a12aa30d3b09da526591758c30c898a29131969293722ead8498ad9862ad531452262a6928ab276a58a29491090c31454744dcc14053d13711d4fd150a2a3a11d45c474c32acada721561169b94b0c314f28a9ca8e14a2ac28c55af65ac2ac89a9618620d474f5211454ec0b14e488860922514ed13a2122b69da2a0b38d627247a76484cf4950313d21a1a222e27d3f1172f451c5553943413ea9a2694859d1d2069d845d0914543489886a3a25280a6e20626e8ba2a2f251c5e4609474e45d82b282a6e2a69ca022b21554dca3aea8a8445530bd186b5888a260b2285030d612a47a7a10244ca393f1534dd29484eb0f914751467d490728c352433c5246c8d6818d11493a4bc8bc9473e53b0bb18631630d4719e9084854718f2a630c8192133c5385152121a3ac294c31f26c8588c11ca2f51506d0cb3e4868c13b5390a99024fc186a29530c31964588ea7e4e51714524245c30d3f0c954c54d132f42acf903992658ca98aa9d6276898c934529055a0627e58c818e63324349f8e90cb524c308b5e4898899032f290a6e8d860a3a6acad97e1dc4b8cf0eb27c1568e9492ac409563f89713e39863276b98a7081956156668819d6458809960cd32d6313b0e61d629aa61d613d1fcaa8cf32c0feaa97e898658f523a3ac27c364b91113342ad1d28e33d0309f196b19132a64181f51d1554ec59c554a6a422aeac9632722c69dae63acbb0285393a41428689722a6c89c8d9097116948e92c41b28e9750ed2ea9284b8872724a5153044dc5589d252808948cf09751d2130d2b)
(br 128
(k 7 12 0x5595359cc588b89ca8a415331390a6a72a2a2614d4ac9e855a7288909064a0641445d11081ace958445333945649596f28a9ca2a09fa0a558899030a52ad1713f256a9a420c325632d171ca2727ca3e18218b40d152128e85a422ccca8a95895a9228a26654cc119290890a2e1213041d6499215149c9a222654d091213e529)
(k 9 17 0x23a2767c9150f91b22e53928a1b22562568b91b23e48c9ea923629c8d88cd27a514f90f927e4ac8a8bd4a4b10f923a8488e89591d364475391474748793926695915045a569fa520c32f4e909488eab25ea0a1534f42f53f4244546c8e927213d47491a1281851c9da727298229a32c818ac8564bb4cd0514b23640c898564b12fa162a68e91373245ca668b81ac74a7a4fc4f4a709ea7e294d91135e43ad150b3a7a5652b4741929b8419051ca9994527a4ad531791d213d33d6f06599e2c5372562ec5642e54d4cd23027d5944c2bc27cc127e3a4a6a6646ca9861860a66156a98c48bb2a6588a322619a2e49f2043042c51b226498848af28a3045c8b148c1d64ac999095543a89c8479828a99294a421b20e51b21b2b2a3a48d391ea4142469c9f21b24e50911d4844ac8492111709346c6592b24644d3911d4eccf0b120a59453482ab2515330f51721b27589c8aa1ea3689f856aa62268d923424434851090812127a9053343ac65895913474c10a99335547a92320a514498c94852934415348487a7a52c8e8a5a3e19a2522ed211ca4252312351c212918bb0bb48440c90a261462ac8ea9632c8aa6e0588a74dc618bb48c4dd4b0eb2ac242919724345f40d68ba6e2b68691540c365131232c6155485134a5391371864347595711f2ac2c49c8ed1b2434aaa061862ed0f05895347c47ca7176365211491492aca393908baaa9ba2a2ae2ce3d4305554e427d154a52b0951823244a43587d07d5342ad1f4ac4ac811211ea2425c89599aa484147913a58c609a214d4dc4e8b912b4f429a959563542ac75a2a818c58818cb60c29e559ea146828bb14a0ab3354d0a6a062ecaf13929a899ca19a196728af17e2e42bcba8659ca9c832ceb3242ac2c52b0ab1ac4e49313a618254c358c3323e89d11f58c7286b2ed174cd11)))
(k 8 17 0x1822525f84386691b10e1ea39890a3a9584392b52c404588e52360a14852b14159d1332c12b19a29d152365048b97eb98e660cad8c391b54c2429594928a4f4a395320c51ccb12b52cab09497b2ce89894aa64e4a39460ab13946c46cbf4245145648893d425250a397a2c5211370ab45c515390d908b404a3a421562fd1b29426e5591b0f65c8434830458ba956889473352b18b067acea583958b17255486a561da4551b0ed28ca3a3a29a444494365215042fca992b4f444451a6e89a0622e59c0c64556311b11d58c5c8e69590909356cbb1470b59730ab40d47484206a38a5a3a9e8a0aa62428b84e55328e22c8ba3614740c6ad5322646c8ba6e11354c26e89a425248b8ada3610627c9099351d2908689f12c29c8d93905322d530b917e2748310332e51ca98c6226658bb4aceb))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 0 238 (0x20000000000000000000000000120008c000000000000000000000000001, 0x28e0010000000000000000000000000000) :=
(br 140
(br 100
(k 7 16 0x14626c28cbf04198e274ad09d2362ce55d1329e146488950f6a084e93e9b89c8af13e4c49b2b20ad17e9b9311fc2fc86a468a88a913091a2a5f9260cd1463649b51c30c28c991822bc0fe9b8d52b43e8a901ad3744cac89b97e4ea0228a2e456ca19062b69b87b3dc46ccf12321a5f4454495235c448d1b12d24ab2856d23286ac84d90d47425a9b91b28a15124a9b94628a46c9b8d6116ad9434eca7)
(k 9 20 0x2acc1454a28a917233c1755c46798d1828a9472b4454e51010ea194564951013942b691a2a2764b49caca0b348c53c59d3b27e15a27c35a6e8a8899151822fd3915b26e28a9c9ee26ea38728a926e8085653728e9ea824c8654d91510951749d922204d92720d929e47a8ea28a387ba8a5653d10d25a3a8a39121433dc5f913106b282549d83a8fa1651d4af51ca70f74945148d89194e11e44ca393b53c514b333c226678a8a7a728ac81ecaca46ad891ad61662469b8538b35f428cc74ec2bc41a362822fa9b95615923cb386b09dace53a8e8a97a09b50c59ca189d8955145590d29c56449824d3f29eb386ca864ec3dd230bd0f7364812cc1ee3653f0a2a7e498812860d69d9232fd1d08b09d2365381f4a72aca184dcab26c21c30c9d15a2a24c8a397a1372424ed4714729c5f8b32ac390a7a8eb582ac56d373dc3dd4713b1474dc9d14736453ccf12c30c4fca793b2ac2f4122538cf2ac89afa18217a7b84f912122564a71b29b8678489b26388a8a719e8d827ca719e28c53cab09926c6089b98ea38ba0b345413e9b89b1567b89d1b21ee4740911acf72b46c97e24a6789885684f93a9b9250d928e9d98e2822b28a8d928e6090227e4e429d1b1174c453d13059a8aa192124d0504da2a2cc3a84e44dd4116b4ecac9234555b0ac9234dca18fe0ad8bf4ec4dd054543f9232742828a93f2864b49092614f17222c5591e20c15b4eca320a0f6898b5959126b39172cc55d3f33c48ca18b909d4dc4049b51cd5))
(br 84
(k 9 16 0x10509097a3044c89b99227a72890a0aa3851d1b4744bc46c24c2cce54bc969474f49193a072a1a918488e520a5389e88e95b4149096627a27a3d8478930934f45b13b2b64bcb32368999e1534c49f93b12d2964f4a982be9694655d3b44c9b886a5e08b4dc98a4627a8e882845aaa2768e9471929088992109e97254d171214ed433dc9191d166a789b97e23a2428693612114526c5fa6e228ac88e94a9e85293d21ab283252f1454b48d92144c4f423a5f94a32460aaa14727a3389e9064845c420c5397e4842b4cf192a286a05f2724d87b84da429b896ab609b4354f14320c28cb30c913e2cc2e49b15a899aa27222e22e60a6e22627a539431368d863a428281062451b23a18e6aa8213731c8e8b34844dc5050d2fc5092a76828a64a8e12a3243b4b89552944bc4bcb314f4ed4d484a08568a694528226c434ed4bc3253b0ad4dc4ed210c919e98a260ba19e0be6394a1324986394513a64863aca25e4dc2cc5f94a76a2e14328e53cc721a26c4593b08697e2ccab47501)
(br 77
(br 168
(k 8 14 0x54c4dca70a32748689293144c9293123a5699215e33448a3619227cd908aaf2404a19aa0a71ee408930ea25e3a9923e43244e8f6414af11321c529a203b1fc9095623a14a1aa8e9473dc2045288ea826c85552523a4f46aa2232425e9293a2724c45252f23a769720930932ac408a534424cd52cc50446c88a6e4e42b2444912723944dcc94940a54953f11b4f4a1a3a4c404b2044385392a6488992622a264688952444f4c594f4744dc89a029797e09110d1926ca7e1674c55b1312be898a991d55c262b38bf242494a493d4bc4bd0102f9010ce4e46b21a23c4455b13108e08e1729c8fe22a358890fd3711b51cc3)
(br 182
(k 8 15 0x8a856a0211d50d3d11d45c27a8e91b13d4553f0a39a21da2368897212244cd510d324808a14e44fc7c8ed153414a688da2227a22a4f4930ad1922fced2028b85594351d310c92025049ea420ad4f48083f87b956988c905597e1aa3aa1a51c51c46ced11d4f42625fa2a17e86ace21a1394443451d14d43490af63245ec64a02222404eb53c1da474932b2204404c911d51c515051aaa188a8808c4a2a498568fe28a504d90c309331c8d8d619276a269786684b511324142aa89c95507313a8899218e4f8aa89f4146aa2a224504455110b951c27cad111534d90ab28e7b8828f906b444ac9214f48d95a4c42b4d514227c538af0c72cc1e4b917e22a6486386395a0f25c8bf45c285213b537)
(k 9 17 0x28222e9e93923a51c51c4448e96514e59ca3a92167325250b38d12cc5fa7a2223a4a69452422fa565151ee1da3647b8558a0ae28a876a9a868578c740429c64a4aa7817c1ec618fe0bd5713d58c32559167534a994f14f2ce2ce53cad15e49a2697851d152aa25ea095329a1b2404455471dac18a988aaaa535172b62b65345c5830a6aae9792112120245547234172979ee27a56c6c8f7494122324d90ab0912fc64a2a2422fced202398769251f2414a74dc54c4c91d16320251c5951d4bc4bca0890886a8246c8e88da7aa387690127a344668c915a155324a754c7514729e3dc4f8768f72bc324d10489a256cb353425e47456cc9236494ad0c91da354af06392656cb30d92b6504bf5c43dc2bccd12f1da5f8d541424c28a7b971294a989eaca56464820cbf13d31c648a13b4294648b340419298850a021269e95956d1750c22a80921122394245153243ac909260c9454d11373dcaf0445151b20d6808359da9b89311b51cc703986b324a313721a5284dced0a11553b49299225a475471264f412a64863a2e44c50d1d4047b89788da6e494d913d15528e47515125364498f73444742953d28e4b4324409474542acf7334ad03584843f1fcad8c586ca3656d9711b51d3715b15a2952511713756c9291d24226eb3a7a2a666c9e8bda6e27aa5856a3656d1330c39445ca09ee3243dc3552151c4848892525e2868e9b210d46c5952f27a06b444c0a5a474ed2e4224394494911924e848848ab24443388307f3244955b3642748a9260911fc3391d3dc4bc3e52d14147488852a4222ced09d0c922d012fd5f)))
(br 70
(k 9 18 0x27223a22a91a1a1a24fc29d1b4f48988ea420f624c5588691514f23a9e87691519eb3876967404b30358ab2369e89ea9e3a42ad0d2fc1ecb283da2a0f662d3d11527a404eb0359268d8ed44d2f0ed0569da3954906b11b55475a2a22a4bc485231eea2815d710a11fc4bc750ed224538f74e4a689c8ed2b29e848c8ba2a4f49c86ca9aad856d23236a3a6e2260b5a7a3647b859a02a589608f0f72fc4b14e51d3b13d1b229c831011456344956508ead69e95b09346ca384853728a9d8d62ca1663dc90ad651c3dd3b13b29c29c599260f74955b16c4842cc8ea5e56ca38a71374ec929d6a183ac5b4bf06aace80a2a5249e8358a2a9e4f4b38b931654c2cd370689662fceb44c2bc5fa8620a1861dc5388897e9b89b96744c2fd430a3a6e8683b4ad1064e53d46c1373254520a14ea394917543428e3a90155453c9d88927c4053d106908558a2a5e106316236b397e53c2d641972172598a79569e8a18d2a7e86a3a17e17e8689f93b53c15a51868966192758c307694522c554eb21a2ccbd8b8ab61164551b2fd3748d3727e53cc4965091142888888a1324ac95327a5348291d11513a39462cc94bc59c23d4f16644ccf17b0c5a0a55855a5e50c4bd4b13748c534b895956cf74955106c98628e27a484a390114556c2ad1124a2228a91b4dc8f09ba2e4ec8d82f6618f628c4f53b15146c75a5e27a46c3dc8b4944849b861a4a47a2612544c830eb0eb20c8982b4c70832f427cb91ad430a3080a8a4346b145484458a5a4a2429b82b292a6e51461a7608aa4a30d3756c0ac94545d8b4dc14a74a5e4743dd2521a5582ac80a3a25e8990d1214dc4bc9ba2a7582b4d910d2ac44c9310d2751b2fd5f)
(br 63
(k 9 16 0x46c9e84786693d58c398c713e0911cc4548dac624a5197ea09471ac5fa2a4949e92108f3b456c0d68b9564550130c5d4909393ad3709b8394ab4f42ad151da59c454eb0ab404bf4bc55c8312f137044a6e8d9861165f830d0113e90897a4a898758568d60929062e4eb0bd132358978979d68994613e3b444ceb11e46cc704a89d11d19218c4395a6c88e921146768f72fc11d2fc6a95a344648a318e49a8614720c51c415533aca70bf2a657c21c55cbf48ca385f8a29d646d2f0929561563b475972146454264398ab0eb2b48f30c4f82acb91d653853845986648768258b229c3589f0ab1cc7597a11617c4bcbb956091454ac92358c2368a8205152ac808569da29422486923274c30a713a156528a31cc3b4828d5a827597e9b85185191b29425e5f95a12f504768bd2e42fc5c9a2132668568b927c4bccf13124246c46ca9a5e55c2be8d94b2f69b9868983589792113225e9291d2fc4b85191e0d62ce2fceb20c52c9323626e4f8418415533aca750d51)
(k 8 15 0x14e485590bf32454ced28e082926538499b21690832449095e76824ced28e63a360931ac4048f0648ed28c9e97e3dc28c8d94ea582452f23a2b240432e2f55f3b4648d613aa39d617215e1563b4b90ad3240ad8ee518ab3644e8ed30d3708e9052766882e4d913a558990489b227a274ed15a23a80986172274d5092a464f49881ad674bc53d3b33cb3024d2f2ac991224c49789d5144f54b1214ec495230d915a2949889d46c1ee928ada766a8ac9410d91ee9187b8519b26484092122a365050d9444246459da9b97e2224849c8aca7649433d3112150427419ea28f624c5146b0811ca5c8eb0eb0932758b03594607b60cb34dc3ad530d90932451b4bd130a32b621a498a297e31c930a523c2cc9f0e62b6518b62d654cbb94720c14621c4f9722cc434931012ca2d6ad94731c21c4997e3586389315e8d84c4d90bf3dc808518d63b4a3a762be09e9da23a80abe3595b15b4ec3650510d51ceb50c71))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 0 238 (0x20000000000000000000000000000040c000000000000000000000000001, 0x4f2090000000000000000000000000000) :=
(br 129
(br 103
(br 128
(k 9 18 0x48426a10a10a7aa4221c4d46d1655904f95e30c484f515916a528f21a69694505792d1866987111a514628d225a51423cf50fe1ea2bc8d1512944bc9687131509169015e718b22ac6aaa21b49aab21a49891723ed28be96a3141554d0696343144a89e8f52d45910f23e9a83156527a36a721594d489a8a30a272629ad42491056a1207f30c2d4ab13e2bc528a157c46c10624d1d0ea12620ca52d44f88d94e22c27c539962bd4309518629c9685794210e28e4a91714e5a9a644863835463a6a634515392443684354518a428af8a2a7a524514254d317112a43434d4950d1d089a8a23e57a6a12f3d539113314b50c50912cc8689591d27c314a493d28a638698da84812a6398a2149a86d0af1ea294b54b49904682295a8482868e93b26a4383fa12315210a190d484af04ca3a18a57a5a2122bcab3241f49588694e1568389696629e4ec10a248255072ac53c9c88538c53c97a1a1074ecc55a42763490d23a021c4ba9e3492a3151b1569095e12a2145051d26a4887192111e2cc4b51d2944f407d6054b1ac908a50c721d450930af23643857a1a15c29e4ace306b1c68d92e10e4789d88f2368391744c2963491307d059a8a9d859a26228628b312f1f44b0979133146392117c434af0992264883c94a12d314478ab28c29487424a9)
(br 108
(k 9 17 0x15a1468984f9963d428c6590730c1966182c8952447a88f2ac20e4588391e11e898ab2e40934745cd772b227c979ee12524457033a3ab396612546c58c618b34ac30d6704741c1ac3dcb344c096a594729e21224431cf514a0f25ca5617217235a262c6459061561567a87a96623a44cb510d24a6199624a479594c4b9966928f511b4f443d670b31ac48c8304b1ac9721e2be48d57051a5e7b84195f246a79474ac51c8f14114159c9293d11d3dc988294971722ce598c34ad1304f97283aa23f86186190d32c41c1ad671422426588f2b414a5589098606b2b51d0c3435511091ea538a29491512928e83dc97a8a86855a2a4e4b909104895a848a112f23a5393b0ad0ad31cf52261466181068fa422844094a21a1c440972b691a0cb3d44583598e2f429e198930415acb317322e4bca994123652c2cc5aa3a9888b89799689823a3593e0d6638cb12622c24a4887b8b0a2e8996622a0b34ed132f4710a30c70f52d48e8d613a31d4b23614a21ccb15311b51ca713122c630474c72c254c4791b2b48d09892f2a62a6a093b49420d150a490614a45a3a10647497a1a5ca862c22c6928638a290e0e224cb31451cc2b4c9048aa24c8b547446c23a439ee0732d497097244244b322e89858d2b041aea2b4988f21164c450a7a13e5983f83a86513a53c914bc4948f90e12e21c3da262acb909895650c1024e84ea8a2844c96654c58c4e84e92a1e4c71450ad1e49785690e27425d131565c9ea050a3e13a6588fa1aac8aca262b25989330d350a307b93b22c3d8ab2e4256a2a4213b2949109d4d41eea087ba4228d1308501ecb33dc244348d620e439135045c4712428e85c91d434a9)
(br 132
(k 9 19 0x15e1450552246b0c747c4795a1e459840949274204b902b4f55c423ea092f2049112f115524ac93d12b484a112f141292284a3a561069e88d12f0c31461ea2ce8ab16434524a14ac6b11e29618b156294b18fe43450a5612b1fd2309346c96a0e2962821729794d28a358cb12b4849693b09346d1357c5242bc990f7145524b919214640825ca293e21a28a434b922c5197109d2047104348d2e4550a30c9234408c60621ea5e57111b0a51aa5152b6149e93117a488b38f252c2e50706b1c6438919ee95850a7a256a38a5a6220e8d85c89597a29459cb30b353d2f11b23c65c50425d2f1663dd2b26241d131fc51c614aca563240f2508d5205215444e45c54529a4b423d3d0389661c62368391e1722cc5f112a082fa420e22265093d035a5641c8f9392265c88991e2725983e88f17432447a420e26449e9212941261fc6b10223c5995a2285c85c9c644c8689d8b922647895895a42599aa54828e57a422264f8248a709f30c4344349f2bc28c34a56508868a11c43e81c4a11e448427ca129422c20c5097a29c184184a32cc2944e4bd1e44ac9f26422251d2b15144c4453d0af1444f427d1326425c3fa5e11612e4c87315e1fc369ee1423c97211a07127cb90a2ac24c49094214229c9907328cc914511d25e0795b5391645c5130a2ac24446d097a2226444d992729e863a622da2c28388da7a12b564a8a2231a9889587ba72a28256b0a8a4e49e9325e92225e52447d3912325e28d6127a18d5851d12b23e4f44f4a31912e28991d2445852d11327a32495a425498a08b12f1161169094a0f23684aca106b58411e89922484a93145585489e9471b44184f8a7106908509211064e448a3e1228995e15e2a4ad03588990210295a8a54c09747c4ad131ac4988746c20c4bd1327247d0d08d89895a4b8908a7a7aa38a790e3dc8f2f45049794f11f27a4ed1712313220445889923244549ee09e1aca72ccd3)
(br 100
(k 8 15 0x908e6518a1097042a824395a1422424a94524a548979174c42a42f4388a10813141c65eaa214e4a8ab26a989220a11212a421cad44c558504874ac2a5070c529d3b097913494968a91f42148d87924222610e8d8e6242638ab18a0d644c4395207d1672563592523e26a98956314911311311394d454951244a747425c25c7b11612689a425448e91511d4e42853111524a48a3612529e909352824c48aa1a13145428d0d115115505350630da9693a2824849290d2a453c4d4358a141c9091f1125595e09f4942444e52528a41844ca29064e82753110e262a8850c9aa624187b8a890ea484f88327615144c7b505150245513dcab0236a193a318c51569684c5591594b41228e892a8a4c41b52d52c4b4f722cb9)
(k 9 17 0x1848745427c4796a13e23c22c872a41569292d22a7b88b8a2564871174f45651525e1252cc838833dc1b4a18bd3d42d421ca90a96b51d043ac23d43d445b221eaa5a6a48813e5a8d60a1a6a3592216a15a4888f0912342b44695e2948704391d52c9785288b4b48695220e29e478494a92cc2a56d10d50c244833dd4107f12b1414948e8f512f4d49125a4355115107f2f49686d0af14e5444fa6a116868a91e424425c1ed1744c4e412e38a2a2869688a95a3c8488244aca2a9a93925a09f2cc5388f11626a57a8614225c4888f1025a851d5109f102a18fe10d4e49298a358488a18a1a56868a187f204244c53dd3107907915a1ee4ea622626288d1520fa1b43483f93223561102284455415241d43c8d514a1b43a9ea29a898a50354f534c528f208927caf11ac4827c890e42947a8368b08ad5e4c3204234568610f23484483f8f2034a9e1e4af2761aa7a8c351c1840d2698811e4ad1130e33d50f5a457c4d54f22e4bc1ea7191f21a4c42d43547929447cc351c0f2619132be186348870ab1161e4a525a95847cc31c687ab2069986ac8618d25b4a293b0699861a5310c321d49061c5690e59c7b91744c44c59a3a09310ea78498348d6568b388696629d1d13e2acaf0388b311e528ad0d323689a8a54a420914742f51304e8f2122ac98622a244454bd102434b90258530d65c8b31421392e49111e29441d130bd16606b244438528f244c4e90d2e42e42e49114a50aa23f853c839132e42942269993a2445185c9562bc22a244b92f42e48114ea88c617205e85e93e5c969102a89220d225e44cb94b425e4c40d28d8d51c64a94f20e488a30951b5390b291d12f4f4910914e496932186525213141329e90d09d94a30d2b0b38972648b87944c24481262242262578b192b44c5449112b30ca134d11)))))
(br 97
(br 131
(br 119
(k 8 14 0x15e25a4e89690a10e47a264f89b1152b5412a2608b48559924549114207aa8211e8a982474b11131925c85a845aa22466084388694622c608955041566096215930458a7622a4ec59c9e972434911250c7474869929c84891502c93a455591155a4454b50b12569c8aca5a0d622c4dcaf13e1aa4389c9561564d98224627a2b29ba8e27a958aca2a0da22a488b5474b94440ab4d4a993712b51c9c93345458d230aca222ee9191327622664a5a28e58caca1a74866c2fd3b13b57c2453f1568e90d11d45451c564748a12ac4382ad4711c56cbf2769589d827d1111151d2d4dc2fc5155f44d09)
(br 98
(k 7 11 0x25a809592d2514889222fc4a8369352c426c7912b23e46d014e42e44e47910aa889c89c8f2214c915111b4e49e94526a2c223c48cafa362b29b84da8a969d20da4ec24446d3b0e91225783a9424a83a93e2728689e89192244457d2d2f509)
(k 9 18 0x4043245c8d947414ad2a2214548c36451a3a2749682ca2222246c2951d0a348d092044ac998294a2a5674875306868918b0a762aa475392264dc9988485593b4442451d4ac2451b0a313a968a0855a224750d25456c21a9c96328a4dc4ad1510d46c87a8e28e99899aee1332024444753921e4dc21c55a56a394d1155dd7b11d11d28e17e558a390e4086ca9a21e4589f13326e46d7713329a8689992b2364342ace9255510aaa8e4942aa8a96d4cc4cd4d15146d5311b095256a6846d4104392a2052b44c2fd3713912d4dc29221a4ac191d0a090d2121b24f4a4a3a56480a5643c4dd131ac5145c8811454b43d52b26e1621b24a87a9028d8a0a1a0b91aa8e91b21a608bda1ea389357c9b139089a229992b0a48a4a8e438810a38e916423aa3a925584e43651b1642e46493949447549266c1847888915155474899023a53b11520212e6493916222246cd925451c8489285ca3a4cd830951d4a2a1aa884251b11b0a2a129191322a2829283a48b4ed5b13f47412e318588959d24f46708d9364388d86713e1d2438a621248c8091523d4712b2acb090d474a291322a23a9c864a4a0c9494a290122a4753b26e21a1463a51510e23d471ac48c9d91b24d5f0d913b2aa50511155454a2831a121394045148110948c1651166448c9c93321251455474a2a111182aaa562028fa9223e3246c9151623a44e48488715645458a224a857c3a9462ac2ac3a97e15674a1ab691a0d210e5c8588438a30b11464344891627c46972255391390234b94e4b1524508608951462b2305611595444345089cab2ba8bc8a9a922548f8a12c42be9683ca72454bf0518b90ab255592be5d447c4a96225a2f28a97ea091332409d44c8eaa2113274508ab26e9691f0712d42c54511f4e50111304589312a2852d1b4404b51822445650d0bf15e0fc4f8a290e256514ac9562b25144acac9455449d94718d153a535)))
(br 99
(k 9 18 0x75880a423a55f1fc9d87b0ad09095a5648d13e0fe2ac4744dd4129a1d24841f48d2ce558b395511a43abe0ab51c3a8954343f89ca4a4555f27643c17c874d44243c89d25a5184049f17f0acabe204a311c28d472ce1fc59c871873025ec65d632fe59c59c3044d55cab08714687a16958d613a2b4294ab10909d1ac9090e1461d610e8087f2b4254bd04d2ac192558fa10e1acb94d421c8f0a3a1e21e52c9e887a5609a558d614b2ac4048712323c8495a1464f4528b912112342452d452b421c565632ce246a3a562fa168f89c89115f524848b91d215620246d5f10227a6c8359723f89c9490971266c89506912a8083049115a7481acc10ea2748d15f2e5352cc23ab395b28e07551c51d674ac4bc51d2b1314544cd254dc2129592f13925e4dd1b0a3884a9a8d9330a6a56324a2a4224296ace2724dd15090a0227258d0d0f545446c908a390d4ac14a9ba5e242a693d4247504b46b59c59c7f0ea2cd1d0a0a6e0fe978a0a364cc4ad1d4955f12f13306b4ac49abe51c5353743c2669795f10f13d4bd6711524229a2ac90a229b8a386a8fe1f48089346c424505211214349881d54d4cc8aab61560f25545049cb2e5fc9b8ea21c242aface17c57d0f11121a18298897a2aa3a56b6825c55a56156256b38958b39569084ba7a2ce2da8e52c11d2f0868bf95508e3a89995959ca4a562b62563aa021b2256a09212ce92abe266524afa1e859360954e48a82741d5152aa4884891d2942243395a8480f29c90d1314bc9b10e25a4e4a305a90e4ec489394444bc4d89592f15f4b4a326e0ce9ea125c8958ad0a528d210ad0a58d618c3389e8f64885590e0be1224ac5645f0fa358ad06b2be338559120d64393609b4f49091e2aa2924d4a590e23c9d304494968872422b426c8d10925a4a8a292d2124e83a89893a4d45697224cc908711e136598289150ce5684d86091524458c952124b45695624c2b4a33a4ef)
(br 75
(br 95
(k 8 13 0x1623a45cabe505670ce8592f2f44dc59a76058a16338b3abe4dc6310e1624bc59d3b2ae0b116a6c8204b94255f0b50672e48747418c13a6c84497a14a2d4869d295842c8e8c62f4b910e2c84e89893f2d47511509b12b42c5653509d444d928a08e9b25885e97226e8aaa22a23652143c9791f21c2aa8aa764c42169d88726a9290d13b4244ec4a89b0c6262589374844fc9d89d95e21c42c9d5c44c4a883195e3a88483ea4226e8a8e90810c52c438a4a22a42490a262422744a8519092050d57cc908494a11a4244a89d3242741c4792c418c858490b22be21ce92d501)
(br 101
(k 8 15 0x90a6e4041e49d0b312a8d83a4c50fa0fa3f86707f03d9226289d0fc2945184892a4d84ac7d0ce40428c9f42d4d08d95e28c404b528a4385349118210d564a109ba1aaca6a146929152122564cd3123a6c84e8c150428cc90c106d46c2750d16a808ea2a20f55449593d51c3f8324448e951c9b03e8c151c38a6a25651c2da99a3a4d44d53755c1c42545b4e92344f4255475453f086a6646c4cd210449922747f10d2429a8518e94955f04ad4727e4084acc91b49e8479672540ce998b38608fa9590157d0b1351120895a50b47cab05650957c51cc526a284608284314915451104ac9089f3a4888fa2244ad0942cbd)
(k 9 18 0x15c7591b1210feaf93b11b17516946d0129a1d28690f2220b146d15262242b9a8e2be22255a6618a2360eb23d3d296d188786290b6a417c1db2ec5844847a7a0ea2ac8d02f9566989ea6ab989a8504d326a80834c891d48e9ea14d2363ac8f07e21c5347c5cc4ec1123a89d87b2447490134c4848098a2353756c24c4599710f1011011ec3391b23d3d08b08791e9eae610123c4a88958411e26a60a02164338808ea2444f91d19422c11d3b0b67a855d3b11f2b64ec23462aae3d84991f2761eca9a3629a2605765c42cb88859562e228255a6a0d942c90a9a25e69899a264ec5f4ac3045a8242998c62be3887f1025885585891518c8488096a0c6aa86c94a4a8a68a4abe48418c8112a1d47909b95f0fc254750752044f49290ead83a46308a21c8e8a88c62ad4710e55c87a920c610918c3a5155c55f25e2362ad2105050b0a351c6325e0c62ea1a04346357cd52b61fc10e6aa8e10e3e90215f404146af9920d518c5a9221d457c42d6713151c3e9561624392a9582825255f42c55819d1551c3f84a8791312c53710b21c19d5b1212123a8da0c62661f8a095b063167505330fe24243440a9aaf85a8ea2021fcc190e08692a9986d1010fa3fa5e8993622a09f3651123647c9091d04fa5647462a124044eca109da1e28a808b9115244244808d212a194389b2588b58a68752d63f858a6624c2c51f27e9782c469202284292468713044343f89787128aa89b226c5d02d82d90a22c3aa7a0ae9588d0fe07e1d49b44c4ac49827d5f1594ac3f033a565e8afa021224ac26c67137404ab3a4b3)))
(br 67
(br 179
(k 8 16 0x2764fd1d1268e93b2fc9092f07f07f2fd2509d1aa2e455a160a15143bcb908797e14943d2f2744442551d147484ab1ac1aa90ab646c4fc0ab235472a253485a361254fc254ab10b2051d10b28a2341fc9d28e9799628e17e15aa3a4217e92892a7e2168d91e23a43c5248490b2720ce8892114543d2f2b623a43c7a93925ea383d45d53d56c97a364d8af8a08b5a8a62c65a5e282ab95b15b25e8d8978d325a9f856cef0ef1ac57cad1269da261022124e95f085902b08849aa1923a4ab15f1d22a242d110bf424b915f13642c1acd315f2fd5b161090936ad8908fe17548547216a68a28359392ac514bf1a62165aa7e958534ef2164ac1923689d080a16ba96d080a164bd49514524778b4aea1de42c5052562c216a4856a3aa29720c93bc3bd3924242c8490135442c42cab46c28c2c54513a2166a858cef2ac52d1b1fd1f)
(br 187
(k 8 11 0x42c17d2520246c1fc5f88a8aaa46484f505705732c43c6b4944bd015cc21245832d4513f2ac2fcd52369a85692525a2c65f884a7e85a3e18b4bc8d9362b247d212222ad1f5ccd517927e5ad4513f24a0d6afb161395f45c94523eaa8aa935242b689d8a1125212aa8e958443c3252327228e26c9f0c94ec9f848d152422429792503b1365095a15a8fa9277842d552029d8b1a3e5f82921d91f48cef0a2a4614948d0b32c47d1b2ae07647c8591b14b246cb8d351c51c778bf26d5b)
(k 9 18 0x1212121124243c9365542ace904252b584a293d32c62d8313f25633632d0b2262f95b09d27a2828990b26a15f5145ca5e3588d15f1563f855a224d452417cab42d2b065a164d53f16b216ad84e96148d9712f092a7e23aa882ba46b9856a2621e4d8aa8e94d44752b12632a1c44689b56cbf15f15b4fc56d23136478458224468ad1214f54511d28a5c8959aa8584e8b9880aea4fd454d51f05c8ab1ac9185315b18227a2b6808959ea4741822727aab68d90f26c4713d2364783584d59756d73055ae652cb592317c454908b0a4609d584a28ab17c4d45144ea16ad89588113a238ad95f16911d1b09b2e647996302216a08274569015d44d51d51452446847a166a85597515e8da3e109142444514e91592b6ce8555095b4235614ac0959353a55f584584d32461d2b990f121256558909092464b48e90f6643d49c9095f5491790b9554968909aa9e84e4b9139304748aca1228a90a3e77a8e2462569f89faae27a1561092749b0ab42c4849c9093bd2b09d2166595b5f44451312d23c2c64fcef2168f8a38b5256778d612f5249b0a3a56b983bc6b21626d550ef25a9e88f13f2762169583592b4bcbf12f27e4ec95a262462be8992b56c1ea2d4ef21616b3bc85b168f857d130ef474ac93d1ea13a5fa6a5c827e1d25fae6a4823ccb4f44f55b10f4042123ac9fabe1d24249fa1617ead875a8e9582d6408d626c9595b2ae52c4bd3f11e89842d2b12d56c87874a4652c28e524b90bf4ac4e9134bc9f9deb0843c9f94b2167788aab628e2f82fd2f26c22242c84aaa2852b1830778761614d44756c60c5f1262824da26276478648b926a2fc23877a1e1de50884a1611e25417c6d17e46a3e6a81d846a5657cad89aa262b652c42d5f11f234cb0a694156c9588092b51c9b46d87)))
(br 155
(br 43
(k 9 15 0x8991b0cba364944f52112507f46d69172a0889941242ac8454ab1962a255d2b12b46c564a288ab2aad8a2af69a8a69131415653307f15b22c7b56cd315b57c4f48798a4781fc9d1569a81ed5b3bc11e21e5faa257d330d31de4d51f11f44d5309f04489165c52a720be32c5f8fe2368088d83f97eaa89f9611250cb585970ca1967a85787f2fc3242fd7120255a6a17e08b27c5f97a8887487aab20fe56d4b1555854d5dc2848884793d2c44f8488c92541fd5f11e5289504a9162cd4d14229a4f9d214a11e3255f13e908274528fe23cbf047a422fc5c93d1d407d0ce74a721ea9e83fa5632419c9f12b2544ac47a422560e66497e55a461224448a859a5648480a7619752c0d61e4ba961236508558d69084f55b3a4d30bdae612c458531fc8f08b4d410f23d3d2c2628298c50e91943148927a2be7a8989611ea9a99613d22c5887f0628d64f89a8be958558bd93b0cc27abdb7609f5dc6b0b4a42444b08b112d3a44b53d090b26acab62f62ac4848b4ac5dc5cd8d2ea5f4cd8bbb2e11165d5b1315ed4b3bd47)
(br 51
(k 9 18 0x25a5789da2a0da0da4d88f3043bc9d08f136a285249b26a2ac4789793e6c89286c9152be9a84d95f10952d2f2262ee888a09351410cb2769aa2a21e13a489154444d49da2629626c43c7911522243ca2aaa44c5253b4bd831ac3168d8a8a463a55f26a59cba9712225644ac4349b4bd631355fc4443a5235dc52444577336a584f8495631352829592f2260d90a691b2626a32c4d84589b44c97a36af97b0979361667485582ad235d49785596357c888bd2fc445595dc13e244bd156a5b2e10d50411b2446cac68883ca1244c17ea0a2a13652c849132369786c85e89d1228aa6ac18fe0afa6a23c4da3629a868bba2a29aac89e90921a4ac2fd1513ea0884a7627626c5dc508a51b2b884593b15e23cbb97a2c24fa2213d1de13a5f9162cc1b4af91e27d2356c44cbb90d14b44457d9b2ca0bd44559089a22c188691310d57d4d1111492ee4f488aea2b657ce948d3312b0a2a362c691a7a27a3584ac849394449683ca36a584452305088f5d498a2a4b4878a09112023d51b2c426c26d4d0869363a83597a2bd2f08691122a4f856c6b2361963182c86b4ec8f01fcad0ca478a51594acab3a547)
(br 27
(k 9 17 0x22632c56c56cb315647c658e62763585597e12a3d8318951024cc2d86c90a28e4cc5c8811e42ac31871042a663a8a6ab64f85a92f2fc10a4fabe4d80d6488891423d89511a27caf15310f20212a489710952423a85646b1644b4182adab25ea8e136090ab2ad8d611a758ab57c64c3bc359510ef5254714734c43cc54ec4f91e17a2b2b894d1351de9c9712b24049a9451714545514922a3c8bd58c28eb88bd0f2484c509b2b2202958918f244c90abe09b57c23c4d89f1aa2e4790d92ac5045885689b15627cc90b94442944a8ad3a43550115f09b4ac6483aa6a27cd9155750899230c444c9117218a1a0d914a18a2215f2544fa420f42cc4a89f1248a8610899222225890104891a254e924212a2acc90b111e26c598a53644046c93e2a8488a48aa1922fce90bd3648504bcbf2b45284094d26c3549f1e55110115644c4048f0ab66c26cd506a9015049a94d13d48cb346c1364f8748911365684d9621d2404ab34c7f)
(k 8 16 0x9505690110c9b0f606326d9723e12a142458319562d42545a8a11e43bc4d8f6a384d8c1a8209a918c1860d552c6274b30751e52f12b44c13a6583a88a9221b24e87495a598568348b90fc5888126c48474956af8588ab0ab2045549517a15a15a3a8bd15645a8e3f89c8a69222b6568cd88986aa2a0fe9090160c5345689b56c4544e5214cd5f314909a322a1369893329a6ec57c7783d8da3155b1152b65348788a8f6bd89e86c8ea65a8e0f212274850a7a2c43bc3a4d32b52303987b202ad8a4856aea57c62a8e9d91e0e90f27789685cab21f4a0877a9a32e9789091521ea388992b3146b03f05b1d41223287d12d2045c8d62ac9b159242424898e91132e43645c8fa2be51d011fc4781e4909364ac10ccb09b23ccb91304e83e22c4bcb90b951c6b18c262a59590afa8e908afa2648d3327c15a1e4911560f25087313a0d61cc5892a1222024a8ea12a274488fa0e6116779121562c4318c523caf))))
(br 51
(k 9 19 0x434ef1962e83543693613113e7797246c46ccb1e44f4a48be8ab123515312c4224578ad0ef1fc5588d90d26ce913105e96127c27ca11620a22e43a9362bcef15611d13152d7f25a444cb1ac48c7783bd3d1963c8a49312c456c7790d25a1968d8ada467491e2960b92745345e982358a29961451ac11caf96245827c471fc1722c55f28a36418c5888e4d826d45116698588194bd1724fa461620d6bf9750be0d69e85c8d926c1ac4887f06326ce92ad2b0a10449825c8910ca172558889aa21e11eafa720b157c9c8ab1228d82acafa5a4e8404aaa264ac5f89d9832cc4f4a14243a44ac2acd92d25851d12d25e2161fd2b42427e5595517e535110d90ab4445056919228274a4a1472ac9d90928a5353120442ca384cd1317e4f5831412022029e93911b0fe23d0957c2bcaf8c55341268e89591d25a848ab08e9b23a52509f95688855a622124954d2059915651480a3a13f42ca2a6223a9295b0ef21e49443d114cc89806b4fc8b42d2b18f4ec24a87aee28a5049c896a1249442492a16145364809094755f095abe42c4da36096a369588d8ab44487a8eb88a595f22251c17e558ef16624c4da3a16615f26cbf4bc274474ab4b44749794d43d4904789590224a55a221b2a2888a121d2444989090b34ac2ccd946c4442e52543cbd03a52b26c14a4d9961d27788e88ea662be9597e09d0b926cbf17a1ec5089315e978528a09365342e52f1422bd1343567)
(br 43
(k 9 19 0x2c2599550a32fca986aa3e23ea28459d213e0e65f93509f57c2cc9e8a303593e24651a464749293d19613a5f956a887b65c2e68992323c444585710bf4ed5b05e97e2768995f24c24d1f1c41cc0be2397f32e15f4ac87895956c58d656c62d1f091a3e43c8f42c27c47c9c8cb22447c9892323c4e447d0f4f456c65ac217f1ac23a560f22a65a9452a24244297e6285c8224c92565589da1e1ec4e4b31310ab47c5cd3323c43c9319714928a85892a962422e5331331aa42cc113324c4ad0927c24c2146b1565f9de26a4448085350127a48c5652b4844ac8fa8a0f22cc3aa3a0f257c4ea26246242958959132166c9160cb4847782ad732aa11c4755f4ac16d1311343c162958cb48c2ac48d2b2fd510918bf4ac4ad1311e256658ef12342c3545c94514548c2ad5347d091fc2044d49d1461464888505193e0be5c91634c09d2ac5082ac8b42c4f4c50951021ec7517c5e8448e912d42c564c512d2b29e8559ea47a3e25615628cd91d230422c578a31562748a85193d48c95ac226247885885a1a2745cc32845a560fe7aaa21333d48f1393157d11d11e8d83f83191e2f44fa8a6582385086084a8da2d4ab08b2742747f17c2d42ac9d1ac2b24893d25a4845843053d1d427a3a9ea1423045651143c8f08f0ca29222cf50e958448c48d61086a96448f612a25a47a7a2c22b25590d0fa3595e05c8f22545e895956ac8988aca56a58959d2296254d512b0b922c358f51f49f3bd47)
(k 8 14 0x11507546c27d21086a6a1828585195f1563f89894d08b1ea156608be56c9b09096b25aa683297a21a3184d8a32ac12a212a58d61925188691525a74afe4fa561160a32424f44a8be55855848c5323c28a9591656c2ac6b42c23cad87b34c27a43c8f31422caf47c4049d17a3f88b07f136a28af0ab28a4f8988b4a8a4088a91f23c4546094d204af95928a2ad210c14747a92358427c17c6316a2f44ac4849b2ac2744d9822bc26c8f4342744047f1162842ac3f9362bd1b32c12a0c6449560a32244e8911fc28c7b07b0631564ac5f07f48cad9161162ac22c5f0c6578848b90f2161564878f525a358484ac9162d8959591fc5643e8c64f8449230a624212342c5313d4c5a31452c24f55b15a06d2acf523cef))))))))
(br 85
(br 82
(k 9 19 0x9288fa124354110d544888458458a0a3a2c939087444494a90549062228e9024c4d904791f2224c4d928c2a52d1233dc8b93127a2049084894224254911177057276468338ad504e934c22c549b2598af02a486a82204b926205947430a422426984e50d071256909013a4b508f8a90712cd1b01d4b346c0f68d8b24c4d9054a029684ac8f912848810a09210d94448089083da0254aea212488488909b22a87783e9529692a0be4ac12b4249c92d1094848093117d1f28c054a8a0ae84a3e2f8548fa2124d90e638282204f710620e3bc959460c2484890af9511fc2250b3a4256249428484848315a224850a29064e4b508f0b2224ac8165094e418488871284929312443a4858b314f256514ac9de2464ac59a121253bd1f0830418b27482a92a988a8a426c821c891061f4494710810830ce10695a82424e91094b420d212a4bd02351d2b26c9392621b2909011d21022424047491a1ee84abe202136749091c4222468e915412a6c857a42404748749210ce2549b5ec1228490108513a244e91323641c4810409b24daa209b424989210a34046c82b867136234e918c24645c9b94124284850a6244419c4891711f4aca39d26985092d2a2514a0884a621462124a9b212b23e4b50928224a6c90e1b2474a3884a560e650a4210e4850113d09151498947131404e942ccb086901024a129083190a2124e881224988448e24441c45189089215a4848090a4e4214388b22ca2148104092b51416551274e911d2023a41843fa122164b4595112741c5392641fc42cbd1025c85052b1570f74ad2107192315f42c9da5619c1c51d424474908258319061fd410ce9c88e86121627a8b8670be4ed012a4bf)
(br 159
(br 117
(k 7 13 0x43895544234b10c11392a223e849012224948d2fc4e55947c2e52526e23a6c85fa1a29698851d1f4044753d4d44744cd3709b97e21c41ae6167474b313511a4348ba0eaf88e85a90e8e8bf47c2fd2326e2129e89ea6a4342fc3248749430447cbf404a9071a7a1422445a89529c2551f0e30e347cb10ad08359c29d772fc40447d8b21d0b)
(br 132
(k 8 15 0x11508f0ad3dc4a9aa22a26e47c9892a648e927a2166584a9152f42343bc5f8608f7234234779d28a93d196a894d28248ca491f27a858262ca9922cc4c48a97a1924e88d15132c9508f8952348584791f3dcd50a09920da6a93d2a55703bcc917e368474ef4b40b886d29260a165445eaca1d2968ca1963a85f9aab483bc8f9063bc8f8b094e648d516632cf704597a7485ea7a1022241cc4395a2f44c88588590e4e97e0bf27a5c91a08a4f474952a282243a48127a27a47c87514305151150329ee0ca7488d5143a88a92a48832d45274d9)
(k 9 18 0x9a86c9de42c8886c9591354f4589823162a68a885a66748889592964f474951162658a99351c63bcc90a894562c2d53934c25606b41c65ace2ce539822021526097e0404952a56932432444864952a289c9250a753c9e8c11966c88084a95212a648ef1aa2ea17e504d9192a2a3e1822a44e5111b25a8265572022c4448c925a1169c8305572a42a43549289896d4d4494a90e334cc10d32624d52d5a432458a8a3e93522a2c87111227226a2555113508538d31324a289595218220c304a7364224504c90c920cd51352cc29cb50ac899304589451522d4d3051c6995f58c6b13d1cc4181b46b0961cc2cd3d12a4b8648989ee4f44a85919ccb0b48d93043048915a112588a916a16741c95992439228e89691f11154c5a44d4306929de2fc6b29e38d3b15114f4d533074a9e4d434d012d42666084495220248820c54a0e09141c7d266224c9069a024447796a1964a857c9a8da10e7797e8e82d535142147304588c93bc0b2778419d210a698c924499a625789293313b25a565350e92561829c96a0c94b5451353642a25f8c9135564515410b5302246a890b0a0a167ba9e8684194516a4d44d5254c42c453c565410c92c43dd312444d5331310d6a2824455d593044d53328a748a08e92d40ca408b112b564d9074a1620e9a88d1de192a28858ef2b26c90e2662bcbf45452415a1944ac75065244d922aa8846836535304778a908b55c5a8b11516c5391670730d6364b111f41c1b2338a92fc2d46c92e2162a45148d1de2ccf710704759c20c20ca911a8f8b3945292364ef0a91de3592b21d4113d1352fc4b4f71352c4455510bf3bd314740bf30457d5723418246922106182538bf42c1aa489de1022564f4a7a165a8ba85f8874541028a9de2d4d9444b9)))
(br 71
(br 128
(k 7 11 0xa910e3584395a4c4bf10b4b48d82bc46cf50914c4b514747cd31470f506d53d1b13145c8f99629a9da8ea78f52a283a768d84ba662ea4ecf5484a6a6e2164dd3113144428e54c9b09b57c54a2e26629a9b93147c242848588fa28e27cf54b4c1)
(br 156
(k 8 16 0x4c48aa8e1828b88ba4a0af234136389822d448ada16226c7f05f9721630d94948d9721252c46a92217e1225ea1222a48c8b9d63f84699616a2e44cc8b97e4d85789b0330ea4946727624445982af87aa6e3ac5193b2468a92d11544413148d252224883fa361220bd4c4b913246d090f524a6caa224a0b94944897a4b42f50906aa3e17257c7593b494c10609aa15e5ea420929725e9090bd3d44a8b546c2e4d90bd12a1f4a29091ea5f9520912625e8a91d221a4542b448a3e276969312e42bc17a8a9725887a93136425a4953b0e34c44d88aa1211f1215a5410f748c5d55315913e3593d3d4c13bc48c4f491a8e4c451c848a39228f817cafa12282a79310bd1522d4af1211ee4da6e2ce3dc719474ecd3)
(k 9 15 0x1d61ea9b84cd172a62429b8f726c44499a9e2ae1213d53710e29e28243945262918609d61ee998929824c488ad21d2a8945098a226c89888f9ee848888d9162354564212a9a824c4999828a92215245ca984453d1174c4910f715e99906b888a9231232768891f1591d22a4504b913b44454cd949427a8d92342446c8f92312a2c4364f71d29889189892d45c7b842c87246a788babe4183dc92848d413d5371095148b88b9374b41223a5234c49f58c4c47a8e9085a6224a8d892a2e6c81625c9b210274869a6217275a2a2ae2ae8f93b20e24647d372362464555f10b45d090c105f364304eb0eb4c4305094843045c9090ea1093048126c276908488d94943050927a4395a1d28a93698898a22244438255153d49093b3642c4af13124269846a12048cf74249e93326e5c91f162484d5084884ab22a456511083364910d913d29e8491125a14f2c4988a3454b9025a125042a5213d41eaa88b1152246778a78ef42c71a7627a1728f8849ea1528390e2622e45485ca222c4af2f418c4d92d2da0fa5489112d1411d28a843a225c8719114ec17212c830be1063e89b14f1365b4a8a661153bcaf4c42b29696129a242a88d9167524484565414549e8564ef162102a489b4c4f505e47a89b15aba8d54841ac43896aca9e890890a6e48cf7098a2a4b4524553a50930547)))
(br 181
(br 105
(k 7 13 0xb251c62ce90358f724459304408b109e98222e51d012641823e9528e89589d9de12a718cb071a2e32d771211eea78718ef51d090a39820b32564b89594e51d210e32568a829d4f28e8d8bb95f196919ea14e304304e30c147448c9d92b3bc3041651d32c7490921c51c4c4cb29e38caf)
(br 119
(k 8 16 0x28e23e9c9410954f44ac53c9594723e29e515232445fa621414253b10e06ca364884aa8a4d454c9524421c8514f484c91662d422c9192b2fc325311450c7255090c70489354e457c46d4f2ae51c53d2b484c9222256848fa8e8648524bf4748d88da0e1ee38c8da9e23a41d470f727a41d2308a93d4251f03ea8e9895e2360c747c54d1b42427647d092a44f46ca62152908b10c72d4a5a829093d16221ca9a3e2a68d8589414ec51d1513d4ac4c490a466080fa284c1162909aa152474524af94f48c849312fcf503dd0d086a728ea36282292a288ea7a29e9c9094ec46d3506aa9e51d152622124549e89ea3a2b215e8e89cac621d351154c51f0b193917e5395f20e29223e9c9ee918a788a96251c5051f03ea3a7b853cf710e51858a622625f843a7a0c1454e94acb9)
(br 84
(k 8 16 0xbf0fa3ac9092d1210d68e88947501147484af05f8d6438908eb0c92028e8fa23a404910831d63245fa8a428b513925a5c821c908af20c15e41a5a4342426494227220cb91666a88685f8d516653ca38909c6a28a38d512221d2b0e347d091390c70c74051d17e23a31c910c71390be648639228488085fa5a438909012bc9502bc831c617c59a4252447cc7045a425f83689c91d1069088ea566089088e97e6c853cafa5612b305394b40da6092b0fa0d65c88f97a27a4ac489662465fa1228e2728f92112146c5b51708f8726389111f23a95a027a89583e8920fa45828d2d1395643051d2e42565c8bf1c641d4507d17223a958e34ec4748f90124217347d4f11f2fc484e32bc474958b32022e4910b30e347c868439572fc435073ac1c62fd2123e25653c55ca388d1168fa720c7274d93d535)
(br 154
(k 8 15 0xa385a51f2448b9570a088d2e641caf13148c95a9e0e347c9190e1612bc71a76296a285a8a094930416a2fc60a0258848a6223e9c9211211c6458af13929cb107b9822bc9915a2544348f8a5a6248841d7925647c8732427a48886a5622a9891f17e6ca3a1011f45cd0d14e4c448d4f13113d45c8096621a22d1f19710d41cab88aa9e26248453cc92ae2651f38ceb08f92b4e445d4916223a4c48d859a2e17e8f9b223e272609321b25084e88b982245010a10509b26086ca9e1b28f860a721b5213d44748684ac86a724c46d05f9822a88eaea21aa28154a30d62c4988c10a714f2cc8f9d28a84ac8b08fa8e518c103e98274a5a0913a49e9311465a89e84c4ad1ea4f51f0aca3ebf84e51f22e5f88691528e2728fa9e30e23e4c55728e5052b364b9)
(k 9 16 0x1394040c258a423a45c823a8b9212fc3d45ca3e53c21a5ca562ce15a8e9966c88890135423a484869b2444c709591f13a638d515714147ca285148915a2e52327a28a8b97e8484e50d0b91234254927a2ea8e88e89d9335251508514f455213043043d45c96620e418a582e47315e9988390d48c4e4bf9074ecbf13927641d4f0f5197424364b90a39091ac438b33042cd331572fd2b11d0b9123424bf11d10641c5f88aa12958a791d0e623a9589e91d244b313317e758fe0d93d43649c89c8c128a4894f0c11f4438af4741d50932d5f0b90ab88720e959671ac2ce9995729e41c4749ca461ee4252b2fc10e5f899a5653c4ad4720c27a5c92b29c2e4868bf38c214608ab8b9354b30f50991220d66c86c8b28e99617e10a1f49899210a4543a5451aa488b28d510d51448c95931454b905f95f2fe21d2b086a56838ab8871ee41d4f1aa20e8d895a8e848989233ac7f09085fa3a9990d262166a788315738c4354709713d3dd1b13148c4f4869311ea52ca788728e659729ea3a3d4a293129e48c9d80e68e93d13d57d9715f4cc9d92e10d246ab93b2827b853c971eeb38488f52122e453c5f51c22a5c90e9585c85912d3248084aa12172748748cb435071c551)))))
(br 192
(br 49
(k 9 17 0xef51c42d8b1473dc12226d5f2364cc2453b41c4f4b996345c4b4c941c4ec91a1227288864a422da4d5171093d44ec8b87a9968084b54f27228ea486591b41c53c524a7a0e9183bc6b0ef38c80a76bc845ca7a722044e891222225250a9a0e25aa7883a661734e492a2ec583254710b0b948d4f1474ec3245fabe958fa2563bc484a70ef65c32417e52d0b29c2e52318e12e25653a7612d325470b92127ba9e10b2e464895a7612d53d535fc2e6a993b2c651c65a2e17e276959b29889988d853a46242638bf0971228588592b3dd4f091a0e20e28d2b18e18e908cb1072fc236a79ee0c953c2fcc74cd5f4344cc4e496841cbf4ad0911715e3244892a2d4928958b29152a648c32c4da8e4954f22e9885a4a992328ea7a8a1221de578bf4ec1921851502a90245cd9065244548b52e4e908daa61c69d93310b4ac23a9886495e1228e888972778839525ec69a762a29992b12d25605a936a787d1332453112d1224ad3b0a90a926c52c9147475a16d38a084f4468d62a4a78e31a69d82448304c56352cb90bf4cc2e53b2023ad0b0d912d2e49d8f54ac4948d92b41d8f020d1112b42d4f23a25631c5f89992b19c4acf526c2829991d2bc0b92fc6b0b93bc1ad074ec2664189b3ad5f13b1112e4326909ea3ac3bc64ccb14931d1d11b0c9474404f5222b48548c941c4846485ca562566c89d9d23bd150b91613246c86592b1de29ce909b4e53151c324748b926236417285899abe13a1b49b2761ea5497e34c2bc3a46493642ccb45d67)
(br 38
(k 8 16 0x2921924d5392624442250114234c4e43686496217a3243a8f522474a4204f97a3893113918426c5241b4711312b43a97223e13953d0d224c907f13128d110c9284324569d28a88688e9921512566488382a992518a78c91027b87ba628a86496244480822a5c88a9ee544a097a31c69a8a22a74922069a02434891d22442b4b92d44b480846d211474acf512b2f44b4b511d3544844044da565f88083ea3a1125a9a62444b4b90b91d647448a823a42bc758389aa6495226a26a4888d0569ea26a4691f2829a9312b2444910409ea3a846a1a2a89ab0a05532c154c717a9289591b15231c434b912b2f42568691d5442b4658bd3dd451250ea3241541d450a4a43892936123222958ad2e40e25688f91a7aaea0ea12b2e44bac62c65682a97a19c19ca11632448da2a0ea2a42f4892d4d9)
(br 16
(k 9 17 0x4351d1d24885fa120bf364364bd3ac424f51511171ea1f4bf0bf2bc2fcb31091225c8d518e0c71ac1d2638f706748c4cd172565f83e8f532c25c63966af91a16d4cc958a3a4249451d1b16729216a2fca2a624f492a2e4b432c4c4911aa12a64aa211d2fc9589986b25c2ce9584ea66494c712d24a25a7b93345c474a092d25624a47436a6620e8b8ce11b53c8383d5674ac508958d6a3abe4d9011924d8eb15e4245c8d90af1720ce1ad1d2fc2741a845192a28758b92125e88085fa423642f8b908112b4041f521122639ea0be4b45c96a07132484921354a90c918e36426c2644aca931c154bf0a90fa64a3a18e748a12625e8c917e22a1b4648be2a41966c8c91544d8d54241962a4d90553246a89896a2f4910d50a92f46389b14e14e31cbf3ac25627a8492d22c48853a1a27c2564589112e20c538e32f40fa929521025a9728584ac41841a164749d87495a5f89583e97a4b83e89892d1162a4b91364f8a88d92442f4919470bf1729d9212bc172a28af2122924ec959314742744aa5a6485792d2d4474908a910d2e4889aa1311d24884c9154244c4a390926c54ca39ea639de0a115a2a509122166484f511726c4247a89d32c0da122588952426595e1172bc3a4a72d4d3)
(k 9 19 0x23a112648a10a117a578eb0c90892f42f497099172598951a617a5788d98e0812f42242e48110e2bcc908144441c748779072e47a840a4a1723244aa62588aa8a824a5647aa724c4b9112272748435393244c4434c91d2405450ac9670d64c4bd166434b919631c4aa722624e49589aa0e6482f4b9444324408c73a5152442547a89ea6a242928670953244850104aa763ac1f4b9086aea4951d0b321a6a8809ea9c87a8599a617e2ea8a17e0c71aa8392b4744ac929362e47aa5a54844845d6325a0d622e599a68081ac99444868e904192a1d440a622e4b505ca8e0ea9588707aa46338a39d64ec2562a94727a4351d0bf24a2ce958a78ce1ea4c48e8339221d243a461de21d3b58c2e4888598c94744753113323a4ad0d0a70672444394748d511350aa13558cb31968b832c870871fc53c9d8288fe538498671ea638958f551c32c3fa2e8d88e89b1252664ac8b923262234b911d21c172358b31962d4f53dcd9))))
(br 203
(br 38
(k 9 19 0x9b8a0a5614f43495a362669688a896a9e4ccb1a225c8a09ea3ac27a29ea88a091159c27a7b8c958492858a5699826cb317d15159d2b145494a48d6139292b38fa5e44458b16741c59c4d83dcbf5cca78cb25686866486a725142cd2d26a2965052b46d1d0a92e42c4f528a26c75a5a4d49984b5114ac4449e92b2a222296a6220217288a0e2ea2029696107aa029e94126a51488a361592e44d86ca8a296988eb4342bc2bce90749de0be9589b14f23e439723d428c889d68a83046b06b2a41accb11f2e44c4c909115a192548489724446c84b4c947c8706c9223246a8d325a1ea6086a95258a3aa389c89a9b2162a282ae7487494e2fca3a9e26a988a2a725c83654521c4445c9570a897255caf8b195f364244c93dc47c5dcbf52c17e5c8c14f428a368c11b22a4b111f1621923e83ea2243a3a21a4dc4e51f14f26a539d617e1572ccbc9613641b2a08910f708b2fcc14e42f5313d523058ad2122564d916a2ce9684c515115262a08565154d49e8988c94b4b90989b2405450608892445f85690e10e548a78489824b46c91532427a7786094e38c5f8872e42924c4d904c52530444ad22628a86ca8a192968609722ce0c117ea0a4a549368e847d8b13623e26aa39c620253cbf3ad0b08e92d26a9993715f1672be4dc98a7226280a8a14557c3d49bac65a45155913747c5ccaca6659d4909ca0223e9e81ad675843ad1109b27a988e951c36424a34cc11529c9351594b474860945122808809353d42e51152d17)
(br 27
(k 9 19 0xc5847541092a8206ca968ea72a785ca6e8d846c8aa6e24aa594f4d42724dd4f1d6888a7854459c7597e9e92509c9412fd0d15110d1669c9010d920241a9e8e8a78eb0a89660d943459ace8ea22172505374cc444a093307f10eac96d2c61ac7a8a894b0b9222ba8439075646c81acc118e2d4544639b29ea3a9589c8b91751455448da562ce7a886a663ac2d495a621312d43ac8515296832507048ace1aa809112542224b50728aa0ace0fa808305074e46c90e2722cea48b38ef53cb1054a5a36441d395e4254254c91723050d1452365e53d0954c51d1490aca565094f0bda0e16d41d330a8a22958ef59c285370eb2b28686584ad592e4e90b9a5698a2aa385983e9de20c17e20cd90b18bf1fc9986256329d4f075122648968a2a56a387b9254e41fc5f9354c4b90b307512255cf70f71cca589e9312c4444950752fc4b4445490a924a9c860a623e82a42a5391f48747429e5f8588ba97e9b9d62621b210e2fd410754e4549573042ccb91427aa460aca2a5146ca9e1b27b820d6309b45469a8e2ce9683dc53a9e398748c91f43042d44894e26277846d25266182968a926c71821c5655730459d631ee282a292d1474c52b2e44d44d4999b24ac9e851c6b13d24a1122a45d4d926c5c88759c5150d504282959470c14cc9e87d4440faba89ead280888901292968a594711553c34c60ad20c151d2d4c51d060a9e27a4049897e38ceb42c2725d49684d5590baadab3a921015644c5395844e55f4cc4cc64931202a287aac627a584515652b22eab18358a113d1d659abe26274a6e2022ce12ab091141c1392c59d4dc41c65a7a1c6988e951c11d16a80a7a5649b841d1d4e49a85f8b09725244e4c91d29289c8e94b43ad1152d17)
(k 9 16 0x4949c862d152822fc9c972868a7a229b8eb09719626d4b0f71af52d1d19f0b3a3a4dc9aa363ad070570868ae8380913049b0b92123168eac64b8570369822f5071ad2b09b1d653c256505110eb0d62ea17e9c9252222564b9368eace4dc444e94cc17216a595312123ad1110941c21aa788693126d2b04da0e10759cb109999234c9509b4c425c5149890d26d2b09c8b528a31c5c8d959c98a7a8e85189b3ac60a1a146ac8888fa0fa2545d0af1ac41c3e92b2c4988b189895e53c4ac98860a0e4d9d28a89686086b1066095e2e4a28bd41c282848f54dc58c5849e89eace8e85f32c32c2c49eb261367488353c53c544b88b6a824da568da8e0a4a0e53c7d28e10757ca79470be5c82564953713529e539472e447474a1aa2811a5fa6e2960e6afa0e14f234a71ee1d2a3a120fa51c9b94f3d42fc638f70ef51c29e5c87ba6e53a6214f4dceb48c136a59330989361c6136848b90b121217298b1e4b85713e13d49452d310b14ac475350b90b92d52329c2e4f753c1cc25659c4709e2fc64c11c9719c1529998e4dabe14e3bc718cb13d0ef1c6988a2a5628a9993616926c32d6353d4704c492a9e4d8969c675a1626620e9284f42fcb94e4928d92221ea80ace11a2c5371090bf1472b29b8a5a4a10747475ace9c8928afa0e4dca3a922ce808fa16a26e32d091072bc4d9d209b4dc2fce34c517)))
(br 49
(br 214
(br 152
(k 7 16 0x54c42d632dac58c5aa22dab194b2764d4b9848ca75ed3716510b5a58f0e326e21612226c5ca4a29e9a94e14e4d49b9dec389d93731c1ac418cb1362e2959733dc38c11d3bca726c7b93311d4ecc497b1a6236a889591529e2a2b28a996115a2fca7a4a85ace11d3242ce4ad112e653d1510b2c65a46997b2a2b2822a488954dd391612f67a8c4a6aa384d93714958c9d85f8b690b26c69aa61c65cc3d53751d17)
(k 9 17 0x9b3dc5f8a388e88aa664ad4114746c1528e8eb45cc1083a5a2928a925115107474929174e4c908e9723d445451d1d26c759b223a42d0111d063857982838b94ec8585c8f523aa388dae61254dc8394b62c2b29b89ba6620eafa2e1922a4638a71332fc8b88d92b09ca564dd250971153642a53914e9d88ea225c8a39172222f90113b13b4548088d9472661b29590122e8e92222a49425651c9b4744e454a7645c17d013d43d457c325474743053b13b444af59c6b2c25b495a0e494718a3ae63bc2128392124a7b85254745c4846491115142480a6e192474a889091d4244849992b1dea48a8a4a1929a87795126a968a393b1de1de7a9354e45a495a16a7895895a9e45c42490890a2e495370b1a461de4755f06b45d3913713745d3362c404a4883a762724d438d3b53c4b448438d3b26a3d54f12d5cd47091a7220e9da4a0bf444759352121754252324a20290a6ebc84ec96854a3645d0112d49428e8d91708da4a3bd1d11b405390bf1724e4264c1445671f44e48d835a6e2224e52b0504c928e48c26a48982172889010614854f2bc53c1af57d3946c9a857c6c89115eb3859cbf3dd331a72be2a2b3a5618e918a7860a5638c538639dea389c8a3ad25450747450417e8393748c51d2112b4e50913329e51c25ce31014dc51d073ad0d03e89d9de28e4d8a39962765f8832bc454ac9392824f49685ed4f4d429e958aca6e9284886b25a1ee51d2b4ec5a9720bd2542e6a3a564f448ca385fa76a786388897e32d37424e9))
(k 9 19 0x2f65cc9597f07789b46c474a71d620e0a091d1ac25ce369c66d8f3bc5652b0a591b41ca90a95ec69a76b382d28e92d2229d9151a626c8d84d4e32623bd7f424f54e45ed3d28a23a325352664b425a60a2a4441d26097226a5ea0e12d2424c4af5cc5043a43245b48e982b387514117c9b0a4af65b53b4ad4708a9214ac51d3329620ec185396d1a651d1b12b07791d59c3bc7d262234e3071a424448a91b1d2b689092b058ad2719a620e38d354ed4f09b09a8b4a422828da8e4ec9998309893b24253a96a78c98a392d5fc5f57b16129e9da5662d0b107052d2b63c29d8713d60cc587798e19683a9e918b98548ac94b4d50717338cc586994b28a4c49d8bf08ea8e4c45f93b5ec99ace13665a2e24645c4e41824d91109b46d0714745c15925c9b4acc588d95e23a45ceb09ca9e28a29e30a4da3aa584d9d69988388d25631e779334ed6714f0f752c62d232ce51c3bd3b0a7a461368d93b1471ad075e4196a789995e2665149b14f14f26c48d3d24a28e9584da0e5c895a76748a095922207b97ea7860a0e8e85ca8a2724ad0914f14107511b4953947459d45139424182849334ac9b13317e48caf09b17e48ceb4355f))
(k 9 18 0x44442ca3a2a4dc51d1f22e146454548b54b42ca4f48a892a824d5a913323e23e5ed47564245230b5151272444a0a1a26e2a29586c8c89d29a8a3a728a85a8812d296972a7845419c96a8e1d4b90b91674ac2e47d4e4204ad20210b4549a93d24a404914ec2e44d4550da1924292d08109a8f753c42d2b2447184895a8a81549a86d2d24888525a5947d0c90c94d43a4d32bc3dc50458d0b4949e864aca2ca5c9369883598e429490852ea80915272224489110bf18e6c8d516912526c3884d86b1394943e9521245049892b27a6c8409226084d8b1182244408892b415230525091149494551121228a84395a0c12243e9aa25625a12d614baa8254567167524bc8968fa1523052512547c49531214c9048a2a2fc3a8a90753041d42b5351526c86c8ca1822a4889aa5ca3a23a14f48d2525a28e28e839374540da485171475443253326c3249693717e4842853d1392cc808608bf17286abe0da1066088e8d521a4855f16a5482fd1d1c6404404aba3e14155c53a9e1c65d426c71a9e2ea8fa8e85851cb91313648089b9071572428f8bf325353ac0d34748f952152a392b15a2721ee23e90825d1f5048903e9124d84f89c87d474a9304312234589522d24e4ba9128088d91d0c11ac4e4b323e5c858a621232922ae909532b251cef14922a2824084f4b34855f0ad0552e5350852a43bd31364f5))))))))
(br 79
(br 139
(br 131
(k 7 16 0x1022462129693524a1828e8495393254b14b36427228684860a3aa5a92212475010b68c552c5ca222a4d91374245c843a224046084d91e0872a49a94219226a5ca8622a4d455447982137304c90b9284285090c10c126d112023c86392a3155914922a4b411e92892a8a1729b845a869c88ea0218a889620c54b4998548c1404648a5a3a28a1523152d27e84860a4a89818a45a121162e484a5a26ce9)
(br 155
(k 8 12 0x113614af26219419509226b083595a598848588b4a2648431af612ce304fc31b163582f08e0f22c55b22c0961cc8b0c51ec8997b23c27231c698ac98212a64a620d52d46285498e2861424953130430457992908b0a42cc8a92d24045a5112b28985494912d4c44e4aca222b2899720aa1acc50e331ca90174c52a4a10a9294314af08d1a65983f8bd9312d2899472b628ea597228e56cc14249b062d213d42b212c97aee15a1025892f26d310568961c6bb89089b315091690ca2c28889b1693d44695e1215fc468c126a4b44b4989d225a5a490a223065a50944ccb)
(br 71
(k 7 13 0x4c4a985b21e4dab61964050914924a5c84dae63d43dc99a427a9012720cb3d4304b9936beab6a98a9a425847bb0e988929310833dcb9212a18998609967587b84955b10950c9b0c51ec658eb2cc1ea90925222404314b9850906989c619b2e69089f8c54b448499862a5a152758ad936af8419734c513)
(br 191
(k 8 15 0x1ec0c53dc90a623a4f522a3a4a28aca1226280845a422383a498aa6929361d626251c319392664d88b5cc494809311063587a92128a1fd252121062a6b9a624cc5f44595308b4c49288e4d8a982e4484f54943d53122c26c9308ead8494830834c50b0d32cc26c56498afa62c6b50c13a2d6598af916359730f634c31645854c9693f2d245935126ad89a8f64189f8a93ac4b428a2b6988a2a5a24d5320c20d331a64da260811d22ae89ac21022144895908b2c444c9893aa285e8e915a639961353d492943096aa626a4853327e44484a2629251c9a84baae4fca1ab20e61ac758b492e5889291334ce3)
(br 203
(k 9 16 0x15b4c47a901024d5b4fc484968b0a4a4d4a2a9689852c6b13a1ea18a2f54520c0833048106b27420c608bd1a639ac21062962d88b355431332622620f66aab634cb99430648d516c698e64d84e82ba8a6581f4848b920c75816d5b0748c15f54326cc70d5098ab6638848ada42718358649591d2898359c61c68582c4e33ac59898864a4210274871ab21d25493613326c9289897d0830caa286993624a6aa861a624234c808c9564e312d950648c12044cc98865a9614a26d4331c204b30c119232d1307aa8644c599aa242324226649522425e848962242698b305e90634d3121271ad20b34c47589fa268888988b21615a3d44d8d62165648709b52c3389621626c63066136399131660833d44d8d62624742623289b4948b50c1d650c6b12f1434e488a1e44c44ca3906719720b89884c49b44c484809c62cc44c4da862421f45985652126cf507a9012124c5431431924048492f38c31ce908b1d61ac50c9b09d32c38cc76ac4b0a28ad8a931c9b16612520450cc732c152408c144c44c48484ab62ccd50ad17a0da244b11472025489a891136136568a92866490938d6913115b4944583c94b20c2863c898a5e102a48989492c4849c6136135585433a44944b49aac24c5132e447)
(k 8 16 0xaaaea3ac4fc9c9624bc234628849724c43553508d18aa295309f92e718a59a689830440aee1cd6108d18a2f54515b2966a8a28c95a422c85aa62666390634c71a86226234758af096444408c732c56ca287b9aa15b3551311318aa9856c5b31c5c854c8338c9b1010cb234698c51360b62b6398398d6a18e32cc26c484988879924b4e316610644c4da860f51062cd4319613940456d2138c4b14528609b60d8b084ac64bc8993f38c32d4712125a4c55b5a44949888493144c5984c4830651ea5989b56c4b42b2a1a7225e5a496a624244c51338cb916b0419ea424759311962a61ec9b56c3d44d8ad8d689831855c9b16c44c6b0f656c988ad9063ac65a6619b30e4d8eb0b920c262a18b490932d8b42c25e9888e93140456c61d574845a5131391314bcb90eb1871434bc5893644d5313f424e36bc47))))))
(br 175
(br 117
(k 9 20 0x48c28a35447a8613a32d2b22626c27b2e0cb584a28d509d2b63552b10d0b91aa13686a8610d26c5192353d4314228c304a91622d4484a08832f46aa562421028e94513a48ccb51c478b30b4b068988e12b04721c5c8608d51724d8a351c898b311e1b8418cb0aca560bd32d0d2f210621a95a86a3895871152ab8444cb0199112f4318834ac2f1210cba8e48ccb0d50bd0a9435474ac28c65aae2382fa41a86242868a32460be906aa90d4ad4f0498d68984553511a11cb315723c570cb0c117f32c32d5b0cb50c43418d2b26c4ac65a9ea388f16644c6713519210d22a31850835972444bd1aa0d664a560648c695a9e1725984082cd1126a4e884913266869964b89685546b15505e8d686afa0d62aa918ea0aa8964188e26d2b12d256ad8848ad155304cb14f23c4048492f25a056906318328419eabe89b48495a86638534809494aca093f21e1150c943d354e43544e4c110d32c18d2b13931d1d00c641a1a1ac4d9554ac9fa2222a0c695a261112c4528a316a2f444ca384da225c8c74b507)
(br 101
(k 8 18 0x898ad0673045446c8a4a1210744d110874b49d11125a44d112824e49193524a06315d212bc0ca5e8ad0d32bc22cc50968489189d10249491040a264d83a46708b44c4d82b92128e3194a18b36450cc1212554f54dc21221225a6e26c0c69ba261ea44c8712151c8f052a422d2484274e944c9182c4811b28e82b48ead284a8a2120c54249792b12c12d1d1360c951c51c9b2bc28a444b4a6e11cc182ba660ae1942992e26c4dc6744d0d06ca3a1212225e8a195a1432b487424242a18bd25a244849ea15a4943a9362aa24a7a909304c7)
(br 133
(k 7 15 0x1434341065e9de18e808a280c765d4325e4cc11d454949b11120c6389b25acc8871925fd2b12523c4b48a90d3bcb906485197277832680a8618e305251ee4d8a8865cb909b31d5903a98e908b14ac2e4a18471de43a3a086a8e34c25c8310e8e8a189b043ab23a491a8e2561b2439460a0aea4192e5ca9e096a8618a909de5fcaa877ab640407325c439720e621d6104b31d2b0c723c4843045ca561169693610626c1065c89b13a9588f53d09)
(br 77
(k 9 18 0x87125226b48a392d25e2267b836541494b908d17299884899a268883c89b8b9096902838548ce1f811c83892a6e1f98e0ca20e408f726e21e639320b923a16aaa9328687a89923c19c6487910a1b45a8d30b93041aca798e1823284b46b23c8712c19c8388983f0ea969210754bc1d4f724c0c948484a823d486945484cd8794dca2a2a3bc3bd1d11d1729282e53718ea788e925075434a50a2b36aaa5e41c23a25ea0af64849292d033a5ecda2621a4b42b69099b4dd47031d4f1de8e8aaa2a0754750d13744d3360c1cc4bcf50979211cc53c8312123cc7226090a6e4788311c18b60d3755c44ca193741c50c4e507226226495370c74844dd331fd530358979b21b23a50710e5c823c5c982568479250c12e4a9045a6e1ccaf07311e2e4a3962087304b5090a6e28244533126126839aa15e2e4838870899214dc839aa08641c878e66488891514b0a7a1a9790747462c7494b4b412d43c84a869082e58b23a4cd2531c4e40d6929211094dc4750d304304b116a172434d93dc63)
(br 69
(k 8 15 0xc63e84898a2b42a4e91f49697a2d260a261de258226299621825686497a3986089d1133545e90e18a30435439854a1a23c07d18d2b4dd1310eac82445e9372428994a15a2f48384856111212d54c9297a15280821cc92b51308995223a4885494a62a8a0752944dca386c94748c4352b12b2c251c9ba425e85089098a398ad10e22618344d3728e41c29a8988212c438913040aa24256a8a1066a85e98a64a120a59ee54d132461dea3829a6e0f744ca19371acaf163137084939515071de919351454b487841ca08a321e96a262724b41aca3a5604b4ac3fab226e89a2228248cc183a59744c41c41d1356c2b220d974ac504f749448ca184b88728e3bd2b0a0aae898a18a19b25e412c39a1a3167b87b91331507474b9)
(k 9 16 0xb9092a0e4185c96612d1069192f2428483e8294834351d02b96624c3bc8308310928d0710721d4f056c8321c7b88e90f41c59a8621213a0fa8685e8b541c12421d1d31c831de1065281211f48331cf5086a3a5993707492e2b61fc7493308751c3a4c70970a11e443843a8e28e83ab241821c831cc18e51c2748720c21d070c6518ef2e413715d97040906a39a69588f096a122e42e4f503290e41c5790d4747783988704b97223a4388a8c510e485090c73d44b0b909758c438c6958304ad16a314434bd10910921cc71075142b2a188e90925c3a4c710951ca59722b218e9089089598e6088e9727a8af5ac073244c510f2224b49b84fd370bd25d2b0f712e8e972222474af0b90979de609ea5981ea4b8c711eb5822a2a295895a2243d592e4838a09471de41ca1a121de09762d2b18e8e8960c53bcaf28c2448e8838e62cc1cc7a9de2bc9308685c9665853313309752c933062d64ac245112f424cc912b1cc24cc10831264e88491111126424a4d54b0834ac632e49765c338518a59d2424908a092d17d484544649214cd6b3dc0b9304888c965c8705049d3045e862a8a8393744c6b))))))
(br 133
(k 9 16 0x12b0c717a19674a4a1064850d12b4b42a45a8c54041b2444bd2022c43643c8b53a438c7786598e27e538f70c551c2d4494b114b11e5ea9e488244c714511158d470c51827ba9a090a9a52d470ea2fe16cc70c111e7b8a694b4bc9b4c453c30426a60d59364752864bd2527e4ac91892a6a4b48712d1111d28a93229210e929432564349683a4c92654509b4c41e4488a1a6207d53c444831474c4d91452a429688a5a5e97226628e958909c63bc2eaa188715155c5d490a5610e778959eeca8564ef43c21c38c524aca564ca7e13252d4f0ef14f26c434cb27e1968088092138d830b11a6314244398873047b809b1e47555c4398eb8a3a10128612126c7194317a98877a2a20250d1d51c6540b921d455f422c30e6393638c21c831a6a3826d4728a7b8a392d5fd2b14914714e95a4603652b3dc1cc9720c47887041a565387494532c71a7e17a32c32ca712b3bc28295a0214e3bd490b918e515434bc21c305710658a321c4c95a31448d830873065c891a9a0a754c5c85ca5623cbd53d0905ca8e21c55c9098e1824042f5310bd2b45a8b10a597a5c8a398e538564908873046391e28e1213045888e96a12114e8697a4bc56497972c3820c2e48497a5389b25e26aaba960bea8e494a725e63853a1e2ae47a86142264808a90a597a5c9090a918e908b10c72d455c3185ea8e264c938ceb)
(br 145
(k 9 17 0xf70732224c88e9312d68e890a62399091ec4dcadac61de41caf10713156c2da9616629d2b0b308e3bc9b851a0e23c4b0c50b92bc4c8c91213048b0c920e1927785492d3042a52b0ef256698c721c2eaa393f14e758a78990589723d85987b28c31877828d0753d4b041c638748ce468c62123a9960c70ce146839960b941c5311e3167795b0f72cc4b15b0609ea514ef11e32c8b05c90908b3d55b0f511a494cb0a291623cef0849968390e28e53c539d6c1831cc12121310c1424e90e9196a386598e3183d98e314a51ea09653d2b07322c4dcaf19629e75a4214f29c659620ea196639460c11d4958c53dc16631ce9091314758af162474212a38c728c7a84ac9ba121827a9ee4c823d4f0eb1925386993532c77877a8a14720c2b4cb31c875c456c908cb13728e0c52947d29e4b413aa39372bd310a79a632c54a1226e21254d6312b26e41c778e620ea786390e32d4508b25626e658659a67a853d2b3ad4d04c453d0956d5314f0e6888549ea21c29e26a439061ccb908890e0af31421d3541c2bd0d0b90c6398539071d24189b92120e3dc8f22c041a9e5c89114a21c5b15e0e621c45a124c4a30b9095a8e21c8311628e3bd5b0638871eead91e0f756d371390832725c8f50a1425070a29093dcb312c224838488ef4c439852a9e21c53c5988f0e94dc4d50711525a778a09525c841c59a9e5786290d17b4dc56ca7a62848f618a18e988869465147a99626a2a22a69a94e15229c28ea792f1fd2b3acbd)
(br 151
(k 9 18 0x698cb1772ae7183d94e26e1ac29ca399629654ce30698fa22a7490d53c4acc59de3183050f1d60fa8e850a12136254595494444d50d1e438c58d2b4fc4dcab95344c4840cb4954b53c1fc238d594f32c358a74ac26c284609a6778202a588e4ac699c61c68990e2a2969552d234ca885298e315111111d660875a421821e44488e9aa31501081137484435690c118a98860ab22d296a12172136778eb0c74ac598779826c86086c9721725386aa561362aa608609a61ecef22638c6390e0d911d28a8091126e15118d0926c4ac4d9372cc424555110d9474ef19709b1ac99a260c11b28e8f509b34c1e49fa12538a894938c2cceb26595053ad2588a314a2b4cb1721de44c718ce15126cb98848d6172778eb22626e659821de4b83265ca6e7b82a4e30e326cc704691d22a4954f0d608d32ca706491d404484a495522a65864a4a2e4699c613652cef0abb2e8990e29e4341c65cd0d2a22a253c71a021b277a3a43c2a22123d4cb454aa90f4dc25c849010809369ba264c8304791121d65c89913729e435390cb09b2e4759b208aa6e598c519612d4dcef121434172a095144d091371394347184d9aa14e63886996808eac1887818e98a42136969251213ac9bb2a4242f24c59521286880a26242212528909092bc26cbda2629e29ea19d6b4862c470b353c719131de518a587198312131c9b1d6a9a9a0e35a450c8990d24a5c8a58899668884b94612e498778778d353c43ca70a72cc5ec25d9744c2cd3708716629d4b1ec0e67798b2864dc0b953c7b2cc28c1ba9621c12e35a262d8ac91316b3bc1cc44c55caaa1a514a793765c2e4a72cc698b59c6087146358c69583c8719452444384390d222848f511125a899960e318c498730970bc2d2152319c628ca98b90e332c470c704738d4f2260b925cb33acbd)
(br 169
(k 9 17 0x1c609289683a9644c2d863935272648c70e311c99a0e23c43d133ac62c8b12126629c48441d3351c899361c61369b90f3244708315c3bc8992e2625384d8a194e28626d471373bc759133044dcf7045a6e69813687a9e16d26d37090a8ea198eb8853875a6a12d50c7790751c41c51d4331c41cf70f52b262c9891309b52d3765425a8485088e982988475433644743acc14041ec5643da62182458aca02242758d94d43ac38cc74245c9011d636438c4798e3d849849a26608609a615e3ad4b0a722638c8b05c92d4dc89936c18212629224042425389b9ee44cc103d98250816c759825687583c9365a88e8c716a26cd95c4750ada8e3ac3ac26aa7a1e212a193f1094dd151150af4e480a660b91c69ba2225a89829d0f1831ee50c4e54b41c50d3f25a27e99850c9b53c38c4d8f744c4d451ca18f74e4969de8e93226e2a234d2d0649374c51320e43c3a44dc758ae28a38c8992e192365070e931d2512d3dc25c898a88e33064cc4790955c44cf74854d0ef0e34dc8383483c851c8f2625197226e69823cb92624884793714e41ca51252427a849a2620e4dd4b16c48450c8f18b0e65381fd370532427ba262421ea9b890a1e4b44dd1122671862a0e4584d4ef28a2ae8993109888f1722bd5b14e44c44ce34dc2e42e525226838298831c610f38cb94cc7b1570e309694ea1a8e4fc1c69a848447146a18c712ea789a94341c41d133acbd)
(k 9 19 0x5143a4ac9454b45785152b1514e4eb1412729b8958eb4d4514968af4047a82f54113653d090a8a1a21a80a661363dd310cb0779514b421c9689697aac9720c14ac698c709b25a6289697a8484ad4f4cc0a59752c25ea562b260aa20634ac9b2727589b8529550751c662a9617a4a8a307189b4dc519de34c2b2a69622561a69b9d298a222924b40ef2e52b3a4aa896a865044b53f15b4e49a892284be9450c74b41724252b5449f8a8a6e4e456488a661d69a9320c71965185c9ee5647515912b3d431ceb1623a5710ef15926c2e5351353ac698778d31963acaaa5ac1860828c631373a5714c42562225c8f21d64a8659621514c40c675a565184790d26e778ba850cb928d351a611e7b97a8a88685452b5649f841a722b2b48c3a5a17b41c31c4b92d30e3e90e2f26990f0f73142e45850d18a5b54b26212a304444444952024c81d54b1e42e4638c118c3bc578eb28c4d4324aaa564385c8a490e58883843a567bb2a17343421abf8e3404a4899a9e22a404609390a0a72554b0a961aa38d2d12d14687a0e2d677b068e80ae6595e38c8694521229e5283046511e38c9b0cb18275850ceb31c2d4434af13129426263860a1a2566a8549c675831a8a4254d14d0af1595354314d2867583ad4d4ac136bda6eca8196a78a78cb18e4d8c61c67595b60c079564a121231c14a628ad2246c84588329e23cc105698e26ceb1d42566a84aca138ca297918e1ea192534ca8b138c08e3c84d883324474ef16a6a8a798ea18529d20ca9eaa191e43831d430c72c284843cc702a57550c4d4a138ca29ea1c65dd370c114a5142955114326e848c54343ac7a94526a0da9b852a66315310a79c626e9889bac2434af2f521)))))))
(br 73
(br 139
(k 9 18 0x17c5ea362a42428493120e6282a4c10eb2340eaa9841a366291e0911064c51b3244549d0a911a0f717c9d0e90e228a3f97a2be2a48f023d3d5143a4813142aa8484249ca7a404c51ea28698815caf18aad8d9038ab650cbd46c2c42e83145b13950d8715b43ce32cc1c617416c32a7223c8d87188f0e343c4e91b304b314306d314549060c52bcb51924d80e6909161ea22aaa93108a8c6b4a862b6af87f0a53143a48788f07f2049b13b42c09b5553110b4b49d09095a43c8484093208b2244290910910a4c89d4042b49089ea3a15a4c51305c5212b48e899166849393644240e6234ad44c4d89d32545074a6a4848e91623a4bd4b14b1fd4304e9161ac8d08b2621535a4a5ada59c52c4748b57d8b10915e628a18a5ace44d7b08d0389312b42a890a02458388ea31487ab60ea2022f8c921e4d88e94309d0aa475350b32863885986c9ea0965791a9d821c479312b50b58455ca18a18bd2ae2aa3256d18ab586288b56c4c49a9395ec314a1935085286b4a7626229484a167197e2121c6628808c90a194a4c97e2124d8c113b10f106718e901b9072124ec6b1c6a188487a90e2947591e28a3d450d1d2123a49b1391068f95210123a548719014e426c9910226a4889c89b2426081064d982988989d2444b50b50b527a0b62fc87936a184687a96aad88087a9222e84d8bf11d52d3904697e23d3b1d61d656ca5a3e212919666382042729e9068493b09b1822c51d05289b5f53106b14517c4ea3e12d274242475432ce9d88121214a15a84a8a5f8474809222864bc9b10e1692453b088a62528608a19522fd0938cd3)
(br 133
(k 9 20 0x1c6212438b10872d4212314ef1aa17c7192e09712217ce33247b85484f46308a8b518d3129ea7ace4c49f9c647c1cc18ce354c50ca7a362e286a3a12138c4083e8a5acea990d3acc101f4c9474758872c429e2b43984c473325092f42648494a24211d4243a4889229e90d0478730ca8488489147443ceb5844044453106511e8484ca1a2768d8a50b0a762651d53cc529c4bc9e82d4c14c42048d92d25e6293608713a10e354aa85152125c8a95a14e648919ee26d090808d90b53543056108929e7190e10e3e84ec7d3dc20471858471a76276a78fa0633044088b16a43860a1a538a188121a3549b47429c2427b9d21ee2b8318809322c4971111d21322247491f40487294bf09724214a8e8608a515a12e5e89097e8484048fa3a4bc53c97a12212988528bba3a9d94e262106849ee28a2aa8491d11d4048708094e12e27653a6223a8f86291f17a84922698878991670d60888c12d454abe43c9b0364bf10f2a55f0873bc53a862ce71880a3e8e88e8ef13629c9109e85297e38d1d4ec16928a5392226c364a54c44842d46b11f1524ec908a5a5e7188091e242539d611f55c4ec8f871aae4b84755723ea1814eb192e26c80a5e0a626c4048f57c2be8e91f2025f923424c7)
(br 151
(br 99
(k 9 16 0x961f44384752119243d3b13b24453c43d430911eaa58c613d475090ef1ec2a45991f09729d1b484989012721323e88d93b4244747a8e617e438628ef13a2f45a9222422b22a4264a74748493126c324548af8a93d44388d89b424424bd11d22217e245094ec324314bd4c44d05a89d2fc091152404b54748493126c3d49889ca7650c2649d94b474878a191b404a718dad0ef1832cc2f53114e2fc71848a761524390f05f9660d63bca7891a7a38c910a71c6398a78c10d91465f84c831982314a71f42ce3594357c17e3590e8e84ed1d11d364505091224042923585496650c80abe286879eab588a8444990892d2524c1152202648889b24c51d048961474438bd5144c477a761b22728785490f0a946d010a947c305153d55504e8b547c4d859c54931474849152422aa4051f071a9657d3915553cb33ac12a2a486af215251569145222ac8888719529c85394524428a54a8228a9882a50121e90850cb30893bc474bf1368481d89b11114f484b3364a5)
(k 9 17 0x1922f83f96644c778264af8960714ec5b07d1acbf0489c60e34ec8d96622613a7a8d60c557ceb0d511b34c9b0608bd2cc2cc9b43c434244d32bc671131c623a2c4508b50e93bcd30ef0e32bcbd0e31de5185185f1de1ac4d9920578879213d56b2125ec6b07d0ea6a84c89b09d136588a515a2f5450a18909c643c849ea1c68091f52c61c1ccef1611c45dcab9492aa59c4548ea8671850c4b1d259c879a69d97e4383582f85498218a5ea261d25e8691322a51b14f18a58481056a364f47a98211a4e8298654342c4759aa5983585a8be0f6779462ce3bc14d530a78ef47487ac22cea28314bd30e8984749090f5148f8d60ea868408259aa5148691f21ea597e0be1de23eb38d62964ecbf34c970548699ea4d40ea699431522864db2a6082642423aa361324d884a8aca98a08103a936868e3264bf19211d0b634c5554f26c0b6a7a9621226c7b03e90d26c5f8c938c07526c719a648d1b60c1943d48490211d136608c938c27a60a36438a18524f51534c40ed4f14951443d4320450c54cd328a0d650cef1cc3bca78c91a68d88e9212222865f88d0bf3bc649c69d8324ef26a2427a83191b2bc3243243ca126287a8af2a4bd29c15f3049b0d63bc53ca583b0d66983242f5233bc5488d1363046989892118234d1f29c1ac4eca714d25a4c54b12126d430a5a862f446d3d2ccf7))
(br 169
(br 43
(k 8 14 0x5297e22623d1314a3162597e122424e30a513a778eb55c1922f88791e2ae2ae5297ec3847c719222fc14c71913474af08fa7e38cd30af0c11922f82248e8a892257a262a20969d97e15e478833dc2f42d93b02fa9607d47452a765f87b11646c75a0e0eb3143143d8eb1de4c86296a29e3184fd1b29643c459a62fc14318d1d0a94041de1d97e2b62fc52a1e28646c9114f10f50cad98a13f56ca19a69d820d391211ea8797a0c623a2bc9917a6494e1c621229e56c5dd434ec5b0a620c38c528849063d8bf825b1647d4b04b2768d8539073acc7)
(br 187
(k 8 14 0x2461de5e9571831d69f89fa9614f17ea18ef08b090a9e398718b669a762c53b3044ecc519220c5ea9e2ea9f94b46c1ec34c8b2368f84189d91b3bcc581d88d9062fd1f11f1de43c8d93356c26257857a3e4ec2bc5e97e3ac531352421a623677a7623a8f94e27e44453d2121a4548791f38c9701ea4196a3bc26ca513c3bca18fe07526c3bca195228c531c613616a3051d101294bf0ef115136a18b3a365398e2365348691511b47423a9191b1ea3ad351235144d48ea8623648d4111b2868f89191122a99814150cbf2be52d1d26646c87a7683848ca194e2868f8ef04853b12c324aaa8629412d8b11f1311eaa19165f8a78bf12d50c2fd1f15f2868389d9de1d89187b20c2f41de4195e0c9083304af17a61d4346cf7)
(k 9 18 0xd317e52c61d3b03aa9e9197f0e30a753c8989f9de4b89d898877a824b94b266b38898531c68789aa3e28a4d4999130af47c4d91b41c3bc4daae0a61922b4bf0bf8a662ca73dc48cab91f2762464886493938c8798e23e20d2361d071c659ca18ef2bc44d5713634c1434ed8723e14aab89b2fc3d4ab84fd1d23e23ac3a0e286b388f84da0e8d94e1c60e68f98711f3bcc708d93b53c52d6713138c59c4c4a794e2fc9721e21e6385f89d94e48d5714f10948c8793f2ce8385f88d94e8fb4e17e28641c90a7644cc58ef14e34c2fc69a961a64187790722620c44d1f69c167304af17a8d9ee1f84ec8dace43c2bc5f85789e17e4d85f41c62c8387f11e3bc4d91355c2bc4b84d89709b16cbf0dc46c23c7b14b21e4749b1d64ecc70bf1131132fc3b31615e299ee1bb1c6454ad87643c7581ecbd48c48c8b05f17a2651f136538bd94b0c73ac2d448489889a8260939062a3a9886094215e3acc90c5192305091d45643bd2d26654426d391394d47493217f38c25c4f4bf94e31c7791553c38d072b620e8d8ad90743c28c5fa269d8638ad91e0a67b89709734c4da9a13848c9f94e47c26c77aae2ce47cc713b12e55d0f09d86c9012fc63a3a4cc4d4e92462468d91f41c20e47c3b10644cc5889a962ce8d9ee1fb1e03251b3bc0ed1311657864a0e34c28c8388d9333bc97012d3b07322d1d08b48c0734751315b11d11d0ed131211f53b2664b89d82bd1550c4748b13b44cf72fc47846c48ceb53c52c53d1b2768388d9de2765f98e0c90ef1b28e90911d0ea9691122a0a513d0f0b546cc726d5f)))
(br 157
(br 141
(k 7 15 0x2421d93d59c973bc48425c29a9e59c2f9ee15f3bc3bcf71ac3bd4304b98a286bb9c62ce47829e299de1a71215dd4f0778d6b392e50ca70a71553bc0a75dcc788738d4f1670528b553ca750c479a61de50c57c6b04f4ef25ca19c66384b880ada0c725cef26a26aa595128657c4fc25cc526a50ca741c1220d2b48809324249717912e63857d6729e29d4b0a748cb3)
(k 9 17 0x1a64c4648848538951de18a22253a7a21253cb347453c91a622628a89e8ef484364608a93d42629c8c922a2623252112114a24259a1ed398e10f4b42ee878ad19240431ca1afe11a3d43d57f202ad8aba7a9087a8bf0bf50d15056a462469c9352024b44050f41c544bf554b38539520d92fd430c72d4648d318a18e314b30c713d36456821cad14a5f8c50a91b25885f99277a3a18a2425046c9091ee23a405072fd13514262bb84448491a15553c57d071de26288aee918364f511a4450f0b5aee2cc29c6490219263863b5a19b1ec8f4844d42cc7b44c0c5425311234d48790105f8bd44c29d0f4b56511112d44c2b464a6225aa1a820911521ee50cc116a1ee6994e0a9204b30992024e4204c90909022244c8c115a8497e08d2cc6286296a0c53043053511a5389e9072a40d28489912221cef31c102648a918289a3ab086389090f1ea2c49c911212598438b323a8084851d27212e484475574048a911192069a3a80943424bf1091520a315c5991d55cb38670bf1021029a90e21256a260c548c50c88856a1252422c8d0c14d4bf18e83827a8794a2bc899392463244452d0b11a631c484af16a16a888b30b318e54a3a779aa18a4b454469a720d34c430498a868a8969072ae899350539920c64d4a5982166468ef0af31432460898a9663826a6090953c31c8d16131423431cc51014d5070b318e2d4ef25c2aa272a496d286b384bb0e18e5fc1b4638965445458753cbf0bba9e21cd34740c93bc8e86994114132455d011874754f25c3249a9430bf3bc53cd310955c870d30d335a29619296962a795729c286648b51524e4c709717b14318a17e77ad234e6d54104d2a2c385a48734d4f14916936aa78f255d77484e3))
(k 8 16 0x638a711d15e23a1d2a294e14e758e9242514a72be14ebb8849212826383a91e86a9e0c153cf513505186329c27a5398aa78d315718e598f74c40b314e908950c518e57d3d15e18e43a9e3dc830a7a7a3d431d0d08b4c4bf0648bd18e518a79312b63ad350a326a3f89aaf64f44c428cc714e4f4c50751d227e4e50923452c514a734d1f043b1656c3d93129e1ee8d8ad844490a362348e8c911b1ed4f0b528a27a6ca7e538484a509ea368e95f0a294aad98e7788d85f8c70f61aa4591b15e8e821a88941474a51395144e4f509ca96534a49450a95044e55142507))))))
(br 67
(br 133
(k 9 17 0xf20c74ac5150f2a431d59484a8851d215046c84f5453a44842a42fcb49d2a285f9624446ca4a16a242164cb04b8ad5143a4cb2fd0129414f454bf1222d40bf504a7a4a6081069292323e2b49d946083494bf36412f53c9eaaa14f544565570bf4fd2b12b095aa2a7a8e18231d630e30e3256a78b54ed1106c8418d9454bf18e4d545095a22969722220cb2c4b515a0e348412126c459626a97e1aa54816a4d952264c70a913213613665962061549235212b446ca723e608304c714625a2d42a5412fcb909b1251362e4bf06b31c31c28d2532cd906d06309b46cb50b51c65f82d49097e6a8a90910e325a4c98e0bf1c646cb10bf2365a8ad18e2a4c14051d06089191e638484ad1aa29428c888c12f45889738c4042b4c126c09e97aa3a424448f94e22215f4740d62a4e34bc8fa020e315a23cb10892a491a4224a6c97e758a19412b44b82d93205b254a90b957c2a4a30444e315a2d88f09b57ca50a348cc713d13d31c31ca312a65825a719721468f850cb926cd514e34c4ac8ea8a1944c88f1020f28a95a11a4d8458b929c2046c92a1124bc9191f1d2404444809152645693a28211e31c952a41324b8a29022a44788893a10620454972136256404cb31ca50ad12b2e42b50124247cd52fc1b4408a48c725a23d1513f11e6a8753043bc58c2454547c47c9189ea42454ad09688f12147d3d1de236a187798ea38398a70568a1584539111464085388308b2fcb90a331d2b2f509)
(br 139
(k 9 17 0x8d07b09607b2e51f2a423454a3608d1b45ea864184e8762361ec630e62361725e8d61724583d94714a2aacb92f2761250eb27a7597b2a5472c6418548468bd96b2a4a59061d62f8f61521524689716a2746b47c1d628e7193b2a4af91e27a4bc9b0908e34f49d92d26a1355ed1f56c1062f95b11e2d68f81d84d8b67187316b23e23c18c4256b2a45a88093a26c6b276a198e26a04b0550b6cb8ae10c234096b39528f83b52c2645789d11a1613d44e945172424a914b14b234631ac07f20423aa1952258a58c6060ace8e8afa5a4958312525aad9360e2234732761d20b29524089c9622746b09d10c2349295b25a26ca186c90f4d41923589c962a297215710cd505ca7a2969a84858b50c4e8c5a463f89a8a192326aa28a947c8b1431111ea1628e854a123589e835a76bd825ab620c2a42a57b26a2d842490ada2424949aaae286ad9167197e24a24a89901212162425390909ea28a899094f418c649014bc1622549089094a9e8af0968e88e87494a1325688e9920ad1e41929092d22c3388f236274b126c4f44f4e30af5a4a28e91429a81220f231d213641e448a0218e18cc12b41674751b2bc2bc9d0ad182508474c101ad674751b0ad09d325451225891a15e2b64d909444cb04aa3a424528274b50b13048491326c424bd1131362f46592e09d32c3f8a18548961622d9c604b5154b1163064d8588d65f8898cb2bcd3)
(br 151
(br 105
(k 7 10 0x4749e913113444254af1451d223a24257a2223a444b532c8484d8909ea42419d130b11524b84d88494e6598204ad0946c9092e27aa28e31965e92511a4e4474959aa9084cac21aa6089c9c623a3544745291338d1110f3a4bf)
(k 9 16 0x2e4c11833259b2364243729c2c46b20411aa29112741fc36836aaac18d62a4b904a8fe0864046d354bf01e9722042c26094e0d629c5693a46c6a8c608ea8635850caf85493a359776ac454b491360c60c2742b450d1d272cb93f2aa35a8a7588983249b2263bcd50c92c444cbd17a778a74448f9112f4a752c89895a761b21aa849360da2f4c92e40da5c93a5189d89597a47c14c7784723e5c8286a287f23e5f9d646c7305e94630428cc91ec2fc2f4a32bc18355423418caa952b38d614c23a5fa860971ac2fc9caaa1e4528534ac0fa51c4b0d60ea0f51d477aaac182d487a8e1ac630a9111554809432949b0a5a9e47c7b04ad1f1221d89b28cc7111152244204538bd15244cc909d0792225444e83c89d324a32e44543bc43ca93d41694d43d8c68e98214630447464962354354649724d82385ca9623611c14e3191f11aa5873304af0528f61ac2a459ceb09b50c958a188d1529d8b6136136554a1a9e1923051f09c911152a79472024846352c26d0f31c4ec4ec60aaa192a18609d623e588b582aa63a9623ab38af12ca185444b08eace2aa639de242a1a761a715531cc3a96152b38b3a7650c5b023ace5543e9433ac630b91112741b44e9322725e8b115e2722027a925242548d65f9c628a28a28a58a9211a9089a89b46c0f546c58a6a50ca285a8b12fa2ce2c54557c6d0538c615e2b51b1641325244896d2422424d8c6162274648319822853509b534a19c62362844887511b3244e92a162264524c9046d1d3648489599215a325490ad2655129a136a18568b10b128c13a3f9112fc1fc6b57c5a4324a34d481046875982404849432b44249914614a4447496a638518a09210c7425431091132b4648849221c6226af9d63d4284488c91d2a18fe1465a5352f4cb))
(br 145
(k 9 17 0x848d318223a3bca785454f212272285072f4648424bd47c53c22d3506caa2444ef1392125448d08d20c524a929c52c4b58b08312c22c6311f1cc22d5b1074acab97e1524d43d4519de2d4af2e40a32a4bd1a62fc658eb23c1b24e84a8959072fc608cb1a68485f8811922f4324af1f429c658af284274e90c917a0fe1b2468a929c25a519de1164ac22ce90fa5f87797b1465797229e17a848bf1961967a8469d647ac211606a1165c992172588b50b1212484bd1d611a6585c91e1966985545c8fe29457c0ce45aee55d5b11e1572a44ad3547c3182b48b1cc15c8f81cc8d55ceb0458a22044fc959062c4a706491a4f4cb17734cbf5142b67784589126a5c8ad1526c9211622d43bc9a98221253c909925381525397a478539a611e53c1a69ea8e2be2350708d13941c51c3a54f4f4a732d1b11f1462e447c47c5c9062564e8a50ad32c5191a0991465c895a1226a758e211f3ac528fe04752b51c4955b20c4aca3041a3a5147590947ca90a390647c528b93bcc7)
(br 163
(br 99
(k 8 17 0x484484ef13b175182112758afa7611284a421824749aa722422f474a5aa191109093b50c74a2a2861871828ea722b63bc56c9b4b49d8718ef15553d3543c38c1092a4e326a9e84d84d9672a50106b29e1ec4b88f090a123d48326aad88099619318c4844e59b1ea0c68e9064ed4346c15959d2128a12150c3248089b59d1d17223a50d49060acea085ca2217a22aa189697b28ab3a1204b1f4a51090ac9728a884a3a524a0aaa13653c2aa8aa12484a29d2286167222468d63bd3b4ac3d42a42f4a913a608d9172242469013d4830f60f61aa2b42a48d1321524e8549823bc5c87797a41a121225281ed2d0959523bd092965184183594b50436484b020a920d014744d46087f17a2d425c25c6b29620248484906549433ac1828e8a532d1f)
(k 9 17 0x5aa3e4b4b9135152083234549828d820cbd0833bc7b1d61523589711b52c1ad3b11a296258eb03a8892348307d1424598208d47488972718548369160eb38c3bc8b3044d4b53542364b42a48da3a838ef11d22c0a91de6a8eb20c45841a368f9920ca26c38cb10e33bc43c8e91b1625484e4e34d42a25151d22247ca91024443187b1821724d8b146c909b225a1355a49694507a95250d3d4842e5151211521fc45a120e33bd112f42f4b09451725a88d8b48a1a362044044591a8e8bd9650ef5a43bc549c61c646a120488c64183a9165c88e91b11a2e49b324a711506a9928f91112d2568484ac6aa2a1414e44d4c947c889720831363acd515e29438cb11020f247a4220209b4ac7797247c1364acd504095a7188a97264a3a26a2228e9213641de47d2d2562227196109a8a938c84a425e946025671835a365393223cc113a14e4d84e4909ea23a849522941aa8e9452c41368e91111e5a81ac8f1de29c7195e6984b49d23a47c47c808e91922c48a874a422f44848151434caf95f55454567474a188e94367cd98a195e20225650cb38b390160d1d17ac088e8d91d24445eada5dc4749e82c86d404a1ac60af12c2051d053a3a2864f4af18d4f08088d2b44e4b51822f4404b13d51b05886d4048a84196128a909110a547c8f13d2722e24d45ea8618250d2d06d06d4042348ea422a248864a8a8d89691b444484969452222ce8ea5611a50d1f38ccb))
(k 9 21 0x2644e8b108ea288796123a145474929112e46b08d4745fa3a778a921e4d43252d24a5c88893a0929925f94b17a48455d0f514a705935411d1b0bd10725a4d49586494e5c89d1aa518494d90549ee6a91e029946ad88491d11d2e46b089aa2484f72364b85e87782b4ef46c52ca70bd41c8b03dcef2ce41c8b11e6a85397e578c705e823a548549922744688f1acbf5842f4a702385715b27e5546b2562aa5385397750cbf12123d451aa12b2b63582b624254abe3597e639d617a1675142b9612fc4784795e0b1152a288b29c53d1b34c3248e9212362424b85791d18e3585f9092aa44c538588c74745b0c71ec15217e61d432a29093912b44418e46a2a2422a5251214d55709124269815e14e5e88e2ce15e1b459d6912cbf0a71212fcd305c8592bc5a4bf25c4745f85f896638c604b2865f85f94e25c4d55709731c7309a9512865ec589572fc474d30a517e544234a70a72a469b0e2ce155304c725c5b0c72962f450c548549725445445497ac39460c71922846092e34c7b53c29ebd88e91b34c9a8928a78a348461d1d1a659c8da861494748d84851d53c53c52469a3a8482fd4f4444749c9492224d55524a77aee33617a2a4a305c8a90c64b8a30bd11caf41ce3))))))
(br 61
(br 139
(k 9 17 0x6a8368a9242172418134494b126c8f982bd84d8a95b42e40ea2f9829a819c808589522349b07523c424910d51131b44690611b20c591970be4598a0d64d42a4479060a9a3e4198a5e8152849aa2f41610be4689d1626084897a0af4f45c9aa113264650b938d350b90af4f44c5552962bc48a7a27a33b2e1721229e88e0914f47f13b23c20c9c8a51942669b83a89108147498ace0d5102a5ac608e2729ba361010dd7304756c9b09109913629484a72474e3314b3109182182898b117a2bc25c8311628a4f459ce313112ea385297b54c44c15289a022f6988bd8c14253726c0909312f5371ac2bc8312138c45a3e27a0ae3dd611c626c5dd1b1452262263a4a49392344bc9b94b14a848be14a1628e9131133a42346a8a54247f0670ae9d88f8e913626e3595e599a616a11e4d88d0b527412e244424e331418a8991e42c4d94a0ca4f44796608d2744242953924251c988914dcaf09711e5e8a3838d314dc51d1d28a4042447191e5899617208f2344c9d61c65a84a88f2425285a9961720e323ca920c14a8090904ca1212a529212a4748478a91d26083153906b4244b4929d2102529724c49b0b90eb1c65487194a5e854831495264474549aa24252832854a7a172718848a526c6aada172265352ccc7)
(br 133
(k 8 16 0x471360a90e32e44d9922d4254424a931447c1949e9065e92e1924245283193b2e45f0849de7b93226c9e84d899314988434990b1132629d61523050904d9825a86090f1625c853c8328a1522626091121275845851c84946418a92e44848f8e943cbd0790b91d22d420d0911138cbd29420c71820898a9e262494e31125c82029da128e85c85c9c62f83045c9c6098882b091f29e848891f4112ad8a490938c1c65dd3b24655d1d1cc2e29892f26cc929c2765c93104197a13260a121067591e2461064784c4910bd2949712328e8e8ad88312e4d99621214a2a414a8f8a92f45892e22cd3046853a3e2246b0a70e60d62f8ada765185311e28e262262ada9611c4750f14b4bc4c43a86492e43cc194d10d26429c4759c9b0a509929c5e92332c14655d3b09892151c8a9252ae4b828eb392e8d825d4747c4750f10f10129d2f38cc7)
(br 151
(k 9 16 0x1620b126c11a53996578a51a61825c8718a31671c64d98e1822245a88498a202638529723642948e8528a13145a8c10c1112578639d61362cc5188894e5c82a28494e0a65799214a14a338c944d831d4266598e314e1664744b9de0638ae29e5396618e304e30b334c8d09b96621e538c11a62bcb104494e3bc29ce33253b0a51c634c2d4cb0a918e2d4848c12264d833897146588898a51960fa6495e13709b0ca6389e9ee38c658c529415c404b144cb35344dc598849965142aa474809668d8528599226389a8a52e42a44dca718e404a522613753d5513d46c8682b8a75ccb308698a2e6638c928d134dc671ee29c518a497232c29c3e9091d6638468598d34d45495eb088222214e8485a8d318e18e5c8d947428c6383695e13d5acb34e434d0f0c7146808ca18229c254c719618a518d338c3bc5391221a454758a58d34744342393714b4746316743c9c8ef4748093d11d5644054526e2e475b2e12a222638811525288e8ef2220ce698a28eb4dc879150ef4355509b8ce2126995744c9b26433a3e11c2953711f2bc8989b9c632c222658af1724b8c70970b90ae59a220ce718cb244758c706392251845434d11244af5545384b8434cb244718670a529c1a68f95ea3865871848a122e43dcaf10915e4c84c94e18a1ee6994a5984894622539065ac20c532c5c8c714ea782094614e7188932429c718eb43cbd)
(br 77
(k 0 0 0x0)
(br 157
(k 9 17 0x224ef0c922623cf71a70915dc1ee444ef51c3dd134dca785ec1f46314c478a39de838628d615220418a8497a16217a878752e42c4c11c627a3bc5880b23c98a5c95b0c62347194a26e236578e31611c68e85848b2e4c910f1628093125a48c8e9073145a86298238c31441d3921e38c43ca92f4eb29c14a7187792a1923589091d1d631438c8891a294a71110e30fa2e45392e1ad0709127243c8f31c2f42e4c91673143255b10f0be898628848b954c2bc628a93243144e5352f41d25c8a918a23a848a531d070a708492e6289695212e9a82e49754440464831c5e98a4d454a9e26a097324c555ca388e7194614943c8989983a94e14e3384cd7d1221ded398e18a3bca889caee8d8ada6e2425dd0f53c14e44c77a9623a55d2311343c1d21d28792153cb3aee12a17729d5521e202909134dd610474d3a9e6388ea1e23a2c4a70c79a752d6703f09115c80a6e9e89c8911371228d89ca4a4548092123a719661522c45e884871a6e15cb30b3048aaa4749090f28e7794a1094dca391616618a2cc5ea124787185744c147202a7ab628e1deada6e2b6898b32bcd3)
(k 8 14 0x43c648a494628e889392643a818e239461d24e48894e28a5997a0a92f42f4b114752c29d3d14f31c3cac624a32c3a5211513642f5111254e4a50790a74842446496228e3bca32bc484488951462843245c453c7d244b117229a122a794a2c23dc325210b94f4750a318e0c54b4a70e927a5284b4b926e5797a988468bba724450715e2cc4f57329e1624e51f2646582bc28ca70af32d4f14517214663a3e18e83b0614a23e7b89099618232d570990ef28cc75c51d11f0754dc28c578b096629ca90a70e914652ca9196a7828cc917a32c324af5442aa4dca79510f75149693223e4dc9092d2623a89891f29e4b429c59a6e5e98a09914a2a53729e2bca39a68482646084f48321e4dc2e5392f4a706094e478bb8458c551ca594f03a91a5385cd3723c29d5732c1829e94b0a9484c702f90d51c21e23e419392f4a728ceb))))))
(br 133
(br 49
(br 99
(k 8 15 0x11a2964b88f2fc6b0c92be869726490f28e0ea97a861927784f51d11550c405172362129783aa5a4c8a184351d25e222929724684248090f10945cbf28e17e4c52f06710428680886a22424365311e4a526c25e568bd09b2945f85f8fe658978c383aa8e28e4b89797e2624754b21e4d8658e64eca7011d5361c4b94b11750c4f44f4a592d26c26d2108e8f2484a705292e9d89691ea3850d1725a4ec5394b11e5f890a1e14a2e49893b4bce3121159202136908f24b44e89090129459c325434ec12ea392314357c97a1228e2946492f4c4a3)
(br 139
(k 6 12 0x20d3152d2527a5c85158b474262324b91254749b09b42458d3b064a624f411ec5a7e0b114a98a6608e23d3b5fc454a293b23a11684841a62a18a189889897228684b162aa9d9c65f850cb116a2fc4785f88f294cb)
(br 123
(k 7 14 0xb11524748b15f58ca78af94a13158c20d4f1fc17caf8a50c914357d4f28cbf08b10634c8f02be41972294bf02e54f2fca314723c244959de4b81acb1ace53c29e6494650c34d2f106538528b194e1cc4b49891e29e244a332c29625a5444c48692552da7236b385f983296998504bf2621712fd4b58c58d43047583262c78751325354f06a92e14b474bf57c162658c151c9b)
(k 9 21 0x11e17253c5728c2665c96b0e921a4c54f0bd34c2125191e17a77860c2c64d85c97a5c426d834943ac7553c266a2a1e29e9f8aa9014bcbf0d310d11e54c9b51c22a52cbf21e51ce325c17e26213d4255f27695895a7e38ca3820c4d9312122f65a45a9724ecbf0833ac62c2624d97e17e4852b28c34e4ecbf26251ce353c9708693634c4184fcbf38c26cef28e33b0e0989091d63bcbd1aa2d426c6a84d97217cc912b05490120d1d14b28a648830ea43d3315f28a9592f26c162b8a621aa1aa348a294a8493b11d2124589e92527647420cafa6643c136a2a5e75829ea089fabe95899a2a23a34e95a222c29d84d94f2563052503697a474588a54c44ac4aca34bcb92fc242a293105684ad45294bf11e849a60959312fc90b4e51c1724acbf28e9d8911d626ce325c07f1a622d0912f116434eb12b2942926a8a92625848693615f3ac5293f20cbf0404a52fc568b123c6759c15a0d24ea1226c1528e9621152644d88e9221352448a89b4c44bc9ea126081fce310626ca509114a5a83585148d10213a3041fd11264bf1625c8988b498353c2e498a7e26228a9f92342424a59d4f27e0fc458a34ec53c52c146a7a765c84e9094fc424494e31723e89585193b4c491098a9e4db4e2768784c891136242136988a28fab888a9722124b45c915242146b09450b3b4e4584ba369da8e64858c8b14f0a345425d3b13b22c1469da5a2a4b909da12212a78d225e2868493f21e286458e60f24845a83c9165297a5382b8a388f19c848608a193f4244052f109244a38274bf25e4d851cc917a2453129c212474a389929c2f8bf0a2abe2d49b1062be2b8a3294cb))))
(br 37
(k 9 16 0x23e848d62941525281e5092f48304b9520ea08125a4c9aa09925cc92e41021b4b911e2c4424d53dc1aa5c8972d42341324b8b10a515ca90a523c2798a0b923c2628f898a565443ca562560fa98a121acb910923c970549152125c93108492e758ae4b42564b88f3dcbd28c47420c95a1213b11c51c5c8be05f2e43548f0bd13247c9598a18a718c915ca304726c8b08e9620672c44c48b94a09b1fd1d20418240a12262145294970959420a525c8315a848849465e99613a07f424ad045a125489b08129457c8f0751722c46a84587523422c928588a64ac1d46b10934d3b0812941aa84822c8108120cb911f3ac4445494a4c8928869d647c57d2b0eb28a348a788a9729889292b2c29d8548fa1452e48aa121522568494a5e92e23a1525284782f84094a4182b454a8a4b8514a926d090548fa26c8b0811d25646086084187f2050908f14a9889e93126cb945c2565284c8b114a8e8354a34ec28c5489593a5145e86a89d2950908b1170ea262568a349449498a4626226264a5a14a25c358991468e84c898a3a1d49b09693b69c5e93f4acb93dcbf02b45fa3e4b88f91e0912b41e44794a658234478a52fce31111322044345c94a3242a50101d4ad23457ca512b3244ac9693d26438d1747413d4748d94d22e3c852a5e14a90826497ace5fa1214a2053126c0f25c85ca5a09926c3a87d07512d2046b0ad1cd1d09b14a4e855435a7aaf96725e4c4969414ac478bb85285d26d470a085fad251c9725a23d1f2468485c89592229438c730be23d3b28cc7)
(k 9 21 0x1a61110950d620d01264a71462d42a230428cbd16a48a6208797e4b8a7202a28a3196418e30bf0a34c45f09092e2d4518a7474218889012622d82a4889011b2418a28d90bf2a45b53c28c28cc50d931c28a4c87497a538e617a17c8b0c506a91e17c95946256698e318e9d94a22e0a54ec52cbd22c5f8294bf0a3a76539a60a1a2e5f90614e658658478a518e9d8bf28c0993045e94e2a43f852946052946628c11960a720c1f4cb2f4970a71521a416ca509728c2f93b2fd4f0c70a30974ac25ca52f4284c10c122c3242641d4951164ec2649594a628c114f17d4acbd29c7342410623c8f84249938c47c958e32941aca785f11e3a94609928c47857c8120c0991512221529297a41a9e17c53ce325c1b23a417d312124188f45c12e5190f4ecbf13b22c1cc41820c0aaa7902518a92f45288d05b1064c843c7522c1225183a91623422ca54eca72e421231451c8f88f2e45a85c97a2fca302fa8e4585c80d29091151cbd1112424c48097e1329d813122cb92f4489212020e32f4c11d421e4848497a408548c51092e48d0b917e5294e45c35456c4c898972538518b538c6488792f2a621ead95f2fc24a5c8bf19226a4c87309d94a234648991315444c48691f2f4a353c970a715750c121234a7192358528a717e7187f31ceb)))
(br 139
(br 49
(k 9 15 0x8b0d520c2b46b0b90ad32423622c831621ccc150c11e608c94dc404358d50753043982c4c122d070b11333242c46511e2743a822a60a6e4c8b50a49925c8292a185891e9981d5331f47b9aa4d8898e31166992a44c5688d08117c244c10749624e8990b10eb15ca5089a863048f16a1321324787494a15a6484796211628e2b8458d69b95e26e2c4978137274672c42c44791b2bc2bd1d0bea384b4a296217c16c8f25e718528b13dc9b32c13320c478a541c0a92353d04695a2d52125e71890a861824c47932436949234b90c9242408d516a102548ac884a7a4c84c4549210fa3c94a12111c1ac71a6e1c6529314bc1325c9d24d8474b509b294cb31c2343d42f87d0e32e58b2c62c45784742e4832863f8a19ee2122ca4741a4811630f517c8d20c578d644d4b0a516c08f5b49a8d313150ce315e9d84c8468e61aca19321329a86c92e274b938c5c9211321f4848c92a41e41ac899721a43e85ace31ccb106b2bc1cc484af286242899313dc0b11ac4848d5b42c2c19454d4699134ec8b07a8a294a2f9130b123c23c568e626e5799626e2da1923585ec6b4bd8314b0a29920ea808aaa3a0ea97b063065152557c4dc64a8614566c4053713752cbd85e25e0da468b165c23a419111592624753909c8ea808a283aa62474c90f543d3313314b474f726cbf)
(k 9 17 0x1112426288d11e2743994a08b284408993045a85142553928e338c923a5882f42a464a3e152898cb07523d2103291e48890a261926598a0be469162261224784684798a274cb11f2a4eb065895234730cb17a6995e1fc6382e44e8af1169a87191a11a57c52996106226578264a51422d4cb31427a8f81ad093ac2d8479160d6719520792942bccb0a9304588bd34c970b921212e5495b05b0264b91ac2645f5ac1ac80ab608d3d45c8264a911a11a4ead624a2027a8c5a3a4254b0849112724054b2944b06b1cc2951320c47c4746b2261fc52caf34c1cc4693512e08120cd303691a579960d64748788f15e9d97e1092349293114a4f43a4b11b211a888bb91126208d2e4e90bf2942d4bd1111a66a8848e32222129e8f52442e43dc6aa12212ac9311d55507191620c5c8488399821d64a91a10627a4888b294294d502550922c4247315e0d65c89b9d64ec9906a88d1d69e8e32be2fc8f08f0911ccb14e43287d0e2234b10ea292408af16117246ca90b1354424950b90e62d650d0913d364899321970d91724c48b23e38d6b17e5284c8971162a41c46092123422ca512c1cc424974ed1d0910698bf18a4684c8ea8493116b19689827a4591a23656d3711e5784c9ea11a11a34c993543a47189517e5288983f9ea4e432c698e65885b4bf097304628399a622d3b404b3))
(k 8 16 0x29e16ca394f15e484a72be15e7ba3623c3dcbf02fc90a9e53a560a94dc648ef58c5314720e20caf0a726e15f4ecb59ee5f8608779372bca38bf5cc13158c212afa0e4fcbf0ae2a460a6e27e5f8bd29643c8394ec582629d94e43c3f853a6e2962b9472be9591615f1228d8a59726380bd53c162a78e6958b0a762564594e19228e22cbd0bd4ac5853b41c0a8a563fabe4bca797e12f4acf714f276639460b129e4ac2c4a511a538294a71ea15a22c53a129b87b91e51c579a6242212152b88929925f85289d11e22cbda6e51c578a33ac15a3f82b8af85f9ea424488fe0b13ac569169b857c468fe4181fcad1160fe588a541c2be3f9462bc17c3d49891e26e7587594608f4dcb99072bd4707491a32423c9f9621629b846857aa2a38234f523a1b23a4a521211a64b060fe1ea4693d1464c8bd29ccb))))))))))
(br 134
(br 103
(br 137
(br 155
(k 7 16 0x29e4089f23a43c5145da02324988d9594618a796632c1fc3646188093eb283f9662ca27c6b080aca32c974ac192658a924221432c8b92910f534a11293649b08d9122cd1f0af08f0a68a65d8545151ace915130c5445d85d9422bd0910926c0a55a44d95254427c234a95142ecb50b530d01101172324b58429369883f8c311e26cd9074a822645085da12192988d932d7314d06509f13a95aa25a46c8908b51b2a78a892126d11)
(k 9 20 0x87847d8356c2ed9b0bb4bc20d2b0c30c32d45cad627e6582bc329964ac32c9357c4749083650f2d69a93109b5045451529a504605214aca284848aa824d54f196af826c4ac8309b18c2a23e98624d5f4cc26c4454f2361635045051b11b4c4a2abecb82361ed4153c9ab0e14f4d499a3e04051b1a6cb86ca5607324c6192b32d5f15f61d3f10f26232e6484dace28a2d5010b3a02136648a2a1e8487488a97210f3a4a91454044fcb385ea5613659d0f4256506b0a926c30d3f36459d1f11d10927c1953f10922a4fd2b32c365114bc970a114f2b21724ac618af136a89b232427c5e8d91352d225628a4db22152a6929173544a114d252409d227e848a2864a121365c92b085365310c795f0af3254d18f4ac43d5315b48d211452ca5442d535404364b48b593f2022d695aa22569085a8c317616ab1a9a88a4e089132274c92821362bce90648b99d297935284284b9090a9a4d48e941112264988508b54046492a12a1325aa2236421225e51a5638c1cc9310914624d0f08a8d91f424caf14a5d97a0bb03e976298f60b3a5e50c9fac24ac6b0809091ece308d92b5cc4b90f1fc1e4849461012bc932a41532856113623a6c911088abe9593f25e1b24ac41a9e47cb32dc24c2a6c091b266544b295e2122a45c8549925e85e8974fc4ac6499612e594988a111d36449c6b2b609314126d8f46c2bc4d996af89f8315090af2e4454a116ac08908a6865a829f9330a14c58f13f364505655f423659d411335342ed4f24e1764753f0a8a9a196a0a56282a9ae67b8ac8b49292a428698935364136a1a662b68483f84bd09222405692662d54d0b0a4647c285310a9324ac88f9314044c4d951517))
(br 123
(k 8 13 0x19645c14a788d9192988658548a49425da4e1423a46c899192578b90a51d2528d91523149b04f85284d9268e96649cab07494a0ab2549b1926589c9b2474748a1152598989565785589b23a5ca6605f0ca106a79662124791d0a7a6e14a47a6641d530a504caae4d8528b33a454c2ad5751d292e493874aca29e59459a62be89a92928e25d371593c5312120b317697a8a49ca8ae650823a4d84ea12598b51525588d13a25c2cc8b09d11a4d9726c86984249f0fe22cb32f412e748b188324e8482ad3310650c518bb26c314648b5474cb4ac2ca3651d054a3a2ec53cab2bc4781cc18c8b2bc529960a0aa250c8e8991124e4a551414a2bc632869382ccd90af22c5e8a11765c89c9310992cc3c4909450429521d4d947425851c5451d364364ab12e32c544a1286958508409722a4bb26d1b)
(br 141
(k 9 17 0xa914d28e47453d012bc9a83f8c70ab2d5270d930c5842cccb9312cc938beb984bab623aa7814250480966b9a6e1662e65d8c30cb25d2b0b98a524c579c61b253828a498a992b4e5730d928a98825d4504bae62954d28431d4111d1b24c4850a732c4e4a095e4d868c51498aa6a790f2821a65388091d28a21e3c4a9232324e31530a130c698e314e95826d6324634c61a6e2564746490132d65109109504618a79535151f0b52c251ca096913a24e474f1139365114bc36497825d4712328e53826d4f0d629e7196e4dcaf08f952284648d951428431cd911261829e282a39364dc7195e29c192b0953256c086c9964451d022ca52845e8d914522429a2f4755d447cba9922a4544285613146aa129084d8909511212a2a0892a724d4af0a92425289c8a0aa24d48897210728e2a42a52f081274a50a925e5cc9b0478cb2942a465936325410bd23e5c85c8d91529aa8a26a1962f46caa2445270bd1520cb57c47ca90cb2564da8a282a8919047cd32a25288d1529085c5454e42745095145509054ae61012a4999392bc9089088532c6c911474e9)
(br 131
(k 8 16 0x12738c88850cbb1392a24189b4ac4445783c4af38c9185aa3a2b25284ac888a6a6648cd92326192a1e248c4e51d1392664d45354325648c4451d49c51c94891a822ec48ccb256848445271394ac50d8323a13928295a126189586c93958c2bd4f192474525095d424e7885050922a1869c91d24e1122a4a54ac454848a1a4e718116849c61ec4a49b1564ad53564a31470c7142959762bcc32c630c84a561cd6b0f608498649d2b22c4981512ec9c906a190f26c256424c3126ad82152b54c15130cbb09b53c4d4a09515144984189313657a6612b142619462564548495621214a618285092ec9984a8a526a9382ed0910a274a083e952a284cca9109544ab48ce9)
(k 9 21 0x18649c27c49c832bd211211e44851d12132432c8e8a51864a82bc4e8f631c4a8a948cb39592425586b05c9d230c8b0c324c4544588ea6649ca308320230c2ad1d2cc53c20c8ea4622d530a795e30c30c5984250120d530a9474919a62c614a48431c49d6b30c5991656c91a862722b29390912723ac288ea666588c9110af0b54744a49ca1251853c5291d3c49525e0a92bc84a42212649c61b22942c65292325e49d450909c625e5986592e0a996e749562b24e4a094649d0904595625cb9041ae6045956b98a3906638b992e48c1a6a28c0a7ea098695a3e2124ac7189396a36454ca192b4e4285150bb0a915e3c51d14923a4447893623a1a62bcf111d4fd5922a15e3644cc9b4c4262474ac8a94e4a52541734ac4d96625c3d82cd2b12e2bc630e624c58d530b34cc2c65152b2ec176789091654ac8891f34c11c52852a3a2b654c958b6256699c69782bc454b334c4548491d24e9588ea6625649d233a5170b30bb4bc3a4979a638c12a314a910a34c6c83a4519161c64d94a1522d45e84594e20269838c9b28d4309b4cc3a471a560c7192718fa1c6918284698d926cbb49c2864d8545332cc54490a461732a4d34744ac28a5095125e59895a462b23c9721a61a65385393614548c4d966166514142a2a5e2ec2f53914695849d47272514e34243644ac9c91d59c8c84d8bb0d61429584d9b22cd2f1091472864ac9b89728422cd94841ac1ad2b10926ca330d0f)))))
(br 139
(br 137
(k 9 19 0x404d3136354404bb1292fc5c8409013240855a450d1d1292029a9111574c5331ee29a4a49a9012629398f2e655d311313544291d2aa5d45a54d1d2262535114fc266b4931634c1049d592aa0916054d5d42ea99a224a49896a2ca55cc08b4ae230255cc90aa1a6324628b31962ec5a8d60b71ac2fc970992d55906049113a55cc94c4284b951432c584bb12e27e5f84a9251432969a96611d26452ccb0af3246314326a2524c5331351595848e9114fc931351ec176ac8b305ea625f82fd3124d4506b03a992498459ae1169586b8eb18c3987b09320c2969983aaae2c29f96618228452d612d2a28509765b9b214349c17eac8a6aaa49c332a6a56a585f8a6ad22b2b28a6a02189182b4aaa23ac09114fc0991912e54d6642e4aaad23653312327e1695353358408917eb28549895853f02e49f4fcc48b75344fd2f0b750d25055c60ad21822dd3f1a429a26ca12e45649f97a17a2d4594b724a6ca6217a4ac5e8d65844ac5e92e16e2a49b17eac88914d2e44085e9324c44ad71054aca0a115260aae2e42b24f8bb2625e85d9232624985fa3ec485f8b296e2cc5c8bb11f1822eca15a41945e8b90d72242cd2b0a916e2d45c97e6ca8a788ab8a297326c5fad256c2fcb4acaa6a8ab49532c656cabac228a585434bc2cab09572a6a58585452e656d3f0b4a7e8f8b99430b9189196b08b09b20a5584a132208b2945989f5c54548c2fc51423ea2a865cd23256aa8ada4e2e626c5c5454dc16150c2754d2542ae6589317217a508a99b21222845cacaa286098a13a6341962f565514245712d21962fd61294244368a535531175161256256ab91f5145353724eac8468b4957294a993114d4dc2aa4f8578a5234a9a960aa6a8c54a509)
(br 123
(k 9 19 0x1366085797e294314608ab4c41424d97212e0d65587f17e22c2fd532861b247c8317328a0fe8497a2e42aa609452dcb30ab1453644d4a29433048309d12e294bf0ab0b92fc8b1cc2f4bb047418ca29724246b0911390ce5c90920c2a4a517d232399562e620c26a6088c97a558470ce12528a5c8c6156424bf2cd630849822f8514509661425593605c9b22b2b99562842acbd49d2b11d0a69725145ccc94c474860943166296558244c91726c8b0976182498558b95145ea728d87792b0a4a624649b1312fc3c44d8ef1454ac1f4d9474564a50408f15245085f9b2136525311591b29585ea325ca1623a3644ac988ba8d9464528204c126dab13156424c5989493925e4c4ad855a5630a120670ab4744ac9711d2163988c8be488a512b4257f0a1a121430e6afafe26d450a51362bc8d14b06c9452ac5a8a51552bc4c4a14cc52c630a50b514a3193150d2732c49c4e44e5313042842fc95a62564f11391273c545047d393041228f9e2272a28a496a8e8ac89ca8a2a4509272524c4a515304d9de47d2f139139244a2a8628652d290c11222a6508cb4c4196a1a4e12950c2acaa8b747c50d650a152c1229c9452f428a488bd32d2b424d3)
(br 116
(k 8 18 0x1391169589c9560552d23e9491254e4ab12e2dc2cc9f304304d9125091182428932a4364b947447460865a722d48a93623a1229c89d16a5283045987795618265a3a2026995e2d22164d8578579222842d49b14a48ccb0b51822025f8b734c36469a22938859492a62da52c32d0b2648d9270f62225e89a93e2dc2dc13e5a8a934c1a65a9561662ac4d97146c14a488bd0ab2d4cb2569c89d09109c95617e4d8930af2cca905b952102599a632d6909993510b524a5848d8123a4453f2725589994d2922668793929626a8d84fa565984288c88d2749c9271192bc5a9966c8244c9093122b08599022e51535c2ac9c8a489514a1ec2ac8b2aa918284b317a8d8aa92329249818e9ca364d89c92703195e0c64c8811262cc5f8bd50c2751932c1425249ca2a2a44e4a534d09)
(br 95
(k 9 17 0x4b9e24c8809522041a6295111923644ac294d309b42cf11452225243042949932d0149c3984b881060a222a46c8528bd292788b749c7d0c94543252716a2ae525450c94e49b2324443249ca020b71a45d93914a788d94c4444658294649762ac59a62182a589391548c49cd30549a6ac95e14b20c2ac42d450833c48793922c264889394cc4c47885598211688a5608d111204d913a2942229995e5d84ccbb0991a4579365c814ab4902514264d904ccab1292cc549611f424d3104c8ab1f4698cb0e69c834d39252102989361962ecaf3042d41164d982514514a54042ac2aca909710b58c548551a6529270a51cc42c499361565c82ad2b55c6c8af3c51d0b71762223188f9472ac4449b09d2c62d62be9f9492a616e4d85ba96132214549565983542bca518c2a4ab126274554445834fcbb4cc3648c8548bb0a92ac810d918122ab0a5244498a462622621634c5492aa938932962922048088c8f24c424c4c5492753342c0693c4a92925c43c53905148d2a5012622048c91134cd70cb0c918c5983f8548f626c5986992622c2944b96ea582f4d31262cd6b15619624cbb14923eb18355490a29372ec22d5521e609291550d9514a393f58458ca2a629189c891926126a184c8a91762ad490a532ce30a395616e38c2dcab47c2acbd0b717a698bb1360c62accb4ad09)
(br 151
(k 9 19 0x60898a22318af1322f45284aa12285610652bc4d898a22598ad8578aa9de2e62f9664983189322443cbb0b715313e1fc359760be262474848ab91f51457d531cc26e4fac617a17a4f91f35c2849b131444b34ac2cca594550c0c65143651d2cc43cbb0a293623a5cc8c9665b87788e8af1224445086b972304b19452cc9f047d1d2cc7b0364609668e8464bd2962dc5d9ae49a6622a1ae4d84d9de14926d4323e4ac50c779768585cc2b8a58be25c9305f15528a39a364ac17c2322593e13e57821298ad25144994b26c4652750c4e42322749f57c4d87b09f15e24e3dae61ae17c9314b5144745792e998a18c5169194212b4a321ae888b091a11a4252b2cccb023a8cac249c35d39081244a928a4c42f432c2cd2b1365085089b3142f44a84d8f2578579122c25b8584a292226c988a129443ca2881122292514a12a50908c85a9369c89d44428a2724449f26c1261265093647c958b30a2ad265a1221251426d1d2c24449104d8a49de4f8b749cc10474932a42126093e12a528584449ae1acb708918a578bd1431ae1ac95976789a618e3c432426d6909f3c4594a4a8a0bd12648a721393c4a54c416e3249b1960b62dcc713907f2444d976938788c111b09326d7310f5248f8cb474e3)
(br 74
(k 9 17 0x1e21e254a9253434c34cf12da9c84899214958454d39364464b482dd39232292c389d3c41969a9b27588c8788c94e480a3a1e21e2a4a4e0d5292654aaa6e29250d2324e2c28c92b0c90aa5851d06d0cb2a6d2a7284854d6112b4e417ad884dad225638d3922a938444cb4fc1e29393922a6987889b2728e87894a0cb49ca995e2d22229c857a2a2d2508a91872b6719531664dd3f2c211a2c26295e2624d92b13a7887888896a8c9d612b47418a8cb1a202a4848a725343246998d55425636b2a2aa6545514d26e4ac9d08faaa49c9ca2a84ab204e8bb1ae8a832c4da7248992091464a91420d732c584488244c94c4ab064a624acbb1155642d455899976758558bb49cd91390d7224958e34040b52f432c7198a2dc6ca7216eb4a2213649c2725b9490b72a4d71313645a84d4d72325644f89c9194c4464b73141d6558af0eb2dc38c5b8af49c38c9f2f4f10d519624e15e628508d915e5d93e0cb18cc9050976262658f60d32564f8eb15e5e89c8b2a362f45db1a5b4b2aa6564aa9490bb534a591d23e49850c989371ae69869a5626c758939c65ba12b3831c9b04f9365a84449b2ac5082ace32f416a889962dc3c44e5192bc2a43c4c70af2d46589c9928e8d90812221534ac2d4d91a62dd391612a44e43646049123a559921694cc9394926a1a61368d8894e5011231492cc6988e9352dcf135c0692d43549113a888718e32f4468ab1266384c9662742ccc508d2bc4d45648ea725b9e226a464a48b7272548a494217a2569a919364eb14915550c4dd4d13746c4dd19059aaa1552253747c29a91a8e2e28e8578cb17a2852708faaa284558bd4ac18a5983498e2dc404234c524c648cb1612f53942575)
(k 9 14 0xc906b8b742c8f9061ae4985090b15e27d4306b88c92226d7524e2e533058d810b94a449d3323a1723195622d2b0bd13a2845a88ca4e42420c2849f11d4ccaf32c18a4984a49331c59420d831071ae4ac9f2f44acb91392dc13e8c8284af364548b918118e4e9551994a53313318ceb026d5921217a758cb27c18a5c8cb21246832848a3226c3d92b35c3648889b10f1968c8464d74cd770c718a46c958548b93642d4cb474b308e92611a848a28b5152284ab0932bc212b08949122128c92b2f423a789091425b9a623a5245c88d89c95e52446d2726c24c46c9b2726b82bd3924e3042bcb514a658509391431272f4cb0af48c49a122121225e8a11012a45a91104da3a609a609593e6c8b98579722a5390b909f5c4408a4942848408911728c8929391192bc4649c96a2dc2d4354b926c20c2dcb9305113ac50c3183189b32293931232a199654c49c5e8932722d54b0b92324c4808958cb49d0b027d3922a4d895a124642bc5a8bd224549a64445094708347c52ccb14726d832564c43645c9311274444dc730baa229c849a12b984daa6758324bb13922a5b849d012d45e864a6222a508aaa222a4e356479)))))))
(br 85
(br 123
(br 133
(k 8 16 0x153145484788a908c8d90d928a454c94c4910988c22349b095936192988ac89b3c44ad210cb1f44c4a3a9219652a4e081304548a482349b3048504d4933056508524417e2a49b1926c84c8910609024d85a92a6586484fc93304a48609b232c730bf2ae32ca547427e6c933256256284f10c11b2988a6a325043546c919282a48a792b14d0e29386ca4a5e9721522ec294b54cd213a42a4892f448899172091514c914559417a748a08852a46489a1922d849d632be05489b13d6716718c958c293e57d33090afaa98cb88b0bf17241a966c83588f147484a291523a49414d351194ac2f47355c4ac408c91222566c89912b2668c99619230223212e908c69993524cd7)
(br 141
(k 8 13 0x23aa785ca62172a09270499411b28e8a59372726b86b8bd1264846ca9a0b72f4509650934742e4d951463d275ac26649c59ad62d68e8af4d41221828e9660d94745048ea7249d7312114d23a9c93524c32c17a488a517226cb30a798232c9aace9982bc5c965196515411194d436460a3ab18b097323a1dea7848941514454b908349cc957c4ac2966ba6a26a489332bc4cc9a97a1726ca720459223053951432449849a722e5310f10d94c41663f89995e26a6ca728e8528af0a935d211310c119235c1cc419722242a48f2bc35c9a8544d7514bd0b912135d1f5055316d0d73644d48386ba7253c545270d724e9588f54c26c49ca093953c465670d92ca9bac61630a54746332c2e45e85c9b210629e4d94120e578a097d2326b8cb4cd47)
(k 9 20 0x831474dcb988c96624c1aea48a112610908949d532f44644752732c1495352756cd308328e8382cc9f24a3542a5350a549c34d532320b92cc658d92ae6b89b13929453cb924e24a98abe3544fa521213a4488f1192464988af172515410b31512fc49424c5fae6594252608b39922649f8a532c1365f8d713eababe2bd1d055c6ca3a598831925b8232364b09664dc55cd70f11d24642ccd932d1d0d705989f35cd94a4364658bf4845ec35c8eace27ca9a4e23a5c84e51d2a22dd455ac35c35d1d0e9294254af046ace4d8a0a8a49d474cc2cc2ce1666b8a6a4eb585c96e9988e8459ae69a3e2e60cb35c8fa8211a6c8d514211a26635cb1a8228426c4b87f1451634d4a694118c1fcb19661331fca304699649c509a6d381fd412b2b984e2660d335c6b06492a3988b11d2cc0e65e885196a085994f1721514753325c6c8be8a7a82518698b09ae1b235d5114156435d4d24eb98ae2ca12a06726cc115129c514b91592ccd9051a121525c81ad4d1829397a2849f0c10a90d734c485271414d51f0911ae17e1166b8ae29c1cc2b92e5e8244849271525e93e0a8a3a4293510928a4d4bd07335d5708d26a0c626e6b8bf07f2e42a48358c2a22e44517e399b22624d4a154c5442988324e2124d85e8e91b22845286097249d3315717a54c0a65e95735c304509062da20ccb5f432c4da2a1061722fc6c8cb12c4a46c86c91a6b84848d49ca351c26ca285c8e62a6505091534c426c8f8ab91f1cc65cd9474254294851362848f8d953c5944851f17a365272dd2b)))
(br 116
(br 133
(k 8 15 0x8d16a53ca38cb25640545294196528be101172a28c490a4844acc122a3e8539411152e413e5c92e2822d22a45ca8a14a2fa8eb188894524453c9b11f1723644891926a2568a92556432c25651467242b38a5a3e0c10ef5148f8fa14a5f90111514556c204bf19c5852b51c26ab389fa8eac84ac8aa8a46c505331452445aa0e6184fcd91352c2524a089f90a608c08608a914a0c35a4b390a2f2a98cb4fc5ca8a1825146ca3615250452852a8a5252147454caf94903651b23e54d6929e55ca5a6a26a918a5a4210a2a65a9690a297a1165284496a1a654a421964ea8222a08111629521514b1a562ae0be8397f09e57c17c57c6709b13c13c8359c464bd8a8abe2ca57c5e94959ca98b395141c2ceaf9263184d849aa60a6278a889b18d4f0a8abe55d2b4ccd7)
(k 9 19 0x4d42e69a91930c548b702aeacad6b99332c626628e8c98626aa9a562a64742a622cb735c5cc4dcb9aa6464c305f4acd314116a34c4a88c9161164682f9412a44cc9fa6a1924aca1119152a38504a91a692a462a60d629e2bcbb35c54d1f0d759c53c6185793728a34e99a8213f35d3514f47435c9ba461384d49ba8a4244dd1d0d326a618b690947c166b586b952a78a78a8a6e2a49aa462b8a09972e6119504a8a6e152b38b28b2a822f54f13f1451948ca6a0a9a8aa091929e8f8a282cd37544a589ba8254c9fa46bb8649011414242826192528ab188092b53c4dd392a607d25661a6a4442c226ccb1675945985949b53c5052b12b4dc2146c8cb15eb99114755f0c128a5296d23a09b2054532c5152103e902268c28b08ce6c824461a328f8af05c8c31fc2d442a325e832c9b404514578d71412f45148e8b936454ca0a3e5491114515228a9093528432c35c9597a12a26c9598612b2f54f17229e4ad455454746c16550495a124d45a835c8ca665648eaea5a421291aa22824cc5452b26a1528f91d51430c2844d5454ad15061a8a53ca88234c34acc191d0c357ca994b4fc4aca98959869c82a54523257c505390d708b2bc2f4c34d45146baa21522bd1d46d0706baa628e58c648518b513f2a44e8a8a2a6b84453f244484a511527ea784fd4f17e5c8c084dc8b4851d48c15ea98b90a2aa68e8a291d4fc9b9111250d72d447d4550427e6b93712223a528b948c4d42cd1d27220c6388e992afa362124745d8c341cef))
(br 95
(k 9 18 0x13529c8ea9e2a41523255715c638ab8a58ae5dc999ae212958544549ae1b29a88ea329f84cd510fe31c5388b57c2428e9de2ea304889512429b8608b08a92ea3bcaf0a924a214bd0a91c64ac57aae26e081545331de464d919604e932a88d917288a8e91855d472222e614aa98648b6a8e58d233bc2bc9197622238c428d930c54d3305c9e2304c12622ec808788a4a024c54725213288823cc155c8505490a2d83c4b91212a4bd1510ce1d441860a7208d304bb13a29654c9986351cd93ac6592b49c0c73ac6bad64942cc4d4e312b54da70e3256549190539d62a66bb1e1534cc4e4339c6bb822cd730c1025053525211a38d091411168c91148c27ea99772562ee61a4e07528c4acc317118291861ace4942a5530832ce24a59c45ae630c445233ac2a47588891a152849210758af304909110ce4ad271392422a51938d470a50a98b95042949f9455cd2b0c114a2566b8b94ccb747c474a38408b9192618579452ec3c4af83f8bd14b47ca3aa621263c4255f28eb9851ca330c544a29274cd2b041857c8d0855053f60c252a386ba4a49d5314722a4dc9295324eb98a89471514a451d110b6a8e545394cc424c31390c14a48c9092a24451d3ac116849511721924e8a92223044452748d070514a94042a519042a024c4c109324e30c989e207d4744cc304eb26223a2244c8929523e90a30c152808c91326ba921821593c460864a923e9211412426b8c314a8f8549721e221449442952294448549725e8204609361021924e9860c126c9914a6588c84289d26410a4c9822660ea789724851112724a24e4d85cab21471765ca8a1514cc9f84da4e8e84aa6217213f23cbd14527449c9513f22cc306093f49c458af8ce2660ce48c832a662c4cc91a7e12a2a49b51ceb0671523024e88f222484154c0aa22a25d89094b22cd73650b)
(br 144
(k 9 20 0xd51111475d42152528a60895524284458891525b84f88d14228c4a9b210635c4f97a758c90a99b210638d3f0758fa6088b212294579761530a391e4455b0bd1fce330c698cb0c31d60a69aa98875875a9e4c47d0eb51484a8e1d649c9f8c705cd6138cada8e55c9b9761de52817ca91b2544d71271862a4778af3245243bd6b2ae53cb0951475231112ae30d2b04252b294998958529a60b50a92f4d335d530449ae578938c12823541829c98e758535731ae1a6958ef0b9a564a527077992718254c9464c30e306b92914aa99a64ac25684ad65b8938a319612b52cc30bd18e0c131c1ecbd49c619d61861527590928a186959c6256106578d7186a9a8e8f8354a910a23e23e618d52be25825d7711f30c61054a3e53c0d75cc9996953c8f96e29eb384dabe182324548ada124baa61823ac2728f8cb514848a2992054a3ea99090a9324d75044dc2ea9b9924fc4dca986ca9e544d713757d2310911212a648608c92bc0da579521524289c8a9153514305513651d0a78a797a2ea849451092858f0eb15135c2d51d212254549b21525a45051947c29461996a38a89391022da608a514288a360b220c17a44a4e32c0c1364808a5152938c926c324224c113336426ca90a92951d0a4a3a18214264936988b393f0989c60c14c58b2b64ad470d95dc26c1f4cb25c2346ca8a47c0ae508d9192ac851d2b08313632d670c938c8fa4e618204214890c1284304bb18ea48bd0851422f4a91b20609c6a3a3e758af8144d917a478319452a446c51c8b13123cc90b71921262a4ab82a9922564597a2d5810499b222ca4854a32204bb0548e2204a535d0b)
(br 74
(br 165
(k 8 17 0x8391f28246c30c4d8d715f29e47d810af4cc5aceb11b41d3913323a3ad231590cb5452711d2a6958d28534d96546aa622f49c9192f4f1244464b50d31864085a8cb2224c87889928424485a0219664819c8515e284a910b0eb49c7791b2566c83c4a909115241d190a93244acd96043705e9e205a9960d65ea321861193c4bd1644e501244448990b52a430cc911b1d64acd918c31a788d2a02528196a68d946ca091d1de26e49d0705547c958a392b48d090658a92c24c5391394044e9511a51d62822846d0711aa47c594cb17a48a120d7404409312d4244638758811ae5a8b70cb15e2dcd3075ab24648497a7888f857a362467590b36415e6c8c32022040e44e41862f57523aa88b205f464b51651d66c9222a2508994453f)
(br 179
(k 8 19 0x2b614e47d390c34c4d923a5244e89ca3e4d5330b9a3e9f8b9a8e75853cb989b49d5319634c47c9a94116b4fc3ad4738c3ac4747595113699a6e15349cef0c328e4752b04e44ccb5444911122645089c9471274cca99e226649cc91391e227288a568385c54d1394047896114d14d4655111959436464a621aa30ca886ca62af8a695154c30c4c8618b50e23c5392620ce6ca22186464988988d71d630cd90d9256464f14d44e4264448933c464a3a8d82a28c96a169404a90499ae29e225270d73ac4acc30958c60c6999366c82451923647c9584c49149c3ac5f1312944ac9b0a5474f1064a4e0d925632c4dac252464a622d2364d74550b)
(k 9 19 0x13527247d271c61d68390b11513549c84a4617349c918af23a47d33058d3f11d24e838848d9272212a898622a4d55f11f54d2b1de0f11534fd1f2721532bd351194ace3093a7223e9a88395b16947c56d194fc53c53a6223a47d373ac54451ca8888a925349aa4e1e22d42d4d91355448aa7e85ab229e51c8387591b49c09f49d4942c2be1aea7a364648e88ca4e41d3311b1de236759274dc49c57d1b272958325271512924d4d7186475230a9a3629e3ac6191d256af95713515126695a0e2568f8a78a89ae1ae7592b23a4252360411146c6186c8a93ac939095342e2a6a322668e8b69b260436449ae60e22e24497a8d8cb08947c7188f89b2e638d33032c91202a6a569c847d37256ac88f8eb20ea482a49c92235c618104d73648086c8eb4643c51d4d56b0919270d94ac49d4f4d45248c9110d736453cb715141d330ef0758af186af85e9ae19693a362a630d074e40a746c99923132888a919236475865a12405371090f12dc6c86c986109364c90f11233644caa24040cb8b2a89492f4364b516e265111591324e4648d932d4718c464808c91070cb0e32f52716b47d3915142c91899861a161929190952427252449d1f38c8596126646c2f49ca9e41d4711b109464444a8a46236a78619d69b91e22217a1aa888cb4e48c9010911e216e548c9474324731b216a2463c4bd08d32caf031a321443884e48c9222c881292224648d930c1329c89114f3644484891d2a4584c90a6a9e22469a026b863888893102364b51aa08116442c389b22844497a27246415cd930ceb4fd75)))
(k 9 18 0x1d5190499ae8390926e14758d270c193f57c57cb30d74fc6b98f5cc318988d731cb18328a0a321ae4d966b5849c6b98e63cb39a316720e24e658c6a3a361ae47c9391d4cc5cc51d1930c26249c5ad0916b35d1b34c4cc24e29c5990957c4e4d346c5051f11930c94a5611921223a32c5052947c6489397aa396b186718a091123e16634cb1a7e38c4254711f4dc51c46a4e27c5642bc6b89f49cc30e341cef12713138c325450c924e4d847d630c11227188f9a68e89f8448d949c8f8ef30c2d47791f13630cb911f24e6b84646984993a544d74cd0b08a88caea2a4849ae172a586b9de31c26a6c8a896a364d71112dc5e9d61b20d93acd752c13e54d512125d8779860c954ce30e30a1246ad9a6938cb2564cc454a98a9a5658c54d5704a5530f12d22dd6b4d52705cd751c658c22ceb5ad3902dd415ac2dc2b8ef18e9c92b12912b5055352c31c34c2756b1522b8b596e998848a58ae0a15d4929532828a847aae91838c42471ad62129589594a1285052b1d62566591a23c116758e32124ad2908aa8291a8e8f8648c30a89593c44a50901fceb2f4579111969c83acb9192a5a8e15154c9a8a11c64aca5a4e1ae2223c432d091422a43f9274aca986184e5272f4eb57c30c2da274d715ea38a68a8a224a527152998615412ea2a49a827c9d4cc2a4b514f29614a849273c52341c16a364659074cc1b29990104fa664ac83972265510a6a2229e26551292404548b919217298a4e0a3a6647cabac61120be27452ac623d270b734c4ac8b0839860ea22cb914a265513c4172a485c85c9923642c65ca329a8b186ca9e3acaca8e2b2a08a39274c51542ca3))))))
(br 97
(br 94
(br 81
(k 7 13 0xa3874996a391358425c651de12eb3887a4e08b47c7784791f0d6938cb46410a7886c8b90d925c752fc42c0e27489114265821243c972045c8952fc17249c9f1ad2b10911e42c4651f11f4acc715910b13950c2fd33246b184895e1722be489162524e5090d91e24244e52949c4649c84e4912524248b43d07)
(k 9 20 0xe60850e613cd9065204550f61cc3647123c4482fc811123f83a4670f65096a28a2242246720e4ac4a9162164ac315091120c2838364319112324a96a151364ba81a50b2148897e242112112348349590ae4a87b1425a9093a49708f015c3d88f3648c92a0712b24a8853a4b51165d802bab24b94289823ca12324a8284974bc9104b9b23042b8910718ce23ca105a9d2838c71ae49842c972e40408fe1c49523212a748b91226b895846c7f35c6088b0d7256488ae23c3a4670bf15f21e2e474a564cc4252f0c547c23e95a321193a44a8b946c15f1fd2b0e94d4364bf44c971425989c8898898d212a25d210838c61f44992718449c8936412a93a222144841a4224610b24a8908fa242429d208f1f4499e20e90d644c8f11624cc110922226e89847a8e49c718848d941c49d1904192a22471a9628e232938afa26222838d60d62324ba5e4895e11312a4892904e5072450914522423c9084a92e508b0848441d4d15509266286214504712421fc93a8a121215690850aaa89391451411c493895aa244423c224714845144988f12e5096a748788e907f2fcb929442c7794707d35c9b83fa5622228e8486ca4649c365310912228c84443651915471087927424891092849512b093839a561b2879221b2388959272245092aac8778286c394b3bd4712e2226b937166182658789c60d94452308949c87a5e2560aa49c710af224878a10d94441a444a1214249c31cac9271c44ad0f26e788142418b30fe23c6910b1ac4a471085224c14841129b851487ab27892912b3044ad0912b2422824483fa124a45c92e1214ac8488925293a26084942348651121c441cd90a191220c3987f0a11a45a9821f444c216899072329f8a88c11b21fc4492149c853a49f))
(br 148
(k 9 20 0x62915356b58849274bcafa262564dc938c13ac838468a58a394626a8989297e4e840a2a21e15345493a264285645dc814ccbf25e4845ac9785ba6a89a1e50ca393f24e1ae44c938a348c4ac4fc5a97e43c939213adab0bf16a584b38a10aa93a2d422cb9109284a32b2839b20909672dd2b1de24216a5789d0c54242a2509434551327e1d24cc1424f9772bd0724609fa425090a133246af90732c2be4d443c92a969593313321e2be14b57d2b35c35d5308b21e5ba261392665ba86266bb84d51359c21e6ba462722664e4b51d283883a7e6cb021d248428c364bf1d21aa2868a8c54852705f9d69b817e4dcb3902484d910a18a2963594210a284a31213050f0851b2978648544811426c8c12b210a09b50ca88b6aaa8a93f3a5075242aa9382b25aa4e29660aa21073acd904e84eaa26c8d518a28452c8985fa0e5a85451325e60a6604d94a508c118a2d52112b20e9f82fd074e5110bf1464fc3654b0d949c4fc2054b18249cb50b50da305390a6912112204b50ea14a428698c13545b4c54845642564e4a32962fd5518234a2045089d534294599aa34a1b4c54251f)
(br 58
(br 166
(k 8 13 0x14224a13e50912464489511593641223c41b2209724845512a285d506909f244a14248c8509922129084490a12120e3ac4595e28cf10b70b71d648c839426c828cd90d92321469c9092264895104f92250972ba8788a3172324289e249c999231421369990b23e4ad4b1ac2445097508593e789314bcd9059047284488c92024a8788b944c142898248d925448ca325e8493a0853649c8658d906b5d43c5394bc364364850d22245791f0d9285210f11724e44f9462422b22bcf144cb5)
(br 175
(k 8 16 0x1422325a9390bf4046490904acbf51c9991b26a17e2cd2325e0d6484484b312a8784ad510a14942ce90890a4aac8b6a621462856142c25450c9c946839b21663ac5f8ef24e578858bf0954ac898b31132bc2bc2dd2b1412c2899071ac14685895a2648c8c9070409b25f9961221235d4d91aa0b5365390d9214498909422bceb09292151c54533262266a08879554e43648512624250936c789c8808a14848c88d892889284f10a14244248c9011192446493932c41cb906915e2b25090a50d714cd0b1714ac9c8a1a6a2e2758484b543c2551b0b52aa4949cb1642426a4b94223a838598cb22607d35d2b17e41d23365811130b307f44c359074ac2855b04aa262849b0359b242831c6b24641c9315e1092a2898d927249c91891a1e17e8391613f36441cf12124e49399618e49c49cbf1751964846a88527212e50a562868786588e9b2285073ad73)
(k 9 16 0x449211723249183488908a8d2224a117232448c509474848cae605097514ab9a4225e989554241424bd59112464122b09592aa84890935147424c909f125224f12bc286ba8b49e22a612543d2f27e27e908a1a8eac8388979594953108caea1028a848d352624e8448a14844c48598d2324849509f09aa324096ab08388c89814942dc9aac2424584b5554d908ca6a1920da2cc6c9422e48c89094742480ab28f88d8d94ccac85fa2a2849094b13322a4849c9093ac32c6ca36a384dd7514714736521296918ef052ca995167454d234dc84a2609ca9650ca99261269188528e0714d48e9393650f1191412aa848a394b2aa6c89b892a8236521052a1211e64a728fae22664d44fc9992f16e2842dc5085ba5e4dd130b749d73093a0241c46c9791320e28509093a267884bd1320e6495e1ae4dc3c5072021222d51912f32420e64a8e6588e89ca5e2369395911b2c29a8939d609f2cc2cca112a13558451d511354649d43c28c4e49541c50c464838bf4fc5552f42cd901fc83a12a088a8d94d44fd3904f4bc52c9788e272155425410d94d4c709a98e4fc284a9a0e50c5dd4126eac8425411722942bc52a4214a2bd0110728c2d4b98e331c41ca151c0b95050905788a93aa09213246c901135284b747d83)))
(br 49
(br 175
(k 8 18 0xb71690bf224a512f3043048c8e90eb0c71213bc6b8bf42c26d0f10f2cc6907497283a9208b23623c4ba262cc9b91917e116779271213acaf0691020712451914a14a8082b8913a42725192128a2bcc90b3304136748951222324096a658a490227c4d96a2bc19c850851366089117217e4bc8593a35e12a32d7f11e65c51d431ae4dc2cd7307c2dc20d3512e12e3f89a91642d1305197227d0711d13512122c4aa2626ea6889a5e2c2a384e84a96a27c2fcb389399644ca342c47442c5f92b4c442d213022aa89a8608513a5b89c9612265aa1e0b513a5f84dd312544ac9892728c909d61252e44e85c97e2550769446c256758bf51c46d3f0929722fd0712143c29635a5e097475130b512a12a4f8a88a3a2a5192542d8b11512a2368392725e43c89a1228e18246c4ad473ac50c958a326216a5fa1623a898a3a1e12b16e59c9b9d612a8784e8c144d355c4d9)
(k 9 18 0xf112b0c14dc4dd1b27e3bd1111332c32d07121524254a584aa364cc254519d641cd91390b944c324af24220ea488892728c2446090a20e74843d2b09546c59d07365530959630c74fc4b874a0e226b7967296d381a4b912a244444c111227e122839b214a2d8898a312a428cb27d0b05790a2d409d2e45aa96524658af1ac32c90889172ac8a52c65b4939312b25a8bb088a725d4912122242bd010bb324950cb2561967584ba0e43ca30484b542c9594520e74a8e19629232c691491d232c8112210a4485d8999ae32c59851a5613a8d9b210b3649597223657a5e0a59b22fc909590d94743645b43c8882250f087a6e2dcd92222bd5304f8a51112dc57a6e898ef06c8a6a568791163c24a428658e90955942549b8e93644dd1146c2228d857ac64c475a661d60eb534d922a958ef51c1d225652c5f9b227c17e6c94328c52c364bf5942a25a8c12144c43051552417e484a316a65a8e0c14cc16a5fa8e2426589f59d0b5c4224514e90b73045649d2321823a43ac26c4e8bf42c4a9370b941c42d2f1a54904e92132409c1068391b11c8986725e25e41d4726e48846c839061d6479825789386b9734fc35c938eb51c106938a8a66305070eb2369c82554720e44d370e30d742c555134bc1e25c8e91825ba2208326e8d94b28628c4f92f04da366b88993f19c858528a341ccb05f91326c44cb709b2cc478b505da4e10b2d4d728e2bc9512728c49c9f15123627c5b8b31163044689143c2c24a89c9252e5070bf12a1d69390b0b31964dd2f0b709b4bd1309515e8d84a8bf41c9d36583))
(br 40
(k 9 16 0x12f0c9254b70c92122051306489524c889760f623244c8b2e49d04a97612a5a8448e9192212608429b26384497216e2748b0d910a2748126c47c24d0f07b41c938499de1dea382e4d92122541fc9d09d1b2649020ef2463d98e0893644244e8852224a8b92dca30892025148916a2751f08f106254519223c41d2488f1444424b9083a1240820c91109204cb10a52847c4fd2f0ef18a498d61b20fa5c8a510a5b85d13716e89860a422024a8899d259824d1321612b12b15ca32ee272296ac941141424365452dc52c908d91ae1825b9660e9484848b72951f046c9323e9c94313929a364a4a664ac4cca197748d0f02d82b90a23ca502d8ae598529963643642548515132c8c93a0c92545f84096a17e5285291212a8caee23644c659361b2182888a52dd37085222272214b990f2924d84293a17e2745a848c9893a2d4a336410a8f874a225289887494a65a8eb885283044d97213a59895146a486b90708b2dc4d8eb052881424448e911532460aca13641cb507496a41d490c11d2599261260d25c8910b726c49428cb90ca214810a32925a84d81a49b2e4478a331c29a4e848a8a214274b90811265a9666c84a86b9462343644886c96a3a481081122528b332d5f)
(k 8 15 0x89194648d50af314224b9272579822cc55172134224748ca04a544c52441b2b48c511204a34881284304304305215a49c9191122e4788909b23e808a6c8c9212122749422726283e8349421363298211f1b2284b718a44a8a018a12204551420d90f615e3485d102d29224a8146488c91124e42252131415e3648916628c628b907b16628c5c9222a82a86935409f484d51022e4788911b23e81a4af212284a89211b24aaea0aa12742442545082488408c20aa448b902ab4a5153908128a094f10e92129094a0a624c43c7b09f1192cc0ae3492a1043a44d0c20f65c9220d2122748c11945287482dc730c213c488748922e48308792a3d94223e254890a11211b224c508d63024849386ca222244892a222898358731a6194a3204b5))))))
(br 91
(br 94
(br 117
(k 8 19 0x1651331ec28d532fc1ec29c6738c254bb13e12a4ccd7147242079266358950cc4cc6357c2a4a314e242718b327c304848afa62b2857c89172a085186c9164244a89b9092a29084848b09997e3983a94614c1cca888b1465385393942418ce31e41e4c154d2b12114e24c19cb314738c484b993735d1b09aae61262425989094652d4f14722454c538a8ab29585352135c364908939353c4bf43c282554751412226b81ac4c9354ac5998329e29e284930991944493e0f1212a69355944d50f07f13726a87859aaa35621ec197e0ea718988b329625c2388927c12a299760e24445c838952224d754c2ae57c9393527c544989ae1722a460a8224287ad6898498a5a262966b8a712a09f52ca31110753c42e5312fc5c438d471ae2266c85497e2ed2111325d0b)
(k 9 17 0x4844e4a28a8a220bb3a5212d4428a284aa721c64c9e214749c7895224e1de152264499c68d847ca934c49d592bc38c4a8a5216988748f7097151266419462644c48b11216612e224989b21b222c7915295844a365c825495846d5329c28a9092b24e43c832ec1820a11cc3aa5e5052b2cc2829590f2962568d897a3e11f20c87aa669a1211625424d330548988f2544930ad92720c8b42c23258425490aa61ccb99168d8909091212944f89534c13e6c8849322e4b335c4a4648d71311114945ad33182889331335ad2b26a9b88b2be55c1929094644529052ad635d2718b1215ac94b064f84f92712757c49d291a4364789090d95656512717524eac9292121924c41f4a128c5551128a978448449523c41ccc10e31a4254c9222a081f41f5210e94449ab025043c49094a4c41f5450c914a1d2398399b22a8ab898a4e2ae458d215234c55c939166ba162122622cc4c48324c6b84ba562967182b82a8fe38c7b9462aa3a420c7314a35d0b09f0af24c5149aa1e09f1c48490f0831e4508bf28c1a4399921666b8e31ec2226c8888a910f09335cd91925f8e90bf0fab98b98c14c43dc57c87ab61fd2b0b31ae2fc485571214fd611730fa1ae1fd2b0d91aeb08690931cc7110b2824491608793e294518879263e8648f12540fa2994214211c23650a9e242528ef1352528785495e1526b8a2ace17315d2720c0fe12a458a69b976a987884ac6b0e21521162a642d2b1e4831321091d44549f15143c7d28c0aa2626ca56598892e513))
(br 148
(k 9 15 0x978d92e4698d74ac54d4b43c11d3045acd91a6959273dc2bc6b90912f11d5ac5c8b594635ca9a5610915325cd352d1f0f71b20f725ea78a7aee5c86c83d9724d8a510f35c365311a699828414284a1e4452b2665d81cc3e8508a9294424548a54e4908a395e14752d2747c4d93325e7185798f16623a3689393e5793614645835853d41604a69612a2c0a66296a192617e2664984db06ab8c486909b16955d1d36427d110c11b218c508a322295852caf0c9454938a08aa52c4bb02909515049b4c44c47b10f2ec2ed37098ac22fc71a9626e29698a56ab852d690bf22cada3e26e888126b09162ae5f89a9611522fc498f60f2958a593726c8a9b2a98405091824841a6c089b181354a109094b47ca89331364988f890a02304850499121c63bcb91424c4a31ec24c424e327c1ecb30a34ac4ac9885f9264584286d07310a4f860901192354a10c122c9b55c584214bf1534ac4d47b0a323454c599362aa24e9ab126cad622a1a6b4825caf10123a4ac5d90f3042bd870d50d745457a12ab91123e0634249385da666ca5e898b78ab8a59b2a384286cab22966cca114b444a986c9152225fabe146222a58bf10a29628c18c9b17e6ca4e14249c3048a9b29082ccd94dc0852cc304bf364908298b328455ca315314f52cad926878448b91425ac8780d65784f98235d5f30e2fc8792763c2a65081ad5f116c1898ad61824289989715f4c49355c54499a221521664542cc9354c4844dd0f22cd944ceb)
(br 76
(k 9 17 0x17221e6b9090c14748882952f0a7a5e848b90d91114bcd70d93dc47421478aca25e4e451cc74442cca106b96a5784e52f1ee2bc52cd721249cd926d1b11d1ae5184a85c85c92f53c5296625e2728d96511f3654511128c3dc6c8a8a1e2968f88fa562021667b91109b25495a361ee51a3a49d3312f10147c1cc459b228453422d514442d417e7890a16a13e474aa9824bd1113316a5782cd3325e6c93611613c26c5f0c60ae1b2458f71cc3faa61b226c2be8e84da9a99854a6a418508af0a14d44d4d90f14748f911080a3a53488888a5e9994628a78ad2979592a24546b23e28a212a6a3644426ca294327e10f13d1b47446c648c12029a88091f222459268984fc8b2561262fc24d1d1065147d24e1e25c82fcf1294116419ae266116a28b906ca66898365331823c44cd454744cc518d922693936858294a28a291126d1b21614a11131c9b49c23a52a3e0e61a4508a6926848608f1212898a591d25e579c627243cab8b9a660f12c2565570c4aae534c11574648511d11d17eab9272562d844c6089340451c18242a3a10a9f842a664d4f1212b28a891d15149c4cd3f06ba668d8474a9abe182a3a5614a13624cb54e51106093544c9b95e1133048894204d9ae29c5489a966a59591111152ccbf059951474458b8a6a42d13364eb)
(br 58
(br 166
(k 7 14 0x2943c4a12a210a364648aa598a11423ca62464a086c972285252aa889011925a41b2459e24e81c64f8b318a224850788a1214a54840f24e8b91122846ca120d71e24e80f234d594846c8f12848484489d324274889091924a81d64f8f22748989c8a88eb1366c8a2424274f11425caea04f89fa2249c759311e2ac9424e48c83ac9f364b5)
(k 9 16 0x8a89d1b24941a4f10509b2455355a48082e42d4d9555110c94845a575121109135364859ae284888848b513516a284d91353253112f1b24246489faa62029a91144c2251d5841d60eb51d2b226508af12147c1762bd351d66c86c8f11d6b58939132122e44c4899b29787591344426c8083989b4845284d9e22ae364eb1114c426a78898a2a4fcb942d590c514a2a623e529e21e4224a9a024442d4bb8893644443ac545135646c94227240414a429e21126c8a15ac236578759421d6284d951c224226ac8f1284989192220b22d4448a13650b09893a2344486c942424710d922a23644caf13622a6b93113a0e351d09325710a516a2743c4d71921665c86988b1668984248084e9922d5411411929084f851972254f12bc1e2485412948a9252248c9510f156485062a8209d242a0884a7264844844a827893524c274254711592145a83ad391e5110892424d428e4fc9b9134855908516a275010164bb484a8a221e25c90919250842d2526a4cc24e5185f9d626c999722ec22d1b16132427cb50ef0ef42ca11111d6598459110458935453525e899b2c184ac7b9b20f1444648a10c725e13a598a13651b0648c71de3dc878959b24d91608486ca3a4451b1ee43c9b1ae4983dcd928c1ac895cc8d992498b906a8c92bc9b04b8d629657aae0bf3c48513126a508958f1172888b30931e21721127895e4448b059a6a22c2e445a221462cd1d365130c7046d391e4b911211613e4d897135274599b215b14c6b86b9391ac9b86ca66578448d72221aa898d924c16a6a942758448809212124d4a134d5f))
(br 49
(k 9 18 0x5a89d11b1d628e448a393a6c84d8d725427449aca16c5282a64dd1d2626c8892b21b22623dcc159423a44a824286c8c108d982a395e0eb4ac364a3a3688890889a36484a924e4c449ce91e2304af09d2e41e4608899728888991212b1f43a49593a1365a8893642a42bcc11134048886b9b21b24ad3121425675899875a566c8b2a362ca718758e3445470b309d46c758890f727e2828d93324c26649aca0d73c48c9310eb304595131132568090ab581e49317209d364548fa126b283e95e1524a8898e32ca448a794524e56498919131304578d90893c4854bd4d089a361e29388d8eb14f44c9309992626e27e8d9271c657aa6236a38404851450e32bd1b0af136898849131ae49a5e13f44c9b91b1de51c49d2f4440a92fceb08895326d1b09b146978979662a62a497a266cb0609b3c43c51b0a94048c8b39730b98d21923e8a98c926c6ba26116518a99662366992614b08d9521f44a926898214c11724d8899a6578215011e2119214890933045c82e49b26e35caf3ac24e9c8f10bf30459824cb501a48506b47569304304b90b93c51314b3bc29c10660832a261e48513a13a5c8a512a8da2217e1362e475879106225331110891361951d25e8985185489d2cc26c2fc9d09d2e45a8a93ad2b02590f1064d8a7084a1e4e84999213a5c8b50eb2a51b3655f)
(k 9 15 0x194578b90c13544e45c4f13146c9121923e827cd91723a48487913e228909aa3e80d26093e629422a41f444850a8a5284983246b8d25483c9424440831a42e8d748444c1eceb05d46d010af1261d21a6508d23c9115d4136648aa4a8638608a127c114830c7224224a507914a3287492a1425481d66082bd211e23ac989424f83c98e44435c951523496a1092a4274b909510122ca50c91525183c84e8fa2d42d47894a255110a09a628c9091212a26c4e8b51d6139254a28b52a498809b46c8992a648a9112849260a31d63e87b8a32cc4189308b0fa4d8891522d4d90d906b981226565210b3294789524441e4549824048507890a0eb2744488d0eb29c4d4b33641e460a221e23a46492a0f1224608c908491a2745a9b24d813a99a161d21b29995344c43ceb28628aa0875a721153249c8b54c44c50924c3c41e511295710748b91e2899390b5172998898899722551b0b50a714a26c4e972254eb1091662664d8ef1ae1332a46085aa022a66489093155d1313923623299a1e23634c5988997326c44d574bc35c74a224983c57928a758f12ca152a09516a42a4c0a32152609311475642aeaca022b28890a0a291a4d88511144c498b512b11144c26c59a364e89594612b2746084488d1132748b16a75844d212a4d957c51))))))
(br 133
(br 49
(br 94
(k 8 17 0xd91e216924e28aa8941145282b18a2a9e748939693c424274a2252849c58ca598e13e4a88e24c2546714a28c23cc759c9108f25c5f8a74c412b122788a787baa2998988711328a94620c292b1a8a11e22d272e43dc648789a632c2fc3f94604988b57c224d33dc8893127c28c4585448f49c2449f11c49c698cb0a791e14c5f94665c22d8715c1464889f14a2fc5c92e89891889827c4ba56a992722c27c7b08b13e12e909061452a49397e2ea24eb4945122698548bb29c1d2464b522a0fa90891192658a28d90e919290848a2a2a24c8a7152499ae06709912e25425cb50939e2529065f8911260b92fc9394624e20e14141c88a96418e30471c69091327c5d82544f9133649084591b2a44c4b935ceb)
(k 9 17 0x101069234bf18e18e4f95235426c9d14524a4c43c4c72a234ca51011225186086b9d2464bb08a99218e5283dc9123a3acc10c118e548b390725e5d9262e40d73244a9520a92624bca73544f88d26cc104a892952648484c13544e97e1255a4305451521d28a84f9e25c83c426cc127c4a8891025a88c9320bf3ac23a5f9362ec468484c10bb26c9f08d13227c5d9ae4289080f24d94e28c6389d4c431ceb1312d426c759761926b926a4828cc91310a2b066497626447429c4d9922344c89289929a9388e92727c8998224e23a49913102132488d72d42441d2af97e2d440499294cb08ca7e27e9592f26628e1329392f27ea4835cb913f29c4c87585ca4e24c9d09d32c29e25d3f2360d727c40a4e12a27c4d8734ccb55440bf49c9d5a414a4bc990bf2d42fc5a98e2ec2fcb93c429a1265a9d29086a827d271321769793614e4bc910bf3ac27d1307909f57d3104d96a2346a9512e4c144430618eaf88f12225cb912a10a548258a917651826c49c1f43293510a8e94624e4cceb2fc4885f9ae304990a29ae0ca23c9b0e628c26ccb2d411d2fca31762a4930d7092abe49c9b2625c41c43985f902224549462b24c4911322746099217635c49c549923043ac399271ae5a85143dd2541c958530d61ee59c958998f741c9b12723c5147b9de35cb927cd9))
(br 94
(br 79
(k 8 13 0x518a896901c4853a454a8a1527894a048a7e0ce8a9274bc4cc8a92728c1c64892752c90a6224e48ca18730a08f153c4894622a22d312e4484a583c4a30f1262a992e035a42af85092e7487487492e88890931152938908449920d652c348733a414cf13dc28a458a79e25ca2622a22c7d0e22d92325444890916242419b22d42a2499112442148a89132c24422ca2a42548989a66b892927050488a0ea59060d6254a7099a224c4459ae1e27182b8e307911224a514c114524a5494e0d9222224a88f26ba4222255c9388917289825d131c641c9192728ceb)
(k 9 17 0xa311e488489921d65d85d94a17228c324bf44c2d4539aea98b91333ac898d70d75242a43c47494a2e42e4a350454d270bb0d935c1fd131729a87796714b49d31123146122324970c92fc34cd70c929c48cbb09d8f04b94632c3246b97e29c3bcbb09e0914c45c8d731d2f083a6652ca79490914d42941965297624464a8a1422953114506c92a5a89114a264d70e917e5caee0d748c13c8316322c0911065ca9e14e939462a62964cc531461ac2ec833ac2ce538a314a0ea909c6a382ec47ceb48c4b86b9a638c3ac958a58eb4c4939460a935c5087494e28c52c508a72422fd31266519111e21ecb183c4a320c28d3128a5c88b1122a4bf0f211617e54a42122638971761061063f89728ceb51c29c264459d625c2c2464d70d70d2909521761c653a4e176509310f12221e2459722457705f9ae4ac44849ca2952264f10f14c41e51101c4f128cb914f121146939450bb112429d25285388a9270e6518a281cc95a9e5186b13311641972256698338912925149899613154c959230e614a998d335c28e988d70d748c998548a518e25c6b8a3484eb57c4b05da8a4841c698859d3125c91053a62a78328cb17e1222ec7f11e8984cca295212e9089094e454d70d90a32445d8d7242759261461d228e4ac2aaa2aee4444b0e31cc0e6a29e22a64c4518e953ca503c4a754c294e31a628d2709394624e55cbb17e14a28c3a86c9220a9946398913249744c2260833644ac489e24554f09584a2a52728cb90d917217e22c670a70eab885f88b0a714f4cc28d4351c2fc908932269f90614b31c4b92214e5d9d60e929420ca919626420cbf11322c2a4931211264c4978e929653849969292224d335c57))
(br 58
(k 9 17 0x17e3141b4990a30bf2645d87898a4586596a22a1111b4b52426a86c99213a2425a8f12941725083c8a88b52645ca221e28f8789963242642fcb53648104c84c8f25a8468519325c89d22a484264d919263826cc505a98a4842d4d3444214bb07898a45412234d592d4a111509398a7899614117517549c9f94b2d5112d22748a9512e416c9182d87313324e5192f05b05326cf707911c05b26cf71acb910709b23cc70b935c659b24f82aa17e565512d42a25a9725a51105298a1325384f8992d41728897634c47cbf1967884f8c71422943c4c52d214a5f95140432d1511f222285210a12426482245d841a564cceb24e4745aa0e35c9f12e32c2ecc717e14264835cbf264d915c1228888c89388527ca08a12625a85a8cb18a2fcb4a024546484a85c91f31c31c31cb52646584c4b51112e441cbb18e32c9f3c42b2788a10c5142ab8c91590f22fd114842460f220c9b22622c5197213e5d89917e324d91ec26232c5f94e14e648a113a2223c4bb0988a12ecd908513a544a50aa9e24d4a683c489504475210f146432d3113f2264cc9793144427cd92d493)
(br 76
(k 8 16 0x54c4f25626677936136444811b223e549065f8730a938c4b8444bf22c0f2292998d926cc712b0c918e999151d628e28e53a4e24e979460eb304348c50b60a931420cb5113304850c5097a4e44cc10b52e5110a592f304639b24f810229c2fc4898e20252a4e07d2fc5a8a518e8e85a9ae1824f89644ccb0690b52a28885a8bf182428d911f22217e788a5a9216aa884a8a313e2a4459b2758519421012946b89f32c4443048f85198e284659e2524e315c49c13ea6a9e2aa4bc7189789f44d452320d9202445271165454b09f2a60a749ca31c646449d4551c5149791912f535230418a31c6938519d6455490898899364f8ef042852a2244c4f1de5f8518a48d9222b38ef31c2fc4f9969984885146ca3e7585fa2635c2fccb11f2e42e4a14d47b13f3c557474a888ea3653c8aa6a0953ac29d4b17e918758cb4cc52c7b8bf51418e2fd1d26c3dc5fa2617e9785a85f9e2544a51350808d92a53335c93)
(k 9 16 0x1a61226092628c22626c759265a8608b5152364509762e418a508748a11725a8524136a496a3496530418a548b91222545b060a2626c758639ae4982442a89b2ec4a87596a31c2863597235cd905d182314cb27c09347d211421521e50111f3a43a5111962e4a50899313241e23649d0f13146091a1763244e86494e2d47b0eb0eb0eb1d25389d4d44d84da661462fd131114c4274d724c2a42ec5a8a88e924288863a3e528d919604843c8965298e32c69074a222146c83c9964081e4c509094535c528a29a654848cbb1a64e85498222212269883a465a926a686988e946324202528cb0a52ec4657109d0891d25391a3257709163c176528a34bd830a90831a622c444a329421418a539a61cc458c70a928c8d0c7364294cb069324172538851461826c85c95216a528294a717e28c29c5284794663a2218a1722946c9492fc4290214e294cb04e8b909b2a549146364c912c5aa0216a788e91b222a6486494613644cbf167274474474b52266087894a0c50852c2304c7474898909ae28a649520a52fc60aa219230429cbf22c9357c51)))))
(br 79
(br 145
(k 9 18 0x550555444c424c658aa84844cc1152284f11512122a43d095364314548c11071aea99271961d66ca8a0812844188f0e9254488348d91e423c670af194b50a112a2cc628629720fa788408758d2364b51131723acc15d432c0f2a88a91313054b0758b91463c9b21921c5150690aa49c628b50fa24e528418eb24e5785a88935d2107592b176ab9270bb4dc3045099689828cb91072ec6585c8b535c34c6594a7485c8a90a915e2845aa963042d4d90c94542126291516a35d210304931522a250aae60465a261ae2e42e51514a7485a948285290a724c598af55c5d8488a12e42858119684848a320bb18a2265c9290b9285514442d462a4214e212578bb19618a8c85196a1ae28cb93c41070eb35cb90532d4454ef28c454b31761422cccb364750a9060b1e3245d95e0a32e444cc1192ce8b28b29d6348648c760435c930b92122bc6b851a0e38c35c4a88328618e719d6a486088b17624c95ae61512265c88998224e74844cb93c41e474a428885192b0b352c458930a71662e4bb0d73acd90488c92bc274759762cc41cc10eb24e4a87494a658c603e95e3accb0eb29c5482544495e5184a8a32262bc5088f2d415e51972226354a28c51ae4246c82b99659842913142324888af1967193229e26e2569892744c31c539c60aa8884254b41c5c8989092ea1ae898988711122a5213ac3ac5292717219689864854a426b9191273a432d3720eb982ea83ae61225d50917344c7593128c50428d4b17621228ceb1c60c11e275aea14a4ac5d4b091129c658af1ae28c3ace34842ec65a5e21274a8e15322229c152538d72a249d2109328625653a96758a30a30a349d070a72ccd91751510a33646094552c1ec8aa5e21e2966b88891905b28d2728aad8519d21271ed133bcbd)
(br 175
(k 9 20 0x4d835d571a6998988c10c1136a584d98a2f4195464514b90930c13651d0d91729886bab6999662625185e9167b8a18b3a6628c4594b43c1d25988b13628c93a5641c0c6212c189352c2f4a31826582e418c534441226b97a14639828d2720c5085980971cca307f1523ea56146b083c8ca1ae418892f44446906096656caf095aae5080c156d330e6b08628ca14d3145e9122521d42a8bd0ca17ab091152c931ac2fe28c595272f42f4a109097a8885eaae0a93142f48924c24eb995730431431431489089304932bc24c578890935cc9599217a2bcb922c2ce988a0a661720af2e4f76043dd650a115e93824d330a7a664c4ada4e888908b28d69b84c84bc88b36222b58c94dc445275cc5ac1424acc116a142544c51929b8932960b8982a59eeab9361012a2484264f12cc3c4a321226c242b08358a13c418c6516142460d33136578429111113c4848789465e8a28b99572bc4b82392226c444673040bd1fc35b7e939968981d4d917a242254524baa9628c888136a4b06c9860cd95ac8316b05735c47ae654c2426b8c61826582f52114b35c2e6608b91964d86c8a11964aa661662b24546593927e17a639425c84597a26c65ab2b994b01365c8bd63caba9618265a6607f2f52103f8ab8d6d9860a4259865c571ae49ca30cc2a299855d331ae3c88b0e632c1429985e95230521060a425986c8b317a5189614e15c2cc518519723f851916a9844465cb38d62ea6b9720a948422d531462425997a1462cccb121304634ac28614750cbd2e6419530e61824985e9662426a820ca58f22ae5997217251a1e09383aa564a4d914b1a45097224c1e4c712a32c222939432824543c48aa6a2b29497a0f24acc141c18299863c6b2f4445730b95942e4222c79823382f52732c2e426cc165c1c45e8499962a493aae0631accb8a926a32cab92e14a2f45485e96a1115d4ab972224d744ceb)
(br 163
(k 8 15 0x51973242778b990f49c9b90708495e43c5088790a16343c5794b4bc41d111312f441d3338c958a589c8d92568e8e307d4cca29963dc0bd4cc2244d9ae54d4b17353c53d5906c951202aca860b9a862226390617a6b86086326c2f4cb0632ed210cb08353ca30548993644c8cb20c5cc65a864a42ece30b928c3305e9c624e18e7190629699841a86258238a71ae28c71aa60b39726c8d715124e41a422967187192a28c6b97a2ec38ccb18d2b0a713912a0a797a418bb485430b928c4845d8a138d0f0a30f14d455caca564cc2bc132608f22d42a2a697216a5189a97aa583c4cb17a4a85048791128d2941ceb)
(k 9 19 0x5c90910956c4d84da9650c49c9b9432ec0a2a9a4da864acd3025a1234ca70ad9570ab9425d85d89b2bc3184dcbb5cc95a9a15e2d4598bb07895e5c8aba123a8b0884a9a49c4d9962121368088090932c5184d8cb3c4990d324e2122828a99619643ca093755d290f11324a51110f03525c938d70b32e49b9112f51317329255c5e8b291113f55d1338c3043045b12e2ea2b6ab893ae6445131331764d86ba96226a18a4826cada9252d4d1391694246b9272f452d1134c444539212ae719de1661312865985a936166509720e65185e9ae2ca52449cbd34c2cc2cd730d335c272698b956c2cca34ccf706c972508712f429d0f5443dd350bd172444c54ac4dc7b02585b1429597312b43d4b055c5b29d4312b26c3dcef0364b91374248ea1e0bd1ccf7095a1e9397614909b445270c61494a50f2565c4584b992b1427b8978284af22235c4da4e4ac29293a1ea687b90f1d44bc244a312a52c9b9330a5137424f7256212244d709392f4250f2f4d320e29623a83884a1e20e9988792e4ace30c2a961369587b0751574a411cbd2ec2ec8b0bb60c52c22cbd08f1de17650d0f2d60fe9b8bf88f26e45838cd289331477a96ab8ae0549c62ec472a20bb26c409314dc77b4e11130423c2397660d671110652564c4bd15e15b5341fd1107f14b55d2919b26ec193611e2b8ab9291634442528896566c55d0f2e60ca5e9769384a44fd6116c458b0a9611e2a29894b24eb982d912106958958bb4dcf704dd2b29e3dc778890a656c5b0531ec18a2f49320c55c8883292b1ee5e9460b51ece30629c64592e1160c5152498bd5cc2f5610652cc44845a566ba2611e38c2ec5c828cbb36429e23d2108f44cc149c52c8783c9824fc9389929c35497049ca32e4899ae09992936488972254578c141c25c21e9094e44c52cd727e4cc35d270609111e41721e4470471f4a341cbd3ad53))))
(br 73
(br 151
(k 9 16 0x38cb31960be2bc5ccbb44c7790f015e2d9368991b1c643c28a8d8ef23e50c4c4e334c6711321e38c6597e1312121828e9662fc474628bf1927788482951b24498852a3a6590f0cb0533145494f0bd18a57846d4f2cc2f4890cb2fd1311d29632c2bd1b34c970a59a623a7194f262a587b2129186993608ea96719660e3474918524d34250f08e90947c4d9962be56ca988fa961b29a869a9e1111d53110f2f421eb3a8a8d94e1de1e271844453cc11b23251b4c42cd0f0afa36b19011922ed312864cc4c4e321e4d857cef0b31968f858c878a7a962647789b60ce31831de53c1554449b1ab3bc65abe8d88fa528e804c936778cb14d2cc3314e25c91a3623687943424c70cb27255426d1d0cb14f474c12362bc46c26cc108d232659663241095cc4d9de2cc659767b82bcd304cad65986b05e9662fc8fa660752cc146919de43c2bcd356c34c7b9360b643c6986715e2fc34c34d0f54c5cd2305f3dcbb07b92e6585d83292a2f42a4890789095cc5498a1b22f4b30b30be658468c52fd131231211a643c31ccb1d434d7d52cd7)
(br 169
(k 9 19 0x13f1d60ea3252326628a34c8f90943c1c68393359c166918d346c3ac29d1b25c32462a2621e47c91aae1663243646497e23e6991b3dc5d894851a461128989997614b47cd305f2cc0c68997e6b88f9570f69f9761fcb3a2627ea78ef0898eb4d49093943c4d8d30a68fe25d1f35c8d8a78d71de1fc478971352fc2cc5f8d747c9f859a6617e35cd33dc2465789b23635c5fa0e0f63bc48d0f09a93943ceb14b47c4d82d9a653b1e0919d63bcb394e296578975d4af2f4eb0893245989a98b2525f829a96898d32660a70c52bceb48c2cc9b35c2ce2ce52c9fa225389896644d1b01cc8b13f2521513143fa626b89b44c7794326614e52d2355c17329e608a546c0c946caf0bd2cc3245992e1126b82786c8fe5fa2634cf711d2362fc9a84248b48d0757c0ea8d85b24604c9068e9351214c49f8b3a9638c604d325224223a3a8831223a464a4647ca70a71de47c879332625f87181ecd30a52fc59a3e1d216690a362367592e0bd3ac5d86992343c48cbf12352c48c5787f17e17d330d30bf22d1f20e6b82f429420c4895e5da362fc6b93f0bf52c53cd30bf2665cc8da3e41cf75dc2cc1a4c51920d33dcbb0a518a324d70d9192314950c119215229c2a4749762ccd708798a57c44cbb55c5f844cb317e34c5d9ee1573042ec5f8d31ae4e85f8c528c5a8116749ae2cc6285faae5288d9311d64e4a75c4510a30d75350711302f9eea793f11b17eaf8759ae11369d0f20e3184fd2311d2269a88ea724cc8d8918c12267586283d97e6b93208998a2fcd70d743c1a66b90947c3148791f0bf23e9185191215e192899c622675aae1c617e8f8eb29c544a588b17629e999ee1c683a520c90af166ab8bf10613155c9a9291065da261ee998598698b35dc484bb46c44d0f10f29c29675a0e13522ca88a8a522a41a645a3e4cc8386990943cd72f457)
(k 9 20 0xc917b2ae28ceb10f1f457853ca32441f48785d9d663857a0e44c2345191105f9668f83d9de41c5eca0aae6b8468af1d60a7a3a3483a8fa1d2488908a7a967585f94a16347484a1e63863853a1e47ca30b09d62345da261d6ba8bf4fcad8ef16b1555d4a695b47c4c434d7d52c3bc46aa22b64d50f14115b43ca335c3ac53c52ceb15e719130c71662fc5785f35c3faae0a35049a93328a09e15e58c632ec4746b99683b1e14f2cc458af11109131c57a3616631c6716332c29e539d655c8986586288e98e75831ceb262c48889313545f9ae29632d0757c2265d8898a324444cc90c743c425070a903c98e518b335c2363ac45abe0bb35d9515f1ae0f2254eb14629a8798e1d629a6b8a769c57c6ba0e109534534eb10f23a89aae14e222628c90bb2743a4448d9131324459460c53acb50909123c48894ab88a22e218e8793f0eb57cd38659ae176838c6212296a78af1213ac4849f94b2a26b84e9d22ae50c176aba8289884a0e9485f864ac23041ae4a8cb2262fc6114b1d225848857a6a4cca31654443641c5511612e2545091513c4525114749915c364538848e6132578a50598f62ecd707314a35c4ca8a18255d311212967584d4999493a455d2107191b50c9fa124c47583c8e935c29c6b90f2aea585da0e18e1c635d212ea20e4594b1d210f484b311b1d235cef6ac4b0bb0e9242464549662b6778548a50e91f4489310b30d93bd1d0cb35c484eb31c15c2ecbf1d62cc65847c7f0be6baae17652d0718421e908d70b312a2a442529144254789211d40bb4a5090ea364bf0d714a424e923435c9f82ed3f2927585e48ca7e132a4a3a1d2a093144577)))
(br 145
(br 49
(k 9 17 0x32c274b31962fce9071113244b544444842952196a28f1028c9120e57ccb4243c4b9084966166608979ae1c6579131163ac2227497218e2bc6c9461821514cc214eb08549d110758518f63e8a29ae20c4dcb31166c8ba9090eb3646907b1113ac4595e5f83090928a26e3d85386949c35d6507f4bc4bca308394728c5985194e8e87484ea12514a532c990cb10a51429c5793a14614e4e98e226598888f1212528529762920eb2fcaf09510a6c9520d22bc4c8579d632c5d83e922274244639666083ac609090a7364bf25e3a436457a262ccb92341522c6214c1132a48418a711e28c4a8b514a1824c85d922578519132e41465c853982889aa14e09d2fc57865a425d849c57a0e51851a261762bc898a322c32d490539967199211e28c5bc2cd6329e4dc538b9107226518f60a349c38c8395e13328cc70a318e3f8748a32eca983f8b315e1225d9ae10224e8393f0e353c7793129d8f05394610928c49c8b11e20e35c7b54c20e51975594348748a3504242938a538c294cb01fca51525f85f95e152ba8528a9484519d6a3810a5186492a23c450af20c6983f92711b256538759ae41d530a514665abe17232c32c7b07f13335cb30e30d72ecaf05792a264718cb1725389394712143ca34bcbd)
(br 94
(k 8 17 0x4845f8d324e38c2fcb312714e4a8e92265043a4b91071d644ca31272ec758d714a638518d72fc338939072364785f95e0e31d61d94e14e08e519de14e28cb307494b1de538af0eb2fc56c8f8eb1766b9570a341d5308397620e578bf0d72cc444a70955045c85f884a0e5184ec7828c28d072ea23c5fa12514578579752423bc5f91b53c2b6519752ca938d712715152c544bf0d748420c6b8bf31428c5f952758908bf38c29475996a3834cbf0670af28eba81d48b2a6538a9a960a92fc6b98e7585f863a96658bb06b97e598538584a73ac324af0c935d210b309535c659d2bb8658539c62fc698424a728c29caf08f9ae2ec264a7111292aa90f2cd2f)
(k 9 17 0x23c3a4448b92945482ccd51d2508ba88494a4a8598c117228816a8894a144a30cb14251478a5ea68658a314e648598a72342e43ac51854caba2a899764843ac5ca8e1b251c62a121423a45485c96a1132ed212942848f9490bb3650f0a5212364d708a9092e454857a4222a484a1354116578e3131172284454af2422a4a308b32cc94a418e31465a122d4909292320852945a91215e2cc51852a225c8d91090a52cc5c8d912a5084889d1092bc658578bf3642ea9aa2a6482bd091312e48884aaa22325a898942142909aa3a82cd4b14b2544d451aea1ae424a89072fc2e45f8539332cce90e95142fc4a82bd8b1b2212ad94620e4585f9960d928ce90a721e55c8f89511b4dc47cbf2cc2fce369c2525453526e898658849660eb3648897e078aea9a9462a4a71092fc28cc712722c5785f8a33ac5991b1dea589b84dc81424778d92522c29aa2616a0ca598c917e32ce915c31c599090b3252424a89111165f823a9aaea514e30a79d63bc8da9612a296364c7166658a28cb16a294548c91722fce95dc1d64a460d5b28c718cb127129222758759c62ea4448b0c732cbf1271d61d64252912932d4b05a94631c5c8a93a54704f0d72543c859a260d72cc8897e23a2cca70a12924447894614e2cccb4bc99)))
(k 9 16 0x1e22e4809090bb3640be7b85c9ae04f18c7198e1423385497e0ce35c32cf72bc46c7194ec18508848da3645485513a24242844d3349455c848af1b22265ca2a948698c505991f196a682a92a168a907507546cc70a91022cd290910ea142849de0ef444444bf11134c17e548a72bc658c65285d85783a97628c2669291518a94a260af1d51b14d13629c26d2938cc90c716cb98c115e43c9b897135166202a297e898f70bf10944cef017cbf05fa4e2386744c7794b1ee4d85082cc5398e6c91f05a8b3555110b32bc4b859a268d84b97317e56c8c94b0633dccb043cc126c3c49c8c14748d9450bf44c659c64c832c3248797e2cc6ba2629e32d4b02ba264dc3bd271372e6a98f721e5d85285da122e49385994b35c4dc5d8a911257859a1e09b9762b92715eb98938af44c6389746c1765088912e15e0a114c8c92e2cc5d9220b32bc5189517e9c85fa1e12e254529ae6984c4899220fe236639452945386738cbd))))))))))
(br 123
(br 132
(br 149
(br 85
(k 9 19 0x5b17513a6c88a85097a1023a8f528c5487a8a948458c5eac611c5f8b71cc58ccb0a097a2a4458ef5cc5cca396335c23458ca2a821968e9660fa2cc51ca12763d47785e9ae23a504cb34c11c1a62b88a8fe544b31dea9822c1cc672cc15cd704721d230ef0a12f4658d7115282142468a09ea59825cd30570baa82599171cc2444b84b8811cc5b5cc23234c9ca2e22e5993b0b3505630b705b0e647c9707327d5309f06735c5f8a948c2dc11d231a617a598d522c16c458a11ae1522046b0e60d64f94610ad605ba3a4656b048ae69d8658bd1b21d2a0a1651c364648cf08d3045f8bd2322a52308c951152234acad61515b496941152515232cd3f08b0304653a42dcb30c11d44a9b2122262648c10bf0e92e4d94ec29e5985ca2e4ec5b8598d61f45046ab3a7a83a428d31254274b332c2cc4a8328953a44484f8b32164897a2a63648e89fa4617aa48a788b152152a9a5a0c0aeaa99512c2282a7a160a91165e8d951c28e5e8a92467a8488a332cd718c2462da8f8d3276a284f8aba2a22a4693d2842cccb15204f8fa13e44881514bd11f35433c4e49f1a62a65b9411aa32c2844e4892f4549ea9483589f10e13d3d42f44aaca2a28a898a760fa5092213e21c4925a1223d41f49f10e2a42444397a16e5094612a2841f4f54840e6194a78fa4ec35c989ea10650a8a5d81b25c8cf1a62ec8b02c97234c22cbb29c25a5d92a0911464a92732c1fc6993619616cbf0b723e284418bb17e7784880ae488e61f4508810fe0e6459a61ea468398d90730fa2549094122cb709d26cb305b8b317e8f9520b315c838a70e914547d4110759415c7893d25a5050b2f4a5)
(br 133
(k 8 15 0x2a4bb1231175f4c117e22e2e4d521cbb1722fca50439725b89d1173241065b9172a41e22d957146204994b40c945c45cd317618a4d93e0e65b8969571023a85c8f113a2046090e5085f8b7176b883983996e2fc2fca318222e5c9b20955844c840a2e3c4a29960b71162d816c8112a1615ecad831ade4597e17e28a29c5b88750cbb05b828cf12fd750a30e61761022dcbf22c43ac269812aa894658c2dc5f9a64bc9704a94665a7606b0a98e66b92e50c0e67787889107d25c6b18712e239460f116561c4b9465381f4459e213228e3e88b2e4a297e14615a1164094e2fc6ba4610e22c25e9194e5d84b8a190e29c29c2d8a293d1e24b8e6099122789466585b4969451224f4f128228a53c730b78e6a98b785149732c3582a47d1125f8d72a6b08a992d28a28c8134cbd)
(br 103
(k 8 14 0x7f27c1d25284097229e22ca109b2741644f8a1136204911465d84d8b93142ec4d89f2b44a45c89d2dc1460fe2266292e18ccb1162ca504d31271968383f8b292f2824b88713e22c6b2f448c102968a12ca354d312d1425d9521222460812945f23a458978d624654c54c8b146122a785ca82274830204a10a522c4e8a917c2b25089d44c2945e8812443c45c8a91422045149d53c7f08a942142244a486d13a2a43d4a31451513d48b17c1067a8508fe8991a2462823d496a262c62044e8961461fc8304b2269b93e0da2a4409492d6b997209134cb9a8a0a134d290969021521fcb952c4bc94a6e0d24b4f106326e11c9d26cb3)
(k 9 17 0x5e8bf25e51858ca329c418274649162765282f90625e5189d95214e5e976060932398978fe14a4e84c8bd2441824c9061322f4a30f5234b303997a25a4ec548bd1452645697e28a244304d90fe08a942698b90ac9a654cbd18a2b84b48f9a62f45f8a918a529660b312d2945e8a15144897612d2fc9b02f48b15c17cb30b31452f49732d170648a0878a5e5e86ba8e5182a52320c41c28d1312e11a539161464bc08e548408b69d9170a311a918948650913c4a297a10248c8b90625a4ed4f2ec294628c10909292ec609522849d86092e11d314918979825386a9460a33bc5149492f1ac6b8bb2f4d30a503087892928d2f2825e8b289722c4f49d92a14a204568a18d34a45d89793a8b9964384b46ca462f44b4c525e2921ea4a54315312922e5c84b075464d912d31489889854d131fc25c4b1411224644652305b50c25cc51ccbd04c92917a5c8a315117a18d5311a6b96622620c8b0d993713754c17a59a46484518e62468982da4e08d48c872ec3045d819a2e296898a290612745c89ad651c9b05183c5171a4c515a25a5d828a8b9662a6628968ea21c949420a117d14226d17524c11711232cc5c4bb25e21c949ea1171cc948912260fa244b304b2a62a6949ae1123281cc3f9667897a6993e1414a4b584aa761cc7354c3048d1069484695347411a608468bf09f2f47345c3043041f4bd1cd2f0a287f2f40fe5e8e62a4570608d945c1b5291522a21fcbd2e4b3045c949825042fd1f25a5985983e8b26c93a3542f44f86a9061524a85493a5d812e9483488d1728b889a8213217a5c83998aa996622e5d9472764585e8a89ea276aa85e89493125a36aa614f1cd210a12aa21ca309912f2d6508c10509062644f8871161324ec7d1212344bc891cd450a30da1ea1469d890a3e5487913b304d534c06d45c4c86a9ea898b309f166508d926cb7))))
(br 133
(k 9 16 0xc552424ca3119226488368539310934643145089344c48cd94fc9f0d7047a9228629d1904fa866b8a1a269193b27a08f11335c53aa64652d060a7a54435c658bb2a6a0a4e2264b4a294925e4548c824c514bb44c514a715691a7e5e85d85853115b4f4a729e12a314d70bb16e2f46b89f44c262226c294a226ba9022762465d4950954f45bc255754b432c5f8c1192c28548a10a397a4ed2d10e6286289f2948f13d13d32c254d713d53c5d5190a11829895607d2ec224ad0bd0712b4628c90872848b06b97a55829c314d754c9f06491650c8d0a7aa6614b094926240a8a2261369694f09355ca49aa9086284784d93e09b57d2114b2dd43090a324ec2c64089b4c49e893131095116498bd1554ed432fc24c4ecd328a28a2054332c18ab69451450bf324514bb2a618a2ec4d93e1922ecb94b45154324e1762dc2849f15a32c2045297e28a4da622fe554a285e9729ea268b827c27ca30b92fc4d8a98a32ed1312a4b4528c558436450a8a53c3649b4c451462a922ae12a98a7a25a524ab8bd454454988a5aea8c8ab849a7a5244ed4513b4fc2e4a9a5a8e84649327a2e4a488ba8626c63ca49469789d92d2625249e8c697150c25c50c8323c2945d89e92a314a185085d8c1192afa8ab084993b2ac2fca3484ef)
(br 137
(k 9 17 0x23c18c3d84793e4eca311f2dc23c8f8b724c24cd7033c8d16c5447b04f8834a49892d2dca189697627a53c9898a5982b4a31664ec28cbb2a448c6784384199e0bd2464f8a12444b45ea8a2dcbb0609662f65144f8a92ec5b8a094d33c16c244a297647c98aa64985d8a94ec2cc9d9969f854c6b92633c112a993e13f5157d0cf4dc204649aa0cf58429e67a8a16613e458bb54c5acb70af89b2dca98cf0c94c4d55342b427cf528a28a1823249f5ac2ec52aa61ea28aaf826cf55ac2eca52dc2a4d54a412a5b88d15228a6285846aa5a1a6a6850a8a5d850caf92611a5b8871aa56a761432622ea5e93f0a35cc9d9575342a42be5497617e698c54b432440aa219217a4a8bb1310892f4c50c52ea5085d9373d56d09f0f528427cd70a13242343f8d32b54548d2108b2b62eca584fa5213ea093f27a49c24c51a5a28a28a968f65d893ad656c0f69493152d5310e1762e4b589d05da82a98c58afad647cab82f4bb53c57c4b896906a98aaa969496e1671ec5542b4af9732ec2b4b717e498870c91412348b07b17669a767783583a88b0ad27aa28953242f47b07b30422cbf098aae2aaa585c4f52624854514349c52d2d1654f49b02dab622c2b49b08d13ea5826cc117eaa84f54b2c63d8aa89e89eac23d8ad116a989f8a193151452d1f1554f4912cc594a9a7607b47cb289e89f2f45152d0bf4ecd30930911ec6496532c2869889895529a4653f27a28a9d8a29434a419698a4e2fe58450a5a29a56c48d452ce25a3d5531612b654d3b0a9a465154313d09f5149695357d212ed17)
(br 105
(k 9 17 0x23c4e52725a9b92303d91e1ae45a3e23ea187aac65d45d57b2b6156a583d57548c97a3e50c2968f8cf25a9b96612d2f42f52f0bd1569183c4b32dc4992a23a2aa47491927244968599465484c417691a865981fcf54dc4dd2727c0bb51447d7b15225e5688f94554cbd0419232a4a982f4a935c8e8da15a2a42f51f24e5148b021c7f2f495049cc10c12f46d0fe5149f055a3e2f4a312315315633c8cab653ca5897a860bb48cb583fa5e2ac6782852f515370ab0ab26497a3e59a9209335ca389793e2dc3d497897a8629a9893d54c51c5245d88f5246b8b32acb98558b34b55309f4bc4b4cf4dc4bc4bc6baa625e93ab60bb4dc568a29962625c4a70cb26e8e89b97e9d8a98ab16e4ed1f0c117a28ea184f93717129d5b13712d26e5383048f5142f9762b64dcb303d97a17a5d87a952142629ae2d6116a195b2fd234842529d89494928a1269d9634bc4bd5b14524ea582acbb25e2f426293a5a24c4bd152521452ed430ab4ed5303049494d2acaaaa650c5c49c91d2aa2b42acc14ed1f04b2be13e2ed2f15607f2f647c7b0970bd1fc608c697b3d4ab1760ab47c9154c0ec51d5b153282474ab17e9da6e778568398ef1229e9550ab2d62ec93a921de0be13d2951f10e27a4da8a5ed4b17b46415a8f85f1de988a4955098a3ea98a5922b185543b11f32c5553d0be1023c46a97e9d8598ab17e918b197524212723e45aa629225ea588fa4623eaa840a76a2814aaaa3e2422a5814a411a5985d97e0692dc830bb28a20c4692621c4c49b3c427cd550d17)
(k 9 16 0x25e53c49d4304bd534845e9434dc25a5ea0e143484bf07b28a2dc498913bc3bc498aaa868b87a8628d54c42e5491212f410715e11e938a722c3d97a08b50c7aa42a984c4d929226e8e93133c8b0cf26e8c8d708b0bd24d1f062a6e18a8c88b97e17e6b8f604b24c28a2597145c0ca6289322c4f8d750c1313149f0628b61ec99047a92678a49192f418a9882849f50d170d70f62e2608a911690ab65988c8a8a8235c5088c8c65454915b13941c54ca0a6e35d271274fcbd1510c11771cc0e64695158d4909135c514455191195453f2cc27e458951ea06d5253b1425487a91911935c2fc7a83e91e29427c8e96617e578d74dc30449c8f14a98a421272625f9191191528fa2e5584095324e23235c9ba7e2768b84087109d524628388bd18a9f8388a1a628b88b8f523545119031a860834fc479ea598465432f43d4418b345c2f459a6e41c9103d4a95243d48c97a1528394628a294584c50c1292514f504ec711922854314349c50cc51ae12d1c493ab69882546514515e5f8a295a28a7aa6e17a2a4568c5465212ed2302ac8313a4a4a2a2e0cf4fc8f88ca2e59852c931450d2594978309390965556145c14a176a28934bd2105148b1554a51711725428cbd26eafa8629223a19293a420c649d4317324e8b85e94314928cc54eccb)))))
(br 131
(br 94
(k 8 14 0x1e21414b4939461468c829d4524e929729c8d909f3c449c524b94b44e4f528d2309d8d71ea9192625a2826785713b21c4a454cf127c4b49a83c5530ef4ed2924c4941929694625a49a1626a0b648c359464fc45a32949530a94d48a86ba32244276949463c454c8b1ed1309346c49c998a4a4e4b4a324a29e8ca16276b984549ca5615294aa624c59c454a0829a52a98b98533bc1229d8609ea4984d4d724e95a3613535c4e5250a52763d44d4d7282948a48a4a529389ca329195627651446c9316324e8592b04799e10e29c6323227c8589350c4ec5788c895a526b8f514927293a460f642c4d457d3f21c57c9f14533c4ad2344c256438910f12947a9465d8455290c94e44cc9c91346424c8998225624442d133c4cb)
(br 119
(k 8 16 0xb98a3a562523d42fd1d54c14c9586311e12b1cd734ec519564cc2e416c4b4c527c5f84b4c92729c95125a10a7497e2d449c4e4f5304ab0494c10af4a48c8609d20fe649563185444899228c629451ec25a1925795658c4a4f51395148348c09ca3a6495628a5f93324c4d80b69d95e10e9188309d9265f8629161264f89b44c23a17e3d87485599246c934ec4f97611d46425a89992514608474bf28a2d4609b223a36496a7629413e25a519b216a8c9152e50b)
(k 9 17 0x13a64874942266589394b433c544c9302264b0864a922369ca2a09935c264af1221ae9d9393c42acba858a5a1568e891a723c5191ea04dd8314cbb2a62ac2ac28c50992314608898c91824982855f0871223d5232ec182898d750c24e648f118219255a669a89a85ca5a364314f11351928a88e855d3f44c6ba324950b27c24c85883286176176afa26106559331251e24fa728e855ada58c2ac8ea4e3d44753b0af1ec2ac930b0a72304788b52ed2312d24e1b28e9251823c50b5243024e549156a985d8ab045a465ad2d27e246a991b4a408da768e8f54e444c8da320da94835c7a95655c858919432ec4585583e9025189496a0c09566b8875052d0ab2722ecc10d71232365d86b922246579e29a952050cb948c6288ea8e518cf0a19364b4a492342c1951cd231235cc9b9472ec2525c91320c2c46b8c112226c2d44d97222a35c9292926a50835d49272938609ea5580f233d391225c8a114515642c2144ea82276ac9490a319e2ad352a22a2948968cf4e4e90bf10b48c48c9f19633cd902e5452b210252a5a2a66b842ca6a5a54d130814ec54c9d9494e4514a393b24e92848a6a78916216454a993b0631462765592335c528b08f1028d0b36474aa22c28aa263d44b4584c9091292a88b5474950a397625233c33c7893928c4b45d8c691828c3d45309694631a461ac4592722620c9f0cf26c2644954d23a17e4b53b42c4ec96896a4e25a3051d0c13d4ab2a52b)))
(br 133
(br 144
(br 107
(k 9 15 0x32a5e8d51492049a8a983e956494bb17a17a5a8d55242f45a912c4844889a8ab885d9aa23c34c1b4bb12424c9706d225491492d41266a9531e43bc5257f24e2ae525535e424c184ab464b108705d9aa2c25e8d217a3e89a81f4a0afec09021024ac9eaa611e26c4989d92e204a508346c1252f4498a5184495272a614a9e9561414ac2ad2d2262363553d1268e95213b2fcab8a1126047926568499520ab5f4af94221c28420485126528498870ab295572ec2ac5299611e46c658a992626a40852899a762a6a796d1262da919560fa57c4ac9e94322455d230a7912a085245514a40a8a5e9d217a27c28a4984991e1ec399622d44185488c9451814ac9297a294ab0b508129457c559622b4cb0971452fc558548a513e28456aa6459b217a1424981fc9310223cad0a92c41a4568811262c4bf054aa650c918830931e4a70630932f49f12b13b2a61f48529e0c21262a64f90a4f5810da07d60497054c9709f2149eb02398c08c090a5481f56d28a4c48f2acc9)
(k 9 14 0xef24649c9d86089515f2c44ed614c44c4cb0a992725a558b38b0aa655d3b0ab27d2b04ed4957c54a9e11d53c20c2845e92d276698aba46958698a308312b4748132c146628b13bca190e0b10bd27c5ba560a954cb08f147427cc909f17a32c608bf0c92c48f05f1170ae4794516e2464f8588a93c4bb08e89f514204ad0812ec27c584d30ad2322a4ac9764788e85b95a232564569761b24185e93e7890e2a623c9f0d31469584b9965e811e5195327cb105199230424ccb1a656854ca31061426996e2dea8b36b0841afe9f93b1191e2a784789f55c48d5307793eaf9763982fc9312a28c508ad0a1146649aa898998959e22be6a82c5430a1a926a84a95627d310f113329a9894353c5444ad4126225696865a7a0d528d494741e22acaf8d52369895725e23a23aa7a664982bea4a861166ca8a0a120c588ad08b2ec22e5d9261de254b715725a4fa264d85086a86592d2764f5791e45e88111313d51c9595923a4484f85f912788214bb095a2627d2d05fa768e855aae226498bd2a417e176659132f45145ea8217a505ab0bd24c154778a294d2048d86591b474568be8a351d3b0bd2842ec32cbd55ce912b17a2dc5689f364a5))
(br 140
(k 8 15 0xd90b91569589f13345c9f935171147152133162628ab192265492e55912d21c22a36455a62604428931152a22e44ac4f92a2a49aaca55c5e92217a05e8fa50ca34ac5488312b2ac3bc9aa6209529a988a92924da9e12d3244d85497e2d42c45b8b50e621cd90359510fa6c92d262314b91491464cc245515841b22e44ac9b2fcf10b51b23c4a89968e855c5aa5a26a4b47789f4546c89a94604e9925d824c7d2fc2fc648d92dd6109ea2e36455ca91de478b295727e3644b49f957314659e222e1927785b9b22a43245493e5c82e5612ca27e4794d0ca91525a9f9e2172a093511511e26659cb91e25187892d4f4bd44c1722f4605333644752d12525aa8896a2a25a4580a9584459b25592d02acc927c9d04897a1566ca369a8ab5d4a88a70932f4588a90ab4b45d85889d45425a5596a25a9e848cab1165c9de17228e2665c843aae53c2ae6c91558c22c364a9184ab0558c22e49d4acd7)
(br 138
(k 7 13 0x2622542e54314932c0b0aaa4a9d2192658ab25450d3b29214696a622922924a8969452b24c8b93c52b0525231e214f3254125535043893095a62558d329c514b51822ec5ca7e25a9aa2605ca92609430ab32483074a7e52492931172478988788ab4ac9b0e9172256649ae4f86b8a105da924b42e4bf4c42e4c10a19aeab8524c1504ef025ca0972648938276519494ac25cbf11e5c9e235cbd)
(br 142
(k 9 16 0x27e4c45389b24a13e44c2e42153d2829f9520a944c3c53d262b383e85593e1132a53f54c44c35c899524c44d8cb18c1e24f47493524a548da1514fc989020a92a23c46ca260fa5f89b13135c8b0f10a926a89878a624a8608d90929b25492d524192246748a4a7e246ab9312a24284c8b929214698a5a2442b458855854cd74ecb917e5c41cd233644b4a49310968cb264f11d22d4950314e91924282ac428793252d1e21361566b855972156b89b24f82fc54d491362e4d9182156365591335842e4a0a5a10a4ec6c9e254a560831b2648e90833c44b4a48e90b93645297e1e24d8788294830a52fd2d1369885158913156426c78972304648e917117e27e989b28986c896a6265a2e16a2442ac27c96941172a48559221334b4a4a62648989621ae54842941081524e90489562245b8a314a2c4634969490a49d2a2852aea5c8544b91562c4988a92924d82926b992568544b92621025194912620cb51450b11722a49b1021022e5530b92acbf364ef)
(k 9 18 0x4f84ac558ad2e5490bb2044a8ac8274b90b9564a494550444d2712b17a08b24e95a92116549ae2b21490a9564b91330ab54cd70a34ed2b1410b9192b093f09b19628d2b0b9116aca2608b4ac3bd13282256a4a866c8a295909f27c5fa2e17e28d2b1960a927cbd0a92ed1304c821ca9564a0a569383145ba262ec4f8939524d89f8a297518a152315614aca389597612b565552e45c49d85d97aa185c8b5a8aa49e209f19217e5ca2e2c22c2274b916a2842fcd93bc3bc6c94926c172a68b0b021b2b78b0ae22e22e26c94950c594a69591b22c24a949055936b8afe95a629684ac2924e9922a4938ac94144c28cf14b4564914d411611632428ca14c435c951591322e4f1078a925e86b89b14a2e4a94b49aa7a1de1425c86085ca2ea49350ef2a22f45894525aa085c95218213a7791707d2f422c778408bd14129455c9f2142e47798227648a8a2b2549d20558d70fa2c4a910222d49020cb91824f84f90214d2e48b0a9246558969492829da561132fc528a30a52dcef0b72561065f9131968b8358a88b935c5f85c91e28244c515511435248b1512265044794928cbd36525)))))
(br 137
(br 139
(k 9 18 0x9d46427e8cac21572e42e533157256648ac8812d416a55d5505ca965349e9530a92d42fe9eaaeb08a98aa9352a49eae29482c24e8b0a521665ca962ca4c458ab627eab8959572625c54d0bb4f5190314b308732c49aae1924a45889d1729985c89b09d4acb53a52d1353042525a89d1572cc204cb17a27c32c9b4a45c98209f304991220bb15a1824f9814a4ac94226227a5d8cb081474c9162585450a9ab24f4b88a985ba56949351621223d80e2305295c51d02454b27eb093d46458415ac482fc8b54c3d89ea3a9489e9614b4931350812348e8568b293a20458a321162442351d564cb15f0cb5c44a83248b27632c931454d53136426a9488d19b15708b196af89b625450cb58411659aa617326c304832a615a2e6608c517a2d84d92612648c4d8f625a698629164f8286af9532ae948c104d9525348109f46454cb109b182a28af81cc9b284548b1232ac9761362ec4a4ad35416b1cc8b0971629d8419190d62ae47850a7a12a2a4bf2ec23458846a8a584cb3244f4b09732b227aa284a45daae4b49a9312b24fc4c55357d1d4841061949582c48f4644ec6b2ec0712ec4c49495a474a593b24c2ec832561ecbf08f06b24c9f05498a2a6c49291312e417a3f82b916af8458a58f62e4b70a58c22e42f54d0b955d19051529242a98b10b946543129234b3099a424640f69992905ea564947f122a59310990b3a4a5ac93a52a28bd85e8a2a5a5d848a969f85acb7176a18aca76698999452524c42e2a292128427d4d06350c50caf0610c52aaa594513e49c514b94b42ec9326cf1)
(br 103
(k 9 18 0x25a64a821922ece911d1312e44dc919313647a874a2a59815a8d8968f65984999227c324599760f62eca908f4ed2909697624c658508b915a2f4418cb3a44545c5190a14b48e9660bb16674a620952ecc90831266c86c9529f85e82b51510215aa89453a49485e89d0814b51908c8f616a5146b0a11d25d93e22a4643a4912cc4a44747d1225484a8c915a2042b4bd153091504b30a29661cc9ba3a6ca6a05b2cc2cc6b14632c5145bd2d26c236a69290b325a4642ccd90bb2f4232b393e0b927d310cdb30e917a1065c83589b17a5482dc9b1466c8c60a31b2418bb041ace4dc9f04dd41262598fe25d5302d9661d21d29a9a625a5349b0b314634c9b8599429488c84092928c5989b32d6b0bb0b79193645c9662f45485190e1fc0a62cd9727c9ba461a622a51a769584d9762f441a5213e348892b208f2ec590bb1363687a92a07f10624d290f613e2b89b2cc26c2a6b695a0d64f92b04395a2be5d89b11b50495b0215e1ac4da3a1aa1ac9b859a3623695a5a54813e50a521525149895a24a2842a4a52ec2848920427d1909f09f11a5684f90e0e65b84397611b2b45086d09f214af08111e28ca93242ec2545d8ad05e8d2598514bd27c2f4569022a4514a16042f45788304997a2ec8f0a31352ec8e9961424db1e1461924f8bb14226c26ca0a5618a8e88e9529682b457992152504bb1531528e852a569d9d22a612b2044794632c1cc5792626c294428a90b346d1d046c93254658bd13624659854d1b474ad36521)
(br 145
(k 9 18 0x6baf6116778ab8c51de2a45e9414aca312b20c20c8f0bd12b2544b4a90af0f1294518a90712b446a420b117c6ba6a5d84a56f27e131535571571313bc4c4d710625ab783aa423c4a193126ab7aa251ab617a4852727e4dc5b29611e10625a20c78841a421789091e5185c9de45849ce92320aa5e89f9ea5d93e03f0850fe5e9d20812ec2bcc12969485e8c52642bc16c5da5a3d423cbd2e4b30a308f3245c8172aa8ea20c6497e0bd2cc5445188b10e5141b2a8aaa4c56f13e16620c5e88713e9fa5606caaa4c56f27e20c3b0bf0fe21c45a9613e0b327caa8835bca587f0d92bc4388f15328c2f48b16c1614841165f8d757c959464fd3b18c28c2a29489e9e22a4748949b23129696618a9885e8d317628c17a749291b2304651514f42824a8991524c4bf2329a82f651aae166a98152caaae2349e82fd5754cbb15b15754d6b0b0aae1ae51a7633a93855cb308caae5da6e90852c252585555bc4f9662424b55b09091917ead94613e28d27276778f61535ac2daa9890a62ab811e578bf5bd3b0ef1454d44d53b47c35d5f05b05f23e55c7b52c1ae9d9191669f8568969533245993f0ef27c47c5f9551925e86722c30417e6086091a2ae57cf14a49f89a88d3241c4e912127a4d41c4f14644ec4082f8f12b4a92ec93)
(br 157
(k 9 14 0x2a4bb2a218a25c25c949961964684b95295853c514e91529592934c28cac86caa215294a6a27e15a95952314504bd28c5786b91614a32428cb109523428cad32c62ae62b45895f14f06b57ca9146234294549a65da42242304ef058a6a25a5489a88d9d24a83885785f12e1ae8e9522fc2ec35ca895e25c2f89497e4c53554c35421c2a44595e6484699615e2ce4ba3a1522f42f4af0ad32cd70af9ae1524785b0be27e57c712ec35c1626ba6a50c468469765fa4207d0be1aa2d95f11e648a097a23a16135d5f19215e324514b116cbb1430bb3244c85d9625f86c8bd04e95e2fcc925cef24c4b44b5510a94a45842ec6b8549929485e9b22c24a9314d412e474cb15e17b3365f9461461468e91617e22c3153708114a1ac439525d85d88ea9e59cd30bf15b2a6b085f8abac2a88b09124f4224c535d2119b17e34c4891d04b92655cd714f2c224a514b097e5d9de3d81ac3ea3a0be4989095a15a504bd0359463985485e9923d83245f946458648e92544fc3a8948a94742a47495a698af85315f22c2f82f9a65d80ec9303b17a4b87b1212fca585f8bb1aa2e48b3bcb7)
(br 91
(k 9 16 0x24e236514b093d0bf4a44f5334744f4ad0d353446c4599208e28c2525188b25c4744d97e14525c4b4bf27a1292fd5729a598a69190f54a4a79a6958a089ea3a282464a294d4cc236a78a797e94851a561b2166a29191164f54b3bc4b452c69a8a28a3989585993e23529049a824a4d512907d5146a890a4e458a585e8d92cd1b4d425c1d48b1294741d24595a27c3a4959062960ea5f8bd1ec20c8e8a588b14b58d2b08b2b4d90631320f63a84a99217e1d48b13e2ce25a9591512b49c2bc7b20ca303a89759c8e83da9e1b25685c87a9821166c9068d8598568830833243b0c929e2f8a783ea3625ca58a597a3d817a3246ca961b24bafe59c8b06c8fa1cc53caba525f9261730f67789f116242a68284ef1823c42428d952418498532f4bb54c26c50c8b11d46c24cbb19229a112a097a12d08b4c4305292422b4b304595a324bd0bd2ed531411e2242a68b32542cc2cc3146a9361aaad8a19162eca9a424f8948a984f91d1aab595b0c946c1ac4b4832ed212a420c458459261311413249346c1155554113e4d88d921159514bb12d236a98c127c99ad63588b08b62c5c54b2a61165684844695a8d83588b324324508c12ed2902e4d926c8d86c96623649898aa655c458bb474ef11d0ef2ec598b92a612d19b4848c8f12ec59a9a2f62ec5c95b1ac5042cd1d09d2d54b4fc22c22ca283248b4a42a4d504b8d68d9261827a88d8498d63983e97e1671de8d95b11b52c8308b2526981ccb0b1e24c459530f517a8d9662ca2f6236c0849a523024b47aaa690854c8310e1f4a316a14f324ac8e9514bb4d55f)
(k 9 19 0x17e0a91fc8b23615ea58ef0a914b17c1ecbf14b1fc35c3f9161921eca592e1923bc3249746c2707a9660f65f9211de22c6b83d85f9ae22c8d97a1f852cc903335c418c117e23a296648d7064aa25f8f615523a5983e8893251b15c28277825a749de15e9a8b61353044a84b4e93bc23d2120c16c41855d2915c8d0789211c45888d1213247797e0ae20ca92ec0b313c1f44a89a8e92526b94f15c1d22b8a920cbb2961ae4b87f03c860a52a8835d2926a474988c5a422244c8bb04f3241ae3f9e24597e07d0608ae598890bd152122778a61b24195e17a3d47f46d5f0b91292960af4a4c126c2a456a6a133304ab92d2cc5e849a7e0bd4ccaf17a2a45aa6a234a589a9821822e45089497a31e9a84ea5a1827a9661195045153556c172a590617a2a48b0ada662522f53528c2bc7a9363586489b0a19261333043d4b9a6e4d9575fc26c26d29234266bf8b356c0a92f4448b115a698c9136458282578c917a35d8f1ea9383256b2b61cc6a8f128d2104a44b44d4534dc7360c14c331161371cc9b08d13a49c2f5371ac498ef2ec12e45825c8b14c7788f106121314252418f65193705e91e4fc9a89895b25a7793716c17a1ec530bd35d4b0b395716c45a56017a5cace2ae60a562d852ce91ec52c55c3bcbd1ec95ac2256568959ea598af9370c928607114d350812a457cef5844a4625213d49585557f0bd24e478749273bc4b4988ef535732ed5327c22ca186b1ae52c9f8bb0a33bc87))))))
(br 138
(br 141
(k 8 14 0x25e958a192b32c4accf2443f8958cf2d4498948a1a6a48c4d467a5e28aaf9661470a796e59a561664acab1265e84aca3859abe558b7276b3855823a498af5cc2bc5c99e26250cf51390fe5e91f2cc26a1825b8cf2cc41a561922cc5e92aa989c8c91d224a3d52913516550c3d5450cf25456ccb4c5170ab1729c8b92ad410af9568c97a2d42e4b711f07d2bc509aa17a3d8830bd24c2e49b08c97a5d8578a7a625144c51f17a1234e4559513d45049b304ef)
(br 145
(k 9 18 0x17245c6b82342f4f518c244d707a97a2c645cb927c17c3d56333d2b0d71ec292a88754743c51d1622445c91f1424ec7aa5612b4747aa421ea12b2e48756c232908ef1ec2565c9660f512721d5b23e2929d84e49d9729597a518304f511e1821626b87ab161ea27d810f11193d443ac608717a6b8995152b0950d72f53b15b49c182958e906912658a3a28e1621625e9ae2fc9d85fa3a3d9a62322324389b92d29247d1d095a3a47d450bf24e9d8244478234c10da244a15142f51f27626e939192e40e214746481117244b91491721de9c9172566088c9621021824ac89232908b09427a82e4a492723a7788c88e9de5f8929061de2f51f2bc11924e4f895a6a648ef1212541422c4d32ae1d24e9662d40da0daa49de4fc408b32e45048c89105aa32244b111915e272959492e4bd35cab0a10a14ac8c85f8749ae1229391915e3d49504652729c3a51d15e14e7a93e1ea8b82c4d70c1232284f52561ea3c45094e5e83482349317a6b8911431172348c97217250c5095e1821829c9291a6464f52ccbb)
(br 149
(k 9 18 0x25e33c25d1709b9534a42e51d14314309920cb911d4d5170b91ea0e68b93505ca6e5cccf09b99e4d85c9172f46b93e0bd2e42e51d0f525a4749b2dc45c35cb9196153172398d72f42e46096e2a64dc26d7333d2f2cc172a987a99e0bd27c2cccf4bca393b10e5183e8284ef10224e608508a32f48b90e54c419ea4742d4b59361026b8a314e18235cad0a125a58860aa61193d48b9660c13d46b97a4f8518a74ec1424d8f510e1425a99e23a4c4252909ea464b734c1a6949271222e434c355271ae2345c90e10e5188319517a9783184da522449c8a19923c420cb945c49c0ef16c9b8d327c730be28c41aa625e1e26984090632427ca1069a4eb584bd732e44b4b9aa61271ac2cc9b2a69b99e13e34c5e86992a20cb70871a62049b8bf0bd29d3b2ec4d40a8a6aca89a94649cd70789aea289b1ea5645c8448ac9e22cc3c52908d14f2b2699d249c16e39972324166948b91925647494958c524b99468ead6028cb916a968850c13d51d14526e4e4910b94a55306308712d1968e9310b517a6b88c9ea6986095310e49c7a8b920c1de4383e91d0c95b4d72522529884a8bd2442841b45ea5a5c946a3869834c8d0e60a71cd53254544484648f1254a30b90b149cb297a9d8779392760c60c63bd7d14920c9cac626a4e4a49662764c49c9a62ae1723d55316a9687a874a3a4c4a39270bf4ed7345cab)
(k 8 16 0x4a8c62a650d370632f5211372869a8318731269f8204bf45c49c2c4f50a49e22f69b92a1268b89f849ca313527e3197a10e255170f52cc1369b8b327e20c325170f52f4cf04da6222e9d92f24d4332c4dc9d8c1135137484d723245c3c44d4909ae8f84f8951e2304254d74c42ce2acd71535ad2712117aad887097a6e4ec4988752444897ab214954c54c8950454d39304948a9932464f51360949764f84fa5e4ec304930ef17a27ca393b35c11e508b333c35c4845ea7e3bc87049c8705d94267a4224c9b06b1590930a12925f49f4c49b1964ed1750cd3))))
(br 105
(k 8 15 0x2f5292721291662f4f12728f93d1294b454d210f11024a4508e91433c5650ab09350d491494ac514cb05d902968559452c45243c5292849b0e92720f14e5192443c4908a12924b5534c41623c43c4a91213a4a54ec2ac418a19222724c478a5610e48448545252658bf0e92624e49487499652878939085464176a4a4210265850d214a44c42fcf14b49b49c12a2624099617e26d730cb03a996999662e67785654b47c2725151f29223e998ef58c12952ca3a32244608e92622c2554a59e29587884ad2d292116b997e1292951f12b1392563e966166488749dea9822d2b1de32c2fc4b91f10e32d734ed1d)
(br 101
(k 8 12 0x4c48c8c94b44c4968f624c1ecab1628c9b2018d1d244ab4e42ad2107a9b22864e4244c94c450ce946c08315d73514573648d19e908a2962a18a190e1ec14a2c573073244b113a1192c4d90b119290a863182351d1222845284e96209950cbf24c8b1211293d410d272f452c52d1d24e1cc5cd1b08ea96498b9a760a4936295451452629393b0a49613046c91905a9b2949eaa186c92112d252a485894919249d3107326217c9389b465332044644846288d29426a12e8ca6628a9594b47428452899091234af09112f12f4648e9b24844d4c10398c65888d3d4b3)
(br 93
(k 8 13 0x15b0a28c14a49c891242778ada7628a302485311213d49d89493b3c4192478b646543041a8649c4642327a8a527610657a8617851459887276a188e13d2323027a8bda4e1721727a84995aa2a8647a460934ec2525853d1295b52128a2725ca464644c4f150c32448c54a42106a18f1232ad8525430f54f49c93b0a19624ec608a19e298aa65f848c9da721de26c10e91906a28919e24b43bca29ea1cc6714927c4382ad451e23582393628a91ac61060b93bc7354c26a2348c8e64b44589b106598318851534b49393b12d0a5214ab2fd2b)
(br 89
(k 9 15 0xabab62ac5542f4ad11f2629c8bf2944f414a9ca62464b91290ab19e1425ca62b18ad8cf2bc1025149f13126a4f4515292424b4ab0b09493642b52952c17e56916182aa9ea15646452cd956430452cd94a44a5390c54b4102a284ea5a98898a325c89c817aa18979b22dd454a427c62a5a5281d296a623044c48c92d2144b4b9094a8a4c4a126c2e62e45c54b0b9464d917a26a52cc10cf4b4f50b99535249e820458d2936458cf11632e41022e49b4b54b05b9b226c78a8a8ea5617a4b4256949b24842e6608959b22aa4e46294a182364910cf15e56a6209133c5c9360af52c0b552caf1813653d25a27aa295514b28a95a3a0989453049a9291632dcd93d51b09b2aa1ec26c26cc527c589315349689b27a4d44c5550b94e55904a8b929a554f12443643a4908b11b2315312943144d8b923258c4c5292bc19b2a695a52244272a493647c4c45c9294b5450d91732bc58c2a4d95dd3d0911728c84992d26c4a4af2aa2722bea99554c567094a322e49889898210a3652b1d415f305571314b44c4d90d92e4b71391e216e554b915e8fa3a232484244cf0bd2e426aa49821de2c69a894a564644d51d0b92a4d93d533)
(k 9 17 0x4cc41a5a2627a8a113329a52c4cd5b0f5262a1850c630f64195e25a13958c4e4a68a9a8a56d313bc041a52a986492d4c4ef4f449c5f86b1de2244a9b21823e87792212e9d88c93611959c515313d56309d12d1725f89a8d626c26c4e4ef5f44e5190b91191ac988359923045b89b0ef2765b4bf5cc730a12321ea60854d493c49c88e95328a8f85a878a8a9686082a4508815ccb91531cc2e4f50b92942540e61fc3a9724f89114ab19b2418608648d62ca26cb905e8d693812ca90a949c4d83390206e2ce9393e4184d8608833d44644658124e4a4b909b2944306b0a9a62106b3a4e4b413e608b726c6308c9720d6648c117a3985288ca3a136938549725fa66958235451194c42b49d88fa8a49c0e6ad9394c42ea938569eac583d52124ab997e09f2c65c84f9ea2bc27c8715b04fa624ec2f1cc1ec749450734c4bf13919228e3252113e2d48f18d0c95c4488938b94e44e45248f142514585311d2a384789393e5689891910eb1846346292b98e909db46988c624e3d42446487b0c127c324d54c42426096a1ea5f9067787a8b91192624e4ef04a4b905ca9a585310b121cef26aa28514b92fc9da569195608308e9927787a97e52c1ad330bf23e9d89b2ac93))))))))))
(br 131
(br 139
(br 113
(k 9 21 0x5e8a50c12e427c2e4bd4542852d1854241766095221608119255897088956bd8cb4ec276182859564e4b9ab246c28a4fac612e11b20c4a497276b3973085a5a4e48495627246ccb51c2a4564eb26a28a5c855a7625a5cc55a12ad8474bb50c9190e23a0c724c568a514227c6a8cb09c94a62a1212d3145e8c09921928c88c952284889d61394748a92d1394ccb184e53b12e848849362122329c8969392c2464c90bd3c4889d6b384649695214a27c439762f43245d9560bb4245485da3218a2a4f12222ac5e9d61392ac96a3aac92a11b0914fd1d11d5649693b0ad05da52548b492d2843044a49c9524b4c9232182889d626e0cb1769b94a0b62ec4589b936276498872a44ec6789310e56847d6b2b654c830a511f2a49711f153324659568484b8ab17a244315110bb284b94f41163ac9f12d26c9d8474398399724f88892d26d3711e21c4987585251d4dc4e5452766581cc9f5cc2e5230c525c1e25c88e9452442849b1390c94648889697a284eb2acb108b12222c8485ea8a1164a57b4dc555230e61612b2515372ec9f0b618c3c413e5ca5a13ea285ca1225246413e969453c426e4fa12628f609f25a2f47b2664fc66c48c2daaa404648ae18c8f04cd2d212a693d123514a98848bd2329f84fcbb17a47906276246ab90921c48c930c51452848892e12d09f555372b655ca295327a4d8ab93311912621c3149f2164d52d0c4a12a29962c62a6b49451372324453333d13)
(br 117
(k 9 19 0x59c4783647a88e23c57b161626b83b25628e182324b11471e4859362541763c86495315a2d49517309ca3e284ab0a127cb109b12e2ad3d1cc3c432c63a5a1729c84fc5d53525451d675ac2724d47b56426a5244d52d2549c85a49a90e19235cada322343fa96558ac94726a4545acb3a5a0d74fc5552d216af9390b684ba6aa395f46c5842ecd52362348584a53f0f14d49f56c47cbe8648b91822f52512510b4b4a117d31d4b60c8309ea7e4d48a92d16d2529eab627e9a89ea362b659d4920c9c847aae23655c9711b26a25cab93957c2364ba761e2276639612fa28440a9626a46ca581d54b0ab59cab95f4e41ae314f11195848d855a3a9d85e8c11562b2af8c54b57309714b0d72ac8dae6588969352922aeaf8a495b15b2acac9734ed9309c96213c9487911d25435d4b54c931111522963c49491109313e5645da32358244aca32304948a11732322daa5a223c842d1503189b5252d0aca5a6c8bf8ac9762b44893d4642ea8ca7216a2ed11254324524f114b0f10bea485da76565191350c95242ad0b4544d45d5190be4ed390971568896299818a96821d3f4f49a84baae0f624d4b0a94cc9b84d4c113f26a4a499937324632bca28858474969254fc4b55710b20c8708e93320c9302bd6f20cab9091ec1ed372ec2749988ea5a4d413684a8a266948949092329b9960a59922ed1925647423296a4a2ae3c46092d51455ca9a522164953f0f11522968ca6628a4fd3527d13)
(br 101
(k 8 15 0x4d93d52cad84e51b4d412a8d91a2362029a909232b992b2165143148c86393931d4b13520494b062768588e93b0c760c6ba7e25a216c9ab62121ae8c91d5cc28a9c89ea5227684a364982ea2542447911b2c4d70d92953925a5147a8629454252311b0c19269a8a489ca6ab995f08d08d2c45fa5626c8c84649542c7309ca7613e26c32458901222254949562160d9254858ce23258896a961b22f89f24cd70b109535caf0c52164d48c89b564404292b6a227aa661821026c82649b09d26e8c8d94b44fcaca8a26657cab855d2d5152909b04d9024f84eaca15c4647b13709f4a4c542513)
(br 93
(k 9 16 0x25603190695831a6eb18931011b20c620cb94cc25a9ba7629295895a724fc9d93758c1e2ac93f08d9ae9c8318934ed431268d9492b24fc968c3a764dd830889ea12d3c46c9ae9992a0c625623623621ace1cd5f12608e9b2252a29012128d9591392c6959062ac8724612d46c9c860d3f2b64992b2762363044fcd92ae10120d4523223661c57a72031cb4a36c09068495f50c142a288896128a9c8c4a5a9186b9191193645dd391112e42ac5dd3756448d3b054a02a2a669e84ac28a9588e46c9d93358c1cc59cd72ac256319334dc27c438a28f118c18caca6ea186b9261922724b4d91253c42351113b465232c4364439390af8c65554906ca121b29ca862ac25aad93928a2d24e48c83194512684a860c760d3f11621c6b16d4ac398c51de2b64984991d232a1ac69d8286a4955272b190616727e4ac4ad3b58c49878a8611a14a7890112623aa1a8a858a29652aa4b458d29232162ab91114710957cab8a3ac258d3948c18c4184a89d35c4786b95613935c3bc6ba764987b09313b2544e8ab1cc4a48890129416724cd71ea4d84447f10611a5589b0f65c84a87b15224c5595e9997e1e224a8c8b511d364498364c09e24d4365610f15654515526e27e152af9592b64f5252524d4a19575a4304a28d91e217e9489494d2ca2329a90120c404365294dc5b4a693d445330b11611575349a9331614ec9e9374644dca11612be56c5849b95b4ccb39574a43bc4d5891b2608b785ca325944656909bb06af852965365110ada764a44ed592aa2b29b8aba9a1524a5451591b25149babe78a5a0b2a5617a94a8a2aa515371654ec5156f1894f435415e36450a86515295a427d3f0b48b63652d42513)
(k 9 19 0xa135a17eb2a6622c91ad61291ec3044a4bf22d0907b1164cd2d13d4fc9d2223c4aa90912d5148094327e1e29193d26a4754b14d26a514789091532129481ed091169182f49f08893e628b099233c588bf4b55b0568bd202315650bf2c48e9534ec46418aa58648a5a22b092915756452d3313755427c948c91aaa68aa8c94f52d1291824644cd2d13355ca5ad204fa5a305295141331525649f12d2669489331427c969820da5c89994525a5f9e2145202494a91692bccf1450f54ac4ad3d2320678da5c86095e2fc64a5a2d21523f94509f55c354678c51012bc24cbf1b5294249b08088e98e23a8c89f4fc2565f85e90618213e35caba3213eaca2631d2d0d714522a428a10e9474928398c90509929984185ca6678827cab9e2325134b49b11909f4b4529150bf26c1b2a2a3a17e6388e88094a9d88c9451b24b42c51535c9342c25a4e41529699e0c620cd72120d64cc474cf2bc2e4639ea0c72d4509264da3614d2ce11d1829c89ca024254b5cc4e4b10a12ce9e8508b128a4f47308e92a2c424d3b0399629292954c4b427aa9a724a4475353a42c44ece927a99821cc10833d423443a122928e89ca7608d524d70bf04712e1fc9b0be17e47c730ef4ec0c6b695f35d530a49293d45b4b914527a4b4949ae28a3d5354cd2b13f11d08da7a80aa63c49684fc9352435c514f12762927489da029984ed331724fc8ea328582f54511125a5f8b10c927257888ada2324441825c8c921c4a9220f1514a51293d42da4e42356528a5f847a320c7254478458a92765f8a15d50909514a4449493525a25a424b93a43a49c9290f12728c95308ca7244478ada1734b55f0f123416278874a5a46c4f5292a42fc7494b424d748cab)))))
(br 119
(br 97
(br 94
(k 8 13 0x2564b48c8b09110a34b4b912d2d4a2824a4448a91e254b11129d8b548c9598a554a29350b12228a925245390b90519729693928a2152912728a11327ca3850a5615f44cbb08f16a2bc558934ed2d2321412d5393a42b44a419c7190e5084195e111244419562b69c93b2bc2c5111252b41e49d86b4a45648994224e4442c5392524f4ab094a4e7491e10e3a450513096a8a0f223c898875645156d4a49f30421e49c9ba7628e8a840a3227a27656c8717e28d2912927649d131130934ed5302394610e2244893e2864183c89114621ca14ad09)
(br 154
(k 7 15 0x5845188d12d2ac5685d8a32844544589d27c1eaa8a722444a42b65552d44c9e855929142ac982252252b09510872b260a9209f2be6089512217255a822725885c8589292c2245674642262543c93e48c488558c10af2453912327425427c9d18227248aa2648588a11130a145428296a3a4a46d11549c9f85caa21569c8969391723c89688b13ea28948ab095a8a2045695727c469822ae2bc2bd3b1394649111508712a968ab2d4e9)
(br 164
(k 8 14 0x9f454c111544484902544a08b514221eac85a85a9232e511094a8621e9d90b25648cc10af1594946a8853248708a8b54b450891850a5688919127256849460f23248c89ca2228a848b388d04493b59c3c91e2ce4d9333053d0c90615444085587a9460875449d1365c83ea225f81823e9812b292860a724648e8959334542748a9ea182a28284812325a96225a10a2be96a8a2d49c91123a4242224a45f0af836ab249d2915621ca11295444cd0b454e9)
(k 9 17 0x424089424f51922e54113924424493129284182ac93914a10e5c93d05b44c48c3193915648a22212324bf11531e222a89d20ab2564385d8ab60c48d5f5cc4cc858ad9131632b69190b14725a9590e2222845888892730464895a125585049c8f54ac4e52357c3243a4a109f942888c14a41461c4f5159136a08a093e10e55a5a6086092225a4e4c914227218a1aa504b92aa2b244c9e982969154a45045a9152c4314584b52725548e894891454e912527a43c564948e91729687aa721723a45093b2d44ad154444548985ed2931428494a5618a9d8959561222e44e851942142608ea1424aca088913b304f5425ad1b40d2968969193246089d8a28d224d091131827a88994211924450823cb51225c85c98245421c5f9134251112d0a3a5a25aa0896a122854522a534e90584b911d544648a3a12212a0a5a29a424a11092a27a8a992312d53445495a8e3069b85352b4fc4b4939091d255a22cc8a189d885222276514a144c11e509461925f8a29d22ce1723c99117e167514cc9553a52d0b3a5a444c14a42228a88484ea52222425155548c92509da124544988a9333d4444b55044245085552727e4ac9ba2214216c49a761424549490aa885f8a1088972464a316714728d091093042fcc91232564cc9f85287b4ed1311518a74a5ad690212d4742ac48a3224e4e87a9624542c448a721155645891916a16a16a62a724b5110b48d229a3c91528451c88896a860ab49ca99374ec2bc15aba9121566484393b3151d0a14544ed1909f24e54c9da261424442853b2be15643a568488882765a8ab2ec5089f0a1564214c94b44649112d24e9c84892d47423a9d91324e4ac4ed1112628415631cbb4b5090ab21657c8e895937445153a495))))
(br 133
(k 8 13 0x1b29694a23cc94b499a76564918a0a5607d4645e8a129e9a89693b4444cc2ac2fd332561b214696abeaca2a2563a46ca8a5c85051b0932225a826a64922a888d89f98e6c858519146564465512821726c8b08b918a365114b44449f8d928217296a2a04997e1724d85f9766c8ab5151d02b97625a2e4632fc4b48722c4b48f12d1451b25f9262821ec8c85f9269984993325c25a1f4bf26c4642f45f9191413652d28c25a2f5410b917a888a09333044cd1905e982a293e1461b25d8969192fc28c8c89f176554bd45513)
(br 85
(k 8 12 0x1474445e8c113924e5faa6212162889463e85189caa62a6a29d210e2c4519421423a44749323a74847a7a1ac4e51d12649493ae65f8b12ec1cd534ec424948e90f54742764aa76514a889aab67488e93b4f44644d4c92c4930b99d23984e4499624a484895063a522764ad0923a74aa68d8608608fa23c49c244c95445085a9d21471d29691d514304244c691d3251b276b6a6a3e92516a15b2a69391e5141523ea3a11e17e609ea23a74a729182e54726a454b94e52327649c2f547444444b10bd2d48489c8a5859d414e4871471ac0fa929626086084a95e2e48496b2ec8e896896a3a2524948e88ea5a9d8939362e411e9d84aa5a28509324e3)
(k 9 20 0xc6ace0b12f46282d982a595e5140c949c5b5cc304970478a2a822c48e976252354af10f31c21e8992d18e2c4bb1674a51d11d44422694a3222646458a665f82f4af0a931ce302b8874248990f2664b83146492e59c638bb0c7176c7a36498bd95b10952c1ad3b136a382528788785fa528493516128a2bd1d13546c931462763360c74748c92652c938b617a8785e9064dce35dc17e43c4b81ccbf055d2d2125fa262b6212898ad9134b499a1e2a2424a282e50f4b44b4c75cc9b9761730935dcbb2ce4dca589715e29d1b4ec5188792d0a28a7084976548cd98e2d86392e15756463a6e9d9c63d805cc572ec9fa3a17e17e89a520bf44d3324c4392b02ec8e926b98498d622d1b4ec10e0f628249a364d48985da324453b04387b4ec89a5271ad602524789497e464bb015cbf2ecb08d518e8e91b24c4b8a7013cbf2ec8b4ed5f0a71130bf4ec15e44d5b0e34ec4d8bf4a41292a45a9062126491312e8d894a6649aa60c607f15b2f55314129657c9b11660c55cbb0a985ea5a879262a64a4499355ad132660f513721eac8a34cc515671d2a388e8bb03c9451469492d2e45a84b51112d47428e519134a4c508a92d2e4514871532bc8997a7193e25a1022725c84f92d09f23a6c84891d272628c716c23a29ca389f4b52b28c9d88784442e52d314234bf28c638c122c4aca590627617a878445271522aa4e4d914b29e9689390f44c8e9465147b23623622c2bc9d8608af1cc418439169e8648f61922bc930af2324a8528b9095474c714515e0c1272579451720f2638c6a58a28af23a4f84f84593b4b51338d23))))
(br 99
(br 154
(k 8 16 0x42c658eb10b24caf846429cc924d3b03ea16718cf23a3d4a9a724f92321613e948c33042e51905c8a715a2d48ca7248854ceb04faea938f509d564678c3404790ad036ad25d4a91322e43049109da322e4b50959d61526b86b92e264618b93c53d0488918ba9e25c90122c1c41e25e86189f204b905c9e24ca5a0c32e44b4c91e44b427cb91ae54825a4f90b27625aa097224478a2a1964e94608d0bd28d231963ac4cc4689912b28c35c758549eaa9854a46558408f50ab35c9312d0a19723ac584d74644b4498bd5042e4c10934042e44049912678a165f8758055455812044b53913923e4885589117a122454d7504c9045519584990cf0a69860a91c4ab19e3d52d1322445aa020d221627c499153ac6b8548939d6969e24a84046b9760a90a94b4d72762d424cc12ac2ed2712d09f2ecb9055a7611b2ad1f24428c3c94511a2f45683584f97a60860a2a12a5a85a92615a9d8b3834a7624c9130ce9)
(br 149
(k 9 16 0x35c73234d38848ae28d6d09e8e628d5f0831294cc5195216b16b20d3314657d270c911111547428d2728a2fc570999561f8a985714a1563a8658ab265590a30a350d5f42c54c5ccaf88a893a1257c96946558c3a869d81fc57c9b54c57ca305faa6938969530f11494542b6d185656357d2d28c99a162583985494a42c8e88f8a91d2848848399ae4ed5f48c2465188595612917c5591a26c0ea5688d14a139534a493726c2b47308d12a11285835a4e5585e89525c7487e14a106127224649564a89708092aa184183e9561c48589d92eac8389d22b2216a18224ab49ca315c0d6ba826d2d22a4ece90850c14b46ca7a14149c8597a33280822ce90429d246a920da2e4528bd292ac8454d9236524ac89395923a424e91431411a485a024aabe6182be304808a1aa625a85ab23c923085a8250ca493305250b5343a88597a4a4c30c34e4a58a1829a164e5530ada1235d2328c5ac39880875093a02af83897a618a3099986a985ac6b2a60f11ad67136234ab0619274b4808a0a3a1862ad1142c5d5232541152221f888a522f4c31461865585586bab630c5d862a5291861aa67493e0e91fc0be5589194e4589d8d61562ce5ad2720c1d29993615614d1b0e91561092c641ad62c69197606b13d20d2713d26c25a9c91509b4449508b0d65184d95f0a30832b5273a420c278a08be1ac8d30ccf)
(br 164
(k 9 18 0x2221271726789f4cca182a44e8b199649c7b28617611e5492617699824e8493922a3c4bb28d3b028d3b2123d8930b933c25415a238549091ac4799e24c4a499ad64d9c60939461ae49a760a95ac9da661295ac9b2a65584b84e54329649c9993e24e3d8bd87184f44a9524993309318d192be116939434ec254255191192fc2a47f13605354d27089093aa65f8a9a961ae49c9557cab3ac3a4558a31522c62be9d854a722ac9692a1630c15144a8a3424a59390a94b51d03e8e92ea55451a12938a285185f952928a19c62d4b904a8f611d504505092ac28c8490212a15a9e9e21522ac2a4f124c888548d90bd1564b4e906ca829e91113d3c4bb0d9212146789966ba4613b4542148aa3a1112469d8cf4cc4552904781d23395a35a76af822c9d946116748748a31151825691a0ad4549550c15f3068e94d272a1888a6628645471a5218263d2526c4a4c9474a32ea1b2ac82253b4245a85aa022765ca821923645ca7a0850fa2f4a316a564f10f209b2e5110ad0bd564559821922e4404a29152b4254b505a90622caf93617622c9f3a52707895a3244e88a844a12364951721e22e4b514324e156bb96323e1e24544f5771154253b096a8647d5b1431594555f1752724252328d1930c27a27c5d8929925c8648afa025a46c8a0a4a24a5c8969e216a2645d4b944426c5186b11e5551549c4ec8a8fa202a284b92d09725a5189f9451674b55f15f0f14b4a290123e9e88088a99222a4a95612a4f52330c2a425aa099217a192969825144cc969e255417e648f14545545da221822d4a28af94529a9691f0bf12a55a027583643654b464809270a59b22645ca8a2024646c8b94b4302648b9454889ae2d21122a48890a16506190a9284d9aa515692866089f96a604302429453648a82fcaf8930c4a023049915f30c55ace1462e44a91638d2d4750b)
(br 179
(br 103
(k 7 12 0x1432e69384da3a0b69d90f23e618878359094a478b0e5cc2ed5f4eca3143136a988c8a0a4e43c505111415cc9da6652c28259496a4e25299894a3e25aa589994b44449ca194b2a68e82b45b05b1225194b4ece30a32662763a4c32a652cab)
(k 9 17 0xab12d2a61269d9d60e924c9da3605b08e19c31a7671824c18c974ec4051b24e126558339634cd0b0830b54642768c95612a49ceb14615649c8d13d46c4649b0971565150b30c2a63ac930718f612e2fc930bb15638d194ec2544649995643cc30a99561363ac5c8d7126a586b92a12a618968932fd0b08aa82444474931a70930c532d831195cd3b04b9267188c91b08c8472553b13612a939861d649c71893986a9826d83055aae202ac8a0aaa99835a960c61ae99aa60b952c809c685b7e13606b1769d83d89b4cc28ab1885aa68d8c613b1ece3035c65a765d8e32162168f8969d62164ec4ba3649824d1911925c4590b11b06b42cab13608e93986c787e17311d46c888cb20c9d8b98eb27e12a8d92652c4754311b11d25249aa62a62769684b51d11d4ed4314b1112a69d92625a8d851a4a14136454d111e217e80a4e8584b50b127474929290b09292725151d17a1612551950c50d53129272252a294d46c09ca865d861d392d2ad88ca162389312e9d986af8b99331330ab0b61765fa76156af94324c1068daa607b0ab17c47a7654ca3047a767189d89da96514565330b611d24e23278946514998961e2af83f14323a17e9d85f9194cc8d8a5abe1431523051d16c93099a3228cab42c0834b46c91149c5b55328228ca2a529990b11950cb983a4464ad20c8597a0e34a4a990b16c326a1833a3642d5f0bd25a558518ab04e51916c749092224a95f4ecc35dc50c939291332ac5d8cb0418c1a4e7595314150d5f051840a522825ea8638c28d530409469985e8bb3a4282a19111114cc50d1d2542224a95f1d29f9860f21ae1e4a19331862ad2d14b49c49c7891525a30ca68b1a9625aa194624e14b49c99a2212d49d0112d222192a0a3a143474534eb4649542c9f))
(k 9 18 0x11d14b12a75845a861d65d8e908c91d14e4a95f11d0a914e758cb2bea58294cb2fd3b0bf08d52c24e65ae612915223e4f5275ac9d9d61275acafa362da46533099a367495615f2b45593308117aa18558bd16a23d3b08d1d20f293919564286464bd2b247488a7a15620c4f85688a9d24743a4b513e8c8a6a862124448d254c30f109111e8084ca220ab474888499d61d61d671871a4ea585a986358ac8a5a222b28c8888c10a54053d1e45048888e94a2322b29696122275927141122364c325425a282938c62ac2ad330a524cbf42c29c4750b0f52125585a91d3ac3ac55a3618a2d4559363642ac2ad23216568498ab0eb38c4d95216a618608564c1272888ac9b22720bd304c34a424509084ab24e501084a224a4808a91112029c89489ca226084d9b29e8f207b4245b0a925d3b10923a498939162664f89b12923a2be9d84597549c33c9b09b24e999861e2a588495626652c4445ea724a447478a7a918b4933202444364a191145478a165186c90924e2864cc23e24d092667190b14b48d410b52129c89e855a828d82ad1129a29a8fa0212211f1434ed750da8490113b2a4428b54742aa939372664e49f90b2363021092c2364c30ad46c3250b156a08488ab44478aea8a92a27214149c11693a7e858a093d26c4fc939370ab222929d610211691a52216a187584049b1568588310b28d330ab0f122285a7622a48c999265f85693b0c388b27d4312e2d417a9c861861a868489da2a5188788b2764985495618624e3da6623a444939360c347c2ad3b13621e30cd917a0b294543c9b24d1b3a553)))))
(br 94
(br 149
(k 9 17 0x14128c28cb114527a2c4bb11358429d451e22bea0a76058a760c65fa86758848eb20c20451cb10388ad4ec5ca825185044b4b128c315632266582de5da82176348b105c9624a4b29469190e0fea9865828cb926e58d5f2262861d607f44cf1172af8af83e9e22e4a318c4cc1fd135ac06342475abe4dca29272265d8444cb0872264a4a348c1091fd131ea49c7585c8a291314e75916a993e1420ae1ea9494629ca98788848939e2514cb27c8d89484447f14521ccb0d68981d2528a34a4488a110924e0fe8990228a4249393e1423a489a6e212788999432268d9766785048314610e2a621d092b25147f0f54d427ca089a9460c129c2fc8311f28d530489824e53349c26a49c4b94626a91a7624613e9a812e8d9524255313349cd72ac09142478929294438b1087252388948949e25089686b04718c849461821c49f0488a32e44e5592820ac9e245a522525085088711327cc112d1461e4514b527274a6a1b210e2ac5ca223a4848424a10a120c284ab524122304ab0f12b44449514a9c8a28439222543a4a50ab4254102390e5045c95328c22a78941212035a6e4aa224fa4e07d3047492e0949422e47486712d2c4519162fc4b47885c9465148490e2522448881d509252788e925c4b4674b0a1226e2e51106d10a74828cf14a49f314c30baa922c4524b9149304524d905484f927524f10c49493c4b90a2a926082fcf13652d0c3172928e90a28549721725184f94a1493c45190e96a821d24544c855a921b228c489152e46048aaa60c34ec5c8a4a4e13e535130b9264f14450b)
(br 159
(k 9 16 0x1410a960ceb2ca1d6659061629d9430c1976584d595b13559445a262da4d444c52ceb54c4d4b12861155048d8f12c25a5190a588a2c45f95328615d6b0cb176af92626626e2e422289996af88885ca4e4a4eb15b24a45494933106a988c91538c9f09f13d252a9821d413ac54d1b20c9d89c9c69393310928249547094a4eb6896864a72284504c116222a788e909f4a5350a59062a6444eb0a924d5f08d89352c998e30d71414ccb98e34ed192ac2c48a88111517b23c4f9e24443c44892d1624449e96a244b0a3260446541056515464899e232e2123c58317611e58a4e0af49c4d4ab13327c4b98213e4d43a5611e21e28ca5208321c4653508957c4d55327215a9489493ea189d91913e4cca98c19d6888c613e25212e748f14d488894891139304848aaa822aa888969292227486c94513e2d4759435252709da6a4cc4292d1131615651509f3644ec8aa721023c4204b114d272488789110ea9e96a8c8aa25225a789812722aa889250a3a7a565190b3a3244d6115528a57c4952d1195b54113916a182948e91e22728ca6a3884f8851722844b8791192443a545161222244245412da5150911309121c4989717e4e4464af0912c42b28993e7898a6184b4244c91453642a4b95040b94cc96a2ac088aac2133504a2927045972172365414b425a938c3524f11415a45253d0f10f14b5351d21c626a4549689d96a6194f14d1724d51346416aa691f0b5524b083c5271b2aa91914129a998584f13029e8b484f9061b2b084fa8e116aa8bb1962d52d4450b)
(br 154
(k 9 16 0x2b52525a2d458849c6ba5a2445a8ad28a548969810baab2608b51ea51549020581122284609928a8a085794656448828d494b43c97212718671845487514b095307b04d27c3c8559622c2968a08ab04f8f2244b12c2918458644794b44ed1538c22c1e418d15244c32e4264608a28458299225c8991265885c95352c4aa3616d1c48d8b90b90af23630525584c94e45142652d16a12e8a84f81b5392361725652d2a42051503692d2a49916ab082042bc96952b099214612d2e48988d9ea54889a8a0f28a8b52840415a49cab2050986ac88993e438c296d59c9e828513514c14a42464e4c12c20aca2612a2a4d72ec2eca089f2bc1f4a31592ac1e44ed132e424c4f83894228c284b51a92546a47930d2d3a40f29c827655a724887196a2762761694ec912da30d3916a44d1b0d72762de898b391346d151591591f40a3585131ae3883e8c3204272c89612e52d4641470e261939167146254bb1492e53b1875642aa4f875a8e1465653909f2a427ca397213b51cab8aaa7257851861a325da5a2b22ce186a18a12ec1d4358ab3ac5d8831462bd671862844653b28aa3860a1e8a84b4c327a2b21166189f0c34f43226053b59c8713b10e30cbf04f8d22a4af4a4f1)
(br 169
(k 9 18 0x44c61848962608518458858f627ceb14530cd9085827ca32e54113360428cb950450c912aa266c099228244cc1125266b081622bd4149c60ab22664dc43cb18a4aaa5142ad5949cf1454748648d94f424e4dc49cc12be33d25079314a1a7222a18628d393d446c898c388b0e946ca2a862865081fc50d4522c8d8af3c423629d4315e2b2759821d61d628c12ea296344c60a1e1463ad390c14cc3ac55a36548898609d628a2848985089f304c317e2ac116a088128c5545543e9460a1534aa94a116a2828cc3116ac9e29385489f07b14511358c9391646c579e20a33c5690714e43c98a948558eb02ee51a463d85782c438aee4782948f14228c5730c48c8993e18635c4f9d629235cab49c454524b1a4e106998a5a8e35d0b0a6899ab25a422d2915e4e4f13151102947a95223662a524e49b854956156939430ab1469d8a294314324e15b534b2a724a4a31272725147495691814548cc515b08f3154322c44c7b156045965525274ec3149e96d2868d8a392718cc313b0a918a564a18514d744d293ad09)
(k 9 15 0x145051a46849330c31c68a843d473ac9d88a9411e23052906b8f514313e84a4638c4a4929d622a998fe27214632c888e31d64a4998feb68998d72721ae96838d252e443c4e53b26e4cc8f9d63d43d5092a41e27184fa22504a58a599612938c3c4c1a8610950d411412529982ac5da6626665871ab630675a226182aa61835d830c61e26193e5cceb57c594618789021c65886188f0ad1765188510922d41022cab12a6189494615e29c479c62a82bc5593938c8488b08b2eca90ad52c619c61c635cab1d60ad1e26194622c444a70a732c22a4a91114e304bb18d3b05d4b517216260a222a46c86193d17ea2858d2912a5949c9753c427c5d5650bb255091451855dc3c4a2aea96a469388fa4621c93246578589ae27cbb16756c48c84956156a58272b38b12b25da861ae4ecb192d2462e5331391653c48492d0d92149283c53b13b252bd89f454c30810813c4cb14115e2ac47cb91270af4e42a4b94ec2d47898671a320f225a455630d91152e421c5145ca5a78820d2d28a3e8284b94945551149c2841f5271250f149c96b2a24a5c9811275b4a284f8aaa4e8a9861c628c4cc50cbb1152325698606358cb912722d3b0d91e22aa27d1128a22c5149e98219227ca296b28e969d625a162504d90c90bf1625c9454541614556316a4b445a320792e51135d0b)))))
(br 149
(br 84
(k 9 19 0x3f913011a5da923d47f35c28c28d2917c2ed3b011cbb4ecb191322c3a4b19061461f4a702ed4d1014eca50f12346485193210657c22c9d97e1e23f89710129c49c4b4f128c630992be4da1625a13f4b44744d91145212bd8b5272252b182388621251a7628a2d4832ec11a2925897625a47c9da8225a8e87a8a320c53a4626c1460ab886a197614d3b10617e51c632267589d8919821767885aa0228d0b21c1ae5c85248114624e7885052d2e50b2521ea2be968949421e225a608c942d130b92c649c998a322642c4a5232ec4a450c5c8c651c0b6a9a6615b54d130d928c304833ac9f12906c842895146968c61469d874a465d89489d9763651313710f50c2ed2324e3148b14e050a5289896a663548e94314654c9b0e912525a4d84d9421363647f0319764591f14e8d99e1272364284294615342494a3e1627a84288fae63d48304198228ca1028a4193921c6b8cf2be49c9dae62d52d11f094a3e23e5f90e2844e49686aa123d45f04ea6a27c3385852d252519ae9187a92910b2b23d52d4ccab)
(br 74
(k 9 18 0x32c28c4246b9b25f8788e92ec22c1166c97629cb10eb0e60c6544d52c23c49c93950c7885a98a3a4734ecbb0f132c176789610bf3556305da862d4831611e22b26aa2617619644cf10b12752321c354518998a33c44455310ea892d2021b2a096144c2c4649221e23649694a27a2229692707890ea885d9b2455590d922a6b83984b46c97632c2fca318d3b0969aa54d1d04ecd92945f8cb0bf3544c85f94e176648c516a2ba16089a6e444cb018d5f2464449d12328e9b90b2ec2125d9e211118c589233544dc788d52b40a6658919761e2858a331418a22a6c93619251aa60d92ecb527c1e25f8284d728c2fc51a1217e41850846a1291828c28c918b678891922284bb07a8889ae49d732c41cc519d209d445530d71231468488a88fa122a2968849468e89b3240bf3c464a4e2728a92d1ea9981ae589963a4b52ac1426495f0c954d490b11d2ac9614549e9412720810813a4c910b1d250874962192a09394b44b44dd5113b58426e8a94d5245854127a4e4d910f0879162f8bf0d92a211a8a92e20c17c9b08a8b53a49c8a12ac18c4e89c9560f25093e142162a485a9d24b49c90e888a3891b2a0459429ba761b2af818a9d89b2be4b89f54c4ecaf9412922c24390228244428c939514ec5093a1ea32c7491f127284ab42427a475091d24e41228492d1b2a086ca9a8d89c89c92d1a4888a19393d41e48494225aa885091f139444911612a225aa49591594448493a2221367a96a808938f505584f93a1e5012b2968809221ea9c8b51752728a84ed151512441a5390968d25a9d29a98612d5042d430c62855a7248a2215911626cc315108b4e4969563542ec4b49b1868da02192285150ab1362b45285651530c5442ad1124449c8893a0d29c9d228649c565150bb16a889b216a3145d8a53c4cf)
(br 79
(br 164
(k 7 12 0x2aa54c5c91d57c32c919ae14235d0b15650c2e45884b488916a685c89396224e439562462aca119eba8a9863156156918cb19ea58558bb1921431e457c8590e608609721432c6af90b1565885c8ab0791cc23442878a160f24d9860731fceb115424a1564216438bb0fa2122ac8593623a1365d86095623a859720a342ca9a4e172172559ae0792e426c811111f46c88519210a5a88495a26a2ac9488a935564a285aa2240449d2d09b424a130ce9)
(br 154
(k 7 12 0x5586198218678ab23a4156749810c15651521c9385c9d644c3c50b05c9ae49c999560d72e4589011e25186083c972618458609561d25d942968b3860ab244d290c911528a948564872724a5011391e42b48094628a5886b8519862c4759e26583044c92d404565391394a4f5)
(br 64
(k 8 13 0x30c449090d92e4365431412126490f08e618eb1962525590b30c55861abe186a186187d54c36493a160fe5c94618232c5583598641ace12d1566481cca087e6c8438ab14618aa6a225889988314626655828d090d72ad230ab2223ad5352c1571fc9b14d04321c55d2930c4b44b450a122d64dd1133c504888a0aca132a881d6a9aa23f9151574a55f1370518feaf86198a2ed230b905a93288a16898b08948a2a2a49cd90d9424514b0a5a25a22a9490a1b2136429275042e426ca516210a5d8c5444e9)
(k 9 16 0x1423d48892d2c61962ac2e6b197654c2349385299661830c8742c62ab20c52162ad5903cab23647a986358359230f210e55a961010fe2ed5f07f24a4b54d1232224c8998cb176678888789966287892d2022be65a160fe28a628b54a5131592a2186388a89822ac489013a44a48894b11151c5d48a844541594aa8a157c26c425371e2514cb10f4b42c433d131462222be968ac99643850a526284e454c9cab28881accf18a18aaf84cd672a655955505270629e21868a9250b9141564a993f444a28509d20ab474a2a028581562e465aea2ea3ad2508917296a822721eaa0929222aa87a8a0aea50c6292960451c2e4a18c528c25a8e9632962527590e186424e912525a89ac224a2ae32d150a9a4e42c62a222822b6af90b10b51c57cc54b4282af860a867aab20b91922844ca5a12d444c1141424494aa9814544b5010a998648d39595ad1b4889b2a8858a8a159444f125a4054d15610a648a68a697222a559d2151182888455513a4808454b93c43a52d1531e22e4d957c48c44444d3709d504a1abe8480f121c632ec5586494667832c60a262a2888a19472a6ac8e90749766c8365511093c4a34a410eac8398b194321c859232ec418948ac90e658a3843abe758608c918a2d43acb91062465da2615351c91a962665582ad110c54b42ecd9106748b21894b49288a9d24745146252d4042e491a122c22c29689f95318aac9551592aa9ba221432e42c52d0853a44b4c92122ad410a1159445291b585))))
(br 164
(k 8 14 0x11f28a1ccbf15a11c1cd0f2ec50ceb28e1965185d8d5021cbb424bf0a32e43d4cb48c2e49a85c9092fc21c7f24e0e92e4d709a9ae49c439462463a4bb2ac14526c518ab1769384b4c10e9514514d947449c968f12e44b4d742c1d25d850c6326c4c8a715632ccf09d15a2be1aa8e911035a1e948564bb2be438b7aa61422e4cf10951c9b05194509d11d3b1422bea6850aa62ac26ccf49c2044e8588b93c44b47904e8c625cc10c12b450a6a27e1952be3685f9b2968bd9452c69389f92d55c3c4a342c2ac4d93d1721e42125c97e0f12e44e4792c41b4429d213a3c49c94628a3d42c51d2ea4e4d9234c3)
(br 154
(k 7 13 0x315591961a54525a2c52d15a2845590128225aa89d21412e45685c92227654cb10ab3a5391014a4564508a8a522c49693a2521131d280831a724a53b28e272272af8b92822be748ab1454a4c30b91394a474a4642cc10618489422c81762c4c3276ac8d21ae4c89d9451d69485152d16228c5091f2e4f1)
(k 9 15 0x32d2321c58c6ca161761963a4a513229ccf10b54c4f45149197e17ea98969d255821d0b44c18234a123649e8cf2944b848911272404e917e21c2e45f9290d64e8af92917e3a4ad08f9222fc888e92acc30cf0cf18c5ec4a54724e0c12142c4cb142af84d89d1466798619ea986288d05f98a61a460bf49c30ca310e2c4ab15f1e2186968a0a8a8587a9324e462a222844446a9252c4136629d21324e47a89123a56501096a821861869da722825651d1553a449c6290b444c12521aa132aa8968cf2aa2653d0cf0a16245593b494122aaa7227a564aaa52788608b908d48c3d41d44689d28c5098624e55a12d68da2be14a2823152d0a1ac2475453a42c45caa23c4141226af995276584d949428ca88aaaa29d885abe33cd91511e44c8629d2888c89863acf1145186608d90f213b21d1310f28c514e94a448c9d86095610e2acbf12332c2eccf1610d9146aa82848714144d75087514554bf1d261a1204c94d544679b249478833cd90af9b29686c982a0830cf11423a46c88794644d290968792e47885c9820c630c679b218a748a890f4a5111811374a4b084a49b51430d2d1555045052742599175091175305111514a474847492929136618cf2166c8444d913f113545293c41563551d16d1ea57c67852acaa082848724604b30d5f1610bb5053b5541547aa52848595110c52be42d611111472766caa21d233c6ca8296b5a40865825a43d432ec2984685d98a50c730bf3ac2a25d8c544c2e4a34ec17225a3c4849763185198a0a542478996918398a88bf54c2fc7891a172518a985f94693896a46558938504c15443a480a8a28a2e52d02b97625a5f9b222649ca285c85c9b2969e2858a184d9430e90e90e950ca518c25aa19424ec1fc9ea465d8424b92ac53891996172628a333d85))))))
(br 84
(br 154
(k 9 18 0x9288588c9d644c749592c215e3ad414fc292609592824752711f22648c9d9254cc5051b5d42e4a395e4ec60a661492ec9d92948c2bc4cca99568d85785797627c8309daea46c8b0ab0bb35c94926172518579332762fc56460a5224a4a5530af16224d1b08d99230462aea08d2ac4f8a32e44a45591b2d4eb14f2b23045d5270ba98a2ac608b53ac33cb938d3905584f8933042ac4988d13e9485da369c9ea23e5248d85189f15624ce91a54e458460aea04e9922e54910b13ea08588cf182578a10e304e992a488114229260a769285c83688995e24d61043d3b13e4cd132b20da5c92728428444c6d30421c2bcbb1422ac4989f275290910912642449313e1aa24c4f8d21263545ecbb18a27c810811c6274558629aa1565f9628c8176369820bb17e30a527aad206097e30244d674a42765d942276b0860ab22ce52c304bf5242e410e5d9827a8b105d87b2746789311310e9483e8bb2ac8589392938d01055a3ea0846c9310b2028f8a13a54517508b15628d1f0871a4216438a3284498202a59c646c9395e1252ec21c419531468785d92617e2d441aaa1824f89d855a3e3144f8629262bd013ac2766291f19e17648caf12648821c579d61564ecbb1451764985da4627c519ae78824ccf0e91ae5ac13e5195556c284aaa9614689a4615e2522c2898b928c22cab4ec1ea918931569980c65595e2e46b85599e29c45a3614612a3d8810318be41828d3b051a463190e12317c9d92627c27c4988090f1eca081ac9f57d1309f07d172678ab2844cc89a7e19e2261722c4a30c69d88311d26620cab13b24c2be8993eb38a192322cbb02ed2714e2ac4f90e09f2764399e24e1aa9d95e18a3548989c8f228cb938c1166b83ea2607198a4f90e13e504b905d2fc32478a462022e4b542d2d)
(br 159
(k 8 15 0x15904e4bf0d611c8718c27d33096a764cc5a81ad4f08e5ec5aa7620c8708ca764997654d13011d3b2ed1b014e628b62ec930474832524f894a8644d5f0248608d547c9c850a523029288d8c6c193351c2bc24c9292927d533ac4a424aa392927c3153b13b29c5d9c60b6a669d92524e47422420c49a8a53c9c8418d72e61d2a98a9a8a10e5cad229e9989d85ca3e5aa362963245a8b112a24a5f84589354c2bc630b53545a89507e6a8b512a4954720c5f8408b617e31831aa6c182fd1924a999d61622126483acc924e4a86b38cab1490d90bb3c52d14917617221d2d5044b8788e929c474749561e29e89e838c9f1769691d0c92ad0105a8969065d82d51323a25c930c523a4f85c9568c88c9270894b48e8999532ac20cb52fd0b)
(k 9 18 0x2c42c4c91474f43d43d5791253248e8a9a3e2a6214a09ae5f84f88f8c122c6490e23a424e90bf1ae10a6484f9721727885fa12518608559924989383c9725144a44dc9c94521233d6302fcaf1ed334ec4cc4cd25060a669392d212474ab09296249c5193e2764a49691d24c4a45145152727228a94a762524fa860d74f49391d21216a1e24a8499ea35421d7b19e2784e86091a10ab083e9620ab2fc950f524a554a30d725a9e8c612d10e9e81643e91a2ae5587b2fc8b08f1624f8a28a2a3a2e4849d2919760c94941ae928f1464a291d0559451aa2e51d0b911d182438bf58c1265d8919563246a89f1726b85cab29686c91d0a28d5474c10c14b424ab48b51252e4ba92d5042d4a2a0220278a4e8584ec5d92315928a55826c9299267a4e1768489289c9012544b4d516d16d25a4298225aac83046d424af1291290874248c9aa1aa9e8ac94113e205251460f25a97271855858a0228c4191d28e15e999392ac50c872fc4648e9260fa5c89f095176465090f12122c4d508caea5a89291f2324a45a5271694cc9c99227623a9388ea1613b32443a4a24a38c59d1d13920cab12621699842d831454ed1f09f28a2fd29304eb)))
(br 154
(br 79
(k 9 18 0x928c925254ceb11618291849c494eb3050b12912a3a42e5591e26189488b1d66b8454c91e22c4e31591ae1192a264899a023a5130c31c62ec85a3a11d4e478a4618644c74a521620ea608c90fa1c620c6315f35c3c54d2527592613344c7892512316a564898f14a4252898d708d08d44cc311338c5583c8c142d152844748988585da261132ed271a414e608a315612a5d8d53ac13a3485d92a6185a9ae0f220422c3ca262747144c859820faac8238f23c4690c108b44c3ca960aa18a4589d2c448c1c4c31567483881c4350aa1e43a9025197210605528c204790872263a4859823c4b90813142ec6292a2d830c9d16a14e608b10b135c9314517f44c44cc50710f20ea608f12e41025d883296246458ab49c6b8808619e28594296867822649c6b2a63c56b0b9a264dd5b30c2262a6ad986998a9a961e230c58856a9624c94896a269184e49989530c4dc67a2648cbb0950f11223e8a12520a65d86b0951d2619560b12e4788a138c162648359821623051d202296788998c3464305292267595e0f21452e444d59156172b398215a808809322b250850817689a5a5ca520a7304b13d40f25889105649d0e21f43c9374b44881e4e34e48a992284a28558a2927274274e32728084084093213a808a14a4061a4e2be89a8a80849d5f1134dc514ab5049c84b55f2662b2759234a4c10932662bc758919862525cc91a4e162274408588af264a33c4cb)
(k 8 15 0x654ba96a5a438c8da722b41569c9222742acb3a2a0558e22c559505811272c4605192743ca5a1532369d867a324882c49c82744396256a9219e30d1913f22659c6ba828a88a82ad614e40aa8aa922ce1e40faa493a96aa264818a204b506d16a58a325449910b22a5084882bc914742bc538b11462ad2d01a52d1226196a13346d510bb15e2842be8d93709154cc311b64456448aa209128561454e90d511f4e449c8c91d23e284b50c915949c8791f2324e8538649c62c45785095628c284324bb17e464604b12746048e96a96a021012ac918a395e08728e658bb0bb3542ecbf4ec29c5886295e2ec4c8438992fc24ca39552be658ab3ac4ec9389133c17675896a7232c8d8a4a465a44b49935cf1))
(k 9 23 0xc1832c1cd370ce2985c98911c658464cb23a35b0609160c632b622c41a2624c1e2b191323a2e45aa962ac94abe4cc20c0d5475430c14a42329686344d5f2661134b4849332720d919232c6a939535190af9272a26aa3a30a9492560ceb07591d464999152527189488e8969c6514cb1761c612538c94aa27584a5514cc38ca598aa3844d2525249c4a5432663144949488998a71aa614324eb5888ab613322a4b4c927224e848585673642ce7595344495143266232445751e44643c84a860a92a18af8af88756c57d6b15112a21c8304790e559d6252a988a88aa3299ab20812929486086ca52af95329a7484985c850abe0ea9b9762be4b55b0929092324758332c56d532228998622a50420d4d2021721724ba321d65582c58b2b23168e82ad8b1d65c88705cab2b184388312a0b6b38ac9561c68e9860b1404504d95142c24042ec459632e55f03155f2e45aa321067885855f444304306534bb66c5b0eb52d134b44449684588991d20ceb1131725d9450808609e227513106658ab11505b3c48891d15f514274524b38e92e4a2906095444ab30c22d5349d0b))))))))
(br 128
(br 99
(br 133
(br 101
(k 7 11 0x1564489d0d21d40f21a49b093424c104b8da27a4fcab0ab4d491093933122558f61092ac5a92715a438569430a311c2d8970a32ac9f14508503cabe17c2da422ac892941128e89e982195670fa6052d04b487474f105546d4f493a8a2942ac2864d53d2d4d70a286d194aa8c515a294524a342438c5f88716499)
(br 136
(k 5 8 0xac92d2d44e9325242b295949304c084c44f8d2a49821e43049d14a25569)
(br 143
(k 7 12 0xc322d2114614654839b0e43ca329605f52c87986568a588790ea181569388f28c146298732b4224c365c1aca0887a5a4bc9303590e294891ae498909591cc1ccad12708f294a3614035ac64994312d28d1d0b70a71529684aa7e50455a1216a2aceb09d25a2d4489868c89384b9861465689512d10e2a69089527e558488730b710e2acc31ac2b428cb70753244389914a14658cab22c50c264a329d2b026493156528499ae3acbf)
(k 9 17 0x13a4c825e6a9363194e30c5d890827c4acc3514c10871aa848952b410e4a95278a3a9f96921e45c8c91b2821d69792712714b4749591938c3253113128c4fc56cb384da562564384d9c69387192112150c93855a66758514c90c127c324ab4c44844e8b513213a549aea4893852a424cc758485430a68e850d5f28a4652b0998e66baae4288486b90943c4fd1d0429120852acc10c52a4564b548450d330c10f22fd3113f2be23235d35084a7a1c69f8549ae9084d8549ae9986b89fa329788e8e345d57084a7e52c55c38c5fa7e0a74fc84a8617e98a3a43c4fc59d3146c26c6b93527e14eb3887ab629643ce31311ae38cbf4bd6524c14e2645d88e0554844a879294294330a718238c61a9615f0cca904e8951522ed0909935c304c30992950f05489910e319332fc18c5b8448ea12a4385493e3142a4c10549360c526d2b11e2fc991861121e4264a92945b127186558528f10b5156608790ab16e1891c4a50a51a4a908f3244d11d13619550c50d5316c4f450d672b614e4d84c853ace13e999ae2b645abe0b54ccbf1430a558c988bf2b60eb59c8f4fc14a52d3f38c59c5f8a71ae9789089785f8a713254d6742450cd726630d0f24c54c718ad94a14695828e5f8870a9484a55140ab24d670872ce95854d431164d84d97e27e71a3a2d21362aca29929880b65b89513e2d4e311e132538528ab1325f93304f94e05b38cb714a57d433ac26c2a4319921cc21e549261260c64f429aa61cc26c55a66116a191213622449873264d72152d))))
(br 117
(k 9 15 0x59c3e9c620c628a3a8606a2964cc4b2224f825e4858750c9a8e354c50c1435fc8886612c4cc39aa64f8a9a5eaf85155703e952152598a99127a85d51d0951452252127a9684ca225b84248c8d223a464908a53d48898608527c13e3054709f4bc26cb73d4294cb0a1a52a593e26e4a4b709f2a6af85b8cb2921c63d9321c650c874740c15d4f51372928e9560aa4b4c302445a9495d49fa724b408720c9993e10e558b718660a222862dc2ce99abe2663d8ad95625a618baa428ca4e29a0b9a4e24e998a92ac43ad62cc26a978b3a3225e5492650c16a2e64d4908439211c4ab32650c6490629497a8e24210e59c5592149c49d2b09116a9a82b45591226a48a3261a3e14d4e4256a6aa614d4ad2d12d4744e44ca2210a1a42147b11f30c534af9262be1064b44ba8e1265590e18212a4ca221862be49aa6b3859cab0b594759c9596e26e6184984d96e5b5534f425c6b84ba564dc2dc27a4996630c3d86590eb3849a7e97822ca50e225425a528f20a99365ccb714a2cc5390a1ea47cad18a1730c33d55f28610a2cc5596e314c10a99262dc25c4e48712924cf50948e21f43d91f2aca94851b)
(br 141
(k 9 19 0x3a425a5f55f3a46253d26d4f1732cc5b4d705daee33c25a748ba986afa862da3a46b94312a8784d84b4ab35cad8254c350d470ab0e953ca1a4e1aea5853c7b04ba9e498c315b2cc30cd74bc16e4c4ab186186978a19d28f83d96e4b9ea4dcb74b44c91138c1f48311612f38c9309525e16e4bc932be35cb304447b25e50c2dd2738c8707f10e6580972a4e32861ec871372dc38c8308722d470359ea2941ad1d08314724e3595335c2dc8e9192be49c9508e9527488f90e5584642245d5192551f0da5c438c5991f24c16aa184a96e16a8c8af8f27a88ca2261ace12a11d4cc599732accd84d95f156438a0893a7a28a748534f521ca38e35ac16616e26c939564a8a3a7a3a5530b34bc4c42864d8ab16629443a5a1668f91133c23e3691112d12d29a3488fa7244495054d1f2be1fae210e10e254a69121e4979ea61a5624e10a528a28932d235d1d060ad298847a122864c5390a19534e493826c4a92615674a62b987485a8994f4528999561369799617549c9896913d3051114b1454a498824cb29530d21564a9521525b8d503cad2214a50c4aea5aa7a126152a2a5e7aa2e14e12610a5b854ace4bc29c6b956b284e4911828885290923a35cb30e9119254598b710e24d1f0a50831665b92f3d43d452c5b9260b73d450493254979c610e24c49cab25e65a7e25616926d37044abea184d8871c6a78d704ccd70894749b166529310790792d4c30a7a1229a4d92d0a514d24c6baa615326d175cc1ae5b48c95628a28aa191930d1f04288e96a2949328e2accb09309312f22e3484749321ca90b31125682cc5392651c2dd2f1170892dc97936608599aa11708924c599522dca50892be0c62a63889511d1ac3e952464ab05aa521129782ac529122d45a47951cc33d521)
(br 135
(k 8 13 0x12f2947a99e2120692a4f52dc1ea4d9261ec4992d28a998549ea0f54cd272122121262dcf51392665ecb4a4e35d532ec25a5d90913925a939460c124c528d752c524212549ea24c968848f522e25e49966a1852d6714d25e1ea909490ad49c5ac2249b1763252d50c2ec2ed431292a64d92713352cd70979213d419e60d434b44b5114dc4d422ca6a8652d1f14d26a26a26a8f89516aa484494d3d45352d2229598625a2ca10e978429324444bca99172941e445856ca94b4cf49c21c67841a9a28a25549424424485432961434254f25e4d49311714d22e1263a8874bca385348b8872a414621ca950c4b53527c50c488a533cf513504ea6a26c5aa925943044bc9b3d42d51905a9124ac305354b44d4aa8b52ca9391130ce3)
(k 9 17 0x549ea23a0ab2a4f50b723a1d4930f51566b9660b32ad4904c966305110731062925582ad31444098a12419332acf511d14a1827a89990a59a5624e424598c18d71ea5149c855a4ea58474b513a0baa4e24c9c96a4c8bb15a0939065693e29615a9094aa181d44c96623a23a488990754bcb515a15a4f89f8bb9822744f9562724849385f2953332c4e478848a8a28a4e82749a96e6084a96a23226e848aca4e0932553928a4d42551d5d43d54315b55c2a52b15725c555532e68485dd434fc4c48e8f54cc0cb50d6517520d2709b4dd3d18727e58cad84f816d272724cc9b0f624daf26e21d2f08e8a4a4e42826c26cad1762549f16a304f51732b625c9309332d210b3085222528f519224cbf38c1ae8b856aa64bc5b841852a2e2c65b8b1a5e0e24e412d54ca08be47451d672a405f254f50a9a5a8e8b190e1465296e2128c8a98998870910fa21cbd96320d6b27e11652a4e55a560cf12712754c5284599e45cab07a90643a56a5833c4bcb74ac6b89350c2d615a28c56ca54854315b49c56c56a6a26a514a69560568b722d430f52ad53033c8b50d4b045844a42a18911672ad19060a6a26a9689a88354ca38418268832ad271094642b4528a313325cb7035ae652d2f4acc30528b345c4745052728e45cab08ba96498b3899a6a50d2f32d1f)))))
(br 89
(br 139
(br 101
(k 7 12 0x13a4fc13e4ea1223aa288f0b4a5212e4d49d236978a2a26608a51452442ac8d9452d484a7a4e41cc8d85694223c558a5484129264b509915a1227a93d51426462a12484424469422521229e92f2428d8d6060a7a4295507b2d4484c51294d4e90c115623c5149d14527246c5588f244b1)
(br 90
(k 7 14 0x126ac8509ea294591311cd1126d1323a1132848d95e14247c888e20fe7a8a54a415e608a13a42b226aa28b24449109e888ab248a3207530413e4a92212249a720c61ae558932a4244898c503d8a926a5f8d718a99835a1e28a4749d839a2628a4883d95e6986989b26a608498bf26a2145786b12a7886b91d2525151b04a8914ec2bcd74e499)
(br 156
(k 7 11 0xbf0a94843a446ca918257852ab211e18a9884acc527a2c4a52442422fd3b51412618257a6214915e98aae182888a926c17e4984992a27634895aae458c515a304314a92864ed490b697e4bc4aa3e08f12a4886d2bd0917512a162aa85582b94a5489da8a1529a89d899354d7)
(k 9 21 0xcc8f10b0a4253424260a7a23aa29351a430434d210f5069304b1133265490908aba8a608ad14a0c15149d1132427889085ba261aca14a42dc6095514a748788991228c85789d15a244528359322847481a4d31424aa1217e0e317e7887aa1e9a85f89146444ccf0c119e4d8608e90f11825886b1212764aca297e5b847d0924210958c25c4aa425bc87a7630658cb58e34fc4ad1b131242254748bf54cd309916e4249e93528a4c88496e0f66b8914ec6789882647b424264d752435ca49560c54eca509e8f658834d3b26a5244d09e9092545289b09a9e2588698d6508558bb19e2429a89a89a956608a993b25646cb73d4471291225249a8ad1622640faa288d9ae2364d95207d13344c488f55a42dc4ecd35143d487a6a608624b726a314548509ae2b4698e3232908988ad1224d48c84294526a2329d9554742fcd71310852849b0e3256a49e22eb4e23a4c44ccb49ea2ae524182999eaa290f0678bb28469857d132e60d27a9493048c829456a2674a4227e2846b91313f13f2144e84d982ab860a92226579e20951d2698a10c51422552b15744c304930508c144cf54249f098ad22aaac9351d22d2ab88da960a508da7a7aad24649a9521828789791f02a82c92e60ab227a4d46909e8bf2ac479521ea948948949ea8da8a15e15e46c6ba521b41ae2e9520da2a48f9a6024cf51a53d29a50c9d93126a474a29820d25343051d2524c49a9d24652114504ad1f47457ab24ec5656915214a13b5356948456448a6215e09b6051317e55c2fd1f4a423a9d91f2ae2bd193c42da55c8fa8a5549081aca11452a5290c14c40a1484750992545294516d16e7aa7a2aa2868e850c909a62dd451522420f65f98a4653b42591))))
(br 135
(k 9 17 0x5dd4d252296af85387b18633c30d294ec29c4b8d709db2a315371431c6a28ad93b4a52f097982a48a122647c969862ec5dcab8a719e0a130c7896e9d82c4c30f116a176498508b130d3b0f1129274b735c5144e8999e2488186969454ec978cf13e7a8a18539374ec4dcaba5e2524b49796e2864f9d69a8898f5135182186a892e29c274969392dc19ca88a4a9a2724d49f14e2725b87aa121324a5454bc6b4588b791f30c5385ba5e2126aa761734bc30c7a91312942496ace55c29d5f2762769b87a8d52dccf4ac1d6ad860d2912b182a698607a8d54acb70972524f875a6aaf8588959aa0c64b51b0d72ec1ccb98f5294524e312b2924b5294bc5645385295207346c57d132565b99e0528cf1429b8f619e4689794e19e458978c623c35c930b1182618848b1093304970608a9142948afa362943984a93514a514f1181252294c52dd3b4844bc4248999e16a29247c7f04726c458bf11e6188492d12d44c9f07d0690898d21f95913b18c3a92930c24d090299863ac30ce327c97084884a36678f5084ac64ec9307327c27ceb29c1fc1ec459262a21390fc4cc7f24c1fd1b2ec274d307b12c484555490914e48492930c17e26c7592646c244c318cd70a92720851252912911b2a49aa420a92728d89f4b42722a51b4240c29089910a3988d88511b5147a9821422b234860a524e4848b135430a9488da4247c47d551731214ecaba9a4d4f11552225447a894a8a13227cafa5a2522c2969514d49d2dd53)
(br 137
(k 9 19 0x25c8c87e09146c5aa5e12e3382e8ae28a4f937049b2e0c519c19d1911112e4f89d84992e31ace13eab832c9f35c9b83d49f2762babe15711d5153b15b1192be9d8e60e62328da662764cc8faf61261cceb0734bc2327593e5b83384c9aa152a291b0e615c20cb733c25a1434b4cf4dc30c67abe0a94ec4b49e87f17e3d4474bc4dc968968822fc7a8ae47c4dc0fe9b8949764f89712d2520aeb89261e22e28498615a54aae09f4dc56ace075aaea293713126e848ad93b4fc1eaaf93b0734bd1b0f513f2fd1f0af9373aca285faae13a4f8a312a2a52d2dc1294f4bb0992fc978a913d0992fc848a92dc2fc9e98625a4f9aea981fc4a4848f128a4b8950ae0788ae4b57155c2d4a295725a9b9860fe07f54c968af9534453711119c16c18c6196b0b634c9b8cf19ca9ace22257c6592e13f25ca29374bc9f07aa8a2a222299945304548aba122ae9d83a4508991cc4f89998221454a5a5ba562ae1ea0c12dc691d2af8748c130c548186ab8d70609aa3c48d96e13e96abea684f4a2ad616e6196e7ab022bc6592d04b9822bc96aaeaf86192d4dc4dc63052ad625c57c4b942142618a915c30c2fe5a55725a3d55f27c55c9b8f61862ae2dc968d71521527aabe47c934a40d724c30c5755c9b861a5a27e26e57d2d03faf6ab96e14d09b24d5725a4f8285293d44a47aa3ea982a43144b9262c46aaae59c24c508972be2a42b9ae0bd97e2b93d4dc35c18c970c515cc30528ab9ea4586090a0d21ac9708512e9983d86b2665091f1571163a43d9265ba7623e2140e69d8a14dc2dc2b95267a4212f06593e4b87b15930c9d15f27630cd70d754c678235450a11452649d2422a4b709094556435c993544842dc7587a8bfa5a2a5331820972a4508ad4855f4a415a1524a89d92e2852109519e2d4458c34b44649f4dd35)
(br 141
(k 8 14 0x74ae6126adabe12e12f5844babe30c3dace0699ea53a3e25e25a2645492a4e49e96e25e2dc6995128659cd70ab2be5d4608c54ecaf86b962a58538ab2541d6888a5aa624c54d774f41824cc54a7a51435c214eb27a4a96e16a276659d216e0488ba498b525c7584b95e35c39a5e15147414e8e8932bc8494509116a514731454ec5b99e9f8f51d229cb3abe424a2888a6e0e957c9b98613630d5315f1114dccf11912a4e49e96e12e1b425c9514e12a304b70eb2a52f4ac29c35ca695f2ac534c319e050abead92d2c22d29e88f8eb2624254d2dc2d22a474abe1263d5534749b89b89baee14e5589b8d31562b8459ae1822a49711f30c2ac234a72864dc56abe11f14e3985892e22c4dc7b1522be9c96e14e47c9b99e03a89757c8f8af86b0f625d670b12aca724d3b0af0fe294498950a116e4b835ce916e1c4850a12d42844d85094e1262565b92e608468b726e25c6b95215225cb14bd21)
(k 9 16 0x9697e4c89d14210a548428428a99362647313a608af8348889622849715f1425b85292d25224250a6e61832d2f1824fc2149092922214e3989494925a4e8948b14655f27c4ec498ad0a92aca18c30a90d54ec35cb11294bc61a3212d2645499e0d32f68485fa5a186a18bd8f51a626e56a66a9834cb725c5b9110b74744ed4d2a6588569192ac6785a8f519eac835c759560d66795352c2762ad330d73acbf4fc1eaa9878a762a62ad2d0d528a35c55a7228a6189799615317e6b87b06b932464ac93b2dc2ac910d52bc2acf512d122304c34cc186b589f9332722553b0671865f8a30c34bceb4d41e24dcb6849a8a0f52eebf9392ac35d4d4ec1ae9a893276a9849a5e18225c5689a942464c30b4a764cc0f534d3b56c3d5530b59826196e1ea2a4cf4840e65384b89cace9d84ed63242534968a52722763996e25214e7884fc5292a484ab08b54cab99e1561564eca494e0e65b85347355d6b0908e633c529294bc2c45b88492e156488a2929304c34ad1f)))))
(br 84
(br 139
(k 9 17 0x1530835cc2dd5b2660d621c488a52124ec7aa560948f12bc6b86493a2d435cb70f131467a2649827c458b523c514c517e2ca6780fa559ea958898a998a788514c126e182a18b50f13146b8c946c9b0ab13d1ae23e5596e10a4d8a51620998ba558214aba8a4f86ba6a648b5047a3208f27c9b31459421c2ac9b14a42835c8f0632ad3b08b14a8f97e85820cbf04e87e4d8c49ae44c4789595f26e1993b13a3c43da262ac3c49f88f13f2ac214af07b2744ac9e8bf1363d5451374e5331331ae50c4ed2b18c35c5792b07b44c3254320c6b16527616515e6b855a769e89ea6e087a861ad3d0b54842666bace0d720c5586b126ad835a6e7a8b189ca4e9589c94508f5947a9368d86788f11a21c5f95a5d844c7b17e17e4b89f11d0852bc10a57a2618a84a5208315c15c9f10e24cd70d70d71652ec4b8af20c2ed3b1268d89b11b0951ac5a85a9364ec16a214d75cc2844da5612a16a44884a568f9560da0bf1b41b55505b242ba92a17ea282fc38a8a2b45146d1142c28e92921427c4284fa521364986788713e3482e8690da5898a788bd844c6baf69a88913e4e9a609e8d2139594952aa2d41a53514927610e42843842ad2b2a8a272252508851f52705b521171252325451451a4a10b71762fd5712614548449a76898678852442ca23c34a4a94316caaa760d2254aa929095324a106992a304934241454ecaa97e2ec94893294234630be11a258a515608e4397e26c2fc4697624c3049096215621c18cbf0871ac498959065b89091214a5a89f3d4e3)
(br 149
(k 9 16 0x6288319234ca7069b3625e7194617351c898d32fc5d83ad4714721463014e698b551d1b226b581acbb1a61ea538699062264d84ea4e13a324508428c14a41ad2f2a67588989a9d63d4528b525e7193e0b51423583d48726e49c4b9821a654c43841ad68f85091f11f424c90b194a5f9561a611d2ec4b96510f34c5590e1c6254558a314e6485398a1413ac8991f1465fa7612a38c4b45951d0a32ca14d2ca9692a8985591d0ab46c2149495344c93a8a14544c4a50f27249d351f44741426988546c2266993a28c284ab096a264ec849c647c870830a28b52428d9a62ca534979c614d23a8d97628c38c4ec8e95f2522d6359a689821cab1464a51f3d41065594a1c609d3d49a8a730405718c4e8d628c7190a28a0d69092914650838d672fceb2dc4d42ac6490a18217624260a4e524b2a4e4ec8f97e0bf15642a3a4382848717e2ac34a12064a124747d17e17623e5f8ab21c9509f0a12ac9b0872d42ec9109f12725a5349d84ba264398a13b23e5f8e317652a160ae1a62dc4752d09744c2848b46c4744d88d95344cbb14612d44c25c84891284e308522614546d2d49c28c43a7618a1764dc4f89709f38c4b4a344c38c91113294938789368788da3e23a26c488a52accf)
(br 144
(br 141
(k 9 14 0x44ca785b54f14f5853b055a76b984a84aa9e4e45295e16e11a699ea558cf23d4f38c872264bce321e51cb708747c162698ab1066b8a38b708726d5f05589b51c1c6bc96e0d351ca792f35c6308f14729e718d725d8f0e31a62be5d90e16271a764bc12e23c1ece34ec930a728a698f61c62be1d90e1c64b88e8d320c2543d4d316a4996e23e4dc6b95614e2dc53cbb18a29e52a161476245890b11d4bc589ea23421c224b7214c111d21621c589ae12612a968af14f214c90ab2943d4b518d6713b0b12dc558cf0e32263d833d39234224afa3a11238d0b22c4bc1ae528c54e444d1d0a69ae4747aaea2724745d489a9a2e88e85299e1ea609121ea5cc9d91f26ea28bb93b0af4a41a6a692a31433ca513b3d434c6793b1568e88ea165154f0a29ae1268e85b9ea294b54fc0d28485581a4b715617cd33d429ca19d612e1ed1314a25a24c9b0bb0bb42c6985b96a26c11e22cbb16e176429563142dc559622162acc935c2944b49b33d53)
(k 9 18 0x94a762aca30ab0ab305270ab28e1ece30c127c38cb708b24c2925d4f5276a9849d4716e27d4309f1472ac719530949ea5b8931454ed3f0938b99472ac498b73045793f4cc26626aa98f629d373ac2dc35c578f511e2d4ab0b515616a5ba5215e4ec7b0af276679a60c123e2dc1ecbf13e24c4b9373ad2f05704fa525348f07b10914a35d2909323d3b04989f23c56cc18a314554c47ca5153315293ac2dc628bb3c412a4d496897a8a4242ecf521c3d45a9262124f88499e71a1e0c605691e25c71a9a1e28e93e1ae1571ac55d530b52b47a87aa5a4f87b4a410e2be9393e4dd6b0f10f11c624c38cf518c5ac87055d1d57c3d49f06b11656847c971eaa9a525b829a7190e13f59c8f12949c4b44da6e25247c9733c2ec1ec6b83d8692dcf106792934c970f12e64988f08726e0871ec972ae718498870c53c43d47896e4dc4dc9f9c610e678d612e1c64384696e1e28e95a9da262763244eca511a24c4f843d452fa5845153d21c21c4ed470c95152d0c121210a9694d13b0852fc96a8a2945a8c625a1764a89b042a764d4bf1090fa8f8429615144b4a50d32d4ab0a694f3144d92d0d32ec5a8538528f634cbf3c414e60815cc921453c9515725a9a81f4c11062ac4396e16b51444d3534c4d45154925a5f8b538d0b))
(br 159
(k 9 20 0x2522d455849aee51c5141ac7d13b4cc4ecaf0bf3d42acb52dc4741acaf33c2dca98514a096e6b8b514715628a2c428a6b8a74f4b70871b423c438438993d4b503695e23ccf34c21c8e8578da29c930c519e24c910579060b535c8f95624d3346c2ac0c921c8347c9d9330c91ae1925595324c2ad2713e15335c9996e23e11f10ea393b2ac5b9332fceb0252b384a5694f4b708f04f485276a29ae558a092233c4989e88719e368368911ea9c8a08932524e49e96a10635d3346c1628d8cf13e8c9760368912bc2d25b9ea3ac4a54546c5150926671824ce31d697815e49849976438e30f113a3588f05b24c21cd72ec3c44e92e2fc718d34ec1269d9320ab92f594bb29e20c4588d9a6097af655d3b1ae2d4930cc1761761ae24d3b46c870871ac4b84989753424c9915c15e498c609735d530970284eb1ac1acbb11617693abe4dc718718bb54c9f04b48b23616521cbb1061769995757ca98e30569161ac514971c69d804721c4f8d6af9533ac1ac57ceb10646c930932365a96e24e11e9b85d89d94d23c5b89746c2364789124c5a44888525a14a5a88da8a7199e8986284c8631f455812e8991f1f5450aba12a784b436889a8a84a7609347c274698bb15a55c47a264382eca283c4bf29e46cd31564390949c24c3e8831452fc21cd317613b29d1b1568e8478418bf29c4f84f90e24c21cab0bf2dc13e938b70b72acc913515a5d84998a75825d4f2322ec718ab2442ec4b4899a64745f96a05b97e418e32950b)
(k 9 18 0x11d2a614b2fc4b83d9169d9a617ea98830759394ec930f128c2144a8b517e55a3e0eb47d331532725d8e31190948931ed1f4bc28a67818c9528a439530bf42424e9d9432ec6b85f93b13e7a89d89d8589c6438a992727c26ccf34c24c4fa661320633044a47913a22c871290f69d8a98ad8e34bc930a7a524f9d6878879450c521e848558eb12d4244b54547c9e87892d4cc1d671862a1235d2f0698bf21278884aa60b292a4b46938c5589692f514136968fa93851d2d0bf4249394516a8ea1609d1166b94309d93a7a8a28f119e26e8788793b1ea49c43d374b435c7aa3223e9491d34c1acab0baa3e1272ad390ab11f49d451b111f25254c49a8a23ecc878b024e50f3ac25e3ac5ac969ea24c4f8cf43c579c612910f16ab09531469683d49f19e126a98589530d327c979410a11ec9d51424c4faea25a2dc1161ed0f2ec5ac27cbb0d333d450af3ad371790baa5e4a4a11262bc515812760bb4bc4f8b70cf1372dd6b2a626e9d88b4b4e344c23e5595309d60447c47d4f1562b4524bca4ea2887844d4513b1f52738c55c304eb0bf4ec2fd1f034a921f52712278a169a91b)))))
(br 79
(br 139
(k 9 17 0x6090f0909829b854d5f21e4dc18c6b0c14cd2b04da624783a44386b4ac4ad3711e558d7047a9228611643d4926c2155708535c2666b899a5626235c84a8650823d4310635c5253324d0b0c115a2d4274af14321c52c4dd09266a49311422ea57a8644426e9894b5cc28a989391654252b0a18851e22ad490bfa92508af2225cd2726c04e9623d85096aa988b1562928585088b50c24e5a88b142a59ae698418a10b51822b4b98429ae12124e3d95e444d313123c3585b8a115a1ae5889494531420ccf11e2d45ccc124c1949891909086612b285090f63c45a89d1ac11e7a88e34cbb12924e55c988b886d5140c13d457ae2182368954242b26086294b16a54d8112755c55ca2a6226eb9a42252182788c0a8a14d55c2857326e3d5210c14453326d13161098abe8982669c8ca1420b1194c11b44d4910a50ca2b50913121545109131256a29112324d45152727442411a215331ea9093109389b2c443a8a18c3044cc42a42b984cd2742c49d2b05690a26660945212274832ac14210a528c526a908848aa15a2ac5da8a26a9c8424ad2743148e821d4951426ca4aaa2629a982949960a109b44c131514a134c244931213d4b521212612b0f61f4d3284ab9111ea10a4d96e10a284849571ea444bb026d312142e655c8544c4e8568a1424c904c4ad1ea9089113a24212e89a8a4e4528ab169079484b132ce3)
(br 133
(k 9 18 0x1c68c88ca6654429651cb3a3a968648c343c4cc96a261960d24e92d0cb3c527071a5a4c453c29d4312d38c38c53ce91e2286439968e8658a70cb0cb53c569a693821c45844a4e38d2d16e25c464648c124c31456aca14f30511096ace10625a3996e15a939a61610976155f55c2b4788970b4acea284391e0ad57d271c665a269f84e893a8a1767888c94526643c465751e242884885604214848c355c25eb2878a6210e2654529a18644d352843145149b21216e20ca9893abe55d1314a15744cc30c5176292514c10bb18a5890e0fa30c628c928d2d0ab0ab3045349d1c64b51113513326a49d511614b48489693f38c2ce1869a93a2b45889a9420ea21ca698a4c4f10e91325c54532d2b14d0b55149a844ca182347321d4509b1d428a6ba9a27e4cca691eab8284c33c4284438d338c4d4ab1570a18d2af9822d4628af8d71cd450d723c49c4790e18678843aea2a62146b8f15342d4e30a11825145a956a4830c2a655936a3856c9b21c51d430f144c2c4699c60893c4a28e32dc21ca384a8a528a618eb1434c40f243a264783c88912a284528b71622d45d8399922ac424d31c653822cc91621e4464b535d2d06d0438d72ac850aa19421cc514a0ca10a2348f25aa28568b126a314f11350f2214e332d21)
(br 135
(k 8 13 0x12d0a35ac1f4bb12a968ad10612d59c930d512d4dc94942898759432965384b4c909d1e26186196a17625a588b53ace35249a8a31351465b85391a043a8a619094a4938cb8788969c6b389394e26a9b8509494a4cf05d99e2b261a2229a5243ad110c3594968534a125a3ad3557cc314e1a64a8319762c451820d352ae30294a263ac54429c9b896ace9a8d3286718948538e63c49b92726d5309b99e2ce3589493544c51859c6b3ac16e4d86b10e5d81327a91159c17643aae2fa9b9c621253a5e959531c6a38a39eaa198653c958a39d61c69491312712b2ec4bceb094a56618a89c651c1b45a8c116269a8a0eb21449844d291c6ab95724e2aea9973514a589792b524a19421827aada1422865385a8b11923ace30a8a5a3d438cc99422a6b0a269a86185146b1d653c4da5623c51450d0934c214e30a1953083136a796e21c28aab92e23c55c968f159d1353521)
(br 137
(k 9 15 0xc494d15a09958511096a22ca8789454742b4475694c44b45da6e11d5148d05da229382d82b6969ae2d4609d64dc9381f976a9832c4b48f1c6b385d86b4dc4452733c16c464cb011a608d6758af9963687886b9d63543ac73254584bb1c61672ec514cb1c6b986592e9782845a87193713aa8a7e2ce545330c12a626ea8a4e1d61615453360415a608cf1d215a2e660857c9d2c4cb2ca132304569293d4132659221591d22b4c125226e7a9420b22649496aa28325610eb54c9381f4c909d2c45a8978cb265450c938c2fe1426b85a99eaf9274a422c5d94b4dd2d4d44fc5050911109aa4e6785ecc312d5153713324e5b89b8a696e4a5575ac1169b94f15738c4dc9b15759c55c9396e16e4188492ea985b92d3a45da6e1162ed270a125a6189992720c1cc4598555c1ea26a50986358324831424a4a98bb3ac424399531aa4a4214f11d22849b0b388d2224e86288d2627892732d5f109095544788a9a8a4d52f4ac30c1166a8790d52355f0c32be9b860c6354c1e44dcc11d41aaaf90e1351312e6ab85cd574b55306986b07b20cb710e30d6b1090abafe47ab2214698c12126a8abad217626c4796708b35d5318925a5a48c9e2af8958bb1450b7176a999234c628ab98232d3f5341c623c6aace54c9393733c54c2dc9f87a92d4dd710791533047508933c30c8707510e0e655c55cd51313c49309313726c358f11372ec7595e0d71cc26c5d92b4dc78a5a182224f506532d5f47425aab8698c3096a6eab8875ac28a61a4e29628a9389725a4dccf0c4a5a286ab89b92e26e93aa61672aea28a994f286b68305575342d5350af16a2843253508b514abb020853149a850a8a2240f26194a28a284b54b41aa214a13d55f4a521)
(k 7 14 0x196182c394b50c25260a661ae6489999619651a421ea32c8e8b5292418a294330c2526588329e35d352222928c83c51d24224228ce322213a4a4304b757c38c889622d422c3c43993628c534949c6a9826c6315f54cbb0c10b3a86358e34bc3c425c41abe50c28d2f28a2ae51ce3252658359470cb2222849492752c0d649d1925228490abe14d242a3897ace55ce30cb25c142ca88d2de13a938972ce4448330d2b)))))
(br 74
(br 139
(k 9 16 0x558a4a6610a9393734c1cd130a11265249f8f538c1329ea361432bc2562bc912ec5f83c8bb1226b86ba7623649824d1b11f24421c4991f2d4634d534c2ec5781626995e5a9560d2444499c69c8718d50e34dcb08324552e69885d9ae4ec57b1a13622485534584b51ae4c49b15a2bc2bcb50b52c40da348c928452a7a1762c4f50748bb16e2bc850c96345882bc852242926a8e90bf3246d1610f2524b54743548d8a52b215634d1d15938c33c5f9ea1ae8584d93711e2ae2dc509c6355135d5211112742fc0d29e91d2b4578a10ab1d238c2644911209238c791421aa0f2718ab5d42a96e0d21545783d8ab6347a9491265d85b8ab0a125c4d8bb3245346493a8482fc578699ae9a84486997e4cc2bd1b1c61560af49c9d9a624e71aca1a638caca6a9c913071a760d34ecaf13918a8491346435d210911421642fc4d8d2524565354c42aab485f8b746419e4c96a14a38d0906796a2ea58ab2212464bb474f1)
(br 149
(k 9 21 0x8997e2264241e2358a717e2ce50cd51c69d850d3b5ac8d97617ea385a816a898e32ed3b34c4c42951f0e92ec50843992558325130874d4758f51892324189b09d3ac2748b0b610a4755721e28cc91d2968648428693125647493a2a818a4c90a3a4610214c93ac528969363c8534c92b21472a610e8e855abe4bc9d9921363c864a321922ad5921410e649423a5210718eb1e5390851a628426cc52d446c7a8308795948e871a5a23e6a82951f2ac5049d424b70792a62ac4889d053455aa221c91162888b507514a84817c47cb710e1fa5a05f16e4d85b93a09e15c2f9162443987188d9362b44e90e2ea2c4971a415c4384186121221cb706a8e327a9086d26a2744ed0925c5a9420aa2325249c8c21092846d25a1412249a93a08718c21c830fe1c4b509b12e51c3f8f20492d48c9627a9860a12442451f0c32d446c7aa4212114a30d1b2ae28c4853716a9685a9e228671814248ab23d45a87195349c90893a5a4ec78a1e21e09b53425d3b4843f89089b2144b4a30872d428c5d9228999e0e321434c3a48c89d30c1cc6196a2fc64aa20fa16a4384e93647414224e3493a474c30b51865583126493a2d53114a968528d50a49aa8e86aa9a042abe4b474a3a5649385ba26a981f5130b721c284c338d2113f0ab59438c564ab13a509750ab1c62fc628879aa2d8508a49aa54c5d53d0bb4b44e8d28484d53b05fa765d8528b14b421d1f1422d44b4c53c50b)
(k 9 19 0x998eb044a8e8d8b124e44c28446455c73112649792ea2d45886b93129e8d8e31d644d690a165452ad22c4448b52ea85b122162162c4214c9655490caad24bcbab42216325610b113113110a39961324c88b5112b8a5a5f4424186a185599729e50cd70c94251b030cb71568d9d61ae4c47a9a60f546d371891a638d27056a325a4a48c911b21442464ac215a938649aa9d8968bab4216228595078aea354be8ba864a12525890a7162285951a45c4b4a6221252a169e8508142849a635c6a96e0aa1422946130c2123097631430c5686291b113354a4829ab2508a791e3c85583491e18612e528b71e4e90c51aa2b45d8cf21408f30ca3236284214ad0d51362260f63549b0573ac3ace3214b711b2ac46c718ad154186518ad14f47c508bb156849922c54d01c8528d23a462ac212612d2dc853243a43cae214f325311892d227664a7a126a884fc35d69224225591371752b4e90af8972dc9d84995a276519928983154949c18a2245aa7611296814e3685b90a9d89fa5a07329d5f0b724c1b4428bb2acc90c90c93555742c5d4448c906a8daac893a921545a9628e89b89ca423d422c999390d719e07954cb71866983552116b4dc274f14ec2769b89d8bf3c4eb0eb16a55a3e09b98654d1f4bc4747a9c627649c13a6b89310e6985d8b13d43d45d9c6036992908a489d992969390a12d44e49130c27236822cc53c43c49d16a1532c24e85a932969d68789384396a47c54c2745a87938c2ac53a325852d119244232588564b08da1aa8f97525a648618d7285210990b116a8e9310b1132758349221d6a49e28584389323e2b250818638ca11eaa893a1462c429e2fcc91861cc9d16a073324325371e44c8e94b4186a892205b8c9285372c22b41e42bd5938c1e4649aa2d48c82a66aab22d4354c929a5882d4733a52144d35)))
(br 139
(k 9 19 0x55c324a12523d4a489919610e09b52449a2626c4510e1b4c909d0bb284590d21562dc529324282c88993a2ac369122921a465927262588265352444d426c489620912c4d50cb1766286594a9c82eca10892744ec6591f3242b450a92192368b11224e5690558da1965793b2920bf4fc9e89b14949c2fc474874a4525310ad24e58498a2615a9ca8a129272a28a2a622b2579131eac68899a650d310ad4745b88e90e0b744caf0e33d44c450d3d28a11e9d8a19ea8d90f02ad3d38c5b85597e2265783693d28a4d85d9451a642d4916528aa18318e319215c3d87a96265a4e2aa515395a43d49c8af139244ab85f8f543d3503e85692223a438af4fc4d85b9ea0913544789a93a284578ad95629238c5253d2724d54715a93aea6082b4c113d2847487914a1263d4528c51761ea294b70f514a4c82d88988d9964895e1ea1a4358871d24e8468a51ea314a11640bf4c49327643c182558a516c226609ea14a6586595eb88858559c634c678cb0ad2ec628af0c118a50a920cb10b2fcc119226c2bca10a13144e8da848156608bb16e2bc8f90e13613669850a561ac478e32c42564ec8f927272438d708526c5797e1592968e93b21249c2b24a51f31e4ecb2a8a1628c8b89295341b53144cf105f8bb42c42c3142f8328891625f847cbf0bf324ad44c6b92618a35c67942226314a50418d72ed1b1131130d726e57839aae5b8cf0ac9ea524ab8a12ec46c3d4b754c224a4a164d81428591f276a99732ac21c3d4234ad10e5f89b19e10e3d4ab38c1624985092e2dc21c9b0d72ac2c48909323e569a611a1c65884d9762fc33c8f0a28f52c45d85f17e35c9312e10e1ec46c5091a2365895e0a12344484748726a6483c9625688e87491a2c4a532d21)
(br 144
(br 133
(k 8 15 0xcb88721e21e25c47c4b96eab84d95713b29d5f1ae182619ae648c111e9e817cab16e29d2b0ab18671871962186284ad08f99216e25c539820872ac618649aa314a10871861f4b111c2c4a50b723e16e2ac43a5638c478958e329c29c8992e35c7369c4d4568d511a2fc5b8508d50ea24c0d2498e91424692d23e6084698a1d252b2218a23e6086195a1d2528ab96215a2341d66090a3146ba921132dc2ceb094e0eb5fcbf23e35d3b06ba7653411cad14d38ca15ec0c14b47507527628a8f95a09b3245f83e95611e6b90a29a588a10ca0ab53411cad2b22c47488529489)
(br 137
(k 8 15 0x1ae2fc2c4970c5093192294d70578e62ec23658957093474cb0a11625290e0d315d3702b51d24c3d8b11a64ba7609b5149e825d5747447424d532b4588a98870974a55907a8af2345acb14d421454d570852b42bcb12ce4fc8fa9a11209b214af11a2c454c970d51265682ec8515e2f64983989311a6aaaeaf8588650a30c925c7d0b12fc304589121262bc7a95a9d84d8d71125296e2522bc3149b8ae4d4252ab93726a5b869d0f12955c8712923e93828c890a691223e7494a18a4d4b111f2b40ae94942a985155725a2ae9e88fa6a12e2dcbda6e13d4a52760c4a49b1625845fa8a234448ad0555d4224568ea23623c224f12941aea68933542c44f4a11969aabe26a2842c5450ea1626287891a0f52c4890872b415e2f88f15a35cd50d711a2dca54ecc3)
(k 9 18 0x27629c50c2946292930d470bf54c252af96e2b654c2ad6b1474a4af8a98f608728e659862525b8948959865cc1e2c3a8654d3b49c2aca993b16e9f896894a4e5ac29c95a7651c25c529861c630cab4dc24c3d8cf15316e958558659622dca302acf53044248d18a2846b8b134c28ca3864956156499d614a15754c9b8e6224b694a234648c117e2b4286a5a8a3149a8a3a56948a6854d4729aa18b6a762a6a291e28a1d4368b59ea5d45295661a3e04fd4527a50b022ce658a2a5a3d4514a196d47c59c3146789b25c1868f9430af26cb70ab35d4d26e19e544b58b392b05399e6593714324c2dc49ae6af8b38d754d1d0afb0e0a70cb50d5f11eb3850ca74dc4dcd70c298a464a294347d3b0b70d711947c1ec8c9120ad9124189b4acc30f554c464e30c127233c9d88708914a4ac50986a1815e294629862c5830e30c514a61a5633c38ca732d4746c1a63ac9310e0a516b2854530c5b856d1b4b4424758a99ae2ae11e4d84b9c62366b86285b94a8f98621214a30d4533d4d0eb0d723e618284c30a121c679c69a8438539c610e6985099e0da23e3d4a51aa3149a88fa8a61a8e05b94e2b4bb162286438a50bb35c4988f88f14e2a6324d718216e28cbf3ac284538b111e698448a38be17e9b878895a8a47c9b8d608915c8f8a1a8e4783d4a135cc34ed0f)))
(br 154
(k 7 15 0x54c4b51323e07596e968c52dc5f85da26878f105ba1e9c85da4e0a321d1f4ec3c44e48996e2842dd0f57c10e324949d6a385b8bb33c44c324608564a4942788a68c9544544f5272878cb0b10cb3243c8e9142968a2860a1e13a9693947cc309cad61423d4a2a5a4a4ab0608509e223a2fd2d21c8982b2789424b4292a292725a4e986061ab22650f2450b)
(k 9 17 0x9ea5a59d5f12d3a48f875a8e07190ed38748a11364255f0c52950b064a8a25a608969452742b45089d4253b0a514267847c7314a3d4ab08f9562845285594e10e44d5f05f95634d470eb0731d6898608992122746290e3d45296e11314e2fcb70bf3a55317525a564425511e26784c8b715617e1a61ccc11763147190e13a8986294a858718a396e16e2945088730c47c5f95616e16e948748bf2ad5305098612d3acb7156af86291f1e21229c87f13d43c9699e2225145152d42d9916421c514b114651c588a124e61ad6212859530b126413d30c5d14628a588bf2ac1624386594e18a50898956af81e4c51862eccf0c10854b44b43290959421c618cf2526285949ca76444d50c115633cf56b414643821c93a8a28c84a7654c2c45f8a12ac19296850a12276a288495685b0a3687a9190a512910a3a51b11f4742829fa2618623e9d9d642c1292dc858c5214678b107130d0f5143c830c89142294274528c51624c879085a8a0a30fa4c4b71564284398a64a5a12943c1651123a47c858a89471ea21d1b09d0b75149d9d61d642d750ab1925152d3043043d43d5650b72243f0f51d232430cc10c43d43ad474b42750b0899ea9d82b45190e1d65b8cf1562d828cc309933ccb424182428d5061912568c514a232588ac94210e2ac6793278ae221243c50c4ec398589a638d0f28e438a2819e9bb5e252ab94d43c2765da4e51c43c9730c29c3d4629860993d462a8e142a99d60a31f42ec5190e5144b95708711a32421cb129c1aa324a71761465f9362ae12e49d450a1314c342d49)))))))))
(br 122
(br 132
(br 139
(br 137
(k 8 15 0x1453046582cc5e99e2dc17a5b916b184d822cbf16e6a815cb316e09e4995730427a5792232d550abac208d24c644b096e26c1364099e28665a8a46419e2dd5311a3552112903f91a24cbf18232d552b42d22524692750c2353d25a27a9f93727615a304488a916e1de2a44784196e5e89694a27a4685999ea985c89102d95a549aa0a95149eaca5d838c514830e622c5096e26c5b433cb72325989e9452f454c5953b2ec26c97996958908ada5a554938388a12429492b25e1694a4ba8a996d58454d2d065a52aaa6e25a152608912524454d2cc478a915a0b6b38bd15f3bc5b85d8419d626d7f0c112f25a48d8917a5c85c4c126e4a448ad216e4685999e2d226ccb5149f)
(k 9 16 0xa912a0e65b848a3225e4fab22943183192952c1ccb28834f420c872ac49cb184a8e608e1ccb313e4584189892a12a39898966a9943035cab18290827d2122c4849314b21c4a852c2a4d715a55851c569564590f2fd230679662b24c49e98e2626a8c12864d823c59a7a28a2544f5432c62cd2b2c69592d28a2a4a18d9182ac8558a510e24cbf14334252423d5348428422c4ecb31aead890a6e4ac21c468a515208f2a4528c114290a8617e4b49548cbb0731163544f44f4830b750cc70832bc4f45597227a2ac97856a4260850cc724c1ae25e4ecc71ac4ac9528648cb309512f1ac7781de49c8328e9e9372ac499432f45dc2f5532ce3222346b13d1e40aa9e9152541262cc35d534f4a18a1abe4dd2109e9ae2aa57d435945b423d3748cbb46c1824f8c69585dace24d530935cc9b24609692b5cc5c8bb26c830ab17a27e2f4930bd20c1529093d15f4bcc713125627a398a9ae652cb70bb48cd7055aa648c8f026c7316e5ed532469b85589e9261522e48d0c746431c7314b48d1f08d2964ec398508c11529086093e0b395b4aca589115a43c9f8d62324fa5e0a12dc54830a320c63992a599d61491822b4304c706d12b2b25496e167304bb21c35850852460936638bb0468e6598a516118254a7a0872345b8972244989f31c598bb15301c49f15a63b060ad584a49aa18eab8a2ada5486085d96e50a4229248496890ab24f49513f2b60c12acbb15b0ab13a5d97227e4c8a48919061520b64cadaa381164c8812e45984c8572a44f4a51268785149488126eb08c104391a909312b4bf38c4bc9589f0b28c60e2294569260871aeb485a56712c9f0d70af2b44fa5e15e25e52a7a0c127c52936a18a591b0ab48c595430bb1567185daee4bc4849f49c24c5584c44095a4bcac93e1225e84089109d4bc99464cb))
(br 149
(br 145
(k 7 12 0x459862ea32c5d4c317555c9511f0678c347d4b28c9b82cc61aea6b82f4ad13a2045598632d4b13e1764a90e2ea4b4a39292fa262b88baa822ea54cb58a1aaea2a4209495f27d5519d0cb5548716689847c871ae32c32c8993e19e59833cb329d2f)
(br 103
(k 7 12 0xba94a15a1365c93e2ec5b89b83f9961422525b8bb1ac4a4a3094abe54c832f459c97966156599425189d12e21cb709090654d271731468c86385c96e16e599c623225c439861422b45285294626430c790a12cc489a68f89e97116722634c28abe96d2cd2f0c757c2222cca11372f5590508d629c55cb34ed0f)
(br 97
(k 8 17 0x5591310e28c2c8a092a5244093a1292045144a95511f28ebaa825684a85190252850c7f14a1562948b0ad28c4b85292a1b4cea4209522c22c8308708b2ec6103092a4b84a9462cc0ea4a8b32744f815c3389225c274a32042dc4b8af95328c3a8a293d252558da5085449e94a23444495146524408d513a0815449c955292568f21752ac9c84845946d049514d32845985095a29410e22c4b9422b4791750aa124951465e8af8aa945079444a0902332508205552ca282ba8409292845545ed292822aa6653d087595111b42acaa89da862cd490a512e2224f8a1946284bd2e44a44bc4844a87528456d47081505890ba5242cc1c4a10a52e427c5d12aba9b210e48489889aa6226af85e94214552c9884498928a908a4aea22a2849fab22929ea8e0b927c508ef15f1424384f9021425ea5e0ef1164e8811662ac34c974ecc1)
(k 9 16 0x50c2a431cb9182718b99761652f45d9a606b0a512e718ef31c57c87976176898a0996165304658bd34d3b08d97626c8982f54717626cd30bb28c65ad614331cb9913014ca11ae5e8a314a32c539a62e52f14705c8c151c750a32642ec87098a222a63bd412f40bb3bd592ce9489b92744c0bb3bcd312e17a87b1e1d61de518284be9513ac518d3484b38a089b8bb1111ad671424fd1321eaf85d8a095344c7189ca1e51c59ad61d61d6608a998e1452ccd304a9665e86b90f28c2f49b9453bc28c2f4b31a630513113166226519969793e2965649e84b4951ae52c9093d13d4c5470baaa62e54115909f484565410a354c2353d5ac5053b041aa624e4ec5cc71893aa6a08ba93d1c6a38638bd21d6b121093a82485751534b434d4729427aa5a528f81224aa22484a58a996551d1b0a0b1627c35d531532848d89ea62af95614112938d1312d252518951294f423e3049493153c9e95148435421c778d917aa08a1564b296f0d6a19730eb2828989b236282312508c12ec2a44a9a612a19744ceb0632ec2545d9061425184f9a6888a0956af826498a2247c4a4a2a260bd284608a94f44a52104d8a31de4486c94a2745e8948a317a5ca822824b48a9652a24c450899255530439de27aa18c99361062aaa9a3628628626c633ac1066386a84b98e2647790e27c2a421cc7254e304ab1a262a288d887484d351c46c2a44d8c61cc1ad1309b4a4304638a18e618e4d9533ac3545c8a910e1724c92918e518152bea525d4b3039a360a31aca2a261452ca10e1fc448a18c6ba8d654c1aca33ac27c514ba8fa254b32f52f16525e2342cca0a8a4f45c44a8599423645c8509522b85e8c11721123e85c91a254354b297111a548398bd12f304a11b414650ceb0a72ec7791357c3aca1852a3e34c18cb58a538c34c71aaa0fa142468952cc1ac5188b44d751390509112f44aa5e146a988d08d5c4994ecb7))))
(br 119
(k 9 18 0x9e828460a765344da5a4644ec2ea9d9421e44089d97227648451d710ad2b64e52913b53428656a824484ec9554c10e1ae4591220c3f99152d1f051c6b5ac31c4ea7652c3f89b4bc2b456c5b1455ecb586b1361532ad270bd10e2a697a964a4ad8b0a969788f3165bca2953276a184f84da5e9b82f439aa656c51c9ca76304304224ad056a6e35ca130c30c930934bd1f09f2a608b50cc30a50c321c498a71669da1e698908484b712d27a61a7646424269a4e5d8106a596e0b725d3b14151c0c72dd3b2964384ed412a65584585c48915a4e54b1472ac52d530ab13a9d9860c151c638bf05d8b95045f95617231c5d91a54d27052c8b28e54d1f11f2a62726195612e9da6e2865ac5c4908b590e64cada8e27230d772a624d0f0969864849f38c5349e829cc71669d8d313d2f413127aa992a2345349d89da7a3582ec8d484ab0bd0d21724690e0bd34c6b8b34bc4a42529e8948d625443894abe09315c718874ed770bb252276af91514b5545853d22246838c4a93d10ebba9a0989064a89b54c26c498d74bcb746c2249791115550426c8d92613e2b6176af8afa964fc21d3b30ca98b188d90e97816cc321e49ace13e1863045ea1e2fc97aae0ad4bc4f92e2a60a9a76b09712be172a0a5a15328296a7a464534a993b2828f81869d9c6182a0a420da484b88a908b2fc5e82a49311a26c458509065d85d93e9489d91b4bcb715349d13)
(br 144
(k 9 16 0x29c2a4bb0a751c50c830a794e4f85085d97e23c538cb232438448a10bd2a42a45ea9e0fea99ae10251c5997109f2ec11a5d8439451565f89f1aa548a18a91532b49398271a4615330cbd96b504699452b25a54b0d356c558a19d61432a61a6a3a8a4bc08954d411d64bd752b40d50d33052d51cc298d0895c4b68ea2964a4146284c316ea18a19d66b8514a995b2d2baa768f8a789d8a78a19454a42dd531295458d28e1532dc9d94714f35411221d4530d712b420ca18d31529e82dd45053a8a9193b13751c2ac5a5474f428422cc108b5b459895634bb051d37031c40b5ab08234a95c53b1474bcad2a24f5750d306913d54c52d2925e5b9231aa12a204568bd12e15a449862a648c2a53d1114dcab35d1b040982252508a909f55ca094519e4fc8726e49c55ca88d0a8a28a355412dc30c35447a82af822c225412dd5308f24e91821ca89536342dc21d6715f2ae4b83f8975fd454a4ad015c5e87f30c468b693e9b8509822a4254548284bd13ea296e13e939768982355919e25ec49710a12be9e8142c48a91792d2609614f4ce98d246a39850a4a5e48c51c44a7abe84bb429e91115a18257d712d235a6545998d58428551161564654a2a920a93558508f166bea760d724e55c1aea2aa628aa58a2a92918a98cf4dc9e8618a917e2f46383ad432463189ba3617e3ca5eb6852852a76276448951610b34ecac94228a11e31c2ccd54eca90a113e2ec4a8a714a1c62dc5d952a38a78d315750c50d71095525234b50f)
(k 9 17 0x4ec9b8608608d32a52f12f4b415a6088d17621e5e823438c811565497e15214e28d0f4bc5d45488d2543045493e91829687a462862343196b2a29794126221e9d96617624671a4e25a1263ac16e46461aea9d95b47caf89ca8618650d2f0438cf38c4f8cb2869384e49514d2765b9470c6089254c30498da28a5357511930c30c87abe97853c9329a13951c53d3b196af8b9a5e2ea7189d95f25c61861a1e43a3618625a719272624bd4931c2ec608568d7097a6225e9192a55c29424c6192a1434bcb743c29c5b8d747c29c11a5399e1c63acb728c3996e43c47d4f25e16e2389319e59c91a2659814e8796644c9f24e0fe0a38ae4dc4a4b714b35d1f25e6985594b48c5d89192f16e4dc48ca73ac47c1e416e5087943d3d16129a2c29c9512621272ac3f9224a81fcb30e635d2f46c18c498224b71fc5989b9522522528d90623c24c41b0e59c16e4587311e27d5702ed4120d2744cbd04a98603353c20d5f05492a5b8af98612a55a3615638d591434dc2b64da5e04a9264bd1b11b0f21024a98638d0f12d0e347ca30679c612a8da4e63aa610e2544f8e304694b25e758b32fc1b44eca692325426e29aa1a7a30cbd13b18648c8709327a10e2cc9e96e5486c8254b318651d69152a5831d391d630c48ca711932d2f46c2ec71a4e29a18e2cd1b0c34ec1665b85b92a18e4644692618e67824d3b2a4e30b348c234438bd2762a449854a4675a3e16e1963046b1712b44649709f0b613e7584f9232ecab8912a40cb3ac9f17e4a85d9862e213a658a92c65546d0eb15232c5f9022a61712325053724e9193b22c2364ecb712e4bc9196626e2a417243a32186ab88c92e13b46c2b51f25e5b85057b49cbd44d3f)))))
(br 135
(br 108
(k 9 18 0x4589b2dc0a754c9328e638a39531de5b9364d48ba3616e3bd3b09b19e9985c54d4ac4f84c854cbf11e46c2944e460a660c62e88d93b53cc716744c931332362a646c39a2e2e4b10428991cc2646512131c49422d352324e83584d8a51429088ea2624258826d394bd1b2dc26c27426d534ac58c4ea964849d84ea266781cd2b0d626c5892127cb305854919e08129c8b8cf54cb31724e48da4626a3f9352c48b0b210a9091309b1323188d9130852cca92dc9188709d24c2463c9170b32c49f04f9725a84f92b13612627cb722e14e1322145649d2dc4849aa2e5998213a5842a490a4613a484b709d2ccbf3ac4842c4498998c127c8f12b27648c8b08ba921532c48f135284608624acaa690a5a2a614213e21c8f14a9684f982b08778b306329a4ec4784f92621c678e6a88c184acb75c422d3b1211824b450c8b45c678678a944d370cf14a21c304438b127cb905510a276968908f24ccc709e8a71629d8589350a99de8982a445a3a1529aa4229a9585298e5b8418a190ea386b8b348c15350d3d14356c9b94745d1b2ec29a5889d09ba6a27c5344bc9f0a113727d355444dc9514d0b927d190b94e52b0b102b91620d2b27223c4faa608b12f27c4b8589ae95a921ae089294b71620e25089b0388a38fe4d45709d96a10e588a51cc9509692a2344d8c114210a5290225626c9f0a887925a4a89d95326e4b48111647a4229253446d3515f26a4ac4e8b0a921022755335c4bc9993b2424ac9707312e29a4daae04eae2a993909d1629a9212dcb30908968f252949149204b88b893a1661122149b0872740d69593e6089531cc3)
(br 136
(k 9 15 0x9994d14b5256904f982c68b69252aa4e82d54926619e5c84982d4c15245c8912f4244950b312f5249f09d0b329226c1649f3044882747916a5084e8873054930a204204910812d45e9721622dc5e85996a13a5ca329589d827495af61ccc30c12dc498a992224e4f89b93d0b947493849a365a9dea8809354cd32645985ea362546383bd8d52419e958da5c84c8a994629cbd14a25423c8d86b97a2e4b50ef06d26c8d98e3c85c84d98e2a627cbd0c72cc13e5c9de17a5a92216e1591b4ef0458da2cc534b293e95823c9f07d29cbd04f953265710b717126cc70a70bd1de4c829d2f27c5987d524c14e45642b292a8e4ec2f454d3b0b949c5652b13b53d550b94dc1824c8910b313628cb90b69594ac608951e4153264bd34d3913715f4bc4e53b09ca6ea9aa227616631c34cbd16d24e8b97e0b794e21c27cb1a2e166ab8c74ac57d250c11a62c5335642cc33d331d6b3a928a89e82769bad25082f47916a22c17ac684590a0e634c6d16a50ab204797e2f47916aa48162bc8f28d80b5524c68a11e4b12e246cb69611a64084f97905aa6e49457d2b29e51c34d3b5642c45aa7a14e24c2ec589360f25a84d89709b31cb30b326e4ac9f524c109b4e521)
(br 140
(k 9 17 0x9f27613e9c8bd23a13b31c474bb04ea5a27244cb8a365b8639171662262cc8b96e6a8968d322645c9f58438c2f52f08b12d2ec7591327c10e5e89316e4ec9b9a60874bc4e4bd46c9693b13b4d4319764bc8b8b30950874b43689c8fe10e698851165b89f355210c713e0d25e8512442725a88e867a6a45c274598cf13b3bc5b83ad2d45c1b44b49d4d4615842f49112f45499038c872a425e4c96a09790e4c9172fc61824cc70d32f46aa424544890254427cc094d29213e9688d8b50c722e33c25e4f8a310e23c264610e25a86a93b22e2dca94b44bc6189f2748a840899245610bd29211516a618a199e1aa5984897a4085eab2a897229a09f22eab93a13a6a87197a26a8d81cd170499761768b95227c2a4b30b717630d2b09d186a485d8bf1863ca5a0f212f354a9664186a696a2442764e8b313e1e4274ef12216a1e4bd54451c2cc524bd4ed15097a9225a8d8a3abe25a8b82ccd511646c56a762361e535484b1)
(br 144
(br 96
(k 9 20 0x1763ac4d4b712609310ebc86aab2162459494ec29c5ba3a26c2a445cd513b26a5885496e2768e8a89471524d448c4fac266438c5a871a5e11e4f89d9aaac8618930eb27c38cb152409f51c5ba8613e8b854a5e4db2a1a84746aa769c853ceb0b71868d91725e0e352d4913547c71ab2524b088e96e24c51d5f14730c24c4f8a14d420471a5e45d4312f28ead92b0bb0b72cc51c5b9a625d3b0224598bb50c9595b27c588931352844d4a2939195524a748c4b0891421862cea58439d613630d430b156ca4a8e16224c2cc53c8f29d2308712623a2c4a91862fea4a760bd2a42a55f13628444935044af29d96e16e2c2498b32922c5174f42ec2c4630c494e2c42fc1c65894e2464ec698eb23d4518e438539aa1d628a11e5da464ac4d51327c5ac5d9130c75e4a896e9385482244594e26c22e3496606329ca90a915c50c46c9b31c9309195222eac84d88b14324d49093224b104991e1262eca718e2ccbd0ad94e1a6918830bb44c34d2b1d6272598319361d68b93e11327c59850c71a8e57c9b93b23c4989b9366185084ac9f126226549062fc34c214bb29c214499132cc126639365baa62961c646d390c31712dd3709715324c44c47c8711b2842a4349262964b96e26e3ac6393e9a89b86554330c4b421d4334c25a69ab623a53d1b0eb52c20c18cc30872c421cbd23a1863a9c6a38a188d92616e8983548734c18c44cb72cc52c4985b92e61a760b722c2f48f15a2842dcb3136143174479262c44489f45d69)
(k 9 18 0x92ae24b454479069abe4b44591710e33c5e8921e44d4bb82ed3554d251352b42cc34d2d355691a40c319e5da5a1452f45b87926a5842f48b88ba5a54c54c8da6ab48da0389863c90a0894b4b56240b754c1169d91e0da33d3730c23c9b9512f42263684dc6d06d54c730731241869d8b523c4dc7934c0f2979170b533c429c635559020cd52561aa4ac719232ec48cbf22c63831c5b8a79aa24c9197626c4f85d84f90e10e6a9c60bb3544f85b90e89891a569681d62bb0e30e3492f0e311631c4794527cbd0318a52cc898a995f08b10e9d843a8e16e8b86b93910e918918b3234bb07190e2045989b0632945b98e16e1395b44d8a713b21426c8931c9305998e1264d82dd6f28a5d96a2a65f44e454d7106928ec4851d895f54513527648d6d14727624ca98a9a6ab492f2f51b0bd05393e0c6af95b48c9d838c9197a26c9da8e16a2f45725e1362ec9304591a1aa56c9d84954746c23c9f0469c6919764bc4e42054525e23c8d97a2360891c4812d4870631aa0923548308306346c124871163487d0871ac24c458ae07d22d372dcd32a44d496838d2552438816e8d8e223627d251aa0bb14624c71071354a489f112969521542241c6968a32a4a496a186a881cc4584b8c617635c932f40ad38c898bb21c918932fc4d49f0972be1c62047790e2922053b13d26a5e98615a2fcd51e4b1))
(k 8 13 0x13e10e5d89b16628d8715310e2a66791617a8d85485991652422c4ed2d31c25a618919167785b8c346d610618ef0872f422ccf13517a4f8f214a5a86789f2455109794e25e4ec27d714ac11e30cb35242cca193b4dc959431666189f24e1664acb731c48c4c8b713e14b48c6190e2e2a693b3bc4745b9230934ec3e84747d264126368d507d3bc8e8c721c21c9f15a5489787796721c2a53d2f42ce2b25390e12338c61a9609118cb30a183c906ac8638d62cc9f09f0d329c29ce3053aa649a5e0538c64c8b316e24cbf4d4c1)))))
(br 137
(br 108
(k 9 16 0x17f4b55928a1724084d52d102b88968814a42b45dac20468e654c478b107326cb722e1265f9232ec234618a51d42b48322c3125285296e07122cb11292b51d48425c8b89b8ab98612d30d3b2462469f91722c2d46199e9588d92726e28215a9da42242918568bf4bc26e2ed2154c32c5f8438cf2ed3f0ad1192ec9e84789a8af27a4b4bb485170cf176958a087508f2365d9351066192a0b14d49790a2043f99eb39212a64992312b1332424fc97097474c307f15c25e8c84ca6a15c4851d05ca6a5895314b14b182908fe8b83a8908aeab8528b90c109d5044a4a11644b4a09192521628eae20ea2564e8994d44d49f95a0e628446ca516225256a425b96611716c5c83596e20c1264fcbf22c07d2dc4397e4d84983e88317224cb70b92428b85c8ae5985889b0ea2044389930428a2b82ba8611e45caba7649ca981f41cc8d57c4285090625a8b93b1165b9767781622949197628c45cb32764bc5708d9292ec4d8a30af1469192f21c15cb90438832ec2ec235610572852916627420cb90b928cb704391e4ec9185724ca9)
(br 136
(k 8 17 0x618811de2545a89f2a62f49f823c4f96a5884f8508409de1765e8952d47915909599e4098517a5c84f9530b530c8504e8b508309f4fcbd11e19e59a3225619e27cbd2e44ecef2a6488165590b32442b24f846d1d06b1364f9321323484c92223a12611e679228c96a1de2cc6782cc2f49f5449113a5caea2a64fc32c67922b48a58998939160af94d4cd9927d2b0a0972564ef0ef5a41a630cab8124b725cb30b496e48c2566190e77849d792b25a420cb71752e49f4fc1e454c939320a14fc4dd33544c497a0855344fc23d335d49ea2e6086989b86189b8da2cab22d434c1fc4587522e21c4988d10ab6a522c404592722eb6976164a113f20c18d1a6aca6e266a88aca7e4f894a7a0fa8e8f214240854c850f20b24ac1c69587528416e4dca12ec2cd1d5649e8a08a093e4f57930521)
(br 140
(k 8 15 0x6042044756108127d2d2d21654ac5c5594542b4871026a91704fcd55841fc9da425b85d8d527c2049797e04f59c931352f4a9115244a09510810794d4b8816661a563bd5113509f2756917a17e2f4a909d92f5449116d1592ec5658d07d12a968968d52a44b52b0aca2e48c1e55f1aa4fa4209f97a0d695aa245c2ed211325a814695a5e4fc90895a5a56427e9ba8248d152c4282368ef06d4ac4b44fc9f0c34ac2ce958ef11e5a8458972cc4890213e2c29f92b2a42b44fd63048aa29597a2c22c24e85b952245350b7035ac22c2478b09662ae40854a9a5652d13f286c089145cb9)
(br 148
(k 8 14 0x16630c30cb717a1e45a8872145b93519e51430c7911528a5e8b52b41a64f88a9452be46cc319e2de9e9594ac2dc9184f8b09de49c2dd6757c30d5704786b27c5688b4dc2bc45a2e5d82dc9a93e6a88d82a68d8bf515710bd1263ac69a8a15a9396e2ec1a65e93e5085d89f13534c474bf4b423a5145697e27c4985f97a4088e85793e4b42f4b70bd2ec54d1b0bb236236959aa0a7a3a4acb7057abe4f856a4669a425485b82ed2d1427784b4ef6140ab96e96ac28b80f255cc33bc8115109b9028a8c293a95846cc30bb0c32745183c8a113a102b193e96a6a2ae2045095211b15a58c95854c7910626e95aa28a8549632a22b5452f4b9)
(k 9 17 0x24a4f84fa5a0d30b7224112bca4e16e176939722a625a5bab24fa7e05d8b393712e3583590e5c88301acb927441ab24fa6a0b94ac56418c619729a9530a99692741acb92dc13e9faae5981368a84fa5a4489392309f21c9d85698625cb90b913e2ec2e49b2dc2b42e4914d42c425a36912ac9de2b24949a97a09f2845691d05d96a030d3b4dc4dcb72ec27c5ea2e10a4184588726e9581cd172d4a10894755909b88b88927c5694206d19e508a513e0b3284ad10a2248e8d2b4841832d352564f81a6aca563a891827d172c455c285372d25e53b1374d4439762b42f26aa3a3c85b84b9160732dcb31621865684dc730a1a2e4793e2a6282938a1a2e22e9691d08b14127d691694f4890b493527c5692b18947479045ca106926cbb12e24c54c4b8b347454c1cd3708523c23c22e508e62d45904391e4748908ba6e23c790850f26a93eac849d4115f2825d8af97109f2ed532461669daf260826e50c6d2664d89345cc10e32f469860a462e20fec493517131218921d350c11a691a8a568b4a7625a4ec0d68b846c8f57c8726e54c20c6988dabe4dcb713b22e498af88f13754c9f04393d625232ec2cc4392313e95826e6990216e21c499820b734d1b08154c45c2ec3f8932dc59c24cb35a42dd593551d2a521)))))
(br 138
(br 139
(k 9 18 0x304658f232c9f1662ac3bc9312e5e8952c46245897e4bc2921565e87f2be608b70b150c4aab23221c6b39020d248834838c79564a115904697626cbf0bd4bc21c2f52f2852914315f564a484f89387f2f4790b0942408659122921e57503c8bb24a589292bc28aa48e316615938c449362ac32c5597d2be998aca762fa524bb05d89f52523305211551634a4999592ae0a15a5310bd1761654dd3324646c3bc5c929132558939330c109f2c49b32d471271592e4b6a7615957c93a7e1720831765fa4e17e32c2ac9b9ae5884c8b13bc162958b39d6af84f92b1962ec59899936246af982a4a221721626589315914908f1725893e164438bf0609de9097624227c5f8bb31c4842bc58a4e063122589de21c484c717e558b08484bb50c2c217658a9216298a6e2422424792d2b2a984f98e1628d8939d6242242a49312ac950b11d6246908932044ac988588588fe204b092f0988c64aa8628a262998b1ab2162a49233bc142b896e13e2dc50d5f15e48c292999de1fd212ccd9)
(br 119
(k 9 18 0x938718bf162a985e8b9161304232305750994444dd25242514b11491ae5181f52727251c9b97e91838c4389f30c538a32be25c598719a697830c57c6192625d2f1c634ca3a6649d6b1ac57c50c5f986182698a985c89f16624d23099a5e0ea2845ca466180e64f94230429c930a1182439a62d81d4c19750c148421ca11621622849348cab12727e4dc9995309092f4e4245712aa919c6ad82e52f15530c1a63052f1864cce3027cd34bc2e4c31624cd5326c17ea98b1129242999762220c11624746395618e618b58589865b84a8c10ab2c455c5393e2ae618c754d590a489f14954c27c61a728895f5d42c42ec5889f17313e2ac2848312a6188709918269ab2a382ac51aea2552311113928ca29512621468c959111272464a29a614234d29139172564a884f8c724417a889424c48c853982718948619024da5e081027c8554451959284c312a176698ad18e1422acb512336428e2c5711472ac4455f0a148c9798290a5615616e588889311b22c495119272918598d70b30e65b8d30bd18e4385b9362724646c82651134c934bd1b)
(k 9 17 0x4649784448ca5e958871531665f86b8919621b24bc9504a96251c51cc304a986978874ac172254b31b430c30c6c92a3045c9021862cc53a561422e44396e1728ca5e2542be889192c44cc979291292724645896a5153f2f51b11912b4449f15310e2624a92f14948c4fa4e1260875849594246493a4228644494818c2fd5313e59d112629391b0204792a22bc1e4bd2c42ac48cb125449ca14842c4b30991b22c44bc5185e9626185ea461c627494858a322324090e0792f45685b88728a58a4212e30e25e4b8b92dc07f2c4c31322e55f2cc51c444b925207944494aa61572e4af9862ea4e48ca461112f4948a88ba97aaa8444bd1aeaf8afa46978509511629093e959d60439b218288a3604face25c5fa5e051c631c6b390e54c61a3628cb931c38c28454c8130c304d302acb510e4a8909190fe6185896e958484951b4256444a096e27e618b59561569192f14533c2ac7189da8a908364508991725b855aaea99660ab15934c939821394fd111322d246c304ab54c564b11432e44fd1905b9315648c8888b94e4565214acbd05b85b9662ac939824642f44684399e11a274b72e41022ad2b23630cd931d1f)))
(br 144
(k 8 16 0x156958bb0b316e1842b2369763485b90a5449e88d93d31a15f2ec6d1cca79231661b4d706d4ac4f84f4b317627c854a422e9489f2d4564b10bc9de11b3bd3d17a27a236b494210a1d45e93d151634368b54a451c0753bca10c31652b12b47c28517564790b506351727ca38ef18d16a8e92b05eb1a5d8f2a481ae2a84913e13e1d630c658a4b126b8a11e4b12524081d5272f205906a8bb3bc2dce328455a564cc2ed170832568fab223e12e1de4f8d2a08618779769e820c49d171a6a38ef1172ec2ea5e54748c48cb3a3a09b1560d64fb1695a926082d4790ea27d39)
(br 96
(k 8 15 0x5589f1c64ecef0eb0c31d69fa564cc1665c85a9de2f51b0a489f49c34d3f0a3a4e4c432d3f2668b82aa438ab49c2c4bb18627cef0a5a9a17aa893114b26458a36b484889190e1231724e88f30c5984fd592dc5c9572929589b0b9544eb0698958d330d3f47c4fc4d94945c2563f91711726c8fa660b13bc558991234fc48c6993327c1c65ca562f45351707197a1a62467593e1de48c4f91720c2ac43a56a4a4eba854d710b89169584392f27c5d4b898e13225648d7b13e2562cc8dabe10e938da09f4ac27d235241561e47d13e2442dc2b85baa627c99065a5e9397a08714e3c89193e2dc55827c8f2f427c7504bce321c5988d96e16ea989793e27a559321320d65589f06d1a64385589f2f4913bd39)
(k 9 16 0xd60d68f8eb26e0b14fca0a3e8c8619de958758cb45c172096186959de22e2e4b30b332d3f48c13e3c84d922ab82b28fa325249184ad4945c45c8cabe2b269a6613b48c558a3a561a65551f14945c1e42ac992322e4eb49c2c40da45ca68b305ba7a4bcbd664992aa62428ea693d12abc8b946c05b9425e8af95325e2cc910912552b01e5592322e427c914aceb0910bd11b1728c85aa525652b0871d693a7e17a13a13e58a56a488d88d8959421865c96a0d311924c55a3648834c5596a2e42ad4f12f27d273bd5105c9d613313357c91895aa67588ca2e2668f87784c8a8972959174fcb505e9728db0227e13e7785ea36b4807334c478ab5244a84aa3611e9f8359530e628c4982b91e20cbd0eb27c599320918419d64f81b4ef0618da63843a364d8a70c71865197217213b137265493bcb512b2942fc9511b11b3bc27c1d64fa5e7186192f0eb1c648c9f11e5c84987193e0eb27cb954cbd1e40ab49c26c354ab10e8d98e0c749c9b89354c1aea9a4615331c9f93e0932a68d8c723e59847cab0b52549785da461725982acc711f2cccf02b9465e81aa2e55f17a16c919d64fa5612f13e13e21c558439465c849a7a5e823cab354ef24539)))))))
(br 132
(br 139
(br 74
(br 138
(k 7 12 0x2cab09752221a6b8a6e25aa393f13f47ca1827cad09d2dc32ca112b256aca8651c1e2569614dcd309313b1d25698e081132234ad2fc23e4dd7132555026e48ac25e8a98915c41c4c92229c832cb307f196568d90ad15f24e42cab31c284af0a12b25d811ab89a123a5697e0c215a408a12f449c50a22a48648b29761265e8648cb1a626c9f16115a324b716d2562d254cad0bd5852f09795a26e6497e15e18e568b73a531)
(br 150
(k 9 19 0x9d1c61d205938d572ac5a4b316916e3c8555132bc2bc858e6142142b093134c34ca9824a2648cb316e106308e91690d5184990a13248b1133c4224550b79a63985784799638c790919923c4a90b08e3284bb16c32c32ca118a16e6a811e1cd572acc90ab1661e24e8af0c94c4bf0af055942b48b734c51cc48a49535c4b0849aae20c24cc9142548da0893143a4bd10227a38ca10859232acc90b71c632c790792ec1c64488f0ab174c89232a40ba5492313e1e4409aa9082f4af0f11ae4ac7196e16e6a85099616e3549d09d1572acc90b09924c49e9111591921889d0c20e23c8525192042dc9586ba1650976758698629660e31325497e27c2fcc90d32f424c598d32dc09f4dca10aa123274718d52a44ac812ed0f0a50832a660cbb17332c2ec5492b16e54cb3173166314a985996e7585a49309b23ea998342c1754acc524e9187887896e01c4a954c9e87931485927294908810b71392a4c90c5444e331c4ac7592322617e318c584fa32658938e22cc256584499922564f85d9961266385d97e8589589597644c5f85595e16944cb33bcd9)
(br 186
(k 9 19 0xac8aca8652ca383188f0d56b432c9788f58490832c591376a51112b565490c494b292789590615841e44ac91444234889d69c84e51909f1393c57114220452511119256b08585395645848c922b285253711f4acc48a112b1494dd590bf13652495a22222938d6885ae214a2845ba2224464a76aa88c9490d32045a440afe354ad19235c47d2f0e951d2126e4e448c48d211194dc9cae22445084da22a689b865aaa4ac4e44e4488529555853b30255c34caf0810ad244b09965954314b2c614b5c555081272c083c4ad5a4b2a3e09c9662dd1f12632c126a988d5855913b0cb1434ed374851d0a3ad21a45ed111d6484448779b232419216e3c83cb02524b494222454855181364288858508c951c5a454d3735c324750c90e232d1d0690e256a421682949cb22166888ab05d3249106c99215a348348c23224c9390aa942c08511211c418e2b5911922f4910959b22444d8b7445b5071b423424bc9594712b42ca532e5dc2a695a2226e89829652a36b284885f8c7166528c947459452d532eec089b91e2222a5555853d)
(br 54
(k 7 15 0x2625b8558af4e44c4d71a616e564c70498af315490a132c35c9c89c9064c4bf0c909f314b31aa2dc4aca1192988508895243549c8b71925483c5390c94c4bf5543c4888a4a32c29210124a1242142484a96249c82acc90c91c4448910711224e42ac9c9922bc594692a5610c54442dc2856130a604d08348af142b29112653d10f2762cc31ca49aa27c558548f12fc57810e4986915e549212dc2449099232d1d)
(br 78
(k 7 11 0x558bb08112324cbf1960d24995a3a43c4d55242ed110c71112fc156489761425baca29214935432ce92c2b285fb0a8c82c2b2a324455909d926126a48988b747c2fc5ba22262508448912bd5511f1262bc2bcbb1423648884888592727c5091132c2269892f3254d)
(k 9 17 0x17a51c659552c24ac2da388958bd584584e9111555651551553c42ac568f15b474a3e355652949117e2b413e488935b42c288942122648d91d2989850a394b594b49852b28c849c6aa320af3546c8c94c4508b08e34454d0e90c91373658516d2a5210295610a52f4579221e42849d9521962f49c8c9534568a58398cb2843ca222ca2840c20c29f98e52c1969caf606146c39a1e196b4ac218e3c93214a2f4648388912a41c4990790e22dc1eca92842d0aca221c4445650778c21c561364244654f45e95530227c55ada64864ae2989192220912b51d0695249c85e898992204d0864aaa5c42ad21222a6844478847d714749caaa528caa7a2e2166b69190b32aa54d3917147427d4927a6283a591091272464908f15643a5811556240d22265e8a5a22488c91d22046c8c4a42b08af858ca5ac23a5950915542f5890a5604122989193254d04c53f296aaae20cb24427cc909113e5e85e91127a558b88364934c4908f12b56d694550ab93b0711e218a2f4e91b2b2a624dc0d5594f10b315a4bc812c2a4823278acaac86489104aca1ace1ae978549d20c22fc8d5956109baaaac88c9311d232c5fae22625242444caaa2f4f14e49080614652f5842946c8488692f43c8b39929885e85da9249c2f464a624089183c8614c42165e902244e91312ae54cb492744cac84d82f4811613243248f6544ec989561531b298a361527188f93b15e204d50c91b2c2a42a6817b50cb49571e215e9bb2a0e23a4c54c4485591710f1152b288f9aa9c8b8897ad255d9513959474959584989210813c41324798a1026aa921023243c498b12565555b4614b28719651614dc7888f9aa9c858543484485494758d))))))
(br 138
(k 9 15 0x1761226494915e2525e8a184084fab23bce30779421425e8949561a628a5e8cb2761a69c97309f38c27d4359d2b0b70ab3bd1f21c32c4dc6d0d328a54d2b23e50c2e45d9de2621a6958912865984985d8d635c758cb0ad0ad1452ea959421de2848f8cb2645848934c4ac699665e82856d0609362f456a622624dc2f4b9a86b08ba96640a5e04698e0e2598792b450c5691a2bc4d9de16418c890ad1666398211a26c639720931966387f1de4e88888897209b1de234c15245789d8592cc3c85c8af0af18e2cc7d0f21893213a224988c9172368918bb0932765684c9721764d88895707f5d4ab2042bc568b321632c42cab2f4bf04aca39563194312626285854c524b94ac42c9b196172a1855a464f85f8da0c1234164891322925086d34c5a426ea49421426c84687355c2744ad490692847f09911a5c4912cc57c5b8a496650c9d91b11b24c46c9b0b315649ccb31c3045c8bf1262864d92d13f28e4ec959612ac10b1429595624ca193b0c148c19550cb8a465981fcad34d49204e9)
(br 106
(k 9 19 0x3997e2ec294e315610e1c64795211e1765fa2607344c264bf2cc4846441025f89ba4216616640a26b0a8a2c28c859a7229a988628b31760f620c4c88f12e27450cb312b21cc11752b4305310e313630459a42a48d208729ab38b30bf2ca624c897ea2a560812fc2fd7556c38c418b88992b65faaa10213a2ac5c97ea482e4811e455c75a961361ec5589f11e2cd370eb1a62cd2f02c28c94938c5995290826cc113a2e5310a51762e4294b304dae6166409521022241524d982102528548812e42cc52a624f8628d313e13e608ab9524c8598a91024ea2696863825c3d9022dce30a512e2a4d308304e97e3988f12e17e3d92f242598599568f8408a48bb16e2ac2049f0898692fa4bcb2a625249d3043c85243691a20438c898f223c5f8ab07910e4b97210252844d31087176aa92288822c4c51909f09d4c49b44c26d2f08321c3243ca4209b17c44c8323e1061e4d711323221c8f0a48f223c488872b4a9056a2611a5c8569325989184c966226ab9212fcaf)
(br 98
(br 162
(k 9 20 0x2ae448bf2425951f25a2e26595927a38823a9e922c885486d284252549e2242249492621523bc34c65a8607d3241969bab2152b8a4225627a4ac96952152a484988913e778a197a43849820d0b16ea19370bb4ac50d1b1d61264d85e9961522ec31cb719625a4f9c60bd5acaa8cb0bd2ec4d9a611a2f44c8cb2cc6b0a50a5061264264bd2461eca90a92ec14a549665fac2099196b892109e952509311362e8126548a193d2f4a48d62562565e9491991969e90e14355c9d94923ec88a489586552d7108725e524f1059a5e9884ece31a614a788264a91e2599232625fa7208fb22489491951474f4958478a54dc1de5488f524aaac21222cc47889a5a24c33c438bf0892dc2fcb347c294cb292b8855c1c52d27c4f54719217f564a14845c427c5fc872a41069597a2cc14a5497e12e2f5133c5750498910f617e4c9662263bc9088d2842643487d2a427a548b9196152498bb21c3bc499210932fe2345c8a144c524872ca32c9f05909f61413e89ae213e5088f88913e285212dcc1)
(br 150
(k 8 12 0x4589499624c22c33ca938c11e2d9669e93e718899361c624d0b0e332c918549660b91131c64493e11e1c64f89b2a42a47887891249b1a3689494927a2a648d61089182328a532c4d84f89b224478899762cd370bb1750e2548c138d210608e35244ec979530b911ea4869a6eb082a4c298154d3d0871371c642cbf1d2aa8116529c627c95aca8781426589322c44c4995e1824d8529660c122c3c93275827c8917208b224a516609f27a13e909c61269181ac9342c51cbb2a43ac59911264c7)
(k 9 20 0x2aa448910915b49093d09f14a5e949159060a52222acb0a2b29c83053d2a498815e60ab28e80b25089944454ada13917327a5795227a9d9115842aa188a923ab8828615e9eac25c4272b0a322c2509524c5650658b34e4ac97a2da2a43e97114a5648ea420a1554c091130a304be854ac22522e251c8fada9c8608b989ca762bd714748c848a621612a48e93148430488888af62363226045ca96548b0a72161244509112f41d65e89132c1e4528b694290a7a1285e8498be94a10eb091d2aa26c4449f2445548eae248455694524748ce919047982a482fd192461d29592f584524b0aaab28604b2a723c4a4ab21325545948d2728882e47497a989211371c6286b2847a9226eac8a49593c44aca495912288888aaa091444649714c4564988a49594dd215b42e2182a48a94e4488a1a422924dc90ab28eb1a11221635a1a489095b32bdac22c2658296caac2c89391313622f655d610a144434ca395e21e59875a7217a2cccb5f45f404244ac2444649396041114ad9528eac8e92262269e8cb1c61524d8bf0d7284930234244e95dca9926598468499663a849a1611a24c448a12165b8498b91422cc42ca91ec38c9e91111a11a5b90b21c604b893119615e9c99210e3a455d132724c47193eaa84ac4f52f12f4c4438bf584284b88e227a2dc4f4932626085789316e888989132224f878895ab24f498a321c633c2349b16e2365789f1969caca368b09992fa68488854943594286b08f12f44ad710cb0f12cc3c4eb1420eb15c3acc74dc2fc8f021d592a45f8b338d490d7143325210cf8599d64851b0970b32423ad1b54c46c758b322642c8f0498b346c25cc09d612685852996638be8a10b2ae6294a91774dc4455524271a7a0a93c42c24e4a927a4892146575)))
(br 82
(k 9 17 0xc723c1a69bace13620c474cb50c27a65a622164ecad8b73bc2b469a3e15e0d90d94b48319626c2f4908812844c44f4b2942555112ec20427cbd1965686788f07b2ecb905f09f38c4d96e8985e8ef05f1de4989b04d9764087789b2a52f0e309b15a22455121474c285c4638b9102d28a95541714c54d30a2b28e865aaa4858d14d1714c49d1110ad3024e47783f8ef444bd14d142908a94f416e63895a4e242858939021962628597a242548444bb17a26c719de968832364849b97a33c4d842d1b32c2f4484cb15c5c4e315220426c498aa9962227198eba8f207191e2e45d8830e3142698bd4f42b42f53d2aa658858a19962dc9185b9c68f813e6997a778408489762a438cb71722861527189b31c2ec1a65091112227ccb08342c7797a9582f4cb0bd14527cd30712ec4d85d8af2a42166595a0832f4b71728990e2e20990812b4878bb1856112d2ca5551107f13a38840a6206534c25c47c7f13a4c4811767885d4bd48407321ccb0fe21e498498cb42c23a858f60fe1ccab1111e25d89b31c1c4a292112d20450c3f87d224989de10223a4c96610f4b444c9b834a7a1064b52b0af2ec4ec4f45b1c56116104b1c441838a7a4857508f8e22251d10f12d25e9584190f4f415d1d0b24c83d85c4715cc585474e4a92fc1022aa98ae22f490939093a9a4bc5cc569552e2989370b8a62b2848a724758d27a2424e42169095a26c958b2a6228626ccb09097a42c46ccf12b32d3d1312425f8408912428e8598b9555a511d13b1222869cae25349e854ac22845e881222034a3a9e94726e1374ec32d3d585215d42044454d274e9)
(br 58
(k 8 13 0x484a184885994323e60a3a0f2304b6a721431214649c88c9e25682acc9244484a11822f54d0c15351317a2843654b3220ef16e17a859128f92b12b0d34bc4ec3654b44c4dd21584265194b4156568b30da19228e15a6491d11d224c14843045992211e44c1666091161499121284284498c711e0b74ac9708f106284ab12b113244b3064a5e0e634847a16106638ab2b4bd4f409f21ca115a1424e815a608a10aa9e8609110ef284871644442c8f211226c4d2e42e4c914234c6584d84d99634caf13114232cb31b41e46488f864a56438ad5c42e4438bb16612b21c9f20426260838cc14a4968468469822845c88a1e22cc222b49571e22485990b3ac27c275111fc590778509a6598598b90eb2844489b2dc34c4d85989b1969e8892bc2964dd2d1962e28893127c6d06093e1365c84f9662b48144d55)
(br 50
(k 8 13 0x9e86c86593a5f92113e0c1274234bf1021392fc699321223646b2cc1360d221c9f0b34b455982364bb2264885908d524234488711a41066093120447c9d9e2102164990bf0e25f8ef24c6785f85918e469491326c8a493b15608d5249f08712e20c678184388e621c8d0bb18e348499666ca425686c94914947c4097213e30427c9089309f25c9c828ac2448968608f142c990608fa1fcb308595626481040a165697a14b32223e52cc113125a08a4e9d20da9e95618227caf06093a244409761132bc4f827c6d11d2658511f17e26c858889c62ed49074a5a409720c213e4486995e1162bc3c49f26423c790749562ec812f565)
(br 42
(k 8 15 0x131274274409b23c44484e9220c725c5d85b89d09d11a498499225986588f13f47c2fcb32ac11a2449b1124ac9f3042346c949161204b90bea524989f25220c1848d0fe224d913b1b228644d5723e3489d91f3242264987794326e6c86ca6213e6584996d47d710989b247d990610f10bf304891722742344489f08d484988d2a495a11311321c3488f1962ce418b913e1391ac5688f2cc9105589f4ac7d0498fa0fa4b97e17e4097a06093e18227c8d2ec27c4e82743049150c932cc2ec4e86589f304c9020c24c9b234c10c2164748710c91f43c84991f224b709d036a5a26863881444235492e46249489d88d08d47c3247488d112244930cb27d712b555)
(k 9 17 0xda2485d2842dc6997ac493902ea425483085c8da0da284388872a42a4284c90e61425c91a1ae27a50c6c8ef20c274cb054a7a598418b31f42a46089d91a2e4182549428986097a20ac20558e21560d65e8b33c4a91921612a48d0ab07f12d4321c898ba5e8899762ca2acb70388d6599420a12a45590217a06d1c4a10398b34bc439670a913e898fa204b90899422049893a0b713e8982f90e32cc14ac2ac2ec9d8eb0d20eb22c4b9821768988708993e5b9422cc11a9e9132e45843883488f8fa90846ab214219233c7d11e20d130c70fa2dc554a108d30447cb921ca9060ab22e4304508cb1068993a71832cc910e18216e3683693e13a558b32842ec176608ba408ab8c90598b65584b4a133c2ac67b1e142305650bb5242923049f12133c69089aae63cb28cf2924f4932a455c305492341b4b926c2dc2341f4710ba548d90812740fa5497a0d91c45e97211a1662344996e13a234ab0648d2548559726097e152234b887112b2041c4f11422fa6845088d0c113e3485fae2a48258c793b1a4bd04d9821c4508499a642ccb08d12b1c423a38838a56256398bd22c274468fe20cd91310508d2d084190230a8e824d8517a234f112f52452d2104b8e2296a48469b2b8a3e05b38c1a51308b09d116718d60bf2044588724c26c3496609b44c634a490b1e27184d9663f84c48f88f91a9099112160c4846b10e1261b24697e4f412e38878ae2205131492747355cad)))))))))
(br 119
(br 138
(k 9 16 0x25a0a128671a4e1c62869bab61272b6a1aa6618638889410e354cc328e56c97a3e096ac2514b9a5e38c8f82245589949c1e45197a17624c618255612f52f14517a47cc154cd31110bb2dc18c5713e234e90a49d28e8bf2ac2dc3a4af895474c309f1532ac8e8c356457c438bf4a454c8e8c31270e331d590c12922f41d2a493926e8893e1370954e5110bd21d751292dd6b0254ab182ac84744695627ca30bd34c564204a10569224a8608ba9464498615618e518a193e176698508b90a12acc304197630cb73a4222618ab1b22f4bf51c2b22226994327c518b70be9a62a22f4aba6e2b2b98bf2be61a5e9588e89894154c2dc56c1ec952cc498498b72ec1265e8c134d2f1712be748a1824cd34bc8711d1390b7505752ad1b02f53125a49d530b760c438a785d89f2ae49d534a44aca98a1a4e4fcc30a193e17630d4125654c1554a55328655c9f8a0a5a4acb757c1ec2ec930d710e6186b96e2642ec9f09528a204ad0d94ac1ae27c568bb504a992d1412fa57d310b92fa264baaa215a5f45da8a252ac97a97a2622609d5f45042fcbd2e4639591135145052d4bc55d5515910e13a5fa9209f584255410a32245f8e30504bd584a2a5ea18a7a3609f1322c2a49728e83057108998225a618c708894249abe2dc5f85c8c395f12e979131614645f97a1d251cab4c4544be8a8a22514ac9490875542ac2655536465443959156264a11591594fc56451a8e9681cc21c4b94620cbd0bb3045f84e8439726185095917e21cab17d31d5f4ad0b)
(br 98
(br 150
(k 8 12 0x15e9d8499164bc4bc31c930a12265b89f2ec22643c9ba7659851a9613b07354cbb4ac8793e0e6a991313713751d2b0baaa63d84787b14e9d8548449461cc5da5e1774ec5152f0d754c9334c2ec1eca512b12a106518872dc4989593e25621c21cb892927c9d87b51ce30e90f225e4ac4ac731292227194212a528898a51212bc252ad9532c252c95946252509126182a53d2b2504b8b62388548990a52e57507108b1464f54114226489031c891c44c8a1038a825cb3a0a5224294a319225e564a10d70e321c0e24498e276479520b928c63932b08c88a10459721464c8e68884484493e2a431c993050b)
(br 162
(k 7 14 0x8d9262e6508a18a08a124c618c19c68f84aca3854a168fae229246c34ca491b24c89abe0b3152288a155c484548448a99528f8a104394260a521525442493127228427c9112f216b097a1424588d91e224284930891424b853922b08b096617e528498bd2722942249c90e5482451f04ba1630d2b1411928d844a4223e9caea09122c538b91762f4294b70bd2cc09131c932a4e905992e2a4348a13053b)
(br 142
(k 7 14 0xa88b8a220a51228893b0915c43d15213d4eca8a42282564991862bcaba6e53ca182d890a824e488a760871644a8a91a58d048ae22a45658d13b5051f1710a525410e25461a22748254b89228f84a99223e2dc4f8a3224550c31722a44f8995244fc4bc8faa617642d430912520aa639614ec276488b091f2242449938c14a224551228d84ecc72a493)
(k 9 18 0x448953022f458c49ac6349525ecb49510992553b028922095565990956146189344446c8995e18226e88860ad28f88591111130d2111b25e4e494848ab25a4c8885863a3616e958c3252b097a05b92a309290951543a5211212a5816942968f9130bd12a44d110a9a3e0a32f52b0a90bd24d2f25c4444b8c90974ed210174995ac4687952407f4451b23e49c9088f921097af68886ba3632595127332a0ace1474449d854a3e12b5049da42c0aea14917ab0848a221612225e8bea76126af84ba5217860ad21922265b90b1246c4c89811614c49085d0311c427e488489862e41ccbd16e888c165444c50567048ace255110f22362f48f04891a24c5e844d2b50497111282c085052117a64aea09342ca088590e1ec5044a96e325851b42bc27d311424ac4c41c64f8b717130c51d534ac30d3912b4fd110b70e34ac2565ba524e53b0bb1a613e61a6e11110e9485ba761424989598687889971057cb9122888889325c52b05c8a11322451112b44d3b42c0a709931c29c4117714c9354c60c57d291392d231c87a76182a096e0a110f24d3b42d1b0e311130ca9861a520f608f54cc34ec2229593e9389c848848b322224a8990872a53d0c315328c69a560ba30a5c44a8519728885085096e608a498d2645dc5b9291869c9c68faaa0911725e8c90a330c4c4245112924847193e4a428c5390e098a561c68fa8e18651c8dabe24c4a461aa62262526184f9c60c338c4fa8e46d111290bb4ac1ec4c85d92124d1b088a524dcc34bc10e8f8bd2c25541d53142da51391134bc8d88987192b524aa88da7288897a421494bd0b04892b2f53108912a244548da97a0eaafa82c688891f050a562228f98644c8d89e91b2c2554aca164840872bc891520c24688dabe05caa25e85ea3e2349102e4479132f4911823aa8209f2266990b11328c618899261e52f5d56d))))
(br 162
(br 50
(k 8 13 0x1262948f87d1265f8c329221c408d220c4913cbb0bb6242ecb3126234bb10e2ccad04391a5f9b20e24e85f87f06129a638d913a44823cc313e2ac47c204b88d34ecad0898d34ecb30ab12f294d90d910224cbb244244113364e92042046d2ae4ec2822289682ace93648161450440a3e04f9d240a925c825c6342d0b4b48992b2524f91f09693e4bc7b10b4ec4ac4f4948e911e8f847ce90e946c9e8bf0b3484d92ac2b42528f88f2ac4ac9f08d1a487056a3e13ea18b8a5a23ea4986608348b0852887156749021f425cc105d98253825cab14a30cb907490215630853982448358870893a42087d1724f8408c12b4bd)
(br 42
(k 8 14 0x2941a4c31b217e5582ad614b44989f13925e16e4a45694d1568f826249a3625e20494a2625685859a3e6c825e2fca52046489d4b41922ad1f25a23e5c8dacc830d3b25a4bc42c6192f47c8ea921533a42dd1316612211f44ca4931256608a99922d874844cad17e1894924c2561568f9d21d22ad1b10b21c4acbf1531412dc4ad0b44cd90639123252d5c4ca94d1a4a08610da0c21263493d2169e88b0c21fca52243e82fc4795a4687489697e31c8110b0398712b48b0a51fcd902b561234c9050c8d11f29d2b12b20426d0f09b3243649f0ab1f407331c4b91a1c4ad3052104acab1664b8226408a64986091e27c44c2e49f2442044894a22625652852a36b0823c9c9222cc5ca7a2265f8244832b4bd)
(k 9 17 0x2b46759c6182ec459b217a5c96e17aab8a903f9860932242eca14844884088985da764aca385da16909b21020e631c448c3484548af92611269a5e1222b48997a2781c68f848926638a10ab2f4124d321c25c27421ca94b458420cad2f44997e2561269d84853b30cab82ed2b0bb46c9897a08342c898b309ba422564089b93b1f4419766c85e84dc5b916618a39a68f9d218611b534ab931256166948b990b2365589590e2424bd492842362ae9e9132a44e8978a9aae5088792f524930a90c11024e8970e92948b1762ac598e30974ac1a44ad59252c88959a650830c5b9420c12345b9522565584095a2d8438ab15a23d3906113a18e5485ed613249c854a9249a761562ec1165088f13e0da1f49b30411e1ae2dd1354c0da4f8ab5fc9e95221e3a4898b4a164bc1a45092b54c9d0548e20d25f8812952d07f0509566088d0a12dc598a497210e20c898d712609d90e7198e27a44cb31a61c623c9e956548b894d1d24e8718c327a5289089710b5345b8d0a7623a438389852ac68549074a92b895a8f82ad5328e4a42844f4b746c46d2f15f2e64985b92b50c46d1f0ad0a123e55a7627a4ec979662a60b9504b725e8983e85b8ab27413620d610c12848d12b136528b8839883184a49532b415aa48711025ca166c87484b9823245c823cc12a4308ad0c30fe1a44787b06121c1d2958c11f4a12f445)))
(br 82
(br 170
(k 7 13 0x16644c4584c9c69d85d80c40c481444bf23e8585f9261412e4508988a116407d1e4418593657112a2a4b709b25a8597542d2b28c9d83ca7a0e607e888859b24a871898a165f838c730e353c870e31431c68788d9362fc9331c07b43c19cb34ec51c4ed0f21cd310b05994224c5792d34c4acb927c21e2224889b9d24a82383994212b2857b03a9424f9022562222b4915c4c3)
(k 9 18 0x17e9d96903895750c74874a56a091f12114149c94a9a089564255610795353713a13749c949430c28e68f84a83a47f1b255d8d4c4448634c309b2ed216549e834c5051357c5582dd1308f96e31ca30f24f55314105ea86b08a98734fca584ca7a27d0b087a9e38c2e51353450c2fc9ea1e27a93887a2628695a762b24f49589089b1c62fc9593d1cc29a7193d17e4ac9788e1364c4a189b9c64ac9f65453450450c508a322618e47ac218ea68a69a6c289922464498848451849222a085f85ba2623c9b92b29611242c47a4222659843942b0b0a11361430a63a42a693d7152d0b0a422364dc8f90b36431d310791b25c89d9d212a484988989213a44848930c23649c8fa22224bd10b46c9086ca264dc93888a5e5d8264612423644895a0e917a3193123e27ec0a5613b264858832be18e4382ecd91525ba1e15a12f57cbb14323e30274a5612a2f485a1e21e4ac5702b98e908aa0895845e420d1f4442453110b485470638d218e448b91322445487a0830ae4892103d2242f4909d228e579869e83882843cab28884ad315c421644cbb121142958490afa16518af92b31c44ca994f13b50c9ba1eb0895842d0f256b09320b913e32893a2611f42c8991210f2264c4bb53c71a9a968859292762e2485511114ac5c5370638bf30a888bc95f484b4888b0254454a7a2b24ac9ea3e4b51d69430a93859885842d3b58c97a3625e8994710b1d24452b03097a28e48a4e9e895871147256a084192b28e505111415c4aca3e18e28e9e92b0959122045098628e4acbf13e9084482dcd917e29c439570a0a861363887d31d2b09598e3385f8c320c0c742c50a560c74acc34841c46c93e968a095109ea3e126a185051f286958a7966638255111267188f89f34c26e0fe95a2250c968af0c8a825649ea3e6183c90b0a9222268af07924cbf47575))
(br 74
(br 186
(k 8 16 0x13746c464d30ab1a6a7820493986a18509c61c6858888d91429582ce4897a38c49911041a366ca7a12618e5e8c90bd2dc284648bd15c2f49f0ad31cc324c5b89f38c31d2f1592222f44853d42c31c5ba3618ea682f4509861427191b15db50638568a14dcc31210e617a8895142c0e685a362e2544908a12227185a29a1425e871a5a27c811e438c1c625663a763641b295a5a859372220e3256638c30e32851f06c89c9266386ca1634d1b01ed3b2a67185095330c4454d49d5513b1921865e85e8579a626e2acc349c091324ab09ea564b4bd42c0d72acbd04bc912f4b316e2bd1b0bd26e42c46c54c5ea162fd2b3642b49388d9262bc9691138c6308708738c38c6992617a34c7195627c2765e8a1286618568bd0bd47c649190bd30d0b23c4644f895847a5ab092f08f0ae35c648b754c1aea993b13b2cc5f8e61662dd1b0569864ec30cb71110ad4ecbf38d13)
(k 9 15 0x648bf2c211157d2b095a222ae9b9535444ad5905e951154aca321422a52111957c208aa156908b0a222842b44658d184584a909f1614c49d53423e64a3a1b4152368990ab36444456b4a2253d1592f2222c08325591115e521038911675712a62a6222256b8ab2c88365711d22d288a621ae17938da70e327c1e46c8c91528c86b912a693d4b423a9e93122618e16c8e88e85492636a7615a264538b3043a82244a947c6344745b9525785051b2564c44f9b217e8885d8c4911102988e328435c2848106caa66484f8b70a130d370b323c2bc5d8c938c136102539926385b88711e2c2719529681b4308510e2b089f0d90bf24c4f9020e2b888989b049a76a78324a14ac5fa621b21421cc4f9862fd112755509dac25541323244ad59474509111b442d510c913b16e3682bcb715324ca90931b2324b0ada2f5411112aad289b8a0a76176908c909b863a4249c2528611f31d3f6954d02e9522642a46c8c91222b43884a9e89d95127424e47c2ed13256a988714d2ac54cb71771a61d25855315344ca09271414ad3b093a7638c5852b4742dc6c85489d2fc5a454d613242ce5d97a31c286504c728c9ea1612b2841248982ed13146308792f5114b585))
(k 9 17 0xa703d9222051f0468ad1868f9820ad16cc90872744f81c644c9f2e40f626caf9721724f91a11a30c9d07d09b1825c48d13a5ba2213a1111b4790b9192409714b415a6482c8b723442c8729219240852d2b27cd912d21e1b28d89119209d324488ad06493a94a2613a8f9260814646c8c11322421b28c8c12242828d9192e4508365196a4222304810c14e4c2af20bd4bc4ad370979028ca3644a4e47c2c92f0a310e4bcb90a31434bc4990208149d135043250b29e49c46d5f1414ac9b89ba5e568979429088d92b3329cada2360ce5bd1f0324ad2bc44c579821432251f4843044b8c90c322434c598ab244bd023c911665e8c106d26490a220578bd46c2f52b11e5588d9412dc3050b0a095a90b0a0b21225e92124d3d05c91b2166b89109931c698c30499121e44dc639b22e4ad4740c12042426094213e6c857992268bd13218231c2f4a312b36413e4492f48463061942112858991e447c51d5312150c9d861a4e4dc4c91e0e327623ca11021426485b88f26420442c8f2f41b413eab91628c6c97289a5a09f14e2744c84ea5a60850d1f09a1829687195e5c8538af32409355d2914b15744d2d0c328ca10e32960c354424d4144c24c968a14c42168994b0899264b4c30e30d926c3652b15a4fb8209f2e4498969865190218220420541126604508af08108131d2d1730a10a130c6389d192968c10c312d44caf05b8ba264142619473049ca3e36889840a16216439b2cc84b4598598e32e444cbb27c6484e8f617608a648c724c21c6b8c908131d0b13d29a27a8891d2825b8888c10c12644a49d0c128450443885a2624cc91b58505ecc952c4384395a10e10e95843a3660855c4398235c12d24caf3244b4c30d72ec3244c8c11c62b4b744c16e6c946b8aaa3a865))))))
(br 149
(br 133
(br 94
(k 9 16 0x294312638ab2864fca52ae18e4aac22ae5d46b8baacea9abe0955d4f105c8398ab54c1d4f105f94a63aea604b0a82052ace35c74aea142c28655f427eb082fcaf98e3c45c8638f161d750c3ac2d2833874952be888941614c515709eb4a6398d1022be504409510a712e15c4faa6ba89086baea55826443a7a1a4488baa92504989e2151055ade2e4b09135049eaea4c4751812fa0f2a49710915041cd2118d4c4c55b42a6254c8aea4c457c50c484c52ced29b50bf18e2beb3b0a13b44d5708b2ae2dcb38b39574ed755842be3156112a6142a4448990c71e24aaea9e827c50887314608b8932655494b416131d2d0e92ac31d31034906a08c6854420449122c6ac22c2968294ab122ba89e94125a4c4c725414296852ac225a3a5312a218ea4aa60f21cc53972161292504489722c2112a098e2c29898a1674b4a4811628d6714e9690212d2e53118d5445844a8a5504634409d20a74f49798232aca2926045257125e5f452575157292b0820c4b89162c4c80ea519722545085c922b084f8a10912056f0d318628ebd8bd906186ab8731760ad184419467885388354c55aa21510b9595671651673c49515f64458d7d03fabe89863428d7d32ab0a5e98a2a0e951c8f841ad62dce90e92ec5285d94ea9832889106458a90fe106448a13a5950659d20653a4d715329d671470e96546b1750653a45289919512c870971869786588b1062aea9a260973a4226b386b8b728243ce922c20c6183192e358a714114a5597215a18a548559420ca448539321d25285950f10f62432c991474b4874f41722ac8b13127e5385048b0ad34c6192e18a54825cc31962aca52fd45)
(br 99
(k 9 15 0x2fc47c07e9e9494b4524d928c5240ae45a7a718a28c48ad4f47314705b2945d428ca547c26252a2224e5d8ac8398d62fd3f2ac35c879c616c558618ab35c5aca094710f12e7194612135c2ed2f12f1468fa4625a2aa6193615a5945d89b1565fb4e4384485290e1722948b0790ca4f89184d8a61ac26c730a530c18627c43a5a5d8d205394626c524d758c4f4b3aa62fc4c422cbf48d110bb14326c2e4529861863582c2618d61322394615522cbf0d70d6559b2af852821c4f9c612e2924c94614655821c5194a91b4e50c35c518988baa825256328659d5f32c1474b42a54511f4f4f108f8ea57d312c20c94b4294a94844c42552d5943c421cb91521e22a469132a484fd2d24227e988528c29729e82fcb95251105909f0ea2ac50d75254a28b09595244c9b2ca8718a3061acec3851a462fc558a184589b15696843c9b0e659d530870e67189082a49511232451c40932969462d8a48ac9672442fcc144428c57c9f27e2aca299617656450c9891f28259c26d4728ca285d49548428cbf36571061ca358c1cc4baa650c554c30ab51421e2aac3861abe5186190e1464b85653f2ac6b04a94a3242442448d08d32416c25c57264a31561565d94e07d12c468ab14a5f84a887058c73294439460971cc55932146a19961592ce254658ac8439523592e0b6538bf0ab85b8b651d870a52c64b82d90e2fca338d3b)
(br 74
(k 9 16 0x58478851a22136408d705732422cc515a27c554b71b208930cbf1762b450902176274571611942ec730aaa8e2da908b0a5a54426454a7a15a47c50a927185388f97e34c659e22922ca968a8949444d521c3c4908908f147c35451c994b43c4488991868884c9423642dc3c490a3e4445d84c9423647565425a5d8972ae3144b45f83f942176648ad11530c810d707f2a640ade17630c568ca15a2fc284bb1610bf364509864e89091135427c5d85da222fc27c5699678abe151262594aaa860b624490a7e0914fc4fd4f13288888951242a385191f5042a4444bf1962ec224c35241867189d0730791122d9aa17e78821cb72a42a4538cb16e3c49904f82f96e2daa64452d05f840992b08ad132192a99b2b88bd9852aa0cb21c2fc972ae1963246994e408518c32dc2ec10e5d8a329c16c970a309121cc305baaa2e29684c4692fc889166a818ca30539aa45aa61872ec6285d9aa21c6186a95355c7305f92e15a4584399610e51cbb0e62dd6f0bb08b1760632944c9465f8cb3c417e4b8a30a332c648c3017ca30ce4b86b05092e2d96e0632fc4387315a2dca738d3b09f93d2ea648a99ae34c4448f8d91ae294bf09113f14a6c81f8d947c25a9f94261848855ce94fc9e84b94614a9381f52718c6b99614e3642851117e1426b888a7a222454e92ecab)
(br 69
(k 9 17 0x1571fc17e2d8d91943a83aaea27e908889aa0923a4a50570a549c5b946102624ab8408b631233a56d7551c1d2a49451a41722a52d14943c585575941c65f9231468f8328a498a3542e4e91821821726a9022aa4e85c94a1ae59c91444294444c52848714514215551c590e94fc6153d09b0ca1466a8da18a54825cc528ea48a3a464c8608bf5944e899444274691420e927452440aaa4b4555a530a6c8234b9192ba8614ac9213643485c8c14447516728e49c5386193652844427c46a9214a969e214203f27d112e42e499314242a38aa9312c2484aca5a17e28c90a92242525571326aabe09d12251d112ae2628f91f274468910b94444c84fd11354584c91453146d0c948451425a52a426c86286d24250890890942548564c31472be5f9551212226a84c887161132509113154965430c1ccc52aa1922a66084c98a2dc3145fa3e44c2acd716c354524c509fab24c4a4982888a495309d1d41d4810bb1944fcab0bf06530456899514d95c4146b382ea514529a6908408878752e4a30c51e418a698c1146438bf834abea18988ad1022be55d211cca705f44c29c2b4c316e24e1725155743c2265b92e3585ecb38a3ade6a961061a8e789451452ac2626a95518a27ea28a39632ce3182e4a71472dca316144da70a8949355272fd3b)
(k 9 18 0x528bab0a2c2969450a9a8a508509920a7514c112d2c2514648ad14a6a812e35d153a4a285c8558b7182222409494549918a29426497860a423a8508e91ae2aa196a88aa862aca285490b95141821563396f32c6b8b950438ccc8a8b0a2ca38c97a9214a90a222aa1569f9491675152d69c870a11b27889d07f444c28979b22c92d14343c50d570b928c1425c860a22182658ac9563685d44455519c5547d13150c9685191322ac285c8ab5941828892d1944c432c8725a529020f15642ed8d18a28c97832850a2a28d65074a2228ca19575554904094a3152157c4b46d30c518d90a1524558d31492b4284c914a4842648892128a5b8524a12425d8888af8872844c98aca82652d09d19213a444c30cb2b5552ca1762ce608ca1b24fc3652d0b39134fc519965251512d0ab365450f11c64b432d453157127c25e628bf27a514314348314a30631a6538539762acd54ec15610e25cbf16ca501c4c521c5b89d08705d29c44c9b24210e518908f26a84f9021aa4c8ab0a397631415cbf13e2ac5b94a968ab821c5f8ab38c538558a090e518539a6d3856421c5b946524909aa1a6a286a956b88558a708728c35a768f89d8564873144f4ab284a9)))))
(br 143
(br 97
(k 8 17 0xfe11a16e4e8912cc1b4ab12d28c438a28b316e4b83a975554ad0752445983a92e0ea5249d1561942756514215a2dc4ec9715618269869942a28a383c8e92dc9394a1061d2528b312228432ca33148b0a313a29450c48c5550f15620cad03595a518b692f2cc5291a1462ac568a549c1724b90f04492e4196e0ca2b41e4d5464c70605552b40ae5182b94a2d65b86590e51c6cae22842445c4a52aa32a5c4c9102146658d9175284750a992e22c1aa9f90e5bd3b16d24e4849e8a51a65592a25a46412a30527146285651532b28a8b29755b446451c7f50c15a3c91b252294d30529a6a2820c9717e2ea564949421fc598a3314bd)
(k 9 17 0x314a34ec2a45186294e2fd433ac3264198e2588b14652c4b813a3597e18e548639461468c88c92e9d9c60a90bf1062762a45b14a63859c5b22c326a392e284e366c12e20c43c18a9d8765184a8832fc459c6b58518bf12e23a8c996143232398eb14130e52cb9946978788234b28bd28c9798e1465384a4639464583f8294c7142514c50bd464cb0569162f4658a190217a398951525f8658a90bf2541412b4bf0bf2945498e71a4610e22a518e31192ea2353b0b99069385e9a627e5d44687f1a60a29d29f95217e3552948c5b45144f4a94a46992754c34c1c654a8e0b962469a461a631d5317528e276b2a4e52831ca51aa0873044a9212eab68b690e6389e8b935c6ccbf23428c28d1d1594eca08a0aa6938ac8a928249c2a5235ec0be54852a4e3f88a9651aa8c89389e8baacab98e351d6b2ac0e6a986b08928c5ac8314514a548234bf12e2643585c8a9153264a31212529784e89091a2324b84fd451ad3b2cc5945cd6b12712ea9825c7d0a32d6419665e82a4ab0fe2746a8558d528c9513b07354c418a313b16b474a089e8b597e399531551535d4a29ae5994722c2a64a89e95651c97a3613b254276549460a2a825c4ba952a384a8368a35056b0d512a9084b8418a092166d470972aab5855483282a998e17e1cc2fd3b242152284a30a1254b338c54c559291532cc2846a8da48435419cab2544ec255412f42541c4a50a5354a90b31524a44aa5e0a92e2c98971454ec2acbd116a39a65b8484244c717a418458459569186386292f314b290e5e87115a23420ca51192ac14a638bd49c5b8359525182ac28e629465485c84b9522ac8b0ad146097504b70a32a45285c91648cc738c2a422cb709714e20ca515a20415320c9715328cbd34c13c27a51a761194ec6b1631391ac58d2f2762f818e518a720d4f2cccf))
(br 117
(br 97
(k 8 17 0x51c51ca10628d212a508cb21c2ce3145090e1b259a5e25a28e438c61c6a981b511145484485810a51424082a24ba5e659574a43045289f16e4c547364255432ae52450d2d18a2cc55ccb0b354d710544971cc4e8bb15a1425b8a30871c6358b395b05b9512fca1a8e4dc2fca1ade4585f8872321472fca312e4084b8ad31c31c22c629194dc364bf09525cb34ec29413eb285fa5a3483490611629427495095146358948529064f9b212e21c4f94210e27c25ca3142286528c532d5f043a8e08327c2b49512e2947f1432fc2be4f84a89f50c6b1432cc0f25285292a6284385f8fe08e3594610e67421d61284bd)
(br 91
(k 9 16 0x2f665c5f4bd544a293f2f626eab8bb44c2ce3194b28cb78364b28c62854304684c9462f59b09d09f38c631870634b4b9a86a38a38e302fd9351c719462ae598960e61462a46388b0d70a31ac538e62599b0bd05f94a5542f5151aa2554325a1762651118c2ca3189783552d2a28893d2aecb8bb44c2423989f9390d90a52f5410a64743328e23a51d430d728d7357c12d65451d7350cd3851d4317ab88a1a520bd444ab84da5a17a6c8a109b6543a8a0b0a30255462d714a44a4a389b26589028cb90f225422c992f40c20a63c97a1d4a113d28a6caa208b1cc5547f12a1111514c48b12a5385e84f9b24b4630a72ec35d1302f0e611b22ca726d5f54c2f429ca381d4a721e519162ec1aa474a717628c730a097a12922d4328a2a44a93718e2c231c9b8735cc6b0890909371cc8b08914225454946a9825c7d1210d655c8793f22c29c3985723425422cbf5bcb309509528c6387314e2422fc4b85092a28cb305b12a2a48738d3b)
(k 9 17 0x7f1465d851996034a8e4a8bd2fc19c2f9160c58d71fcaa97e32d372da5446294315228c286a095118a5e8629234b429c4689b14650a8e18a12a918bf1821962b4c71522ca5eaae0bb48c8889198e32c5089188d29d3f06308d2a228e6294b07118a2355748c284a90b2a465eb1e2e615a268a112d2ca444348a111a9186a95211b282b297aaf85e8bf16551c6382fd7548c28e5f95f2465d831c6b14e14e628a11cc2ae9186332c48ca195f0a751cb3ae61522f4a305d92a2ae54862ace0d655cc738d3b0658549ae5d89714317627a6544695a2865497e28418c9b0bd19617654a2615208e5e9469790e1ae16d2caa593f07f176a095744c31c5c92950c4a450c2c2a19ae518961c61b2af87192112c2e59b0bd1723194b050d752965c8a917651a8e0bd2cc2e45e92908d2228986650c50c948961b20cca30b90971ae5e86b99612e598b3976146a38c69783045c93614e12e2f4d71cc29cbb0ad17226c630afa222b4ab92d28c0fe6b89744c324639c607f29cb385e8d525c2f4d72cd5308717a096238a39c61aa52c5c895176538538a332c444254bd25e32cc7113196ab8a3854cbd11528c28cb928e3f8a907329cd748c9f)))
(br 135
(k 9 17 0x14534c2ed6518a2cc304c30bb0a54f4292628a55946552102ec61aca186a4869ae62cccf132a2942052a7a5d8a8aca17e5185f98618a294b315117e35c1fc5d8732cc53a8a5e8528b08a493e4a9b217e14e14e629aa09529c2b96e09d15a4584e8a72542a4f118e49cbf08150ca28c51a4a72262f4872ec4b83985391625c25a5148b5bcb30a70628d529c870b91ac1aa53ab6518644bd96626e6999e142286a2850a5a12e5f8a18c54f455c5daaa0d6599869d819e54a8a13d604c514a30a157314a2a7a087354a98c35553b13d0cf0d303994ea98b363c3153b0bf30d452f4063ae25b8ac93eaa9b29489794b14930cac939094aa621c30cad8a74ec27d5f55459c9094b05993e2924e4a9976978a59492ca6789784fa9233c9d129095524c35b44eca5859a72614b704ed8f2dc314c795930cb28b289498a2952f0d357c614618a503996eac9652dea9a7a2a62a6b889c96e59454d3d10e19eb595f039aa69d89e93b30d2d4442548982f8bf21c2b45086187327c2224397e71856c870832ec27ce361c338b30a328a1762fc5196529610e28d2f50c27ca10b91422ec8d0d52a45ccc504a8aa2b450caa90269853d2109f12c9d8cf0631495152f2cca705193e21c28a4697e1214b4e316f2cc11a909866385e85e9760bd2ec8712d28c0870fe519762ccc335d23)
(br 137
(br 103
(k 8 13 0x971452b42e5651868884d8c52be658a0a5a4f8514a10874b4a9094ace0d35ac4b832d6757c9f06d1452a52f0a0ad648c504a88974bc59c65abe40b2e09f2444e8a92761fcb309693e13e204bb0bd8fe11cb30b326d3706c8a7906598909421422cd2d2225b81654454125a4f8a949c4ba6e34c5d8871460cab38518a11371864b83e88714c7f0514b292e6984face28c618d60d328a358bb2dc0fe9b9661292dc232408b959c83083186594a98a349cbd)
(k 9 16 0x26e32c4dc5849794f1fcb310625e5182fc951461a61fc2a4bf0d60fa5197a26c32cbb05f0471ac2eccb0cb25c2ec719460549c651aae2ae14a514d317622cbf4ec20428c2ed2f2f435c950cb22c32cbf48c87157146222c096517232e88a822229b8fe0b94449489391125a518d61114dc9893f172b78698a0ad6ad8bb07192e4b45bc9b84592938d5715b49c5bcd754c54c2f5570c10c52ea5e8a11a626c5dada0972e44d8bb5942f54515722265a5e1464fc3042ccbd4dc43828c2e4e315c5e8599ae0bd28c8755c5d8a883f9ae0aeab9969193e01d946b585ad2f34c55c8b2be25e4bd1b53c9797225e9b97a0d95055f05eafa9b95709f28d6b11630255d5f4a42caafa223f89b16b1b21662a4a8a5e116a092d14513d07f2cc34d454bc28ca2a825e8979654446b0b31162be41aa625e4fc57c9e94514553c9793754cbb05f0bb26e359454ec2ae5084ca221a628c398ab90e9d9c65b82b2555372624f5115ac888951291531fcbd13d21cc78888cb25ab89650a29154a55955c2e69ba824fc4a432ea09b222a594bd0c52845952d57c21c1acbd13617a3f85e9462824f46d17508d594544949415b48107f5141514a53717a1464b865abe4f89b8abade56c3596697855cb78bd0d72fc978fe17c4186b8bd0a331432d5525a284870ce15f3642f845a222f45083f93e22233a6e91818a2044595f5bc254e325c5186b0a2a6e33822cbb1c65b82549d12e284519210ad2f4871512b61acb34ecc3))
(k 9 18 0x10e55c2cc618be18e538438c51662924f8ab53c67c4f8730a74ec61a6e1861162ae6190e18a11c186ab8f24f8cb85f2549f8254ab53c598152ab95528e4398b29d4b02a443a864a8b31821822a4d51612842a44b49f314284548a49112556d09f0692a44383491a0e21a43e87318650a8a908515472765acbd853ade14f50c25aa3aaa1962355718a438a3a7e15a2cca398627644465a6e07d444599565f827a948fe5cc5f4b996d48463498aca147595450a52a62a627ab28b70e92a6a285b8d321c2ad5f09733d4114126e2caaf98615a2b6418418a921c6b9a64b8c70ad1865d8a719e0b0a8a6996e0d74f4a59211d255a8e14216e28a0a121cd725cd31760e6598398871863f85994e9797a14b49c2aa14ab2986af8678b34741cc56cd31660cf27ab798631d2f14123a559960e922c5e85589b99e2dc2dd5f28e2a2978a98c32f47f09b9864a85d8508c314a5e8a70d719626c5395f22c0bd2557526212a7493d2ac4e49793f29e59849ca391634c196459862cccf2442842f4c313d294254529562dc60a4225e29ea095508357c9e94731d1105996e08d4445445ba3a2423a420c9524ea0893aa64bd6b0ab0a54844a92f57c26c5bcab51c22c26d530b9a5e156b59532cccf1650ce2be32c5b8b329419ca113a25428e2dd5f50c06757d4328e4bc9b93616e51c5b5375bcc33651b))))))
(br 144
(br 162
(k 9 18 0x2848f14e18a638b34ec35cbd1b227cab863854a5a4dc658bd1b24ec27c64aaea18ca854854a9e4fcab8a138c6ba923a43043146b9422953105e94d27a2dc48d4f12357d7327611d50cafa8648c4ecb31866c8c915f2a411e5d8d715a30cbd0cf11d57ccb0891c61a647a8e15f4eca14dc29a246af8b75cd3146c1674dc5ccb31ae8d85cd1b53c2fd4908750d2f05d8d748c14a919534b44f8c32762dc508176b8b22624bd2ae04f8cf204e92762f54911d23650c166b98598b7186a18bbab69d8a797d51d3d0598a711223d3b29213b3a46097a276a389d9429ba1e276524524610ad292a994f0af94954c54d2d32a9888d05086495254d2d29e63c65855a924ece303495a2f4528608e221e6840bf2b4c7474684d72241a41843497a508628a7b1212d624d714a18e2fc691c65482842a45d624284c507f0e6569929ea160a0aa6478a59534a49793b17142c5c4c316e0a920c38c858c323c106bca52a382354128e2846284190b1c624c599529f842d6d0a1216c29313244fc32462a5216e27a9497a0e20ba4495a27e18a949426b820c61a8e28e2a4e90832fc1b22a4835c4a50bd0598b72b621d1b0d333c54cc32ae948c294a5642f2a99594ec112bc94f2b255d4707329e2242a56d5350f47c1922953b15713743c2524695327c572ce2b413e192af87b21613e61aae33c12656a3e19e30c5f8b34ec5cc830c315327c678afa768792e07b4ec6a89d9865044f9761422945fc8b0c92a433c2b4c343c2aebf8cf27c5d85055f1aa0a95044089493e43c468d533c2845698617685ace438388890469124b49f1820d61665694215a15a6a9522e62f46c95f13f4b4831610d21b46287d09f2849899229e5344d8a996622c30c458b34ec4fa1e0ad24c4583e9b214a5e89b041952508a993e5d96e08142c5b86a8b724c54c9693e2a6598a98a913e2044495a0bd62410256a52534a135d13)
(br 106
(k 8 16 0x48d2d50c42d3123e27c4b8b3089a5a4d9021f427c59a9a05912652457a32176898b3634951ae11953d1f13e2041a4308408918d2499571754ec635490cf16e8f95a09d8812ed1325e23244c56444d614ec534e343c44d2312335c48c4da169684d891a7646d1d2a4246b0827c91a869689da9a14329a9190b53c27c5492d2b24dc0872a52d10b35c5b9375851323e0a79462ec45a5a24cba84a8938d21842e86d2a41845d4812b43ea3226e29aa19192ae47c55ca69135858517104aa164084aa9a1f45697d4c4c9)
(br 98
(k 8 16 0x448ca911142ca84aa22604252508a95850f0d6a8e3a8da10b24d851760714a42a4c110f6843051169432a508a935c0e6216249422a446c953242a45088595323611aa0992199504654c951c2266ba22ba82f5612624bc5c50b04fa16ac89b835d370e327c9e9428884a8a90aaa082f43d161154c90a09ae0f22a4bd19e1d450c2a54125e246b0992ba84bc32450ac21c46091f222d2a52b68a48748a49120c94dc74949254608a493e1825989d952c68216ac93b50c54b4a0c16943048d1522553d4740c138d4725e186948a38ea1526b84c4ab9c65252314327a3ac4f9531c60a14443acc91374a450ce3584325230a11124f4c313b0b091227d375c43a460a92878254b7094ab216ea093e16f2ec870a9912b88b8a1e27a504c91752226ba262c25640fa5e82492a6487903893e548479611c613e43838a8e44827c8f3042242487913d23e3884f9824c4c742d2d)
(br 82
(k 8 16 0xc288589ba265d82c29bb0a4f50f4b44f54715a6d4be86145844d88911b615430ad47d8d063b0a30a89a5a4f54d14f2863a51d05b90f10f4dc85ac247c9882056111b28e31c93a6206907f28454ac225c9892744c31c7493147d4d13f15f24e51c89a62be859124a688795f4441a48314d2243c8710eb1125848887151c09287888a8e1c4a107107162420d4d2a413746c879272ece910f1d644c8d82f46942c9d86c85e8d2a3844b4256a7a26e15a4445988d9d242c388c71529ea3ad28282c294747c46c15234d1b1d64192704485e952418bf42c638a9834844a828d8a88a3a3e9b8348a3a823a50b14749cad4f44f8b0843a3649c2ac53c59a360cb224c724e9e826d1b14332c598bf24e9ba3a2c24dc0a12dc47a7a21cad44d75)
(k 9 18 0x11318907f16627d1135c2f48da8e508c70e212e1b43c85d14231c8911a2e227c348679b20312243097a0d23648f98e1b23886386794d364718f206113e349425681e4a105e95627c599b24081128fa164742b5430d30ad08f47d0b11f18ea1a8e4bc28e8fa4e14347c47ce30c32b5370718931422cd4348c30c4ba262864dc9f3042da9b82b51b0a095a4ec96a169e828c4dc8b1cc8d8e311e15a40a2610227a3694208121645a32648af87183c8519928ca9a1c42de54d4d3a45485b430942224534c90e20c26c8a958435c17a91992146638b732447cab1ae1b24f8b3112a68a6961524550da0399923685846d222534d71760da324a6a1e9e90b16e4dc27d5928440840b3a27a29a8c99d1366c89889b93e29a28d1914d48c9e9921c42851112314d44ce911321648ca94b44ec9b9510711d25493d474152a682a54d1d22b53f1114dc2e2535230a9102364a6a820a92ec658ad4ed8d0ad4f46491d054a6e1929e8da1c631c31c7196e23e5591d13e2046c82ad1f27623e51851a2623eb48b0a164f49199296b0a14714729c50cc729255ce31510c938c47a6e079474474a1a8ea085054735c53cc94f44ec50d1d2820ad23d514dc2d25cd3d5342c21432b4e9474a6abe0a7a9a56864a7a8ca36038c7951d3d3649d8cb27a14e1e4e30bd55d4313b0f28c8464630791c69e84ec6350d4f0e305f9c654d43236b58a393b0ad50c3253d23d0b0632d611d46d374bc2ac11e919c69385e8b718e17a6b86bae205135c590a11ae22475074889152a689310e56a3e15a1c69382dc891422a438d275342aea199219221c5ba5a16e25d3b0c30c948c5ba6e10e18642cc90e32dd3d088a7a27a1969ba82171584ad95348c23c40a9a2a68d9ae89aea4a83643a52d14d2044f97a22465)))))
(br 159
(br 94
(k 9 16 0x3148ca762a45b8b8a8623228a629432466584f45298e09eac263951282628488da0da0da9e8915945341b5655a46c89b854a3e4c45b93d0b30b735d2f5144bc939451672dca1a2a8d84b8a294125e2463c49f2441454bc8747c9889118a464971451966b9262325144ecb71ae5988c92718a6188a888865a5e48cc50c54ec4eca904f96522cb755c3149696e4bc989232ce35c62a8a16e9b9272ec25413e488a5694694c52ca2625046d05da5e2dc6193711f2c29d85da464c5451430ad0932651916e8aaf614a4c4a09592a25b49e89885792716ea0959454276458bb514d944c46c2a6898449294f42fc514d7286978a9a6e5b843a4614a48c9b9522768f84a53d1712825151f2621269692f24644cc53ac4649e97118a5f4a08a8a9a294584b288991b2d24448c888a3e9eb4a2221e89881a48898a3253d2325043a8da1111114c4952c217e4f5850952ae8981949f0a1262a3865976528b08b4a2262a5a2ce08329a5c4489475a451d871535051f24614347cbf0cb4bc2eca9853d532dc11620cb72e458d3d44d4504aac214e8c83c89892e5f821c91176176938970932dd134550b)
(br 99
(k 8 15 0xc651c21c9e8988b392a6c93b05ba7a888cb0cb1862cc4e5314bc1566c8b30ab32c6193b3a51b0b38cb2764451b1234bc60cbf2b275821c2dce34ec1aa2b471906a38cf09395a1aa8c8971662942824a96e6182462a48720ceb2862cc4985599638d832fc30ca195327618659830c9513b2dce309d986438a197e32d590619d633c5b8ab19628e53430d1146ca9861a869e823255943152315230c346c2accb3a51f15528611924c2fce30bf2c630d4314321c25c2a4539268face12d0962444a96946416e2ac8c912112c284a9c62225fa3eac824ca72b650c27cb1996978af8cb0cb50c126658c32b64b8a190e19650c8f0cb2ac4b44b9c61532ac24c973020ea988aaa225351f0458ad264b0931156444bf4f50b)
(k 9 18 0x232918e926e4bc2ae26ea98a0abe232758cf4b415ea089698632d271532be8885855f11154d31043abe15e6b95b1450b735ceb1192ec196498c325d2f0bb19635c35d970cb4dc0ae7189355d2344c18a30c65a4617293857d43061ac2658b8a9e988e317f32a2ec648b930a25a62a3222211e18230d5f4b430443a9620c2d2969572dc444970c90a69786197148c445270969570a525d692222be9392332d1342c4749b89e8a09c62ca8598a2265288586d2540a713e858ab14738d2d13b13b38c558498ab42c2ac898e33546d55c2321228fa1629a23e9ea2623e17e1266aa16368a593b09350433d491474f41b5191a54a418a3689517e918a095549ce311f292126aa93abd89192925a4ec3a45f8b72764f471a3e4bc1922b53b04999e8f843843a7622d230568c516e1ac4492627c5f89723697a260bb4f4314e90b713b2ed1311f29c47c8d92338c3128f845a5a2ec5597e85a8a18a5c49e862965584508348b691d1395ccd50918af21c4f49331447c89aca18a2553b0c5284252aa8f94121644c9b91b25e4a48c86292f4f4354254b74746d0a6ada11f44d412ca0e2aa897a924a49d0c51762dc274bf2944f48f89d88fa1643834a461760ad2ec8d9262dd131134bd453aca902ad3d048d4b244b389d8da0b75348e93b3ac9504a93a4545b9b223aa284c8659562326188ca7614e314a299e74a3627a16e6186584b98a2a45ed5315623630cb72464a8cf47c5ac9193b13b3ac6197e11d27212e6b95b46ca49434bc14f24c55c5b93e29a67aa619e534c30c30b747c19c5ba5a54d830ad2321264b8b71769d82ed370a98572ecd748c13e5d84f92313228a4b8bf35d2f44cb3)))
(br 164
(br 89
(k 7 15 0x55cbf0b95051948c95464a595628a54850986246264c51a60e328a91a8615a55451aa61464649e945152314cf47c1a62d65351918a15aaa8569191529c849a868fa7609d88b48cbf0b595654c2ad3b0918f64ec9538c47c4a98623e678559d627d3711f1231aa5156b176978978a2a761d22a24994313e28c97a460d62fcc313b04786365438d5548c2ec6385da762f49792625e4f8ca9864a8a593b33c2342553b132152678c33150f)
(k 9 16 0xa712621cc51512ea5347f0bf59451c1fc831a6659470933ac1e4a32a61426198a08f4e41e4832544dc61861aa62acd715a8f847847c7f3ac4bcd3514041aa62fcd312759c59d192868fa2a15334c276a992d0a12ca618f12544ed4507f3ac1e2a19271a69189e8b2945544788b6a2262a1e1721724c87d1311e45846d12f15748c28647a3ea29750611532c2b29951b21e45852d08faa62ac2048f5d42ea969e24a820c6b89f5d4684b927a6543c81e5752b45509e8a312a264448e614e5c8698a323c3c4584a11122224c9161e41e4bb31417e8c84c44c4a351c17e98a8649d674550b13715624c9689192d282282558f12fc508968ab13b08748c968e32869789da6e4b4718ada4687a8a49c0d748c9ea8a10f5152f24eb288a2762544dc71a4649d550ab0478bf51438ccf0c15544547c34c51d2307892617a919d628e0d625ca39e20f65ca1611e67848d0f0cf47c939c61824dc7193214224642cf127cc50968969e25051926e49c1ec21cf11c62e4558a08792042b47888133d1f0871c648c9b9826a95228602a54338c950953157509914338c498ab2fc22a5f92f464518e90930ad30c4ec498cf09d94628a45a462ac286568ab30c8d0e31561d66a95210625c3ac9909929c19e418d72765185e9966286051d27251c1aa78a4633c558519864bc5d42b48f5051947c48c518439231ec48c8b0ad30c4d89199627c558bb49c5140a72ec554ec5549d92a1d24bca289392a9185d98a27a4e44989f13d30c968cf28a48ce343c50c4a8a3058cbf5fd2722243c4c52d1474740bb255271273141b51d28a9e88794310f35d2f16b25e2aea1a4608124643d430f1078a5aa1a8e5049e86286319635c3c8b79769786a8c525e9da322c627648d1d0bd23a2e40f67195228cbf13b25c0e630cd513a10e3c49512f514ad12319615a6189308722c25d3d35c50c12aac96749c30488a7a4b4a2a1e2ad1f42cc7))
(br 169
(br 99
(k 8 19 0x2be43c4bc2da5156d2cc5b85bb128d89d98635c4ec9691b50d0f4f427a969c62ce51ceb24e21e25a024c91474a74ed3d15725a8891523649d0b11b02f42f49498a4993b09133c5b4ab0b32dc2dd4346c968e34f493a9e12609f17a5d8c30be22ce948c2765d8879c63a44ed2f0e349c75a6e09b1ae24cad86186296625e36457c9326d67286126126a18c515a2f4e916d2869ea3625e57c9193d3ac27aaf92742d3105189527a598930e925e46c2cc933144a4ab0558be5485996e49c2da4dca293d2349398602cc571d22dcc322c28e9e8e946d4314312730d3b14115a12d2245b447955504989465644b4c58534b1a1e298a095650d3d42c5648893113d1452a42a4ad17416e15c4ba7616e2a44748794a14a488f615a458488939166192a0858f68788592719e4588592e24e58d3b0b720ca338d1f)
(br 94
(k 9 17 0x11b1450d734cb698953d1b0514a91d68da8e2dd1b1d655c30c3d8879a66b83f8bb29d2f02ed2f43c4bceb252a1832250d1b29e8788f2529d8699111d63052d4f49384589f2369186250f13d4ec9192729e8589784a8c528a57ca58e914f2b614eb389705098a29c5b9ae97a3614f29c2dcaf94712e195670e935c568a2a9625a9ea1615a1565388f2862ca85a4e9885b46298525227a96a1e455370c509334c518cf1561869392305712e85853c5ac154a54f50b25234c444790f11561cc949465b88d8ab0ca14346c69869a6e9e8a7a4614f51c53d2712e8588789122442c619311265691e08e25c85828cc51522ac25d0b23c9b83996e2984a52328a4f4498968a592d4f4a28a293d23c5149694a8594e1164c420c28645986b587b10b09ea16b59261166994505ba8a948949566b85389716e12e518d72cd1f03f9660973145484f8fe9b88f857cad4c49e9060bb13e9b91e0498c33149706292e5990b55c28c4784f8ca225270910c313125e48823c8927c28cc955c23d371712cc2cc4797617619487a4e12e29e5d90f20c5703d850976a791f2622521925d51f2be28a5d90f4f450527042c731d6508a78b0875a9e398fa2165c8950eb4dc530eb106448418730530e65d8eb2b41cc20c9ba9e43c1d44189510f53d3d0ad27cb32dc2ca328264c50971114bd754f45685687d1320da314a1055205450815841326296122427c50424c88ada5449796107f2369eaea12627c50a5a3a8534ad05511b5d49ba7a34a1546513d15e27cb088f4b44b424d412249535d13)
(k 8 15 0x968548d521e9488faea152628629761a62a4a50c312e27c5b859d3113b43c4ecb9a5e13d2dd3905ba9ea1a361ae9188e8558a148c6c92f2763ad370991fca553cb70ab1cc918d911b35c1c45b899122628498ab23c5b435d4315a2dcc347c9509e8284eb2dd0f0cf1311221eca712e35c38c43d4f2dd1f28c31428a9785ba5a6985093b126a184e450d3b1565385592e8d8a79434c443c98a467484f96116d2a22ae364411524b419e20b0a2da25262a9e1529ea6e0ca4c49b93b27a30c9715713e2ec3d89319e4d83d88b04dc411d4b387588304ba528d93b53d5514f27c27c9b11f0508e69e89ea8a4b44da1e5b84b83f89755c578d923e56807150c93093234bb15108b2b49e986246548a68ad1575149e92d0ad47cb735d13)))
(k 9 18 0x4444b4cf09ea22a3a1e5ac499c632c97809b4bcc312f5ac5155f1652724b471a8e878cb50c9d8a3929116126126629692ea23ac29312826281ac8714633d2714d46424c5188c92e1ec2382247b4dcb738d3b0934bc4ec4dd271d65ccc309c9c62cc4993b1862dc93ad628224c6192709308330d1956c10e0f649a7665a3e27a27a8f8a19194e412a11c4386313749ce30952cca1a7613620d5f0bb13d29a53c2396632d2f13b1925548e8598970bd29a5152f5cc418a294d43c4655f0bb0662cd4324c1c61c688a9e2caa189e9b2222598888b34dc12e719374ec534a289ba8e12a59a3e16520cbd2dc4f423ea69264bc94830497a3e51c948d260450c9395f1269d84bc9b23e4dc8c93d0a5224d909516e10693a221222624a8a52f4c346c28a5a4a6a5a46ca091512d15f32c2f43052d43c88957096a22a3896a860bf49c4b9874ec43c6591130e8d85389d92660458d1118755c24ccb4753d09794612e499270b492728d5f0a394658cbf12728e4ecc314738c51c5155f29a5c5434c406b30c5b0931124b861a1e18721e448ad26227643d3d28c4ec49849a5e21cbf0b4a765645054d13d55c5c4a0a8a27a276b494151c10ecd8bf07b43d2d0bf4c4e347c5345853b12f5045f4b694d2ca9885954704489f081595611613c4b493150c51d5905b55c3c44a9315352d1650931593c4951575053d4650b))))))))
(br 133
(br 144
(br 107
(br 84
(k 8 17 0xc705baea24c2924d8174a724cc709514a1685d4c71762b84991e9e85d8930a5204312528a7b026a84991ea68a2817587112a98930c527c4f48f0630c92040c6a9913126bd80ba62902448478ae1062042b93eba84188e93d28a2e9aa4594e2f4348a513e1f42464990e126318a18a292644c5f933246478639131ac4184784f48f174919612ec0c64d88308f11924c5d2466a8648d513e45a5a2a614a4489327a4ac4cca995714a2a63e9411534ac5dca09069689ea46558448a994114e9688788350c5354f0b0a7a2852314f0b09232ed431450d6112458359562cea7853c83246c7a7a246302a7a325e8a98176a790622c4da8629e6051936417618ca7a860a6558558d69d8302a990610629c63a868fa3612523c1a44d48154c4f4a509347423c52b161022d57d089a9645d4504f4bb2544794507d28a928810812942f46b0892d4ab0a10d24642d45292514f514bd2760a554d1f46cd3)
(br 116
(k 8 15 0x528711120e25a8d30a709321429c890a71764a84295313e2f42ec952b45142549297a5082a85daa634cb51cc12630c5f89b13eba8a115a17a3c83c97613e2a6538568bd085294bb08528a26a569862fc8b204294508bd13312554c4cca9a9a4ec9e8f2142b087785097a3254511314549c2f51717e458388618b512a17a568aa13e2d4791170bd49c9d8bf22d750ad0ad254528b534c8f0a50ad14a13b2149e97a14aa88aa3e88915a3245088513b2563186191e10a5291608b604604ad12a28473022c8512a11630aa25d85d9a60ef12aba84783894aa889f22e5a95608311e2142ec8b2944d89708529c508459470ef12a22cbb2ac2ac6199611212e568a113629cc90ab1de5a8a2845ade1f4282a7a4a4f429c43c9197654c45a861332ad172f51b)
(br 108
(k 9 16 0x25426c9f31c6313e254ab21431cbd16209e104a508514a4082548517a4785f82949b31c2b87322615a478fe0ab13ea48a691e2a6a296a0ad0e22a856a8a44c324ca8bd16a16a8886194a4b8a2889aa617a0aa514811de54c8f1fc2942f4558ad23c8507113528a2d426ca5204478508b53bc428952ed5113b0ba8e65b55309291ea885d8778a997a47a9a23a14a4654d0be9235d5492044942ea2b4a50932325e891976a68c2975524c71e4102b08ab0a52da142ca89526aa9889941286a29111532822c254d4514547c51498a8e1135bc5bc87aa695856a6acc8514ad13e15731c5b94a2844c49292b2ac4c42fd132568e8528a293131c51454c2598e21cad0a530c2f4c195628a5fabec38558af8afada262b08832942929db0a14a8e844cad161295250ad4d5ab12b14518e24c0f24f88988f32449aa6568bf16e256256604ad1812f4479560a195a4ac4d98e23c5594a0a5504955d48b09f0a116a27c2d53114a4782f47358422c2d45f91e17a398508ef17a5da8a08b2565288f15f1cc22c4c4952ecab06191626c478b79452ec2f49f0a52acc74b415656822c8f94f2acbd0ad2d42ec558ad0a7a8648c870ad5844588f11f2a653c8929423cb10ef1021de448b116a4d820cab09b2044595328452c1854323e54c5354f2551b)
(k 9 18 0x3c91109b6549a89693103aa624289e8b2226a2ae20f23685b89895129a5b45683a9763c84a9962f422440844a36262478d52d58906a8f246c54cbc96a3483c8a98891cc47846c4f52509b54c7962488811e4f4792f45b84a85e89522a478479165d8a793d1241a61e47512a27a9a9151cc690793545589a91510a40ad21561a65e83996a10212a2149695624c12aa98d25d845845902444165510458da2b46a9151a4214368368d29691e15a62409516a399252f5532220d22a6989023547952457cba81253d1b43c83ca5a08112546c4f8a529e26d312225348e92d2ea295531aa3cad225a11e2245d48154c1a6b484954f1fc2249716a8d8989aa348494792ea4b41cc928369252045d49508111e2ecb554c2d427abaaa62ea92afa18124a1f4d31762d4ab0d31124b5450778f2254d552426c9e8b51de2624947791b0da2923bcd513e3c8368968924a88d86d11f1dea292d0ad4f4895e41962ec4bade2d43685385e92e26c77a3608123c24c970932ecab08f27d192c40734d44094507518a4485592a226509161166a822c3194e2c425c479568d86a88f1163f84a8970fe8a811e15a224498c6559161fc0fa2b44488f2ac5f92e1964d85596e09723cb111b116508c213e32e56892956134254cb8b74b413e5b85148902aa324ac9eaea558ad60415a4fa2628427c2acbd23c44c4a84797aa8811cad1132dc4d88f14212a2fc498971363182e8ab27c8b022c50b025588f0951125e89886b2b51b21417a22424cc512aa988502591e5684f8988ad23c4915315c2f412b2f4a708526c2f497126a98e624a2b429c588b895a9e95146c2ea5392510a06923aba9252b4c709b0ef2c4d51e4c9))))
(br 97
(br 99
(k 8 16 0xa48a31752b4558778a191e38d3b1451128f84da5a15a2dc2b4890448d623c8f94648c25a23d5f27c26cab21413e4c49696a12b21e5a8d243cb52762f4468932248f84d92e0472247d0890d6116778429365584f91e11a28a3496d23a4c447d3d09e99223aa4a86569820f223d1104792b2b438c2052b2f45284aca526cf110f0d646416e3582ac6b28c5284a8e20472f44b8c114a3ea5623247852844ab614d294af8ab4ac17c8d0ab14a4a8958ab26227cc126cd9)
(br 91
(k 7 14 0x831aa162294569e21e23a84b4aba2650c9593e28226d1b0428968ea509c609f1d48891f0792846d09b21c1133c4bf4ed3b14226cab91f08516a1e4e32321c6b091111f46c38c891623a4950648ea3044391d0a10608e62154d51410a1e44394232426cc138c38c304d54ecef)
(br 67
(k 8 14 0x2d48e81a48b43c3a84a9432ec2844a8b26087923a5144a8890793a412a9d8cb18c3495a12a3046d0588a31763e8588b51a45684d4a327e2ec5252b2d2b689291f0a14ac524f11aa9386c8e92f25b4305610e952436474a868e82ed672b644c95a8a408b38cb11b28a8f8e3286106958514bf0a138c41a1e2925b48c84a9d2127525452b42542b48f2ecbd0b1059284a28399060892847513b04491a6095a30e2852b23a15a5144ed4723a749de1460e6b08879362b48c92b056ac26048e94520459c4accb1de23c8c95638c2268c889ac226c7194911919d5652b3c49f)
(k 9 18 0x11515629a354718f1156ac93d11f27ab495b0bf09f38c8f9d612d0f222c6991e1026085085a982718609aa142116408479a67882fc8fb5622c968c12d255a621154949892b16118425a44a7aa28558958be16a454b495b0bd22c6991e1ac23cbb16f21e23ca34ec22c4753d0ef14c142458a313f081284c923a44855817ca512a3fa56142324e30959563c43c4478ab58422495a8a0f22d4e327c224112418ef1962fc20ce92943645592a0a51fcb508914a0e9294bf0c1192718558a50ab5153d23c23c4ac8b1c623e50c778b5a5638d3108f27aa285844491eac9420ab3bccb88f0bd38c5a48927c1234ad4308f32c4f88b2b647ca351c570b399609face5589f84d91659cf14ac25678a2647c2b4e30ad0ad26271864a3e28a32c559361d69e8276a2a3e8791e0509c623e648ad23c898479364acd50649562d42f4568ab3c44ac71a7623e156a49aa17a1169da8a292354458ba9e2af97e938528419b21c6508b10959b23044acb1095a9a4eca122c57c254958e32c425422d1f2ac18ca33244453f14227e5588991618ca292b0b1234c929a0c6258959061362565f89599638c18d131494c51d0c91424ac752043c41f4ab22638c9f13d1772fc2ad1f2261e228ab78811569597a25611e0c671aa22f46089f0e30a2ab29593b22c22d1b43c97))))
(br 117
(br 100
(k 8 15 0x1560f6246494ab2fc4191f05e9567181e5530e31e4bf18c5591f0ab22c8d92e11f22c8d91e0e32ac1025197e17e2ac8f92e29e5d8ae1470bd4c4e302b86338d4322623c9f04794644c8f857c8f0ad25428a478e32a438ca32fc57c6c93611e44c9f071afe0c14954f27a11e8f827cc126c23d752ad27017a4190f12e718718e61c6478304a10931c6a49364f852496842a324f4e32ac4951f45c0e64d93b1561363585089d8ab254e313e18715652ce309f50cbd0718bd13c2ac5e89b54c9f88b2fcb714906318325a4da8648c1122f4ad136063224ab2465f89f9170ad09f224bd16e292548930731129d84489511e969c647cc7)
(k 9 17 0x26650ca7a4a4c4c114f364514b10c72dc2e2718a48d94c42a5132f55324a27c9992313117ea79490d911227d430558c727c9b12528613e50892952718608bd14a2853d1330a70a710e26cc1142718224bd13ea185398a0ab38c38cbd1254cc3c5432fc830564ab0a31525f9c629ca18a198e8fa8e23252447ca911f145112558a08a2a624f9821161162ad1f182588b69421165b8d514907323213ea490a1523491f31c08b2acbf1522dc4f9b227a0a71a4a28baa9228a605251ac44ca117128a5fc1e547092b02a4a862968f850cd95b4284a50a38b712e5c4a4a8a2548a9354c4bd2b408750ca49c61066087887b11654879089524bd09e9252f4514e31265084f58910e444524ad2c46a85883e8b5a8a4d4bd2760bd4f4459261c648ca190e608152524e32f48c93e5383c8204a9142458a495a0fa2f48a8a52c41e5510a9354a3056d3d0a30e6a191929c29c6b2dc2044792d0a1962a88478813044d44f5532c25144785e8b1112719162869197e878498a313b06b224645310895249197e13b2c4548a4a5a365430a19492fc638315491694b452543276609c617e10e5b89f0b759c364970c545d134741e441827cb711e20c16e4d8f24fc0533055314648c5a53f2a253a9e09b13e31d2d12d48c2ce87aa20e69f84f8af90e43c8f17706090eb394720d430810c12ac5289396229c27e938a72a4a188718e5f8938b70a145c4f91106c9065e8af84fa7e2dd2d44cbb))
(br 82
(k 9 18 0x1a416e2ec6913eb494510a2d4256628bb09f2d455ab214720c778418419de5585597e25a4d8584d311f25a43c8313e26c8f04792d13d47c4da8a0be9da3654846c792264f5110ad03e85e15625647cd32fc4785f92b0bf2f28f90613e4d95217613f17ea789b2a498ad215a2c93b25a5f8a713e2b42fcbb18e32c5a8791a41e51120411e5f88786989a8f863aae638ab13620c256a289a44c8e85f85f88f134814b425a2aca313622c4190a11b43c930bf0b71564189f2f43bc4f88116a5084295a4485495909d8a73544ecbf2228e8564968e2224624b4a7a0a93152543c5689f0790812a44449b14246cbb07932cb104398e25653c4fab223abc96909b28625c9d8c513b25a8988f2a40895b52b14543c4ad2d1452b51f16d2b24b5313c44b453c93a562564c4bd0a797a5b88e93b0a34ac4ec22c4f94f57c5585b9065d8959614c4ef14711643c5e8ab47c2dc9892706454d2b2156b692d4c493975143514286a2927494c726c0be24e1e2b391720c21d5f2465da2614721e1ccc713e44c8f05d8832048e8ad08f27c8d89592716125651d310850e629a3c95a2628e98e659b221e51c9d8ba88f0bb44c9e93123ab089893d15a2dc5d8b55f423c6511d10f23c7309588124a08f43d3b24e0972b495a265e85b8b534c2f45498a21e2048e97ea988e8659b213f1968e8a797642840a621065a95605e94e21cbb029cbb50c2ec9e9969da3617e2f42ae3491610a1a49f14709f97622c850bb365530bd1b24082dd5308122c8d95213f2042a48b0a934d270c492b11b43c5697a22d3d514e9)
(br 77
(k 9 16 0x17e2922ae718a2a9e9e9111b20c74f4cb05690f19220d3d13e54d5b040a8a194478d518e0d92b6a294f15b51d5314f0a9224e30b4a9e29e5596718e998638e328a65a4a29a2045f4ba83257531d5f195354789450b38c655a560f21e4638c51424f8b11560730ab27c22a60a2e42992a482c428a4f893abe2beb494b305491a446c2ec2964091729a60951524304c724c14e4acc93223228b8b50a994331c31cc916e1924cd1727c32450c27d531c62acc151d2d0e31e224a24a5394520438d2712e1824cc8d8409c68b83a52522a2d4ab0ab2364a86098e658a284fa4e22c4b8324c131c4984f8f118e5b81d49f18e254ab365310658a18ab504e924e21e9681564b48532456464857c79156a498212d0c125aa1abe53c525171a445ccb065917314e90c736531098a8e2ae999de0732220752bea19171de4994f55c0d6314c108722c305511d2a483488919265a7a0e95042a655911196be8a88ab4b43a8a183a4b0aaec3855a662ae50c88ade282a7ae22ea6acbe9530d91d459d510d94c45243a898aa2d18608749595d5430a9aa218e21d674b450c4f9310e63548b57d2b47453c256c38ad1962ec8713e10e2ec3046593e0b08d564c27d4b2564395357d6715f12b4445149f49c21c21c21d5f0a594521cc508732c6486ad7116c9f0e361c4baae09555c3bca9a9e2ae08e3991614f5349f1111b29396e2ea2c2a18c08d492755d4514d28a2853111d14224c65a7a15956c54d612d24c4998658ab976a682dcc94f52d45d13)
(br 137
(k 9 16 0x13e11649cbd0cb2c44985497e11a51827c6497a4b85083a93e24e5e82b8f624cb39761921c62323c4648e32f42f4d316232c9f16109f464bb0a92fd1705e94212e6485e9524741b4324a93045144f8ca0d31920d6548c138d610c11426a96e0408bd38ca90a914278848ce31a6588a28f1142314cb16a08923cc10f114d25a54ac233645d6f25a3c49fabeab8419aa8c823cb1146254650a94f44fc23cd91025f9760c127c5a8719423a827e1e4830be5d8478f11765f85f88b38c17a4593e16d2f4a304f9e24fc409450f265855ca9354ad0bf3bc458ad3042a4bd159314588698bf14632c5d8ac916788588ca167146448a10fa314a290225a6a8b689fab21e2b08b115738c6aa3215a2c2409d2958a28589aa1aa888608d555c2fcd908132c2b45a85497612a5b83e9432fcf10b1112304e347487020c872f42a65e92e1822f41163bc5146b1c64b8870e348d5727c27c569a615a4ac648970872f4cb05088b13e16c5715f15a4785188e5d86486595a15a2d457cbd12e2fe6993e04a89f57c5091e20c568d32ed170ad0bd2841c6ab89317a2ae5153b2a617aa791723e4b8ab8be1a6256458a3176238698458ab9de2b49761c27c2844fa2e4ac27cef11625a27c2148b1122b65a88d15a4444ba7e47c832dc73)
(k 9 16 0x1561d24ac3c88b28c2b451a7a15b0a74ad3b1450812563c4a712b1e25f82852b3554909f1d24951104ad495147899669822c3c9468f83045491e152268b68c617d2b4790c114945c8308b17a27a47cbf1460f263a1e1560f2b69510b6aaeac86757d56cb3a567185d5491493a52305494e1942a4890a194ea7827660949204558a92fc0bf5245148912c3989f9560932244b8ab4ec2ac6a94553cef0538cb16e28c4fa867182fd950a49926a82764d48a8c6538a4956608204c132c3046498a36436460834893354b14c43044588d2ac6a94e0a79825592e31429c9512d2dc5185593e14918c524ab1b22dcb10ab24e5481926094e1564b8a30ab2a42be539621b22a4558559d25ba7695859ca194e093204bf05198a11b1aa548d915a2d543045a92126a197e146639de0ab13e6099629216231416224d492b260a86718558a49aa1c63c850c9f0409231f4628e3286a498228678831c951aa2d44b4c5095214a9060956314254a93a52b0ef25634c2c454a862d27191103598e0d65482c9aa31444438cc52c42ace95241aaa18a318eab83489532d3d21d1d)))))))
(br 136
(br 119
(k 9 16 0xa5474ab10644c5c96a2b24584a863956294c30c12740b530d2b29e48c30c5aa3aa88aa91f09947430c748994ac2d49184ca3a55d51604545690950872ac22cbf11e20c2fc9312b246a68aa91d16a5d9b209b2261f42f4638d72945551d2642e2989820d21364746b93222638ca15a427c5a8608da0da664990c10992d430ca15c55905a94e1464383c98e30452d571991644e86a8b098a2d46b495aaa28ec284ac875042645aa7a3681d4a313e5e97212b4ec295310b94744648704a8c74c49b0b70b759caba2612a4bc899ae6ca5a25e1822ec488b509e9062ed2d4c424c31cab1c616a18e48aaa2ed3b0b525a29e6ca3a2a216a4c4ab0a99569682994f4ec9789d95125c2d52335d1b08c94f0e94aca3811ed28c1172488d50bd55448c8e8a4972354b54f430d25544b482dc5d8934ecd90a12761594f4614a98bf4ecb90b8a7a2e49d9ae28e8ea5a878749490254c32be08730d3f5652b0af9492a22b29fa5650451d2d4741c697838d2f5544bd232920b2a0925055a469fa9e28225e24d4f1474ac9681d25d5634ac91a926b82ec354a30632a6588638bf24d5f05193e1d249ae21464bc5f86b9265e85e97138c51cc312b0b4a8e748ce97d53c3a51b0b11d29f84d8c32fcab4c515)
(br 99
(k 9 19 0x4c44389894a2e452c9d8a3474a39272fc2fd0f1220ac94d4fc8796a3651909111d172788789829e84f49885f90e24675a7e1b261ae20b92fc58cc5a7a14d5347c26243d5328e4d850452d3d3c49285c93d4b498887a922628a9c609127a52496a620ac92a1829e848c872fd3f4745252732c0ab4f447cb51253655322a6b85c89d83ca3a2e53d14624a21e16a8ea6610f2e4a309924cbf03053d4742fd2732c5a4968d905a8d65c9ae27a22a5fa9222a1365c84d8b09966c93d04d97224cbf0bf2a658c6193d305310789362644889d0999ae5a8998a31ae2e52d1334fc30c4d89f1464784c88e9e253a321862fcc1865ac654c2446189d1b22e48c8bf1ac21e789468f84754b2364bc9388fa8246418a8ca5a0914f5551275244b53122a71ace1270c330418230d3f0a748d630c127eab84c8c12321725655f4cd7516333228c2825546d1631464385e97e5c85c9820ea21c4ca7a0398b25c8ab2e2265594b426628c91851922a38488b94ec30d3f04693a304baa920cb164994542648c949022c8738c5386b1361c65f84c9465c8998e314613e5ca4e2aa21e359867889385c53126c2742446192a35859c6b2b25c89fa5e0ab2f44bc9994a2e4d70bb09514a559961ae2e4bf3652b)
(br 94
(k 8 16 0x988929ae2ae49ca7a2629e2fd1f36435c48a7a27a22628e27ca34b427c9117e54413e6252d262554790bf2262266b91f2626c84c4a30f20f25fa2a5c88f93117e14f4c44c45fa3e3c87589138d690d928254446d310d74f4899d21821c63c4c31253ac9885f9314540f2b19752a25c82e4bf35c4c4b55243648a8244969720b5554d944c2e498a9e2c24c4e929225a29a898a69728c85a8f11630bf5557547c2e45d889922196294968b923e2fcc311f3ac98a7a9f88792d06b8c33646088c9222628a90222a2fc4189895128c55c8784f94696824e989460754c49f096946529b25c86b9272a26c915254438544d922a29cb102b9461ac439721b25f93d1755243649f9d25582323688c8f296885132172a485c922292609c608309744c44cbf36410e38ca30a322c38c4193e0d6454ab16f1131f49707d14a264bf14f29cb90b916d2ea93a92226534b689117229d193c52b)
(k 9 19 0x53a32232a7829c4cccb53c32d194c4254534c50629193c42e4c16140ca55d2d24649caa93123c23c41a9e1722dd61032ace65a262b223aab93b2262441232742dd751569f8d70b958cab9533644ec16e8991d05ba26bd889a7655d3f09ea1e07d4fc358a1204c313f524244d754413ab28504a4aea0ab5d55f21e60a4e18a15721e398878b218a43c310a748cb90369728c8cc84caca5c5590b893a204558b91ae6ca5a05d12351c6716715951ca491f27e4386c889a7e4b8564c343c132c884c8ab17e146a4af69385c92729cf111930a5241b449d4913218236496abe30aa6972059d2d21c978a32e46c88a9d21d2a49022a644c475615c43a459cc316749c524d72ac44cf117224e4093629c51c408d920c5d841996106b88b89862b227e8992734c304a89150833c5490e925a1ac3a5671272c4ab5fc106628e909744c4d82757d1b23155f0834fc57d152e45d54102cace2ce508afa8e2ce9385352727e629e224e266b3a1e115284165671d255ab222a26c14c89942186358878b51366289394e3383c8d90b91642d4428b1132628619132852d1131134b4d76642742c4ab102115664409721722acc105913a6c9494c422a618519574b45250f38c9f0aa93a2aa748464c30c33a45d8d71aa4884884e9d235c6a8b717e2643a4a989f9565aaea1420bf2ac993121628ca5a14a1960ce5893a0cb29415cc312d35c939560830e65d8b5156a99b21560912accb16e162274509862fc30c164749562fd5913136436499454364474274871592948997e10e5a85246c8fa0d92655511d47c5099611944c52527314f12552b))))
(br 140
(br 120
(k 9 15 0x27626247c8b22a55cba887ac6a59431d627a5349b17227c2ca8ea8e30d2d07597e2864da661361522b4eb0b522a314459722760552043485f8fa6197aa489d9492661d696826cad30c26659c9691330ca797a2264f84ec7584da5a6389122654ae217e53c718a795747c6581f4a916a2c4488d892d255430c711624638c9f03aa7643c4f97a5c82785d8c6176548a195b22c5c4c713e7584a89f0912f425eb1a369884b96703f97a24c4b9c632c28e51a86172639869a85b8b116a0bb2fceb196364988910bf12d29c21d1f0aba9a11296843a7a8989a8c51f411e5d86294e2fc2b45d96e758b92a41c66185fcc355c6c85a487135096489964f85685b54b12a2e49e9220cb2865a84190e10e5f86592e6194f13d12e55cbf8b944cbd08b17612a0ab1ac21c9347c5642b53d32c21c499332862e4bf0b538d1d11f0e3474558bb15a16ea184a94e1325f9d61d613e2044bc9e97a2b4910b52e5310e330cc74fc28e96896aae53c12221d592ce9f832c955445645484393e15927cc717a5c84d89f0a32445c828c9114e26a5f85ca5e5ea621612ae12aa8a3a1521c6638518a918e5f9729d84392d13b59c545470589224bc5f8439465e8ab8a4a5e196ac8a30874b49f06b12f0e321d672b22924d98e6184ec1f55721c9885e9863162ae4b93e25a62817a4394622c5d8a893630c53421d2d2ae4face89a560c710614327e9a89da665f8ac91f2c296896a561627189b47427cb094d27e50c2a44b57f5645656944c2b250ca6a262864da621c644c6289f9767585a8a90558992fc4fd1f10f38c2dc4c9069a82ad352f40e32263493e2c4c52e517)
(br 138
(k 8 15 0x30cab0cb27410e65a36192718658588c228cb08e30c32ad2b12b2863ac5bd675240cb5f49d04e8cb4d56f1352ac264e30d70994b43653f2e42c25c875ade38d490ab13a262718a19312e432cab94f44c65430cb935d2b27cd712634c518e31224ec38d132620a70a8946a39722442ac2c4b90f20b123cbf25e6b8a794344c631490b1058a869a92d2e49f030ca32ac524558b39135840f2a894905558410eb2a5a51972276524e34ac1565c85c98330c38c4785c92e89a7e5e82626b8a32f42ac518ad4ec06b97ec0902244a0826cbf4c49f898a5e26228c4892a648a48a4a764c84ec6b09917a5f8a4ab217a988365751311312052d28cb931c30c8986a96714124cd726214f1614c4b90b916121c5ba2611e2ac5c92f35c44c992f4264850a7a6a44c35d411670ab35c4787d2e416e8d8ab18e2e53117512b2464cc9f972a49b21132b25c9511472b2988a496122444c994b4ef)
(br 108
(k 9 16 0x5a8b1474ab13a0ab5353113111d204c71721721062be9d902274548af92ab0844d1711755c2e496a6a75824a7792b12a256a69614b55114d0cc961226b684aaa2ca889b0a1722151d1954b421c5f8eb2261566186191e0871864298e2a25c9615d44c46042ac5c97f2e2baac21723ac1565caea17689ade1725a42e5754742e4a193118663a6a9f84787593a17e2dc2ed6111e6b84e9860c326a525630c34ecc714b4741069a88f92b30c29e9a95150c544b52e50f12511758c9d6649284eaca1960a65faeabf89fb2a11e518429255a423c98a5ab784f823c932ec10a5485f93a2625199228e27cc30a32f45bac21362a230d2b29e1869d8eb1490bd204584585174d46552b0b126a4f9ae16112a959174c4ab0b50ef07550d351564fc2ad2b04e9434d5170b52a4584bd12b135204a484b88f2f5252e42866188e935244474b909b1260ce4285da5e52c2fc9d1491e4969ae2864a85187786bafe358cb4ec25ab3a6263a661722a45846b84cc49ace4886b93f5c4a08b29712969898e18612a2ed4316e31c2ea4889d35c254cb4d421c24447923266296459ae24c20c9792d2664c49b3bd1b)
(br 150
(k 9 18 0x18431c4d83e97e314810872c26aa3a1aa17ab0827c690438d2628bd0bd1f48144c47428e52d8132a1612ac9aa3a389ae09d1f41d6b0ab20e23551d0584d50a71526286396a32d1d2042745a85e9aa2d4584c52261cc3ea3a408409134ec50c8789f3ac4d46a8b50d551cd70b097e314658c2c093216a0fa5e85a9aaa89310b486189293e15217e8b9aac082d932332a690212514e4089f1325e82621029d94b6049aaca4f4ac8e20c52a410f3bc8b8ab0c52a46d2041b49f06d0ca154c708b13e31c990c50811b49897a0e24c49d5843bc5a8bd544b914316552c4a854ab218e2a4a306113a204b91650850ab1844e97e18e51852cd72a42a4274c3042a3a4d8b297511e5c8a58bf3ac810369351523088b90228d1327ac08102c08aa0c20936045e9023e8548855657106b4b92042f45590a0e65949d031255310990bf0853bc4a9491724e84f8ab1465eaa26488b8950ad8a6ab252c9ea2e0fa5b854aae8982ed1721e27ceb0bb1162a4408478e327c43ceb21c2566a9590eb38c8d8a68eb4c53b12b04396a5e9861760ab27cb50b52a44e9ae0e24d451c4088b844a56458b492a6a80f26a91613e5184a96a7182a4d52651d0368718c545c8b13e1164e827c8b4d428cbd2e4b1)
(k 8 14 0x9a93d0d31561229e95244c6188f9722ae6044f47109e98e0d65c92275824461a3e55ca493b09f95245ceb2c45bc7195718e0d25c818e9fa3a2e4a950435c30cab16e1ae9d88b91e0d74f44c935292564c70813544ecb94cc0b947d350b14fc2a54113b3bd1b0a489fa9e3489314311d06d4fcbaa925344ec35c4eb029a83688eaea5c9025640da6a8c513f2144d87d29a10a928bd5c446c9d98e4293f1a62e44fc4c98a16746c9f97a11b3153505d2549109a84ea4a354d70d72449f8628d527a7589a91f5644ed1306b94927e6aa3a58ad20952c2a38d732c6a8488a1996408b94cc9d88b1330d72ac5c97a0ba99632a4292a0c332c5a8b927c44c254912f53f04753f27c35cbd5241623c88108523a4c8b90b50b52f4254428b95d4929225240ce618910c92146a8d724c126ab9850d75245c94d0c94949d3bd51)))))
(br 138
(br 116
(k 8 14 0x13623a17e958b48851226b895972558989a61552c45ba564e847a920a89464c52b2ac30c4acb758450d1b05d8d316e95aa612b32c648bb1869f8918b495654d3525417e16e4da2e17e255530954fc25426d532c25145ca5636857d2314f49c9886191328a4757105d94913132c9d14710ea284d8a10618d235c87063364b94ac4ac274cb1724c84d89915f2e489aa60a4a3a2e4474d7149172a28a98b91ae98861a7e959560b09722645594224c5a4b09969a82564e8ab4c4b0898a3a13126d530cb49c1424d9728b93e1490da618950bb18640816aaf8bb0c11864da923482854914628e61b1e18618628e35d2304d9829891d5248509984d97e24661a92498284b90ab2ec11eaf89595661861a5e4d435c99926ab81ae31828a33926af88f0f62622d26b9561564f97616216a4d97e2dc2565593109591aa48558f610221c9b04085513eb187928cb9364ef)
(br 120
(k 8 16 0x13f17a2768b8b4a6a12a4fc364bd22e15538c568cb1369786c8bd05697a5c8812fd31054cbd4c42545ea7ea780bf204509d65642b4b913698a921762fc6c93109b09b2766585686596a8e8bb2624a84c4cb176488c31722aa8e89114224e3e9961b24d93116a23a5d8438a32e412e978872ea6193e12224e48c8714326c21c4d8bf2e44bc9697530c1325c9466385185f986172c486c92f4c420d710a10faa885f861aea2ea93a920a32a25c971264bd4ac0ae21d5513b54498848953056a6227eb08a9ae26c84b4a31225c836487172b386c8a284b9b2b084baa231298a565e84c8c497a3682fc95204594b38b384ba7e6584fccb49c1a64c96e2462e427e4b8ea2644fd5f55c4fc5149f9725e84b4bd2624fd5327d13)
(k 9 17 0xef05c9dea48ac92723a63827e5c49f55c4fccb276898a497a24a17a59c57d4331c9a93f02b4971465e8b887195312e5e8ab93f57c9f44c28c8b80f25e9461724089f17145d2512a182ac85c8d72c428630c604d72fcaa8a104aab235cb11430b135c204c08b1555754ad4932407927d7126a31c408bd0790bf2047788b92a0f25e96209b2fc4ec27c30cef1a4558af8492d28b82fd531172747906928a5e962a489d97115627e2ac5bca295357c9f1890ab27c8112d13ea489d1424b44cccb26c12a4dab2292568e309b2fc4ed2f45c5c4355694d41566b8508ab2442ac4792f25a518a28419c689828c8114523cbf2f4136b38ab15a4bc7182142549b1821b56517a5ecbf02752d26c489466399215f29215a26cb10b628c5593e03c9c64f8204b5156958a317e9684b44d847a92af85b12e146558bf3bc2043498e1024d53b028ce34bc38d1324a53c1555449694613e28c4ba26b0827c711e44acb10a712b12b20ca32fc0f2478a392728c5b8a70a327c0aa3c88313e1a4972b4bd2e5311591410c72044d84d9820fa588a152417231cbf54c2c4a085198e196ac93e1ae32ca1a2e2be5542c426c45cbf2042c49f0b9564564a15245246098e2b24a8564ab15931c2c5455c42b25192f0bd13630cbf5852b02b52558c18250cb927e46c9192553c30a2c5434740a188f2c49f95a304b90b151450ca787d2fc07d2ecb10b91e4969aea48a18439ae2ce28d4912ab085885c95623c26a524b91561724888f1364f85c98e255593bc12225d530bf17628c2e4b71367784b8519de49c6308f1022e53f12a17e2555944c2e45845fa2e22ea48254ab1729588b8bf2562c85f8558ad2542ad49146638172a493e2dc674931562be4a96116b23631c5f9615c4ef0ab2d231d350ef1492b423c23cad0fa2e5670a31aeb087786babe9786b8b920c1ae568b744c58496851aaa9586b84798631c1e4b92fcbd4c4d9)))
(br 142
(br 120
(k 9 18 0x3595647d6725a5387d0d355420c5a93d2fc47d4f2a427aaca8608fa7a27a5f84f57150c4195238c8b09f0bb0a922c6590e05f9b21a63593b14a2e4a92dc4b85d84f8d632d5744c52d3103ac55a3e24c29c8525a5484b4871d64ecab96e2d46592a15213d2a4518d317227e5fa3e2d2658348b538c12a8f9162c215222d5950c5653113e9a8a191f17127a50c8311f11f17e584a92869a9310bf44c4faa625a25a6589689692a132254cb23e17e34b1218623e6249922c27c27c8509532c2d51f08524e45ab20812c42049908b2b4d909690e25c4b4bf13e55c5651f0591754d4d92e42ac304850875c40bf59d412aa5645ca5a0875c4aca3e0c155d610b097e9d952958b28aa851591564a18852ae17e6ca561822d24b45a53f2fc2d25f9a616a2a4558b71592557147c2ec5c8968a92fd6113f06925531047d594fc2aa55cb4a7e585452561322a46c8b92b29686c8aaad29d84aa6225a4fa268b84993b02acbf16524d6709faf2a184297138c17e2aaba957286b3a769e82b4488c14f4cb05653f1a4a592d1723653114504f9822944a826d612642ac4d9529682c8c8a5a57d591590b0b125649914665828c9b0a31acd91314ed2b0930a50528f62d4bf12a132569c614c558498bf1165386087d0812b42649114e15a4a99606c95a4686c9560691126092608924c3e95208b2dcb91ac1325c85b8ab4b44387192d294a347cc7)
(br 116
(k 8 15 0x1611614cc26d2711f4fc4ccab14123e5c862a360ad1862ec504a518a7782765d94a4fc9e9532fcab0bb2c44989f96e1762fc538408fa26cc5045a3e5c9521521de40854cc55c447d3525632c91042a92584a08b10da2446589327d450ab13551428a5585ca4e4cd2b0b91560b95a4514ab2ea9d85590a26c49952042ad2408659562e48da2e6084d89a93f2e4172779451cc5145c8c109f4fc2652b2040ca2fd3f2564585ca2e083172408bf2a414f3bd3f28a2829593124a172a486b8cb136ab94b2ac2a409319cbb3bc618cb46cd9)
(k 9 16 0x17e8f8ac8b4a7a1568f8c4a8627a5689f59c4ec8faa618e9a896943096956ac844a3e4ed2b09698e2864fa920d62b4448830bf10e4289283590a4d84391b13631cc52a42c414e1aa588da184604a910a968494b151458c12a2a48129696ac212b21477aa206d4f41f5450c328a8f98d0a91594ad2d1832b259cbe9a125a28aa5a86256a8982236182638608608ad2146315f24432cafaa205f9de31d5f51429218c6b90212a18cc72a415a4289118218e18e758912a41ae54a929d84d89112a1964ed4512b4b44944b49da56358488eb47c2544d95212a214a29ae55a826485886086908998210e95a5a2d2a48b502a45ba7e6092d0a92ad1f504b904ec4ec8509f32c2c9225245caa21aa5392b0fa12a4f839946204c90b91e462827c9516e2ca559172145283496a1172564a845c8b354b14b459432c2fca731c5fc8b053afe9a94913e1492fc4f94f23ea5863a3616522e35ab090232a17e6aa920f2b8a5a17211695aa260a6214527c2566088a12d4ad35092936182b898e172244ef06b17227e639521322d4a2821d3f25655c2d50f6042e45a83e952a589a8992c4194ad0a296292824c2fcab1968b85585597e296514ad31c4949f305490d70b393e1162e4409625642e4a297e959130a984397e4085b8e61365582dcb146c0a31c44da9e312959432925c81cd4515646ca19492b4ef54417e41835a260bf14655828ca557ca90a92acb90d7155514549029588f845a56a989f92d52416a54a6a23e2fc4acd72861462fccb0a326c46c5fa4a638568959431ac1069586b28c31c8727c17eba84da5a23e558102baa5a5c96908915aab9511852f255492957514292554bf17631c528458ad17615aba9729f85ba3677a820b118eb889297214b5c4a495646c46d354c4d9)))
(br 146
(br 116
(k 8 14 0x2ce0d909d16e609deb785497229e14a2a2524bb16e2926193b3bd4526a1452624ecef0559ae2fcbd0ef0d72f45249b53d530a2aaa5452b08113a0bf2044c45492b274c109f0bb18227d692e44ac634a922e2f4d91351161825eaa213e182214bd13b1411a626cacaa6548548d30c2aa64f8baa5613661a92a2a4e153274a888f94917aa282a4c096219216e549171451625ead21de1de6c8bd544d70c10a2a922a26ca56302106b4a2e1165e972878504d71854ec2f42ac2854f5a4bd35c2f4a7136a982a65ea9e988b489893b13157cef59c6142944f5532f465aa228a0bd13a2a4d73bc6189b5c44f454a6a1b22249e97145d1b)
(br 108
(k 9 18 0x27d2b10f12b2c232c9f14b5d53513326a7784785295616211e3e97e1425c8912a410e938c314a07127454a6a19626c9131c2e411644c22cb109f5658510f2aa9a86b927226514814ac0d72fc7591354c24e51889a562564f84094a968958a9a26a28489754d4bd0bb2ec568a513e2dc5e85895616e4392f35c518bf2b230a1624084b97a5649aa2677aa213e46c93849c23d2d44c588a297e4d4bd0a28a9ac6969591852a62fd2726a6381069697525e44ca51272a25c95930224ea2a5609b15a6b82ec438a34b4a53bd4114304195a9a8a196154c2f456a2e1061065289d14277827d350ab3bd4f1450ab31c4789d22e3bcbf136988a789d15930c2ad450bf1869d84da6217630c5e8478a1106214ab09b4bc152558bd2fcd705049898e2a44093a1694c4285592144ac54b1a2564c4408bd1522844acb151428c4f92b545270a910210a304bd0a951448c8b22e7588b89390e13e9795917e13e31cc30bb1ae22c619622f50f09893a2045c84094213e13635c478b92c4b089596130c324589172fc7d0b11522fc3c97a08f31c3bc959560bb2565197a17a588ca2823ac939450c9564894b549)
(k 9 18 0x51c54d4516326a54ca484f8a3ab213e5c91f2a45e9451494ad270ef46c2ac958a49de18eac83497a0871a424e43a8a2924acb92a52d04e9d61423e8b10c32ea0bf2ea30ac228415245c9593a58848c61142cca8a0778bd18561085146508959622c254826d172e22e4794b41569992d0ab31c0fa19659c630bf23c5093610a5d47949c5e94f27613e0aaca896ab20d6a289e91e1522744597e7598211330454d450850671165484194527444c5888f0479365f9829383bcb146c27c12b27c4d90a205451462c45255914518e4e8214d72b25486397296a82648658a48b91220bd52422d452b22452b1490912f49f0a14d413a968a114935c5e84fa26564489de64aa2162524a888b85ea920bf59c8b863a9227c2aa458791622942ca48c8328c4f97a22e4e972968850162b39132a65c8cb51491077a9e26c5682c49b4b4a117d2e252417e31c4589f2742ac518bf2148b829cbf2c244cbd4b42141e4bd54414232d4514f4d4913242e2a4863af219217a5f5492ca8ba4e17aa581e56528a24ebe9022fe58d352e2b484d42ec4d962b4857cb10f2648b946c49c8d9592964eda504ecef17ab4a6622e51429e3c97a2d2a4b3213b3bd8d06497aa885e477b5a1172fc324c75242c422e8999213a63ae20f222e8988bac22c49f1612f52d30531)))
(br 150
(br 120
(k 9 16 0xc722e3645e8164c708b0e65e9352e44491645c4c4a32b21b44086c92a5245244fd592a49a88992716714947c6a4c48459b29f97a2929a8624aca8a4cc6c89897e2628f85fa928bac6418ac88f9b21173ac438998d927a1f4aca7e4184193630d710eb075a3e4f4988595891325c85f9b25e85249e95920ca19522b24c444a2e1d62e4528c312350c2fd3119663a8e054d613042e24498a2c2618328992f5130408c52628b93632c1525653f12355c638698a91568b8a338ca493e0bf11726d6728632c27c26c4095222e14a2a5613644f4bd44ca4976312564438a68638aa8a327c58d915641462949928a1366caa227e08728c38d575d4afa92938528d94c45fc2fca54ec11224e4face13e22e64483156ac855a7a11621c5e9621562c45e8870ea294bf2e40a128e459b221cab9490a517263845ab20da31c31d4910e29421c5f9024485c89aab20d65193e618ac8438548c49728b8c4a4e152aca8a22e2ce4da660652e42e45f93251828cbf1866c86c84389193e28ca8b125655744d2b)
(br 108
(k 9 15 0xd749d9128d91525452c45945256b2fc30ca2aea959792d2035cbf4ac4aa924ed6105589b1421f45fd2712ab387d1420a12549f0c131cc319d2c252a56ac85c82bec4975564312b3aa22c65649dac295aaa1271acb927617ea28950c58d6618d70b1146162ba9592952b12b56d410c318e54ca285f91708b4ac54962171514810514c34ac5c8a52842e47585e986608a28c9145172958a99ae3ac60d595051f0c708b1496544acc32822a24aca558c4ad3b1d62921ae5f89b2c22922fcb3a56a2a860a52f4112458388b12543bc5848b12b305511524e8ab91709b1461065b9de2545e8e612b2944ad452a64085645eabe45c24e329062fc8f02dcef038b125eaa22a4b90811522544e8a2ac215335c316b3a562eca504196e14a2a4d71765ca8289859c6098e0952e2b399d15544c54c558c717f2e2a6ab228a594c14ac2924581564aa5616a8b895aaace84a8c131c5e97e17111329445c57d5327e4aaca17aa289f8c72ce57d5558531)
(k 9 15 0xc7564186a4a563125642ed6951410644d2715922624e2d695a8a43952156156116958ea156418bb2e428a2c42ad594aca185a8b396125649d4517f2c626a959722c2aca264f95f44c9d8ce95647c5953d15213e2dc254c31d6d48958ac98e4d859d3d15947c4f52b13d4ec23e5ba26c085482a485604214c7181274d709f15235ca992b24e47d4505182a9561125889d1b42745589b1123a9722825842d26a8ac8b95d4285950fa9380d422cd52e54518e18c4fae24acac94524e1aa6542555911f51447d352ac3bc95abe6184bcef0bf4ac214a89711755853d181172a08b135c31c2f44aa3e45c2242acbd18e9e89f3ad493242d23c8b8ab20f26392b0bf17627c654795245e828ca29161594ac9f04fa920e327caf8bf1e44a86a85da9240a2e0956241c6a48f2304bd2c422c1ec3bcb715606a94645a562c46d0618a5664c712b0712c2368a31624f82acbf22645c27cb112b28c1c46098e29a294b28f20d2284b520429a4f8bf16235445c958bf57c55a921460f20f2aa8a529ac4827d552cab097a5c8b085189f05c9462848b4ac4f4514b485392a459de13e23c5f88b45c28c4acac94b27a4a8bf0fa63845dad12a2562ca5649514e6a92a5390227c254ef1244b57ca28ab4ac8bb1209b6057112b5249d0b897e44c2841c49b1131ccd5081594c105397e4f44f8a312a3128997a13631c29c950bd06393628c95162388408ea304628f214627c26c778779475c43bc9f0c759ca48f62ce525411414fc2dd170c71332dc5582fc55986519454ac1ae9e8e32962fc519132f48532531)))
(k 8 15 0xb52845688512ac489214438c518519861964ac518a74bc30cbf2044d84aca111f22e0ab2552b08fb326389f1355245956409f3046a9411656909f12f09f2042b4c713aa48bd0e42be535490bf2f42ecaca6a1452fd1704d51b18e5d85f85d94526c48a2e3046aa2e4ec4bcbd1175145154927a1229aac61a654c4f52729225449d3513e45d475a449c9f94928a958d212f0a58d61824fd2f2845193e14a9d91f1891136342fc6351322c2446d1131222c64596716352c9e84597e525451511162440e2458da5197a14b048a7e9784b88f2fc5197a524c72e4524514c714927c31c25e9593e9a89a84d9762b42b4c716a2fc9505302dd1744c8323e25e44d2b16753c2ce4a91e18644c5c85a8d21f4bf2f4d9))))))))
(br 120
(br 136
(br 139
(k 9 14 0x4b44c92b1b24e4256b6a3e2d29285589598a464b12cc1225e9c626e2aa958972769789585b9190c74ece321c38cbf2e42ac9985896638c9b0ac9662fc8f9231a626caf0bf08317e0489623584190e1065f8a52ad2b0489622745b8a10bd18e5c8b49392944e49b38d270254aca32554a48b12cc7185d84d8b33042c4b90116af93e3f89717620cbd06b06b254978b331d2b06aa328f9d61d6162598951851691b2b085d92a209551375245242a6699634dc7591b26c4dc9d9332fc1165fa3e0b51663145d92a1321725d54925a12a525392c42cc49cab2fc58d2f4ac2765f85aa9216d2042045da9a244172a48da1225996217697a326b84ed2124e4ccb293f0b09190bb3645845f9725c53f2969292909595952cb48b925e4ec9faaa2e6614ba93713f54c2e4aca762b24ac4ad7552c315710a5a325642fcd90992e5650a5aae5644c8eb5552d09914a0814a45b8992d2a988c9532562a65d97a0b5464908bd1725885c896a32b2850929665911292f4c096105a8b16543e96d4640b225c2ab3226c1fcbd2e4b88408c15a414294a4206b0ba1544197a30a2c82cae22664b9215649f53513)
(br 149
(br 97
(k 8 16 0x16d4a4a14646914d484939422c55927214a274d91724584ec6b8c6a4e4595908b3ad490a506c8fa4641f549172458a492116a3595518c1166c8915c42925c8bf08b2ac0d2a4843ab22e4a116414224e9285185096262867936458da0ac94b1ad0f10e28c43d2114d246535372aa52d2917221c9f8205514bd1316b05ca9a89a4e1062e4508948d632ceb27c08d54ceb15715725d1309715335cac93b19e878b191d2b214d1fc54d2944c6793b07f48d372cc4643056d1d649cc715116a1271f45094a2928a827d270e228428ca50972fd550970b927c27d391462945083886b116ac81f49f14229529314106899a629a2143e96d464bd)
(k 9 19 0xb1254d707f146598831162de38c5da6e1725384185e85e9a631c458965cc3aca31730bf2ae25d1305b12e43c43cc528c9388e8629272c4469c62de69a7616738c1c675851ace35d4713f44c878c61c61c69d8d321e44d6b14716f44c8dabe17611a6385db1223e234a308d29c32c538d701fc9535cbb2c418e6b8b94752304d8c51554e44c865a324a8a30b514a26cc70c512312944d51172464bd08997a564d34bc8705894b43c58d2f08b06b25c15ccb13632e438b5aae54c99232545195355926d1914a9684d9532c25c81fd5154c6aada9489992d13353494ad62beaaa6e1c61721290faa88995b53748c4a4aaa5e8982d46584c9822e5130b95551d0c516a29a948459726b80c5132cc98957c3143f9532aaac84d97289a4e2ae25ca58b6a1e1ae54c26d131c69782549b49ca791329629644c7f0cc518358a712c44c25d331963183e84b8fe2344d96611516a3045d8c766452ca754c2663584da2632c1c419c7f11a59afe2a62cc4c8a98c612e35ca31511328988e92d2da4e5332555f05d8b90b32d55f4642c414e3f90e31cab8508b923416aa89ae1ae8ca467585c84cc318d628449cc5846ace418318a1246658a9aaa06528c28ccb0a32d4d708d38ceb1a6a393e0a79472a66b84a95349c14a93abe8d82649e88728e22c4aa364645ca3a4ec484132938b94742b2a08a51722b69c9495b42e4254d74f42c46151d4651f2ac3142e422c4aa4e8d8938a543c9d8908b90b69415649c94949c232ac8d31728e93d47ccf))
(br 144
(k 7 15 0x5e8c50fa12ab6a92644528255495e42c835d130618b74b49f44c87ab247c26c43d1f5241fc294a490f1a52516d4f414f44d6d25a2daa6871a9247c3146aa7a949421425b413e4a42c83152d2ed1324e47d591c423e236d288faeab68b50eb4f539043c55272474525591245084a9490bb564525470a12926b90f050a264f9391a4b111323610f4f49b891a26af83f8c709b0ca4589f1132f45896e16244c8d0af49cd9)
(k 9 18 0x2968c88ca5e1722ca49432d1d2e20919ae75972328438b48b4abe348a6246a784cd5f5642a2af85cac256432d4d0bb48c5c4c3465130aca364ed3d4cca891b47446d5b43c46d5513306a9568da9e2527188d9d60b51aa6b937094ada3154f2ae91887843cd94cc9493b4941a65284995e2e434cd747c2dc57c9daa22be48ca791f4f413eab96752c23a3f8bb23e9b85b82babe314a79374b5130af1ae1ae998c30c30ac9869993b0c32766b95f0a748d0f0c32764cceb52415609519e8ea3224c628254a52dd1f11d16252c35ca785b9d634c62a7a0eb4f430cd74651b08112e54c57c6308d2323142b2468c50674655f24c2ae4985726e91835d1913e18c4ec7111a6184f89293d23427c7317b23a4586c89f20c27d4f2dd134fcb30eb0c546c12e2dd0f2465986193d2fc1869b93b2aa53c5b9c61262dc4cd5915534d1f08f82dd1f554e349c57c5f88315f544a582dc9493e2ed5707193e2b2364bb1229b8488a090627d2711b1224ba2621e4645644281c68f90e27c550fa9384295e0da18638cc50ca5c88f9d6a48aa8aa893a6e8d9190a9a369e830aac9511642444f8bb46446427d592c2a685d9b20b236493aaa13327cb944c2fc4b49e92f2dc9194f14e5248f8aaa4e75a7e5e82d5192aa102a48538939c627e35d1948c9b8529270a554c24ccb0e323a2e54b1275244e5230b92a62dc608a529299849cab292464eb02ad1d464464eb18a2dd3f47c5242929493725eb1861a76292999230e31232ccc105d12a1c62545f93b22c24c4dcc33055343cc7))))
(br 144
(k 9 16 0x2c2565372b24a49c86352b534a527a5b5392924f45fc5254d4a421481162628a393d24649c89b0a2564649e9aa18649c898cf22e9282cd3b24e18a2c4eb4d415a2c88991f2245284494224e5e8ce8712725346a852a4a348ac89e9353ac899b2cc89e8d914b1612fe9d849a862868989e935365ab474a28598bd23e11e2cca6a7610e10e5e97e05e96ea986b8b74ed130bf14e474a69593ac2fc89a765b85b946226598cf50c3ac4f9362769584aceb226918534eb0871d6b684aab217e49c4f8c519ea291323a718af95916253450c35d3b14a4989a93d28a534bd044a8a28a58a922564f4468bd36450cb08629495349e89e9aa27a9a94261b0e195186534eb17714d1954f53b35ca78ca8a6ac25a51302f4eb23e9a92b14d44c48d4f16129e9d82dc8513617a10a629d61aa1a4d70691b2618a39611b430c6b89b1553d60414f364b49394948f93b2944ec438a68bd26a1ae50d3b26e6186ba462868b8cf5b426a6b8b726e2da8989309350c4e4d94751b)
(br 142
(k 8 15 0x13b23e5a85519e132304850ab9514f49313d2268d96e46c9b9432c65453b0b71828f96618e47ca188725e2ca081364ab966618b195133d670c31131132b242813259a7a35c899260ad214589b21c616e89a3ea991604ec932722a2abaa65984649c98e8f92a1263649f02dc9d89313b12324c8b2cc24645a3ea99521762c6598338919162329d9261d61f49d9821821829daae12a2664ecb30b33ac5c451a468f9511690951664993746c16624d1b0b1154a888b3653506ca362fca185989ca363ac4da6e24c2cd19046c931721369ca8649450d1938d17)
(br 138
(k 8 12 0x4f92f4ac4ad3b0949232cd4912b2542e5350ad0fa15a5c8c32f42a216645c812c413e618b10813ac2a62c55144cbd0ad0912b25e92a1665440fea88911625e9722a84da2e50ceb26648c2b26395130c48c7593b2cc15530cb11514bc30cbf0a15652b0a144c2e45989324626c27c2fc27d2f4ac4ed7109b13e5654930c89ac63389584993e16227c5f8932b22925649545c35c5186b96216eac8911362e42c4c3027c49aae94a265993a17231c564c30872f42c4b30a109ba525993b1270c354cbd44cc1)
(br 140
(k 8 13 0x23c4988b1462ec498e319c10a619162ecc714b1761c6a493e2924a84f87597649d2758c4a49b524759c644c8d95219e25233d4912957c3153b2cc1855b4b2a925642fc4fa8e2965254d5c435c4ed1b09d23616211624cd74ecb30a313a22c52c4f51b0913029d96627cc309d0c517a2c45c92f58ce30a30b32dc3d85b9262b29784589493a618a593e75a6a17a15744c7592727c4bd3509f5ac52444d4d2d65c42d55915f29a9496d16d15f2664bc51ac69a98615121c30d354ec52c1729aab267a5611e2566b84e89d93335cbb24e2662cc9b0850b117227cbd1260cf49c9b38c1761b25c93a292459593ad17)
(k 9 14 0x2dcb32fc7185b4524bd2fca684b86b4d4c30eb4bcb1aee6194b524186bfa7648c8d86b8459d62da8d86157b2be314bd54c152ab8469d60bf4ed7f236152264d74d53d045a4646c3ace30eb2cc48cc70b354c54ca547c38d1712301527190e52a8a28c48d3b0d72cc35c9b14b1462de97891a7a2fceb0c72ce13616650a7a13d57d4b0554a2a924f8ac9b24ed2f0569165f84f8a114a314bd0449162f4a330d2b0c31461d6294b704596e5f830d371262c646d3d137276aa8ab89e97aa684ed512c655c60a8a59825d6729e1852f53727c55c919530a104daa66089b97a4f8d90871169d827ca115f2ae0a3554a2aa25e81c5553642de458bb4ecc34ad1305c99e1d62ec9f0b313e618458bb1865883148b11211a5c8aa1622e453cbb1292fc6793a0d613e438959862cc2cd3d17e186589820c53ac0a554d291525984e8949829586098e1862244e8c115219e18e61a4e18675a924285d94913e44c6184f89496e292618618518b135d3514533c899662a60cf524c317118633d2313514948d5f1991455252f0c314a12f182ab93e09b30c62b0233d294ac20c59a2e50863823654a6a524871661352ccb714533d1f05f9d61d65d8758bf2cc25e9a8a50b32c42ed1735c2fc2cc155814d46392b30c0a92dc9792b35c9182c52b13650c5f85892b1292fc9e96631cc358c27c58cc32a293891830d532cd1336525))))))
(br 97
(k 9 16 0x16a1c69c91546426c5351f07924c9d8a493734c494a4a52b6b3295916256a1a9a06d22d3514d25221d4516115a4ad3b13b12944c9d9162d4892462769589b4b4a6a26494a192b0d710e5645aac227613ea1a6e252a29a65083c89a92925615a4ad3b125524256525295144ec71ab250aa24652111909da724889d08127296845a8a25a2f48c8a15444d4a48afa722842fc8c97a8a85082ae89976136999232769689693b4e428496951275292e428e49d4d50c959230a14ed212aa0ac9424ec47d3913b525211472f54512112147c26c8517a4ed3d1212b28a82b44589f4844851f2922f53509f2562245653913a26ca4a5a2f648c21c4e8b68b922cad04297615a5c8b323c10e4e8b72241128992b116226bd823c3daf6224458f22764ac870aca4a5154b11308752d232842668a88925a4e49b1672ae2564cd5917a2ae8984d891ac29693e9498209f4b49d8514811450da214a11251132764e92d5441e539171171226ab93b10225a9a82848f0a12dd1f3052912d0bf15a2c410e94982a29390a8a962bea28bf079565250b1315491491495445884893b4e427c4aa5a8e85449d1224d49ca3205096229223c5095a4592d12d26c26c458b70a2aa2568a28a4a5a5090a12a4b42ec4ec94916508da25a1262c89b0aca4a449491e423c2b49f08b10e1c6479421f42848914b2564d9829099204aa6e7193d11d4e44dca10a98915652b09c92b27a2d49152c4aca58a148c284528ac8a12d49689b92b0f290a7625a4eca689494d276408bd22a095ab28a93d2964ec6289d96aa48a68aca522965e93b4e4b914b2a64e45ac21d594ac4aca6a461c62444a8a596a454bd08e8c5544aa9692729d9622c624aa584e8a113e2964d826cb154c5aab229a2c44392129695893a462569d85456311e4ed3d30511)
(br 137
(k 9 16 0x49c14cbb54c2f56b09755c4b44a49a874a5aa9926049823d574a44d4d92ec5f89705349d5315c57c6311d12714f2ec498969ae2c29ea520d724d351ec56c871350e926a968499450b126a3124d4469268da4211b4cc5d896a8655d1d29e968c660d1b12d63c18c851330a146cbd9264aca589e88d23a6c84997a55d290bd1294cc1b299a3a50c1b24d88b4ac23e908d94d56b0bb0b09514b42ed2b22a7489aab208314227cbb1460f68f8284732a203b1cd870b09766b92625a4f5570bb3044da52a996e0b12420d924cbf15c598318ad8f630a4b4b88e64844757b19b1621921f51d1aa498a288ca364a4bb12d06a916076399261263583e95308d1ccbb55cb71292a64744b84b8bf2324982d63e97b0ec0e64992d1823d91f0b90e63588e92122c1cc1f44a8f65d96e34da70e90a292635469a4213a2845849306c8f62a4b312e225290932522cc3568e95122cb70951160ae1425b89d24c5a8d30ab9532dcb309323d2d1350b73545aa326b82523548d96e4990e9d8ad830ead94647c7190e18c2b84592627c1d2484a349d23)
(br 142
(k 9 15 0xd918c2dc7b26621c9684b4c74ed2311626c2760d6638f657d1b0b112a0a54ec888529b2908b1961236545332dc5843651b1162429da2e27cb306c8a9a22484c70d913b23622ca505298e9183a4c50c72223651b22e488d703a51b242638bf26cb324c4e44a8a8a663655f46c630ea2669b899a525b94704f51b54d1706c8e92dc46d17292a18488a191616e2952d09697e2dca88d724c1923d83d94a2c42c4b70c724d1b4ec1626c93e5d822c18e45a421164e51148c4d82e52d272544bb28c21c9da8653ca489f09f4dc21cd54842229e8bf2724c85d8bf16a4541aa54a724a4a88f20872a44d8909112fc8105fa768c88c95924421c5184995212d3149913627c598bb0932b447c584909694ec8894a7489089ba2246c1663d83d97624253a7647c54c9d8a29ae45c93232589a614528627219290a4645827d6326c8d82c291a8e3d848d4923eb58445391924a55309708b48c50d1b24c4645c8a494532426d2d45ce3)
(br 107
(k 8 15 0x27288917252a996b2ee16e3d88709b0428f654c588a98b70fe8b86346c29e3d88c92147c29e3d94e4cc8ba762362653d14e74aa64ec4f4951ec2754b2420fe27a5c9622422c44b48cb31350b114b18e2747b0874b431a465185887b13b0e917b1ed230244c748d3d2425988b1364984b54f27a4e446c9b95f2b61064aca2aa628a1d294a6628aa196e0d91d22c4908f623c4649688ca7a2a21ed2116249a7611b15b4453d232484a1858a5616216290a768b9760933a424d110a296609354cbb1ec24d2107b04ca7a3a4569260f65e8b51211192ecb10a513d1762b49322c12a2c49c9211ecb312129d3b0478a717a2d53b21c48421cb103da364ecad96617a2c49348cd3)
(k 9 17 0x1769495723e0e92fc1029490e564a91714b409ea464ad2d2a4ab91f4844881a690ab22f421d250854a4a11211265884884fa2e13327c9b091136a38b58a184d88f54cd314909b27d3304f9a63d9762d64ac870871765182fc96885544ad94b14b485471472f451ca10a7a8e4e4a5a224388b88b94b44491045c9693d28a4e4a690e2455b1ec26d53151294e3028c5b05e9462fc7b06295528aa4916111292ad9632d66990e2a24841ed112952349c14e0a75649e939252464d521c3d88c97625a3a42a52904b0f69082fc538e60bf2426391714e5985396e0b30b34447b25a3197618e484538948c70be5d831d212224a474a3649810e95a22256a293d044a7a968548bb1661665084796a152564b1484d32953b06088b25a7184b85288d4ec52aa62c4bb13652c2cc9393b0b12ec13d2cd171c6a9a66176294e90d652c464b14ec7189b46c4ec71a8e3d8a30888a3a5a4d44d48ba7228e565190ad92d51c9591b4a41474a496ab63d8a294f5ace327643822a7493d1152725189393b4b47b0969491ec8706094b1612fd2916271845429c438f65185198e1c65f88f0e624e458b344523074a9e22e9989c8b12ec2ed4307f1274cca303c8a32ec2ec4d9d2958a581e5290a14b42f4a4a221ad59096a8e518b12327193e07d29e46c1f445a762760d68d91a5992b2dcb9))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H4 := by
  intro c c0 c1 hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [c0, c1, hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, true), (131, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, true), (131, false), (132, true), (133, false), (129, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, false), (121, false), (124, false), (130, false), (118, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4.result
