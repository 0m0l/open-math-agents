import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (2, 1, false)
on 3 partial colourings.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3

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
theorem closed0 : ClosedState 0 238 (0x200000000000000000000000010040006000000000000000000000000001, 0x84b2898490000000000000000000000000) :=
(br 139
(br 138
(k 9 16 0x14329c0ce3d4a70971dc4da5627a4a4b315527a5b87a93b4dc1e23584694e6389c92935c4dc3b8bb1a6b18cd26e4ec554f524e5384d8a194e63825d1b2524dcb313935c07335d3727a50cac92712916518616a6ba9212eac85398e7aa7e1f8ac8b684ca7a5645bd630c74e4cd0a73ac1e29b82b549304d707309732c5d94318e14325cc313b4dc244d74043ac4e8bb0bb2525b84cccd28619a598bb0bb30c6592e31cf523cb125ceb1372dc628c113d56425c7592231c46c554a72862dc639ea12b52527093122304d70c120209cac69b99a5645dd3d0d11622b26689118e7aa7e19a3d44dd011594f429d4308d92e3ac2d42d24b9622dcd34ac4a4d74bc3044b8eb1370ad25c29c2da862b24e53d33429cc723c5f091ab21961494ecb31553d42666591b11b2cd3d59c52430432d494042b23d5016641a4789760b14044cad24e494a860ad2444f4c135c244b48524cd58c2c5291321624a4554993d45dc505690baa9258d554ec5246b856ac69ca6e13b5a42ad39046c7d26eb184c9a626e34d550d74cc304788992cc55cc35241a45949909d1e2a4923272a18335492861e455cb118294a565789a93315930c9b8aa8908f224e4cd4918e28631d591492ec2b44ca527a83c8c135cbf)
(br 128
(br 87
(k 8 14 0x8c8ad25e2924dd3524628229e136a1a522ca5645bd4148c29e94891a82c494955c2522c46995550ca484a5572aa50d2f0ab4ec2b5375a435a6e40c2ca9ba8653c9d84f41d5196252309ba92568b7a6a0e633442a521492b2c194f12f5bc9a92913740c9d92e9f81d4359322ed3750c55b3e5bc9490d2c453c2a8898d65084888696221a2ac6392a53c68b121a221a4a8a130c284cd16f14f4dc1a4e526a26a9495a9c943464b693926a5845054d0ab132a48b396116732c1cd2b2860e69b8a4a1a4b84d44c8a13d52913926e2daa48a493a0734dd59149122b08b58b71964bcab097ab294b3e17d4dcb089d25256825cacafa5845850d25226a698bf12946491986998b79410a11822c5693120b2a6ea7862d4f15657d630911a27a8aaa76a48284f51822c4284854a51b)
(k 9 16 0x933342dc25cbb44c52cc30c31ea3343993617621a998b72cc12e8d86193a1865d94e0a12ecd706b1261566b84c94e63812e588a71266693b0b30cd13a5ba261432b45984dd1314e5b90e0b31ccd708718224c6b8a71326387a82eca746c3049b09719a3b84d8e614e9b89b9ae1864e85683a899284c74bc3f0cd09499a3151b09708d29cbb0bb40c44c4d98211b58c4dd0335c3146b8b70539622b45583596e1566b99a1422c4558b73053f01acbb25c5589b0cd0cd30c284bb15a2144c94e12e1aeb78933042ec8993319a26c428972dd2f0ad12f0853344a4f51ae12e6194229e6098e2788d87318208d11621c34ca133448869a26af811653a363054f069855a263d55f065a9ea584a4cd46c12629ccd0c14cc899034bc9701a54f28444c9931c0e6978a198e6b8b182c4a70952dd370970b10cd594335414dd13094a3625244c9753c18ab7a761623446584b96e7a8488499826b82ac5b9422b24c98e9f8be046cb359c2cd373345654329e1621e42ec58a32265130d10b48d24a48c962264f513f23627e26e27a0619c2354927a4a4a799a40c9713a0873d4489765384b85982746729d6722609da364ba86176919861ea24646cb1a9e2ce9989d9334dc4cc9b16730c4cc2b24e97622c9fa265b8284ad19a2ec498a71ea304c70cd0a131c1d44998214220caf850a6e5d85d9566b91e13f2664649c8c713317b2ae595392ed1304f51355c9f863a7252c315330c54a45cd375644dc9489b97646c12aa49a20bb5249113231cf509135cbf))
(br 153
(k 9 17 0x12b2c42c5192524246592e0cb25c608b30c51ae558b124c4f432d4b2865383ac9396244c53889a1235cb7062a6e44c4254309b94e59829cc518614e5b8b30a726c398a196124c4dd2935c232b8856a264dc974fc24ca196709d0b52ccad09c9362b49717649c4d83952750d1916f4f44f4f529c424505192b28982cc2b24b94e12e55ace15a27a539135cc77089ace2ccb70b72be24c15a39ae619a1cc5a8bb0bb14e489566ba5e2363448989d18630419630ca713a314910c314e4ec4dcf50eb1ea424b316544cbb05da6eb182ed130cd4dcb70244bb58c84a721862ece509107316e668204ad139212509761761763a9820509762785d8ce16cc535c8f08c92b29c29d0d10d2ce126a184c8a49268d849ac23a83a8d72ac2de5391b4f41ec4e4525651ae4ca6e0a71a6a18a1182053aca4c8a12be95856a6e9483d8a1a5e2344889b88d0a144c284ad0ad50c1563b93711e6083a83a8f521250922b28d794316616e9b8469ae26e398ab13746d3d1374a4bb0c30c34ac7a82652b344ac82acd142440c910511221a4bb1490ea1768488d2849d0b692b5344e53713959c4ad571392bea187a89ba2650d590f51434ad2910d286176aca325895e12e27257893a5635c4344983a97623c558478991615649d0f546c910628bb46c2ec9d1564a5090b50b526411ea492910d2649d3c42125d8951272649c9a224e232899292b2176849822b213744d190794e4564af0ab49c4ad290949764f448919129394f52c4bf)
(br 148
(k 9 22 0x5d849a5e25e21cc509e9ae3d85595e1ae2ac24d2f08f1eca7109095a12b28c30b53344bc5506ba5e2b4296979867a829e9e9ae4acc52044dc0bb424c515e9e857a562b42b46b82f8d70d74bd2b05693a4d86b95e5a8478b515a30c5b85693a26e5d9ea3485d89e92b2da6558914327e1ae18e34a9e1ae4aceb24eb284acaeaca8482d56531429c4e8af1372ecf515d0bb14e34d650b524c26c8498a1267a8b34bc750d70af29c5f8538ad16a15a4e8848d7314116218971d4328831ea2145b8c529c116628d615e6982b46b99a11e6292615e34c314b52fc29c2fd2b274690b519a14e628628d72fc7b59418e1ae314cd0ad2d493062a564e86b9ca19a7a80eab289b31c668bf10a16e7a8b308492e62826ccd34ca74bc20c50c8694e23c25c569662fc2d4d70bf10d29c58cc54acc32643d42ca53cad2924ac9d1ae1326684ac9328424c132498d61f4598d709d284b50b29421424acf513a102568284690f64bcb529c4ac29e509ea1429b83a95a16a25e959025d9e210635c1364183149732c6b86291eb78578ad0d70ad50c3346b9094ac690d71ec15eb2a324984ac2bcd70d72fc9312b2752f0d715a39424d2b30c3145708f08f50c9588305691e6b8bf2ecc10a72964dc34d431760a733417cf557c2b23d53d0cd4dc2b5194fc166978bb16d15d28697a564fc9709b11625c658bb04992e2ecb305699a314a753c1432ecf50bb232668729863148f07284b93d52c55c46c732ecf50c31ea465272fc17e1ea479760934ac5f8a74d44d53914326e4ace52bcb1)
(k 9 17 0x264d70cca8225e0854bcc74e4a694f4ac26e4c90950cac84dd4f1752fc9f8959094bc4ac84a720bf40c9793f23624c4dd4335c50d2712f30d490a5ab249c49d4905da92264cd11b35d0d040822cc70c7564b521a274478bf04b8d65585f9264c89593916e58826d39284049ae66389711e4c87295627250a128982ad2709158c58d5912753c31c5a8ab09949cd718612d24456448a4e408699622ec1235bd27305190af0af15544c6992b08f25d6f1592324e45f8af4dc8d84242deb098155ca5a5623c25e5bd2b15ea485253532a08f3ac89aca5681a2c4860c975845856f0579a2c0a1210226481b52aa8418698834fc40c915649d1ae29646c31d390b7955139284c712e89884a7627261826c3b8bf4252b0639322c49599a26e17e8d92213722c2644988995663826d65186819ae62818663a720926689c8819ae092668d23d42768d857a5625697847a728486188d2b2174a49963ac9fa9246ccd17e2b23acc31592bc6903495a2ac7585791e30d39069a9646cae84088f1564b855a728492212b25e2ad0915a26e9c9593442ac40d3718e2de40a322de18a8c9371395648d96213f34c4ed6f09d26e4b8a78d726e578524ad2565546b833a128d89b857a9e27e6686ba7656416c4ea1263932538ae88d8d24dcab83046925a4dd5911b26e2deac8b22ae14f4b459937564af096ab22b27a8d72fc53c28455440d4f2b5370bf2264dcab18e9c8558c70b7a729b89ba465ac9d9434644bc44c3352b57c4ad3b097a26a789ca8625e13b5555d46d092ed3d)))))
(br 107
(br 133
(k 9 15 0xcb08b2fc6188f1763e8b50cb29ca488f17e30c7908f08f1e43282d479204ad0204ad11e29d4913e3345908d96a849224a44a44dc2ed1b15c4b85d85388b3149e8b7a6e2dc81059a6e20c5a8e613127a4b51b094aaea185d89725a9985d94f0974cc658c757c29c2ed334dc8f0b59334dc4198715f25c49c5bade2f831c4b98a25619a2d94e26e4385a8eb13716a638ea4f81ea315292aa4b84b8a193d424c72362869b84a56f26e11e63889863a862cc9757d2f28453c5a453d331e429eb494129a9383e87916a9785e47525a29a988a789aad2504694dc1e5890bba5e10e9b846d372564cd4f08358c27c2055f49c09f4cd3709b9161423ea9e29ab4862a824bc11693abeb689b858cba8ead28af98a0b51d53522a98a9213ea78629361945f87522c3c83a95a09f2044d89317e25d3309b1f44dc4f59504f17e3e827c752842fc4f49726e26c1d4a14c4b54a455caf84bd5f4f44f49497e16a4f44f4c553c55c16d4f1714bc2844fabe2fd2b424c1066827d1349c5987304f96e19cb503f3047314e23d330538ad27c47a0616631d1b4dc09308f29c4f98eaf8eb26646d2f14f0b78672866296a23c4acc70a730c11e5089330453c9796614331c4995a4b8938758a4a4e4f52923641816a4d4a992d27a328104b51242066091e26e2da9398e3a83284ad532aa525270b50ca8d89391b26e25c4911e26e818d62062a6938a49414344785b85ba9e8d89398e628932fc99)
(br 117
(k 8 12 0x55cad12e1e49f8c115e16625d2918e418ab27cafa5616620d3f04c99aa884a52b4ec16c55a662668184089116e26650a4e5389592913d1292be95a9e1832dea79294ec46495895abe998a989492e050a524baa22fd2f1432ae54caf8849414f416a4e4559354bc84a6689894a4e5d84888d8f2091524814543042bd1b14e17e9990304cd1b17660a9e0b70b74cd4f08f44ca105791330413e60a6629c14e8d88d26624ca108f40d3f0a10999428d8c14bd01)
(br 129
(k 8 13 0x14221c27a5098629e2ca9b98e1422ca4c9513344f4594872d4484988578bf153304b2a7e2ca2fc9ea9e0bf2ae998464c14fd5124c23c5084dd1b52426aa4aa21222d519050aae30c1429c95f23453c814ccbb04ca6e26ea793d0a314227c204b513d12623649d8326553098a7e49cc30519321a4478bf126122524508868a4a9a4c93927c23cab95330d3309384dd3d464912720861464f88d8d624c20ca704526e5f932b298a17630c3151946c6288f13e2bc27cc71865081d4c71863c853c4f93f314579322fc53c9885d87d46c5253315346429e4647d13e22d3704fa6613e24c99a3246c9918660a0211b2442d47909da366080af60d492725a89cabe4ec1025d8c1504654a74dd15)
(br 141
(k 9 18 0x19a2d49484d4a899a28c598c327a4bc4193212e1774fca792d4f45783ea5e12eb784192f0974a56509792ea8861a665084fd330c74bcab0a7a7a4ec2dc4ccb518e2922929999ab284c8a316697a6e0b53043042bc690f208f1a42bca728248a925a42625a8ad14e94a2a0c31064dc9910e1061942f8bf2643052f25c25ca79020732649509927e1dc12f10c972044a9221222648b08729cb504c9820a703ba924b9329784391e5180cd23c7305f8d24593229c132979465b89e88caca4a412a97aa212f5e49b92721258d4909793f4cc6555112f27e55d655044fd4d2ac4ec2ac9909927a13284a7e07b4bc21d2b4a430c2b91e11e15d4f09b9462ca418c329c54c6192f4cca13143348c82354925e4544644695a1d40ea5198a2d4911371223882d53d13d13d12a1c4b512f12f524a795a488a9848a922e2a7855a6e9985398a348978814a45bc629274240e69483d88b07b25c1161991e13d53423d290b74ec2129e87e41a9e2bc55927099a9242425d2916d4b44f41f447a52b9a5e2a20d2b29334dca104193d11a2a23ea9e574314a4a821a42b52917311925c9ba6625e618b78aa89525c418bf24e849825d83a9490c71372ac488bf16e03bade979464c83d8349566684c84c8d2334950991c44687907516e1761769686192e16eae93d1a44fcab0770af53c1dd3b27a4cc29a3d89e91a5953752418e3a82998a94830c2dcf528c638af264a109912f0872ec618a7a66146628998d64b8176a791e29eb793f20c2bc5997e0fa2de29e3eaf25ac535330bb22d3730501)
(k 8 15 0x33421a5793211e3c4c1099182ab8a10811331a4544c11422a22662bc5faae2d455c4dd514bc16aab92f4f5390ab24e25e48a125d89b89789121255d5104fa7e19ab28b29760994f424d1926a1e2a8a5e998ea21216a30cb485952b2a212a4853d424a10bb16a4885aa322a627c5586920424c30c639652a29f89eade26e4bc4bc24d2b5449713e2dc6088f25e398930b743413c408851ca5584b8ce2fd331330671ac45a4e4c98a13311a6085749998230c7918a0af0af2324b98227c2bcbf13315e5b8ab0ab31c9909793f266b993d28501)))))
(br 147
(br 95
(k 9 16 0x286588a48e52742646085748694f394b13ac2c5390274991561328d84ca1a0d618653a5610d46cb108d8c312eb7a26b298a12214e2742c51b4a4bb06286293227258a1a55ca58ea594b08bc85bab2c19090bb5249d0988b0a125649d09592e4e4c514e2ed5f0911822722ecaca262bc264564b11824e444cbb3acab0ad2564e4f10c12723945da529981d4791562aa30629d49091182438ab1768d846cad06b14e4dd5516514954c999354ac992b21321328d8c14a5150658ab030c87524ad0a74bc19c752442aa2aa9a84ea925695909d26a3a9390f51552749104d5a7274bba564c834a5210e12b274993142bc3a87b0f51ca0ea579162342ee60c7525c176ac8792aa4e84d49d12b2bc9918313918a3d49912a1165592211625d292c42444d4ae90e0bc90ea79160c18d243a820fa5583e8af4cc274c18ab42425d29109256244ac932609c6162226236a792910e5d8524f526413a2ec3a84c9c6c69220c123458816a7a93244c9895a0e352409d4dd492648993121a48830c9d136948898afa6209957c166afa928684e8aca26262af8a4a6612281a6e162132998c3182948a48b3149434899e210e6393ebf82f29a93225e54d493124241a2236488f226a5ac4d56709d52c2753f264a08b4b122822f29b90e26e4c452d0d56484b2a2921a2314588922066249d0991627889bab231c84abeaa82c595050497182b49322442744c95f09938d091092ec264af95332632d494ad0b)
(br 87
(k 8 13 0x9c84f84b90332c25cc327432cab14f48c26a4895507518634453a9214e2cca193229295a2a0d14dc2b49104a9a22124e89b9828985389ca26509152ec21a0ce55a72156ac84b8c32648c81ac9ba7243430ce540c3441e4cb2744ac4ca2a08c8d69984c5392b2454772ecb10598d61625da5232a2824b8cd95915754ca0a6e14125c55c5e54f4dc55d5360ca992e594468b108d4c425cc353458cab898a9a4bc2c4ab9314e44c44baa6558a193527619658af24caca29c524d129e9b8a08c317612e264d119c34450c4c88aa764b8668d84b8a717953c53c8d14d4cc23412e4698212e68aca11b12e608ad1a23349904b92a4d44e4e52c44cc4bc9c9a2264ab40c5544ed8906730c55531099122312508b1394554244992b429abc95925e5941d44c86187521c588ab93b29d6f4e5230b11361f43d4a10ab2144c8974a4e3)
(br 99
(k 7 13 0x10925213611326c6b0ea16a65861a568589589b454424e309d16f14e40cc5077062a464d89594e14e1dc1ca204c526d3742c2b49782fa862724bcc50a70fce3095aaa38d1526407527c958ad42c9489904c92925e569c622a27e2b49929cf10a72360cd08b13289aca2264ad093147a8ad04f26d130ee13e5385399613f25c9b94d4aca58254a7256af87aa5e858918a70c307729d2f38ca1)
(k 9 15 0x6744c32c91ac6555131374ad0b0cb4a432c9ba2a22697826e15a898cb2568587e4cd4f17616748ce30a32264fc4ac1969f92b3950b0b7a5244c304b339426c3aa4628c8983aac64ad0b03e94d28c5348492e60c949c6a78a79131c69989e2564dc0f67596244c2668998a0c1394668eb1552564ba1638c4dc998e328c15689889abe4acbb0eb03da265d88998a1352c420c72a9a1321ca4b8a6ab23ac751592125d84b87293658d2942c2ec2ca958a092b554971362aa4ac5894671a9e2f84b8bb0b313a2ec2642b29b878a82af85d833a6e1864e897535134cc554958434791352644ac59c598772649b93a282554f16543349883a86689d2656909b22626ea793121aac8409eaa68a98b089d5350942c32a9b8b4a568a84c454d3742c262b3937232598cb4a49f14f1552be52c2324c84ca8671b2a0b652ca185d92e9488da762ac46c818959395255f4c4a78b1a562069ba165bc19c5551b4542b49c8e54a4334eb0fd3f03953f46c4fc555372564a50b0b15bc4a423650cb1a6e4ad3f14f2560d2afa16b2881a6623642d2f0cd09c99a4a497a9e19a598cb16e30ce313c3445889496a2dc252bf939048a9eb192b33409140d65072a9e5550b3144a43d8872ec46c38d4f5bc5246294f286246344e314929655881a76978948628a31761962ed2946c3345d8c512321a5988d96b1469b8cb42c42d3357c5f1372ca16630c918a58530bb48c618ce20c81a164ec4ccab016e91a6e8591622a57c45499075132998525154ec30d291751ca4a5191332aceb27ca7))))
(br 151
(br 99
(k 9 15 0x7913614f276a494e276b485aa7216a10227c5a9ea0d675824ca753d2910b27a1ea8088591b16a9498611b4a44ad0b12b4f417647a9e2164d89d8ab44c42ca194e849421d621216a7593653c24c809151dc424bf10b23c5788c90944c7184047713b0ad52c949c62e634c6b30cc106694e1c642c38d3b22a0ad3d52930c5242052917e2523a913035ac65d895a2a29cb53c442c539432562169185044f53938c25cc51392aa5756f09e95a85a262361c689a9e27a27a8da7613a42c26c4e850a1680885926758274719862f22742323998a2aa55d0115738d1311915542c948933ac30c949792325384e824d0346c9d90b12b1c661a8233aae1424989eade0ea1563998a29e808aba168988092911342ceb6a46195a7189312e5751314e18644d1b0770a144c214a717e85838d134ed6d1a410b29ca198640c24ceb10b20227424c7183990225cc544c28661849a2657ab218a4542b41dcaf13d2465391b38c4f45392b42c2269c926668a4895a7a2569484d87727a2fd0b42499)
(br 95
(k 9 17 0xa18948a19e24dc13eb38aca6e699333d4a78618d30d30ea48a622ec0ee15e5d85d8ce52c998b88e6919c617612b2652942419c4f47329e29e0b353c97129212ab8b68a789124ca726e578578b388c8af1d4538b75c429e2bd79216af885a124a44dcab4c4132132aa8538568d624c752bc10925d5f53c2be489011cc2cc4994b62ca7932464848d15c429e4c8b14a4559ea0f22144b848ae25b484815a4e88516a7a862a564c9868d88684eae20a71620ea49a9e21a122a7932654af1562ae29c9b93615f15657ada0c12ac654af0d15c46183a81e475564718a58e352438d391392ac914c5030b51e227a22a54c4c8d61094f56f0994ac4f4a4a664e82ae958e516e4ea5227211b59c6708c8ce999290afa662649486556f4acb716f1575449e88ca664a4972c455c5bc0ee59a362ac236688aeb38608852dc256a9853c990b31d51b0994a4974042dc1ac16a338972cc3dace28609925c9d1712dd6f1352b25249e9e216e4052942c3c44ac40d5325c54d571574a455976758588544788914f49309331443449a021622b846cac8ea27a349762a22a2b7a1627e5645b55113529e4f41d55107b18a4ca360fa27a2c9e226a2650d65c1eca98998bb1dc2ecab07724c545710d11331a41ec792723a8544558b15640faac8d11d4345691714e45c50915c404a889e8ee12e9993213212b26439b2a29e4e57138c21a998a8ade27e4f44cd391d45443a97615d2645597138c6755c1d45e44d53d1594044e44c98a157404d1156b781d468abe0fa559761a68582647d38d370af90d4cc4cd710c13144c84ba16182718ab2dd13)
(br 91
(k 9 17 0x6182bc732655915653c7a86689d86694e202999660b33345da9e12329cc3091986718264cd4dc2f24643d4994dc57c9193753caf46c2ed090af02f8e6186718bb1ea53c848ee2122b8e328c9489b8ca9a65385dc6b29e4b84246b1094a4a78e32bc1aca98538a30d62ce398b358cab46d2b0af26c344588d31564f425c10d344974044f4d31ac2125653d2024e81f48d8d6628132628ab10130473080956578bc89f2325645884f94f2745692e2ce69a66165137565512721351450121211e1a23a909153163574ab1094ec9a9714f4564b19512ae2369e94f4ccbb13b2e22b2998ab0ab1a22729195e1761329ba3671a260cd48c948bb13d04b9763a850a022c416a424bb078af299abe13a26658932176274ab44c48c9b09d0c11a63583b88493a5d869a522524da560b146c27458a564cc30d012cceb0790fa29c29d691a22b22aa7a825d672aa4dd130f538c34d2b2643046881d5312260ea668f229eb48bc8608ea2d2508d21353d49e87a9c62ce53cab87892e89886a561e2434cd2657104f93a46d0914f25629e29e9593d25c52ce312b34c26d374a50b)
(k 9 18 0x151264c326e2b2669310992e22e29caae0fa264ab1592ae53d3313d2522ac504aa8654f55445bcafa1254c970a70bb2665a43357525d4f04c93b16b30ca99333464b98b2be48d5709984b93a1a2265152ccb79324ec4292919a57c5a8518488b513a318b334c4f44b901344a70698b3344608d6b38a78a8ae2718668a8a325a42ed4f1694ec4ec2cd015243445a86b2ac53c6693229253c2344ca7671a6e8d823626c9709d1dca98619e230e55d294ac4cc5d92353c1a6256688ae13a30c8d8d616699ace758405391c6202428f10b19c61c6a880b6618d138c4e49d962b7855a66274770bb1330ce3445d95606738d2308f57ca783453907517691830d23264404668b1176af87189c9a23944e8a0976558eeab85a8c31a22a22a2849761763446193a1261a24e89a9762be869574cc46c618aca1a2ac668bb1352de46c869a28092e0c1464305011393444d4a78d12725893d0688aca02b79320789324d4c10d12ec1dccd38c2c49c8698d65aa6e89850c9717609953c9b09d11a1a2334750acace4c869a7610148d4f29c2ec274ac8bb4f459c5daa22822825449cafa99a2626271838c2aaafa9e5d91514f33429e9d94e2022b2282b19532727194f13a29c699320f25649c88a9560a756499344564b54dd03))))
(br 155
(br 99
(k 7 15 0x20224653ce303aa764551b09d564af2161320bb4f47192958c9585392b0a491a50a362b24fc95a164e453d0133440c8d90b0b530466a621421592d44084094e1e2a0a167a821c5b9763048c8569321162fc871024daca23c9928227c358bb069284c5079072982ac8a1072a5a4ac9942c1822da5091618a18a5e5572360af5bca1264e304b9392dc1164d97e2bc568b59822b25ac790990c511e22c5d96e27d4f0ab135264a140513)
(br 91
(k 8 13 0x509760990fa2b54f07d4c4af0990b146410d4054f2562325d8a7ac65783488c95e1692bca09329d81c6578d1282b49194c42322c5011192b44d49593229a5d99a8d84b8808ad4cc5184a5010aca521855654d27c4c82d23aa024a45d92b08115a25c8d932a799a2561a28090e0aa9622854f2d20bf53c518d32642fc1f4991535a44a4a12b2c38b49595042564c9a27aa1618a38c505010b11a65892e484b12665d8164813c4266788628952ecc15645082a28099a3c813e988cd095404793440b12bd830c54cc2c4344508ea5a84694d34c0ea588692ec344870bb14255a720c11a25d83084f9822b5010813140e64f8970ad3c434d3903e8ea4c44797658a320d615a07d1d46b06b19c4f96212e1ac1ad8110a8089c9810fa1014fd5907d33533066a665544fc8b13f34d0b1592726044b87d09f27222ccd3141cc8d86887d2bce326513)
(k 9 14 0x2ac8a8af8a4ad653d1b0ab23623259d5f4cc2b254ca7a6691840c752ea454a49552367184a85650112e292aa8bb1d50b0a4a2a38ca988d95f4cc23460ca99628192917b23623699843b064ac57cc1a462364c89892338c94a9e57858823432a588ea1494cc8a956156a0a061394cc4cd5748c94a622649b0b5ad20e35a53516957c5ac61c9994f5945955f156a482b549464564949391a2265230a48d120212e4f8299761764a93a252264b509f2aa2ecb114911b2524c84c92a56a167a85d8d110a1844647d09f22c272564b511b5ac559410bb3448711b13315e5589fa164c85451910e12e13113f4cc752c425cd10755cc43ab20d11d423cb113a38c7913d1791795bd5516f0faa8959265950b10b15442d4690f24e457139344750809a26fc970d392e4c8a88428ae558858671562ec8b0ad216404628a089d1768d90e2362aab584ba9e0fa4c85d98a4c4e360c1cc4386293d25c4642a2aa9323456f0971552a2b794f1a2808a18b291927a4c93109f202175404750751324eaf227a264c50469caaca66091091304688b146412e81ab25d821c7898212b25c951692ed0b57d13)))
(br 95
(k 9 17 0x948f113a1e231c2652929c2dc9485babe5dd6f09593a1829e89e88f2c41322c8b716f23d0148c14f5750109d4ac4a42ad6f29c5dcf14cc24c29c468ea578244692ac1228c8998f258a6215a9489916e1224384a4589430a74f4998d209d4ac7d13d26629e8092215616222c53aba989d62621622b52913261814318a4c89159457ca74ac21d551552529ea12053aca454992a24cc2e24d4a493a4888491555450c5e5552c44a4e513313d48c949652a6809ea8d82d47513a0671449f18e2e29483c43c491564948990994253d058a622626195a132053a524c49d5c413e4c9e22c426a524992444c45249d09d46c5a5351e2aa83c52925c639ea182116106608a58f2214eb0d13d425c7588da9e4c86889194f264870f5292564a784ba6248a0225230c2be9484998e245094ad0b0990670c61222ae4f8a99772bc7511b29c2722b8af14e27cab4c459c870859224f4a989e853ae24049995e60d4f0990a72c214e274f119c4c49eaae12d21631691ace439d68188d85693a5442b50b18a1e223c2664c8959e2274478808e6af88488f18c2663a8ae1323c49f060a424ac8725c2caaf83c48723619d830b2abe25d330c51621628093315d57027d65264568c10992162b53d04c92e4e827c9913931498a02638788570f14cc15c4c878a66588788991552e2a9a16132304c52dd13)
(k 8 15 0x29c3952905094e142142539434a44a44a45594e8da5614e4642bc4e4ac9d69ea462122124ba2609f29c25a24c6926a2b20aeade5046944c2b4af48c95889a364c8348899321329192b3050104b9010b2a5ab78848992de9c8265531391a53d44c9d82d5134c423684a5629c26427cb523629c44ca1334c50c145455498a262849b2fe0c3136b3b160ce262538870b544d4303a8e544c50d0114c57c22c4e9a635825c9196a42453996136142404a194e1425b85b8ad44c5f06194e2645a5130a107521c25c4c96e84856860a1230c1865094e2fa561630c526d2b1ea4c42844d856484a46628629a62624ac9715a89869869ace48ca190929c29ccb27c1322ceac92d15a4851326213230caca862024f4a71313d43050923d0b)))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000010040004000000000000000000000000001, 0x4b209a490000000000000000000000000) :=
(br 97
(br 119
(br 88
(br 156
(k 8 15 0x17d29a2763449d9c64349510d2d44341242a9c627a5aa9a0af25486932aa8a684ca7a0349c62449514d4f5556942aa868b903b92b2d56f27a8b8388951221f4ab121045a1a1b44ec55917049534af20c5189ea1e21a5349d8ce1c64898a29a5f52912322e10e45c5d9720d147c9597d2ac4ad2917d4c515181276276868a3a2e1173ac93a5228c2569d8693c438c2ed730a324e95845cbb44c1a50d2ac2f2d492209934c154910da08a154a314311f28cad08b12245c699765ca6a28e5e444c28e468992ad6f0ab544be8ad94754c45d1f1a707115657851cac9161163386d2642acbb2622b21c44ac2bc711a43145645d2654d15b1e4e31812b294856441117352564690955b453531434e5)
(br 134
(k 7 12 0x1191222fc4bc988ce2462451951cb505c92206726559252628a392a0bf2e494a6a0fa2a25c8912b2aa88b89483389491e2dc8b0bf16a758a095ea385284ed472d51913b0ac96a4caaa4182b253527131574a8a325549a8b92ec49c529592ba0b75cc23c579c628e3b8d20aeaf23492904115d1a559091ab2a88369221c499117252574aa9512fce5)
(k 9 17 0x7282547d1ea314991021c64f424e72a5240c8a8ad1e419c4ac3c9462c66983c95a2744f4479765c89088aa822a29d94129a718c50694552712f4f41e44bcab4c411e569270772ec4c50f2e45a438d3b29a2ac8ba562863148a92b0c51514552f0c522a9e9321774ac979271432ec102959ea27a22a98a1e25662853498a5609b23c57a4e50c2ec93afa72a522761594ed2113d2645355b13d45c45c97a8622e22e9e90f4a415a3447189497ea191549c544948a894d28e1ea94b162525a4c506b2ba314b90bf252a1a5618af60ac9162bc4885783b9ca4c84ca2e1ca5f87294e5584c8bb0ab2bc3947914627654d0f23c43c4ec504a693b1a52714323e4d49792b2645645648b0c143c75a9612124e8991f25e43cbb38c3d4ac8aaa6a4f44888a932788ba1321c43e8bc85f883136318f222c4a843c51ce510f24e3ac995bc4f48f88317613b47d0f54c8f0772040e24c8262728bb564771474ac439561027896a2a24f428e729271a2a683c84a92216a3d48a9560e328e349ca27a8785388711f28e4f4718f22ac78a76ac827ab79151e4558f145c50ca88a8b3257454438ce515d3d48fab245421e4a8c52aa3443143d471a8647ce516d4ad4d17912a11aae85a8c522acc8f14f49904e87943c51c4e8aaa2a22a698ce0675341b499156518518f514a5684088a8aa0da629225c84e8af16d3d46286294b4ac5750f15a24e24e1ec5bd311a6a68988795745752b2a2728a3a2a94a46156246ba89e881117276918ae9234a423c952941f43486223e58c22c4a4a31562a24e83e9e295891a8e2ba878af1312ecf50478e32543d4ab14a3c45d0f128e102ba83c4814f41223587890f1764791f5742549d0831762442ec8f09521cab2d519)))
(br 113
(br 135
(k 8 16 0x12324e14303da8691af6438aaaa6246b583385123c35898ad62d633943123274c708f0912945714311e4e49512b05b1e4a70b587919c9f1352862ee959232722129490ea58638a59272549693906092a8a872a520634c4544938295232642651550c4c52d272099455291e40f68a9291274648f832aa8a869193925a43ab20ad14a26c15c9907b136478a1a96638a18572ec26d57147246538a3891a964ac6712b2a62eca395e14b25609d3d4629324d45988a9365c8b195a29c4aca99472bc874f428e4585c89393207b21c4c96b2454309d54c26248c9d08739494a961224c45dd274acbf)
(br 147
(k 8 16 0x26a13a2ac4caf21568a85d98a2569d872a9a4a4568c71762d8830531dc1724e8ce1162ec8f08f116558558339065786284ca9a15e4e895a2a242948358af12a5586210e2bc21c4c8ce54c21d772fd7b0a698a264344e51794d494a7215622a5d88a8672bc0aa4d4ba9155248488a932135185390612f24a94222a14229c830af2ac269821160ce578993143949a94a2e827433966294538910b61295ccbb04e98211e528a720c19caf0bb18227458c2b91611e579560831164e97e8689c93b17952cad82cce550c08b2ace52a652c8315e1ca33841868a7224450c871722ce9daaa0992baa1941272568ba94d1ca2322743cb2a2820af2754d26422c5795615950d3b14d13a5282e5594a422cc551d23)
(br 99
(k 8 17 0x58c5bd3b05dade5ed1311f50c534949422944c8a711695895a7223e4e4ad0508d62723085c52b2728a9291293944ea5e30647c2946b4ec21c4e85291e22c3949b44d4b04a52f23c22c8714ec385689d9420992629e89da42958d093d13ab189e82ea3ea98a391f15aa58848508995e4578c127a0c2264ad043af6434a393a899062e60ce4a44ea962728a93d096ade898508a712f4e4a689921a274949432f6a38ab86725e9d84583d97614358c1ed6f4eca9840a968f8b61470a51e472af21ca5751913d2325753b042aaa5c84eca59594f45e46113a4c8568a59ca949390872b22b2b892945523)
(k 9 18 0xb584e51326a4f49491f21d670ee23e1e29196b51c0dd771472720c115d1f55c0ee2f627c6751ca19234ac4d451d1f2861572ac4ecaa96e14716955cab16e959434842ad590528b91835ec5585d05c9564f93955c272abb0e2ae12b51c9d8eeb7a265d85b8439572a64ecab16b0913148f9551322542846083c56b14e418b74852b055a762ec330a3aa254c5b2862625f82ac988adab22d96b0ab2869d815a569183592315716c20c55c5b4ec64c2d9560ae45819d570ae2765b8875ec1564e5570670a52dc19d4720cbb44caf16327630e2d8ab87d14712d2a2ab8e518211aac8ee13d29ca481dc7d2b2a3b0e55a5e14710629c5c44c84fa8e5b94352c18d264a692952c4aaae14e2ae296339065dd870990bb9321e2a393a2e450cab9225f82ae254bb13e558a51321ca428910ab1222748705b0a490e4c4ab61c0b92749f19c52c3984e93e2ec9c96e04291527c264439e22ac3993a2e40f63384e93e1dc529225fa5e05bd4b59ca38508ad13c27c55b0e4384f84fa96ab823c87286578a589a8a5a7aab855a5e2969593b1dd1f04e90e1431264395e286a592f15a3949590e20c4f88b11e2a650caf61c15e4386e1392bc570ce2762f2a192b0af4e4a70a11822645c452c994bcb715909d1791e49e90e27a5593b29a182948529295744845f9722ba19c5752f2de2aaa59324e54709c94e14e9d84e47b09d1ccb71475342a2578b713a4c83d54327246447ce51395549e90e14d15a7293908751c574f51515543d53d19d6748ceb))))
(br 93
(br 137
(k 8 15 0x139121256a691f25e2de35c9789f4ec9382724c495a8e0849395a5474ec4ec5a8a535d6f30e12123eac85aa3229a9caae16960ca195349c564205092324e44f4c515747d1720c1ec9c931232a391f53431c6285b4aeadea397f17347d3b30e2e60ba4e44fad2ab8a3a4e276978408a113e3c46289d45c5b02ba9d93d26ab794d14a27a8b847a5e6b84084f9e211a9c96f13a11e5ca8e6984bc8bab62f25a49c89eb0627d5706ba7627a8b92713d55c4b55326a26a4f54d13e12756d395bc142a9863a768f835c511021742baa20812e48696905f27c2d4b4a122b23149aa8229a5744fa3226a2d53951cab)
(k 9 17 0xcc28ea1a1e28e4648b9290c52724644ed312528f84e54312d40c47ca8a764a50f13b18a0513049d0ab28c948a197209d254d149d5925621e25a5c49c863a3e4a5430af2868b95b094a3e758b790f22e2aa2b215d565311e287b0652454c78a324a53b0585312325253b40c0712450929a52494a562520e62d4694d426c204a315d4a443d830a19a68b887a760d645c959561460d62d50f4d4b94f445c948a4a0603356424eada76276959831574a57309896d292c58abaa6759630eb22a938ee23e4f5170adac63ba2e4f4a885f28e9583e9ae1472a24ac9e92d40cad94e1631ca2783b92b55c2ae23d5b18a5248fa2e27c2624f55729c56c8ca4e9d84e8951426395617227c4f494ae63454304787328619c9d94e08f13c23c29d3b2a609e55ac66b8528ab14e2e87893e69a5e14d03ea52535570b75ed2b2de1169389392b3ac2e297a061275ac29c2bd2750c49c4f4c716e51c1cca72ae9d84d84ea768b894a5e276818b62ae21249d6b2c634e0ad2844a52b1a2a3a8612b2851f094a4e28e0c14a52b5bc50d5718a16ea893d16f18258c638b78b75cd1f4ec27a5556f0a1584524f12528b90609dae65052715127a56c5ad1f5bc276b483ea924f48faae0b78a650451a564b54701dc7d4ac49d5b1575252f13d45c49c15e31d1f5ac9e847a2e4bceb1491495444ed3d40cab14313b0d74bc4f2060ee28627a5613d14ea1a2e25645caf34d21))
(br 98
(k 9 18 0x10f5a422c1cc43aa60ba28c4392f2ad2b05aa7216a348a305d11e848ee2fa0ce1462c87b2744790d1591ad27a1685ccb0ab2be88697e3492207315921a2c9221241174349129a4f4692942945a85aa922ac534491491640ee6988b5a48114b0650b74aca316f44c2dd3d12328c48d3d1162c8e524e07d4ad4921c2464f97e2de13a9e91e09e93a16c39ade0b21c52b11640842451d2d28c4ac8b0a711e1dcd30a32745bc5395b25611628c773941dc4e97e1a69e9560284772ac2ad2328c13d21239a5687851a0614640c5b06b88713a2ad3d07728cd30770a334c2448f09e9a61565190335c43cb705b9464eae612b2746997ea9823e48d7328c51c5cc7740c28c2093a13e2dc4a84f946458a38a4a4e5fa1a4c84c8a512b13b43c2fd271424e86d0bf03992710e4c93a4584ac9e93242834c9e8d621c811ca2bc12f2642652750c8784ca4621e52d2b28d2908309f04f96a348a493a40827c5b8bf10eac8a31644ac5192125e50856d7d17d52452922292bc8504958b696121aa68d2484102b687d52569034a9a244be8454e421e9e8bf256295293c414a498870592642069586b0b613d21d0f0f60fa1491952b051a5649c8727c9d12b06910e4e8a11b44ac5190f21421a4aca493221c2284c89e85b8ca3493a4588105090214b43c1948b27c22c4f95613e246398b98ce13d21d0f264144a32d440c204b50731290ce2048724210ea48908671dd2b17d292534408a4a5e4b486840a426b814695a921ae90aaa059292be94d4e44ac524368959029e93b43cd313d2922fa3284f8a886d6645f5491441dd0d14b1a616c9d86990e13c81244b9)
(br 83
(br 138
(k 8 15 0x6b2043d42b92111a959422b443cd31ac5f8878f22924e8a32e448cc14a434c5d0958408f243c175470594bc9c8c605511a508c14a57109107320423c558ba13aac8b90ab4e42052912b0e6256819274bc4e4274b90f21362ac7590228694a46438b1895894a4650c27d272742e8c106734c284af45c19c6d0ce11e3c89595e2541e52f067274a12b211e2849127a2b427c34c730ad13e1a6318f21a619d1703990e4f49090a0d6638ab2e42b421c398ab2743589488f0e63c8948fa0732ac5d3046907321e40c2869aa2e2069784d4a593d1cd2b12f4a41a61a6429721a655929048972518af18e9c92705f92f4ac5a44ad492864e48f92f24e29294a9640c9f1392864ac5655512b5d44e4ac9514bc5444ad0f16e9e92948c99)
(k 9 17 0xba12f25663942244284f102e89921a7285849f1723c44850d5547a88694ac685253531a9c829461132918654818ab64c50893881a1a9f869cd331656d2f0eb50c60ca5a1e1722ac7a8aa91926452a46bc85bc789821e225655932246264b9055a464aca52720a1246b08ba1ca5549aa1aa889592f24e262918919430a5465512421035d54905bc8d52427c31a6211a1a5215542461e222aaa122528ca92a9684ed190eb2fc9185fa5e1325189543421aa586113121a9384f92b40d35274174214978b78ba9d81eab79350ba5853b0c751d0f05d1728b85289d94b2562c2ab863a5ec88ab40c43cf10a1a762dc2c29da061564ac9da5e13117f2aed396f4ec4ed711314d50f0b39d61d6b784e94b43c5bcaf45c730b9276122558818b9564276ac98e1068c8cc93b1563d49906513b2e4664bc8caab23d4a1932b784c9e2918638f11ea9ca7a27234c4e875a461cc1cc34c264735e44ad3d24e43c27a4c94626a1464393b5444ec4288ba9649c9d2e42aca589594b1563084ca7a2ea2ba9ea762460f24c93a638918baaba34cf518e2ea2949d1752922e452a7a13a728b984ead29aa7624652c2464e90eb582b287a761ec4eceb08752d831552a250ca593b15526a9c8a58a35244e5591771515ac59c878c715e9d89595a2d66ba7a4c809a479d62764f49193a34d170830e652c30427c9d173244eb13948c4f4d32ad6f0a89822e452a1a8f82425c93a1e2638af0698a324e5c849cb918e2bca54d42463c90d13e4285689ea762fc2fd270eb12334c4ac19c79274a509e8794d448caf1462146526410a9594211f4e4568be9511424d49ea561ae15b4bd2b0eb45c730d325e4ac9f0a3099142368a5902485233d42b49593d21a60823e759432564b59118209b3045f8a54342bd3939529))
(br 78
(br 138
(k 8 16 0x5086b14625687a522b44888b856a522c8438f2172352a889e92f5e413d58d7948c4ad6902290f4f55924e2f25f4b895955417295a5216d27a22a921220871ccb90fa49d3526426aa487926217d5545552b1434a44a54907d4d499131131524ab27c554664aa9324c452c245ad5242444cafa0b21062fc99122286be9310911e5590244878da1653d17d554a485254349c2daa493d2aa2652b2625c85c8f52c256427d49262948a20af0b22444f8d64f9725692b0f15842656913d43c13eb6a922f2aa891142438478451e45841e4aca622b2aa84fa42be88f9430b70f65c85c93e2ac5cc7d07314b4aca14d4244951a405b2962fc675ec398aa92b0e62f69e8a30b92fd0f04c8b34f4aaa460ab264408c120c1729497122e2ac1acc11792925549927c2e45f8a115e27c194992448d)
(k 9 15 0x56c91afa2fa8b8a5028ca525eb694d099435470a516d2b42954721aca827c4cafa067264a521426450c5089782856948450d495f4f51215352b12b43c1d613155cad850aee51d4b4ac879274d44bc20c598478d6a585690e53451851a1a7284ac878ad31c2aa818f5081932528528959ea5554b1470f543c40c2ac8531c2bc2148f45c315ec524061264830990d25688b8d31164890f52c08f21c9108f2b5032d40c44bc8196a43c4d4aaa567893215ca386506728e21d030b95d4344948c212b28ea590f3d40992ce7a90e2dc1644891e1ea599e2132059664a51020b25c8d1214244950489322e55548c48c24448cad0ae0ce81ace1552ce43a1e4ac21e4788797eab88c8ad0ad48c2e52b2dc5544ad0f0b70b71ad4b10f2aea18b310f1064789590f2bd171cd3d1170b796a24645872946438534b512a15c9f12316a16a7298e2562b44f96e5b4aaa4620c388918831e45342655527c2b4811422aa5c90a11e1ca428b70d310a4f8914342444c84396a0a69ca4c84196a204438d131c2645a96e1322450d18412b48c419175bc5dd3f14b0419d68b91e11659d0f12b21e15caf11715e0eb45d4b0eb23d5709f0b91429589a95a5b8e615e3942bcb510f16a2b44648323c5648712b29aaa8558a996a9a82d84185b1ac4ec9595e28c0ca949164f88c85711927d0d49d1f))
(k 8 15 0x1ca2b42945a98e16f43d3b4f42545988f1843ad5107918e4080f65298e07734c578a32d44ac7354c9910f2a634c22c20d3b1d64acc728434c9f8af0734ec1cd0f2442944e4a143408748ca315912b15a279a655c5445aa7e31c5650f08798e09916a63a562442d44ac9934c30e958438b75bc8794612b31ceb4f4b91350a50a528d5d0e64e44088d34c17e5290f14642895a9213e28d352e425e2fc4d4398f228ca50fa1b4428919393d4990f50f528c9a95a0369ea1f52f0be9ea31d210d32569a94225e72a52095344488338bf0399a619c5dca31dc4f48f92b2dc1dc5ba5e31c9914321e40c2c65a8d10d31465c8a14ac146ad8b60b931c54cb594743c9b09ea460fa9791f3ac870a318e142484638af4ac878ad850a5691a5216a15a6884d8eb2e434ca10a115e488a39532c65650f45d15)))))))
(br 117
(br 139
(k 9 21 0x2324f412952c8686691e4f85098e2664bc97086b1a4f53b09d93d1422726691e55d2347c18e2e4484d347d1503393e0a14a4c582cccd11f52c9f27aab91b2de2dc2529e95e0970ee8f8b32a634c25c598d34552f4ac4bc4549496612f25d1f56c12f1ac9f1550d34bd150671069993d0832bc0fc06b2d44a92955c4bc1ad5729639856a2a2149f09f0f616ab392926a296ba95927c465330aa93e91aae256978be1062ac9792e2564bc4b8832bd1f043906ad82dd3f22a47c9e8a5a5e12f47cc709f2bc4ac4648f93e254972cc03c88748cb547c4b95b07923e4191e4e817c4ba3e0f62524345991925c8312f2dc5547293923c3c407e2bc8347c20c6b11f2cc0d69796e9596227612f27a958ee62c358ab8af13b23c83038a5e12e8f8b756cbb0670b70b70b75bc9fa6627e9e93a47c8a84653909d12b51c24458ab68a95e0692843c92e0971824a49f09724427ca116225615a588972dc9332c11eaa85fd5b2e60b719a6584194756d3f096afe4e491ace9e84f42069f93a25ccb13d59c5f063c7a84a93a4fd3323c94827a4795a3945dab62664e4b34642664793925213aa3a1a09ea32b288c8ba4e49189199611b5549e9233d48695e08319d2b05249cace8c92922a51c3d4cb2aa1a608aa8ecf92952c4a48706999abf86392a9588c8cd2562550d27c13d272a5933106ab8aba4608f2464d49c89aaaab789598e43455cb69354a5b312364c4ecb988ca72524b49555fc274d31471ec5645649fae62ca5a549256276aa94701eab793f2048f52c2544c89116212a4e8b92522965591955c2b09193a1229e891a1a16c48d2912b25ccb47ca7)
(br 143
(br 99
(k 9 19 0x2ce5ccca88a932aa94909db2aac869c9d97f25e21d692dea18ba9552ca59c97a1213a4a49eaae10a29450d211352642d248d4710115c9509527c24c5d90e1c62cd2f57428e4bc930a148c4aca512e52ce314b12b4bc9d92612634c38d2312ea38b22ca29621ce3246454ad14b0a1a769589c866932568970992aca70a3a1a48c21c9195a4e82957910d2464e85784c95a29d65182182949ca2aa5242553514b4ac9c85687727224c47a461655249aa5e8085249d1561728484e9425db3e11a08d554a696510a508a488a8d2568508f20d22ec5683c8ad144949721152845d07a95a194468e53044d09f1271721e49d10618220c1e4e524c106499422724a5010a50a58cd5ccac9260f24e8ad264284bb2d41492b415e9c9090f24a83b9262882f8a70da5d48d0950ab1a42ae4546921c1c6a496529a4f42bc9fa72176848ba2722bca50714a4a11290ad12f27c792e40872744a88d52c38c7324e0ba5398210613924c24c8315ab283089529c555351652721c89c8ac94e3343349325e14e9aaf21c64bc66a522b28a84a8a508b5645648725e8089a8d115a21c2b52f274995ac2845c8ab0a129c8a813c9312e1664389493b29c1424993b14e41a5614713221c830b24e84653d22a13221c9d13d48cad1232ec4a42649d3945b4528992924d425e948ab14953429c990ad17643aca1a68a84d4c10e22649d27c81)
(br 95
(k 8 18 0x4b89d2b22ac8c92a2cc1a43c91612b2ba72845a1a11e9f89c966948858958e50569494ace321c9a90d05713529cab0ab1c65284652b21a3945996209508f27c8722a2329393a488388b102b93a288478b121cd104e93e25c3b84b9165c85457108709751c5ad575cca193e272aa88d89e9a82529a93a21445442ae22545909527e2155d09f1c63b8236938874d48b13525213e45a922522a24e8e308722c5191b25e14646c771572364aa561652145a8404772bc4e84e88527c5c49707722d0d09aa524e438d2b1152522d54906b0ee8696607a2364344b1352021729c8b22d61e49f34499)
(k 9 22 0x2cd514eca19c627486851d2b2de1dc4e91b21a1ca9490610e2eca395634c554558d315c38c9584a89d9393943953f21c55c2567190e1561c643ace68859c729c64ac7721a9180914645d38c658b507190e4e8588d146c48458a1a0ba0e3174e511b2d4869322ac22d2925c2e423c55cad172a58830288ee4ec1571cd4d0a3951534572e4146a3a1a07e4349724c12b1eaa38c123249a522768a8418958d124e1dc4ba1a0f5265294045589d94311e0fa6892b19625641ade4a48701ccc121d210ab22a1cc4b82faae2cd2f08108311e1c499172244790ab25425243a8e22a3583c8a3a563d4908ab92a2ac194a30419822ac8712112a2acd115c2b4435690b920c4ed7312b52c435192522ad2727421c28c3452f0e62047707127428cb90974a43583ba4e1572ac8f2ec1323945249113aab85c4a592955d730e510ec38458af172418132ab8a58ee9582b8773448682bc770775444393b13ab3a4609d122438214bb1dcab0a88cd2729197316b14955cab0791221ca4289d52d4703c8e2254488489560e24383c85719a4c85089914a2e8489964b9c64f840472ad21ea484832320ad04f9ea688a8a7e47ade1a22b25451943413e8a95509f21aa8895a7a21a588aaa365c85986889a94b27ca488112ab790d2740b26888c92b46c166958669a28685188d9627289182d9ca4a850d0d27c3447a90d1ca2549191e1ca28c6890d0b790d544aa84354b5249a8d64e82968aa9209f454728a35449a8952049912126a26a72827c8329627e9192b5bc27c418d10b3a76a593d23646491891a564e90e15a2d6091255732369a91927a1020ee5d8b993e9089a89aa924f49f83b87b51c9c8304772ec2049f344404b30952924e49aa1a5584ac3d5212043d44fd590b2a56a587aa424f87a9011734d44d52b2cc2c42145887910e4c8c1146484e54a4a7)))
(br 147
(k 9 17 0x868a6a625b9211a210e418ab0e513b29280821c394ab13ce32722324e4aa89da92b98b996ec784394b1661ca2cd8f16e14e20c55a1a40d7f0e50994640ae868b70a756d0b2561792e64aca751d3f155167464988b34bc16634421a4844a94eaa85b9ca2ec9791e4ac97095a020994ac4ccb327413f26543080a76b981ca9fa32948ab09909915680880af22764396f2ca2c28c82ad492864c44ec55a3299ace24252c41a56538959764f859c52c48cb390e71a5e29c202b384054b21a5244ec9726271814d7f1231c65cd6f0d6246538bb50c09a7190114e50c8323c50c48c8f0a1a024193e1764048a814e4fa8e41a56638868e30b10e5274391e2404478b314908f4646b04ea025391528638c5252b2440a24e9a206b4045988f2861c68c8f12c4870392e426a718b2a86554a48b39351791974d5470e34e451d494344ad1509c9c68c80ce3b88b4344348f0b312a7184eade2aa5251b4049910d08b10e5884888729c1a44c93a1c62c51909113a14a3885990e8095613e08b27d0d1434e413286a022864c4e54a4bf)
(k 9 18 0x14343448c2444ca8e11b26495aca1228584c8795443c48590e53821c911563c468a7a03c93253a521a212a2ce21a48a1629c5b89ea56a59290872144a4b90aa9652142ca429353443088b0855bc9912b13d156689291cc4ac598b88691564649f12b4cc21c95a3678899895aae2569e8544990e65389a90e8193a03491946c8192b21c43446d3512a4c89c9351ca558958b34a4b104e84393b14b4a44e8d62ed2b0339a21e45c84a93218c106ab90e1069482649d4ece303383ca524852b29c50c4c49692112e71a162fe818419011260a1a7248494a464ec48c8338c4ec4c94e22a59d1b206578918a596f2462961424989893b20c24cb34a52b12327a14a4eca38994aca71430854ec4c852ce52cd0b4fc0a759d0b0a748c8f31c15d4a48a89d12910e698d61532dd2312e01429593a3054b2dc0431dc871260fa5549e9310992e24c4b3a565b82646710e1ca5c49896e4784987716e4fa462ace3025438c69aee4c49d96e9588f15625d5b12308723d430930c138c4e95b0b709916e4e90b0732c4970b62acb309d11b13a5989197624c17f23d431ac25c770528d613212e8a93d0b94a4930772ec5fc6993a12e59a560e22861c56716715e24c3d92a1dc5c856a62139264a11311534f4a191e0ce4ac3444c9ca1421664989912323cc125a05348c9d52c23c4642bc4e8ad142438565192652361c2fe4983ba462bc5b38cc70959352064c84a9a21ac206559150d146c788165011152064c8f10f14f4870959324cc970992dc9d0a4a362de3449d06710e5584f9e21565ca162ca50cb69532924649893e51c9d0b3404908e517294810e478732564a8632060f2688134872cc156688489663384a8959a22cc7292e097395292c413e21c264cd10a0b24ea56524274338774d44acaf24215e2744892a15e0ee48885394e32fd2f))))
(br 113
(br 135
(br 148
(k 7 12 0x14d2c49710e58c51c5f85dd2b52c979592a65242643c9490a758c4bc9a95e6693e0ce25c588a6aa618213eb18578c14c53514e26254ca4a2a14e4d4a52cc4f4b895d25647c26454ca5ae24ac15c508f1132ae8358f1204a50995244c45eca58a513eb18a99474f466a6a2968a98e1495645689388730426498919294d91663141e4c10c10f256a9614a27c579492564c52f17e20229648d312c4e5)
(br 166
(k 8 16 0xb1aae23e4f93124e13e4b80955ad5715c10a5549525c3389c8732a24a9232bc5c90e10e2c44a90212a3d4989632964fa5626a4c44ac6693e23d5d08712b12b13d19a4a8b1ace4395e49c47827d2b25d5312725627cac84f9353354903588f19c4f82366292222c2ce958c52365790e2ba15d4ad0b23650c4ad4b2660baa984e93e4b9662ce0ce244b10950832c48b16612a4f89390e2bc3144ac60898ab20e24c9622864a92e7289c850a12214528598a49352e45785789d3042c63954b2946b06b564524284af0f61442bcd91024a826a5c93a1725984083293a2541acb33041ac4e8c12bc8713d06914a4a84a8c227419452852a562e9322120994249a94a58c598358808d94acaf334c7)
(br 184
(k 9 14 0x59c455331772d65fd2b0b3a629a8988d1097395470a115e3383c49d11a294bf1090b5ada59d2b08d3453516662d4b2665bd1509d3944d45994a988609ea08d344244608813955929c16b4c48da964b49c9530408f1294204c108f2742947a9429786084e4f52843348514b2b24e8578a11e252a8663827c9102bc69244c504092a314729b215e688728810e529c18e5249a92b1648492a608579591023d42050927426aa4939057a727a87a90250850d5916526a9e92b19a3d4544a1a124690e11e27c5784a9a216613e628c11761764e81ccb313e4e40724a9a2394af21c2fc5984884f8599222052b31410a4e9ca3042bcd119c13a578478bf1822745788739547131052a625554309d4b44c44c4a552c25e52c8a9a2a48579821b29c98e2884f51b2ba13e4d4638a509aace3344553d2bc26a4f52f1432928d897a321cc9a93d4bcb58674aca758caa88aa720c74e450d3313315150ca59394ad0909aaaa52c46d472a65744ac538a3a6a9e8aa9ca27a4bca3a9209ea56454af1669c9ea0caaba9e89e863a46a99392924cc4bc999393442a22751912e48ce556499)
(k 9 17 0x11609d2fc508ce13519caf0d10d11ca5787297e2b8b384aa6a50c598ae947394a70a58b7a86988a3a361ca8c84c4d12a69e92e0f249c0f2a39674c4968365314d454c30eae96726aa18aea969e85396727254caea5e6384597b1632ae0baa397724e9a8b7859d3d4bc9392d10123e4f4a1a6a0b94d497aba1422b4a5a726389e8aca5a25eaa8b191f4d48c9a225e4b48f88fa8e728b58bb58ccd5aca593e2c69784f9022722d6848b5a924a83d4ac927256a49392465985989794927cb2aba15e1b23044b93611658c22c9709f2ec97a56a98a99490650ad30450aca2929585c9655742aa9595d0b3524275192362ba52d2f3d44e49595d454c712d2aa23e2ca60a924f48c89c9592fa4a856436a5e524144af12a428b1857a5e28693a2a6884b48d91f51c9788fa922924bd2b395a713d13d5741ea555674bc2ba9e92d50c5754b0a1a5a19a9e95d22a25aaa9a2286344a5897aba5985ac97aa22ca96884a7a958a88b3a5a7282e52b15711f58c2d2b1ace2cebb8e606958c9593e1b22e82ea4e9ab2a438bb9592a622a22aa4858ca722a4e56515d294c706516648c8b0a995e2725548c94912f29c8a98e4a83389711f2866393e08512a93866a2a13d57449d4958c08b1956512aac9a21515ac9c88aa924f4594a4b1e1575944f549191554a5aee18e9184b84b8ae2fc63aa618f29c29c4f8ce31d2f4ac52c958488c54bc4255114b25e50c2968ca4e48d591471272b297923554e51190bc9594bc4bcb2aba15d302b38b348c15915eb3a46bda7a2860e4e513315d4bd510bbb025549794b2325a419c5795712f5944b884ad629691aa2958ae84f84fa5622d5528e13eab827d690aaad2578b498e6641ec6694b2ce45453af2b18bc96949d3565413931c4f5672a68f82ceb198e54d2f0aea3293851d1939446c7a82fd551634f52f0b595e31c4ba3e49d3560c99))))
(br 143
(br 99
(k 8 18 0xe658d3b06d2ec264252b29492b49c9490da2889905114c1547316350c9f1430e6598288b31dc28e3950b04a98213e2a84f93a3590e24e50c8b05b85ba8e2652b060966274e50e52565284ac592e42dc5293e4980ac2b9491324f8c1116aca9623613e0d6264b71291325689309313a509021422dc568d91343045c8439421724c89d89927c27c9dae602895a1581589f2e54b5ac83020cb71722cc5290210b11610e399024ecad0b71662ca144ad1349c84e8b9077284529762d8418a510b0b916e41aca0ba5d84c8b713a7283653b113264335292b28682dc831cc12a2e43f1420e2948830b921c26a5c9324f92e19a5749c8aba26157535310932729e8ae96516555c5dab228e4f5751432b25d53b1574545644f85b8a551c569391314ac24c9d9ca09f5654352c5c49d9390e552c21c9ca561ca5d84c909139565555bd23)
(k 9 20 0xa98da4183690e0be9187b09910d20c29a5752714b59465931394998b29764b87282464097649ca585da1aa98b61a22ec730588a12ec0f65d9571322d94b04c9068d816cbb49c7712b15a46cb302b92b5ac4d53312a21d2b11632c0fa5659715921666d572ac5645ba764b855839a66db855c9493b21622c972461b842c9d92e21c4f15526622c91b2608b05695b0e0ab4ac5cd335bc20d631471b21092ac9488b1434ac970972762ac25c872743342b8a989db2e4b898ace2565ba6614325c5b9caa582661f92925c4382e55707725c4d4872ac1b44386692ec3818a43ade2b2aba462260da3596e5d93e0e62747284c82752709d4ac55ce521c51cb5a3614b3642c4e51dc8b0734cc1164184ac992664f84c971244c18a392b24e46d291291b27292e5f825c9d89f1761d84b95611b5a426a9daaa16c558ee2ae9189d9632cc39404297622cab55c770a995650c2ad2b21c58c8da8e13e2561b24f90e418144830832c617e8d90e265550abaa62629593b07350c6589596f17632c9daaa0e60e6174164995551b2664b8a69490bf1ca46c8713e29246c9709713259858c873451904f8b31ca272958ae5bc3ba46b584ac9909ca561763ba464ec48c95895a36a3829a95a46c388d92b0ab9a22cc72a464383b96e0872ec4343993b28e959331962449704ac9513948468aae4cc48956cf83c89aa262e284843513264b18599634ec4ac4a49716d252a3861d292a6a694912916321c4c9134d44ad2f04393e30e4ba76b484f8a4aae2ae5d8ac88758cab025245aae50ce5155157212b693b4ac3953321a9180ba48949095304870871753349904ed2b1747292e071177244772942ea7290d2dc2944ac952c519544af))
(br 147
(k 8 18 0xee48c2d81222754b2761985b29c16c8086b0b79ca0f2808ee1ec52c8094321c434a1a76638729562a631cbb0e50918832ed530c61623b89489e2cc2944c93aa58ac96613a13a598a54049c8a58991e2524ad0bda46b984d872a161ec9714b27646c83043a260da91976638ab11b12342c418858858c64b872956272598bb29c3943c8559234bc1ca858c63384185349912e20d8f22c8f04d48315548d1b1232664a41dd3b28618ccb2f62ec558588d10504d1594629551834d41dc68a8e29a958b39472b64bce544c434aa88690a45456c44d7b0771564ec65ace72a4625e598ce5788591b04ba5224415a458771664389a08722cab09715e4c851c4ba564d422c629493948683b89724659b3e10d2ccaa859a6a26a4345c8b322c2cd5d09d1722cd490b112228e1629190e10e4bc91b2a08b46d830d94a4e519cbf)
(k 9 17 0x434334af2960cd0792423356f1442ae4f827d434248704f5595bc50caca124c852a5215711e50d6f4ec4244653b0cd4c58f066a365ec67d3b0ce1e29595e9188693915e4d40a552d0d4c4958ab8af0bb296b78aea769182aa95aae4ec5d87289b52c9f10d46d130ad17b21c23d4d15d26423c9693d67c27a4cb1e2422464f93127a06b6bc91ace13d4b57f52c2d84c49593e46c9742c16c4d8bb1561870adace558c75bcaf16e2b22265d90e4c410eb7ab22564c98e2fc28610d16d5b0994ad6f2bc2bcab48c1566885d83b8c9ace558bf0af23c4f9ca2dc1362d98e1311012ecb70899764ac8717e10e10e5d98e2b2256554ac95e4c85d95691aae58c2642593109926c958ac85b21d4b08089c9ca558899764eca482b68990d292226a39562cc6707289f166b89132dc5382acaf2fd3303385e29c43439426555292bf80fcad0e519d430ad4c421abf8aca921265384c8ee80a9617150c869492624f84c886ab25545654b15950c9e93148c0a540559079292aa9231475a49083054b574b3880ac62aa50c91949394ab91e8588684e8ad1cc244598730a51dc4a97e1ea0e519d3148c5d859859a5617e9090d171344af1230952fc9d94e14a4c42844c8a54045682e8ce11eb283ba5648cc746d2f))))
(br 129
(br 135
(k 9 18 0xa104991e3c8a69b214d21629cb3027d6122a25d5918329ccb0d12fc4cd491551335c45854d3649d0b31ae638b92761b227e4bc22e99ae6ac853a6258c48c9689796645c9988711e45ccd9365ec48c18e9796685ab203ca16b08b906b54c4594b2fc60ca6a62b393b099a624d44ed2d0bfa768b93f35c0a7564789331a429c5b4ac93a3c84cc9d2da8b856517364cb4f41ac2cca5ace35c1224f458d2d276478479b2b084788b94716128e4792732c24e6593e1964b84793621c56445cb38d221c5289929c14eb398e24626a9397e4e84e92711e27a6b8ac8d762c2ed7354d010c713359c1ec4c44fc98ad624e43ace10e4d8bb29c45c5991e11e49c60ca712e27e51ca5a2e6582ceac9174cc9c8a495349c9897e4ec0b5ace51a664f49896329a1769395713d4fc2fe9ea76276439ae8c8a484b8a713e2964f4871632748c8598a73656114926421c9e94925e151265950874d4b9035d3d1465c89e93a3342e49c9494bd3b13b17f2ce2ed4d14d28cb589ea922ba4ed2f09da5eaa85956352cc7029d2f5441ac28cd713d2ed3b14d2ce1329e853aa227aa48bf42c35d333c52b)
(br 139
(k 9 16 0x9f93d05854729cb2848ca703393929c8f4f56717f18f2468c85cc4ba329f84652309727a5395ead8978ad0ab4e44b57f1392ae4f449c9cafe13e18a72ab28c97e23649c31652c9f9560914f472ac22664f549564cb04b559244568bb0a72b22fcb90d14e55506c97e17e9e9ae18a2bc1362728c98a4d54727c969352ae52c32d4715c0ceb98d711e364578d62aa4988c9612aa4e84d54715e4bcbb057a8e588978bb17f11e638af28e52c25d3f1ae12215c498d72fd3d17f17313a29abf93e13eb08b98c50a6ae64b93d4fc26cb08429565f9670bb35c51caf4cc23c3944cc8f1764b845893162364394c52fc4f49f8bf2bd5b44c59c49d5b12f44c6585242ad2f14b4f49cace2fab994e1562cc5388f15909d52ca39964f84792f31c51c58427448d614cc5251b1275a432d3959cb18ac91b0915855b2bc6b845893847a66b09350b0ab226a9393a13323c4e8ab1162ae918ada4ea9852cab4bc49d1b2fd01)
(br 147
(k 8 14 0x4b86c84d8ab0b35cd014bc4f84ba5615559c27655afe0c6ad88715b246868a3a324c88c92b2ac3641f91b4ec2b64ed4723c4ac874fc1964acab2764f89884354910d4e42ac2ad0b4c5674bca718318327626444d3f24227c9708993e2d9ae16b2560d66588b5fc19c6592b59c1968092b1763147711323c274274aa853a7680856490ab64ac32d1351c0ee899622fe56c539761626292e0ab4cca384ed674045da465789584e55b1b21534e4a0a022828593227e2b22f29a957264a0b2a10e539330e52724cc216b0a822ceae89caae266a49531165589882ad3339421ca0953404314d7053ab60a718c9b019d2f59cab0f121d391013344048b60cbf)
(k 9 14 0x27613e2626c84792b4051306b10144caf1312761a61ac19c4ecad23c80ace5382168693d4b42ceb8a46133464e5078a7a9c8ab91b2ceb88a23445884b97213a2c4628cb9b22ae8a895a1627cab4c44ac5593309925d131232722ae54d1321d3f13b31e4844386985fc974ec989332421a61768c89315a8983e889a66b9a8e12113221d470aba42958b994625624ca99331011ad1327c136a98b910e22c10e789774ac4d51b2fc10e13225a698974f4a722a1a64c4244953144cc264c52fc14a1165a8bf1471324b8a393e6295344c1825388d9322664649893d236528bf0bf27c14ac1843a765c9b29f9ae25a564565470951328093b2ce33843a7a51c1e443a020ce9d84b9269582ad2b04f46c8ceb390158cac9360972ae5d84e4d9176a384b9260ab2ec4b49d20224c4049f1ad1313b0a712e48d672e64784f51b1591ac9189886995558c54469a7648c5a44353b25d2b04ea022b2544b12663145d835833a7a4043443ba6631451cbb2ac51cb38689622ecd344c09d92e898ab4f48f2bc19c1e50112615a4050b15e06cace6391321c31cb991e2021265793325c4f8404c72564ec404ab29cb310d0aa94e404858ab4f4c58f14f46759ca484e5010b88ee2ce53a1686ab215695859c68957077365710af29cd91462142c4c52922bc2c4518ee0a74fd0b2ad311732ce4ac9709e90b564870970430ce16d570995ac1dd2b2662ad132fd2f))))
(br 107
(br 133
(k 9 18 0x17e0b923d2108f2662ed0d06991e242558b921a4f8358532862264b49091e2acc713d13d2ac22c898958c71cc9f0c72262d84ac9493e48427d1325d5710d06ca1a47847a02282535130ab16651c3650d2fc44c5fa4217e18a2fc974ad270f50974ac2b49d9430c71822e469a56908b495744c236435551a65f8458c74f51f06ca361ca2924c9292765256f16f2ecaba5618e1092d4775044ec55d2b19416abe9ea0c746d3d136172132869292fc9709389d89946c5a52925c1324998ed785d9512664d4176b491b18ea393b040a92c893d04346b12b314990e536427a4c98e2ec21a358a497636472922a085d8339222de5c9011b2be95616f2ac948478d914e1424992d31c13e2052b4842d45283c95a256489ca434d34bc50c9384ca6618e988b3863a6a0b54a45c8a198e59a7a2862544d45dcb18bb4a4b08951631672ee3398e9ea5612a4c49385989d98e9eb0613131caa9572a20bdaba639291729e85985556f2d2574c70c74a54913d09927a364a498e2cc4f4b94d415a1ea63a92252959ca978958949720d959cb32fd0f)
(br 139
(k 9 16 0x2de1829489d92219c3051509591f13e698e621e9f84292b21e39426a6998205b21eb98bf1cd330c3a3e1a69f869ac619c8791613d0a147d2b2761423051531c1cc8784ec7891543c938b98e616cc10e52142ea9d8aa95d4bcb184189ea1e8d89ea4213d43c90a866384e52b136aaa5e4cc9f94328e10e4ec8da7a484d329c0734643c96a0698d62524ed0f11614a9391b2d4294c726414a4d8d30a52d423c770c73d4a10a194e27a4bc7322a49c899828089385291b0ce4888d8912143950f0830a19134fc44c9392120c8b0b3a5650c2553325e878408a391f22cab13d081116438952428d84892708b43c8d97e5a82ac9909f244508a51720d610aa1842a361ec8113d25e3384f87b11b1724384f8772ac27c9b09f284b50911b44f45f91311f4844a46722cd33142b6558ad0811422a64cc4248108f13346ca19222329da1e11b21c2364391e44cb905caaa5947a8953053d05696944d1f13b2b62b6a088d93315610eada920ab2928c8ad8a54f42d287a56a985dd2b55456c5094921e2d884a862765249e9432a60a721e4090e69a5e2261422ac60a7a50c14ab48ab47d212ec0a74ac4f84792b2ac14e2e447ae64884c8ee4652f17310f1569592a1564542ac850452642ac9513b1569a84c9669e89a8214ab24e31c991660b32649112a8983e89109e96e4c8a185cd5d4f45cd5b29c4bc9f0b344cc109f16510a15646d35264bf06721a20423c23c9e94d2142ec9e93f24e1168d8852544fc429325584094e08129c4a92225e4f98a2561a61020d64584092a1023ca1e2ba8f8a691e9e822c59a7e2e68fa2610a43ca18811a69782ad2f0ab17c6988311b2c64784ed5d2ce4fc4f54343c67294d9)
(br 135
(k 9 17 0x3645d94946c1cc5a9324ec28c2faee36455c6c8d606b126bb98a0d621cbb4f45446c89998a4242ec734f415cd9126a992a11f22c172458f124c2dcd92fc0bb2e46c8a498a45a7627a18a29c8a8e63652f4ac0629168d8732c22e478a7abb9672764bc53a569f82651b18212a12a2846289946c2ecf117218a94a5612b22d3f1b429c2ec6c8c094d08b17610e49aee12a2a66cae20ce32caba521163c4628a729232d3b4ac33624d774fd3d06309314e9594615126a5d8d911b4cc8a8c54bc8109794e0d65a91f22a06b2662fd2b0994bc4a897a3650c4f446d3512a9d85289712a555533642765c85dc45a5678929135182978aa845a6a2955312a2525f9265985346c829c6ca3629a95932b384ac994a4254810a6ace3647904eca354c9590e09146cbf0d918a12b5bc80a3613f2928d8652864eca71262a24649890214946ca18a4a6647a5e728528a71262ec9d88da52454958d3869c96a86a99671434fc5349696f4acb18539531768d88db1e2f60995245d25a5745aa761464ec6c8849761768d895a7ebba7a12d23647c9fa7a12e27a2849312d2ed3b10159c54c5da5643815d46cb1b06143365534f41444c92727a54d0122a1494f53b09d9b22a68f9154ac950a51092ec14a9593b12b4a4a705caba30515093095932538539362ec5c89e95312b286ae94a6c85d9352724f40f6a1ac6525014bcc7)
(k 9 17 0x1732ae10e0872445c9564f45088693d1ca9d82ac955442b44190d27221a10d25e3b97231d730908c72856947c23240854d2118e4ec979422f8a385545aade9092725e16a868e523cbb14703ba1a59c599354bc4f85197e21a8fa661022a25c85f93208b1a64f84597e9582652b25425629a5e4ab0ab464993942841029e9722fc84a426285082eca516a2841dc4893d2ad391535a41e4c10544913951912703ba1a2cc7295627c3948f03ba1a3951b11f25e23e5598e4ca021422044b9091721162fc9108b17e4c84f94746427c4b88b12f19d2b1332ca31c6285f9164984584a98a9e82842f272932464c527a1328f8c209114a132558558912e4c518e47c6b4fc25a4cce50ab54c8688d859a7616631c2e28cb062e43f08b54c25c558b921c2b62cd3b63c34c458970c72ad4708b16621cb74fc23c0e247b0611ea3a4e16b27a2ac7727654c28c4c82f95111655863c63a1a4fca9a762dd7347c2946389910a3b8b910d23c488810771c44e43892a21cab0a51561565c8b60a33944ac9918e6986289a92b1ca2e90d1724b84345592e16cb34bc26a1668693223c4889708693251826a599325588d11b1390ba558b312e4a8b92fcd9))))
(br 105
(br 133
(k 9 15 0x13b22627d672de4ac2b427a1f85ba269588993e1294c44a52b21a13213e688b92527a823d4709f1325ba265f8958d156c2fc9893d21a1262fc9da561ca4788696e106ad94e9f81ac4a50d13e9588f02f2ce2fe1f823d552b211e2844caba4b51331c27c9e83598e43458c24cc72924fc3ea565384352b12b05325644d6f21a4f9292fd2f17f15d2fc4bc2d65392f11eb38478a4a565f93e13a27e2564397e17e4f94706709d21c2e44e91b29d670574a7132b391e68825e53a567289489794e53414e3587313227c4588759c4f4538be23cc743c1dc13a4b83b88f2ac52d2927c1dd771311295249593527a2962ad3f11b08352d3b0d121aaa94e31609939441a36a382c46894e27d0f0ad072a36a689d21a2965545550d4ec43c5352b21a5c84f8b79a246c23c3b91b394990728acaca9f935169544a693d12b1ca8782fc9f07aaf27290d52d292dc29aa5894aca574568be1cc292a58d60d65552f1554ad6f14913152c4ca024f428456899094a9651c2d54d1324f48f14c36435901564284a68b514d1ac9d8809563b82ba8789f564a70878d658c958a68a2256948a68ee1591dca59324ec2848793b29c9331d1f)
(br 135
(k 9 17 0x9b0aa95117431d650e68d92308727c4bd1702769ea2e05745c9d899344a71161191329e84d89d1328085fc2e55926c9304c88726c579b21322324f44ea765398e0c72ce4d8ac8c725e538ac92f2749f50c3d42dea3843a7aae8575235644552f31c136638a6a36b38364992762b21395649b2364ecc754c19c28c3598e458364c70c74bca996727ca48438a74fd430b38a71324bd431367291e2664a426c2a64ead66884d8e548c1326888746c13a2c421ca734421d3f50c4c535072ab28b89692926a1eaa392308750c8b06289326c9489d09b54cb593e5f86888b0bba362364ed5310217e4596e1293949d94e2a64a45d8bf2ce2524593e13a16f2723c824ca70be51a7614659d1b0a31acc747c0ce26d1709b21c2aa63d1713a2de4397e0d65342042febb8d61025091f4f420ccd16f2a6978418a62fcb708713a25eb1858cb90234b95bd5529268868a361172056116f2c24f82fc6693e13e43a5210e2ca949172767294e05097f24c6b2de1424048a85289b364292b793a9e835a3e11a26c4991f28c2d63585d06cade4f49c8f228ca709d1b229c5bd2f10121d6731d2b)
(k 8 15 0x9598e13b294558af3645893327220c571622b4ad89f0d64ccb718a1722c48d9a2274b705316e4f84e9ca0e514c358b721c11e394959b26382c4e513e2565b97e9783445b84e52f12f3944198e6c84ea6621a6290159c3447889f23616213a4f84fd1b2a27288b2fc3449789f2425b84388f09c94a2e423d3f13620cd908f1421dcaf0d629611e9ca0227cc751c10d27d3b1161a2c18578ee236a388d97e1394841a25543b8bb4ec28a1a27cb71390ad1064e82748315a8d8569562724d455a0210151c9c92f1acc747c1dc25c5bc9f06c98e9f94b0fc11f52c9e95528e3d97e04ea3e364c713625c4389989f11f1b263a7e21a3c42b97ea180e51ed9f176a183d96a5782f8bb28613b2de4f5391674ccaf19c4e45685f91f51c3652b17618e8089f10117627c9d2dc3942749f15a1acaa8bf16f4ac5d84e84f9765549b4bd17)))
(k 7 15 0x6c91b027cb719c518439130a72264789f25c28e4ac9fb4e0a32ac9f2525fa4e1632ac5f89494e0aaa7eb792e46c29c7347c17eb894d13f23e94825d4d28628c4e89497e9585b92b1829e8cd1629f88f28629a4a56724e0cd59c9f12927e50ca72cc59c525592527289d847ae2276608398b88ce49c9d34423c2044e94e2fc25c5b87e05718d1b095a4e2dc512550f)))))))
(br 91
(br 119
(br 117
(k 8 15 0x25c38c751724d4949231352aa8a9320fa9588b16a1328493a1c60ce1644fa465381324ea5e29c45856a367885988b0869161664c8a708b2747508b1ec29e4e8fa08b53c4b8f221a0f2a9851c9948c4bc6b2d4b104ac754f41e24ad3d1ca27ca70f112312d3c4a72264a54707515915321a34a9614752c9591b2644355d0693c427d1912f1314ac91a525888983a8339329184bc750ae8ce91aaa46c13221d5d14b424a782747d2123982647329d2b0264468751f54107d53c1d428c7d262ae8a7394e315f054c5b1f52f0a74ec255171172ac204468ab1175549aa265d98214229e4c84589927424c2750911526529095a9e51c66d3b13b46c4bc8d88da9e26a8992b2643044ca8271851c95884a5e509766388d89311b4541724a57309316ca9a5644c51c102508930812555f17316c284ab2ecd7)
(br 113
(k 9 17 0x98aae07313b27d4b1568f8398d10a594127639aee1321a2ab91327ca989894b27654d4f4ac29e5c8559ea3055513e434958608b953c3045c8d11569884d8b913e1567a94f58d2f13118353c27c95ac69b853d7728e84858c4e4ab256a392f44c0d1306a58ce424a99372f62ac4b96f47ca314f07d1624f44251331444c9b84552b12e4dd4f3044e51f12b48c12322a3e92b3041f4d950422a60851a5658c55d132642a6136a08ab48c2ac9daae24658855ac61634dc589574acd12bc4ec5042bd2127a958a709da3e6884f51f09da422768fade256b194f42448427684a562126895929e9b89b8a5276978a394d2c609d8faa082847d53c53cd115751c8307529e4b83e89a9a25582553b2c647d0944cbb0529b23941469594b0a384ea764bc3b44c226919360ce4ac569724c85042ee9eaae2e2b7a5654c9c84844853b4ad4f05bc8325a9589b0f64dc9d9632f64e547046ac626e4e44ed472babd95715528e9595347d09073172172a788a91326c4acaf08f95e14289a76136284898af4c44ac728958a11d44ac8f92a849a26381f4bf1290bf264f50bf21c3d49b14f1ea528688bf1369885694f2e428253c734dc25ca784bb1236418e4b89d15e364ad2c60e69b84f5090a78fa4b8d114e5d85284ba124dce50a78f61b24682947d504588a09091844255d0c110931c9914e212689069d8848958b0a763144ad370b383b25c5184b0971762bb362e218a5dae609626c31a96a789886c92b1d41823a89598a84895ac60af4dcbb03c9a2568e617686aee14d2e24ecaf17215a7a86ca620a5a624d8a51414ece548d1b)
(br 137
(k 9 15 0xd70b94e49585a55f12e0d1464ab055a5aac850a725d89c84b91b2ed530bb12f45c9d12b0972ec9c8ad2c446422cc107d07d304991724e4232609760ca4ec2654125e4245f48d8b915548d4f1092725f84989d2a62ac424b94acc554417e458688f128c12b2bc930831166394b098a964ac504c728cc514d2aa4d42c49aa72156c390d0849421366898e5da8e07b5541a24e46b2c430419cb11064e53111e2ac17231c78aaa2c49888f24c3c48488c909344424692722c4bb08d98217e31c9d2cc304d70591721722550927205598ea989da364bc990691725898a9e822d3f2361166385791b15a3446395605692e4984b9762761766390628c9186393912e2ecab0e42121422c55d2ec688f60c75741d4d1236328558578579a2274930932366384f92e12627c5891722c4bc3453127a5daae15a1ec4f8b11a227a62a968f8be87d0b923454c9904c88d2fa428a894709b29e4c898aba3a848c98abaa083a93127647ca3a12aa818e568ea274504991411322aa5c8a08a095a3989d214204b16544241023452f0ab12b26c5715322e4e87b09d234755d413aba9171a25046508b2e20629e93b2ec9f8a093b2a2bd82ccc71469194f5745048105d9095c44095314b504a7a5a06748c4192b08135d7506711f2b46b88b94f13d574bb614a507d04509caf24c84c895ae28490d0b22055313d2728b83490914a2148b87d0992052f052ca516442a82628498ab1622e45041265c9a253c52d172342e4810972742ac352328751049915d29e45ca54d4d9)
(br 141
(k 9 19 0xeaaa8ad1534aca08a7aa20b94c421e98a323d44ca7a2623052912914e848d70399ae0fa29d3108129ea0829e58a622e4d112f0e6849b217215eaa824caf4ac978878589720b12e4978b54ad31053c7d3646884547d264256a98a790f2c4b958c29a6c8b116a29d3d22a1ca948510ea988879724d85c94a0a75742ee9493d2a6a591f0988e63087295d4bc18a498b525d0911f13d4bc538689621822c551155454949ea2de0d68786c93d20c2826c95127a9b8a78a998a9486ca5e16a5751f1371728a8a735ca31091ea0c51b24644c49da3e4184c4d90834f4628b395747d5325eb18b189886c9a25047316a13a36447cb528212a4bcc54252b0d9212314e50a30849b22bc731164345384c96a6b95618231c1823a83a98a26c264f5172aa8265091ea294508b91623385c89da463d48482c4a71264f54f08d0f639a1e0a53645395b18217e588c50f547ce50589ea5681023989e94121c979b230420c9b946454d72cc2829793b1ea4244dc35c8b8a52ba9789b92f4247a93b1cc28cb509da5e8684a4d71514254f1192124a83488d1022b44e84e9173040834249518a21251a9e05792a849a22d53d09b0d2464528f514f4a4b10418f512694815f13c7325eb9868926848425291514bca30a6a1253ca88b11774f563484bb)
(k 9 15 0x9d8932c62c622c22c4b9262bc8d0a3a12518c58c715b58c54463926126ab8a3a7e2764ba5e1320d64c4204c53654107313d2122c65a86c8c525e398688b552cc71091a24e44a95e1a230e4e44b94b42442487172282578a08d92126b946a9815e4b9261ac1ec7315312635d2f0a08b514e978d1212b188313d027ac690890868a7a35849a5e1392bcb193714a58a2e06092a2d4234d90733453d09318320c5296287835c2ad632622fa848ae94a97846a122bcd114a1a442481182142425291629089781f52f1a2988aea12a9845c608d1212398b52729ea565d8b305198a1a23644c80651d47d0d925662a9e1b2689465783e8538d913a2844a4b14c49b04bd5b0a70a753d2b0811a25894d1f4d12ba9589927c3445554f08729c7b15651813e6288528c8b051a624d93b2e41625182828a9462c4539820b928c930589824d828c9b2fcf514b21e08543c58d1510f10aaa86ca725c822cb928263821e22cb927e6c8c729431c0a51ed0f16227cb90b94fca0a7609b11643cc10c14fcf52cd23)))))
(br 117
(br 107
(k 8 16 0x26444c9f0731133344584cd1727c4cd2b24c24d4f12b0734fc9992729c2845388ca6649c4a417c4f93329ca9a5615e898869134055f09f1334ad150409425d899824d4f3042526084a4932e4305174ac5bc8b8af29e4cc4a4999669d8998bb49c4ad2f16c10d1668992f12629c992122662ec8a84094e7885388b97628ca10459265c95605ca1a558499134bc5994f13327cc3a160cd116bba7a256a384ca6645d3f11e2424f8a3895a2e1174fc57a7a4989e9474548984ad154bc4bc8993d21a8589f93d26628e89a0269851ca7886aaa44c99028d0d2942341a42cd272644a98218501172454bf)
(br 139
(k 8 15 0x4a52b1021e49e86693209f3344d8608a12ca8986096611e658cd434978f509f2ccad86689b25e2cd2b16532d290cb12b31c0b2c5972254568b31825553d066972254ad8cb0a119aa78478f21664ca2a49852c51d5b25649895a4612a0f28ca6628e4ad3d08732c2564e48c93212353cad84fa565c99a19a27cb304fa3216627c9d9474ac2853d34ca70ad0cb2664f44ac4accb4a44a4d328415e4bd2b0692b44f97212b34c4791514e4c83982f8a751c44d2b1532544f4a3a9e4bc4784a93e6093a08f09532c26684a26196909420ee26c27a91a9e27a4a52b12329cc12ec4ac22c4ac9f4a49e84f53f4e427d4708111646cad0a39320b3105290754f425295a326083991913d2aa14f48cad8b625c9b1421acbb06915b1594cd1923628e27c4cd2b16694886834a529c9961652b4459721394f42cd190408b357c5385993e4bd2b069232434cb0999e22e51334cb1)
(br 147
(k 9 17 0x27c4354720426c274ac87194a4788094f09738c8a9664c87189c89c90b13938c8a9326384e94e0f2999292842048689504f22c2d48f0919164f9621392844344f962142979760ad07929c9922a2ec8084b84fd0d0fa272478ad22c51c9590204d8f28693f08f44c9593e17922d2112b2024a49c9665899a28e29c554a7a1614e8a8e309f4cc2649d2e440417c9d14e38c3945a9132664788697609e27e44d5f1132d499a021c6728afaaa2f8bb13f2669583e8e516a57caaa5e1994f09b20229c57d332524f829c9f21656c94844c9b0b14ac53a8e38c53c4eca755414e42cb315d14123c1f54f38c5fcaf92f13e53c95a6672a961ca44c26644c8f4042422621a4e52c43948695d4049b07d08f53c9784bce5264e317614f4349094e919821161462aca71294cc0754fc464a713a2662e494a6a4f828ce317509f4d49d2cc5548084d5011994cc53d292744acaa9c64e42745194e868aa8e3075202858a722a4a9320a52cc9a895242464216a38e3266869e203392aa389484c94e4f81d57f0aaa1a27c4aa8e4e82645aaa64cc4cc9a9661324a50d4041563a83c9c67284c5012660fa71a566084f88d0fa06313e5a8f248423c4f87d11a8683d92a132254970950991ca3c84f8fa2824393a13a0c24b8988f213e3e9661ea21c4e84ca8e2e43e85394717291853d2342c0fa2e486a8e42d1315b4a44a44c9661725680d216a1a1f4988b91e48b2c4bf)
(br 151
(k 9 18 0x2645c84783e966588574b515d11e4c93312b07d3d4809552cc2aa4ac809662e5353042e427d3127a164544ad92913527c5a9822b481026c5993e608e315d19a2745a9094ac0f5304809329a92a1823d52112b03eaba2324ad4b38c2ac4ad4b2cce50394aaa564849a9825d88482844ac9938c38cad0f52324c48f27c07d4acaa9324c455438d2b284e51330f52324ac99094aba9c87a8284e31f49f0991c62365893950484966698949151625547183e828d2b26644c994d43c494aba0a3264558f112b2c49512912b16a4a93354c09927c4cd71274265010952c42753509f1dd3f2a62b4992664649484c93e132809390a5162308c115d0c138ca7a561c64fca992b1e4275092cc4aca090915f53d211192524cc2c5012127297e2aa2e44c85a909284c5898afe0ee4044044b92612e4e84097689885889936b38498405311152025092926c25d1353c0934ac9ea122265a8d629e2648a84ea7a4a448cbb21614142c8091559c8f04ca1615a4e50925653cb30a09190b95748094f0874ac9938cc7)
(k 8 13 0x25628e4284ca962527884cc9f2e421a4c8f11562e44ac730950c127c2e48b48ca71ea4c93314a1325a8a70992743084e88b1a44c8855bc4e86114a1cc669391e5010c10c14ac1f49d1132d42e44e8f111e13e39a66075254574b346c51c2cd1b2a604360c4e4a3ab68991613e21c5645c9161163984aa7213672a465881ac9f17112a1ac918ea21c558d3079182598264598ab274668b50d31663c8ee1a613e9084ca524c42651316719a44d2322d0b10106b0af2be4993d276958a596f27409526495a0221a19a4784999694a46048d390ae24c991232850144c29e718988e30e34043c8cd2645ca1a9193f27638c9328448c9d176848285292d4a087189b2652b04994265817215e50a122724c9c61824e4264a1404574564992824253f0e30e32649f0f12ed1351c4d452c558a584589915a1f8ad1d4669350c22f8b9123425130aea2648c8f4fc1ace342cc7)))))
(br 113
(br 143
(br 132
(k 8 14 0xaa89d85d92a2ea5541cca112a2a6578ea0ea25539344314254d10752bc6984a9764f849cb9923252a6828d550c5146b8a622ce2caae9554e42aeaa8bb0955749ca7a14d5545d49f2729b98e29a1567a81ecbb25412a688ea2b44e8254bb2ea28e2ec9baaa1cc1dc3e8c720cc10f52e41d45098a90828c25551262ba8639429b92e3384b92a2744ecaf0871e46984a946b384c8508a534c4e48704b9a6348950c555d4b1551a29084e97e728b896905daaaa88aaa620b893ea9a962e2395651914a49c8595552a69e858ccd98e2aa6989724e5bd3b13912a2fcba94b48d2b)
(k 9 16 0x2ccd32e42fc469462ec1a64f83a9460f26c96212b2cc20c59972434c105da6230412e6ca4e7283051925427c948b928427c5c8629660d24a8e510214d2e29595d155394869b2162254bb09f25652ca10e51ea2cc435130b32e4394af05dab249ca39352564a982a785fcc70b906992b2949198e9d8638b293921caa846cc72e5270c11a65645645298e18e5ca2612719c464699552464e4b30a31627289f09f2fcf50f52961ea9593b0959ea8d87313b2368989594a2562ccb90a312f52c2e51b22615545452a7663a9e12e48caf14b13529693852cc726a5dd6313e236978574868a3a6a8da2648c1ca9b91354c15a5987a8b927c2b44f98e4343d4e542c2cc86956bc9321530a53953124e26e48c4dca5aa6a68ab1272644d4728af2a652c4e4992b21755449e9594653b09f25e2769aa261662424f88ca565ca662c60f22724c8bb56446a4e14444c7515629625c4e513264478518bb27c1764388f0d327d3b1f42261329a82149953452d5509ca26a784b8994ec7d0898ea25442ab22f83649ca262eaac8aa4c426421452c991392ac6713b10e11a55a561194ac970871565684eca327cb913529a29a2469cae20993048c97210a0fa3aab21724385ca623982ac9d8b28ea2b84dc9198e0bb55c774bc4c49194f4ac2b43a85095912a5d92b54c1d4508b91372649f01ea6a25434c565572563a84a8751b4b12bcd1))
(br 147
(k 9 15 0x898598ac90d2ba6385da429192b0588bca261edab2f62ca95aa60c1394305532424342cc609a221226425c51a9a95a1612b09754c870c610e42c3d85b2e6a38c188498e91842d371822163c4a382c98a4cc970c148d4d0e520246c518970e542d2913c59d55262136b3a4648415b48d5d52c9a84c8a54343946c84346727426c3444f31c48cbb146c184354b4a416d3b0899353048696717627454c3444f28cab4bc44c868869332125d8631091dc4344f084a8e50448c849767288596610e424d105bc772ec5b042c4649b564990992947a8898b9a8e4c49d9234244c426d59344c723c4ac25cd109743418c31c68a9a2564c886b060d10d64192b0d126c4caa621a147264d12ac132688954bd130688ad54c9a92b1392b2344951ca48454d832769b8564909534249989894f43446c4050d2642824dd2125e25e6c8b10ab264e507911e21c2644287526c264a103aab24a81575549b1d44a96268a465783041824aa5613a868ce0ab4342721e4772942944e47d2cc5c94608493a6c8b13942165983c92a18c4c90d25cbf)
(k 9 16 0x13b26246c246579312562464ca9e236a084785d93148c5789f4240974ac9893d42427cd11328584c8b191b53c4d49f09b26216527cb934421426c992bc2828d89da464e49885797f4ad0944c07d0cc698bf14f3445ca620b31cc5756529e1ca5f8c73d457826646d7153c294a784da82256538b915e10a2723a8e53442bcab4c410e95869a421827284c95e7aa4615534c3954f0d34353b068936159304f50a32e427a4a4f52b212b29486a76344344b934c2642e49d9a263a1606993e53c3045d8d34347d08131c2566991b21a24614223cd315d46cc72645c44f88d97e21a15b434af2ac434d34cc0eaba9650af1729a8610b907d4d53905cb062caca90a68a269784853b04847d2ed531324cc2ae9d9474ac5e4d10d34845d9764ba66958a5a6a58d472ae2126386384c9a2a993e09f10ea389985daa6a689593212a5581a23aa42c184257b2ae2126385d9a29d95e13e5f8b38b19752ae9589c92b3449aa5e2de0f2638d11322562b2276baa4254d4f1094cc2c49091334c256c396f2ae2ed2f03a93913e212958fa14a182ac98e2564c821cd90bb272508b11327282149b1552542c4a790928455c9913b454d109516f485332bc34c424e52fd2312118e14d25418c2ed3b4854f166242504588a6a9e688a7a5e0554b10eabb9a24bc2bcc72cab387a890a124c4e504c8b934444d414d40f521ce51322ccbf46c2266893108a93e55c8da8217e538b38688b32b2698bc8898b39726898e1ea7287aa6a9785d425c39ace52c6893e12a4ac688c754c48ce54244ac7296f29628d4f42d37)))
(br 107
(br 133
(k 8 13 0x21a0a695327ccd4dc978a79062ce5584848989f22c13c364672ac226459531412cc22cab2fc334bf2650d44c13e89a6a39422ca796617e99a6e1062da4e13d53c8b20c398b30ab47c09e39a5e0734349aa6e21a4843b83654f2cc9997e8d8256a99160e622a6096612a2e4408993344ac599ca87826c484e512a608538908ab14d39509252508899b208d3650d2ec26e7292109495d2424587721a5f85bd3724226e5f91327c2b5512829583396626eaa8a09373d42cd1312b4c44d4aea7a28286a5e0d95745c8aa932276338265695bc9b8aa96a4251f0a11323942cc3346d1022d5350e51dc4ec8b0508992cc4585ed3d2e42e4bf0b34bd2b43cd3)
(br 139
(k 9 21 0x979b240466a3e59caa866a1a4dc4bcd90b54f420d150cd4053b0cd62c3650914f1372a69089da5e2763653d2ec4d84f48aa7629cb30d90d924d5b0810a510e334d932c2b65cd1f2c2282869190205091825d8b94f432c9e90926c5046588d2c627d37060a1e2c63983999a5988c94729a4048695324259c13266a6e5845f81425aa122e53d34d3316308b3649384596318218249826e31a5e1cca12ec176b78930ab47c2549e95e27c5fa661372ec2fd3326c5cc9999613d19a3050f2cc0ea9e94113e2ba97843897a82535631532824548484293522a5c99a2aa3342653d0794544f4874ec24cbf34d2b05293d404538d311512f1825d93327a314808d20f52848091512ac489e8f22563d45cc80a9e14e314598bb0c56053d4a459428454cbb4f426e5da6628e2ed29132142264c54242cc2bcc51a65c8a095316551c4dd4f137534b08a0a0219622c3996526a9e8a6a1a6ca3616a284698c104595326417e458990e65588f04288b34c20d2729434c26ab19564dcaf364364338698cb1169f8af47c4dc22c51d2708f916b1857a665598a0b920c5585782f8af2ad3309f1b215657916498408b09193c41564088b36427a33a3e1160b2528a12bc254c12ed13)
(k 8 18 0x15d3645d916304508574d32644eca70992d4998b287316a32c814f46685da5e2720a7176958cb17e28c8b0d946d3502fcd34ad3f09aaee11a4cd3b014e9f8e65752f46c0d9252aea5e24d2b11b1ec1326c94f2120529b21cd8526a9989354cb3029c85101574a315d22c4ec2ba6ca5e69853497a36998364d34ac3149788b2542365ed2f2cc126568c12fc659ca15a0e62ad330af22c1564ad3328c1322045ca1a17226450a5608b4ac5792a12622c9f05a90d2724a88f91627c46d211212e4509466285984f9532644dc1424a9569a8288214a515e4c8930d286a02069147425210953044e53521a5d81f44c8a3a5e3b90928210923e45aa62724c44352b57452886a6a13208a4dc8b4fc4348105f845a7eaf87b05747d264428b915a2ac498a54bc4f44fd5d12727ea090954cb336513)))
(br 105
(br 133
(k 9 18 0x32c7a9092562e42649482465f933404aaab258c9d9661ac5085f0751ea478ad13e2fc3c4cd1611f51311317e98822cad1ca17e4f94a2561322fcd12665ca7e15a23c9d89d8973345c84f9ea0994d49988f1554344cd2b44c4045642b55509f19a8092b44cbb8cc84cad209f48c72ab27a8b49590e53d46694a15a5c9314fc4c49584c47727c2527294b2621e49d91eb7827c4053f14b55495895a8e898b90d12b27a9292625f8638bd8bb19a2264b8a9a964f84f9ca14b2b247ade1a25fa129b83444f0d14fc4dce521a0a64f84c8e51372b42749b93e5981ca7a93d15ab395b23c15a5989f21a5f8ca9292ba28210ea3a120f52823589f58c29c55a6210e1511cd0907aaaabb9662ba504b796301f47310e598930ce5bd5b0b921aaaa7610e5fa561661f431c4ac4faba84895a1a2d41b45757534459d330a113e2b45544f9661a23e89b97e18e4786b265134bc344584848f51094f4aa9962622ba172688ae94a25266a7e1a23d5531caad827cf50b9344344732661ea5289a99a25298872a12099344478a72129da6e1662624a4cd13b2e41729e9ea252252668a69722524ed3d0cd16f3d4996444f49b8359552e2a995142456c669532fc56c4a55d2aa97a56878a589dad21425a8989b2264ac9790a58f210d1e55d15d26a6c83e95d18e26a1f4359a24c81f456aba3482644f8e60d2265592d42d44c94a898485591562d44082fc809855a4404c293d5642fca5a522b29190f13b2b2c8aba07717e2b458ca727c9904ca264c45a53b14d2a6ac8ab344cd0d114a1a42564f55d1ca0735a4669a226e4fca9ab21a23944faf20f15655517909f1e21cc668598c2275694d4990b3116205293d42aa688830991a25bd0f2e42b44a49e96f4ac27a398a39232aaae8acade25cc70a6ae25a44dc7514b4f4ac852cf5574b28b8aaa688aa94b4844dc5752913b534e54251f)
(br 137
(k 9 14 0x11f15a2aa2b42b450a7a8b88b88b8ad4f4590ad4cc2e41ac599332652b0c11324f822e5093e22e4246895e1423048f11708d3443456526a22e3489f1391a286a3e13710e689351334348ba5e5d82ba4cc690b25095923213e2847909f1822724dc8d1392b4d11171a24ad65166272a0a6e07d5049d11e46c10a5046931c22c9f265010d6a085f1a22646890a1d49a81acc72951f063a3e478638d12bc51cbf13521a4ac34547282af89a85d52350427e68aca21a26a594ab57c5553b4dc2749f8b915a2641f45997e132274af0598be27a5953f29428e9a93d47d170ada565444ad5d12b26ab185f88f51c45c9aa722821664caaa2ed2f3644842e478a2e23e1420fa9ba2e2b28683e8cd3441425e5210bf4343649caba2364caaa3a85755521a3452f078a2e1f58508b0b325646d5d13e30a90895a1a22e1f417d1913e11656902528978a6a1a0ad4bcb908da5e9f868a76236a385289721a1725086c90227c4c89d2d28b85089886950451c2cd83276334991172e461cd14dd3503483a8f28f8a689d45c4352f1322721162bc731329b91b0831a2464812d4b1)
(k 8 16 0x26e17e47d7b2b6454166ada66053a7a27aaa8aaa5e959190b314e9b8589151553451f039a7a4e458a6a25613e53853ab6ae91726659899a3223c2cd3715d13d16a588a711e8f94a0751626883b93213e9989ba2e57a7627629425e6c8a71292c426a53847d2b2b648c8b07d454b95742c42c52b2d4554af9153445742953f1a227c2952b4cc39427d330b1344af4c42642c6c5a2e2769589fa6211f27cb093d0b14c53513313d2c429d172ba1d447c4dca74d445ca52cc15b2145aa7a2c456c9ea024ac594a9a3e1591d51922a23e4ad350b508f45531344cd1512621a214e8b8529669e87289e92627a95a3e11a4bd3709b8a5564988bf0978b32953d3641ac204cd10e5da1214e12f27a574b304e9662fd5326e2b27289b89d27c990930e529d0911519a2ecc1053a561164e97213726428c4fa0227a2ca9b93913b2e4a7027ccd234bb344f5)))
(k 8 14 0x25227a98890a4e1272d4870b544c59c4f52b13d1554acc709595d31d1312716947d21424a1031cac92a879890935a4cd02d47518e9893624e898f22ec25425440a9a2b45089e94d59418e4a9590c74f443ccd15a29a4f45596a3aa126885653314e1ea284b53c426e3984f9412664e83347943c27c47d2121a344bb07508734443c8114f4a44a96a58859c44d3f31c2cc4f8e54cc2ec4b89d09d2cc27466a1a15949ce51f459c1066687917e9584aca52aa9f84e98a2aa5684e959395090b10c194d2c49b09b13e234ad344d9))))))
(br 88
(br 119
(br 95
(k 9 17 0x95895a264a455d0f1132ae8d82b82649c9d629e50ca59c634c8726e0e253c89849d4f1d643a5609c91671898a8652c4d8bb43d4713114f49c272a390d44c55d1b1ec4ac4c84a4d322654ca5895a86af8718898788e31d4949762624e8e30992e52b272286949d6286256899192524c4d351c9b85d9531a6878172a8abe44c98a06094821c83275471133c4264b9153454eb1662ec81a4e4f89f95712e1224c8752ec9389b14e2642cc344bb19c2ec9709734c18c4c8d13ac7b0498fa94857d131662a28185c8f13ac06b3ad0322651c990eb4a444c989a61322444e8bb38c9f09389b0ad2cd4f1ca12a1f49f14e1a63ac9b9a209524539035a0650c8989315334cb521d2f04e8c62bc81829ceb20c598932361721d67183e93a46c6280c675a8e8693213715c3ad1b17229c7b0d315e2545549b849c6718c1d431a8e4d818c6714b0f69390615d21a52c93a8e2e48b0458c6434a70a723649b060f21262bc2e4d30793ad4308a8992745749c84ea4e718529723e8264e331407949ce31a6598aa849d5557453d0f1ca8d90e2622944c849c8b1ea2656b13d0e557457551075a8e46d6d53c4848695d22a314a74a5230af0f50b60aa3444895e122608fa2742062ec394eb226a089d1a21dc610c112b226244af1272747a91b05992243420c9d15e75932026286a26ab88687d18a93852d4757c7712748c1f449c774dc8b03d9ca244758c113a12a578d121c3ac7a9310751061a440c6b244a72ac2ac4a4a3a4e50c0ab49d532ec3d4b694f2ba55453d410f54f424cb946c51c156939760bb51cb689caaa43557086a8ea58aba7a8989c91322a4348d92915522646caf34d17)
(br 105
(k 9 17 0x8743c24c8b9235544e4529765d41394bc45d234f51512224645cc510f11b25c16aa395f0e326e1a2a993e1f92f24613e29d290931720b529c52a461c64a49f1231233445395e3185a8579a229c4587d1721ca2d4912ad310bb0f22325a80fa9ba624882952b1c614c3e8ce09f2948b8931632ac9c94e0a115a3145394a3449707b272464770c50b319c564b521c19c45c831421c42989a8fa3d89312e1dc5083e85087d1d4991552723947134445cc50719a2538558a18674e48191b1325a95e0ee52cae8a727225c2aa5746896714b2aa8ba720ee86a6a0d1554a3aea16605f22c9707d29ca51171320624e4868ce629729d8264458ba0912649f0b18afa564d4aa8ab091ade9cb0e438718632761ec3945a93513e4ec394d12324384f8d125c4e421ce505727cab59c48c3183d95e0af38c264670993c49f09909b2d4568b90ae11a578ae8573946295615618a718314e34e42322ad6f2d44e4f117243a8e23e2d41568fa6a5546285588716f26c3c4af08c9e24fa8e12f2e45bcab4f51744c1ec2d53903da3e1b895a2a28e5bc38d2f15c13951c9d8a5a5e718f119c45c5a88b88696a9c88a89f0ce1561d43c87b4e4419a25783e83e96a0711e48c9a211b2d4830d12842ac3c8b51e29c89c89f13945cb321c1a2958558d13942b495a2e10e4348b92f5544ac3451f27c2445d25c12948cafa561324a51f2360ae18243a2e12124c304874ec38c47c91a1a3c49f11f22e46cab29ceb)
(br 104
(k 9 16 0x4c88b12e4641068b94725644c1175bceb4e49391e9184ed3d12351d0309193d40d371170991b220d551174ac87a360950fa1b48309592336436563159049645391ea3a89c92307d4ac9903aa722266c84c8da72956578758939312324dc9d875a3e23e455232ac1192bc4b83e93255822d472751327c0fa4f84b81e55526210e368ab4541c53515521e0f243d351f40f68789f154af2e415e478988a18935547a94d14f4d44d48aa725c83d48a9723ac0e20ea47a7226a2e9372bc4b95613a5542ac5c8e54e55908d88f1310ba23cab07d24caf09ca6a454b91366c89c89893926e5782ad152e451c5ca264f85788f23627413a7588d9365aa325d88d90307912347c2ac8da7a51ceb1020f25c94e15e1ec3ac5790e27c26c1e4eb0fa25604ca7291aaa2aa1549f2bc75087272c28939131760827586c8fa11e0aa2488d8aa87d49c2a89d8ab4e4d907d0ba1551907509c8b63e9325792a041143564438ab3ac49c9b0871272464da2613217456421c411d43895e0720af5b4aa9b21e4550750af1562744988d364ac8794c4e501c4af0d91558108d13e5c8558558bb1169c84e9322723c8fa15e2e5314d4e3)
(k 9 16 0x14ec288b05988a23440a2a45c29c1f48b88b2cca50a70af53c27c579162cd3508b15e12b21e3e93724e25c9f09d85b1f52f087a4e15e15e4346311e9d84b8e526a89818d2b27d1721a27c89a2e20c3388f0c21dc2bc9705c92e459265d845c46c8b92a11a5c92708b244309762ccab0439ca29e51851a7a45c21c1ec3c40da4397251a9e07d53c930695042e5172bc1265789108195e4194e1031665c92e09e92b22c4f489a2e578a309f2e44b9560368d209f2bd4f1f44b81d42e4871312ae49cab043a9e9495e458a78458a790e5c8ab25e504a304988a3949938cc51032b227a558a32d444c36494831a328b81f48b9ea55894847c870e5147244a715a559d60eb2aca305b093a8e12751ca712e4383492903e8871dc4791610d51ca71414bc22c23cf512e3ac992ac2062aca712e15d23cbb10e9d8938eb0aa9d62aa9394e1068d8aaa1e919c604d95616a8c9d61533ac959230f250cf50988bb18a0d28f9568993e09105753c2448b22e26c1047d2328985e4912b221c23c6c8ab09921c7d1791c63c843a5206321e27ca092a8ca4e2521ca5584893e122439d60ab2444644d86307d2ac8f15925c4fa6214e0ea4388da2e2ac4f8439171562ec4fa327a9661191c69d8a305b25620c40d3b236a7851cf13ac2329d89913b29c7b0b193646d2738d1b2563ad6f12928c22c28c719275bc8710d0ce2324791b40c29c3e8f603a9324a9290d27884c929455230ac87d2323a88d1222d42263a85d0da22a3e9325584d88693216a4189527c4a426eac94107d106b49296a423e4c8a792b3659110d465172bcc1))))
(br 117
(br 95
(br 147
(k 9 15 0x46c394e322c9f92b051ce322c22ce50e325228e868728954847b0aa9ca22c8711913a13a4a9a226681a461c60f6af816c950c61e2458b321c51c728b34a44baa60b52524cce508740c17654c873444e4b34bc1e4aa9012cc8f90d264688458f10f21324e83491e132868c60f22647b0991a240c5990e04ca8e8689090d5bc264f12a6ac8458d12e422d2942c2640fa4c9392327888714116f0b359d2f21a54c9191e0ea1f4418348c6132ac84c90e0d24bc818f20ea8c93a22a5c89c8990750c6266a98bb2de4782322f8751e42488b0b51a41241ac690e24c93a1ea4544cc154692069a8a52e454c8984ea662cc459e2af81c43c82f8fa4e8b911e0d2394528a7124434908b526a3948b4a49f13909f40c40d3f09f2cc29c4aa1a0489012545f15a2624645528215a15a9c9471d45044a5473d48b0ad1a24349a84f90d4042648692951c1f487274252459393942648190d1161329a8ac8693943e98213344c5050313354c56c632ecab)
(k 9 14 0x1f56f03eade4c93e262558318d605b5bc908f61561ecaf095aba09927d3509f3941843a8790d66881d8f6ab82649592a4cc789574d47293e2565984c89e9568188d8b93441ec2ac630d12cc4f84c92a1e25752b11b09f3c53511b3956719c0d24a878a062cc7283c87b3449712b13904cada0c6ca9294ad5d09ca822d41f4819329a81e44a8fa908959132aa72850c8f08191ea988c9566883e87a932344b321c27c1472ad132060ab44d2f1334ac94aae25e2baaba4630651c40c789550f151d0b25e2321571d4a3abe28e40c919321e251d0b15d28e9493e28e344a884c54722c4c4464952b24e4b293559c4a4e52ac6708b0911164c4ab07d15c1f441873091a1a40c464f104942c751232ac9f29c50c228274954ac9a8aa94315d1e29591327c29d2109c9290f25a8a73940735bc9590359cd104d2cc4ac899231234e43c5030e62ac2cd1b22c874fc59c29c3d89712a21a59a161a21ca3da4611642d290b31061cc94841a4610605b20c9951c22c1ac2747d0e2254990999c61a6788ea11e26a3ea523389482e84e8e24c84c8ea12a688949164b82647503d85d20c3e8994a44a4999e25393e0ae22c4d4a70a709f1ec688830b922d47055c48a6a434688ce29c11e6890d116484af4e4ab0991352d450c89894a6a38c9f094a4672872871a6a1e42652b22c03c8f6b591613e53a4209f2724c96611e2acd121d1f))
(br 139
(k 9 17 0x3441723451f23243447ca111f25e359a620c2ac9b07d1422526591909c88c8754a49a9968682852953c21a8c8cb0d327423265865a569489c8cb3444a46b1728f88c860afe2e49c9a28f88f8c13d4334a113326c4e451c9b2524650d0c120cab27c1e246434d2927c1f48f9564389e91f056d2f15c2e4934ac27a8c95a15f2ae9594f094a5653d7f04d4d34cd391412728a89593f1a619a34d391192b24e8489828f8868c12a6aa93e13e4a44a460a3e4396613a23248c3584ba561a28f8919332be6588f89722a0b6999664f88311323e4f4ac868a722728c92f21cbb034899996bf9551294e4728b90569392accd0ab3441324f8b92324a49c9660b9274609192524e4968e52ec8f06093246415a8c9564e42cd2909f93e2cc56859a722369599a13d23e46457d2b4a44649115916613e8c8458b60b648a1a46ccb0b30ad22caa9720599824ed2b11f5548688f95623e9e84f8aca7e8c9a653847d691a90fa948a3ab221a8c88a9a6232435390ada3607945422a3c93ab483d49923c1e447ab22265583a8994342ed190aaa3e53c15513155434a992b4e4d10d303391f3445553d4540aa689554d41e4f52e41a223d5925643448c8692b4e42ec4353946429e4f92b2b69491b32caf)
(k 9 19 0x918e530434c9f0e340c5d89718713922a69833a3657c06319c4c9369185d9392064782723ea260be26c670a38fa718870e323cab06b13246c558b907926c1ec8f25cd108f19a21c6884f88598221cb313f15f1294fca3a622324fc34460a02b3823caf89f3450d11b07e10e57c8f56cab12309f09f48d3b0e321c48c90935119434464b34a4cb49c25448cd1093091aae272a39a22b84accb02dade688bb21c0b495915539176689561661a2558608b912b32c6989184595634cd151c2ac2ac5595e1463983993ac582f875434479a21a25984acb51a22ccd304e4ab3445988f2ec2ae1329189c95627212aa684d55d2ad47344e303aa1a27671919252658ce07d574574e30e30f2464d109c87915e6896a0791f4334b54a43449921c23255848a7e1e4264599822325a8559720aba265590d1726884596b08b53c998d132c1f42acd113316cbb49c9f0264d327c5a8bb0af0d613e13e8c9c623c264ab2362b28684f89906d4ec559726892e1e22ac1ec2d4ab34410e689161269583d4c12461a25a93e04c9824650d10e3c44d5291352725596606d2acb912121a0e6688b309fa52808868b307922d3925666825468a462464f891b0612324c4349493e12b48ca390eaf88684650d52c9187b2de12b4a4872369d99621a15a20c3aa422425584090b0812ac2ac75344434949ca2165988692b48c4ac4c93b0674a455850d234642acd127cd329d1f)))
(br 113
(br 135
(k 9 14 0x15d060a9e9a88ca0614f27d2b1352464ac4acf513549c8b08199a2566088f29c2b2458d939456449caf13926a66919172688a98f52565942e4335630c117e7a8a7a8e19a978ab92b25e93a6a31453c7a9ca4c8438538d117e6687326a394958f521c4d4598e524d2f0a39552ba9889919a25e7a93e2061315747512a116728990539ea0a721c4b8993345e5274d44c45c9a285b2a0af09940d4708b3944bc5389917e25c7b09925ea983d94e3448f17e2643387292e11e1f84d4cd0b33d4938538f52fc6342c1a24c849c728952bc6348c1829a93910b53c9792312726a4bcb2a0613549c40c4d4af53c9504ca6a4b451ca73940ea668ac93926a938b93448760c48c4ac28d532ba4649f09f26249d0316625a4c421d270af54c8f0f524e334698a989392a5793229e30842c91a622d632cf510b49c30434891ab24e46c8a39962565ca9e45840d4713248d3353461414d4c49f24e4cc2624fa9e54d3512731422c9aaba14e19a26a988c527c172859169585f859a4e31425caf39529)
(br 143
(k 8 14 0x26a2648725472825c498b5a6e20d4722c9984b872926176979a21ca24c254a78d14ad2309924224c10e4b937246689334ec3142c69084b8874ac939164341d4958b48754d4d12ac2649898a132668cb28c48cbb09921a0fa9a9212bc2ec0aa5189933428ccb57458c4b92309b95e25d5713714732d4b0cd18a1ea4e5210cd1769a95615e3149922c19a44c33499574d3052d3b2463385789d9a648c770a5aaea69370c51232ae3e8519324dcab1351192762992e99821c3b89726e9d84583a8fa2044d4550f26684589a932272ac87944c26a669330e607d1d4af4c407d2ad352e4d127c1dc858958b321c21c9f2521261293d4988912264f84d495953306a78a59535ac3952321c244438a7a4e4a50b22c2544348b0d32964f8b309313e9593208714b44c5752722c2ec608b313a10e4592b1f422caf2ac54c918e54ccbf)
(k 9 14 0xd31362766881f5371a62726890e24c254a98c50bb09f4e5351331328684393126a4b4a8896a66729561a610e1ad3b17626c29e9b8d118c34c9f098a822726883a895264ab40c26e4848746c2ac4a89f098aaa2acd11393941d4868e52644e52b48c31e818870609563452f18353c1e4ab1e45b4bc4c84d4cd4a45c95508b3443048691e11e65a162aa06d3350d1663452309724239468829c8340c40d3b26e17512aa38608bb4342b63ab1a5bd5505561451c3c85521cd109909922c3644c887262688c53952303449b1ca2ed234bc48c4bce508712e0ea479a21a24a8a089a9a23e82324a9a22324e54140c1d451cd103b9a272895264282819231314dc8b2acaf49c14f2bd231232e453d1b09597285822d210950aa92a9590307327c7d0388734acc503898a7284fa62898728869351f4538728a7a065782ad312522655910307709f55d0d1f547434a98c515d4ac4355525446c8195d2de4cd351573951305589940cb94bc4bc3944595d48c858458e526a8d88d9667a8598458950f6116504e524291853c8b08091339450c53d1348453d2b51c2ecb30674bc50d0321c30612b19c81a824e8a383e8874d4959821035049108b13213553c8725c4052942c54c1caae897a828188192b2a685840d2f2bc10ea095d216458504e508b2cc86a461132627285789143444d2108b21a3152b51cab49cbf)))
(br 105
(br 135
(k 8 17 0x45d5309593e948b49022ba534b90b917e2325782049b27c45c8a8b92cc4dc454b92328183985a8814dc1ecb934472ab227e4d4cd27a1ca8d87d1025384f8a54dc13e2953745c26e5392208b24cb912907294a2cc819170a54dc4f94e3381b46085c9465390e26e2328d88c93e3b81b49f09b92f554d10d14d420c53a06394af4ec252a384f93b4dcae8949030c60d118c2cd2942c27e5652912918c9f29c57c0ae53a760d14dc9f1dc4a42e55d2fd31)
(k 9 16 0x4d9a24f49586b0af13d10126a4f450d192bccd053a6e9d85393d4bc4dc594b925c09a9424048c99a9b93e8b88a97e17e2ac2bd374c422a4d4b914a14a0990531463b99a2ba52a3e4f8688bf0bf25d2f12917227a2e4b49590a517298851d3526254424ca8a522b424d3d3351f29d0b1472760e516a4c886aba2be998ee2b40fa4c9470f26886889b8912649709b96f17c39426c3f18350d3f0418f62ac2fa3e0be868b784898b18a9c83149b2641a44c93a0c55bc810629568c9423145bc9914b4040ce3b8ad47c19a4ca662b26644cd211e57328e1dc688688e52ac5cd3f15a9c8688b516629462a329b88c96507751c8f8993c41229c85d95926d0d27d170368a08b527a9aa5e0ab2d47709925e7283d88f96719c1ca3d92e20c12eaf93b28e3b855a7e12f1e418c4f8fa0e525c7b4dc274558b921cd10f121a358831e24345c88a0d25ac4d4b2a063b89a83ba5639448c9b2ac28e3e92b2663183e8b91323689b9210791b4aa836972156b7a7a10314247d371374bc0751ec3e9320d66c956196a189ca1a2e4d109d03a9a2b28a518a8ca2e578858394870cb18c3c44b93e9f92309f0f61664387317213e7890d4bc1ec3189984b92f1323d93e13e13eaf88b5ac6145453524230a13e9a8e518a43a8e27e57ca8a461720ea869351a285a6e0991dc3984c9a221a1ec5ac972cc264f113712e3c46307d0ee2cc7890e17652c9f89f9e251c4b89ca1a4f8868869764581f4d127a3949a8b30f15548f90d27412418c8b2e5172fd13))
(k 8 15 0x11b05795951c9fabe4e4a693149c17e93a6e29a15e78a1e0bf60ca748c53c57cbf13743c49c43d4717e4582322fc7549c87a6629c9f09ba2614d0d157c4ac68a8e578ae8bfab253a4e55827c44c9ea721334649c94d1155649aa0251cab0bb2420a38d65782b8508f65da262b48785a49c845a322851322a4f89093528215e2ca8794b27e485593353745c1a24dcbb0489b21e4a3068a3615f1e49490308f28d2729c1e49485381f5293c44e93e26e818538ee1e20a74c5032ba47857d032d42be3c9a28785d821cd109f1f499a4e12b49c2ac9f93e48419d0d1a446c4f8f224e9484c49f1a28784d53721a4c5032fd0b)))))
(br 107
(k 9 17 0x2ccb513e1967285684a976348a519a488669211574a4a89490a4af29e85253d4bc2944c54908b5f43e89a8394bb1f4949310af91f1a48b16d525695744844f54925e998598c52ba9e83aa5654c4983aa262564f4a998a18a9098e25e728659220c747c31d2f15f18a908979373944bc9093d23cbb1852ca2426299a8494201ad5d4bcb307311f4f42c60ee2cc4f1d4574a709e83b89e3aa129789331c2123989798e34c4589704291f31c99a7a6283b84f89e8aea5e6382095a3a88f8d624c3944bca6a564f4c544c2be3388b266244bf084a7a44ca08b4a6a1a631d3712f063a5e4f50910909f18e94aae958459352a246d0d3349906d13e2922ae2cd332042649992d17e9a89586293e4582d48b09727c4244f87314d2d45257d20521047a2647c5452104faae47d2b12b4bc2ecbf434b90bf0b78e64f92f0b3072ace12f2b5355042fc9795b28e55d2b13543423c2ecbf54c6109895a095b220734bd31202a08c2ae88d95d15f47c44d5722c13e4bc8698a2ba4bc4ad4114144cc71511164d4116ae98e46ccd0c711b22cbf26444c54d3112f19554432d7507559412a9798a2a25fa560951d4b304a9514ace5424d9)
(br 99
(k 8 15 0x9593d3657f4ad132024dc9f84251327c4dc0a66288495a8983ba76348508ad08d4253108b04f8e528456a124fc5f09f8be2844246b12f12b4eca729418a958849661662844bc285474251321c524538b328e212898978a14dc4a4205091a28f88990927cf504c8d94bc4bc95a4e27c5044397e1b29882cc5fa364ac1b295ac66684c829c9f2ce9884fa4e26e49cbf26d0304ca4620609951ca4a1a4fca997e09384ca5ea4929404524e52cc4c427c504bf2642ba9fa121324c44f4a14bd1310115a2962b480a2627e9182654b13d48c4242b46914a69a8e1294044a49a932424b31232ed1f3ac159304690cd4a44fc5f9b2127204a70732841cc23e9384553126c2b4cd3647a9a225613a226358c51424f8bf0c511339439457d2b17c5f88993127d3f14927e4ac2b53d0755351f424cb)
(k 9 18 0x7a90e0f5132a49313445c84c5673344a49d92b2be56c5a54709712242443921524cb0cb182718bb075a461a22425688b0ce40448861c5f276959a62023449e869a565980fc3388089e32ca39a646c32d3f2ae49d630484d357c58d472ae5d85c8c505319d470ee0ee6684eccd0e619ca70c525cd30972cc25d5761c3389d90e25ca38a4a6255c0b319cd10d12753f0cd1a234ca71692ae9a9d61a212e848a732c274304688b944c4242b51314e6595349c4ec7586993544cbb27d1f10326638c5d8ab89f8a732c5d827d0d29214e9a8b310913d46c9f9a225cd347d3703d4488ce21cc119a2e41c64d4eb0eb0e6598c517640c9f12e1a207d126c38a590d1a23396729c2b868a6e13ea3895895a424349709f2424348f34d2f059c91182122364608b3a464f8a090928c424a49a29388f82650d056916505211471161411654254719d2b0978ce4acb349c1662a695a4e9b9c60ee49c51a3609109f304690c14c46889b9271166c8991312e5031761312465256707726226648c6751c14cb395b29c26a98a360ea22c8f10908989fa62a38fa1324783e90e13259a5e1220b32929f92915d4d4991214242744c8753444a451d0921c53a3e13215a3444893a18422647c991a2244750a4afe538574c114926a4586094e4cc52419c459324884ca8213268a021324348f848a621c6a48b951c206a491f2ed273acbf))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000000040004010000000000000000000000001, 0x104b0018400000000000000000000000000) :=
(br 133
(br 148
(br 122
(br 160
(k 9 18 0x97146234568990528991d4469660db30c5d8b715a2cc4c90a0b48e230cbe90a2649f0ad1660eb124990f727e2ec53d2720c8b08b09791a4f8669321b631ca31172ac4bcbc95b2c223c33849c99404679662121b6b097906711e22d8108b08b31c33aca568594ad046aca8085d8970c728c594ab1c45149e8ad214bc84585591e4484b8a3265991b436436cad16d11a18e568c325c0ad5b4972ca5f87b8c72b636c4b4b7933296978639165184697625e4f822c412ad490a301ac8b1c41363a8c20c24798e09b31c958bb0c728c2be6395a08207b8aebe88f18e494495451843dd3d2cc1763dcbf023c97184b30592dc31cad45c8d045c104f727e4f4429660e24f92e082668d914b25622ca308f15a6d932b881664b9ee33c5182494a27c20c15c30d3d2cc4f9320972ccc713d0e24d89784bcb32642ec7114a0e2a291e132559ca0459ca0ba3dc9718e0d6b089599a1365196e1671814f4a182657153c9e89f6048a92725aa49ee116358db06b5844b4be8a495f604b696128c669662565f4c09121ca31c598cf07ba2e3945191e5585186d10a22c18442419ca31b6638850c722dad02196150ccd2b4810810fa16d2e240a2e12e0c251881176598408185711568b92b13e4581d620e518ba334811711f4db09b0830bb09b25c6194523c7108b2cc1d579394b1)
(br 88
(k 9 17 0x22e0e26d8c395f26e5b49e92e8b8478a292e29c334cf36c8107d1592664083dc815149f08b1452052b08b8b32564b83999a14e5185147336c47c4f8a717e59c20d4f26e1ee959169a853c8307508311e4f49708322d1708f1842be8b9860b920444830916539ca16926a2044ad451f41c4a514e27a4681f4735e4a9045881614b388d16747d4514f56c9b943394514a194f36c5a411aa29cabc85a4971529f8ad8a1a8a2b655a6a1ca0e5514a594f13c3dc7294e12e9f827e4791a1f413c712a4674a2b32455590b79635f4b495b2be95b6212d27a548458a951413e518235452ec54a6a13e2a4ab4040bb4942ce9aa664fc5384b8cd22c9f0b904697254c810b94d41f420c99a6a509660fa0d62cc3ea6a1d618614ca30fa3348106690229c4bc9728412e28c81112479b611f25c13c26c971c41c4bb17229614e4b8bb22452c9b8f723e459caa88478e50cd204204a911713f39c4789f19e3dc730a31421c42046b0a31563a87d09f12e29c958e627e45c4b8494618e27291eaf88b0ab06145c1cc284612cc4f829c7d2a4728548548c20e27291e204830758389ca3a8a107114622c25ca119a408478f719e398668fa0fa23ca936d71)
(br 128
(k 9 15 0x28c5c4cd11e2ac27a50c8b0a113d1b4cd45c39d2b04ba924fc978a589721229c9988f0e65182dc8b1464284b89ea365d851450ae22b4cd2cc25c264bf14e22c28cc30678da27cad09314a27c23c892ec4bcb899a6d83e88511619a4186327e4bc9713e2dc184d717615a538e61662dc1cc979ae0b71cccb0992fc6b01f8931cc2fc39a3606311a8d94e168bf1ac4cc9911653c1ad090cb45c35c59cbf07d2dc5d85b9268d8598459b62fcab95a09e2dc2346b04f0d64c86325c0d6a591727e4bc518569b65391e13e28c2dceb07312b4243ac518d61f83585b9d69f83586d93e458294db13e292758399e60fa6592e0d61f4428a54b41b68b86da0e47c53cd709711a264bf07d25e53cb746c5706b11e24c4589e90a13e3e897256559520d7166ab92b07512626a528a11120ea5184b9665384589f0a991e2846b8e61362a5431562fa5a45156316d14e9f94b24c15c52c6d29257c2e9668b85383689f17e4588f0a11d43c87d07d12e11e3c83347924ca915a84808b5943a8da4d4a10f225a1b47d29209f4d4a530cc7)
(br 80
(k 9 17 0x25e1766d85d9161b66185990913e1b64ac8b61428c4acb30974fc14e5d8c3097614db19a3684b89594616625c518a70a34ac6d8ba0ba1f4cd20416b5b4c750c978f735a27ab4a2e1ee5152b12b544bc87b8b5a56c2827c6388b91ea18b5a7a09727d3736c36c14e25a59ada2a2958ba256be88b97d30a1b29582e9b6335452042d29e92b30a234be9452a5a1053cf72cc8f86693e36d350db12b1ae5984acc712b29e59825d5f1ae29cdb17c1b618e25cf714f3349e8be408a79452a42ec2a4a71452cc6b8db1469a84ac811522a29a8998a19ae18e9b8a8a0e6d86685d53c266b295710914e1f5511514d42049aa8a7b93e26e45c28c59cdb50c28d4f0c79b629e8ba7a0db4248b88ba7a28aa7aa64784ac424618a731c53d1711b4d454a7a1161169a86ba1246ca889aa8a66851ace1aea5a3ec0829d3f16e27e598d729e11629c2786d8be166a790210220e57cc727e1026d91e27e1ae27e539ee14e63a6a18e20e35c539b64d432a4246d15324e1b5353dc9f11729e22e47824c3e9026d845a6a1533dc358cd0724f8638ab9b63dd3f02f94f27e3689f06d33419c7d29ca95843ac45cb70eb47c47c4bd5b31c256979670c725a22c5d12f52c17466a7a6b84f46192e13e758af98e9f88b93d24a29c29ca304f12629c28cbb53ce70a192b39c39ca70a753c23c236a792b2864b8a198e8b86384f94f2a52f0ad15229c4f9ae6d845c8f143073264b314335c45d2b05f13f4ac4f93b1ae5382b8731162041525ba9635c1cca705714ec38538db57d4f3dd71)
(br 168
(k 8 16 0xad2e43a87d112668a50a51166c8524d921408b3dc9f2ec26a528ad36c0eb22c2acd917611630c9992b28c9f0a317e2ec28cad36c710f70ab22411e5d8e22e4e505c92e22c9789f82c94926a4692e214568a50a52ecb33dc25c978538a53dce503dc8f93525c568a52cca302b8b92cccd0bb1460a1b0a35c9a94a19e3992e0ae4282925195a4788936c610f70f716e26a558c31b216e7593e29c60c32d2b28c22c1ae669d614e7b8d90a726a4b89a94614626635ca79ee9584ac9714657cb392f0f71aea5a925984587b912112518850a72e4e50cf1121ee39c838a71865189736c81)
(br 176
(k 9 15 0x9d9350a94fca5833c6b11e9e825ca513ea7822c4b8fa17eb385f98e50c2a4d71430cb3647b86c9ae2a657ca18d64f86b8ab2e21b645ca91713948f60c18619ead8d7294568ab0569ee2ec9f0ad36c31c27cd704f91e7b84789f1ae0d67b94a54aae20e09f35c4d86d8f723c49ccb2a4618b388f2e435c7b95618714b5bc6b0c709eaf94f0cb0a935c639b213e11e278a79160ae3e9eec182c6a58a331c28c7308b3944cc5192e3dc13c6d89f8be0faa789f0f70fa4781147926a0da9e9ae5494e0cf13e23cb90d713e598679560c331ca709994f24a66866a121e4ad0b90b31ae1f4a725c11e16e3e85b91635cf708b11e11eaf8968a9abe4dc9f1ac32c1f4db18e11627cf71e653952ab90213612e26cb91850cb394a50cb0bf2dca901f4532a45c8a523c2942347b9526b8a498e63a9636c6695a2ec2dc5d8ad1b64b84d84d96e25cb908b11e36ca50c70a523c8384f48f35c4fcb729e08316e479ee54aae14a24c11a478b7126548a30e45c427ab8861b0e9f95b07d0529667b8f353c24c3dd4f19a6b93336c9d87ba7e0baa486d8f229251820cd716336c6187bae22dd4b0d74f48f0a598e3345199e1521466397e5386b84b84b8b91662784196ea78c712d0c70a936c530f75c41ee548b7a2e186639ae57c8f0f70f745c9a88488b31c294db07d12e29c4d84691e22c5b9525fb063084fccd0c719e518db08f0368a498e3a84792628633429ca3204ad18445c22ea195a388a48458da18e45c812141e43894a0cd3dc8b94f5c56d)
(k 9 16 0xa98a7830ce514e35c63a9616761c2a4d736d650cf0c326e5194f0d736d490558a59662dc5d5142ae9b8a2a8626ea98999454d42aea2a5633a2254f029d6b29e22c531520c72cc5c8ad152ab867956a49ee1b651427ca2a6a454424a28a79ee958b1ada668a789b92d29258ca70a75142929694513c50c29cab4cc58d151072fe152a1884a6e33aa791f55d5904f11729653c6191e1662644b8a30a329c156ab99a6784c84c90a2c653ca312e2caa588d90933454a3e9e84784c86d92e5986693e454969661ac65859a9e23c619460b314612b2cc6190ad485218e28ca70852ac36c36c518b216635ccd2b45487b85ac9716b31c2cca1a2e53d4b13e2ac30cad0e728c5fca19672d62b249453afa27e9e9521522ac2a44b96630c2a4eb0f731c32c2a54358c51850cf746d5f067ad62ce8b84f51718e54a5aa4830ca30a32641167b87b92e2565194b12b29e6d95a25645c5192f16526a7b823cc74f44bc6ba4a196a795213e2ac27c8f13f4541462798e22a6d8479165b4bf1c571)))))))
(br 107
(br 138
(k 7 12 0x8390d09d4dc5246d89727c09727cc12cc2ac484a08c615a6d8c709b2cc610b708d27c5fa5625c59a8a21a6685c52b2a452d4908136c2849d98e1425ca4a1262a4658738933041cccd18e1712b4549b215250a2e0b3544334a11021b619c9d09331c6542045d24e608a28a12a4a70730f22744f86d92e1026384f8c71d236d070b7a5e58c998468c727c87a562fcc3)
(br 98
(k 7 14 0x4e8a59270ba204274730f212614aa989d25d210a59166c92b02c8908da4e88143412e2425f8732749f04085392e1025093a09740425d211d62844594a1ccdb0808ba1b612e6d8e68494511e29422cbf10638841838926368104a50571c439c9908b27c1b64b89d8d63645d2423e8498ca87d0ba21a45ca5404908f214951429ea2a964bc9e921204a9)
(br 146
(k 8 13 0x86a960fa669021e45f9b227a53ccb14b1b2a485493b1c427c0f23e8a53644ac9d19a1664ac8109d19a6daa215d13a25c2b4cd39c17e5485f92e3a42a53d47c3a46d86d95213a84996b884e84e90d292ab9630db1528d84c93b33445c599d613a6380416547d2a4a4866945204d9504234ca8a293a1960d68f8e71f41e4569b207d654a707d08b29c7515316627a958db1028482687d11a2041ad3b334c10418810f666829ccd2922e8204cd26a524334c752c6d86092f1d414a9d8b94f42049d09d3a4a1)
(br 154
(k 9 15 0x31c1ac3d9162083d836ca117ea28da06d514ad14b20406d0e220b2a4684e84ea422426397211a09f29e4187b28412636916116284ad3343a48b85091758425ab0a6629c29c5853313325c55c87916958c0a0e17e52c52cc130c3dc41c5f8520b6b0a9e3e8548a728a4187b17e4e8638a90f7514104a713e4685990211a16624cc10a727427c5f9561ee2c25f921102548fa0c7104485811044f8208e24584c8931cc1048d1025682fc9d2422426397215205b22c43c5492620c22c811b46a4bc9321822048d040b525e47d3344504594e2ac398d911f25c4849d0279ee36d4f08b13a5f843c6388b13a6d818295a1e7b8308c12fc1128fa423e824d0f0ad47c2b49717e11a5988f956668ea2020894045695b15341c47d4309d53d210a798227c598a736c2cc14e22d2b12b2cd0f19e1824f8679567b853cc13a4574c080a14cc9f5f49b90f58447d793345506392613e36c9d19a0e254848446952658d90c728436c9691f1320fa508448a120c584d922ca5)
(k 9 15 0x2046684e87b8fa17e47ccd14b5248b0bf0932642c22094e17e668668b89b25684bc7d284c7050ca731c31d5d42412663831c608fa13a84942334334ad17e6d86383046c9662a6524a198ea59670c136c7b8304b33a455ca7825d574bc36d0f11610f6045589f2de61cae9413dc22cca9d29584b87107b8e2878a88cd3a51b25e544a58e919a8f93d0296a4c2ae225632645d3d5244ac711723a4810205492cc39cc3853a1e958a491714f17e5485698e4ad1f3044f4598baa488d99a3a44e82e9522925c84acbf1d238812e7ba563643a54323ea8b0218e0934f4a90c70934f4990a927c4f58511f1ce24c4e97e29214e8b89b23414925ca953d0114f16d4ac74a8222a8a1e6152419330a918e96863863a3e6186387b8c23ac668419522ba132548971e41524c8c70ce1ec9d101095abe1ec5f2862a28f825d0f53c4f9164981e49992e26c479b61b6ae95213d2a52b0a913a9082827b952868b313e6581654130a19e12b20e548c2b09b205c9ee4b84599a1166c84b98e0f757467284a5)))))
(br 117
(br 95
(k 7 14 0xa915d202638809b615b4f48388085992114a5053d21422c9fa860d69b883a6a9686288a87d05f5145c90a304a095124aa484849f08393e9f9490a912e4d425d2122c23c2149710915c339372cc156294b30b5aba9198e8f89b82157f4d48a8a090a315370c756d5d0c54f4152ae85888527c51a3e2662a507060aba4d5252860492642ba4593623c27cc714613e5c8a084fa9626e8a93a3585255f24a4cca195b2a61526d8c746ce7)
(k 9 15 0xa512e97863abe12d31ca4a7e24a2e4e74f445c22c80a7e0b34bca598e22e4b8549ce2921667387398e0b345c73a4a4793622e39c1ca27a7391e27a9089293e1e68b96e09b28a4f428d2539c7b9b611723c36ce720c10a4b8409261424ec738c3aae1caa0a7a27c0b952517051ae2304e70e727c39ca8961285252cd4f09f09097628c4f8a09572da59a9e1121b62cd4f5bc31c418b357c212638c34fc11e11e4b9660fa424bb15f31c4f9ee14931c4ba5ea183cc99a2e1414fce51520a153c428a7a7a13622c2dc85102338394b725c45d2f2cc22c57c9792e7b83952f13d4fc2649789f9b617c279366387284085c96e2ba638b0a2e1f42ac2a4a55048090a14b31c7b8bb1092dc294db152508518a90c714c31cb71661b62c54f0e5296ad8ae95b4f42dc548a796628c399827391e9b8938574478b6902599ce0e713e5d86b0bb246478a311718e559122da90820a924d4b311222c558c30a59663cc558c345c6392e1ce18e5d84794353c5304996622c0208ba59a2e4b8ab1860a52f6598ab0f61664984b98648c1ac890b31252a45c8a523cc74f51f06189e2a413c30d3f26a5b830c5b88320473a2e1864cc1814f4a79024cd171211523188baa6117152558c352414a54a7e4784cc7d2860cd2644d47d2ac2ad150ae8fa5285da4a0931f4b70a8b164fca186b0cd20c55c4e9566193e049cc3286c38c125e2649293e28c24aac87d0a330c1f4a912f294494c123c1cc618b2a5e39c4bc9325cdb15315309327c7d0afaa6494a109323c27c56d8709d942af83c92e2acc308f0a1276498971568f84c8529864d54331d07))
(br 97
(k 9 18 0x11f09322a2955f093102518a19360da1e461c8127c47c2b2978809412c2b284fd6547d8706b28655ca49411874fc9f16c3340fa9d81f90a359562b247c5655f17b524524bea4e0f23353f08550417c4792b4ec971432ba484ab8b7a829186c8b393d1d2504959ca4851713d47c8392e2b22b272a1e16239872812e53a2e12e8790221e26c8f20e27cc117e0b09ca3c87288f4844f8b10972fc9d07289743c2b24fa0e0814352728ccb08b92621e13629cc74ac10aac88f2922aeb192704288f55cb1b0283827c5649315f23d0712b16341c4fa7e25e27e8394e1268792759425cbf08f0af96550cc713e2ae256b283e94e9784f92f41c0d66389592e8788394949ca113f041a7e14e3155f0a74bd071660bb41c50cc721e5148f1072fc2ca1466293541c4185650723c5989394e0b6214bf59d2d0a2826c8f55c55c9f09b0974f425d2b59c93a1e14e1426086089d13647a2e0c127d07067030a8a4b9270ea5f9966d832c50d3f25c4bca724e16e27a4ba3e12e47c5989b1255850f10d2fcf3)
(br 102
(k 9 16 0xd65698e42809f31cad1664284ba1eab86394e059a1e50c9b92e24e4dca193e24a5952f0b314e8b8358549366394211f46c284284c7146594db16e09f942638a713f2dc9b13f2ac29c2849711b31c6c91f2ed070d92fc25641810650a5641c48cbb27c4d46d85da1a28620d3b152538ab1424f8ad27a53c26a4f88b6044284292e364b30e924c4f5632769597909a93b4ad6121a2564344d48694127a454b353c8396e1574f49b8214b31561564f859926958aea0e0730d65094e112a098e06d14131c4f8a95946097e7b84dcb310f56c95859a3e1171524ad1f26e21a4d824d4f10a2d28f92512543cb32dc59420d0d0b324cbf3cc56c8388b29e1164196322e36d2510609f494b312527aa28a2a0215a31c4084d9b6b286382390241c9fa760e622d212140c75945989f2144d0811625442c42053d0a35e4a89214d45452507910652855881166544909172151f1630598c2b090723e4341cd51162166409b26782fd412e2132504214638bf22d2b0532a25049f0bb15a27c539b610217e4ca1a2a422e8f8c713d5c46d810aaeb263525f4b8aae27aa1a562a5450aa14f162284b8a1a11215227cc12e2284a7af212636c4ac538bf22c8ba7a29ea8a6a0a718e50854a6e25626e5394f13341d67137282bc8409173a4204508990b129ca08bf4351502ed2b22c2ec99839a5620c4d8a327c20428ca131c2aeb88a7a82868ac85389b3164f8a889f2825c54f28a43cdb494e7)
(br 132
(k 9 20 0x8b84e89e9523c89f024e5498a3ea4228c22c4b9211460a353d010c529e9b865a4a10632c518b34f44f431d252b4cf00f64b99624ca912728c25cab0cb1213944988b29c32cb70cb27c5985192f0a33944f9212ec364c726c0fa33c9288a2e4638c52fc15232c4199e27a28ca90c222e8092132c970cb29c47ca79161464f8659661965d84ac45c9f09d2825453f242658b32fc264c71613645094a0c74f43e8264c70509414ad3d0932fc2fd4f0b332c1212fd3d50ca518b0bf674bc895ace052aba25c5da56598959962e2a1a8a2ba32d373dc17e14f1f51f2864949ea8a125136228928fa2b4b30928fa27a4949b31c24a4d8aa0c14f4568929363a9211511725c423d410548ba1e54f0b94843e9ca7383dd570bb13a2a4519421426383e89b29c31cbf09722e1668789f1452fccb024ca5142c38b28e54bc24cc518218a294730a15153d04d8932a413e658933145084d94f0c532c508e6145284550c51d451418e43c93594515571654bc2fd2d0539765094a80839c284970a129d4f17e31c4cca78e70e72cc5f82cc970c72852b43c55d2f494db)
(br 92
(k 8 13 0x2144090a484c70854ec48c59a3e1361164292e0928a35845652131c55a0e0b31065892147c9699e18e41c5b1265d81f8bb12e2146389309d18e9697e276508968b0a7a1432050d25625aa485989a2562ec419022ec458b353c14a5149f2fc5849d92131c930b70958da53c4e8a4a2e8a847921294a10b0a2e4ac5845845ba9e598418b308123ce505da6e2dc838bf08b16695aa21161166394229e41c95a42429ee12729c43c4794623e14e8b97604b88552450966256539ee12b26e458409212144dc9712147c49c3950f28cb709713a678bf3cc51427418e5093225631429e40a6a1467294e0f75144e84f4812149a8ac9ca8b84ad454cd810b31324cc14c59a4a14f3dd2b0a329e0a7224f73955104d4a728c929451250a739499859a2e4b8515172664947297658825c26aa787b1f48bb0e13512b394a710a29933484e7)
(k 9 18 0x21a26e36c4f90118a2025492108524226e41ca96542052d21a3e8137584609b63e921162196749ca1574dd1527a15a1f41f4451151741f4850c5292be8ae921654314a09211d436c869410db1f440acab684351525a2ca428968a4a4239c4b4b13142c24f47490d204a489e982484e503eac26cab2059ab63cc56c638b339d0110132c6d8e52ce16636c728f34f54504fa0e04792f152a092541c5384f88f07329c4352f116494a112b484c70a91ee29e4789f32c2a45d9e60a732cb3137042a6e099214c72cc20c61d4f50c16620d5d29e8f84489994f1f4929960a928c4f88341c31ca733c1964b8a88478929b624a4f8ce0a94cc32c9325d0f04b97e9789a8a91ca5751f0610db404a7065a020a932c5891f25c538bb07927c23e548bb25a5fa2e21e0a945cbf14e798196ae8429b65d85da6a19623e32c46c85404495412a4544a09ca364cf042a860a94f55b24a2ae9591f31c36c63853cdb4d4a1043cc728627ca134230aa89410bb16632c504c098e13e5fa567ba8a2b626e0f46589e90d0a945caea7a6589b97e284ab0a126e19e86ab60a14dcada9eb084d44d4a7584998a341c22c32c9b89b859a7a428d957426e658ce93d41c46d792a41b29b94f395410ad99658858a3e17e29c7989f13f26a45ccf11f1422a4c70cb29e2fd0d40420e428ada7618e8f8ad87d32d2149ca5))))))))
(br 160
(br 103
(br 122
(k 9 18 0x4b89114a5d86b1161765184596e35c50c26ca30b09465984d8b12441ee5b8599461f46693216228c9f0831624b8ad20451425cad0d92c49b84cc5693622e36c97080a8a5984b96e668a289b14a5d89b8b328c5c4919ee5985999a40c458a593327e4d8598a327c0a64f8a32ec5284d8599464dcb70b335c3340dca32b5531cc2a66c8598528b122c2c45749b12e5da2e10a25c12e5f8b12453f09112e6d8ae9a211a11a5889114a7286d86d9074bc728469a224ab09371161eea99464786689789a9493dc9396624e122334f715322d1708b8f744c9709f13706d44c7d2ec226488b134408911e68899116b386b28c1ee2c44d87d0d64888b17625c23ca339432cb0865a9222e5fa065585b89292728c2dc9704785b8fa4d91a09744c9f1351ee0fa9688b2ac22444d2d50c1568391311e528234428412944089b15659880880a2619ca1915046a1222ecc8812ba5252f055a2e2cd350550ce2cc19d434942052d2b4c7)
(br 107
(k 8 15 0x224528bf196798830e650c552fc972422668b8ee0ee818494e920423c1847b2b45f92e22c409b61122045693e4e85583a42fc692925b452a4214a8193a42813e4e97e2ac9116627a24a1e64baae424898849454b44956312112e19c315090b28e68993b0ad4b5330a99130c64b8338e217e4589e90a938408731211ac22cbf21a818399070b34bc25c9b91608199650c9736c29e4588192e5f8478814851b1210cb4d44349ea5a4ec468ab8cb0ee4f4a51351351f449d655241a43ba2a22a484853dca90488f70e6598929161255245252726a1071ad4b09744c4d4f72a449497893a262fd1709291b1ad0336409736c3b842a42435570a91352ccae892a2e204d909b14a2b4e715322e11286a761522fc27cad40ccd)
(br 102
(k 8 16 0xf731c9291b0a7885085514939662b6ad9252663b8ae8928ee9b84292153c53d4308521246c4d14f16c9b55c2044f456c7726eabb022ae2fc690e9058513266b38ee0775845689ba7a0ee4f83ba9e59879844a262cd0d10d22653c8308690631c59a869d88b85f81ac9b17e9bace0d6898548fa0fa494b6892ac224a5e5372cc28aae91707d2a5010b312531c9aa866c849c31ca2a4a24aad9362b6352a2a6e0a51128697e7381dca1a1a2b649c584a291b22ea79432cd03)
(br 137
(k 8 16 0xa886d9671524e89b92731c2a53f13d3dc1ee9989994b45c2ac999614fc4f4c717522a688869521ee31d37063a969283dc3dd4f22e3983b94a1675d4c74853b086854ac228c730a90b35842c29a94626a0b6518a5434585453dc5844e84e9612ac344a349c4942a8598ea07d15448a6a24a58426a97a1a0eab2844a8a408b0965214214a52ec2b43b8448751cc1cc8f08929423c528d216e0ee2045593223c204691f4564b286928a1f45290a63a5a1354cc22e33826c9736c68a4e13f26a998e626a594a7a4e4dc9091525c13a0bf1f46749d4507315f25ca28ad4ccb195229e1a2939461462942a4ab0a32441dc9d09a952434973dc1029a92104b9028b87311723c86840839a6a9b9766582c82ac809520bb1dd351068b81362aca93163ba7e1171ee54854a7e26e2c84c83a9229a9661350732ac890a323c214b304c9663e850d0126cc716116145c45d3515226a2252507d2cc5b459204d9)
(k 9 18 0x839d29992d166236588a30b34bd0d29e25a46d0111b4dc2a4434a1854aa631d57206928868419ee24a518b325e24a7497611224a4354f15a9082a6398830cb4cc59a2e2ba6388b9ca2861668d8ab4853d11b24a07349491ab61034946da9e2029b89ba6a394ae8b08a91760ee9b889045a6e59859858936ad8ab881a4646d4f1370bb59c11e73a9e5fa1aa294a1032fc3641ce38a6e1f446c47a9e598a78ab20c23c20cab41c1669e8428894943085f8fa2362ad070974dccb08f04f88b2fc5986598b4f5670b108f2fc9e86d902a786c8bf1a22242ac22c6923c1eccb0ab19623c458fa9b8c584099607d32cab0e520c2fc419b6839221622fc0fa6daca28aab8929211463a4b689b8c74049e9ce0d12745191b1ca13ab199606959ca2a5a5245946c863a9209d595070b34b52f09098e559369385f9171b224eb093b03894a0ee6289095b4ec1145287532c49d6517b12708345ccb11b594e54f445c93923242a7859854865a36a285848b953146548c70a928a598969b65289391723625cc540509)))))
(br 95
(br 85
(k 9 17 0xd758c2951319a25a54d810d722649862a1221265856d2d21a2a465a8a08993731c959ae6c831cd727e26c1f4548853ad4906128a3ac22d372a6818268d110a25a3483483490aa48a49b20fa57ccb0d1292bc8b392b40d2702ccf71b2938594f71b289849c9f8ce28c4351332c31d0919a26e49d031860d14b4524b31520ee6383b8d1152b282152d2923485192f40ceb0818c726c364818a330c24e92915167514495033ac58509103334434515032941524dd3f0da2024f8b398e0faa4841c6143468aca12b5618e4ac2a4f71a4368912ea24a2245509122a428758d731449c6b8c34d54914924c49c22c692b21124e82e9220f34ad450eb0a935c1b4b34d41ae95830a92224c505d0a28ba9590a9687b83ad4914910a6b92b19a424a907b1120d24298e1d631c8b06d345650d115265875859ceb4dc638a2a4e8187e1225d41c48092b1655245951528a294850d708aa92758cd14a4247708a9d6215810cd0cd1226b90924c33426eb09ae524429013644fc1f459c8f49c424f732c31c8085992b49c748af9674dc4bc26d374350357432c2452711613544c1969388b18ea28fa1761494d4690ea2e2a28a48755944dd033ac40ccd169424c10f70c11b22c52704f0d949c3044f99a2ed3506d1661ee45a2e08b2b4c703e8b311693848a5e0fa9ba062a224e5d82e89928c638b1344f5)
(br 99
(k 9 18 0xf50b31ec14c9f14612e1dd03085206348669260759161166b8cd09711e599132b4274bb0d724c0ae8382ba0639c498b30b35c49b0b1845a4e26cf510d33441d1328c274908869031ce2ca2c82ca42308f52947502086d20e938758c12b644c83a461169692116740c19a9e91302a52d44ca4a7e4d48687a830a268a88a91348571066ac61714b45c4f51b240c73b2a928738609ea4fc28ca1a069b8a492d27e286928598a349c58c670b3a4e818599252a640c8aa6eaf83e916898d22ca428b308935c214d914939c44c39d375144dd0349ca190d0eb1363d466a2a27a50c898f716749c26d371012266c8b3a0624e83a46c18c61271d424c7d0750751454d4929b209b49d031266b822c6113a1f49283b92d13639c3e8ea758738d94241b227c8b14626c4990333413a5484e88d92e49824d4539c24c19c7d40ca503094a0ba164308a524aa28cd0fa429320c60c625a899b62cc5d8970d720e4dc9f0b313e294b184583335c9303a91e41c39cb322619aa186b9255244b4a492609f234f526c11b4949092726e4d82ba5e2864f89340d17)
(br 71
(k 8 17 0x1ea44c6192711b2924b4739273ac3acd116f484484d70d10e722d3f524db18234492842916758939b22149b21208522c690fa29444c528ce1d66b9520c13aca307396f13a758a31474fd711651255247a92e09625a52468b06434909ee31830cd11271a25249f8773ac528244e70e70e72443dd2d3ac1227589b1ce7a8a50f72c24dd1318659832d134346b8ea10d1d649c9f07a9d64b44987a92e18222ce7149364b301849d3ac2749709d244609b613a6882e87388a1ce8a83ba4a0fa6c8a292f24a1dca52a49908b1ea266424bb12d0972f665a2628a32d270968d944c515091610c1134a29ea7b832c4192e3dca509d30c1162a52705b52c999ae8b828c3acbb1dc4dc244e722e4fc4dcbb089a5a7b96606d43439cb32929084dceb3441968989f93624439ceb2a4f3)
(br 78
(k 9 17 0x4f8d613e3ac618da09f35c770912c42244888512b206458c31a42067590928a186928549ae46835c770eb1ae458868869ce525210eb0759ce1d63e9161ce4d8a512f30c3ac770ad35d0308191626c49885344750eb1a24347b8a48e724a44c3ad3f0339d625c9b5c4226a2a1220626d27065ae26188194a06c8fa28d1312121a21a7b90329449cc30c32124b8242a490a0855152d0a339c62c9091540ceb57c24639c40d1524a7583589729412e9fa1224a25cc301f83e8c327cb2ace3644dd031ce3a52760c631250c25250d1a214a6d9262a48a897a4e1165245b07d2141b64354b1271f4368750d71b64346108b2a45145290a9689a9b214a116548358830832a4eb04724c95845a1a28ce70970454971469b8e714a4fceb12b2366b8554591d21166ba4e1d60826b8931f40da3a92224e61a064c82dd2d236524738928cb0a54045153725e50d031030cb49c5b0a512732c32d132125d8264a509fa2649ca283b94524e16d515032944d9960a532d0925c25a12e65a2628a8488d94a7ba2e1761dc518a90f735c6888993615275820cd726e0ce4d89740c34425d0330cf3)
(k 8 15 0x42825c851ac338750db1522cc8d0ad22e57c40c971172a42143a9324586d8a90cb14a3dc4ba2e0d940445a7e1b2598d112719a35d0320c36c528992a63d8294549ce0bc9ce6692d196a282f27399ab183a9450d232c9b0b6a92116608549ce4b4d705d94a2066b86b92e0ea458921321762a845cbb0933dccb075176b2a2620e334c34343045d903103176968524974fc146968cb0bb2946b829493334f70cb09f14a5d8b70468ee39c6c9661663dc8189f2642ec2ec9108d13e29415d5448d2ed031031764283e9524d8454f5226103454eb4552540c4f92b1a253c66868a26a89332125187a8d910a13257d031b632c494f31331e640c9fa2e4ba6e1321522cccd04fd492a4738db166758c306714a1b24c824a2786720ca935c45d0946c57)))))
(br 71
(br 115
(k 8 18 0x10718e242a79d622e5685ba121ee2c4f512349cf31122648b10231cb721a45c5493621a31c9f12728c4ec9089929424a5685bca795f1363190704d95a3049915f4dceb0eb45c5148b94a1522950936c4944847288b9525289b1374244242a4a54f42dcf532c48431c7b94f5145141dc9118229e4da4e27a49c908a2a028489b8116518c109e314ac9451b62952553c80858845925564848a54f40b436d4514a569d60ea1327b8911712c4808b8a920f70915bc750fa60892927126639ea59845ca921a22a49422d1736c3152106b2b42b4c110d27a5b85b8c13a4d7)
(br 123
(k 8 21 0x9b8559ae27a35ccb28636c5988a91753c910659522ac22cc52a4868db12615222c9f0db25c4e8c71826b9171a439835cc51f4434244909ae36c5986b93716641d2718e5289b8d729e49d451371a258431c6d8d11154850704bd495fc54d4f11b55c31d3b16729e8ba7a2ce524236bf96650d2d3ac2fa41ca7a424b429e9092d2668689f896a1a53c4b4b35842048b8c7044aa690a7a8988b893859a7a48d6704fa4e54c63a0e35c5bd4329e14a9b89e896aa64fc63a260b31964b89f0b31a2518b71822ec558c7454f50cb0b329e48513063a5a4dc979272429e85985da2e166204c10e216645c52ac222e6d8c73d509)
(br 107
(k 8 13 0x2c863a424344b8c2449b61dc40860a2e3641ea6d861044aa61cc89845c3330c6b31cad06b11331c7484b89914545cdb14a1d28693a0938b60d6638608e65693e29614b1ea55c3322c22ea593e20c5bd3701dc732742da1a5b83ac484749168b90d2ac31427a62a924353309b50c11726c4f3cd2f1262be1029e85320e25c5690d44c20449a424bc5d2456343448897a0e9d93710744d5b25e2a6929372262b54509b2946048a91711531c5288b9229e8304308d290862a123583184da9618eaf89292e22e6589936ca9)
(k 9 19 0xd91373d456457d130d62beb08e90ab22416689a9e18b49c2ac2cd13186af91b11b4dca7a7a6582a4cb1092444d8850cb2944f4c30b33d4a49b61331e64d94f08d8ba2c47496608b3d4a7a267584dcf513f09b49c434bb44c2ac53ce50a79ca9782e845a9e44c7a8ba4086b182112588305253a5170728359167a8a98e555c9da6e12f0d640458aae1664fd3b2a44f49da427583ac9392f2cc4fd1330c45c45c8996f2465d9630ab26e9984b8f51529f884a36176236424484e525c54a4e6596e29e1ea8b824a5852d10a294156448bb3d5171174fc90a2650c18220c2d92326e2ad271131134dc7a88ba760b6939232eccb089a4e4bca198636c9f045cf527e2469688b92355d13025d2f2cc16697a6e36c52c318970631ac4dc8b93f0fc1ac9f1b60ee2ae5693222e49a267584c87aabe3ac3ac3ad5f1329783048945d4331c236af84ba260c67a844c499762b45489b14a25c2ecf545c4c826c5d1462ae15a304928365634bcadabe2ae14a4ca4661836496b0625a8b9570db13624c9944c30c30ca310d2942954b11b4dd3b0304971d45bc9793f4dc226568c31763051712f0c125c9ba7612f2b42b4c3176af9ea638ab1330b70bb24c5849f45c2dd5d2a65249f8a4a4205d2044f92130c2b4d111713f2369d9492a40ea5d94611b45c5252124a22e186b7a5e24a45c630f514a4c9b624244c398bb2860ba25c4e98629649850c6322e264499b61370d2568b718352c46c9714a30c6b31c3a42922e88945c394b114627c46ca912d4fc28c488b13444fca489f484ab3ad07))))
(br 79
(br 139
(k 8 18 0x24c22d131765245985ba1a50c22617616cb110615a3593a09744c27a2616cbb0d63a42ecb120444c5da1a658344584f52dc3b8e604b9968992b26e55825c9fa268383d4b30bb4dc2cc848f5204838939961763350d0e90b12ec9d39c274598ab1761969ba061823646689d1161cc5d9861624541667a94908949422474ac24084942252f0ce8988329226cab02f96e1ac5593a0ba54c358b10e9274aa96115313a5b8558772ed073ac5bc22441c8992f274eb0731b23144489e2964584ea4e0e950ca7a066b8a192108b0ce204a188395a286449031ac9b82f9011571431765548941c5693706b275130448ba2ae898cd0891ac2069783ea4e809360e6484a584999a41c8994335cc7)
(k 9 20 0x2a42a53735c7b9071cc1374945d8a64242ce92a8a22c689020d61ae3486b8ad1a2398910d13ac3ac7397630c9d0958d61868398e2562566b813a939ae08192e6ba5625626640cd70e60d6599ce08535d130b31674acf75147a8eb2cc6291329e4fc568899252dc3d460a0e0974acd706b18a06b3dc62a2a16e4486b9b24083592b1b61d65b8a30d72b49d54c35c1b654a063dc274e70d90d939cb30db19a518738a32dd370db09713a6b9031ce8686c8429122b4c72641dc24625cb320e26c7321a32c3a44dcf724208b2a481a1a6b82444d94f2565d9371ae4340ee39a8a2b4e707d18612741ccb27414b44d430ad35c44cd10918fa2644484495a26d07035a269b98e3182c44920e20e124cb12d1826b85d8c50927b87b84b8fa21241c4b9962265b8eb0e91521571ad210eb4bc25d130a93dcd706b30c9d0bb1ee176958519061225984187744c0b139cb33ac2a4494eb1063145b84b9666b8899271132ec5199619635cc31372fa54c86a0e4081ea24aa792b39c295032cc18259a7e4bc3ad0705d8fa3444ac833dc13a839863986b83595a3449b83d4d10fa29415a9798635d0713705b2968385492e11c6ba2663a7609744c0448d64e92e0fa6688492d13a49ca90831122b47a9166b87a9461b25990317620e0224a313a244d115a2144707320c6b89b59c0ba8387a9623e8b33ac25e6b8c513a6189f89b0d60ba26c30c6b07d0891acf541c0fa448449024046c89d35cc70891071f4224c70f51ac12b242a98a644c54cc50a9a564d4710908a61c5270968a90f51f5531acd70899ae1ae8390615f1d635d132920fa9b86b9ea1d626a898f51768388982047d35c848f54ac7712d1493acb33dcab))
(br 47
(br 151
(k 7 16 0x12115236c8685189b92b2cc2ec1d6a48f52cc9d8959e64b9ee30c0b344ca78ab20e11359d251ea5249e884a6e46cb320e30ceb2563dc1667a8a49024348d90336c9745c13a898ab27611744c918558972cd6710d3dc45d370f54ac3ac44d1741c41cc32dc13a55855a361cca589b84849d1222a4ab3ac4aca59ee21a4ac1563b92b2a42a4db08113d2924acab12b4247b937236434b325cd7)
(br 159
(k 8 13 0xaf8409b232c20ca50b32564dccb1ea4342c265a264dd170f71ea32cf325c3ccab049c8b9963dc9d8f525c75a0e20e6188d855a424b49b10724ceb0932a43cc9b890a0e2a47309ba265844352b25c49c13a2565492e435132366583ad0730c32c2cc89854ac240840a5612e4e84ba0e0cd24c9da1a7b96e0ce28a28a4991b21a6588b14525602c48153c771822b495a6e434b314525620ea99372361368696e73844c2652b26c19cdb18625c25656833a264580ea899321ce5287b91a25cb3096a262ccab0971131861dcab1571864349b41cc7)
(k 9 18 0x2422cc2ec4ea4e419371070cb49c5994321a2ae48483a261962ec44d135a4ab2de434a294332c32c819b68ba4a22e49d1b065a2e958838db0b33cd3711312132c49d1b0b34dcf725c28c40c95a6e07b26e818f525659859a8626e7b8348f50bb3ac25cc318212130c519568398e0f30bb22c6d8ee50c50c8320e12e514cb07a9220f531ca294a12e759662863d48392b24ce713708128a2569b850cdb31c12d0d0c72942a44188b0a92947993a4b825c959522b49310d18e61852ca99372564847b8e625640c7584b86749c1748b11a3dc8112b0f54f4668f731c58495a1a5984ac4595219c22c9d10915d22ccd12d0a9aae4b8e625a1127a88b1527582e86b19a3647a98e559ae10632c4c8f30572cc2ec65abe1e632d170598732366586311b19649865a061662560e65999654c2ed431a32a68d8659467b92e24224243445d1b25c49495abe48c9b82048d9ee939b61760c645c5189b9b646ca990d25d0707491325c5d9271210cd45c3348ba562ca9388b92724284884a760e622e584971467a9ee2461ca4d840a2622e5484c96622e46d3b2427587b840a4e4ac49c5bca32369b9e65b84b87a8b5a560b13ac81a6e24e2d64249754c869662740eb2644daa61027289d0894848696e13a12b514f732c4ac1261f45a5431d5531534ec3350d14357c19631a8a166434f31532562cc869451cc2064d8b31222945493b4dcbb39d4f)))
(br 39
(k 9 16 0x7491332c32cdb25c1ce658c341c59826c22d133cc1261dce74ac39c7a96630c56c9b8a91372cceb0549d61cd070899526596e0b72ac4dc868b71565989d92e39c6d82953b1ea156898558b749c2947332cf712b1962946d88b10709b1ee41cbb1521b65189d8c11762948d9964b825d370e65981ccb31062042cc28c3ccb34dc28ccb1dc294294bb4344349592e73826446c398573dc1cc8d9b2598364a926c264798cb0a925cc50990ea26c4485992e609ae166548990f620e498fa3141f4cb0a935c32c2990d1ae44875881126434204a31dc3ac8b8ab9e61e66c84b9964d83e89b0ee48426cd10772a4214458a91361ee4696611624c55c9b45c732dd4f18e0ab3ac44cdb03ba6e166959ee25661853cb30b309e966558a7a364dceb1865b84ba0e0999523cc4b8c126c43426d372cc304c30971021cc6681acf51364ac9121a1661222149b05292e3b8b1a565495607726445c9b0991125596e6b89d83b855a0630d2b08915616e3ea260ee2941ea448a528c28c6092e14a54a0e29220214a4493d45c554472f216e2a46b12514ab384cae222e868869672ac9b04b89b112559ae0fa2144f47a89b29457c8191a15f21424c8d12e1f475081a563444ac5e4771d42153d264b331d2f)
(br 151
(k 9 14 0x4d89d0e646c4ed370ab15283826c5684d8ee1ea5988945c1dc9936c11cf30a79d61563b8db17641c3ac6b3dc0e65998622e12e22e338a28ee5489b9710a957cdb1862562124ac428712a4ab02ac7325ca78558ce3dc20419c854dc2564ba8a599ae1ae1361364e8428a9033a264e9ae20644c4e8c31acab09914325c468c30f62ca1d450d2314508e3584287b11a399365684c8a90ab26c6888924c5d81ac4da5656c26c9590959c30d432265182b42e902146428898a283aab22e9320e64689324613d3ac6b8f53dcb331c43446c2ccc30e65591b11253c2ccc33ac4ac9b90d1452cc8d9b621221a4d8b32ed1707704b9666d83b9561231dcbb3dc1560ee729d64ac3ac9b92b4ec4d82cc898932043dcab45c6196e2924849590d0758ee0a919a3ba66558db02b87752c2650d0910a91dc9e9560ee469660ce6182a47715513d2ac86a664983b8424ab2a49588996d2765148691b2cc5142cc991ea6d92e0932a4b735c15a59844cad26c224a50972dc5c4849460ee598ae25c6d8599861365b85989b28c990b311319a2dc9924c2640c23e94a1321f47509b0d60ea3e9022b435c5287d15214a4d8ad1dc28c899120e5242b695912d27e89949214ab04c8892ac730c20e6a490d25a176449572064d83589b07d2ac2a4d716649844c35a0e2ae4d9031664ba2e0b607328d070ad0ab25c2ac891372265b8d60b71ac3383588e5989588a93d2cc839030a34dc55d131dd3b31c2f)
(k 8 12 0x1133dc2ac909d6598398911366588132c4589d0f539c3d4db0a92ac670cb1ce838c307a9664ac45d0712b20e7387b8f53cc2345489b15a15226c7493a6583b9072ac6192e1160811cd131134247a8cd066a6e26c49c9ba26798418224811a22cd1320e161204f53dc46cc312126e26e728a91131ea598728a941ceb2dc08988e08e66936164b706696e26c7707318624c548d612b22c0e63589188e4d8972b41ac838359365587b88a88d44c908cd2ccc7))))))))
(br 172
(br 144
(br 134
(k 7 13 0x13f29e45845a261ce9d82ed3b0faae89f845a9e574cd08fa8615729473a761962ae52a4e24e4d840ccf0cf2ec4ecaf98e28c5584e9e65c850c8b15f1669d99a9284d865a8e0bb27463a762be1cc479ce9d84489b3cc18cbf13b31c3ccab19e5c8a18a191614a18e39d634ec33c5ba7e6694e24a13a09d2345da4a5c85c93b3943a8a38679ca24a63a26688538a59272fc5b84e91531c4bc93863a868385b8cb4fcc3)
(br 146
(k 9 16 0x27647d271272dc53ca99ce276478518aa92d59c9794312733c1ce8391ebe93a2fa274ab12f0a32e425c8f1492ad8b09a899a0651c9d1274ec61cc525ab094e5bc33ca7839a0e2fc2256107516f5445889389d96f3ac529122664bd8b0e7112be85c4c5276b091e0b73345d88f1462945446790a2be1768b98a5c811e2e91210a268a914a1125888f8d117e3a83b8751121cc6598a5589e13e53c9791f17e25a678a4ace1ce47913149176839432757d09dafa32ca495625e2663ac4cccf2e447c67956c58a3867a0e53d531711352922b69da4e2668394758439c4b91f17e49c39ca79760bb13e4e88f1561ce399961ce798689461561e67393b3ad6f1ec1a241c9d0e61362a63d96325a0f68194310329c6685da7625a8991263819e81a6651c29e6791718ea1829d2f63c15b55527296a4817e759274cce71132862cc44d6f0b32e450cc729e54d3b45452441cb7ad252c54c9698e296b08b097f286af88394f18e50ce70cf1350818e72e5435a455820644a86654a894757c4cd2d62c44c39c2e4cf50c59d270cf4cc83893a9231631ca18e751c5252f5f557)
(k 9 17 0x5b84b8a717c29e8b93e08927c2f9ce09b50c45cb354c554bf1170538c317c4f8b71272fc9d584214758a519610a9d8e707d0f22c45298a4786286286594a2156126a558a38bf1675242065297d0c35549aa86206ad98e13f25a5285292d54c156ce9534d4c2879aaa1861e62aa1e651a6a654428a798a5b4b9212cc84d45f93e1d427ec2935075554a99126382e59d05c99a31c75aaa22e629090cb30c4b49a94ab7a3e23e5b8ab98e2fc55cc322a25d3f11f52c2fa9f91f51c3dd330f316e31d3504cc8f18e50caf9ee9d89d8428b923e6889717d4cc8499e11221422a10ab08c35c46091e11e22e23c9709727c5f4b723e0a625ccf2462fc9d0f70f74cca39270f716d25c8aa7e4d4ab32c3446251717513a4d5610d116d624b09ee47caa89990922e2aa22eb09120892c28b95726c810bf18e61a5a89829ce714329e5d84b4d131c5249f98632c2ec4fcc70a752429cb0a5a47c750eb0968933ac8f8b93443dc7d14e14a6589f87716727c6398655818e5399a44c7585d8a32e418e49c850853ac3a9553444bc93a9e12d2ae9f855a9261abe14314e1765ca660c729ccd0b9344cf0c312f26a63855855aae15530d8f29247c5c8c588faae638e74fc2ac13a619969989a861a5a0925c8cd2ec2ec5c88f0c52ac524c312d31c2ecb70c347ceb45d07)))
(br 128
(k 9 19 0x27608b99639d3311f4ec45d3714326eae850c2fd372944d831d1f44c61a1a26e59c44c2ec8b94a0ee618899368685daaa5252f51405513255c32c7518a4d8cd04ea8a6185145518a30cbb1572950d0cd065a8a618da0c519a1550d0ea2155d1a293847d85544918688999b621e6393708505590a639450850ea598a549c3d4156679a21b69f8b31711862accb15339c344ae8a718663a460974fcb495d0ae9ea39ca298e1ea8795708f0852745587aa6e0c132d0f4cc574aaa4e05393a2ec63957614a545d3d10d0bb08d5844194e4e84eade618868e654c30cab047c838ea1b4991660ee1ac388b32944498e4dc3654f031d0709f274b08b0a1e618c11f445c8f88782ec671575845f85f93221e65a2e52861a4ea285588696f10f1cc5593745c2de61a4e9d8738a595651428c8188b1172ec6d8ab4dc29c45d0f05591224c458c347cc73d431c7394b15623e1e62745597e2cd370bf09d344638ab09f2cd273ac4dcb78519b24cc365271551b2274bb10d13731c5587b2664b85f90718e0f667a9627632ce915513a52cc344d35)
(br 116
(k 9 17 0x81824523594584c11372b653c33d2f0cf26e13e55a3ea8840ae2047d3b2aa40840a2ed88492a22e424e4084928a2e4cf2e22acb10e51b60489ca12259ac228a60a4e1ca2cc53c658c360449c6d9ce9191f0aa90f26e488cd2d226a394b1075a6e43c8fb0226a60a2e9e8514b1045c4d14a2253513a4896534224e2049d91758448d8116513aa4a1a0ee26c5387d18a0eb53c4d19a4f419e26e39d031b610a39cbb5446289a912388410398429460e740ccd544408a20599462747299e22e618679762fc18a61a062e247ceb1350cd5c4e72446c44349d09210309d39c6794648889ae22baa882acbf1032cc40c9f0c336c9a90d2ec40c4e8db22e4d48692e27640ce52c447c1d65fa064ec234c3053a4e27c878bf32c2443348d0fa274e7305250db21a2aa1b6b189d4cc1ee869225144f4ab1026689910a27445c5b8a49ee7587ba2622e61ae226a29c6d8738a72cc244c30e749449473a06a888b94319639c6188ba7627c81846a1a1172754f14e13a13a34a4a5884893b09b2a62ac39a2e16666899a260e6234c330515)
(br 108
(k 9 15 0x13358422eb0a6e47c44cb08e219a44c4dd1705518a8f839448d455852743427e8f886a4628ac0886ac22c5550990e6099604a49022946041dc9910d53c52d3310d45c91033d1f226458a789b9ea8b8bf2c428a31cf50912fcc30c30869221864e97e53c668205451495bc639eab88a78aaa661869391721e4dd614d4394c284494f17e2f2668a79ea23e43cc34d5510a48c73d441c619133944e9350e51131173d4711355e4619621070ea6092243419e41ce511f2cc4cd3713354d5109121a5589d11631c8494921a5f8c31362aa47cbc8c70f32a4305493d571048a2e1171ca898fa1821f4f509149c41ca508989114a7b8cf17645827d2708141c879861820ea5549114a1027aa12b0a5a27e2e230d2f13f20699883a9226641c86a2e18293832d710b321a235134d51509d0455e430a2ac4509d122868bc9ca588488394991f44e82e91e1cc7d10d1e4528658ea26a4349d2c5c106193aa48890c11ce33c548c71c41967a94f20e05d33c798e72c44490226e19ea98529ce17e33c73a060a299e819020ab16354ca299e32c274a293740c9f0811622264d89121230ce55443cc2cca787996e43c28c5491e1964f9022fc2a4174810550432a4cd09b1d42a48513a294cf0679524d44110305f9968b8938c343c2cc879e62fa1528b845a6a40c49d49113394cf14922e8392211720e2fc4f9966088189b16644c5f9070b3304c758525)
(br 132
(k 8 17 0x11302ad33584b284cc93ac272899a8a9e88ba2e24d6123e7a9851815942047528a16662a7a3885488993a08ba664bc29d1f075264f51615153d30431571014a8b88793739459a7ab091f2e24884ecc084fd6124e8b91f4f447d715542a41d4528b288ba8a1551d4814f4294f507514a9bac223e0e289ae209f1b60ea598629525c56103aa262aa9e90247c9109e9022643e8204f51d44e96528a60a5a1ea0639524683c8ea1cc408aa92211e204e50b29225582a4e523e0ea9393a9e9a213728a598e514536c68aa213d5e415127a5994f33c2a24f4b313a73aa61ce6083883a85f93a608a731c57c26e658f51374ec3154f39432cb3059a5a1667a94f0cf29e9daa6b08388a98c7304a28879271274f459d4528eb08a9aa26d81cc7113d19e468752a22044b4ab84f4cf47c0ea5d8c313e2fc538ab5945441753d32c9111f24e24e2765d99e1762fccb0eb2a432c678a71cc9d34525)
(br 164
(k 9 15 0xf522a4f421e9e88ba5a548a2a3e22a4f44e87907915275a4a0c54947a9151454f48f9860c709d45c59a7a494134494c3166314494b90c513a2e5171e42243143c93a3d45ca5a087a4a4b4f5059a7a4d87d1255943ac9d09394b26c9b92d314a958430c4f51713d0ab2244e84e98a0baa2813d173ac5ca5a0a347d351554558103dcb925a15f434c514e2fc2fcb19763cd250bf10d32d1718318345c9a8b34f52758458441c738b79612fd253ac1164688788f28c3b88793628a9e827a9394e30645c45d5f28e5f88b9274fc27a928b32865942cd3543d61092a5a4d50730c26a8f8968968cf4d44d51f2e445d3b13505f93547d2d26622e9e872a1e619156049103dc4f4b31250cb1d51f24447c4d93a16663845cf713631c7391e26a32c4d863a4a3ea4e12725e25d3d18e2c224a96863afa4d50705399608132c598c74f4a1a1e28a8f98623e14b4d527083a6a2244dd751ca968be8c708927c28ce70752fd253ac0995e52d2660da2243e83993d2fa3a93545c31c594739021991d4894944cc4cd4b454f530427e9e88f87a9334f50f10f10f4f4634aea6e9387a9372be52cbe85db0a5d4aa89b93d11e2149d45c1744484c861927156728478c72a45ca7a5d4aa935083a6a5d49d05c49d4d51f4b433c14e9e83a9762a44491e17614629c5da7a40825a48a7a2963a8552ac5c86653d31c1075f53310725e45c678c752c2fc8f8c75bc9684886194e8783c971152ab8cc88f16511eb091f49c9d494d1)
(k 7 13 0x27a1354bd1309a94640c61417230d3d3d4bb1d68f81722751f4d44d4cb13d39481855aca91843ce513d3d44e8b39530f76549b84ea6a8985d8f520629640c5db2a2151f107226b2a5a19e23c728898c327457481b16274cf206172488730cf2264d85c9ea30cbb067b1632c47d532065584d49699e19e878cb5bc3d423c5c97615f1e6654559ea51814e7a95d28c818e61e64e8799229b84787a97e55c8182ac9f0992fd1f3ad25)))))))
(br 154
(br 128
(br 122
(k 7 13 0x2a2518db0a716e4584b97611a25d610a717e2ed4914520e35c53d1727e28a2ec51a1e246514cf067a46b08a486b93e33c53c4f92d19ec0889aa29b853ca4a8a2aacc9513125e52f1cc2243049904f24c5d83689f2a4544970d70bf13c8b0b11163e865a5624e1cc4589729cab0931762ac890d6538b315228c1d447d812e25083448927c302448fa3325e424c3a88930429d3f25c2fc678a714b55c6d92b22cc7)
(k 9 17 0x33c60425ccf15432c6388b1a44cc5f517296a2832c458bb2dc264db09727c59429683b026385d89b92e31ccf1f418e978bf23e5bc0a11a43e93a9388f8c7604116878e614947c52cc709d0d222cbf11f6042649f43449c4b88b2ac5bc9389398e52d1310323e43d3b09f063a2e9582352b4bc31d270bb18e3b8878c747c19687ac2127274a58972fd4530c112364751822640e66091a1a90a71ac6907b44c654db1032fc9d09d2a40b31564584c8b331c751420d2548908908be27c5f93a14e2fc4484e98e2a85489d22646b0204f93a33d6116131c27463a0e11631c8909d53c52c879372c2608fa0a953cba8878db23ec2832d17584274b0a263a453c53c9718e97822c9d15609d234a90e22643d97e18221e5b8bf2254535c12e568548991161324f8ab0ab24c58827d572747d05b8822fc2782a46389e2747d2aec082ac184c72b4498569521e453c7d1620774dc8d11f2754503e98e0fa3983e84f8c60fa53cf327413e4e89ba3e9d83e9332ac4cc5852729e30c30d1f514350a316635c1a4bf0691ae5585f86931c22c6089d0772cc588fa3a8978e713318627630c9f0c32fc6893a1462743ea6e13a24e458c18d1224c7154eb0cf22e2644586782b92d514b09760ae4bca321e87a2e658eb0bb39c6d8a313213e32cc305f13e6b895917181264bf10317617e6d88b29c9d06783b97e25c9913e0cf15c4c89d22c2ec8188b45c2744b94e9b843c7712e09944ccf18627641c6793e0c325c4f8c099e485170bb09d30ca71cc45c25c5d8a3116678c30eb12e6b83486129cab096867a8ab58eb01e47726417e4c8f624c3e90709922d7916b1755e589175484126b5ac225e2868789f15661855d8127a5851731ca5))
(br 116
(k 8 17 0x28a4dcbe87d067917236a597d5c45c8618608a1112156588fa1452c43e8449822a89e846aca2ca4c8893345c8a55a41d65284599a33c898248eb0bf2cd1b053c8b0491f446c5994e9ba8a35cd729d0312e2cc5b84c97e28c5d89d8498b71032fc8393217e8f9d639c1f4cf2e413e5c49f8c620636c41c598d73ac24cf714a4c844d4f4ec27c3b8b333c73027d2b20e20e4ace517e3e89792b2942942fc912cc1f426e7597e25c53a061460aa4495a55aa21071ee918eb0a2a563acab1ae17e27ab8a3614f32c99a2610d2fc4fa4e13e30c6b8a707ba6ea7844a4e9d83ac5514a4f5171651331332ad3b11b24e9b865a4667ac20731d68d87593b226558658e727653c55d070558c35a49d94f47d5111329e50d1501f4556a45c8cd20433c73833ce72e4294d7196172a78bf16917b2e51f4f521)
(br 144
(k 9 15 0x6a44e8d146d4751d692ae55b0a186344b4aa2574a787586ba3624e46c835541aeaaaa609d62cc7079aaa5c8758d755d8b2c649d6958c938c718623675aaa8f847d2732c11675861ac649c6597e053906106aead29d88b88b93335c28ca50a549c55c7393322e47ccd33c54c665552e2a7a7a2e22a223654c638b961c31c8db52738caac22a20971166b85ca9e0bf5852755452b3219e32c08127cb793a6b92f5f44f4a8a962ae4bc20c6ba3e32c35cab91f1861ae398895dc39c316a1a3e758738aa95347c54d0305fa7a65a4e23e4f4b095b2fe30ab785285d972334cf4ed6949414f3dc398c713e25cd70ab2e429e6b94a15547c65a4e23e32cc30d714f33c528cd60450c5184e8ad14b1ec528a34b44fc8f8ee1864b88f94f24c45ce73ad07048d6727c9382a52d18631d3f13b53c3ac63a3e12d19a18e8f9820ea294a30e427a5445c8b4aa653d1f15b27e18ea59534b435c31cf74ec4f0f70999ee9684fa7635c5f833c6b89297e1f5691a253c2fd5547c7b02747d60429e4e8d212e3983e87b1865283d9512accb068a760e6658c345513)
(br 164
(k 9 16 0x16133c13a3e91f2aa434bf06d93d584a91612ec27ab08bf1565983e89d304604146598bb3ccb0821ea79e65f85f83d92f2eccf1272766386789398e6897221e31ca586390f23ea28688b3ac2938a29270c736c9f0a291708bac2938ab27443c939465f849d0721e47c47d3d4ecc306b0f70f72cc770a2a5e8f847cb8a9e166b095111f4bc970bb13723e4f4b339c1a2518830ee13b1a45c91725e30455a0e53c47cb327c1d416679aa20914b583048a3e4f57114326eb088f8b912d274274773440f63e8a59226097e7586086c966166a889595618233c878a2a5e25e4ac608ad5c4b08a59755446b11b0c10c12450d1830933044f81449f544618912743ac5dc8b1525584f89d2e45c48b98e5f895951171514275613021324888a8510ea28a4c98224a41c9b94f60c14e4e81f94213a48a2e1612a4cf36c2aca289794f0b343ca714f13a21e53cc11f42645f854a9ec0893854a5a5445ac79a56458be98114f4ac9384ca1e25eaa94b4cc6041829b951122a2af27b82a446d8143c1a569040ad645d3714b3041423046931c2b46949110f6049bac2117274638a11225ca7a6b84dd6124e4bc6652516153c15a0d635ca71d44189f06d2ce21e3a91214e14e978ab1f426431c752fcc113329625e49cf72d258cd10e62ac688c713c24e46c9912f29e7994e5f8750754bc27c8905fa3631cd129ec18b90d1052c75305ad24449ccf07521ec0854ae2bc860833c658d71461165f8519764885f85f956608b08ab2b4751032c231c8d2e26c84bc39ca30bf166c18a7a7627c678519723c828956a8854452c752fc3046b862ca71522ce598549ae2fd1b0bf54c14e4498e1465ca1e30214e6ba6e035a36c08879a221ea886bac221eb488ba6e1a22364897e2e48d4f4f5)
(k 8 12 0x4bd1f09926653ccd11f11f264d70b194b25e2fcd713753d25125236584c30990f725e6b8408a7a6e2accd1631ae618baa769586b8771962fc47c9294f20c4dc4088912220d8b12f17e35cc30a5a4a4ad333d42ec25e5587307329e4cc559ee4dcb30cf0b3264458c33951309d97628c2dc5f91f20e6185988f9767b89d0752447316e2fc244c3047d53147274615370732acbb1f42ec7988b2e5130204a30e6468b90a32445584dc5c91a1cc5597612222c3c8731f4f511f1760fa1628f9562cc244558ae91628c2ac8f8831161dc9d2fc2ec4b4b317e46cf73acd1)))))
(br 178
(br 132
(k 9 17 0xbf1eea195b11353c2e28987a9b6998b3a760db2665fa3617144cb394f4bc22633cdb236808a596717e13e19e549132ce9f8ae8639ca97a3e33a1ee6745f8db43cbe86a4db5a40e2b8ada1ca5b5510db40443d614ac25e47d7b1435a4c71130cb47ce530a276a982864098557c2650f4aca10b398e27e8d89fa4e2a65a455a5680855863a3e30467af22ba4ac5a48f9272f26387297223ea99a213f57c99819a3a8669029598327633d0f2260a518a226729524ac808b397e2269fa4eb08b1835d1f5a42ce63855a564eca795361ca58a98e518634413256ca198e4ed2b11e5850f22621e9988f850c6baba43c5f98e18ec786baa618eb385f9b68db029e844cb08658cf404a91b22c24e83a9821524082fca195247c899161712c27b821ea29ae2dca907330c4082a54532d2b0bb04c8b79423984e9763a84058529428452a4e08f1261f501182284409526388092b0cf2aa50c8992b314302229322022648988099e4aca516120430c284c112729c28d710812e244cbb1d4db1a2968a89710275890d62044bcb959c8f99e23e75851caa9872ae28e68868a86b893d31c31c11a6893b5c4a8aba11323e63844cc727c5589e9ae15f35ca91272d21a2b09712a267aa60a329c116af8c31360a94f50f25e2be4f4ab35c43cb7065a264bc5d90f1464f82e4991565fa561820812a44c8304408b0a561f9511a24e88d96123d5f2a6147584979432a6b88284b084eae21f98e13a28e878bb1470c71aeaf92729c29c6b8e753c274152b0982344bf18c21eb09510a3142608d11d429e2a49e92d296b08a7ae2544cf36d25)
(br 128
(k 8 15 0x17613f4bc5852318914e33ca4a4e0e71cc55a56548b4949066a4616922d275745284acf528a2366b8a4a4e5398e2ba5c495897a9261887897a6e0bb3d45289b94e3326187aac2919131451323052b36c21e24eb0891a6e4ac63863a5e7a88534451436cd70a51ae44c2a4294eb07d49c29cd70d722d03054a4e44c294eb4fc264294eb28a14a899b6bc85d8bc8a294e26c264d70a71f4c70639321ae81a361d62568985389f2564fc87a8a3986d881a360e69f92b19910a0b25294531c8b5ac584664348da07d256b8a8a314529860d668a5a14e2063149d84c85498a0c357d712d297841a0654cbf25e25e618cd2269385383b9323342a4c547c156b4a561162a46185f82a55726c2fd4f5e446d8116930222c29c7b33425c53c678bf1968d976584a551424e3e8a31995b4750448a11463a831ca7152296458c4a264ec6194a03194e2ec618a92946a4294364775e462932a28d14b42fc5b8a75550d)
(br 116
(k 8 19 0x6b89b0bf1849d132294388911425c4274c1171525452ba276176898b9186729550729d61ae394284db5a460835cdb0c31d6728cd5c43ac918c30cd4ac4ac759cab0a7a544274668b894208b1f418d0d30413b274c1172a486191314a6d82e49f08da864cc9786654f4dd032e2226a982750310324549137256558cf0a52266daa2928515710c31711226b8eb12b0d730461a8a256434a1172a489b92b604494a795d14e30c1372e4a297e19a7389d9ae17e61a0614530cdb54515)
(k 9 16 0x5d92b18629e44c17e9b89d14b35cb08ab40c3168196354d2527e1762868a93b042a2617628d152e43944ac89a2a47cc30ab048a0e8a8bf3ac13a428bb1f43dc1b52f1761e42ec5f9227a85d88184ca3e13229655a0e758b7867972b187588399e2865f8b744c08126e468b7156518174912ec1d6488ea7aa4a68872a8a09d952628b909931c266938a713272849ca58bba1e9996b584514b589916b30c99a56087a3657ca58c194b49cb5ac2408bc8d197946c1ca61858cd753d1f053a369992b5c42da3a84c8264e512b13729ca91b404d2046d152638408991d4f50559ca274409221cab08448539522ce1ac369ca1868f8508d723e95895ac2a29820bf29e56c2fc7ab16585270a118e9585c8ab47cd10eb21e41c6b17e2368f85491e608b48c117e558a58afa6641d4b21e2de17ea5a9e6b8c31d6b084eca952caf951184959522749394b09d2a29790213a21e548a715657c2a54b3044aca11f416152c5f52f1531565f89da368184ec22c8d93d49d611613aca90bf14b3ac47ca70ab2968385fa1e3164eccf344910b08a897628d0311b31c1442744517631c52c3511a08a1e48534427c979425c86794f0a357c5f4c71b6b08d149c57ce70939a2545691432fc9e86857d2e25452f0a197e3325853d0a320431d2f43c584344a78afac229854a7a20660a967aa4a24a28a6194f17117130c5c90215f296b892724412552cd70d74ec52c998244a95f52758430c24e2ac9b07d2766ba4a17e35d450619ca4884cd275b4c14344dc928939251521ee639422a25d52b14f25627692ae21550d74aca5ae29984f89b0afa4a29cd706b90217452c7513e7a8568a314352cc313324e4ad0f0f50ab4cc9d8d70a327649ca74dcc1083a7621e4dcb889b956998c712519e4fcb910f4ac56c638cf1630bf19c4e95636c56c7949c4dc959713dcd145549))))
(br 184
(br 144
(br 176
(k 8 16 0xa1a7613a1d53b29e52cb68852aad48c535c26c1ae4e8e518e2fc85045cc71764cca78ea214b68d2495130e51ae27a214555132765b435d251a4c308b8cf1ee898508c509dabe554a593a24a549ae2fa57ceb13b13b09f51cd70d726c51ceb40d9505551325a4ec75a2e22640c404eb31c06a52555d3b14f51d5f286276a58ab9534b4d71f453c2763a9015d44952d03b92b095aae498bf2744fc96a02aa82a99613a32ce50cf1524ec9688b94f32c2e8753150909ea4a554cd)
(k 9 19 0x11b18e23447c8983a9ae30c9293a18231c4086b93a15aa7839a26234494639d62a8aa8c524a3e88691511b4f4cd0ad11f11f24a4684693b4f43e88a9526389e8a92ac86822cc5084a8e44c9594f09697e39d3305ba269faaa27e46c4ed4f0e51168f86b98e9e89283aaaa3e93a14f0d74cd5d2964fc28e89a6630c568eb4fc3e852cb794744c9b08f9d6a783948104e8c23a87d11a2a5090a793a2b439ca7a6629e54896a966baaa24a434b6a760c309d1848488112d4956f096a4a8daa215253c46c4e83a91613a6382b44520446c458c721447c8d1a42756d4f429084a4a1f4494568bf2744954f0691572751f11f1ae3dd2b04e90a09d5549e8ea49444d1509d52c9d98e08527429e8f8ea13b2b447ca7a7a92a3622613a5684ea56be84680ea6ba5a4ea1a2cb5227a18644c75853a4a22a668e52344284098a1f41aeaa8214d74f410a6ba7644c3e93a2fa27a8a88b95719aaa95a748619332120e7212ba97d2daa88a3aba0c726c6684d8e73ac26cd709b42427445c8d53c27e4cc6387490a2a59510911b4fc8d2fc30c26c0612749b1dcb712f2cc44c35c9d19a5f86d8479ce588eaaa89f8654849170eaaa95d156b7835d3327e4ec2fd2d256a985b49d434c506b8ea32c8b94f02148b3ace70cd4ed3d4044cc1cd171171172dc9789f98e61889823c4f93d44d1726c18631cad1434ac9e87d063a264dada2ba4953b0f719639d4f02f861aaa53c4793a3045488b895a2a6388b04e92e2a463a4a18e494a78554c71d47d08a8aa0aa4e8f72142acc535c39c53cb712f35c4f87b91631c46c7b88b18aae91f15f11e18e8f89f93653c23e22d3d25a89a2e1554f48a9861ca23631d551f44f48b91f494eb13d10d53c35c9f27e4bc1569e846c5d0812155545c50c9f8afa7a454c7334a1))
(br 132
(k 9 15 0x3dc8120213223c4083a95a2a48bac20beb783b9a236c4788f98e2a42ec9f05dade5f93aaa85b8910712acb78a913a16f176958a9584c505d8598c1265531532b41824084595ab081aeb0a9647c959472ac63823c40ac22ac639527a81c4b6a7e30a1c4a7a9619e979ee30ac2655612746d9510913142ae7b8cb1c497a5613f2fd7906c8548ba3147116123e4697950c4ac2ed510c71612ac31cad0d722c0451c43c95a599b219619e468915e41b2598ab3945842c93a0ba2445d839952274c544c0714bd512c22fa2349686387d175791510e29582c2469022ac2565588d24427c9903891a569b27a873855d2d44c45d4321e53c2fc89a3e2668d86788da969d8a78c71b65e48f9432da9786589d18e95a02a2867863a3e53c878a919ea994728c33c50cc733450cbf07528e5144e857d5d5e52f0ae8e21ae31c4eccf54c4e8c527c33c25e67a3e19e9d88f99643c274c709b13a73887ac27286b866aae1569784e98e2fc31d2d27695835c8799608113a65a8a50ca3821e2e952968aba5e2fc23455ccf1327a8968409ea6381d48d14f2645386093a739b6096a668791f28e31c2dea8a5e19e36c7534525)
(br 128
(k 9 18 0x4ec0ee8b8aba261868f8c29614ec18631d694ad4505f98e027c9d59c52cc116ea28754cc31d1f08da8a9d9ae19e6680d746c26665a2e3524ed2f0cb4ad4514539c6388a28a09da36a2a2e44c638baa460c75152b6042aa8d89588a1ae30c196a294b44d170e731c69007213d452a4639ae3ac9192b097a8a0d2658c744c85033d172569d8c733414e2fc6ba361b61b621e4fcd123c3984785ba36a9a462ac1523351b1554fc458bb45c43c55a5609fa5e8b91b31cf54f40aa44c9e899554a28344978b13d46b9523e87a8c214e3487904c90f116284f52263ac6d13a154a285a2141a417e4e8855542fc9e9130d722c35c9b16b29cc38999d617e4ac9e986a29ad0551624f41623ac6b895a26d388991f5ec2c46193e2268684ac852fd4565428a6089e91325e11e5f8ab2a42a4c714b25e568a28a910f11e388ab2c4f506b93a2a458895a263acc51140fa11b3ac5527635d552ea2264cc132548c1142132429ae08535c8b11f3ac2646388f1426181dc991422ec5494ea285585391b22c35c7310f31c31c538611324787d0a3176304b1051932429ea2e89785b4c70db2065b49d35c9d822cd718131c67a2611f60430d6d3ac554758c30fa584302aaa36d28738aa8736045556f155276818856544ec898eb31416e8d8539561166c84988b156584c108b23c1f42961cc8f0fa24cc331cf51d52d)
(br 116
(k 8 14 0xcd13b23630ce532a5d43947599509d4ac1c43acb110222a8a25621436d1b25e45c72aaa1221955148b986628a896329e54c4d8b197e4ad516541f53b27a5242142c4a88ba2562a28188a12e2ec8190f394694305c5524292408a110a122628b15f545095aa22a246d0310266a4a22e32c9f94921e33457c87a5648d61035c285955149d09a2c50d113276256a786b9864f45384f421e60a666b8999d6a48a7840c9d19a6b9131d64ed2513b12b45c3341426b8cf21ea2a4a1565152f5a515)
(br 164
(k 9 17 0x27a8791f16f22e43d2511743421e4f887887a5e538770db25e4f4970cb2864ac59c304cb4f45687713e8b84288d13a5fa8a0e54b413aa2a4a14e9e91509797d5148fada63821e6591f4f46394b25e9d9862ce4f43dd4f04f4f709e9ee36d1729e398518aa9ee53d5315f27a27a879022ad2b0bf14557c59d0f1630c728a8785a4cb1ce8da7a0a3176478c713218e4088b9526d8a2afa928be8a893d2faa294b2369783dc6c81ccf72ec679362ac2eca71ce3a84f8a19472ecbf24417e2acf719e0f746c24a5bcb32050f0409227394631c2ec398539ce23c4f8478912fc6398222e22e3a89916128c27c8118e4286095a06d07d5e42053d10a365ad2a52d3d452c52c5d25e1332960ba9691f0850852a4214b4b8a8da8a14521445cc561412e8daea185214c74f4304638f704c8c14b4568a909798253a3653c236a7a767a89989e8638ab3dc1d5754b4a792f4ac3dc9d85ad2b30c27a9d90f45c4f53345425e5a5452665f43052d08d8bea6612f2452d5d47503a9222fd5514b2768aa1a25e2fc266a798310f1229e92f1034eda908d06da2a548b495f182714d08854f4be82e87d31412f2044fafa5d4b38ab27a14230427cc3234234bf2754508d8bd85d10a9e97911b4545d57d03b9b64f45f93aa287531c15246d3d25e1525f95112f06b2fcc13d52535c3041d4ad0ab22e4886158b1175151f11f27c47c64c47d814b4ba95127e1ce2fc8f94546c59d331451864bc5d47aa2e3456911f266a5a7a14f1534cd3d45445c166166559ae1564d8bd91e97863a3e09792eb48bb53c1cc5f54f23e73825c638ab4bc5193e05d514bf494eb)
(k 7 15 0x2ac47d534f4a393f13d4bc3dd2b3d44e85f83169e97e8f9d60a746c75a7625e4f44f4cf1ee898a393f0914f4a793b055a5e1768d9ea0ab13a9793b3ad15344a286b899a563d42de9598627a23ec2848913494b6889a7623675875aaa11f2ec408679561221ee2eca71561ee5b8bf46c1223dd9954cf53452d))))))
(br 196
(br 144
(k 9 19 0x6ba021872122be6b9ce06957d3b0eb48d3d067881adaa992f2de58caf9574b41534b56d2ae39d3f2d227aa884e8be9d61124d93b0aeafa2fa8b9ae53d49046cbeaba27a47ceb22c898ae99a2764f427e4ed6d3ac4fc9b16d44c66a2e13a2c2b6a9e0fa6890a15d2120752be5855d2fa939751035454705b54f18eb088098542421a6390d57c8fb0a15f434c2ada106ad96115f53d5d16d5d53b0ab8425854ed61101694baa7e0a79428696d4bc2da52cc314b5ac14730da95446149dac215f614695612ea84a5a24e61c5986796b23e14e1ecc723623c8b04188f19e54c918478a9956af916ae88389f847abe0ba8f98e15f31c479ae2fcc317508b46d4f07519e23c30d5f0cb2ac46d3b0c70a149c7bac223e25a7b8c71cea9a129e94a2be1d641c44c84ac24bc9397d2d2206ae8e729ea583ad2d2de53c47d5d12d61caf97d1272a265896aea58547053a4e18e2066b8ad99eaf88da2e2d252c46cd753c2b41622855f11220ca51692be56c7557458452873a12212afafa212ba92d4ec52c2744b84e8a91f42a57d35c4b4d497d3ac0a70ea938771763488530d490a7a3613a6556117654c49ca78a715d044a36b4a3e2a647d5f11f31c46ccb0d70d27388f94228e2c2a5a5a5289395f2a64b446ccb12d51c2854f11b09d54ce74242a2a984598e58452ca7a3666a7a92883861a5643492829cae9122ba48da92fa5a46904ea7ac084f53b2264ac978af85a58b4f55713d54c30c89a961ce9fada1ae11735c07530c68abe54d275b44d8b69d60c34ad81524156a899a8a849d3f2a653ca589f88993e53c67a761d6494b08b693b44c31cc34b42944bcc329e6548483ac7d21225ea5a4aa883441f52529e7584e8a730d4903ad172ac5b8c30892c41d63a93a0c250827450b020d13ac8b8759172764e94f0c730d6d0b42765384ecc730ca50c0ad252caf8690b718e30e738cb285094f4e5)
(br 132
(k 9 20 0x16d4bcb088f94f25e9f81325091f6844bc5f982176a893b06bad26ca560a52be958738a11a2938aba5e47c2942cc95942a288d8638b39b69381322446d087b824085d9a2938a2a5e127584a29528b8a58d115251457cc747c47c57d1754c28a8795325e1b635d5f152959ea04ba5e23851a5619e11d1f0c3b02a78c095139c43caf88f28a47c8d99612b584688ba72a7a052a56509610c081643d1ca0b2248728728f6308309225094a1343685d52722e1967289d8e546c4ed2f0e51963451f1d4294450339422044c891095abe4998eca8ca8e646c478812843c89795f32a4aca90ca9424c8911b433c8b90f29e54c95893abe22e24c7594f47c2ad2f1d4f50b0a564bc8f8ad182a2a7aae82a295a76041ac22c2af8d10cb4fca7a4e1ae3dd2b0f52fd3d2460204c72a6c08914f48095f0533451f5540508bab696109e8da4aca3b5a0bb54d993d45843d4182b09674f49591f204aa8073605534f42048f88b94723d5527ecc8ea202142296809ea4fc9eb0a0409b24f45d0c11154510109ea022c94a03dd1318e52836cf540495ac25d44ac5853d23ea28204f5554a94b413d205450e557415f4ad0f12752ca78b3a762be14e6da8eb088f872a8a1d65155328e4ac3d52f5440eb1d4f515d47c29e9d8ae95549ccb34525)
(br 128
(k 8 13 0xb4873b3208b1a452b0a152ba8c08a52923447508b12716145cab045a4e24e8b98e54431d2b08b15691887860a46a98b385d23c5fa2e21ea982fd4b5246d8c725e8d9ea9e84bd2712f4ec9f81ce63a4e9e832d6148c2ae6053d14f4ecaf93f23e4bd1b2a2aa82952713617e7a86d84e97e4f4d70f54ac898d746c8192b2a64f452446cf507aa92bcaea1ea1ea435795545e43d5492da428b6979294990d70869ae22c5189e9495d4750639471b42245ad1b52424629239a3623ca906d292558a4ac27a8c28b0a1a5293b29c1d47a84c8ab18e5d43e8a113a2961ea8daaaa485544bc5192752475276868a530d2d)
(br 116
(k 7 13 0xb114f0a98db256c28879caa2aa2162409b68f9ca6b4a29b6395851531caae8514e54fc30d2b0b32ae1ca9d859a5619691ac227618693a2e1815145c8cd14ab4a7a08a1222a2928c1061a7a304e5174be9555243946054502754505522527256295611494950d095895895aaa43c9ea9248d810958da24ac295d12b2764fd03125256a4aa209da925391730515)
(k 9 20 0x728a28598d754c2cc618d759d2d25e067a8a97a0657451ca2a564ec9f85bd2f2961530bb1ee8d9ea1ea4d846cf52766182154f2763d4b9055a3e75a7a1ee30c55c65a2620e7581743acab19e1d442a5e126959ea8a9a20c149c12d4f432c4b4a5a7a6096122a3689e9a27a8bc8fa0811a27a8aa434344a887d1d6245251612a252c4ad1530a394a28214d12c25145854b4948689298d14f1d6a882752b6044f561081434a2abe16b24a409514b40a59272a64ea8a9691530445115302aa8204f528a1861023045fa2e17e688ab4ac30d510afa768d8b096b0c7142316b5860a2e156a887a9a228ab0abe23ea98264f512f26c3d5530c7182166b09ae081132538a130d0f4f45149f93b25e868978609611455e52714535c75835d5f15f51457ceb19eb58186afad633c5583656b26415614e4487d28a60af27a8558b08c32042144f5611ea4885d8a29d62a46c94204ca7a27c5f9ea5d4c145d2d09114512d3ac5083ac29cd71f4a29520cf49c618eb0611b26b8bf245610558993acb18a2abe33ca7aa20cf11635c758bf075867aa240966488bb0bb2a2428559127a84f46593b1864884f49143c27c5f9d624eaa8c7345251743448386b8d106bac267a4a4fc31c5fca7a762c293a7a2a64951f0d14bc34427e24ab09221253d5514f407d585272a246c912c6345250b091b494f563454431d3d574c0872ada0c73445742ecd149c2452512b5442fd814555f054cb09811827a87aada53d3d0689ea2c292a4e0f54f4609ae12b5bc3d55324e8aa1e12254c928c712b6043dc6b8bf25ea8aaa1d623654d550c15d45445f8bb9ae3ad2511704ac8396717e35c9157ca9ac2284bca4e0bf16113d2c259a4a5e4585172442a24095a26418e4086b93245c23d6117e609ea9684b47d2da276c0a1a3a80de907142c68a314b5753b584ba92b25e051a0e56d4b68525182604a29515f549)))))
(br 144
(k 9 19 0x2b60d15b53b068a764fc97a8615621235d3b1632da40d2f0999aeafa56032e9290155cd72129d8a5a4e2122ea93884a7639492a8e20e18e9d9171eea18a980d2929ae44d3b2a210a9584ac9290aa384ed1324a41c999ca2be394baa861ae0d20d22884cc512155713b28455d171965293e15312751c8baae20228e999961523ad2524e6b8c712545c7b8e908943435d014ec57d4323c30aa195110352c45c8988b9ae3a46350d041a2ea1884a029d99e27619a4ec274851d6424274cb614215510ea10aca8659572a2ba8848658ab274939ca9fac206913b6051519a42433d61041d614cc5853b2b616127d2b161142604b4a863a44352f29420e116749512942a283835c8b4ad852143ac93844a761d6509630adb521d6a58d4a6654c584758e751c3ad431a41ce9d92f28e84a4aae863863a4e15735c658a71ee25d431ce286819510f70c71ae30255d4314339c4ad031130568e63ac2749735d3357c32c405330cb494a586b90319a5b54345c9f057c739ae9994b10124a21226689830ccb49c6910924e5ca8e47818631d5f1a475884ac213aab8afaa256d3f1030d754457da94bd5516d0cf4cc2da57c8ba0e286599d64ec13b4942742a4854cc4cc7b88b5b46902ad750eb4945b4a71a47515504e93e928538855b45535c1250bb125275271a442b5218e24e25e49d6d275551ca6182be95aaa4ec7289d9d6c0810a7995f2d645d55057c8ba4e3ac9d15f24e33c8b4943dc688b7a4a9d80c749c6b93a3ad255d45ac3ad2526613318e2cc8509b27453a4e30ce52e549)
(k 8 17 0x2be27e57481a5e1a21ae81a7609f1ee688a194e95aa20a7664ae8d908b8658cf18e395131ee9b8bca5e1caa88a892f1ee95a12605452c25241860c5034952a795546c978c135c3dcb906184d85d1a4c51821367286d8c30ea45c22e146aeac2628c124420e57da15545ca4ea4a1a0e514a574b134229e37aa79ae57c6392719e15683a7613b33caf92b28e11e838c721e51818628c914ec4ec51972b382752b1473d4db02e49393b52c23ca30e54bc74b42508758d729e26628e9387394b09f35d3b0938d24ed2f6a41ac6c860c9794629ea58ea224f512b1121126da8a608a798d0cf1724bd3b345491791b62ba3940d2728815a5a12aa0eb4dcab828ccf4ec3946ba9631c52cdb14f51d6105b83a99e31c4eac24bcd142525)))))))))
(br 121
(br 148
(br 134
(k 9 18 0x8aab260411a2845505536d2328e3dc1f52f0b15643dc551471ecbb0f72b2549150dc45c9188a8728fab988bb0228eac92b0db1ee2343e9591556f1591590dc91891ade17e9989a9b6778159494e70e5574a6873ac6116b284b8629de578ac92547cb105094e0e728d590a78da574a582bd4f3144cd152c45f83e88d3dd81115484b907909348425e0e64e45dae225e5095e0f6234b2ac21462ec266779470e61249c95e284b153ca50af14e39c43c578bf0bf29d2f0b113652d1712f17e13a8789794613a8f85b8ef14e23c879760e2232589210da11e22e4193a2423e8992bd592566182fc610af1e44c8578578b15942dc9316339c7508b8895b42bc4bcf719e2fd4305493615e59ab617e2bd2b454504739712c2285251812c65c42fcc11429a8678bf16e162162528552bc54d3509aae273852873a4ab28408b094a2c47507bb0208f1b440a825c4608579428aa9e668564a315911f5944cd2f2c4394f712f284395210cb1762cc36c478a71668785984ba3e12e4788c99629ccf0cf16125c539de528464b9a964849f88c8ef4bc51897a3e4acc307b99e4dc778679ce30c1d4448b114624cb70a309e23cb30ef0f75ccb093723e1ee9592e6684bc1ceb98ef50453141464b084bcc34ac5048b14325656ca48c3a32584a716f2564e4b0897a7e928a09211b629c3dccb4cc2dc22ce70f747c6d92b14119e256739062b2598284ac8db154a71593bd4f2bd3b0809211b44089d9b60bf4cc25d2f07d484a9095a962a4909160aa1f4c109993f25e4991f0931824b89f9ce668a98968618a724ab1844a769792b0bf25e54c959374cca30a090115297844899a025049d9b6173404404972fc404928a53342342345530428299a425785284d15326a29e46b3618205747d012c2b283d9655dc202484a514e97941024d2f29d153dcd7)
(br 139
(br 69
(k 9 19 0x1ea11221c4e8ad19a9e8db1ee08a3d4b10a9294524b90208a121c2a4b11b66292104d82fa7e738b992e2dc2cc3985f0f527a464399960e62cc3149b106a795e2fe0c54657329e8785988719605732caf18b2dc304a291a2e625c2bcb754c2bcc347c2bc3584b8b11613d45706b29613d286579622f8609452342e6579ce1621ea738ce2866187a8c32dcef55c2dc39c7bae6a78ab05d2ec15c36d4726c6191e21e358739061ce2bc14a4787d24a514b118b30ccb15729e0939ea58a8e24c358bb3bc11932c51c4993d3bcb10bb1961127790219680937314080a7e61c8d9275ccb1b062a69086c8a515653c54a966b82c420caf11a758e713f1d66b8bb0d6272618579968f89e2e62e62da1ea5793528a6694f55c15e54d3d3ac2e4668eb075aae578418e753cf70b71ce2c213cd712ea5a5611f11a408359422bc808c10f51271192bc3589b14a0e962035a967a8a596335ce708d48415e589725388d9271ee4842cc3d4cb28a314196bf97326e6ba7e13d32c478db0932cc16e2a48f35c2dcbb1eea7866836c851ae7a8a19ca3149095e19a1ea51cb10cd36455caf18a28e2bc8524215225c8d8d624c514a18479ea5ecbb3bd41)
(br 114
(k 8 18 0x30a4940a756ca2a7a2b652d37232c08b991924a2b2ad88c8f553c204a75c424e9ea4224a24ab995b0f54dc5c53d5041ea2b8bba9e29646865986505610738852e416e7785d97e7a85d9863ac184469ce2346185cac229c810bb58519156514979ea1ea11a1d65490215226c5f8bb1c4204a75c414f14a278e22e453857912589210588bb12e494b09eaa091e1412c2a78ac98112d58454d711864bc5745da828c856ca7ac2505251f42aea28779ea2bc75a56c589783ea9e28a9285a4ac9625c452d613d413a51d61181564a28c14642967a90f09716e75a6ece84e4af0f525c938b494d2b26047524a26a4f4505251265d836c670c3081564908db25c7b8a09212bd7d50c564938a08a93ac1f4af11215e388b90811d62e457941584224b13141d614a9e8f717eb885d89715e0e24988316e29c25cc32c4514619824851f)
(br 109
(k 7 11 0x19a28a6b8668973d45f84c88513a24caf1252928a8938eb10a2ec5f98a24cd719a1265286689094a4284b9422bc8a8b9a4a282202ab880a9a15eac8be94210a25d713d52f0a909d07aa4a5494a13d3d4af0b992e4aca789e95e75823ca10a93d41f4af334284578a749cb1)
(br 119
(k 8 14 0x528a78a79b213d3654535c2c54b25e2c4498b31566c9ea2ae2fccd0668499ae2dc7309d25661a6611f0733d4b714e13646cb31561ea528448ab2f61ccb925c2e4514598bf334304c343c20c52c3389ea365983398614e55a4e1622b2464c314526c5f94f05a4b129258450a367a8b092f27a30c5892129453ca493d2429389e94f1822fccd2ec2245d93d2c20598714f4f518a215410cd3040a78e2a9ae208a3056107139c61ab226a908b887aa822b2629211825f8464534f52da5483ca7a08ac28228c6126369212c4af)
(k 9 16 0x32c24aa991526a49c15e6588f13652a9e08f294494bf5142565b84d97e66813657a5623c32d250ab4dc2bc8ca3e0d623cb73ac13c5848c8a523c2952123e13629c92a5e25639c4bceb1154848709b3341ccbf16d07d334528bf135484af35c24c5d86b8ab2fa808790cb16ea58978a728416e8099a0b72a632d4b58428a809611765f80fa928e229a4048d0f2589ea12f30c30ca711f12e5d94f0f72dc30ccb12f23653c939ae1ae2ac1966b90e25d3f07587326c7b89709714e47cbb09b1ae6586291f14e5b87e19618a20d4f0891b26b84d92e0d935d2f0730734bc7b8bb12e5385d8b90cb30c668d747c4f11f12626c32ce708f9d66188f8759ae55827460a36538498a73dc2dc6186193f50c47ccb25c5f09b18b18aa78c312732c2e53743c2a453d1b21e27a2e4a28c32ec2e48a9ee1763dc7a85b8f27589f8c30f226c224eb17646c3acf725c16e75842a362a44b84f51b2ec5c4791453dccd23c8103c92e2ee32c618a0a4e9f90f09790f49ca907a95225c9093d17e8d8938a292e454c104694e25c4d88f1ea0f546cbf047ac646cb92ec1e41751b17627e5b94f05d92e5f84b982035a7e1e49710c25c9ba1e21e25c5b3341522c23c92616e5884983c91b2c497135304628979767589e88d0f224d2f0794f44bcac90e12625cbf15c0ea2b99a21415d210a706094e438a10ce10e4c89a82e9ea4b8629362485291507d5042952119a2b63350123c484b92bc53c14e938bb05f12b23e7592e11a23258972a28750eb4d41ce9a95e1262565049711e668a78af45411a5d88519a0ce5484692f2bca53dcb3)))))
(br 135
(k 9 17 0xe2524af47c4d8cd14a24e14a66a6e0bf47c4da7e0e22c450866ac292a8a494bc96d2c2276ad86c92d276a78ac8a29ee4ed1f145132172928cd0f72953d18514a314a78a7a4e3353713d0d66184945ecb92141eccd186125334938c3172545450ea17628aa893d31430492892a968aa921862c42bd1f15928aa89611824dd3f0a7aa230c3349b92514c335450c35c430ca798224a24a3dd495845f86097119a2953d4d4b31250a985793d3dc494cd23c1423d8b321cab92753c26a6685994a9b8a38cd10e25ca29270cf19a9b9360a50af2c48b13726c3e8a2a4a65857852a4a4dcbf36c304928b99272762e4b313d102304cb1255844ec5152556c214b884da4a24a57a9e27a2e5490b309353c53c408a9182a285ca76166585271510e2578578529962ccc34642c40a91b23eac21665289711614e60a4e2e537022ca717e2ccb91812a24ecaf0b119658c9d8bf30c93a3e728a79590a72b24e8ac92e0b125c539761ca5f82c4bb13a176399860a8aa6a28a709323e588c31425285887283d87d18a3893d0bb304314b109a8fa29c5c8872854f13930caf0a908b13a2dcb90b12ec2742753d13d2ec609861331ec29e3d90e55c5395e2ae6da7628a08723e2ccc1176295590a752c50847db12c426a579b6938a79810a2a36294619621269f892ac224a508495712925849a95e1761d4c1334ef)
(br 141
(br 119
(k 8 15 0x2d21aea0a7a27aa292717724e515191454ac36c5c52f1427a85c8f52fc494a49190834f422c4186726c2927a9192bc514544589ea176428a125c12ea297e1362764f4a516149c5447d14b0c14f45f885136a28cd0b10a708b2c45dae213d23561161284f56f45d14e464b093d4ec4ec53a5e56c5049daae14533457aee2e4266574a0a8a2ee929ae1255bcb895725e584bc9ea398bb89a8a529c1f52712726416253a76276998a2a82149335250c099a19a508db27a4bc394b13d4890b7a7a5445749294158449d192b69184f4a08ba4b4b08a113d2c4628674bf07d5e45044cc8335c2fcb10bb2846042bcbf3159f0bf10e162538d70bb54cdb0b30f60d719e294629b2152364a717121429ca122c29c678e60f6504bf52c176338ab97e17e538734bd4f)
(k 9 17 0x14e4f4a492b01865152b2dd1f14e14e7b841895a3e49c4d95e23c6785ba9e15e0b9a3e9e866a7e1b2a592111f3dca7a562423dc9fa6a6b9160a319a8f8bf2c20d71651713d4bf142928a786bac216e5fa0214f2c4404cd47d3f14b23c52d3f15e6b8a78d733c7389393b18a202a28a98af14ea7a5e3dc4b48ca3e24a3d4bf52447c9aa4207b95e484979ae1ae8f8978a09ee7586ba9e08553ca296e24a1ce6697e29e14e979ea959520bf186978a719e1422bcd705fa5e33c52c3d52f35c5d0b99531752702bc834f45389717e25697a3e18154c5753f18250422c928d6a826685786b9572fc53a5e0d717ea485253d0a73d5710a357495a96a789385c53f33d2306b94a4fc9793548450414553d19145505532c21415255d1531735151f05148b15e2e4574a794aa98a72829e852a4223e9a8bb8bbaa614e978bf15e5ac2fc418a353c24d414acf72cc53c25e55ceb13f3d44cc29d2f53c3acbf857a9ea397e0cd53c5f8af33c09e99a598eb5cc9d82cceb0b333457a9e15e539ee1ea9384fca117314f1ec9295e1122bcf512525614a15e448994044e8b0855cf5404611251eaa885798224e15ea79570574fca15943d4a293d0fa464998a5a9e27aaea5e24aa09ae6d84fc3dc9396629d3d1712824944d84f48329d4f1251865f82fcf705c97ea789b0a08bb53c8f1412dc538cf0599b2215270a997e73a321621252fd71127584f50c314f2e4166978428428fa5f9d63d52b09e9725c429cb88a53dc0a74f48b13d57429d4f14f494b10539625f8538eb0f71f45f982116908588a31652dc5385897e484c347ce5))
(br 138
(k 7 13 0x1866b8e71ee1ae3d4a18c10cf17e3dd490a117e2969f8928b68f529d2f1ee9594116d484a926a09295b12553d534bc9a9492a6494a094f14e979571aea1828d2f0b914e7b86192517e25e7b92e0ae3dc9095e958a584b9254bca094f09948c7ba7e0a49eaa08c12429396615e2862869999e1414ccd707a97e1513d5431ae0972bc4ecd70f529c51c8549435d2b4bc12f29d2b3dc2865254149cdb)
(br 140
(k 9 18 0x5c8ab14a32c5b8eb3dc294af1451ea2942bc9397d28a0e725e2bd493d4528661ee2fc4914b2dc204266a49534bc588a2a969d84e8af49456495835d2b3dc8b2a41ee264aea4e12d2a2514990f70d714aa2aba8f84ca5e12e49cc328215e92847c5db063029e8a29ee4dc9d92f53c544c29450ac98a102544f51252e52f2764dc3d4428c10f5504a2a4e15324e545453dd490eb0a53dca287ba9e25e5794b0c115e5fa565989985f8679ea9b8af06788f54cb792b15e1ec4cc57a8208f28c458af53cd70679ae25c33d611762c4608a70a72bd270295372562bceb0a994a4acd7053aca215270cf14e23d453dc17e7587b9472bc938929ae0fa628b883dc61332b289697d2762e2929522caae94a0528a4912a897135c5052717e2022bc5f9527a82e6479461625792717653a5e6d83a87125615733c364f70f52fc57aa630c14e9b92b15315d4ad6118627a8fb0211e05791e93ac227a8f8f64bc1f41f47108b15e25ca506d0b31f4459262bc5d8e20bf144892e40972e49909719e2fca50b92241f4bb1842bc7b847a9e42853c7d14f1845294527453c4bc7b1330f69b83d9ee2a6abab20a339c23cf70eb1ea30d2f0f747c67902a883dc851021844ec7392f2a42951f03e9022a28f93214f25e408545651f45293a25e47c9d89914a3dc715c43145146d0ea1524085582ca939ee33ca592f2a45f8fa2142bc3ac3ad8d15e3e83e98649c3dd452754102652721c156758a74bc47c4c98626c5f8538a9156224af304e512f07aa462e29d8c32ae4dc8f9162461b62c45f976bd8494bb1ccb78a29570b147c2f2ab9252ba35d2f1574ec4bcbb25c2fc9193d0b147caf0a90db1364bcbb18230c304d70a297e4e85d85d9522748f09d149304970bc97e5784ec8f0813d4b14cc282564870e54bc504db0e55843d41f55d2c42c4a549cef)
(k 7 12 0x1ee5143355d0529ee2fc53c174cd1329f853d3f1f453d4914f17e5752b0a2a6a1f47a92b29ca913b0f71f47a857942334458c31b43dc5acad256569ee3589f92e1ee4dd5d0f548c9908f3343347a8aea563e92f12b29c619661532ba458738a525e53850d8114a23c5f86b92f36d3307d15d22c85093a6a15e4ac8b30d21)))))))
(br 160
(br 134
(br 107
(k 8 17 0x5145185b85b8aa2bc9d09d4d40eeb28a30bf4d47504bc751034d4264bf2bc4d4a30af59422c5b897206a283e95228a66a0249412e3a89d17e116518b3152097152978578389520aa51a3616544ccd4d42bc2bd6309d4fc2fd031465142a4cd494cf0af09c93a4cd812bc518a911b5255512b32c56c22d4f4b42753b0558a6132598ea1264d455aae1222a44e8bf18228c4d4af5940cb2cc9713a08a66a8a7b846c3a8668af292998a62420ee2fc5488128a9293a2664882a48d05323c4889b08d28c11e5495622411a518a92fc0411a4a911e2ac9d184274c30af0af36c5f8cd15529299a2e8a81842bc5589b174418912a43a84591208b1b64888928c0ba4789313640826c3b9524c81cc770aa1142c8679161566d881274c5)
(k 9 19 0x7788ba8e28e5ec51c9b2fc48d3f18b2ae24abd91716656d2f04ca5e5183bcb10b34bc454bf2b68185fa5625e6044bd5716e33c51a3619e2c4aa85da4a5948b89aa026d89789792b1794d4b2a5a11a0894d5170b139462a7226a8a8a393218a4ad1b12b12d46c8b3dc50c176ad8c522a2ae6793f1ce59846c8aa9e7b8394629ee958999963bd3b2bc14613f2565f95ea384ac5f95e4b8a296e0b11592fcaf11628a5b89794925d1708189751c2565895e09d2fd151032968085f946738979333bc50c12223c55a5e4ccef2ecc31650bb25c4d9652021ce5943ba8e5883b8ef4cc26c2c51b33c11e589ee0f71ce28cb12042dc1dccf1ee4c8448814d40ee2fd65166488ea1de0975541262987791626caf08b28c8915412b1361f41f5a92c445202225450971222240e254899091286738bf0552ca4494951c25c1548911e22c2c47d0bc9651f4a9102264cf4941361dcaf1ee2dc6784d8771ee0bb50c8923c20c11e5499e09b45cbb11b2dd4f0c1286182a79661662243b88b9820ab1dc990911325497e8a99a08b02fa8e4b8c504f56c32c8f45c27e928ab9172ca5d83a917065a7e9aa022ae6284c8c3454af13b1969b88a8cb02b29fa8e224aba2a2aa8b95e13f4549306595751c8b9761172bc184448498aa5d89a95226e5184499a808a384c9266297e0a392624a5792d18a4ecbb0c52765149296277822a5489b4fc3164fc6596551ca795e28e2bc9d92d1de2caa797613627e0994fd472bc668a361c136b992d15e8d824d3f2ca4b46582763ba7e53caf07d2ecb726e678458bf1762ae5982b657aaa15e8d8b2a561466045da5a3a89b89d8cb4ac14b1145d93a96a8a2be2bc2bd6505d82a97e4e8a30552bc2fc914b5350cf17e1165798a26a485153dd13))
(br 141
(br 102
(k 9 18 0x2ec2f2898ef33c558368a92fc24a5e4ef1362fcb708197e3bd9d09b8cf13f44d2512516e958d49492f277889889af23bc95a6a0cf4949a97e2144945e4a888a404494d910aa28fa22a29e6d9490db4dc2a48b0854f4152a48e70a499e9fa4a12553c53d3d1494dc5fa2e16e2c4548bb10a2b44948928a778a4a424789b12e1b24589aa7e11240849a2e126908958ef2a420c4d88153cb714636c0853bc4b936224bb0db2423bc11cad1272264d854a9e22653d2b0c30a91f44590657813628d0140c5d85d9de3dcbf11724256ca786c83aa7a778bf1151b2404a923d5506da020c254880a7a26a22c2ac224af36cf70929522dc1122a5352bc2a52120608740cbf33c15a2049b0ad23c2b424a3e8832a43bc9b1465b8479562924d44195e6c9ae17621415e9199e2e221454a0210117467a9217e17e808af09b3bc5889299e8186792325e3bc9312534e2c2919b21154f44294513b1b217633d490af2a52553c53c53d2b08b0fa5789aaae2e6a289a9b22aa204853dcb3)
(br 162
(k 8 13 0x4296610620659a9e25e4dc9b07ba9e95a4e2fc2cc3dc970b126e4fcb71651ee4b4bf09597e739d62b622e5f85fa964bc5998615626cef12f09a8b352cd91651ac978673649d86792f4b44bce72a43bd0312516645c9a84e8cf40cbf0b995633c6085497e2b4599b61b61669593517e7b9ae15219e6d8979262e249d2d0f74d467553033ca940449a7e2e20a94fc852a6ab8594cf1ae3dd3b0a9aa224cef13728e55c9389708f17e33c9d9252a423c8b0b718a778f71a42045e435d3f2a41eea99661522cd3514f25e3bd2b36513)
(br 192
(k 8 15 0x9e8628db2a69e8a92065254f1553bc17e629652aa9595e4dc2322929e8f7242579374ec13b465492aa4d44844886d9024d4244ab96618a7784495b45d3d15526a27a6288b93536433c5f9ee9b8579650895552b0d905f8ea5789d13b2a4b289e965214aa91553cd7039d5f2deaa84cd5518a9b89bafe22ab9857ab61eea7979062a5626e2bcf7524ad8af0af2cc5885792b25d1728e11753c5796e09d214a4a6e1122444e8c50af26e558b73dc4dc6b9ce12b1b6348b31a25fa7a2be0b717e428e74dc2929b841a5626eaf847a9e2565f9ee8c9d613551c958a397e4dcaf8688db2be2cccf15353c1162beaa8b326a9086b8b31029582fd350b3314a91a27b8548bb26a27a6c9573bd13)
(br 202
(k 9 14 0x1b65fa7e2be779570549b245890a6e25622cf716330c11e898ef08f08b3bcaf11327a4d8628af1ee95a4e0f723c9f8af0f756c2dc57a2613f36cbf3ac1deaa8c513f1de898c34ec4842b423c9d36c818609de12536c7795e1362766281743991e22847906234174852a42ac1129a95e1124289d0852a42ba558af3148b35c30c7791727e9295d2760db3144e8f74dc3bca388122e5753d13d24a9a9ae1ce0af4f4d727e22e92873a6e2fceb0bf1ce17e1ee549ae1d65985f9869589e92523211e4d833d231233bc7b96618a958548f71022caae9ae9392224217e6183bd4b09bac66d92108b3dc1b22e9a7081224275211eebb9ae12b2325997912b5548087ba6e25636c4095d1ee6b86d9de938598d70af1666d93713748435c9b9ee1b65f9d616e2769f89689733c5f8a393f24c2ecef07796e3dc6b8cf36422c364ef05d2cc7b9212bd1315456c23277a761b2314a910452c5d0a91b6ba89297e1b64acf71374d42e67b87baaa909ae0f72cc17c57a562ba6b8598832566d86c9de9389b8af073a422c55508f1653dc5f8a995e8c92502f88f3dc9fa022562cc933ac19e11224a57a7e15e35d2b5947b89fa76242ab8938ef1ee9686d89d8854fc449352422ae7789a9ee34852cf70f72ec930ef1021de55c9f9522ccd944c7d)
(k 9 19 0xb4a2e116bf8cf0ab1de20c53c3dd2b2bc45c958ef19e4bc9b49c4ac5f9860db2fc62c5f8db1569b87b8bf14736c4f4af53ceb1211161167b86d99e11e22caf1712424ac9a8628c25489695b19e2a4ef44c2dc23c5ba262265d8898aa9de578c34ec36c2bc4093a16e3143149d22c274970af30449411e2ea2a0af4944d93b3144189290a0c20ba358429ee33c4e916548aa93509093a9e89ea2a569ae0c212e2dc578b72a49f9031b61272a4ab595010d1634229752422425242bc90aea292b28ea0db1ee938594f73ac9d9553944ac6d8e5292968938b298b44cb9827e89ac2ad889aaa1ce9b8b1a929a853c89ab624226a3088522451d6514f544594214b71132ec1ae6d95e26c2a4bf1662ca5899e27649c54c778b344cd949416519e554af53c9a8484b706293b1a49a8e708099e4295225c60836ccf1ee579ae39424a5f8d730c2566293b2aa4d49285f9ca0e53dd4f15e7584dc959ee256b789594f51c5d98325e1de2bc599b624a588ae8959035950149da91f419e2ec8f08f53c95895836c8f0bf4954f26a5782fc8f30c26e2bca791e27e5f858a5675868895925116548479b61571f4ef44c0db2ec77a263043bcb11461de5585497e3584d8a30929525f8b11172ec2fcc31491252a4af31449427a9286da2a478a994927e62a760bf44c174eb2760ba7786ca4e11525e579270bf21c0ae579dea789394f15e26e9d99e1172ae578428d915e938bf48c3443ac579773148a897896a9e7293511358c4ac5254f1155cc6784291e365273dcb3049575204b28409034542245589d1461ee5985997e2ca9e9154d46282ccd91ee23c28c7b92f1b65784683a95e214cf0679665f8c507b9b655a9227a31467aba0ba0fa24a2e86a0d26282e97d214a935c91)))))
(br 139
(br 85
(k 8 16 0x3b895a665789996e16e2bc5f04ba262be56caf0eb2669b857c9995e6587aa264049995e364a482268095e658758f54ddaf1133dc8f04b8b08a9585130f754caf1f43dd2b26e12ebf8a393f0f75fc4955b0eb4dc8f08095b1ee4b8af4bd9d09d0a4a6624a8a93d2025787a86b08f2ae898cd2ec62c498bb2028184d4a2b3a7b97e11e0af27a3648f0fa15e3659d2c40fa23c408cea6ea393d1130913d55b2ecef0898f527a4b8ad8f710a12e8a8f523c3d4b70b78d91264b84ba0222c5f0d93bc3dcbf2cc1963bc95a4e26c2de9395e2fc2147788b17e6185f89e9de3dc5788144cc504b413cbf27e39a6627a1b63d5471264581747713322a6d83b8a92fc404cd14744c908174994f44f4ef1165785782bd3d24c27a579493145cd153acd7)
(br 71
(k 9 18 0x1211a22b28088c92212292813a0da57aea2925d8ea0d94947d2bc928b313a2ec5493d5642ec4532a15e15e488578939ee2fc56d252a42a430c612741d6548bb1acc50cb2722ec998b995eaa89292d12d49ca79ca1761768085d9227aac212532caa8ef2c22da5845755b4642269392f40451cad8f753c46456d4f24a7388c87ba66c0822cd91761251c4689192c453d010b14ccf5092a9e1763dc62a2696a8a11652c2c44fd150bf4cc7783acaf4f430e5793f56c22d0126c0b716c7786685995e5f85792e4d97612e44c29e9384ba7e4d81de998e6358578aca66ad89394f15e7b89085f8ef58c2fcb195e4cc53d270af3dc2a45fabe15e524972ec2424955b1151ee4f4b31ae2e6a79333ac4d1150e525c16ea391627e166a79ee1ee25cbb26635c8154c12d2bd4f0e615e778a7857ab60b32bc629b62d8c304e95b16ca59ae1ac2dc23240ae60cd53d5b08135ceb0998598b656cef29e1ea4b9232ec394908b10af2cc49cf71ae2dc498398b31862665792e1192bc588d12740d235c57a32344a932c0b67584e92e4b4314bb09716e24cad8cb4cc4b4b98f548c162338eb39c5cc6684bc714f46d81c4a909e8ea729192c453c59a020d22c44947d484af26d6f0f506713a998999ca25c25d3f11613332c628b305ba66588999760b7a425749e9964fd5b3ad37)
(k 9 16 0x1031761665f832cd90eb3145d95209726c5d8ef0f52fcb10b11ce3bc7b8a90770a92fc2fcef2ec4943dc53cbb5544f47ba862868a95e24a0d62fc99b1615eaa96e1332c42fc26cef2ec2fc971332dc2ecd94dc3648091515e6b84bd332021525f91505d8b156c2dc2dcef4cc7b84b8b74047d1330cd40458c458a92ec2c4f7554126999150bf136809aea28e61552dc9b84b9961ea44c9b9661b26b875903092a2a3dd454bc358cb13326c364c52dc2dc9713739c21cdb0b130c2dcd70932b44dc4d8e712e5d89e0972aa26c358c52dc25cdb0a2962454c31ae12e1b29e8a291927a12eb09ee1d66287593d1ee525152cc454ad17c58c8986c8bb2dc2dd331b62ae52cb30738ee1ccc31ae16625c514b149c2ecc514b14736458497176459de4087b8970972b40b153ceb14f3dc4b9372dc6b8a58758a390149ccb12e1ae618494d72b61b6a793609b314aa8d744c32c6d8439ae9ba7e1ae2663b8db1263dc2b4974bc16124c6195725c4889b26635c27e6ba065f85f87729e4dc658ab8ab8fa4b435a265d82b4cb25644c44c65aaa2242a49b065a4e0ea4191304d9caa79531f41ee2c4e50b22f8165532fc26c20ca9314484808e526a2260fa208b120227a40561554628ee0a944c16cdb1532fcd72bc9d)))
(br 137
(k 9 17 0x579b6090ab253c6b9b64fd250db3029a86ba560be458a18f73441f42bd250db0cf4fc2dd271f46b8690c21ad352a417c8b07d34427e6780ba5995b1526c8ab9767786b8ef0d933c7aa8e1431ae9a8244752ccaa9ee40ac224a27e1b228e5d9de27e36477952b0844a424782f8b31150b33dc9f94712d1ea9399e15f0f753c9f8678f749c812dc33c9384ea7e55cd707ba5a2a4bf0c51b61524d8bf1061b63b8d72bc4fc939de16e35c35cab9de15255c958d13dc1ee5b8cf0ef2fd4f1cc33c7b95f12716e16667a9e35ca38938b89272bc9d8f715b1ee96a7e27e16e5d89705da8e939de1ae3dc9d92d4848f54c2b42cc589de16e7585b97617627e5ba4e0d72041ccab9de1de9792e17155c25d3f1ae5f85d92705baf22cd3f33c2c216e6894f1322ec588b099e4084093f4acf712701714951525e5492e3ad3f1273dc35c5991612d2ec9786ca4e4fcef0ef19e51c6b9b64783ac55cbb0bb33c9388a9ae6d82ec658852fc55c35d2f25c35c51cbb33c33c5d88f49c1f4478bf2dca907d17933cd105e4bb344678b73dc9d51417e7a8cb2c60bf4d4909762422425baae1211ac5f9834fc2ed2725e27e4848f14726a484d70a309aa4e5d92127e67832d3f14f17e95854a4209f952658bb4d4f74dc0db4d49095e24254d5f25607d36c2c66d9ae4acaba5e2dc15a224959ae2563648b15e54c4d5614fc58cab8bb04296e1ad3f25e9b8548d11b64ac908d706d9ae1011f4af0db31447a8e1b63449097693855c8b0a99212a47d08b03f35c3ea7e152af8459611321f4b303f23cf70af17655c494308f704291e3143e9b60fa9a9521b635d210c50c536c908da1374d451d211ee54c51d3f1dc3dd2b15b1573dc7a96613a2ecd12fc28e5487a8c526a162a895e15355c494494f52aea3847a4e25ead8c52ec2ed3d08117627e9a92705d2a4d93bcab)
(br 140
(br 85
(k 7 16 0x72842976b7a92628b325e1665244bd5756ceb15e30c4dd472565f847a4e24e4b83acb32562bc2427597e5b8bf852537157137524bf3ac0ac90a59ab649d2f25625632caf3dc52c11625c579ea364b112626e0ee9388f2ec2bd3d3bc4847b87ba5e4cc2041f4458851274948a95225e59a922a24044cd15042a5e7b84cd4524a3d5370f749c22c978a3314db1de18a17e7b87b88b2bc5bd270a91212bd334acd7)
(k 9 20 0x7b84b8d90f72c4568cb0b12ed270972dc2c52b05b98a1ce5d89396628c51cd712b0c50992cd271ae7ba9e1d635c564f74bc2cc9d87aa862a4a2848858a862864d8a949c6b8ad04d9623dc50ce51763e8548549166299e12e3d41527299e24c20649c979662dcd9058a4e30cbb3bc3dc28c1964399e24e7b8bd97e17ea992f26e728d715915e25e2dc35ccf17e2bc54aea1528a8929161432bce54841961d67397e35c5bca5a5e49c12272854a4257a561ce57c9b81dcaf29e6b84ed4312135c5199e25606588925c514871469b8d70d753ceb15e30cbf40c9d04b8599d63bc5da5e51ca78a7a8a15b5bcb09452a653cf7302524b98a49ce4e43dd212a60e72cc6d9532fc5b9d658ca2a6e06dade5493735c394c316f123394909491de54caf01ae2bcdb4bc688ef5bca296114b524a994f26e9d835d7d1653444552112f1ce7286b86b9ee6d8a995e1d6a28ef12f4ec3bc7392f30c2ec578e53d5330598759ee16f2cc8aae62c66c8f515ea985485984298a152678cb3dc4d83dc911525184595a30c3dcbb05d9663dcaf0f7345491590750af3dc67aea13a15234a2a24a3e8854844bc2a41ce4c9662dc579ee14953c9b90e15e1493dc6ca9e50d530af484e50a914b3642c4af1162ecef49c8f05f90319eab86188f1ae77873a8a15335d430ef4eca78a78ef48c2fc6b8af29e7b87386b9ee1263dcbf0e757c2bcef4ac2a43b825d7f36c958ef4bc2ec53cb711e1d628c5d8519a213a548c52fc2663d4bf25e4b828d03042952999ae15d256b2828ceb1b6629453dc5247b8f533c364ef4dc73))
(k 8 22 0x3acbf2669b85142448d10a2a4489761764e8b32020e666a6e26e5597e51d2314726626e5f8a28544bf4dc59a469781764cceb2fca392e2c225e9095e16226e908669b277858523145494cf13735c4049594f2861212acaf1de33c6ba4e8188080cd1ee1ee548a31ae2ac2cd7b23d6f49d4913a29ea28514554b329e808598bf156a4816697855a4e1cd6f13a12f25d454953f0929660cd2cc558f75249a9020cd5bc2ac2ac739029289d4842fe27625ebf86ba4e9e84f52f5cc4cd495bc4bc2bc4e89e9eeb788124ea1835c9d4943d412f35cab4f42ad25093ade91b1613f3d54536c1522ccaf07a96673850c2bd4f49ccf1733dc36cbf54c24a6b8af84cd5b15b49459a7e4bc6784e8d753d4509f97ea98a484b8d72cc8112f50c494ab40d15))))))
(br 128
(br 134
(k 9 19 0x2f85b09b0be5d8309ee0c23388f05f1cc17c53cbb11e33c8b05f1e422c538538a79ce5d8a308b33d3b045890a76678a79ce1325f9172a41164ac47d170588bf45c5f2764cd452424b94a1ee4bc2ae958aaa3e50ca496129c25a5283dd3b25e5345d5490a422cc50db1469a84bc4b52323e4ed032565bc99a8e2e628eaaa2a25e2ea1061dd351f45d5032564ec40cdb0772ed35175524ac94e1571dd1705d9ee28c8b0ac97d0774d4a708d45d15154276c09710a722eb496118118aa4915099b024b49faaa8da9e5785f87714e4ac2c63b8d1256146538b19451465fa3e25613b2cc2bd2b0ee978b1a3e7382fc47a96296998c112f2ec2ed5905fac657a2e6185283ba8a2fc4d8b292f4b41dc176978f72bc518234af2fc1261ee578fa6783b96ea78264f70972fc6104f15e07753c5b82ed4f2bcf722c47c678a597eb586793715628a5b8594f709f94b25c5d89d1569a8fa2fc17e4e8ea28a4d9a20a395e979861552b29f8bb13552c4d4978528c347d4515927e4d44bd692bd1744c15e45450a9223e4dc4fc9994f11f30d150618ba1d54917eaa88aaca0388ee4b8498da26c16e498fa2a444a8a18623e3dc8b22e18645d59294cd12125e26613b47c8da8a2662752104ea8a53c668a54bd710a7b124cca5840d7118a2ea3a88194f294a5a8e25eaf82bc772c2186584a51122a4a7a7608b132c48c1152a9a5a11729e29c53c8b9151548913b5c422d4518a0fa08aa29322a54913329244c54d210af45c0eaa48c514a97881a6ebe85f896a6e44c9f853c54a5a30d2f0f725a4fd1f16926e4fc97aa611b23cc4a7655411f514c511f1d5490890a74bc9fa2ab28a785793723e52c9f8aba264592f11b4cc1545288b13a908b6897a6622d170a313a61a9a13322657825d333dc4fd4b0bcae69789986d94e15e558b714a44814a8f8ee224a30750a330c8b8b72fc15b4bcaf296152294a30af25e6d8b714b2fd4f4d4d7)
(br 141
(k 9 17 0xf717e19e13651d9935c5f9ae52c35d3b0a54bca7186b2a062cc214d11850af0af14e47c61acac0857ad229ab0a5612f3d461a9223e14e7b84c88b14e6d81d49912b22c13222cf52a5491492cc0af5d4d719e2fc3d49391f25e28ea493b29c21cc340d890818999b66b8b31a21490f536d79152206539331453452f1530d128a818a90d122c59a3e4ac4ac2cc959b62924aca90850e6689eeb883d5491693441a2428979ea0bf3d51705f91e44ca5053a2e45829c2fc8d07b294db1334fcd70bf1ee95ae22d65341eab8a2e276ae8ae8b8a2e919662e21235c4db2a64fc958688d745c4ac6b91629a2e28b966ca848cb329e1551d4db0b893f5ac5c54f29415e3354f0cd49d170d70bf1174bcdb0ada464bcb312f4acf50f508525e4689d0f51d4d16241322fc3045f8ab35c3d4a70a7142ae9b630d654f40be5b8af1862ca5f92f05942bcf51f4174852a454d45186a48578678d72a463029c4caca5495d1b40855252f29a1321eeae8459ea30d53246598a694534433c8f8a6a6e51c9393b40c23ca794708f1ea9788999e0bb294a70a70a70a951c690f65344ed531714cc29c999490a753d2f35c4f49d85c54f4bc5449ea664acaf36d1914f2d2171132132ccaaa6253f13b26645d490a297e9581869793f24ea989383355515e97a2e25e4fd3b15b48cb31510b34fc22e29d2f51447cc3061a5e958d72768187a895a2e1d645cbf08729c45cd70978af1ea53a762aa9989fa266da2a0bf3ac30c5185090327430caf14d5547509d14240c4582a87d044a9ac0aaa2a4d70688ea8988b84487535c8f8bf3349d8555950892aa348aaa663442a5171172aa4cccd1492e23e90a07d276998549ae23e2bca712f30c4f51729521)
(br 85
(k 9 18 0xf72564fca2a264cc1ae1a25f8af44c4fcf728e9682a2899452924f4992663445392b4bc44c1665b88995e35c53a6a4ac4d53d2929380d26ba6630c5394749c545232664fca6899ab226630ca51d4206ac8a54dc34456c9598614a99a5e1160fa4788a2262bc528d714e30c30d2f4d43dc9393725e1ae4590a908998d12562bc538484538d149c47a8e0eb574998af14e266959ee1531ea9b9472fc4dc2a422cf715ea38a3a262a648527113534d706b8969529992b2f23452f4644cc9f89aa4e2926b86d94e14e3dcb314730d15029d35484a694927e4dca2826a7588b09aa8a6b8a519a29cf70b9a6a57cb593749c12ea995d4fcb305f9531dc30c3b8612a61f48716624e4584595e81835d5d07d2dc2dd331331ea508cd16b2ba4842bd2b26a1ec8b2a44d4274a70ea1465b9a28f86186b95e1865f8ac91315951444d3f15b58c93a5e12f2cc2ec8f1273dc3dcbf11319a5143348f4fc284af0cd1332bc335270a7274d74f41824f47510a26658d7107518abe8a4aba13a186608af24e5b55906ba5e4dc95a9a1535646194d5151906b89e15e11642ada11408a08a9eaee0e66182bd754bca50d71865382dc7515a295354845649a9450579ae15e7a9452a62e6aca7a0bf3d4618979ae2bd5b14523e4cc2bd270c34d54945517)
(br 71
(k 9 15 0xc3344a493f0f52a4534a9a2623e9386b9b614f5bc458db1a291a5a12e334a4a663653f1332bc2de32c4ea7e918bb0af3dc2e229d3352c4586c9692c25252713f13a22ca59334dd1729a5f43c9d629a5f4af0a7274518b6868a9a4289f91f0751865799a049d612bc4e93b0a747c7556413aac8a92e222845ccd26ec2826c4e93745c274a71661f426c599860fa26c585172a4a54841ea12e4caa623e4bcc30d23d47d49cf559549149214a68a193324eae8a514d514a915d18613a2bca52662a442a4217d19c4287b92e1622a4bb16f24e5785393a292162a293d14b4dc8b45c24e0fa61a8a1d4d11332c21334bcd71613dc2ec4586b9ee29e99aa615e4cd171175142927b8bb17d2a429ca30d714e45a6e6da322b647c49d4f19635cbe8af09fa2e24e2969da9222e54d2114529254c8b8a4a429995214312f56d172760f74bc50d2723ea9893aba12e2a454ceb15e4c88ba4615e45ca72cc4bc15e4c899aba12e2bca71ee1ae555175bc3d4998bf92f45c89899a76a295336d15)
(br 57
(k 8 16 0x5842f8689132fc538c31ce1621032fcc345c3dc3dd4f27e36c2aaa78a145caf1190db2c28b91335c4cc908a72561528ba5e22e0eb27630d211135648ca5e25e45c89852a9e9a835d3306da2a9788aa5613289881a3222e35c29cc3484af5f453c25d3f17e33c8a89fa064cc26c2fc40d4f2a46d9132569789da3230c5f91357c978b7a9e56c6b85252f4cc35c2dd554fc8c85546ba6650cd09954f430c5b8bf4ad175142aa8b816eaa95f2fd330d750c968484bf4ac2425f8d74bca78cf06b9ee1ae2fc6da5e2664bd172760bea185b8618c52fd2b12f33d1904ba2e39c40cc31ee0772fcb719e8a85b8972ae45c45cd717e89aa61534b417c7393f17e33c6b92f4d41a25ba5626a19a5f8b705fa6a5d89a9ae8b8344a31762dc4d93f25e33c5382751735c554854841ae22e5d8b757c2dc8b85d9ee29c28c5b9aea784c88b1a2678538d122e35cbf46537)
(k 9 16 0x36c1ea4ca6a2a64d4d103dd3522c3447b0871ae8189a85489925e564eb2cd1f0bf16e95868a7a26a27e458a79768b8264508b34d42568994626a49ca719a26d23050a261167588b8689d61f454d275541d4d70b31812a422ca314e35c50a6a1125f4cd0bf2152103ba6e14a538930549ce4d8a30f736c36ca791735c344c30658bb2a422d2113740c35c89a2e0f72ecd110330d1f06892e26c6da7e16f1ce2a4f71ce8f99628c39cbb0a912745cb709390e5382dd1723e6b81dcd711714540c6d9761ee68a5e2066187e0cb25c29cf70514e71212c4cb1462ec618d722c35c4bca71371cea78979868185888f8a72265d89b0a730cd117c3444648991729434434487097256358689062065182349aaae1d42247b92326e4c8ee10622a51a9e1121dc2246b106999d61a24d81dc6da661325491735c21c8f92f11f344c32fc25c14a909192a426690a0630c24e348c311a4f5171212aa1271f46b92b17e29429c1ec7d20d3509b2664fd4d09d94e26c1ecd70a62643e9b6b788b8d71211b626a8b8fa232628ee1131dc44cdb09715f24e4bd03093a6a8b850c95a063dc29d171d445ca548429462a320834d4295212a41126d8a39174845553b14f40c95850d811425e5350a792f40d514557d2bc9d))))))
(br 140
(br 166
(k 9 21 0x2a48684e8a91ea1eaa4ac21532e2629022862369d92b2725882744ed1b2a47b961292435b10f530425c408db1823dc2448696205b9627a8c510a5489c92f0cf1b26bae22463dc33c7ba4e4ad615742145886b94a9086781ee6c8c10f5545372724847d0938eb1829b9392423a83dc598d71dea89710db5843bc7ba464842c4b0a4e5284dd5121428a7b8d715943c30527242a185dc90a3e3bd2b1472864ec9e833d534e451c24e6daca0b9314a29eeb08938b72e221a5c4f7149585b1182a782cc8f1392ea5642a4f7242ae85c54f434256b893a73852d650af4acac91309d27a9097105d8bb9ae5787b92147c36d0f10f2dc484cf54c44c6b2762e47a99e49c4351f10321c33c970b94ac33cb70a92365786d90d43c2944091b172514869de14a4ad212c42e2ab8912a6574a487317143449d210af23e4852b39d6b22c11f2ca5d8a92142ecef12733ca28b73442acb784098a18a2741d6ba90215e608a511f3d52f15b1453dc29eb7ae231453ca2a3e4f5530b315e5bc608628a528a7b860ab24f4e707b953176274850a50853dc47c9d07390a5d8d208f2945d84793a3a87ba5e90823c1ac8b21e548a28971544e85b59921a24eae8ea0ce43421e5490d32c6d88695e2cca505497151c2bc25d2f1528f83eab67a84e8ba8ea2e5212c412d12b314f72422de6c8d251d6109d172514d145c57c9790f11b51c51c68aca5143047788f1462bcf512f15e274434a310d5642752147c24222ea98ea2e48f84e94a9e823c8b1661395c42c95e15e8689d09d204c50c1847a72a992b14523e4f51711f40c2056136434418a8fa1a25e4f4ef10d484314b2a2621a485432ecc3)
(br 190
(br 151
(k 8 15 0x529154e47a96234457521026855314558852441c46288529472a724947aae2272b286081b453962204db09d182778e514345c4550d09d88a9573ac7a9522661662c686a2a22a4289dade1ceae89994f55c915c40ea274910e52a4d102bc53a868a8f717326ea385bd3b56c27677a6690ab206c9ea1ea539823143096d06c8f513b2b262ae20ba1b4429325744cd252445c84295948410a908f506c8753d4c168433c7b9a2a486d86b9434cc9092b1333bc3bd791661ca5745d89b9b6132a485d9dea780da7295b2762ba629722425289d82395e1721991553c4546d8b335c12e778db1ca7a94e1531725988992b2867287a9de6182ec55ab214923ca18b33943dc8534551)
(k 9 18 0x4ccf716e5c89b1b63d42bc4ac9b9ea1722667a865a6eac836a421729c87a88f1032e5452c41629c92126e4ad130608a5162b28ac88f4852706daa21c4898c135c43c22687a7235c44cf71394848191b0ef1721ee6b9134dc2e47b8cf0b91ee57a6628619e9084891e11e595610a7ac2628909ae938f6023d27266778c521aac889a722f6a192b1ae61858881a6e1522c53324e12550c2865c88f19635d3323612535d374842945c84595e7b890a56738ac8ae8d15441de2f257a262a44c8d13dd4f4e4151272899ee2bd430d71de8184c8b5a72525472de524aca9e2263d4a7a8604e90a899a211644d4543c8d82922f8af3dc688ef4ac51c3dcd14844aca390f30c2caae860d3930c22d452922ba30d210f72640ee2bc7aac23dc58a9e93895881a722ea58850d4736c89849d6156453c8a852a72b886794934415ea193926e35ca4a42928bb82acf71ce21e36d2719e1ce7aa6e2bc0ee6785895e1625b8519ce11e39c418a316e7ba9e0c52bd2b05492123c39caf09b33c23c1dccf15e6d9ae0b116e358364b124e39c8f21a35cef4cd530e712b13746c8aa9e2929385c49b933544688a921a5894514f053cb92cd3714322a938585271273bc8f1273143bc53cc54cc86ab209394e14e73a8619e2bcb30b0a4a54ca89ae092a8e539161621ae929de172688a88a395e3bcad9861de2946b8e74cc1472e499a4a12715eac9514545293723647a420f533c43887a6e29c50c8795e14e33c57a4e26611eb29ae0b14cca89473bcdb11b16e51c26468a1e16e23c67a6e35c61825cb32ae35cef44d3b12115e52423d5918a29e49c958a195e7b8958b189d1215642ed1351cc3139048a728992526e6c813a619434847ba6608f4844cca192b1454e4f739d17))
(br 178
(br 151
(k 8 13 0x14a5242364944e95295829ca52b22a4b11825445445444dd590e2ae84c84ad5129c5448f986c387593b11f544545434cc4cc8f94321a60831ea897621a23ca3182a79ca04c87d5c44945447d6647107d05d2645382655d29e8d8761cc574ab5449107aaba3325496214a50c4905e4d70e5525714345745fd3329e609b62b22a60a954d5927428c4943a93a2a45392213a1f53707d12614e5d84e8932141dca18a73dc6797218644c1f4eb12e49cab075434d1)
(br 145
(k 7 14 0x5889b8f723e2bd2b12b5c42a48f136a38a326e10a5f89b94e2bc23c579ee2ba939b627a514aeade5145745f97211f4ac57a9e1721469ba66a88ae94f5c457c26c4e97e33c5b9a20f711ea88d124e558b8a36156609ca29e19e8f93709b84dcbb5747d18a09d514a8a3e5f8a7a4e26e17ea78a714617e679ce13362cb091b2bd030514d12e42953b13b2bd0d)
(br 163
(k 9 15 0x248a5a76276124af1590926185849135c04953c5f95e24c5f89744cdb14b1ee5487614f3dca591647d2b2b644c8f92b0ec525611827282494b2568182c54518635c9d94b0494ad0d46c1165842ed510d752436d0321a8d8c110d2c468a6e1250518bb3dc85344618d10fa2865397e16e2ed4f051a9e244c50c0a7a8f9ca2c20f6a88b12bc53c6791f1ae81858959122869722263dc2fd0f26cbf54c538cf15330cd10d161449c95af614f22c9293d12b2a57107bae20c34b4b12c234456443d4b1333dc68a8a868a59370450f630c47d81344d09710ac922b0844c95a6e47d5139432c518e729635c28c5852733c584a89332bc15943ca71ae358ac8cf15e58a064e835d2b2262dc44c264d707d16b35c869161ae9283e9865793705da7a18651a3e2265242a4b08c14344cce51133440ce8d9b65f9562c25644ccb8a1a1162a4b12a207d49c4293b0850b73dcb915308aa29a21222b22a6a7a5a1ee9c8ae96116e2ec4c9514dc30cd10d112244d271371611eea797f14652ca1a660e724430cd129ce50991251f41d4ae89da9e4cc539221ca5c46101f4914cca594527229c4e43d49da9230899a4ab08174910d729e3d8184a50fa22aa22762bc899371ee588d136c8f)
(k 9 18 0x10f23628c584578c1564a91512e5490bda3e44c2e48fb0a5c41829e91346ce50879373142e44dd4b14b274d70a2962a1a0616244c44caf23e958678579ae18a3984dca91a261446c6bae2479b61222c45646baea5145d5490d726ea589b90f12235cdb4343dc8f8578bf23e156a48494ab584249370959cea488b28657c5b9ee1ee9b84899e43c730929624e853c910914cc8f2a414f35d6109db0235c53d6111630c3dc3a9ce488244c32c4514c14341ce998678998f71842dc38a9eb086793221e1c4c30eb1ce2bc958ae9ee43c89867a8647d510a915e11e28ce71720fa5f847d0f30c559221ee2ec5584b97e609ca1592ec5782f8af39c2bc8f9ae23e2766b99e1aea584cce72ae43c8f82f86b05cab24b84b8ee2ac47cad90e9b97e8183ac4ccd717625d3713713712e6b99e2bc23c4ed3743c1ae53c2148f4dc53d1b08f43ca18a7a567b889857956939b6025c4297656d372fc2fd1f11f49c2ecb709707b2ec2e4a311e21e438428b92dc17e5c821cb92ed1f3dc08747d2717244ccf34553))))
(br 184
(br 82
(k 9 15 0x972760ee518c214f2441853b2c402d4b43495d2b24898a54c9593d51c5d15153c39d3314f43491848d3d13d53c365614ec54ca793328e7b8f5574b99532be56ca594f1755452f0ed1b1250f61dc5d4615841761847b4f45847d0928774f4854844f4b110d0ee488a981dc1dc5391f1ec694844281a4e524559059116236818771caa893a2c21dd0310321cab88795713b39cef0ef25c3bd2b1ee0fa494a188b45d53097aa2266358928fa4ed1b04ea7625c518af1ee22ca7a1a0fa21421a3087d275211cc2a2678389262a433d210730a92149d14e3141ca3e9b212e2a62cc77aa22a43dd210a92748689c83488b60c9d86cada29c4ec878f62764ccc35846106912125c5185d08a1a47d0a21748d952364236548971463083e9252ba46c308e222e1867793a0c28696209da5a25e9295127a30886830a4a30c5110a1b645c4e83b89e9162890d07445c868d91742741446186a25e30c3d8ba21427a0e8d2728308cf21a389224781c411f544f718aa993215154d3306929c1a51709927a21a1eaae93d5e4484a70d721a29c8fa6645d2f1170bb3bc364308711dc244b330c3bc9e92327211e7b8a393d2428f848854d3d28e90a2e4586b8ef0c545c184a7494ab)
(k 9 18 0xbaaa64f4928274913954f2bc27a18a45d2d15aa98274e530c55c96a5e25a18a97aea18a2a89ca2a15a92a261220af2651515a2c439439468a7a50c9d0bb1f4454550a892229e45847a2e30c4c88f92f1f4c524a7583083089c9493644b49c8969b2a391f1f42a8991252b4f513d13d3948a9251131251f44eac62268993d714d288530a186928274c321a8aab20e60bb14e4f4e530d6d09293a44c56443d1331444d1512f2264293622a28e8d95353c4947283dd1f2ac1ca494ab45c4bd1b2c222a27423d8524a0a92044587b17e25e3e84e8ee62aa67584946293d30c314eb2369d8a98c524a6b88d8ab15d2c42ec5745647d2c48aaa6272b09513d44517b11348c8f94b26623e18a28e8fa7a18a9192b11728e47d3308f17e25a484999ae3bd4b1470b14ac99aa2558758f550c35d0d1150689595bcb195b23ca8a7628e4b428e42a7a27a9da3609156490ac213d4948f94703d55951c9e8854b4958959172ac1026b8eb4cc4b456c9e91e11ea183148f1431ce51cbb49443d3b13b47c56c3d51f2ac35c5fd3b4cd7b0af1763651b1430eb4f43952d0d72864f4af2b208f50d133dc1ee9689ea4a1ee9587b9632b222e75a6621e9d8e61ae86aa6ca84884891e2bc1ee489564341566c8cf16e408236434419862ac9129c0db25e5385393214e204c321a48a2a0910914bca71f40d72443987d46c2648f1560e529c29d15205250678692442ac8d96129cf50991562dc5783e8c33643651521412508b4f4ab214c51531b214923caca2a3142a614e9293b23c23cc55841b296a3611b0b462a5e11544c6c8a718a18a7586291524a6b9020e5184494c50c54bc45cd92aca90af11628c4ec2a4af49424aa98ab15330d150914342a44f5150fa8d840843c2cd2f23e50c81544f52c45d))
(br 172
(br 82
(k 8 17 0x1743491e548b90ea33a2ea3493a1451a445112152c290d0aa022a0604794659aba57499266316b6873916674619ca133394ae9b613a2ecae9dea890d04e916494a9144574117266478a2a4a548b92c4c086190a1762490d1c44cc33c5391e3024e8514f74343955d15202ea5a86962488918e51864cc228a958429c434af0e61465d81a58513b5d450d2516d2ae2893a05d2ac5387b0bb30c3988f03b8f64e8ea11213a3483d972434b10738b92245b49d21430c6552d54521)
(br 46
(k 8 17 0x244b11522142c4688ea10a7b835a2a29cb08588a95146285486796212e29c8f9961751d4629662423946296e115304588e51812a43955151440c5391f28c1ec618b35841ee4385992e0be5b8489de33c454629521152cc8f946a99020a89cabd8d10b11a28b848a9222a14658a426793316e2048b8ef0850f7244b315219e908d1091133484494a91de344b154c33c5885898a0ea1526785898a5987596e0b1244a314e1627aa6e1162c44885892e5242c4a95143dc54c890eb31451cc35848f06193224e1a49123e0f616ea98ef1ca4bc8908b9853d4928a90a9514b10a729240d151211662ee54c8f92f45c06b5dc3d91e29c979ca7b82bd5129240c548b108145cc52ac28e6185d4c31ca978c50b10c3122265150a739462a765150d)
(br 58
(k 9 17 0x1331a25f91f0a5ab6266a38c08c14f51716e12d44c979ee28e47c979de2661ec4ccc32862669d84781ca52491242d2a4aa3ac21170e53142051f047d274f4b31473bcab0d12422c453c8990f2666d8ef09114e8b858a2a1b6242728d21622ba394911a23d91e1ca1ca7797519d24a9091f22a4eade1ee53cbc83dd7550c54490a4a4548f851825c454c117c778cf2cc3bc8798611523e4b8f719e5d8598ef0f547c2cd1529e5b9020ef51c5b9030bb12d51d1712f3dc3bd270f547c23e57a665584884ec8b13a3b94f08b2142447589d1469688b91324e7b83dcc09ca1cab094906d454275210e22c4af0af47c2c4f523c29e9e8878f729e9982052d44c53d3b2861ee978e6a983d4bb132091244909764d89912729c4291e1221ea14eba8e50b497151242518574f530449c898f55841163148f9d6162162609ea12f3d49910a0852067591f2441eea991f11f3bd272c25585389216228c2c51308f16247ceb0f7226978589361762c4629221627a87a94e4080ee90aea2ea818ef1271d6929172753708f98665430cc510f2864ece50a193b2443dd610e21862c5212bd0d)
(k 9 19 0x2e44c85c90214e25ea8a2a2ba5897512122450c348a1a2a2042e48a92f2263591f2740523686a22a2664e97515492839ce51623e8a8869302274b0836845845a6ec088198554422ca993328eb090d24a4882e58113217549c7d24a4098a25a14e608e50920c154c6d22a154f50265155446b22a1ca4791f2864349682a6a89ca9e872b4a21ac293a0c3274b104086d454550b693a3dc7d0c13d42c525121099ada226a298524a28a8a93a09a3884283da8a5e4d10812c4454c10a298213ac083dc5f93a2c4d11f49eb8a13a18122c30235913274812c228c39c539521272a4519626288a1020a92043dc5392214e90a2a4f424c5d8488359ee45c49a7a2a22bc7ba2a42830c850a745455053a2a58822c1547b8a724423ca92044c82cce717e2bc8531414e7a8f724a1b12c468861aa2a2862ac224a214629724347d0176a889a4f43d45789912249489047c8f244c508fa662651554c4341472a4f50a73047d28a1b430a345450e22a9250a7454b104b8bb204548728870c56049115106d2048b95d21a1451b491152588628fa0fa29c39982484e70b4304548a70c307d2645385d89308f9763d8a72e5510c0972102344854f420621ac0902484548c14544cc5454503ea8a5392521a454b105d90226e2ed81152584c511595))))
(k 9 15 0x125125364bc84c8911b44485246d2c27a8ad081454454928aa0e529e9e961274149364c127a454494574688d9514b106d2641a4a286d2b460a8a5f92d604bc9851ca4844853d24a5849d1146c46895d1172c5452be1a2a396d27695961044ac234490a4a0b1514a39794b40a71b51524a9eb2a32a05d89d3454525a4e4a489160465521214023cafa4234995091b0246c915d53d21a08160448c9cade54c608729a211f54c979572761aea5a422ea13d54d210911021ee559ca9689c9214356d12529611b48435d811829e90d0b14e55d0c5a5e27a27a5d4c154c47854c9793d2051b2a69e93925645c9d853d7513b39c8107a8c32ac8d9824887b855a2a1f48d8e524a9082ace52ea68844a1aa489d82be2bca492292a8e56c0af51d532461ca9d99e15d54c959eeb08ea06caba27608b11ea29614b50d18443422c454e44b58127a0a9ad69e939035d3d54c97aba27aa589ea8e09d51cad8f7585210ba8a9a7ac085849e83a2c55d244a5))))))
(br 144
(br 138
(k 9 15 0x1462ec2749b1ae4342faa18d22741dd594342b89ead61cc1a48f2bc4ac8f86b97143462c39c93afaaa89ea6a564a4a660811b440c959275f4ca85b52f292999352e42ec2cc5f8bb08d3dcb915926c1cc5185c85c9461528694e304d71d6ae8224cd15d4344e8b990d5644344f595089a1aac8349595bc4345599aa387384d82ad592aa938eb1aea393f5f44ec408b315924ebe972155334166b7866a1a15e558b797eac8228428b35f44697297a4a11f4aca4815e5085fa920bf15489334bea4a19e4ccb90a4859ae639c4bcbf05cae68f82bd73225255644955d54c4fc9c8578af83491e7586ba4e15e66a7a27a24a5f95b54c0eb4f5711535f55506088f1ae9e959524494a48d72e42b25c85cafa35d4308f1ae27a2243b9d654c1773ac5d88511a3b9728fa2e12e3040c11dcab2bc1dc5f9462ec40c958e61ae2921667391f16ea990216e47c25c5191e1cc5783a95629d6f081946234544bb10a5c89793b26a5649285085091323e2f9022e49d0c10752bc5d8a313b29c2bc8f0511dc23c9b08d2fcac85792b06d2fc9d434c3)
(br 134
(k 9 14 0x8d31a28e23468861a9a4e8b58d122429a6b89793a30c535634cc5642c44e85889793aaa89da6661847cc309d34513057a661554cc9d35c4cccd1d41ee2b28f93327429c752fa1865888a11f3bc7b8cf07535c2ec5c8a38972bc274d729c33c778cb14e2267b8a35ac2a45d82244ea765396b1f454c614b08894ec23e35d3b5342fccd4cc29c284b10968ee26cbb30ca509796333c54c2ecb915330c6ba3e2fa9989fa2611216e39cbb16f2b667847c9797635c6784b8cf0bb4dc6bade3d83da664ac564ad88fade2ec9996129d3b0a70af1a5a915d2953b1722c2162b899a152274d715544c274aa989654294619131ae2e454afa2764b45ccaf9373061ecaf11629cb112f23e51ac625c44d6f12f52d5951d2511f25e13aa387b844afa56c9991f292534b9061ab2528ac936176186ac95e0d25641dc65a660aa2944e94e15e458d10bb1252e2564af1f41de25eac94e2bc5b868a9a5c87782757347cc34ec2de5d85799e12e8f833c974fcab867a6e08d344f744ce5)
(br 129
(k 8 15 0x2745c8a19555449a8a18579de4e8e717e24e6ba6624e5885c897a664eca705ca5e4ec9399e9285f89989989994a495590ef4d4bb0978bf564b14dc2bc5444cc5c94a494b14ac2c25792f0a72942764285594a584274d73bc585350619de13a24e9593729c4dcbb55450ccf51c1232e4b091b26a7782a65fab24d46ba6e45c4dcafa4aad8b989a8c315330a528668eb49454d272ac1aebdaaa29219ea99022a226a54c4d543494b694908915954d5508b26a9c97209714e1125f8cb5642fceb24e35d3708946d1f)
(br 137
(k 9 16 0x15e0b9236579ee15e156ab846d852dd1f13d23e51c51cc4aae7789c95e9395f27a77ae64b4234cf13d274272b895908911a08946c7b13a2e53547c25a6b92705d0bb5ec44a3ea9815e5f4891721de50a8e4b45544f55347cb10b78a5a8e778b795347c13a3d9ae9da4a0f61351dece94319e2840fa8d93747c5305b91a08d4dc8d8b93dc097275592c5870f718719d3dcbf19ea98534b126a56447d890cf07b47d5356c2fc8f8589de559a226e23e11e5d8f72e2c189eaae08547c176234234e55bc8f034a7a564b69352fa7b8468f758589097035c8b2245589747c4b4ad8b8a7a5d82b52d30615eb68284ab2dab982fce547c4f5571612da529eea98112aa87226e3956d16d1d4555570a1172528b8a4a58a2e1572a21a24e51f2ec196a68bb08f13a176b8a2e2a65351f0d723e9d89f91723e9aa7a1250771a2d39760973022bc9d23e9e93951c45c7284b9a213a46ca117d2e4284a508f92e22c518b791b2bd252c4c3)
(k 9 15 0x50c5889397616217254c5595e0af0a732d27274758af92d2ed250eb1629b82a6a3a4a4d49f85da8612d2ec589594dd5b15909716e758d70c095750cef0cb2aeb084dd550bb215494cc50c1a44793a14e24e2663993a09d29c8b35c2ace51273040d24e88f14e2ac970c1171156304b13343bc10a66ada5d85b4b09963025b457ca6ab62e6a98ab23c0b95b49d18222c579ae2cc9b9d69e8c08e72ee54c3ad6d0b32e4f70aa8429721769285b489295590af1561722be55844ade4dcbb0acaf62da2ec8925ccd0ab1161162956d2c66b84283dcab0ab25c5acad9732be57b1614a2e49f91e2da4e8a482795a29a688bb84f2da9eade302166aca6e75a3e13513347cd7057a6aaa9611895244cc48c9b88f916668a71a29e8a395323e22525099a6651c9593729c33d5308947c7b92f0f7534d75dc13a6b98617d24a5354912535c19a2cc5c8af2ae7787797335d3d068ad230a9e94908929a14e7bae6135614a4abe8f81ed250d723e1167baba3445f49794e525374ec13c9b82c5372cc3dcbf0f735c1744d4534d12d64ec9982cd5f22cf709a89e448a6a7e8f8a3857a6634451cc30ae9eea98bba5e958968af23e4ed253ad1b)))))
(br 156
(br 134
(k 9 17 0x11251447ca2ab21171d415e3a8570f62080d6168822fc9594a2564cd7d31430d15099af20bf58c29cf715f2bcb9a2a9a8678529ee156335150618db294498b31562bcc506113606126c8a91a334bb08986a45c6197628c1749a94929ca794e44c9d8993dc66a2a0aa335450668a3a265d8a34941332fc579760c27b8a72941ec498499760f71ec4c946099af22a88f09d8ee0b4710d25298a48ae228a1124957d15b1533dca3933294495590a98a55e45e48d4d445c235352b2548629332fa5141172ed7117d4cd251475645e499a6a48ac215e36c9283427ba564cd7d13b29661818a454f754c9da9e17d60456c9791f22aaaa2625629e30289a3e25e99a9a12f15e44897a2a6688f9151ee9a88b9352663dd6105198a26c0774546295e15e51b021f42ec6293b24415e5d94a0529769798611508b314af22e3dc1ee8a8ee23e7783e96e8982651524a66ae250889899a762a68a8529ee0e55b45b4c511f22e5294553429a618ef6b45bc5553b1731ce43d5b22e2567b91528ac488f9451ca2fa928729ee1128aab217956c65cb992b4ec574be8beaaab1858cc30a54ecaaa9a1721caa688951425a6184d8b91ca4551714e0ea294890fa0e20bb24489495596844ac256c39165e45349598653c3bd330a794d1522446688b47c47c47cb95647b93345d8102bd1f29447d13079394a2856ca9a26515250628da16d2bc5d11a069394a50694546687d24a5089d8af0ef33445c92a261b633c7285794a28cae88b925116668509dea781b4668ee618879151454bc8b887a664d82de6195e958e2b89620589722ac50976172518a90bf1863dc910a31332ec9b0930a39572ecbf04889915624cbf47c2ec4591f1525b8728751794d4f744cd1)
(br 92
(k 8 15 0x1513d453d530f5524c28234d14942a6688229deac8ae8ac97652828a97a6e4957d1491513bd4d0b119a9f8678ef0cd47c234d14d40ee5d87792b5ac2aabe9ad53c15153c2c4ef4ac92b0a0cf2cc458939769a877857a3e2fc628778c324a588b29531627b9ca17617e4d51f21e1452c4ef16e33cd144c4bc539490a74d4589251868a86b82bd2b4bc77937067a7e9285f8ef0ef4cc978919ea50c92ab226e938a194903e943564146a8a6a9285da6e878b2851b062c42ec1b4870b128c57ab214f5643954551c1652ec519a22be4dd5115e2daac8a14bc2b2488af8c5ab2a8a6a8fa0629a2345341b48d08a29414a2dd4d394b10a6a7a3142bc92962454a10c497629a429a203886d1143355d079394689622141165d87929449491564b08538b08e53144bc899760a14acb09ee3028a8999a2be88a9614d517)
(br 85
(k 8 20 0x1d614540c7797626621d2f40c9a8ef2bc458759623342ccf70afa064cc5b88b1ee51853ade8f8998548a2a068fa4a0a736d3d05ccaca46758f51de9b87a8d723e958494ef1b64bd2713d12b27a244ac9355844f51f1150ac9451ee54ac22c29a8958b69ae2a6c284f4cd5ccb089e9de1868f8548bb495711c407526a5f89aac217e9e85393648a9217d2443ac6d1ca4d497912057ada27a4bcc331430ca519a0af5f4a4a2a49449ce512f4d4a1127186688334a29252e68f86192728a3353d0a14ac494891a24dcb145c2a46d8e50ef18a1de1dea993f54493a4a1de3dc8f8388995c447c77922b58778e530c2ec7b8d91471ee4891f45c1de2fd6b07111724e3bca9494394929121de619622a645c057174991161b5710668db5e5351170bb3bcc31172a447c54a4a1324947b857a2e729421271533bc9fa4a27e618f715345d610bb12607723e5d97e116588b734513)
(br 71
(k 9 17 0xa393f25e4cc3445f8db0b1334a58688a3a9eac8b09b20d22deb98a99ae16f5c4c0a9e08d5c472ac219652c295590b16246ba8a9e85153d1255c45656150c2ec3352713326ca585153d22c22c0ccbb1b6579de0b73ac3ad330cd2ed3745c5bc28a4f4514895340ee58858a8a2255907588b186388bf5c44dcb89421d668a2e8f87782ecef1b42445f4a145c35c3691736c54c2a618a3895e22cef12528a36462a2e2f24948b9b61de0ee1b51728417692ac2b883bc9f84947125aa9ae21475cc2bcbf29e5889b9421b226c3b8bf45c53c8b965584a90890b30a9584528c22c215e15e278468929525d8a315322c53cf72dab885dafa388458c324a5881368bada508938cf14747c979371ee3d9ca89848857a662644fd2514e5ecae8b109da92534b30584a91869f9161664b48a8d92cca8a4a15e4c9331372267b8c309296649c8b06c8b34953f54c24a17661ab21666689ea8a2e2514b0a9e1169ba2e1612e27a844c912bc5c4a128a2c254830d132c40f65793f33436454a960711621d5251120e27aab27782ed2513729e66858a8a4ec2ec2c254a4a899b623e49c234488871ee5d87a92d1624d85d91f28a2c4c33450f)
(k 8 14 0x8b8979ea35c9392305f8b121e29d6524e45c6ba060bf28c728b727e2a468a3e27e2ca3455325645d130ef14f27e8992515d47c23e5f8a3a26688a709b1a21ea136688912a43449910329c51a1e1ce2fc53a2eac843ca90b10d744c8b10f4cc2dcd10509ce35d1753420636c5d8b719e918ef25e226878588d914e34499a2e045a7a8b8f70f71169588ba4a0b158c5b8a71172447ba2a22e68833c45cbf1de5d8689ee8984593d2b63dc22cd143d4509e88d1868b86196526e8789ba26b082843dd1306b4fc979372a4771ee2dc1dc8995e35c5f87b8b70d92bc6b9528b8899b622622e5d8b0a667785f8ef19e68853d152b633c6b8ef26e818335251ea1de9e877ab61ea18a3dd4f2fc17eab8e719e3dc3449b50c3d46787a97e2953706c9523bcab85497929e7b93744d0f54c73)))))
(br 164
(br 134
(k 8 14 0x276454668978cd1dc244890cd26c2aa669ee2aa6343a85c8c313633499a2a2a42a44d98a1334eca693513629661830d15334a105651f4d47b88d94d5d44b4e504cd4d46c9691f3141ce1661dcc32e653d350af45c99a2a48b0209b45435cb31863b8ab07759535077454af057a4a45449ae61764549b09aaf215e0ba8788d454a28aa12d25e538a7a3e14f2bc933949101ecaf14e6b8c313229c770d726c5d84d8c328c0dab297e4898a26a2caa789aa2a3140a31b61dc9794e5783498a9d85791526c28c9788a99a61942b8896933048a9e12258d2512d564af1330a945c969ae51451c9999a24a2fa266a59ae28e878668af33c35cb99ee9d887a6ab08534e511f2761ae5f5552242bc61aca3345954506b8bf46c45ca58578c343d33454116a28c3115334515794d4c1)
(br 138
(k 8 13 0x30626a29e3dcb92cc2e447d8945c4d54513336c4d49587b93d47c9989ea2e4083dd1f20649452c599531ee9588f8b90a746c47d034d4122538b2a4a6da7e23ca789a9ce33c8789a8a71868f8a2a4a40aa2066a6a29e9da3e26a8b850c914cd59035ca7b020da5c82058133535342508aa92b022ab212e2ed53204b28a28a29029a82e8a71861352cc8fa2e4ccab1b12a230c3344acf527619a46854a8ac494f0f55951b30446c234a91b6236598548af854a9629659a360e66d88b95648848a9e5442e93b0a722e7ba3610f4d48b8e621e1327b8bf54c1b653d1b11b2cc8f87baa61ae3998216854c6da361228f9330169225488f92545c8f15326645c4eca9a3e0be95853d2b17c99a2e4fc53ccf1ee1868fa3623e9a9020a997e9591f2b222e9f887a662562568b887a669e825cc19022fc2053d11f5644f4669229288f88f96635d3551571)
(br 135
(k 9 15 0x7a92708106c9027a86c9454bc7ba5a0b32967a93b29e8d8a28689ea28c5f8f725e478a69590cd1029aa3e7a92f2da5dcbe94f0609ea47d5918a4ecb2836d3529623d2708fa6a4bd454dc19ac092f23e544b90cb1b61cc29d1b0db0e52bc5d8a723c23c244a710a618b91452042e42fcdb11f53d3517917946c9a92701ed332bc618ad2ba2ed1f171314ef0d904dd2f5e48d93220425ebc93b29c544b8a9e25e46d5d2cc28c29c5c8679025987291e24e5082cd2f3dc2e51f0618b92147a9590ea116b28b892f4d4bb3441722c25c4f524429c66846a8a2b48109691b2ecd10429722bd851712c29a84888130449c5c94228a62a2e9e86285d99a06b2042eccc91e0cb33c5d8f627a1454f4810c3564a70539532042355b2cc5f4b298ab08a78204a72ca7a9455445645952728a1722a4234bb3d428c5d986688518db25e1b246ccd2842bc30c2cd27584398cd28a2ca8d8a297e2e446c5655315b51c3d4a78cd1535157108f59446d354f43644d4a719ea582fc93aa62e42fd45081152345430cd56d2f24525)
(br 139
(k 8 20 0x3dc28a978f719c4c85595a15a1563a982584614534535371734d44d5690a7a6a3154b604296af8afaa629e8d82ec9151452d7314514546c9a8f55a57107b8ea224568a10c34d4629450598d73d45791ab0853caca6a0ea20429cb30a71661649909924c448bb3d45091f3053d0759ee4bc40c3994e47c5d9823644287a9522bc1ea1b2619024584f4c528a48ab21450938eaba8609eaacac22842a6aa8d91ee4f45d581040a7a1566c9ea214b09456243d47586c94b17e2149e8c51143d54d06b9b20b3102244d91767a8a914255451485174204a2857922284f75c4585354b425ebe8a2825a489769e98d091315711b22e22e22364b9762c62a4a71b24089391b2c615e6285dcc52a40c52fc9eab651cbb13d09108f564c336561494122968f705382452d4943a9762843ad1f09392e28a5c8bb3dd3d1252a4d1)
(k 9 16 0x15319a2b22fca28cd2ac2ac29d451253352f0538bf4d53709a8a794515eb2a5e1794d4b299a564b90c51ca5c4344f528a4bc2e4514c15941aea796524e28a36ca78938b93443055d4bc4fc978e70d129e7ba9ab986894f053d4d17e6d8a39cab28a78b31a29d8a69ce2ca97a6e2d60ef4ec7b95727e49d8952c0cf35d6516149c2fcf52cc6d8ef2a25387d2443d429c9122c51571053ac650849ca707d2a27a8cd305790e715333c3bcbb09e9128f89b89da3e514959ee28e22c5451f5943bc2e47a91a15e2e47a94559427a6b9451ea7394eb583982c272aca538ad976618245271d614e7a8c33441ae2fa979de33c3bcbf1554ac3dd1f4cd350b09752d63a8a3aaa1864283046ba8e544f528a0ef36ca58f757c49cb996f1861827297528a9783956308faaea28a99ea28eaf836435ca88baa2a5e18b3acc09eeb886d92f1ee1b63dc3dc67a9e3e839ca314f3dc8b0cf34461a9a1ae58c6c8364d71cc1cd510a3176448c09632bc618eb0a316635c579ee2f234461a4e9aa5a19e53c51c52d4f14f2763d4b588d225890b8a5ad685097114f5856509d8cf1ceba835d4719e6d8b7a96be82e266a8e60d5f12728e165285a114f2441de7a9455f449cd12a227658c61d4f28e47d7154c4ecaf8bf13b3bc35c53866a3eb189d9ce0afacab091f49d354951b)))))
(br 134
(k 0 0 0x0)
(br 108
(k 9 16 0x9ba261024f430d0347c0c324424471085204394894f51711f13d0e28ba8a1021568191745409b1d44092d038a2e116205253d454c9b89693744ce52aa5894d05752522e1c4b151457444c81455a1179045a3e9a95618640896a6e26a8b8ea22e40c9d0b31373953d22a0baa289b90f23e44c7d30408f3d4a28e25543bca78af89105d10a3147145c3943d55343d3d0e512f4b427a72a1ebc82e6a289e956488810e29a84b8af18623e2a55326640c1c41c4f545c9aa2ab8839477a5a13d1022a615e61a26969431534dd170a5a8e49c59893853a8e26e49d4516f52d174943bc8b94326649535029d7745c578cf1773bc45d3f48c45c45d2540c27e898479ca1669a899a861ea26649ce514a9e8969171664cc9aa6e1de2b6a9856c8f45c9a89ba0610259a4a87ac224a2764dc8f13d25e1ee8f93739411e59a7e1ca9684e8508b32053511f13d3d4a587aa5a15e929de28a27aa688f843d3d16b3dcb324aa987a8918f72cd3507a92513d30ca79664d53f12d13d04ca6a668b14cc4589a94b1ea27a2c54529c4d491ad60f62c497a9e0cd2049a8b1494ef46c4bc9285592f0cd2049ba6a25e43c5b95726e096a7a4c9eea98678c315628c5d8929472bc24a978811565149b92e26e33d3512325a7b9ca0c322c7b94f1654dc9f92f4ac0d74f439aa612e1ec3992f4d451c2e6a382044561c624d754c3944096226a97a4a21e2bc8da9e27a28e2969ab12459de8989b87793729e9284d497a8a53c29cf519a35d1f0d74ac14e0b292a8a1de23e6799a9189293729e4ed0f40d51)
(k 9 14 0x3ac5c48f9ea0ab5c4e511b1592a68fb2a23e30dad058a6e1868fa9a23eb286755302c4f554d7107791f3d54d13a0f754c2dd4d51427472aca26e0a12ecacaa614d2ed1b0679762fc9d2151311f0f71435c4adaa61ea978af88d1ea30c3d52f624514a687785d8bf11ea99ea1721467a9ad29a97829cf50ef2e43d447c7bb124894d4ed1b0ac91f2e523195047d3b654971462cc9126e08d2ec7ba8a15947c9592f2e4850ea19eba8ab89b89756433d4d1ee5c4e513b25623ea9867a5e4dcf544d3d097a7a05fa8a5c8a347c1761764492f3d47b84b8bb51415630259a3e75a3623e6183bc7b0b933c3bc24cbf1ee2cc509761425b86788925e32c5ecb2a3e3dc9705f91a274a30f716e958618598a343c11f196469667b85588d8b947c2ec9d2fc17e5189d33c9144d350c311f1721552e425d374bca997e4fc77848cb933c53c33d4714319e4b82e4b78ab25ca985f95f51d1f0ab0bb274a59de14f23e5d96e898778cf15322651d1f46c28eac85cd5325ebb820622ab24d4b997218940c47d9551447c9aa9e17251c458b314616525cbb04b9223b847d870bb4b4870bb2dd130224a333c598a1047946588a38ccaa65d8508a317e33c5992211a51c9794e12f29c234428972ec6249157cf543d25))))))))))
(br 115
(br 160
(br 141
(br 132
(k 7 13 0x6caaa0750d9394548a541c554518aa9769b8b21760bb5543aa0e2a2a28e52ca1835555b6a44845542b4ef1965d4752ca15523c6a58b28672a7a1552ec3955b4343bc9490709e952294bb18b33c4a59d09797619ea3a1a3886799ead94359436d510614f4a503086daca50c5953d2425292617d2e217e869ca54c9f93a27a594d9052a421caa993f09099e3350d0e53bc750d90d939448462ce533d750db51519)
(br 117
(k 8 14 0x31d3f4ac2425b9361524fd071170a94fc57cc0a423dc9e8a332c2dd6f04da569789789798a6b862923454628f72b6149454a32669b863a8619622e528519b631c618548b70d729430cdb5bc31c8b8bfa6e56ccd15b4bd3d0c71ee7b8a50db2b4518b106bade54aba1b6a986d8c51ca31d490b79334dcaf8f7485190911212a426eb79b65242dce541c8f01ae4eaca6d88522e1622ca628998ba54823c419529184292b12b1ae6d841a2e44820d43041916959ee16222e35cdb45427a8a9370894acc72bc5495d57c22c43aa2162a387292b18e3a83a84398a9e854a2a12299a56bc9ca21c548db07560c14722c755c422c9b845a5618a2c4db14326620c51952af850c45a7a3dcc76044fc638db24a18136d152640c55747d1813948a86399a4952913f0993dc5886da2a31c958c196f4f41869e94351c94a4e15f4dc2329f8e526a5c5792565545c525514bf)
(br 147
(k 8 19 0xbf0bf30c20caf0db28c26cef05f95225c5b89b8ef1ae18a4586386b9b64b89295720d3d26e524a99432fc5bb0640c2926b96f30c152a49351b6518860db4dc35d2508f50c4a4ef09b10635c2954314630d3d0c34ac5704d8a48c72565f9320c34ac8198310350c750a91b61b2319ae28635d2912b57d4718f0831861ca5245191e2fd6f25217e4ad4732c112294106528aa92e9e83e9367785cca1a7a15ea3a564bc3bd3706904593a2447514613652841a2e123152a1860d650ba48c830a940c4590e14a3d97e1464f4cb2ec35c5f84b9370e550c31ca315e4d8918b18a34dc58cef0a335c8b0bf0bf46477a060871461ecbf0ef26c3bce92ec294464a914650c50d1732ccf0a92861165f8a1a2e17e958db08f28cf7)
(k 9 19 0x2248691e28c264db2064fc146548cb0a330c8188a8c536c9f85e02388f22d5314636c818d6057a7a6da661b2778868548e650c998549461468199e15e1cd3311620c638b719e14a5d9de0224bb4d4479553bd5b09e95e1065d88199ea184dc8f0a65182aa63ab62ec56ccf15b2924845495e242a181f4b719e9b93616e1de6388308912f26caf4ac2bc116214af2ec568a51de1b22ec5298e2a456c6c91508b33d0315312931c33c8b28cbf103106252176275070bb2bd5f1471072bd431364bc50c12657a1a40c518e51161b24a49e9874ac9997e28643450d192921ca31d3d117286bf91e2324f46396f04597e4792f21a4ac08e19cbf25e2044bcc726c40c3a50d41d5b0a50672fcb78e51460a336ca48e521a47996618549031de11617e55c8f0c513c36d6f25e24236c5495e40d4715709b8db60cbf0bf51c2fd7f0a90db2fd6f0b7146978ef10c45c90840a1a3bc2429e890a1a4583199640ccf0519520ce2fcdb15e3bd3335d6309309b33c638db0429365d84d88115a2144c96e2a421a31d2517e2e2434999de13610e26c8b8cf48c9984da062b5370544bf6745c5250bf43424cc74ac10e2c8990f743426e8699e17e176439ca2a5192944641f52b10d4bc45cc59552fe2b48f0711d2464aa8e50e54948697e6183645f9522dc2a44dd352324349d0a917e40ccf0d91021b2358cf2b4d75142ec678af0830bb2de3dcaf19ea188383dc832bd4927a2a60c26388b0a50a52bcdb1864782c4aa9b621a24a17150d3d294294a90af244bb3bc2bc15e24420ca52ecef1161432bc8f15f27e23c5b8cf41c0c71b6478af50c97946b98458b795f36c24a50ca545c30ca4a7e65827a458872945889d18e32c36c8f16e0a54bc31ccf1965188b85da1a176a484791611e5188aa0657a6e0ad36c20c999520c529420d3f32c2b4459862dc22a6d95e26e4bca30a90a340ccf35d3b))))
(br 134
(k 9 16 0xc31b614318e2865798622c35d2952c8a96f2b650c5b53f32c50c4acc32ec4ac25ccb0ad9de1dc978b314320c454cd1965da760ce31c4a4af13b55c40463a9618e4ed6f09d176244c513b454db45c2a6394af13e1dd3b4ac12695a8a1162bc9496628c26a5988911e28a26e9d89d85793220d2b0af45ca536c45ccb08b96614a65a121172c45d84488315e2dc5f8994accd3dc25c27657858857a5215e8aac661831451a96658212678bf13b4bc1f46195eb1810658a76ab84553b36c959768384243bcad986a58cf0b312128e9f8bf2a430ccd0678bf33420e478948992fcc31010cf594a3929424a30668ad85299e3ea8a25a4886687d1222fd630a794a07d294cf4ec45c668418cd33c3354f08b2049b07b0e52ca2ca52820a8a3e8418e209d0e2678ea0a3274811472450907530cbb0930bb2740c24e8aa8bf405090a33341464d91222a5486d884a02528448908cd11e5283e9526798e2ec5f92b54c4787b0bb22c4bcb310919a4d88a9b62f617e26c4487b2ec2e65d95b58c9f89615216225e5489d09d484bb394334b7826d6f1328a9461462cc2cc831160aa4d99e57a460e553ca283a98625e1de66848547306a78bf060d070f650caf28a28e28ccd18c29457a9a0ef12e1dcb119a28d3b2ec4c85f89f95e246668838b303394a334b156c334909ae15e116668909aea399e1221625784893e1464084189b274448564af1664c8a90cd33c2745789907730cbf4544b417e9798645409b4bca5514294958959869d827652a5a4dcd740503)
(br 99
(k 9 17 0x13213a939d624e9784dd2736c2fc49c6684189b3ac610569451846691e2cc26cad8b324a27a564410eb5146693291856d2313661a2a15e4bc528812cc184a913a4bc9f8979392baa19d632e27e25eaea522864e8d90b325e24c748c356c5cc7b87ba8658c61aca176a3a562529d85d92f3bc2ec779129d8949d60834ec9d22a2a6808599b21de61850cdb51c4052b09d33d2712514a27a2a48a93a2dc549d62bc668b33dc575010b78a327427e75a020bf294f709d30c598c219a4ac4d85b9663ac930cd1864ec5784390615224c14a3090a204b33642245f83acbf274598a503690e2fd2f13e5d8458a3021cb34ed2708b2bc20cbb0a33342b428ca519a4d99e91a321060bb1de4848ca8656cc31d60a50b30b394aa1a32759ee28649cdb0a3aea4642fc38aca0ad5d417eb28da952624a695903e952ba94a5750108c8bb59c5994339426e2fd192b653d4505f9b23dc5c50115aaaa46848bf8578f556c56d8b12b52c25e958672ec33c7b85f97619a49a8617623ca193713d4ad3b080929296a184f4d913a9d897852d2f50c918a18e92bd5b0af2fe9584d976618498bb06b09b60c498a190617e5d84491e4e894ade15e4acf714326e52c53d2b12b51501137454db09eaae0fa22a24c8f05d2cc2ccf753c3dc54d4f5fc24c598bb1193dc24c174b353c3dc8356c54c23d231669b830d2f27a959d68b851466a3249c9d92b05fa3249c7792f60c2ed2522e16624a176668eb2fc2ecef15ead88c83a87789f1f4bb51c1de41846457ab65999e15213a7592f15e09b4bc748a317e93852a6a4ac9685f85fa4e29e2a49b16612b4bcc348d010a3a9e26ca28a792f26e041264bf099126599d625e6185683593b2bccd45503)
(br 148
(k 9 18 0xb393f1ee524515272cc23c32c7a8b348cbf9272f259c3dd4936c204a90db29e2a29793f151334eb28a58d2b0ef4cc1495953b1962f65746595312f395330f550c16d4cc5fd632a650c8136d270b31865995d1cc5b49d09f1162bc9fa560e62ec518b136c1cc929de0a92fc4c85f93a36c9e8a339454c5bcdb08b3949986d8e528c18a6d8933ac8f0aea4e08f2c45193d3ac3bcc32052312b05549c4b8a336c578bb116286959ea1ea1b6574e51f43d54508f3342664789f16654c548598ae9822a44e865902728514b3286394b2a56759ee8c8b2859859a9e2fc6795b27a2b41667b92324c5d9ea1ea9ba1228a1544283dd454ac07d1cca917d274c521204cc959664c8851127b859a4e1664fc6da4613223d493d50106749d1528aa421764ec918cb2922047585d89d95d28675828cf558c4ed3f2126d84b8bb4ac10a6182056d32a27ceb21290807d36c9998a6b88a9d60e2429092a50710912b3d44e4af09756c246438af13a13a428579092a4274892ec09915259a4635c8b12b0f52ec48d091ae3349306292528a22d2312e0811f4598c51074aca98ab92750c339764d8998bdab64fca592709d2ec4d850ce51664b84fd2311e459861ae51452ca187d49c848589ea6582c44b89e92618259a96166938ab94d2bc53c659ee20eb183dd4b4ac48c499761631872fab49ea6543954d18a18ab692550c464479370e550c28a8c94325ca4a666d8a28c50fa18615b22ccb06b25cb114535c4846b93e19d5144492530420e32c9f25e5d856c6191e4dc838d712f4ac9984799324aa995e0f74ac256a2a323029e9150f70812c42a67b9164f4f50c5494b33ad17)
(br 155
(br 71
(k 8 13 0xf70bd946166578908464f72cc8b058cb32bc998f756c3dc8a9011ec2cd3b48c3dc4653308b48c14672a121528b9960669453dc2653318a8c91524a28a22a7a88a89929a5787aa021153dd3b48c8385bc35c7aa665788b45cdb1171172bc13d1732c1acaf0b12cc6687297e36d331171732bd2305989d0b34cd1913341c4cc91a2e13345c36c4e8af48d150aea4680ade1b616653443aa64cc32a72a4616f0d68c8bf26422a2fd954841b68aa76155485093dc1953dc8b8628e52cd190c549445d1556ceb)
(br 57
(k 8 17 0x819b63645d93b49462892a7a33c41d2f0d74cc7b9010a30991b64d8579662069d8cb16f3ac5d875a661962646d9ee8a85452126640d2b0a542422c4d8ce2bc69c22d832fc3d857a860d61d65f946818cf17632c28c9986d9491de5d875a06196848af41c0b33ad512ca4cc81a560771666d9330a932c2cd430db2ec0ea5f94d13228c1664c8ee25650c873acf74644d4424424bf484518c194d19e28c9b1de1b21d4aa9451092bc9590127615e8a966146404a685da5e55c33515276176839b60bf33428caf2764cd0304bc772ec152ca97e75a4622a13636c91a7e0ce5d85d9b233c4ac5d8db13654c6795e32c9e857ade27e5bceb10716632c6d8eb4cd17)
(k 9 19 0x2ec22e5d8578bb36c4303ba667588b0871172ec7b87597e1333ad2b0af36c45cb19963188a92121222c7294615e0cf136b985ba560751dd470af212839172ec2b4a311522e41cdb10914621c3189b043b2a264eb22e1166d97e27e3ac27ca317651c2eca399e65a460674bc26c26426c7d11caf0bb10e2f83593e0eb2ec4cd271dc2bc1f49f1526b86b8809151b60d65d90e0ce5185d95e22e4d97e15717c9f8ad97e13e6b91681828c19cb349c758599ee0f548c1363645b8a31962185952333c28d3349c14321c95966146659ee11510a0c2548be7b966274658ad9361ee519333ad1903e8598be27d191de05f274519d604f98a93936334bb09197627a17699a4e3ac2ec549ee84827ca31091433acbb2ae4fc33c51a668383ac770cb21c4f93f09f4cc56c9f9168b828c8a9660fa2cc7797627c49c9b07797626ccd04d89f454999ae819021962cc3e872a125d8db0819663d8cb0204e52ec9b10929e4fc8b1091664c82a49b075a065f8ac9668082ed6f33d230bb4ac2ec7b8a50891512ec2bd3340c67a422ae40c9985d93320690a0e0599b2818af05152f15e3bc21cbf40c4855f2ec4c8cf494152758264eb0af49cb30eb4cc4ccbb1961ae1462ec4d97e29e5782bc599d64ca060872069f8af0872fcdb4545bc48d3f09793f56ceb2a650c12f26c514a78ce8a8d90b4a9e808771168193345c57)))
(br 169
(k 9 18 0x10722e759031864ac40cd70e908315a2666b87729e1ee959b606b35ca301f46b0ee758d72dc16e3b9764f826c750ad21c448818bb1b635c3a49b06b0c6428fa1762b4428c320caf10309da06838a193635ccf09f13615e6d83ad0712750c454af40c2ae819863dc49c8b9160d627c6188c9161169196e093a32a197613e0ea2bc3ba06122729465f828c61a0e1362565b84ac8b9d62ed3d0b35442cc8b9074542cc9192b3dc16283883a2a3dca7a7e2f82f9ae1324cc2324c93349c2322cc994ac3ac59a461328187b8c51b24548712b26641d171432e6136a792b2ec9f08c891a4e3dca30b32ec8385da861669d88391940ccf1270bb45c55d032461b6849073bc811672b62422cc5bca388b5ec2bc28cf756c2cd4b48c3d53b05d13b2bc77857a0e48c4eca31232b6459860990af51c7b850cf7535232764ccdb09e860a66839011430934f4ad9011211b62cd3346453c57a2a12159c4652329e7b883a7629e454999432029384f4b994f0c54948c96641c1ac27aad936314998f72bc274d745ceb23c0959435449e9d61ae4ad3327e8c8999de4248a82950309b45440d2112136c2069da4a4ac48427d3326a2429f93b24a3564cd2b3ad07059c2fceb2be33c518db4653328653c9f93b22a7b8578eb0af1031d649b560b31de4ca6610e2ae2dd672ec4645f92b0bf50cf719f2de1ee3d4b320636c5dace5f98b27e1b63ac2dcbb206a784f8af17e53d431514ac77ae22de23c29e55d192cc1d6b784d976b3859a862ce958ef20626683a9a0a795e598cd0b7a9e849451de41c8199e91859c809192cc9e98b1361ee4045793d5cc4ccef13d1ee4ac4d97b206a18759430ac2fc4048a8d91ee598cf0b326c8f0d717e33cc594b1363ad0745c73)
(br 162
(k 8 14 0x35d0353d0126619e2fd5b1271353ac4d8c30594951508197e9184cd1713325c7b92724a958e913342459c1dcbf24e1ae13340c9193f1174acbf05d8fa40cb12a44ac5f8da2ce1967b83e8b7175184b397e72a3222a4640eb48cb3a3253c979ca49c59c4654f1ae0e2aa95b1270aa8ce99a022de2e28aa4a8b84cd1912e1b24cd173bc8f09aa9e059a5e4d5012468a84f8bb0712c453c4cd6740477a2e1ee48c99a561034fc4cd171011ee45c998309329593b0ae8cf11eb986da9e16e77a462564ec4fc8b92b4cc4fcc5133206678ab8ef0bb53c6292b48ca946448c2c842859455251cc45c3bc31458858a4a8bb520aa93b2c462a5612e7a8a8a4a3884d8ad0713d51514f4242b245c2cd031de589752563324ac9d847a66b384ad4716718a9986b0b12eca891510324cdb1271174ac919ee8c87b9033a481)
(k 9 17 0x3ac3ac9f9334ad1924a13e1433944cc75872a869093f1330a550d2b4646da4e0a52a48aa0204888b15e8c89920c4bc619362b4594ada4a2328aa062420f732d3308a98650c6d8ada06928e90c313640c938bb12729e658568a79969aa0212740499a568b8395194242949a8a793b1351ca4fceb13b5652506128e908818a3a424d4c30eb2769589088f1460bb29461a5e27c484cf15e9989986d903454990aa9191529992f42435c4bc5d8af13e35835a9622a40c658c321c23c8a9b63a51741c232a18a184857b30c13d4eca908a9214ecb30b350ccb1193ac4cc33c7b99630ce549c1966d8608cd0db28c57a3232c6693b2b68c94f2865483dd1915e598618af4044050905798a1d67b8cf21228c929ca9184e49094b0c1484628bf162729494cc8a9253ac3aca3246123484c341c06ca329396636c839de2b61669981623045b05b2bcb30a915e918d729e9d89b04ecb11823385492e3941064f53b3dccb07292e1828a85887292653caf18a0d74cd01065a767b8578f748cdb0af0750c120472a6622456c32c811667b85995b0c32bd1511526c24a72848d193dcc53ad1708483949f921464eb1860eb2fc3949094d32c2a4d726a998618bb08493e3949f9969d89d9b69380bb2fc438a306132ce50e527d190c087d29a5d5194846d8c31211b6594aaa12918908849962ce51cb58a1a5e4fc264205214cc9a854a2a758c314b03ad1557d2f2864b4db14b1ca928242848cf2ec9a8a30e52bd2341c1d64d823ceb35c8384cd2f0d73a42969e93615e8090736c56c41d2327620ea78c52ec36c4983990908f3ac6b89b2a46087596219e568b39761624947493e0a523cc332d172756f))))))))
(br 148
(br 128
(br 122
(k 8 12 0x54c7586da9e13f5e5271861869589194e1761d659853a5630c4f8758c331d1f1492a639ada5f424e59d4923cac92b127515330a91b68380b24686d1272464c8ad04ba7e5496627c1d68f92715a6385789909948c5d897836a4627a839526da1216925c17c5796626c25c8b0a113621cbb18129a132b6846ad2548b993d48ca195e1664b895986152658a795309f50c919632665d8e61421b648c958c31165783888d1425d84b84b91a196b98852a4570919332bc6585695247825e4389f1269586d8ad50c4acbb0af23e23cc331d17)
(k 9 18 0x29e1333ac5505526c1b612b22c73061a3e638ae8c313286814e3044d94211e519b622c20c4789b31c46a123a84d84f90a15e214c70b14342bc428b114e424db1272a47d07d565650959ee30c2b50909f8a93ac638d70c730c30c30c8b4ad1f02651f25e759332141962cc52c9b2561b62cc4acc730c52c6d8549666b88a87850d3f1962ec1193ad5d2cc35d3309b31c31cc349c1360fa6d8a19ae15a9992b1710ad1b43e8710f20da58856932234274cb30c4545c14ec391910f1ee49d5d12753c29e758d70c730d1f10f24e99827d4f13a2b44da1228615a618618d736c998588bda5e95a2e2aa8a22e12747c792e62c44e8a32b287887a7a2b2838a295a13a5f98614f43c8b832d4f33a6a4ca9071f432d811466b861845a8a2423e9333ac25c28c28ceb2242cc6b91a2b422c9d0eb31c12e7584b9ae27463859a4e24e578fa3a8638a909718e3ac399175141864e87109713a3ac5387593e46ab228a274514a935c25c27d2b29e29e4acaf0eb0c34ac5793a13e2c5070d71213aca91f4450c394929c5752711716347c27695a1e3025692708d56443d0730c2b2578cb1b6a788791f10f4ad450731121b6a7861a0e6b8a18b30c347c2e2908fa758aa9a836c36c1b649a1e4cca935c2752716613a26cbb02c8458fa2563690d2745998616227c30c8b2662e65489d966578484aea5647c53c2c44383d97e459330bf264a91592424bc8f9661231f430d0713222cdb3acc5))
(br 144
(k 8 14 0x3ac8d933099ada58d1705c8fa45d5927627a19eae89f8bf30c7789b93d06da9e7489b9968b88b92645946146758b319d54d5d0cb30ca7a3e0c32a6ac91b15328675836d5353c46ca71594cd074d41b630c9d1232565786d8c361c29a61b2a17630d5d0971762bc14c6ba6617253813a409d62c64bcbb15e61a0e0c30c335c2a55d60475a3e152958aeb0a50ca48c2a9a3e8409728d83ad8709353c3ad3d29a1b63ac659ae2ce22c2ec3d5642bc5d8b69d69782848f1763a41f4cb5c51731429c49d4921a1533ac6ba0e14eae8b98ceaba5242bc4ea1a13b4344fd071534ac42ada6182cca705395e91893996152758668c2a7836d370cb35c4cd0729e13a2bceb45d152120af186ce87d25e0a64bcb90af1725397114946c2fa9393b14f48c9589da36c3933097a6e186a191f0eb4f51708699d25e4e85d0ea1f45348d424e5)
(br 96
(k 9 19 0x49cdb2e231c15eb38208a488a204db11b31c7d08392b36c41d2312b46c8f99a2e28482b4c313a1862b48d04648130c509491f427445c9335c32c6194e0e22850907d26630d2711710f53ca729cc309f3ac6ba5619aa18a7a4e1665e4a188f48c1d635c61a5629c47a3629e2fd09095a2e166082d4a1249c1c4d712f1d6a482ec7112b524c30a71866686b8eb19a30d7947c30c539d20ba1b43e86185d8faa9824ca933427c4987d1321ee4e9d61b2275274644508791f35c35ca71d629246cc30a4a561c5171714242a4388814645c4ca97d15435514266a28a298657429d79053a3e2fd9512b1523bc8f99a2e29e829c5c46ba9e256619791f453c8f92b5142f27792b3345a53d43c53c3351f27aac85484f8a94cc36cca9771020b136d5930c27c6194e838a78b8a8a5a4938b894565430c938eb5646682bd590c32b2668eb0c319a1435c57f2b2a292752432a66a7a8ba6a08d2a62924e95b2860812ba8ca6652c2741f52b06b2349e8ad514c317111b1f42d23e95d30c2bd590acaae4cc9f8af46446d4523e9d8b4846ab2a78a28658db1023e84ac7d29c10232c6d8fa3a9ae1421323e85d88b1024e836d0722e2cd59050a2ea29d607d36c4581f4971465d89f08908a3c827c891462b4810c31462644f87929ccd03116613a2284e98e27c4f4669020e2284db42525065856819c75464b314511a95823cdb41cc314912536c6585998646c958a922e0a71744686da3649d4535c0939321142aa92b695e08d53c93846986ac89285688912523cdb1522645385da2e22e6199a8a88b85489f1321651f4af49c46415e8ca4e24e87ab2176a28598bb24e9d83e8388b1514bc83e88256412e3ea324f4c311908f2322354506b11e235590bb1662a47d0a31521f51b3ace5)
(br 88
(br 192
(k 9 19 0x36c3e8146224a70d69a8750fa6688d9720db29c8a9ea0fa758ab93d2a652cac85791f3ac23ccd45c1de9193907aa4683891891a2ea18b2a3e11558ca5a1a6184591b3ad2b2ce50c8693d0c35b44f475ab20ef43495936186186a190d0714acaf0db25622e47ceb0aa1d63ea9e0ad4d48a99a14345c5396d11b4f41968ba564542a51f3d5710db246578a743c668f522a47c7591b17f23645446cf521a27aa189590d47c4356d30c3ac1027a8eb07526c0ecaf07d1cc710973a42866182bd433d48f8ce0ea2a63e8cd13d3d48f45c26c5c87a94e1ca0fa9a89a9164554f1530e54e4a186d8eb15e9a8459968b8968438958bf22c47c814d41b4c51432567291513b2b286986ce8a196d4cc1ea29e45a4610f22c6315d11636c23c6124c26c5d8218db50c318eb05ca564f46286724d1711b0db48ca708f90724c778bf0a12bc334a70bb26c23e4591e21a41c9730c50c30c5489f47c26d0d12321ea7861a0e51b0e1e818695a2a19a14e48caf17219a3e8839868685d8f51d68f88aa662f211630ce51790f54f4db0a72be9589d9de8d8a60b29ca9e8ef25616d30c5c8ab92b1575b4b39ea2560cb46c8d0ba55d3d45c46c9e9d61b62a62fd2b3dc3bd3b1434cc32c8d87296f30c30c8b9d68f85b450c47aa62daaba2e4cd230959ca4f426c9e8b92ec5489e8f73350f0b910f2962a67585d8eb48c174db09d2de65a2ea784ac8da2e30d155143bc3bc628f50712a51b16614e43c61861a3e53ce51331868384e822c4e902c2896ae21863ac6d06d08b2bcc505518aae8388389d65481c45c9760ce618a195e15e759ca8b88ba2a2761766687d1722e641c9591530c30cc54355b)
(br 184
(k 8 18 0x5d84344cd1505b8fa879172ed4f0751351f4db07d46caf02049b2dc478569b61b6518458a79b63a89e94f2561b656a6a6682049b0faa2891824a3a87d36c778929ca2a51b15153c2cc5da3e09f495150710a10611c4548ae07113e5d8db1522cc731022b450c36d232364785491b32d173d41c4e54f48b8e9123286ac9150515432468b81c54543c3951b49428c8d89747c50ccd05124a9588aada18a8c8b788fa9643c95a1a10f17e868b6857a1a9588d8e54f4314435654656313d08b27ab990d087aca3151915b1668a88c895a1a8f89ea369d81cd4316f48c5d94b1172967793b0811469785d94b4ac2ec668729462bc2bc479168d859a2a0973945da3e7a9862ba27a17e6194346c46461a4627e1162a51b47c594ab92b53c18a8ca6625630d1508f13532c27aa5a3e26c2364b89f15e3152b12b0fa53c4791f166152658a13d44f51945ceb)
(k 9 18 0xce83d5992ba8c90f0db10f057a5647cf561423657a6a17632a9a9192366695d0b32e4a2a4a39446c39907092976394464b32e4274eb11933414c8c95e0409ea1d5195b53301d4cd0cd4d44094508126a7a8579366d8cb0f5146598e529c236a18628f541c565251de21e1062042049336c3bd994ac4948aaba19d36c9291f0db59cad8814d416946d2b2b61de8c9161b2454b31ca61862811275b2a2a836a9e11b3ac43d591f446c6297212b21ab299a081544ac9691ca2a4f5179095a36929851791de25692a0e26e4ac4acb192753ca184b8cd52d0d0af11528647cf71d617750d1b08a9ee47c47d1b52d9d14c19d60d4f2fe50c9285c94e16950c65a560bf394778a19ea4ac574bca4a8d80e2618cd674494b9059972c289291f5e50f03bd1b2ece9038a563a492a2aa28878af1172cc48c65a1a17677849d1f15e3bcc30c323c65a2e2a45988b9de23e4950f0a91de838618ac9834ed0d13c4ec5f4c316e32c46cbf087ad25f4cd0971363ad4b10f2cc86a562b2236668839ea4ec28c578cd6a446c890af1465c94e0da0da1f45149b2ec5189d3a446c9f89d0cd4345647a9528aab619d29ea296522a2ba9285792519d2e4e52f20eb3147292b22a2f2389521592bc594be9862765c89da562ca494cd43422e728cd1665e4578454db28c549ea978668c528a1f423c3e8896144e825cbea8a5743a84ea2a5646d1952fa5742e89d29a0fa629152a44550d465b1)))
(br 168
(k 9 16 0xcd2ec41cc33bc186778b218629c730eb1ac8b0eb3348b1ee2c810a399764f8978ea9583584693e3bd3506694e22c3a4c31463693522a3ac4ec61a462a8b914f49443c7ba8a1ee8f87b9ea5984acc314546c514d715e3ac4d4cd14f49429c334c341c20e929ea6d83d4a28da11a164b286d575090959192bc6b8eb1ea1b626aac86d89f3d42b5450db1ae1127a8eb22c26a599723952516d24a35c494b90b30e53ad452643d46b8299192cc2b2578d7172778eb0930f54948c9b61721b2a2932395330a11192bc518ad17210f364b30933bc464e530c2cc08d4952323e728509de0f71b4b90b32b42ecdb4247109b1863ac43c1728c9ee172464a30f5424464eb0971ee48d152cc5149d14b12e2e430c8510927422cbf09d04ea3e849760852e4f739416e758a71862eccd08c9864244b8f50ad1426685d88b18628a919361767285d9667783ac524cd46c30d150c304995a8d9ea19a3d5250d743c4ac7494f11b52446c5d942a28668a31120c328c851660a3334991768c82852518541d0936c610eb1324549aab21ca2a94553c574cd1ea0cd28a3d48b1841d6a284589a95eac84f8ad334514759661d626c4f9ea92857857872932ac84f99a13aa282a945089334d70930b323cf54cc494518e51763bc264b32e40da1649d09d2b4126568a493a2ecdb12528c24c6c966132274e507293a5c98613a09d2e4e51ea1d5091441163dd2b1d6186424bb12528c32c758ad1862e53f1251469192f2860a68f8b94244492b1ea0bb564564c31ea2b23dcb9464e505c8c31269792b24621ca589b14b46cef1090a2a127b87ba4617630d2b12b2964bc4acf712528d0f02649710e758d90852ec5184c8ba8c9662563ac618424bb3bc24a778c346c8a99a09b28c28ca12563d48c88788a8f53dcb30a731413e7a9452b441c2b515334274424a10a13ac6691908b224bb36c81)
(br 184
(br 64
(k 8 17 0x2924d8524ad36c24a5d855284454a916e2365199a086ac65989b14e2dd2b2322a874895ac65b47d27a13a1368a919119394464c503c8bb14629a6aac85985989e942638a71ca22e1cc5b8a127429c7791f1363a4bb51422a1695a0932b4508569de6698610f454274274136548f23a4450ad1528a84e9b20da62a8a1b23a45505526a5187487493a4647d11b152669ae2563dc4ac1e4b31528b8a99255244bc47a3650c18a2845da2e3353d0a9176166196a5a5628d1f0598729523155909d1f4518aca7a155193ac45427e8db2a48c565190f71461522ce7ba362928ab0e1664ac518db246a788a851a36928928539868f825c509ee39423cc701b4f71b6498a491a1b65386d8fa5485495a1ee27c6799a8b9ea24a0751252344ea9e2b459136136728186468b228a568a93d408a5989291a1ea548ad1c509)
(k 9 18 0xc30a34543d54b1d20af454cd0cd4fc9ea464bc7785752b3dc18ab1a3e2569987a85792514e116ae9334ac4f45789b0c347c26c214c34ac7a83aa4a6384ad4527a23c7a8958f529c30ccb13528a3d54305da8a929b60bb1cc2a49b24677a3606da562da9e83e86758cc31360479b622a494b313b28caf53c21c95a8a1b62bc4d4a31152a436cc535c4ac3645d95e1465389a95266a1e0cd36c5985da8a32c3349b16315a4f41969589b15aa298613a26a5488d95e334d70cd04f8bb21457a562643388f0f747c49442a7a758498428c713e23cf706710a1f4a90f72bc4f4a706693d214bb3d51704552512b0e51ee6da2e4cc4bc7d24a2145097628e50caba460fa2a85990d11e62a9e2868d95e0e925e4f4a11461de4d85d8af1452847283a8e51f49312b0c7514990868fa13b1f4753643945098a1421f48515a61824cb32361d4126a286d98a548618b33644d4a30ad1462a9ae0db1254aca78a945426a30aa28ab9b625ea5a5604123462a7a05da56468a124a2a49b45c25c5089f14622e54a3e1321f43a885464eb0a115a14208d2ec9f0a12bc1143e95213e2a42bd57145284850db1ee27c5f8cf26433cad45c1522b467a2e11a5d92f24647c51a9e13e22ea7a2a14211b36c48c31d1b11b3bc8d13d4ac8f97626456a4a7a8132598a347c1765151f1367285d86d86191a72a1a08d2bc518bb0fa7a8518b692619ea28b29ca5482fc0c42cc611365d879235250c30c746cad42471))
(br 80
(k 9 18 0x27252c8f89e9670cd2ec454e92961ea7ba5628c20ea790909b3d4db0cd18521422c4ac5da7252cf514f455230958b343c8a8879862868f82a4a341c84a7623e2968b9490f7454eb13d0eb27a3a8335171868a8ae875a2aca94d10d07d1d5650b90ef30c5947d21430e9d8ce98630ea7a6a1b68485358514f5949e84ad6520448c9991f11f46c53a6a7a87a26a0eb31c9911b22c3d4a70c723636cc3041d535950911518a4ec84a1a0af4aca1a6613b4d41d445a56256428c50ae98e30c5384792b36d1b0668f74ad150a31b6838c287aaca84826c751863148aa1ac381ee95a2a1155752310d18a4d50f09595e54d0714946c84b3a2982bcf51d61ea8484289e9ea3146b0751520c52e4850aa1527a90e0f531c4ed0d292214a31653a422c2a4f53342cc2cc6386399a578eb1ea8aab608f15e4cc22ceb1333d5170c523e116958af0539ea6d86d9de8d82a453a2e594ae855424314548a30a34d46683a9b619a28c5543c14659a2a6b8458551ee4cc5386198a2ae3d4ad87aa861ee339490f70c53ad4f14318a4d8ab93a17d14f13ea19ee27465a568b814e4fa568a86394928618e2a52b0c715218e61a3e28626a8f8db5e426cbc9de21e0ba9e9492861ae4795f45c43c2ecef4cd1b5142648b8548fa43c9785d0aea5e428429b63345b4c28a496d2e4f74ac2747b95a0599727b8bb4f54521a2561171b4410eb0bb36c5515d4bc1029793d2e4c505d9de12e6d8ea4241766d8cd2fa4f418e3bc6da12514424cd57451484b0a28a364668b952411a9d84ecc313aa589dafa1b69c94919a86a4a15e2ba5b4e90c3146146578aa1d615e959ee35c5754b15d4bc5b4b499a10f0eb3dc5489f4ad454542125992b04694d11646d5314e548604b4a7a2a4a297d29a8b8334a93bc2724dcaf9ee5b4ad94d61421245c4dcb68ea369b62be4acb197d2b64f45484253d5b4813d5a1)
(k 9 16 0x748f71232765197236c22c5d8fa1ea28c870f526c1368d90f0a336cd70531460fa5989183a9ee0fa7285c93d46ceb0479d64d847c95a8a2149a99a2366b87582a5191f46b86b92b26e1d68f9353348b0d728a2c65c8e51ee53aba12b1d652c66a3e3bc4645d8eb1b69188c8a29654ac9d9ee13a58c75a0e0cd3ac5d85da468a82cd230f74ac6d87b99a35c65a1ea784ac3d47d1de8c92317241c3dd0f19a35c36c4642a54923c77a3699850cf73dc8b3ac1acc70c71f43d4872cc2cc9b1ae2742cc7b8d7075a923e86d93d1ee388524a71193dc389ea5484d99a13a0fa4f8a70cd26cbb0c70c73ac66863a3609b2144f8a719a19cbb2e5171170e94646a48ca3641c86875863a362326586da764cc919150db41c8691e08731c8d89711921a31ca30e522e59486a961467485699a8f831c29ce54f44f54b15a1ca518569b615a66a1e1762964649d10f1d26393319a7798614e2740e22e4931ee29cbe86daca7a85505953d6a47a89b0e20ba548b939509))))))))
(br 139
(br 184
(br 99
(k 8 16 0x8f88fa3295957061a3e554a4b0624ab785d94956c5341c52b17e53cf74e49288fa425244d492ab63a8b783aab647ccf061861ada8f8a4a5626c17e8f9763a423ccf2742ec48ca59422fc598a7a860eb47d4907285d942142a2a72204acada0b32945689d24a0e242a3219a30ce90690bb21423c5094a30466a421d60e2a29491023a460a569e83dca796615a2cc15aa49423052b13d29611e7bab629229e524eb1ea8f860840966ac82bd4f19a30ce909c99a3d4bf08f16647c5f8c1485150c309c9869589599a0c31c55915a2fc1c5092326c8ab8429ea4f49181ea9ea56425532961ea48d4307aa56214bb095895a5e7a895a8a25ea788f12b2fc4252336c4d50305157f4ac4ad1f04d86b2cc5784d94a2b45ed4b0a12ed4330d01)
(br 134
(k 7 13 0xbf10f1ee20257a5618645866a4626c314578244af454db0404af1ee9592f2bc9595e9d89c99a19a8c9092ec12e8089595e1667b87ba866d82b62ec26d6f1dd2f21e2bcc31c44ad1b07b85da321dd3b0af162464618e948c136809b646c6704e4f750c4bc618b352c53d3b0a6a02465230bf46c8f0bb09703994a4e85897623248839a569d85297e1434243dd2b276a288493610143c4b8bf23661830d4b35ccb)
(br 141
(k 7 15 0x29d3d22a33c304bb13b11514e2fc29c7a8bf3049b14e2bc5f8934f429c4ccef2862fc4d976a482fd4933c7308a8408a29829e8bb14533d4932c91824c538cb4f45d92513d33c5fa4212b1760a9244cb524524bf2863a4f712b22a1454553d36450d09)
(br 78
(k 8 16 0xa5a02202999214d45d44bc50d21122ac94d15b4ad190a7a6a4ac909594544bc8a9591d2485250618eb4ccd72860ee9993330c87a5626d010cf4b4404f71011d68f880ab205da0299880986186a19234f44ac81875a7a9286193d3654504ccbb1d60bb2968fa0250ca7a8a28aa692112f2428ca121d60c32143048c9092ed431321334ac608bf09b50d570c3206568578528af10126c8497613611c3998629e81a5e12e3ac3ac9b2463dc8f54c4cc8489e839a7647cc313d52c2ec930bb48c4d812e52a762121d29e8ad0fa245331095141d2879ae21e4d84b9866589d8a4a6648c4ec919d25544f54f12319653c2953b2661866ba022424241cd493bcdb04799635c1264f83b97646461a3e26c294a28a4a2a4653d3ad6f)
(k 9 15 0x1231d64ac5247bae63a4bf877ace8c89b08a9d630c5d8a4a02958bf55c2ae3dcb317660855cbb05fa467b89ea5630c81a860ef2ec4d8a920625635ceb0bb0bb1ee7589e9154ac59c8ca66598a487aa7a4942fc95a2a60a5e2724943dc1ee95a928a84552b3640e20451c4f724a9c96229219a2925d897152468c108d3641ee3894a9e86d854a561ae9988b18620627a619b21ee25e9e97627a6081769594a32c618659ae1ae60a6a808aa94f4254503155927a8c8599430cd2ec3ac608ad55d490a1986748ab9434842567590315a09b11c3998635c0d930c6b8eb1cca789e9ee3d4b34bc15222a568bb1320f7454454db1d62ecc105488a6589eb4211a6c8c5525450e51ea1d4aaa12408495230e90af0ad4e4c30878af2cd234ec4d80f254a1e25c4247a8973043d4f732c276878618e61ee9189092e29e48caf14f58c32e2b2b3a7a15aa489e9674653336c4e48c92510956c2c48a9190b356c20cf74ec5253318329622aa4933272272918a4ab21ca8ca7a75830cd9059a5e0cb2869e8ad17e99a0229650c1c53330a9c89e95948c1429c8d72aa53ceb04520245422a9991a50c62a924954504993635c4ec5289e87ba32494eb0b39d6a585893627a4596610952c5f95b0b324c56c9b08b33d23016277a765794b0af43c4ec9711f22c2c4eb09726cc354c8f)))))
(br 172
(br 128
(k 8 15 0x9a9b21ea6090310312f17e1b69b94303ba666589a89ea864dcb313639a8a0b314a30c4bca197626c7354c14e454c10369827a88b136294428d923c11e1ccb314f099ae69b94336c8195e14a418290e61f4cb12614a0a529cbb42448c9b10919626c8b15e2ae6189e89d9452c430ca712f2ec5f89189a94e50caf26e6d84291528a4dc9aa064e8a182754b36c424578c329e9d8578ad94a9185d8af16630c5fa6a86826d031032ec294bf0c32cc49d4b0a1a4e2866185297616642a4629e4dc9e94336cc7)
(k 9 17 0x9e8629522e43141c462952279570a93642e44c89b2242ec9d0f71492cc4ea2a1867485d89d1364241ccb929c274275852aa4344353926a1761554908fa4620e99838a6a8a85151f2662e49695514d5244cd150a4a76868295852aa9c98a0c34342bd853649102ea1a86a8ad488f2866c93d13928a54c8f2a422a9ca1a28a368811c42948913b1d69b8668e5176494529720db1964e8b9186186579d22da11ea290d13a08a408408eb315190729721cc3145cada1732a47291e1ee8688fa4a13a1141a43985148f1ea3890d13a5484e8da8c836caf3a41c486823caf3a5156c44e45545bc33a6a56c9e972274c588a8748eb2ae9eaa619627a7589ca662ec81a6e1163dc72a8a18622a6d9231968683347107130cd9604b108f0a288f11a8aa922c42445393a4244d41141dcc314e8a89d3a4494196364c305da4e1026193a2765984e8aaa2a6d84e9d6b78224f51b211a9e85f93a292aaaa60b34f4204bb0eb2c42bcd913a9b83ac8491a1666c87d13a63b821ca07d134368893d48a85347d1546549d0b12925146c86ca4a2747484ea2a2285894511228a6c85da7a0b32044f5454545d684c10b30eb2ec4ecc32a650c4ec6199610a48c5bc8499640ccf01865393a54d5508f13a8f94329214a17672a320852ec598cb0af3ad3705d90a2cc274eb2e45bc54c890479d69b85297258840854d1923c23cb908f4dcc54cc5bc2a64787593a8c8758b331c5c9ee13b5bca9899ada27225ea593f5545bc54d0753c4cc92a921868f8b991f11f53cc745521))
(br 154
(k 8 14 0xb11c4f76041768f8f71814550d057a6647cb906731c6da664f48f8f709d2242ae9e8c11812446711b08f9864e89e91213a4cc7b9826582ea6149132c604671812843dc338a595f2ce5d4c16c515040a2a274275452b54901eea29494e4b493d604d908aad214ea49d20b31962bcd70cb49c19ca29862de0db35d4507330c9b98228a32cf50c71863d49b8af2b417e618cb06593a15e868c34ec31cf50598b32eccb3dc6c8a914f19c6189598e29e4ac5f93aa286d8cb35d8140446c6386646b8eb26eca83a99a27ab498229a163554a194d29ecc9691d64e82746926e35c6189991f29e2744dd153ac939962e521)
(br 166
(k 9 20 0x5d89d15203a87ba1a47c6347a952cc88c90d12f1855144788b39414a389529cb62588e90b495d70454a1207b8cd5d47518d3d549097ac69c9452b62728f9424b447d0d1ee2726c8548e521a27248b12095a728f8cf139365690a13a45b4b49331894f44e9571821769c83097214248a122ba2ba8f857a1a4b49e8a90e56246c962162434b69852928cb4211b21a36c911490d92663954b10d3dc514db4e45243149d1523946ca7a1b22729ead22660c34f4308db2ec14a9e9b255c4ea1214a13a629d20f72664f454a7240cad89e9b258b0218616b18eb69733aca994314b32c5bc276b797646c8199e12748ca993b08f18e274c31233ac23c7592310a2ec690bb13a2de2957518a8c85cceb35c19ec38679ae55d1b08d94a5b42950932c2120ee5d8b31d4c14f4304a4830d3d35c4f4b30d732c30432c7493a1d65ca3e17646cbea860852ec4988f23630c35ccb15340d074cc0af36c8f23e18e1195b4eb1d22e455c851825991b16f236659ee90807a90a294a90a92746bb021ae3d5490a95a53d15513b52450c2943dd5b4ec9b8a18c35146bb021b612f5152b0b1a5661ad28685d54926e2924dd5d28a8c84e87509d2142ec55c7493a5288485da9e6384284b94a30c8f09d15335cc548501)
(br 196
(k 9 18 0x1252aa172868d922a11f5a46ca5a4f4a286c5454645545150d1394949e85550d0a59b25f52527aa489c8ea2b625e49c7523e43454c6b97d574395394243944e4a2a3e56c9e8d92c4a103e96213a13a1024889399a8a9550f723622a9392f3d40ba0ba95a2a3654552447d2d07a9a130aa49750cd15d3d4752aa39452450a8a3a53d04087a8ccaaa29c754f4155454244b43d4669454f46cad26085749108a8e94ac4551f0ef11547c8c8748f72ea959020f53dc5551f4b423eaa942a496912d4241763dd0d2065f4a9886a8a14231c5c9ca2928aa722760ea7291b0ba2e42a4f54248a88511a408d91153a427419a3a8549ea2e4a2902a48b108d0ea2c5394f5810a498e57431d4b0678bb2ba929750cb23e72ade08917629c5d08f5b45b41d6588af14e275750af35c29c66909304750c308d335250bb2153d13903acb35d442a7a2a6ae89da3e524f706089d98e35d3d0c747c928468c70c7225491075f431cae83348f5248116d29247c83aa619629635c5bd3b2469e953275154844ac48c4789ea4e4bc16630c4ea2a3d53b5bcaa84ad492421863d4848d74f41ea6191ea98ae9492aa2928a909059856a92959ea63836d4943501)
(k 8 17 0x628750aaa6652c4cd2f18a12f2fe2bd2b3dc28a3dd2b26e8aa7215b52525092ab6b48a49d242446cad836c1b6488eb3dd33040a6613a5255b4ac5155d4647485253328a1ee6287b99e364728224af1ee21a628e55bd390334a10bb0cb2850d4e49995d28a8a89ca12c08514634f512f495490245a15247b9b23a421c6cad2232849153042ecae83ad531372d2a58b1a7249c9f93b195495150cb524a189b8b69374e4af1061dc304a710735c598839de13e6585790723c5c94355424e13ab6aaaa48ae9494653309ca32524f748450c52c41d435b4ae9372762944dc55521256c0899a1243428a275810a914a2759946427618e958a924ea2ad21ee08b35c438c315e6282a4a298a9387b8c55b415e605751d41122a56d181435550751322b4f552501))))))
(br 145
(br 184
(br 99
(k 8 14 0x1028c8a7a421552ba758a514f4d4aca022b24842751923e13a7582a87526a56452a0245822a758cd23e9c89e919564564564af3642323894a19a7480ee9694f2ba5648a9d61b69ea024c89e90d11526a13d47c714e447c5d9d21262751904989d11e8a8bb4844f4a692d14716656c52d1f294ac8ac90f50c4f55522a21e2ce4191f2b29aa026182de8face202ad94304ca9a274264a7a9a564a18cd29471276868294a1a02275210e5075295390c11651b23894f514535632ae5d4a193b27e574a50a54e428e3ea42205194242bc514ac8a50c2204bb0ea2742948a89d464594234bb0bb2048f89d42525)
(br 141
(k 7 13 0x6da7a2eceb4cc3ac8b14e2c63bccd0b394e3bd3b4f52121a49459c9d95b133276778cb28627a4d8478bf15b4bc9f94330c2ce5f89b19675a320db152a39ea19619a494ef2aa1b6a1a8a29a1ca9294514354c4ec8b27e2a443429d1913a6d82ed4348509)
(k 9 18 0x43c14e2951918aa882651926630d4d2aa4b44f53906694e4cc19cc32aa8a8998b3851a9e5789b0a33342bc3e9d613d404c34844042952106d9d62bd1924a8488c84886112675921186424e510f11936c619de26a4643aca907d23250c4eca7185232848c348427a4951939409b53c53a025e4aa9430a7aaa849151d26d8ef27443c56ca589b28c33ca91190ad11626d091012727a8c308798628c84a96598908c51263dc8a9d6186778b790f054a32a389e9332868087a8574b7a12a188b3dc30cc5167454db03d55929e1469e84793f25675a3227a25675aa23341ca8c8f524a84822d19212908909422b222a669d2408849031b610a28cbb12110236c47d2b12f40c7798613d24a454bf099a4247892a560a32fc4d88f40424a4da127593a2cd012863a49594d1155444052d24a2ce2ba4952b0c350d390933bc62c4d8c314f59c8a880a5650d2109ca4a4050310327e1de50ca799a1ee4fc9c9ea17e2eceb0cd1d69989993f17661a3213650c11633c5da3255454499a4a59a1239aa62a64d47492b09e94a26c5e46687b9769ca1e53c136398cd13aa8840a3e3641769287ba861ca8f82ec612046c88f93a84853c4e9d24e5035142944ecb784848a95e294a59355654f0712422569d98618650d4509d97628c47c5d94530ce905392b29428c28d730af4ac47c9597616e4e8b393528e5f986147185295212ba08f2bc4ec8b5342953553c1dc9592d2864da020993a458d2115e66840cc30c32bc24257a9e22a6684bd4d286aea3209d43c43cd914728609e52c92a5e11e53d3b15d2964b50f28c29ccd15709296636d6f19a5781dc9694628e6d8aea3225a4d8cd10128e908468912fcbb4250d)))
(br 166
(k 9 24 0x1353024e4a892115340ca282cc6d91e3ac4053714f5145c91b14c21a2a4b1182364bc981047db12a51909d18e15e9089aa6e54c40d0d4041627b86d9d6548549763351916f46c638b91222843d4c13020f717251c8da329082368c8c16c4c0a8a1013d53509094a86aba2b21d296881a7220290a663e84d50112b18e4dd3909f858ab647db10f54044295146459c95a4220628e8c84351923e1b6bc9596c4c08d91213a44dc4dc8f0a326c4e95318e2ba54c9b9d63d50153c4649b91f05d93640c46454ccf2cc908e613a8787a89fa6e8088098e13b2025292743413677a36b59160ae8eb4655105744e8b28ca026642944ad8118a564609525144046047a8c52a460a5a2a2142598a90c72e5391390b9544e510143499060885464304564bc92b172a88aca8a2327aaba2b21722ec3aaa22a26c89d4d420e43c8fa6a23d010bc95d40436423e9d8af404a2b020ea315194344349c9ca1261192743950d51c29424caf1474bd011471472bc428b6a7a62827eb692646d51101057a02a1880a1a1dc36d075bc10d20caf2ec41c9ea66909860ad94ac296d15d4644e816528c728db434a10bb5e4c29196842b68691f0b95458114707513a869552863dca88274a894a8ca4226e7a8598a112f484484544c49794bc869370a78979368695356c274614590692a519294434ad83b8c71b63aaca0ea2ecad81d55b43454aaa08f2a6549ea8086d8e510d1ea14272b42a28295511a1394549222422423a87aaba0fa5494530509)
(br 154
(k 8 15 0x605552f256c2869095d2f275856847cbf3ac598a71422443aca55442869099a1731755e50149c7a8c487aaba604405212723b9012562fc658ef0cb46c8791f22c23626e9099a1d2a285d8af1465c85ca72404304f529c5449c8669b29283a5511ee2a24853d22a18e8f8a29275e4514545593643ac30d592a2c082fc39aa611f30cac92731c27c5ac8b4dc53a02ca90e17246c36241cb11124549e8c08b3181224d90b9545590af15914f2bc564c3434302868aca6e4e85389d5450102ed4f2de2bd371de202a1a4228a266c088fade9ca761164e44e44e4916044dc8d89d0b35145c8af54450c544e9196908528af057a1a9d8f5404cf)
(br 178
(k 9 16 0xa8a6e4f5191514943049eaf22323044655122a3029e854481495591511ca4fd090c70a74f429d3709e95247a028a8c128a3dc6293d1453a4494d92122842568c829d1936c2950925a454a28a193725647c969caa884fc730bc94a4649e98e26e2ba618638a93ac8f12d43501264051a02868c12564fd2d2a22f292887a7a137286286618b7a12a890d27a8c8ea0815649ea322b28a92d1d223286b0233261426e819525749f8e513d31d3912d27284836d0923231c464e520660824a4e4629721728c91b28a8189b8b794526e8c9ca2de33446d0926e514db54427ab3863aba4dc4b49ea7e24e8183652d4350160c56c0c32aa80a1a5758127a1867494512528a8c8ae89b8e527e31c4949d3044dcaeb0227ea28aea021b22b6929452120816051920286ab213f5bc4ac7314531d3911f27e5149590313f46c9b95d5453b0e50e514f22c81aa231c868728c721a40c8112508c925434434d9152ac8929074e4a893f1ca588544579ca2a4928c721a84828e869530a54249f9034b48a95d2b218e8c951404cf)
(br 172
(br 103
(k 7 12 0x15114e5c93b0f5204711024348b10926c4dca9945172489661164cc84839509544bb0848a5544869961455442e4515514644090d40c2d69b94f0af0cb2946294e09d2950928690832cc524a136116578a719a19a928ba23221a928fa3d422c7288c95243411245a421c46047d2944345753924a4848d2c431c454af08b43423cf50a542501)
(k 9 18 0x3d49ca7e36c8185529c9088b1ca4248a9250549224846090113711e44829d1518a364449022e88785894e1f4848a8a4227a485012942aa80890a125145153d1211ea538ad91f29e4851524a4689290322a2862dec093f0814dc5445c9222a2a2a32081544a2915364204a2a1219949429d151ca2327a98208d5748aa02137544809431514fc8aa42ca8608609ca574388c08d914e40860b6218936c464e52060e5274c30449ca6c872902185294729de19a4e4848b92324555d54440c6389ba3230a1ea6da7a27a4655d4041033a44cc9f93d464931192242a4a713a3140e2a89453645448a8d91ca6086d8b327e0b28a919405952648684044291e13d2a42248f14529d950a91126384847d0454944948b10929c9d12709d424224809ea9b82c537176122204a71375bc4487791e112638ba2665149290914e2aa4054f2bc848f51034e49e9454dc22c5393a145424c72341029b840c4799a204848eb5441b69b93a0c536c544e55144dca28e53044dd0108a90a5144f4a5182394c72642728192513210a908908911628c8294a2a323946153927a1ca2cd25242a89722ce4f41169e94323e3bcc70c710113d5bd5d1de4948f08098ec58538e524a232ae9211de5c84f49fade23245490872a12639021670db1969fa32484778808ef40c2e4a709b1962ed09040a4a6ca6e0ef5ec1ca8ca7e232ae90f13f26e819095148705749296224a6c8c6162388c09221ca4552115540452a1ac18908d915d0db5ec59c9d08c91523d2112124a63ade0a71b2c087493a22a58951063a3290902072a324f4655212bab79721015748c96b2124f492a6e1435eca890313721e21e7791f6149fa8a2322de47d811193028a8c50c314326e53cb99750c3455474841462ccb114e224489b218629e57857aaa315014353b))
(k 9 17 0x2c4a8a4a29e4e4749160a91f49ea021169087294b2aa2329e89ea422de574a9a022c64f55108aa429f94530c16329e36aa20da515190a11644648115240446d2129c4bc9c94512f0b354c63a3e4fc8088ca42848a285d0ea604a11122e53910224a4245143950947c9e9155441b4e9182095a964fd6d2ba5449ea02182405192645290114e3d53d25a494aa9512120c314ea892b24a2a284a8a2024248c9212ae2ce8da7e15d404aa92d1475444f454d6d256908a8a960aaa5aa3a1213d4045b5212361d6a890d4fc7508493d544334e918246403aa1aa39511ea9693d404996544f48f93f27249423645aa22723e84593d404544a7a420aa0b2528f5202484a70e50db51447cc727e18e8092142422c3d50108b484a88a8a4a1ea495390f524a28a3d53929c6046092113f28aa89014246306d1ca27a575811251ca2369eaa22a2408c10a29828c90d0aa98e3d43d53d21a8093216d4b45550910148451c9faba49423690a7a25e4f5190eb212335510ae91e485391d5830868a7a7a2561de9e880a9eaea422b653c8da324944950910155447c5756f4e42bab78b7a423944b49e972555510c2a3223e958c2aa221a8493f15b25647c8a93d575454ec162545391394f4a792521a0da748409393028c82058142453c22d0d2122728c846ccd24e9ea420a52129084789eaa629e2950d2f296951404cf))))))
(br 151
(br 184
(br 141
(k 7 16 0x86986232434a70c3266232869ae0e67784d52b1694f44850d0a35449e89b2424ac7783898e5281f56527a428a8a2a11e574e546563099a3226c9d8b38c717e8f92b3ac2aa9583bce94f48686187bad608a2b5791364cc30c99a7aa4a8a29a5744f429cf752436c3dd49544f508f94a544ba8e50a73d4244bc9214345e42fd0d51421a3bd4d56d09)
(k 9 18 0x5184da1e6184ec848f72cc729d6266212a19b62661de40c40ca35f44d92b053a062327788791f1de2fce530c232728a91095f44ad033ac4548194f2121254ad0f36c9d05f8669025d85f8ef2422ccc31361ee30d2b0d710f1464e8b28849de4b8599ee6d8424b33dc3354f4649291507b94a36c77a661ae16699a1e21e4d84b90f0a336c578ef30c8f095a024948485444e8f74ac5f86d91e3942a2ad88492b0f753c812cd193ac204404bf1de8188a86ba1e2564d8bf29e1251864cc7a92b43cb30992564cc849524840b34654f14f50c959ee14928653c484af2fd0302cc5da668c824d1936c959033bc7354c2a42cd091031862ec40c810b33ac4d48195236d1504ecbb424ef0e51b67b81cc2750309713a61a2a20492a561324249293314e50c50c6d98612b4942ed4340c1764cda71ee4e41cd2b2cd0f51442492846423eada12454b30e6758464eb0f713b2ed0950c2648492628c4d8286849ee6d847c4c9662327592507d2ed2b0aca2a51c22a4ca0281887881a0223227e3044e8ad15e8a835a1e9583b88084e8d65084e9012b4284b347c29613a9da3e16547c9089e9b2a191e1b22ec4650124a2568a9092424d88f9093bcc331c2cc2ed4504e88d12212e8485995e5da760d72649313614a518464c72560772ed630c752c18ea18728ee2c68c94616615950d190af4ac204d712b16619c63936878ef30c454494b307713618695a0251c2cc29c84a9e7b895884a32a18539de6d83c81d49287d1012654f2bc242a7ac62c6a285792b4ec132808b2a9e14e2bd4729426c28ca71631672c64b4a72e63b835880a56598b99de0ea1f4468992fcc340d0d))
(br 128
(k 8 15 0x24c998ac818683a42be8771152a44ac53a6a29ea2a062b21d6bc829826d2117681a9e4253705393304ba4261835c4d98687808e61a2a4c909274db04b9093ac9d92b14d30d530d74cc54d0910f256454991074ecdb0bb1b6485370c32664dc9587ba425986d84ccf72565986da12a28578eb0af48422aa99861594853711526aa2a063988c884a421ea294484c3121266424a29d60d09529d89b0999093dceb54cb30595534f42a4afa3213343d491194ec5248ca9a0eb186a99332768a87b94f17542452d5f484db23c14c36c731261b65189b0db2cc43c99026cb35cc49c7717e6184ec2bc9da9e538b318609930cbf14514f53461936818a28a298695a1a23e49ca287589eaa6594a2875a8684893a064ac21c2868f91e099434909362b63b87590f10d47c8196627a0ea909491ea5144ca5661823e498c18e6758a31590fa8187597623e36d0953cc7)
(br 144
(k 8 15 0x7296d2a2618b68c35d4294a8aba1860755756d2a28a85388694a1d68f9472a2a785455d4241765251f22a18b54d5149447c7587594311f5bc7b875a2aaf88a89b90d0faafa0606196653d1512522a2325ccc347c434849ee9d847d6f11f2a69da662662665985994e4244d99eac88a8f724e2bc538d760c759251d44549594928618350c232c1ac60b360ceb1d4c313310e8485b48c94928661877a663dc8488a9094955f0f714a2a28491516f30c5643bd494cc1673bd3325692a7611240c4948496626c8d99ebe8a78a891557c618bea6615157d2512528646ccf4d41723ac54d0311e1f447d1b166998a38c54641d50d0931ee47c59b0e1752942a4c52662149aaba1ca0e54348da3e2a23945798a18a5d81f42947543547266618295752da09d5b4e54254d)
(br 168
(k 8 13 0x21e46447c2fa83976998464bb4ec28a61a5626615e4c9092fc4c94347c9582ca4ea3e618c1a4a7587584cc5da128f88f8a9afa172be9ca29aa99d64ec57c9d94d4ad1904d94b30c56ca297d4cc5752b05da7652ce529a5f49aa661324952b2e45244cce523d0f2cc12e8f8931362cc9582e44ea662fa5da32778a1841d5929e92887a56256a293715313a14e9b8814550313b16314e40c4d9de26461881a564251b062a1e4cc7b89ea3619a8a83d54925641c28a6b90943c1eab195928a8aabe0c343c84a9a0ae8e5102ac95f54c2b2a99434dc4dd1b17908d88f2644cca1902d3afa0bb57484a9a8c84654925640c8390928a292878e52ba186575154ecdb)
(k 9 16 0x6d1531252768794520647c3151b5248a83142a84c9ca186a2a7649c176938c39862bc750e95a50d092a92bc84353b1d640cb1886a0e10d1669da3e09921a4cd4545443481a4e9c8b4836c7591b4f44f456d5d4958911f09d98e29429c8f9ca9e840a4ab284f44e9caa689e863a3e4dd391431b615b4ed8913b28a9285d8db4e50d42423e43d5928a1593a5151694f4bc89992728a2669d85990329c574144ac94d14d1d50d1ca61a72159434a98ef25614d14d1d50d27a5649c9868c80409b29da1a21aae8e55648ca4a2ba2ba618ad83d4a9574a7a9a29c29c759030b923e23e8686d91e454c30eb16628c818db53d3947c8c95511f11954d591194544089d28a4b49a91b4cc0fa29421cc32ec2be6d95e29e4e9d22324d4868e5495b12c443c0874950f3a48f8a2a362361ca1867a828c619ea8da7a40c2ed070c320e29c43cbb06caa631d0349446caf94d1b143d3509ea364d51f52440c29d3b10e2651516514e1ca618624e527a2748a9252645947a84cce55648a92557c3d492899ab22b250c4cc92b42d3afa1ea49431d6504c9ca2cd8960c5f49293d061aa62ec5393718e275594ec24ab293d15d5f45b419a47afa0732cc6dade2ba9b872a36275491d430c5984c8c33d54d4641654f43dcf50c3514c71764fc4b43123aa7a23ea296609d5646389d9669287a8f714e274a9075083aca5353d0bb494db424c1)))))
(br 163
(br 184
(k 9 15 0xa7855c6598654c31c4849d495150c729e8c94521a0a54eca986390d12e1d28698e146a5a764fc4352b30c64c20c84906b997e4e4a2b266394b62cb588117e618c5a8628ceb163095a1aa58bb1d665a3e2e611929e4848b54ca19ee11528a758849193dd330ef04e9de998a794321a1464cd3b32c4d8b993d0e525a1769c9351963bc26c4e5194354313d52c9998629232c4cd2515353c2de29e1d44caa64788118e8c8a99366da1e25a1514ac29e99a3254c28d2d14f17d46495a424e82568094f455450b11191de50c2bcd710f26d2d09145453c14a8c852a9e9da4225a35ca7a6a0c33a43a4994ad0d0a1a5a2969584acc34542ec61a4263a0629227635c7a9b60a72a53513b1ea292619ca2929582fd2b54428ce91810c358c17f22d3d2ce9da420a4a2a749250eb4ac5253d0813d41eaa18afa562de4cd670db35c3d4bf1d23029ea321d2a2aca14930c9094d2ba33452c6b9352fc14e35d2d26c9584ea8a868a293b26650c20c959327b89288c86da4a5156527e24a999214251b)
(br 128
(k 8 16 0x29e8189088b3ac8491f08b12111647ceb1167589914e1961d66ba6621e4d9522426d8938a99d69589a9330a32bd7d29e9090f05195e8c86ba4e1aea9a06083a426da124e84648785f40c6588b17e47cc30658a925630c27d0309f29e4245f9b64ea8a0a94cc8791f1072664644cd0f36c43c9393323e6191e2762426d89d8908a335c13625aad8db276a78992bc26cc340c4b427661a4e50ccb0771968f86253b28a95a1a09b1272bd031ea42449cc30938c326c6da1e1214aca5a3e24e11695845a3e23e6189908f9864dd15137424265033acc7)
(br 144
(k 9 19 0x2bc61a6632c2e45649d3ad070e50bb4948a93d49c0a7266aaab2455031091ca8d849411e61a66266848d741c8d8224b3a6650ceb13758c50c8c8d749d7d0970ef49c9b9430db4cc4245f4d746c53ca191b2ec53d03057a0e47ceb0759372aa668af09715d22ceb46c63927224286b18839373ac2ed1f11f49d7b17b1128182251b3dc2f6838f728647c8da1223611ebea3215550c49989435951d430c6d94b1d611626e998c311543503050d1b33446cc3256256938d711b09741c9b850d2b4cceb5f45f48691917d4949ea1219627a49ceb093ae695875a3658c46c61a06c489e94f10714f4dd0314358c266758c324a8d9274d55f09e88f49c454818c524a29440c39449d2552440c8aabac4829c6d8cb176acb0a2ba1de18a81ab2ba877851a3e574ba8aea064ad954340c540d0d23e5c83bd271ee1768f92b31c9a80a5575035646d8eb1964ac564f74dc16947c4f48f94e4489baa232c0759462ec8947c11f28c819125389e8c324a65b1224a8ca3623252450c958a49592ed2510d22c7b88c8a4a4a8d859cc340c1ae116579124fc8192b29c524464ef4cc29d095f53b1431091352e5331360a758c9d89ea128d85d92617e2945785f88935c2fd0917621258c9b28c54c4e80da3d91b2bc334a90d72744341b49d1025194e1ae59c8b40c24e46ca50a914a6b9966784ad1b13a2e42e431d1912b2328d863a060a9162274a52aa868fa13b13b1aeaea1a2d64ad1b095a06a79162321461164e8e509d3145da1a0af13a28d0d40c434206869764f4c709da1a2ae9e92b46cc305d8f736c2ec8690730c47ceb1074cc8d8e54254d)
(br 168
(k 8 14 0x50c36d0723e4ac678518eb49457a0e1de8c85d8cb47c95a6e0af1028a86ba328189591f2122768788ca064d5450a19b64ec8a92514b1b654d0f13b1b64ccef23e478a48c326e26628d331d281881a6e2be9594d4648488491928a9286192528a24a848b7a7624a9aa1e12b32c514c31d68f93a0ac94d26a968bb1434cd0f1331862be2c435d8319a8194d464464464c34ac465090e51d69297214d46412d4ed072864649b92b40c54d25053a6e41c958cb4d48488c93b0b595d4ed4915d4dc57d2b0b1a323d4aa94927651533046595595251450f526e9da6a2ba0bb595194244dd4d36d1b)
(k 9 17 0x1b625a8cb122b24247a91953430c848929151ea8c9692924c83d493893a2ac48a4a9a25a0db6247529a848ae94929a8c88c9150f54b4938998cb1d636d2526eacb061de17d5248a8e92322deac9692745f4ac94931c4548c9694dc4f41ee3e8479223d5491d2292b490946d3b27a9392b0a4a2a8f840a7631d1546ca692d28a1d22ca4ec4e97d17d60d494944f48f83d52d46ca28564c314926515624183525255e58332a24abe96d1654f411eaf8c752419aa49454ec23c638c35641f49d07a97e3dc6693d1d45154d4641ea9e8e95a418e4955d15d2044f48c92536c36ca94244f52724a4cc49c92b06125434cd063a36434e91ee16546d3d1551ca1b63351b18aa6a921ee1495a4e92068a84951b5e449c3a492a764cc9b8f710d47c1b692a0e1d2818a4a2a9c8a18a6a1a46ca2840883a1a28a77843ca33952511b4dc9989d8a312612650cc30c73ad1f424a106da1e4548182766c9862764dc968c6534494cf43422aac93d5a40c343d2526613b4348194327a9382bd2545432c434c31d618672a3e9c8276b290322c0a540ca99335ad4508f4e49e85147d5640a34ed0d1021de478b929c20495a4a13d28a318969391d4ac9862360c329462a1aa6a3258b4227a4549d81765ca3e8390309ca6641c84a6e276454a4861a128781b64ea0e43d351451b630c5193d23e2c423cf72063324d4a48e52de4dd074b433e4eca6a929585193d0a1091196539331869a8518cd2044acf716b1ea47c95883a7630e8a87aa7a22a3947aabac4861afa28a554ae93d13b524e9059d3b5950946c32c998999724ec818818db5149585d8db2069b85f5452928d83a949115564a293a2762ec84989165212574a31090b94ec6b8a19869e8514c33a436c4eca29095949e89eabaca84ccf53dc4ac3d42a472a8a6d8a31d2be89d89d986172818db0ef1b650d33564810a29ca27a364a29150ea408728815f47146581)))))
(br 157
(br 97
(k 9 17 0x2b4599572a62e45d9d631d2b21a17683841a362365386c8565072e611b5c583454908256bea3246c90aa228a54c4e8c721aad8b384ba0e99a7e2862368392b0838ad23281881a362a67293a2cc1072ec9fab631429c19ca1454909014344f40d695a2a6395e15e46c49d3d5bc5449e85149094940d331214244652b08113d4950712725a869de0af40490890a1215f2cd191191432de1675bd3d36c45a3615b1dc454ada3286846d4331c4348d8af26683849c9d16215e539de478b983348dae22e2ac88aa1a3951911911924eb98f520e1de668809071ea465595242025459f4ac5145149996612b25aa998a2a6b7835c6b0c55144aca12742327791e18a2ccb90cb46c5cc9598e9e89e90d24e4d48d85893d46431cbb19a56495a8687851463b1216d54d210b694d4f4a89190c723623247a92242464a89ca18e23d5908b0a131c5a429519484464a89213944769cb893508a8d931ca88778e518e484b94e40e92848a84ad492324e98e0815c44653d119304a88b1395650b313d0b111e5988c9caa28a313d1024d41d29e9168d9962562567490905356d4acae85dae29084bab228c4784584788b28c638909ca4fc1065da123b85d8e55242ec8789714946c9fa0e12129414a28c8b2c44089908f1462c49d15913928a594b1245194351f)
(br 132
(k 8 17 0x9386ca3e18e11e6789090d0e64e9460e6808f70e50e52a443cb321a538459273bc8313e2cca7899a1e1de9b8a795e0418a64cd1f2425289711f2849ba362cc5b84345ca3e1dc434b321e5189e0fa172778a10a31dc28cb30509453bc5c8b34cc24e4f4ef0ef50caf94f1ee1ca3bc4850d16f20427a77a3610263a3e418f609d2428f8a19551214f51b0ef5143953707b9064850d29c3bc868f7244604284a89ca3bc544cd0ef4f5072ec13e24e9093a27e27a4595146c4953709f5145985cd2719e43c8d91f0a346483a1a21a0810fa5d8871464e8a91210a54f4438a3284489ca6582e431c7b26e8f89113d0bb0b79769084198e28d1f11f27a54d0727447d0106389090628d1f25a4cca993f3dceb05553323650c8397605f09e5d8a111e11e658b34f460483921121544a710d266808999273dcdb)
(br 146
(k 8 16 0x2fa868aeb0a17272a720d910d5944099a2444f5450915f4234be972a482ed0d20e36c455030e913d46d6913515b28a8689faba39441c4b45d88b15e868e5685392c42ba47c8d9d213a1a1364bea3618e8f8a991b16631ca2a2aa498227220619aa497d0a317d2b261533159454ad93d704c1061624d8a320594ad46cad88da664f462a924ac2568aa1a09ca9e86ab223618e9ca3e21a8a94518e2750318a5949996f27a47c32cb9a36748206b293d1842fa4e91b244295391654acb7a32b88ac8a49712b29988a88d9de5d8a793314f35ca19371de8188697131413a818c71674cca99372366782a6528b318e335892e29e82ed1514e95877819a7788c94a54cbb46c4f4b322a13a2eceb13d14a46cac996b785a4cb1692ec57caea6a524ac86bae22cc5c4eb47d21)
(br 153
(k 8 16 0x8a896865a2a26a8fade5440e55257d1623a519053a320a547c8cade908be8598166a8946be82ccb38815f4b1159485192e4242be907077a06232879072e42bd151cc48429e6d92d12149c2cceb12147d6f09e93943c1b6528589ea8c9de1d65c91e14f4542bc75a0e1ae81a9e838e928c40cef16e20e758bb0a31725984f4ac96636c7796723d1909cab61de5b51949c4f5210b90b92cd1f54c35c8c89f9de23c2b28c96632c968465590ef5252715b1493d46b8588cd1b619a6ba322a25249c9de4f50f0b31764e51f5141522fab393f524728a49d22922a25d9de15a4f48fae21731733bd3d09eae65f4d717329a5251f4845c4908b8a921213025c57d59c32d3d1490d736d654651b)
(br 83
(k 8 15 0x122458b39ea54a9215147c57a421727284ad0d2322ae4e428d2d2568383da325149d04194a8683d88c83b946b79722ba9ba3e20e2c69591f4542563983993a204518518a11024050d43c2a277877ae618ca189a94903994a90aba11f09e3bc830c615ea1ace15251a365d88a8c388a8a4919116478575513bc8305255d23ca315d50d1b044a7a2bc4dcf729e9088c90d4acdb0b908147c479210749212ed0d26e4acb311b23223c43cd710f0479ea8d91f2424344394605da1e4090d11e5984585d9665282951b1ee2365190f0e6a199628a2ea59d2b22a4b455c8aa422ca22ab39512aa50d1b15b08c962678d92924d48a85793f46c2250111548417466a568684e8454a4a6a12d2bcaca0225a8c92b08aab290a1aa785451925a29e9091b16526a27d154dd03)
(k 9 17 0x21a67a324548d881a4e18e8f88c91511940c83863a363dceb074966958868868ea224a889590745427cc51433dcdb127080a4e3dd2123e31c11f294cb08ca4e5d8f72568680e93bd3d067544bb1ee33c8f83594619e6ba360db28c0e92ed2b23eb991b43c1ae96827d0d4ac4052712b4842b686902074976959272424e8524ef46d0322c24e3ac819324e44ac3e8bb43c16217627d2b4e4265492024550d26a31c41a72304a48b310d32c80880a6a2645184c9393ad1f032ca10c126462515524b895146c47c2ed0d2061ee9590148431c31c31d3d4ac9a85d90149c9b90312704fa562441762cc51b428f88fae29c9492028686591f08f8b14d4c0a6e2caa4844a1a8d823eb994946c224f711f4345452b08f40423e106b38d71de8d8b326e54c62a7a90916ae880831286a024e5812a217632c5949c9012a2818598bb29a525370eb41d190cf0cb3dd2104588697681822c54cbb3a46da1e20290856d533dd2b1032568a821a45966132758cb1468f8176a996f15347d0f081a5a2569c8c0ab208319a3a4b89768f9494345648f886ae25bc5c5651030bb36d014642ec6293519623e2ec57a0221a4dcf709d40d211f54f))))))
(br 103
(k 7 12 0x17e45a360a68393729e2365c4808fa49421a1526b92746ca306ba36a188d852901102a28911012421dc3e8ad35c7a99622a49c809210b947c8696620e14e8681ed2722aa792112d242a188385ca429986b8cd29e2869092749503)
(br 175
(k 8 14 0x4ea3e28ab28aca2a14e7b88f91523614a5657918e22aa49d224a9c81453dd1b0c31ee5651f0c32568aa9210d4ac2deb59331d631d1f4e58110312b5147aa3647c8d94e47c86af22363648f93d30c47d4f11b4954910314928a8d88fa1a748868a190d47c4351526621ab788fa8a9cae20b7a4a1729589593a8794526e0b94ad1f06d98640ca7a2a1792aab18a2a923ac7a92546d5113728646c46c638c293d29e75a3e2863ad3324e2861769b899a4a8185f8aea6e7b861a2a908958619031212b29392b274186a99271435bd0f04fade8f88f9430c31b68790324ea2875845a0641c8a91f14e9b8599271b640c22c50d4f25640c8a9d60d64548f92130cc710f0c340c18681a4e47c6052b43501)
(k 9 16 0xc319a9582242fc7b3acbf19a29c6183da0e9e847c14a44a7a8d9ae2668a927484bc90d12122a22a43d5323e23e9b86198e18e7a895a1a2f24cd274042423d48792b5441512251b47cad91521a5e5690528b191247d1b24e11f3aca19d6448c358d1b20649d2115127aac88f91b56c40c8d8c32568a8909ee286544d91270fa2065391f08b4ac61a021d62b68185daa22cc5748d88fa1e1d646c81a4223647d251f4166958cb035a6e4ad030bf1ee32c3647ba924851b051a928f916048a366d86d94f4848086da0e23622aa78a7a862029f88da0e23692a0614652ca1a1e47c3d4cb0b31964e52b29da721c20230d152de0c328675a3e49428c6d8af13d30caca1e29225630d011021864e82752b1d68f87594f10f29c524c323e8aa8a08b1868f94b27e50c0874ac8f9862ec6da1e22a8183ad1f4849298e29e50c21e6181d4af4e52b24a47d0d16527a0c34ac81859ca2a5674845a3e495511d621e1465bc878af58c9289e8d922a2ce3bc8794e47cd7057a6675859c21d1f58c5694512b43cc35241ae186538cb4f430cbf04f5631cccd05fa6650ceb4842a25d96527a7aa36b889590707795e35c7aa362945448da8a21e46c3097217249c9093a0cb2568f8a7874a3e40c4348fa56808808404c747c4ad0d2427b91b12713943c53c8f927272a28484a946c5ca663e895881a9e14931c658eb47c9b86b91f434939210f51b20c152477a7a4851b22c2025452b2924f49090324e1b632d1b0b92368f88791f23649d0d30d4d))))))))))
(br 139
(br 117
(br 148
(br 97
(k 8 14 0x1250c504e96e6692d274ab90a4784795b2bca49de28415e4584790215e5984794525ccb029aaf98129647a468fa7a1de27411e4e9962965c51f0b31d22748f94a1de56c4797610247cc50c52c5190730933bc28a499572962ec5ccb346424c5da920af2c51f0ef0ef2dc4b8af56c24c589967a8ad85885d850a3e3586084993e2f8af91f2cc17caf09f162304509deab88f84e95e27ccb0af46c06b0fa77aae2965089e9ea0be598af9962bcb70438b757c4f862cb729231c4fa961661cc9709f2bd2f4ac2344c8c107d2748f817633aba4d44e94a282484850369422bc5d91f3d45a4a095d2c25648fa4a11e284978ada42505151151ea2b25a5352c436c2ac5d90232c9c8af31507)
(br 169
(k 9 16 0x3a9663145d90219aa088aa422561de5d857c8713e5990755c2827796e16f53ca28a7846d3d13e5989e8cd23d7314935c28aa4a5628a07d2dd730e216e504993bd6d2fe17c608ef145524478b6ac218a3bc728b6a8a8c8394ef0ef3153d55c3150724c4941dec085bd4b4ac1eec29615cc9e874a4a5b84945f2563bd1b1251154dc9e91e13e2c50708f1ee46c83a922be4dcb4a5e5084aca791929214f4f58b09098ab6b024540713dc5089ca7a3a581182c28b48909155b59d07793d0be95849a0eab84ad574944dc59859a7a1664588d86296e4991507916692ae6578c293709b912b08578bb1161de5993713723d4f12f04f0c52dd371d24d81de5591e35c35cc708f2ec2845793628a2b2428752dc5143bca518a59a7a11e35c598c715e27c55c8b030ac227cb71712c4584a29828ca5a3160b72048d91e56c15e358b725e9b8668b10b12ec528a90871265787b87b89323cab3bc126578c7156838728c085b9722a45590216e2ed7113d5842ec6688b16e41cb126c3bc3bc4f92f4ac2bd4f26e27a838b889f1712c48f14b584a10b118e0be5ccf70b73bc2ec4292f0f24f85095e10210246c205733dc584bb08b2c48f2cc12666854a962bc2852f35cf5)
(br 145
(k 8 13 0x9b28217225650906638ef04b54131c8f08f26e558cb07d1961363bc274c550426c7794223cb70499de18e23c9b196bb822d2107d3042b260847ae24689e84791a315610f727a29e9089098aa087b915284af0659122ec19a778e90cd12660a9e2963a46085b94232d2b0cd11e3a465a320af2246089d0a124c5d82355932d1f27c47cb99370509de47ada9c8389528f89e93646429e47a6e5792b0ef13d2bc959b60af20c479760a94f4cb0a09594dc23c3e8c51d22e28ca9e28a3d4628a14f429aaf8af29e55d2b2dcb1)
(br 153
(k 7 12 0x6b8b33d48aa8227c3a4cb1450af3d4ef0f54bc4bca12b635cbf8cb26c5b8ab0ef25c142588f50f55dc3d48d2c21562c46091247a6e13eb08e935cac8cd16227e3bc57ab60a127c479561565252f41c2049782959515b2c27a8c550427cc1141514514b69628c87485712e1573dc9f14136c27d4b04991a504578315732c4b70d709f25c2dcaf57d2b)
(br 89
(k 9 16 0x18a2ec3145d85723c29e979261ea8f849849a9e2ecef1572822ae9797f5dc2ec4991a1372dc1f8778ce21c25d2f27e25a25c8f2c42829e8e924216925d2f2bc47c9727a9789e91f2344f44bcb72c41829e95e25e4f8b88a11622929e9ea11ab08aba3214924297862a6e11a56d5716d2b64fc4852f1214dd770b70731ee4b962d9821cb113e20c524b095b61c292514a7a5e4bb06b58588b09852b67789eb2e27a8f9371370b0a9e7b86b32e2e2ad858a3e10a32cc512f11929e4f5411d249b461ea61d15025ccb24c1d54f14107a91aa796113e7b825c9356c53c49a3e11f25c9798a0c512e4b54f1394f4b160d4b09312f12f0aa7b95f21c0aa8f884a5e3dc971ae25e52cad897ade57cb712f2de11a25d572bc1eeab8a0a5e4fa560e90af4f54111a27a97825d2b1693d4b113d14128a28a41a9e2de959ee13d25aa79572c212f53d5b0f5282a49268d813d2569c89729ebb88c94b0793346093e4984ac0ea2baee27d7109f2ac8c8c13dc4e4c50f513e14b27aa78af2726287a92b3dc8a862a4aa084784654f12647c4f87a9ee4b84d4f51426684b9191ea548c12c573)
(k 9 17 0x56d3d15941ca791f0529ae31c5d86b90729e57a8236c0a7996a091f2a453cbb15cb5847941054a8265a9611f52c2a4cb15e3dc9f0970451165785791e2d64f96218e0893d48aa8223c31c3d4b72141ee7a91a13a4f84b88f1b65887b89f1622aca10589412dccb05087a8d7504ab0549ae658970ab31c2c49c8f72bc46444874ad623e588559ee1ee52d2b27c296478c71ae6d906b984649711925e35d5f08d282057aaea092f25c4bd5f56c1575043353f23e234bbab627c41d2f61c41c418cb10725c4fd5f2928d85746ba325842e5490cb0cb2dc6ba7a19630a63a3ea584f85895e2341c4af2c4638cb1ae2ae4f9161d41d2468c55f466852cd709f32c5788b2bc838d71369087b95630432cb10ea1ae66aee2ee3d45885894a314a11351d223c3943e9622142c43e8d703691a509ea058a6a9591920e3d49f07d314b70558fa15e2acc50751ca528459ea14a14a7486b8af296628f55f43d4cd06b0fa3944487291e3a41ac5893d314b722aa0ae61de1968f82bc5b9de50420c8d19635c2c4a091e1960b73bc8396223c468a090635d4f56c55d770638779492ac57ab617c2dc4b8d60f556cd74bc12e658b08a2a9e2f8af14f23c77877a5e8d8658d729220c8392f27c15b29e58b5a5f42b6305ad234514ad94f5042ae51cb11b631c6b9411962ae4fae630e2e61acaf19635d7715715e12e2bcc54bd2b64c93))))))
(br 123
(br 89
(k 9 19 0x256978a49ea11923c56d2f0a6a324b4ef54c11e244ae9ea295410b08ae4bca0a8a1492b242454c49d41464f52ba4842b69788ca824ad75141142aa8aa9494e462454d3915b0d15b423c639ea11eaaa8207795619a3223e505216d475063a6a2aa8491a27c1d4b89610528ea9083a83aa4284847a3215329244c755042e25045589a9cb1a1ea29e2f8b727e3bc2acf525ea99450cc292488292488ea1b42e9ea514570458908c22b94a1025c41020e252ae2a9823d53152688aaa5e228b08c712f2ad350d12722b256d812e226a7481167494a9091a07a91e4bc63866a36468ab02bc454d4a9040ac24d4184ab0f554c4d51b049a3623c97aaa2c246c5546111e429221560c719c8f0614bca55053d08da4225a4e44789ea42a9815c8f5c428ab884092125d2f057aeeb084c88f04591e548408cb0ee5144792e10e5784b96ea088f81dc8b12e2148f2acc50a2a720b91024f93d11e49d5326a1715148d0b9aa65252112127a16d4e49eae2978939392424bd5905795b1565cca59534f5414541027a87a8a08bb4b51309c93e4bd2b12d4841429c8811392e51f11f09323c6587308b1769684094508f12221c4faa67a8ab8979333d4969561263d4b9464b1)
(br 137
(k 8 16 0x3d44989692355c23c670930ce23c770a921c2ae49a3e0ce2464795f27c1dc2844489e12e77815aa61de5881a44b4b1464b09091614f55b2fa5b4b39332c2535210ad1629c91e1de2ae3d49e91ea081de3191e11e4181cd571dc13a3b8ce4d49f2ac14b1ac8712606b2249f1560ab91a8f89f06717c83056840926348a087e15a468968f518c1324493e4798e1531d2a082248d4e44b41721f88d4e45054d13951c4e52b55c53cab847aa69e857c55aae999350ab0be18c498158ee25d6b2bc5049e84689090a08e17c48c8f5544e49ea8a498c526a18154c62891a724f495891aae4cc9a84795657827c9a90248451420561504314a2895a825549e96154c18a4796296895822c812822c52d0b14fc1168ca4e2829e8b0a6a7a89992d2fa2129e854a72514a12dc047afa4e8a914a0ee57a820771a29089e9395bc8d011ea09025b8a51422b42725083495ac4a8a11623c514812c4cb)
(k 9 19 0x8323c24caf1760ce2ec2ba59c5cca5ab255c4f5452ac8f1572bd2309f0be0872345ccab08927c8309f1ac2ae4184709f09f4ec4e49091a479264bcc7024c419022bc23c9f2ad3302965b8971cc578bb10647847c8d9062965b88caa649a9e08f20c578bb15618c18d532661ad5b059c27c41956919730832bc20c13e5588362ca28934cd1f1dc0c71cc07e4f8a59732dc4b9264cc25d2f1ac09d1394549f126ab94f282418db04546312f16e46c931ac9185891b11a5049c8b920caf09f1dc54c50483057a72918b72ed2b09992e27c3a42b555142121232408fa4989187d09346c318af8d645a325c47495918210a2249aac22849c89ea422720d69091a2564f8b387a9451f5411cc1451cc499231ea9e8428f51262e691a3247856c56d1918b24c46c1d239ab69eaa605641839496aa651c9d8508968ee398a091916227c3b906b98b385dc59d412a647a7a27c0ee9ead60478d29e9412dd2315709da464792f47cab0b912311e5586b06b2ae23c4f4ab24c24d330b111a55c8312308f24c4184192e4e825aa9a924d44f424c558835ccad92b29ea08a49412b653d2146caf11b11b08f48c31873232558b985595e4ac9992611b24c5592e6d80d64f8ad95625c47aa608f12b464afb2616e1dd5324cbb3bc2424b91f09d57c25c3d48c8a2a3e498af04fd4b20c96841a7625c8f60c05f24d4f27e23c958e605f2744784790625a1628c92b24d73049a7a10627a4849753c57a3608c9522c48f12e57c8f8498972dc15caf4cccb)))
(br 138
(k 9 16 0xd109e89b48c41897a6e0ac8eab88c09a2638ac92f2e44f443843a3e136588db26e5595e05b0d120c2e523157107564ab12f4dcaf19c274b8849a9e35c54c910348c314f205710929335c49bb42266ac91e13718648a3e1b6578ac854c8109d5157119a4f8a98c32d257c5d54b09d11f1712bc7513e43815eb78b6aa65157113e3c8a585c4af4f45d08718627d3508f15e6d9a227a21c46c5d13e334a1524122d082369ead24cc9bb020af4f4628ac93a1029a88d8af2c448ae232a508488c509127450a9203888d2c4af17128448a727485b8b395529e24d2f12f31ca48588ad8bb5fc568639374bc2b624c8f2ac35c5b9071034dd5f29e33833831c6741c1554f27c4dc35a36c611224784796212626e81a5e16ea7843843a0e53c5893e4e85886d89d8cb4dc5bc56a922dc5fd3b1a4498cb05d53d3d23c53c23c933344dd5f13b4bd1b1811696a4274d148c658891621626884eda92a53d09eb02a486d8b10d14bc1a22e859a6e35c918cb4f491097ab62cd5903a88917620c31a7a0a94f4b153c21cb79530b14dc1332a49d4f48d89798e1625584391b26ea4a0e1a22a41571d4559a248841d6710762cad84e91b32c4f53721c30c81a5e1126da4a09b4dc4cc6891e13715c910d72ac53c9b9627a95ea0824cb30932e45b8cb0812a41964ba6e0b31564bc1a4ad16e32c2c48f13e4b8ac952ba82e45552f2144f8618348c347c5b49aa5e27c5c95a0d71ac568db1622ec35cb91072b66191e11f27c6b86191f25c5f48f08f4dccb0cb15f6041a447a9e24a9789f2dc9d01dcab29e348524ab5b40692145b956a983129e8d23029c8afa924dca091e18a292478895642b456c564be8774ec4f441a6665881a6e54c27c689120ee302a990353c32d232740d24e8890418891363490a0ea1ac48c8910e20c5531c106348ab17d24c4f84188f234568b71594d4b92bd21)
(br 143
(br 172
(k 8 15 0x132077224d10c320c3b91248c618930c31348f04491e344618974f43d4b10b104c8ee465712426287a85798a1129a8448628ee4f5250910912c42c4489862724f492aae32a314e923c2ec5893518a40ade121224484629262425d93d03693e22c5288d12125c4845291e5889a9222aa4949e8b1344b90344bb1564884388cade344c08b155c224578cb3a49d04b88919a4984f9821574f46897620648c8c93a12e6282a5190d127cb151415e998344af48c598458ef0d606b2bcbb1661564b9621663a48d0b320697a6e0a94f411a9092f2243884ec3a926b883a88930430225c89344344608e9274c7)
(k 9 16 0xca9392ba3624e456cb58e91964bd2113ab489c9696046154506190321c4cd3d5243444244f51966451539292199232232b6b625882729789f1d22c5691852daa48b6a32d085dcab94b1095a53d13e1221722ad3d4e42124fa263344e4e90749ca3444e9351694f4b16040eecc82264f90a23c274cb24c5585b48f2cc39044d9923c4f16d14f314815bc20411a4989795630c8513e5c84f4931032da4e8a78ea6382bca50b93942acc505c9ca639d290a9a27a1d2c08a10579a227c4949a89309ca2648d3d2ac3d4485252924d45c912c584d4aaa724848c962302344559092321d29093a30a574afa7a3952116d08f3d50913d4645a4728558e561539059a4aa4823c24647a7a72856ce52924e8750932327aa9a0ab48491a6ab785d8508cd226c089e9192d2688684a1424274c10972c42c4668bb0a14f422c894e5451210478ea508a4982344061285a12ec24c54849942304568689211824689c9491822b4754f424c285810933040e524caf1762b5210612ac2b87293e2423048d055a726891212153c23d7b10625e8184193e13e23cc311948c9d31d8906887719c1869993f23c4d49709a9621d24e94b27c5acaf95b2969788c8728a54842ed3929224652cc513327aaa89e94924c3145894b4fc4e52513d049a7a748d4aaa4944954921224614a9ea322929a93a13d31423d852ae232a68f51234d452455c9d494ab5bc2964bc9d04ea5e52c53d3d5249c84bd0927a1ae9c98a15658a8a11e1524389f0750c125e3489e93930c27a9c91a27c93055a061d23584f86b24c24c4f91e25e4f44792130c2424690648c9d31d71))
(br 153
(br 88
(k 7 17 0x1ca2bc11e7281ca5b55923ca69852a64dc534b92bd3928a15e968555394d45344b56d055ada89827454ca691e8391b172aa84ecef1812bc23c57ae29e8aa857ada9ba4214a3d42a67a94527c295710c52dc5144e92e2bd1909b126122548bb1842a4730e52742d9452364dc8f0bb0a92dc4189e1762b85b94519c46c7a95628a2764791b1de4b8b691316d14a2ce574f54645155527c3bc20d0708d1551712b6c0a7a8d895aa62ac4f5372bd41)
(br 98
(k 8 13 0x6b8af25e25d771594842ac1ae25cab13d5152f5c42049096e0428bb24cb707725c55851432d3d2922849707713a7784ba0e4788c9231212ac4e91b2bcc317d15d5843bc489210af585590770774bc524ef15e0d746459ce90e93bca492323c95ae2a985788106907124c8f0892ba5b8930d24784993a0ee204c308910a2324f48115e5bade22613a978db5f423c11e278ef24c4b89195e15e4eaa611e4bc89a8a0b32dd370af12f2dc48c3389724c2bc619068d819c970b32dc278279ae1521c4af2ad41)
(k 9 16 0x1667788f19a11e19a5b8ea11e1de23c9f8c26b89f15317213e978ab0c22763348f0ea12213e548b319a778aa8429ca2aa3a96ec685c8ab0c12325b9122ea1563a82dc811212e4559454246583c9122568d92e08f0e52ac344b92240fa4488327c272478ea48caf0d70cd484a484b9070ab35d2f04296e0e52dca90b7304152b89411826b91e19a0b925c44885152204b71b612e598d73bc48c5581d4d1224af4f44b9191de4bc13e779862dd4b06b92b0b719647a96a084b95e14b5c4ac8838ef4d47905096e06b30cef1090d6658ab0499de6b82dc8f4fc1e45495e0d75052f4f413e4bcab96e2326580fa5b8a512735c9f25e0c247a8209f4bcab0a110310a27d412bd1312f11e30c35cab15e6d83bc4bcd711327c2dc970cb2765cca48a916e40caf0e42aa4f8214c0aaa1d4818a52bc27ce50ab15e27c6ba5ea08a09950ea294504e523c32c5bcc0a823bc32d3d4d52103996e11e6585090a2945584b95e7493a0b62ac599491964ac6682e8c311327c66a0e027c6b27a6593a4b89e84b8c323c8988909f0894f4214b5a4223c9d04fa265c889847a6e4acdb0830fa23cab2bc27426e7291e112a28a111327c0e523c66a8227c1364dc8f13e90aaa5b85549e91e5144849c9454dc41c36c8f1262dc40896a8aa084493a1452844e98602e91e1365b8cd4f5530515812be4b5131131746693e77826a4e9de41c11e578890892748c92e11e5595f4bcbb)))
(br 158
(br 98
(k 8 14 0x388b35dd610a4922618ca9812044ecc08cb1372bc4e52d12e58852c8db024844e4a49610b724d530a4aa624259981236618ac9390750f290962a68166478ae0ef1a49305096e2ec22caf09691e5984784790249824c8989e3a4ab54c1de5744b91e242409452c42443388112e28423ccb16e1d22acaf149274c35c4166ac854d2d28ab889c8a15252f0af10902f9024e92615e418c19862cc2dcab8408a54b42dc478bb274246479572bd530a59962de9d8c395b55c578d6a5ab085bd73186226a98479de35d7b11222c5b86710a498429661de919562ea045574cb0559669d9494dc2ccb794f19629e6b8274692dc30d2f04b9162a42a5230852ccaf46d41)
(k 9 22 0x12311325c25a3947a91e3a4509561de126478a112f27e3bc3d48f41cc309d89a9264b8a50a523c968f52725987289da6a11e3a8a99373d424c4da5a284b708f1195144385ba3665844c4e46b4dca9883142090986114689575bc484a90a51ca0ea68a724780971d5415543448f14212e74a361ea5c95e15631c0ee499132dc4d855c7496e20c1d25b93636c6189198e09331d2f0fc24c8992e22612644c3f14954c419ae1570928c2a08b112339424ce92dc21c16c5092644c4188b35c2264b9b629248c6d8899162360b6b9926172418188891acc70971966191e29215c499022143585689b44c448408e65b8830e90d6458a38309263b8a78b70a124c9792e16e224498afa46438548c71371ac394b112e15c8f1071073a4899560d620c4798606a10e25c6b14f59c2dc8f1492842dce932c1cc499350c716e5bc55a8208557c83109234979ae2f819cc31095544b89085548b424b702688730c4b8ab96eb3841956126214928a53a45cc276b786726a49896a2620cd73bc2a4478909411411062c4478a125d4f0790c40c6549962244852303a95a2263388f34429a0db1a541106188ab8b93445090a1232145bccb30caf27430c24c4b93612e598498c31662ac770970772a618e49a9e21c4f08398b53c35897921284b712f12eaf82b850557055a5e16e58a5a12e658ab9ea898a7a7615f22655cb712ea989694f2764bca9926212598204a2a9e57caea4625e6191e12e1534bd1312620c485231212464b537050a2632c4bc8904520c49890a464e8468479265c848c571729c848c8f2ac23cc32bc55c2dc55c8f1552bc96a2618c04544c8f20ca485789d9562aa4e8a530c23c23c7312e26c0c323ca2a7641ace2aa2aa9d8aa8ab2dc930970f54249685c88f2bcb33bcbb))
(k 9 18 0x1dd2f0aea825b83b90730c6b88c8a0a0e24c2dd130d72a44184b8671361dcb323c14a2e4c308b09325e4b9132dc25ca90972925588990335c4f13b1192929f92b097186979372362b2214a69414b416d534ac90a10aa09370e51721dc9d93725c29e175531061f43b95226e81a42578524c328a25a15e89a820a912e2149318690853d4128a4b4b33bc25c25d411564dc44c26c9ba5e278ab8ab9131132aca98b35045c9372bc4d42044b497956a09373bc2c43bd1318a1263152f12f0af3bd670af30c2bcb34642a68983152d2ba97a1218621c1749795e0b34bc2bcef21421ccb05d25e4244dccb25c174a798e04993a4b8ab26e226a98c32dd2113b28a22641caa9495049384485252f41c89a4206b4b4395410ab4bc21cc319a2c519055897a5a898b318692859a6e4797609b44c638832a61120e522484a261ac484cb2561964ac5148195744c9d27c11a26e0eeceaaaa09252752112555c968a0a7224248c8191209096e4eaa608344c48489a0e55890972578a485593e09e90816d13234a08c3b061564acc30285131dc8326e0a0aae89aa677824c7796e5246b8a7976137484969612725248d95e15e25a13a9092613aa29370a91264088395626e2bc958ef48c2bc484ab28a2a69b84e99619640a26a085b84ac870991563b9de25c4ac8d95e6198a26a256274ae96d053d2b1dece96d18aa288995633a8d95526ea084ac749554d4a7ae220eac89a86153541ca2868a9e0af44c5cada16e29a579414dd3905c9373bc15a9a95929a5051323626e658688688d62aa3e85787d224224c51392842dcb941d212c547)))))))
(br 109
(br 97
(br 128
(k 8 14 0x1424a428428a3988d25c4792611e5683b94513543cb115711e284a29151ae47a3628217eab91b22c0b61cc971269782b46b8e60cb2fc970971961cc918bf23d330b08aba8a5f86740c23c5249597e17e9a85fa2a11e3385f90e35d0f2744bc2cc1dc7a91e0ba5382a9420e65292e22c25d0f3344bc4bc4bc9929c3d48f08f1ea4bc48c672065285088b11e56895a1e6381a48391e2842be23c8d29c20c8392b2c45290f2ec27a538c70ee4a48d88a91e22a5989497e11b2ccb98e629246c9192f2861dd2b07310e28445823c7525c304349032344d41ac478d240c3e93a6581dcaca5e0ea2fd550468674cc979432b258d3508d0ee23d150b48d24bca5434af)
(br 138
(k 7 15 0x2da5548695d2e22e64f4ae8b199635c58d07505552da4ada9032d2127486ad2242099434908c7105590cb15a2641e4af1ea20442a520b315aa0857b0214341c92a421412b4c11645142748695e2825d9a221a2ec5681d4af0e62b44285791e688cd09931d390c10c14348d92913b1262145798e74814e6690f25c11e6593a2fc3166582451b4aca18b9a1a4a4af04094e6384e5470ee16d274a299626a1d4732b4286478af2ed49)
(br 148
(k 8 17 0x41059082498308c235c9a93a11e06124c9b31d6105b21e18e4b8731c432c478931d29084b942528b309a995274928f52b43d49a8e52422424e8a12bc03c94a658991ea2848692e24213228a4794220e968959ea638cd13d2422464395e538508568a1514579251ca6089593d30211e658a18e52bc4f52d14215e1ca274bf14eb1829d2d49c6543c94519ab6857811ce525c398cd3d4b104293a1623384e91662810a3388123c578998832567781d48f29cbb)
(k 9 20 0xbf2824e84645f93f11e4b82d8a48ce4e83a819c972744789589346c435392325781d49715e6690329c23ca085f8af46c46d2108d11e22c488cd4e434486955256a28608cd46443c578a091e4e96208393a4784ea261191194848f25c9588d88f08f19c838c508f2749594e119434a18314a115e29561047962a285388391e4e9de43cbb086939232232275432565398e19623c20c2cc974ec0a71424191e5d8a4a1e135274731094ac43d4b05d91e2bd230970d70ea2422957110a0da484690cb0ce9a89388548c9d0a7204284c105097b27557272478af08f29ca192b246204879760a72745289d9762ccc502ec87a764e84e8d74ac9f852a9639ac2176524508b11492746082924e975234d109d176c08acb2a060a56a4ae2a288489091e0cb25c32c67246538e909d0a715e6587329aa48749620af4ec6ba8231423c5bd0728643c579768d850823ca10a14bcbb0a526c2e21022e9351d2509812464649c82345f0a509d2848f58423d2129c19c48c9d2825685395e63a7a0e51612bc8f12e1968d82947526a39460a1a27aa284891b09c92286811a4795e292294aaa1a21a72b1a0ac91e234af4f44094e0a13bc48c4b94e11929c7791307509744d0d256579760cd1ca3d45bd13286478aca3212e26a14a1d4aa8e55c4a695e2e28ca1a2822fd1b2c429c2ec29c67244428973142269e8d713d3bc5cc65a8612e55c538735545cc2fd3513532c4294318a2e6aa890afa5154904724625c27a4b996196a28ac8e6848578bf0bf15e65a5629a17e26d4943411e5784799621a1f43997e17e9584988f35d4127533))))
(br 88
(br 122
(k 8 17 0x5a45594d1594bca283e8a6b5223c22c61c97091b0e5789a9562a47128ac084189a8fa23c20c4f45491e1523e8e209715238902b88ae8e5135514394a2b3220451c9e9152669b84b8398cd15e38847916244ab1710a512e24c40883395295041564a48b14150c15e2ec39a5247819d351f4890af26a5082243e95e2044b9a2133066a6e22c559455055d15d664948244f716f2eca39295c41848115e2e214a1f4a2ab24a4a9464454ab26e9e9410fa3329a8398aa27a5351b04513d4d5291372344d44689212e092478ab2527b81f48f092294468498aa5d8578f226e46ca28a091e0ea9e82e88d12e1c41a48f5c45787930a66823c7d2d214a9e87304d2343c8692a501)
(br 102
(k 8 14 0x22c4b87b87913722c771451395c4b495511953425d414ec8181dc9ca1a4649b8a0a360fa9495e27a4644dd3909da6e24c57a8226e408aa92526a1169c9194342824b8af46c7105d0930f71dcb31de2aa5788b11210d2bc26d291f4c10730b31dc9b8a28a292622cab0a74a44095a1665bc86a6e3ba1a46c44a422668c8ea4a44a4452bc3dc4dc614732bca514314155c94857ab28a94509091511a0734dca52bca2b0218ca50af5bcba95510d1d441d151191195041a501514454929562e2504c4a360af50490857ab29ba7615e45444c8ca8a4980c29494a125295390af534aa9452848f)
(k 9 16 0x27447812e9ead23a42750146c29c8084793a27a778478a71669b92b0974656f0678d24bc8ca1a03e952ac88f4644cd0d171494464659eea093d0cb25a1e5292722722ec399122844ecab8a111640c274bb08f0cf32c9d95280a8a528b1897a0614a156196918934f448d375bc959430554771961a2a6a6e39811e3e9a20c6115404751261963983994a9ea360cb1dc4842b222a7a50c6891e1969593a26e1151dc630a08ee918a3a7213959c77a6607732c1dd2b1cc4ac932328688d88087727a33c730a94f51b18c8f16f16c3b88d9160ee23c731769185d89e92919d4e45d89d21a31a8627a3943948f24c51c5351b40d4f2bc2cc5142950d14146c55a7609d33c3b8a732c22c244bf14e96811650ccf14e658670ee25c9b03b93629ca10aa90d29e9189493b50c50450d294cc48d1b2bc81a4e27226e5b53f2ae49c4f42ec23caf3942749ea6a242aaade2de6282bd394344645653d5141730e690857a722e64bade0ab56519155504504504ef17e29a1351cd415cc59c974342d6ac939142535374cc15e4d42953d5bcac82bc8f26a49445a721252ad191812da3154113b28240c5093951416f484af2c626a535034dc5045d8ab9331222eca0a7249d0d51c1814cc5497e28a5d8979211260e69d8a125c4bc5fa06206678528b494d4dc22cab1351d44789b9355541d4ab8a5434af40513)))
(br 160
(br 87
(k 9 16 0x7288d08d33c2ad25046a4a1ca99976266214529250bb3d44d44cc35cab3d442855a4a6791211e0f521a449de31a65893a56684f714704da8e1dc399960e66b851c7711e22635976868d750c2aaaa1551544913721a1ace527623c44835d3b29426e9090a998428959967b93a35c770d621c4789d90a24a6883b92213b4cc1a25ed33256b78c714f46c9309d14a4484cccb2860d64d9130b9a6644ca19ae2cccf0ab0e51ea478b318e26a8d9ee1432fc46c729371134947a91e1ea4dc8d8a52cc26e459125da7a0fa0e253d2504787d1c42e9ea2b41ae9293a06b0e27a91209224e3d4410c68fa7283e8714941cc3114f484a50528e20e2728cd24a42a5211b4f45f89d8b398b2b29e99608933446d3b252a18aa84eac627644a6e04889d1dd3b1322250d03493a1c44489335c19e2ec8d1262b44dca19121555f4913d5150a9077114a688d0458621751f4234b311e2fca795235c592b253c4687110a4f59921a528b88458850974359511a09211accaaa2a864ca184cc9d15665a2653caba6a152334b495908513a224d74541f44c88f0b3aea33a121691f44c8d684ca6a3687110a0fa3324294a2b422cb491a132235090479292644ccab0bb234493d501)
(br 85
(k 9 19 0x358c507d11317f4cc819671663588191341c13a808819762e689a6a3147aa664544acf71dc206ab8f526d2f25c31487024ccd1cc236548c513c4cc9d1166b835c498a596326c8189ea269798e115256103276528b7a8a4547aa024b846d0135c3d4c7034a36304890d712e22cc517c314448528f52c60c2668871734ecf709741c2368397620227a4ccbb27e8988091619622cd723c1ac31c81a021829989106b0428e659d3314540c8a92727444c8da8e3144cc8d90324c4f44791b22c46c4ad272ae28e8988f2121227a9765f85982ed131dc58c49c4bace5cd2f10612e31c9b0f52262ec8f13f24e40c5d97e1ea1769da6e2e6166b3aae0ce2fc4ed3746c19a5252f13a44c9d94b24e0e68d9ae23620c1aea58e613b48cbb13b40c89a0e0398850fa99899a961ae24c4b87346ca917312e0814346b94926e9992313344c9d08992e9388989d40c21a529450b33d4939ee6599e2e646c4783145b0d212e498499ee2523147b90a548c1022d4744c5bd3b2ecef)
(br 89
(k 7 12 0x21c479ee08523c7d4a44f4913d4f70f7454102236a49ee24cc525c40421c8ca4e51450c999ea4b89394a7b84799e3385fa4a8d94a5148099e28a9486ba2a25c0993d423c8d25c428a53dc7307710a212478f72360e24049709708f12e214f724ccd01f4f72524998210252411e408ee29e44c4890924c24c92a5a0ee2ae5f94a0a533c478871010c54f4971374553b08f3d4bb)
(k 9 18 0x59c21a9d98a4b8731160ef3d48d8870ee2521eaa191b33c1c420ccf1262764ba1a0923d49697e13325d3711b40cbb08733410321c8097e17e4488b0bf24c4d88f31ca51820e6126458f703b8c20e6184bf0774bc086658d224c4353b25c4dd03035a4a24cc708714a0c2a284199e20e33849825d1319d2f08721212e21ca3a266084b5131260d29d91e5d93a0d7236478870399ae1ae40c9d24c09d4cc7324e4d8515292024588084e8e633c275270692262349b25c7a8a504993627e40c4b84789346ccf33428a3d44da2a4a423c398f508f44c23c8308312d48ca19366783d48f10e19a4489d13622c4c8a5404c72b446451424c911091f440462a2611e44c3dc7312606123c9d2065292e2264ecbb08991e4389d9133bc21251408f32c6912f40c9d0a29026292e24c7793624e4049b90314751427444c8f13699852a520d2214c522a1272149688aa06226479765f842840457102919166593309b1cc8981cc8b2fc0f7266398632944883481cc6929472880a8a8485cca186b4eccd2264785f89291e5d9030ef14540c40d131360fa2043994508144c818528a2a264699608a1961cca51433942b5151a4970a519a05b2949d94523c629131364999e2262943dc50d3d4ec4d834a9210627444ccf1ee404850669454046791540c29e4648990723c4d9266389484794f0e627a5f89e99640c18434a2a4e8638bf10324c26c479964ed0108f00cc8f1cccb20613a24c6708f2fd330a19961164b49b0968e60e6658670b64784592622a8199e11613d1361a48b17e418a7a3628a8989f9264ccc535ca9))))
(br 151
(br 128
(k 9 18 0x29c4ec971ea10928a3d54302757321a5793b0d64b8cd176538ab17eb3826aa48b9a9a579ae9984642ec4daaa11ea1a66b1831c23c999527a89709ba761ae9995e16d35d49057a56ab82123b95641c274d70ab31c12e7a97e0cf31c3d4970a11ea999362124ec7a85f2b25541324487735ca782b93326c1dc565332fc6795eb98e62d214a2aea28abad2868ab94510aac8534c74642d25789f98e12ea28b8a66312aba7a2665144f5572ec2b2998f54d5130529131ae428771420e60971cc479433dcf508f0b891a2147314e1ea2b45088525ccd14927660855ca508d2844b9760a51322347311e4a45549a91514a8695e598449352b21eaa48ab13653419a9b84dc9b53d2105f8a7564b4877136a2a061211f43d450d6d4a42e63ea6a21aaa87b8bb12b43d4509d2b49e81f52b46c484be9350bb0c752d0d31a0ab62d3d1a1514314a28af1ea948a7a36a685f8b99492aa6b846a8617e8993d4cc58c9f93329631c478aca523151912b0ab2bc314a689494d294a2a1255431c2b8549565548d9ea1561dca18a733431cab8ab9595148c9351454351325c93)
(k 9 18 0x49a1244ca1a7a27a495491454e4226bea662865745254514314a4284998a494514a693d3d52907493a4644f4bb0af3dc4f50909314549529129454c11390a10754a44683a912274c119e3145248c959252998610f7252388424c10e54a481129455b118d1754f45245542bd395f45549cb1229274b424542745d8f756427a305892b284899a32488558c52de2da44c8a96f1c41c52b0714f4a783150d28423629d1b2cc51459a5626ab9a7a40ca19552da3a857a5a4e4c693d1774d53318aa489e88da761228a85293a15eac89ca9e314899d216729a21a5156d4cca1a122ce14f0915bd132869e87289e9492ac2eaa4a1a99a320a4a56424b30b313d3d484ae6272b187790d4cca18a79430752cc1d48127a315193dc53c5cd4b0a14ac1323e88511e1424b96610a2ed430f507d2848a8c528a394930a14cc49472982142292a28499ae1422b4214a92867a90294ae215e26a09d922a4847ab2579450af424292c4859ae2564f51432664da7a2264cc5253d2742bd15344524395291293144dc26a678e623299ade26e35c5753b143565151193dd21))
(br 70
(br 196
(k 8 16 0x7284ea8a3d427486a6a08f274bf2a4cf21219e578f55cc35c848910a93d4a713b2ec46c67884976236578c12cc0d29094519a3d4ac8939d29185d847957584a2a260ea4ac31d3519a29e8d8f51550ce84895a8a4e4934f424a90890848d1b4949cb1a1969d92b2bc4889586949c4350918251420cd72064e848ca718e2ec35c84945274224a792346c2ec848849ea18ea28539ae17e2ec9d1824182ecc744d3d51c27649d3d13b24e9089ea122924d4f521a2121de9e84e95e959ee0c15642e229c579ae3347a84089a8a293b46d712442cd27046cd74ac6109d902c0a9219a909394544f44f5610f515509e91e7a86ba9a16629d151154353b27e8d89d91b2c29081246095e35d3509d9134348489e9ea958246aa833a6a11e8a95e26a6b90927501)
(k 9 18 0xb0a422aac0852892b1a9c94522a09d51ca29155a44850915511321290a0224ea48848d70a915e40ccf04e9ae998c11571ea5249c9452065d8c09393dc35c35cab9495547a9451d24ad015344fc49450d4516f2bc275131ea9e835d451ea8a846d212127b8aa8a69154fca484789d29e9e88aa5643443d4540443411e2fca1a924ad4510d2bc19c3a48f44c485094cd7113d1d21824e91506b9131035157108195e15e6b94558429e65889a8ac089b9ea8089ead22661228a90119a49c13a87a8a2022ecf514b53d491151ee9ca6a31a14221268a7a18e4dd2113a24e3d515084a4627a9989ea421ea0e94f54f2128d8b7933057a424cc84a3639853d1b40444c7a98e2b22027aa2a24644c8092b2125248a93a2124550d5c47aac289a7a29e7490909394abe90d22a24eae8bea922e21615c5214946147293d22a9c89e8659812668994919a13a485271013d53509bb025846389ba422424e8455212c24782eca715e21474915405591a44849395912722aa482ec4ea428990111b24a669093042742242bc9d51c678485374048d8aca2a28e63a06d685993b0b358c0af4d44354519a3d54910d4244dd39242998a784ea6a42423d390af4ac2750d3dc24e4dc63a92292608d10245452aa61d81145344608c0a46ac9950a49ae42460854a723454d0a519a65484a4204295ec086b8b0a76528b091b244ac8615495142924791b242668f55c53d0568a2ab210d11e6b8869962fc32d2b5c415e538f70e651440848976c0a9211e28666a4209135c4dd2128a9ca2a137246ac823c52ab2909951594541822ed592566554509d8a7ade52ca192b2661eab0a7a2c2a488aa1a1552969d826c59a668788797e09b43c5fa56a288d88f0a5585215c455c4dd0d0c1484294e928a4ad4d0274af15c13c4b9151ae8685789b8fa564a28e615e43838867176196548818672745694a3d53540577))
(br 187
(br 43
(k 9 19 0xa48528894e484857ac22e2564a48a4a8ad082bd0d1d22929395912b25a8493a0d74dd214cc23c6b85f9ae2fd3324e2668485488f1de2fc930a7ae624caf27432c9989cae6a183993322446c292b38b0ae699857a866784ad3309350cbb1211392ed2307315e26e0baa288f1825d96611b2bc1024b9664dc5252b0b352c32c3392611e224ac8814cc5643352128a9194e9e835c599594f4919033144e435d2119a13a11e54850d2729c1e4cd1761ae60a922e27a8908890e2292b88ac98234435d392bd15109090a8648c8f0a792b1d4628479ea04891e7a8931422bd3d2cc266848a1a4e5242acb09ea21253d2b32c50c2cd2729e55c8d857a5648cef3dc514b7852945296565332922b24ad1527e28a454aca6e48c1ea8d884a5652c3d49316611ea18b98b8a36998959595142365cd4d4dd3d13f1094f4578a189324640d4f1094cc5653713726646c5cc732066ba421962bc19c0aa1f4892bc5483e9822064e9ae1962bc9703594a26632c97126284f54d501)
(k 9 17 0x14f29658c9b867867a362426045398e2ec8d94b28a3d4604cf5c43d55950c61c6b88f6259312b5cc1d49093546c1149aa960a142423d21232ca829c8f13532c958a7a36b88272b0945236b8a865649302748b19a09123c5095e1122844098e1d28d94e1894e4a19762e262a469e814e3a438b029c8498bb0a915e0ce5388f24440c8152452423ca19ae08f2bc894851511b21e50c1ac3b93d2bc112538af1364b8448775bc4ec95830ade398a188f2ec1cc439350a51dc0c71848f05793a3b8bb5bc5649e82bc8f22423c7d13615e4385d8ee53a462b2484398a2a7667832c9717e35c2748713f0ee10e5f94e2864d832c6b2bc67a0613d2c25f4869494ec17e959595148c89da424fc2ec5784b99ea18308f51611569ea6a49a020ef09732c53c6591e29e236358b99de9e87799e398478ef29c23c0cca750c09714a33d4323c3bca108f53c23c57996196958a18ef1963581d4a194522a3d48f05b32ca718c11ea18478aa8f528a2949aa9e9e88d9960be14e9ea562aa1844f48f3bc4e4908cb3944e49699e499ee12e5cc9b94312b09d1221dccb2869a8498bf35c2c26599e19655ca1865ab24dc8d95e21e4d8292202ac93ab094526e4344851b102538a285da6e43c3d4b394510150c9716757440887ae64784349b9491ea65823c971763b88690f26c4dcb395e15ea184b88495e9584e49bac2484cf135272524d708927e0c6075464524f51122591e49c21a3384b91e678ab8671dca75f42bc14927a878af584d706ba1ab392b2865644b486a1226a668524a593d35d6f0a1a424f51b09ea02524bf84d8a717e86887a5650d455c533))
(k 9 17 0x2b24848994921a9d94527e28a9c8ba92526a2147a8e6225730ad29c2a45097604ea1248475085114a289d9ca2367a87486b93a9a9260a12bc2bd3b12226c284cd1ea918ac85484794262c424afaaa5da269e80ea8492651414284a761d2938659ae4d40bf2a58d08f4f43a885047a7a1dc9105791e2048d8c72241124f45d0ea5084492311e11e9093a5d841850a4640c284771610ee40820d250ea9082a88312548c4990309d1d419d3518415531c4e8ea15e928a4a6a2927aa7a53890840a8a242275251ea11224230881214204275212b4149495612a42c235c6121a11e448ea10a3d47289d1192723a92267a8e0450911740ba959255c415a87a6aa4841c9e9ae908488539129ca2a0479554f4358774ec1ea478479733bca59262aa29c4794f1353d48cac613b46c4991932c29c499730a10e657a561961ea7788f0a71562a5090ef4ac83057a56464464ef48cf711309d2144842153d2aa4352322a3d4152428568a93d435c5551b4544549d1215f45550d4ec44c848f521a53d2b0d71562a431cad0af43432c6b9572b21ae4ad3b2742fcf54d501)))))))
(br 119
(br 97
(k 9 20 0x2ae06756cc50a196225a4ea521612464e9451629e84f848c812751f0465452c49487a8ae1d4c10ab0bf2740ce3449093a21448a7a143395291822ae0c528e45a765884f5430c113a9d89b29d2710d1450c39ea94a9647ccd145252398538949822764e8b10ab96f2564994527a4a4296ab81ac672ae9d85b8b62ae4f4ba8a14ac2ae5b97e4e8538a50ea24c9113d13a5147a82d8ea14e9598239a660b708c8c22149e83388f28e31549584214339a210e508b127427427442a56948a2847a3227a0ce999191324e9221222845899a12b13c338b112b4a44e98287824c3992714e3150d11e0668ea20e464b14348f93d0a714a9e8b123e214830851ac3a84192643c9191e11e10a9e98a9d827a39841923484215194ec16c47a4e4e8a484e8e69588496d0b98b64ad5b24e24e57c95a860ce21c95a46948a190d10d2c43985088c8e92c48f22c11e428a120e14209e4e48f08f244b1157274ab2bc3344ecbda4261c0c11572ad6928a9da7a08f2b22c53b43c51ca184194355c4ed670a1a7a4bd7b49c50c50ca2a7a23287987090a8eafb060ab484a0816960d6718a156a0a7a434835bc23c2bea1919484a49832da59c66ac61192924bc9ca7aa98b786b08f2ac1ad190d150d1f0af0b13d44f5610c157c5ec60a0e9488392f11e11ea195f56c1dc8394305d29c4f86696e15610a3ba5e958bd8a0a1a2b2295192721362445284795e274504b126a9e8b897d13d2beac9390a4a7aa08ba28a11e424a1a1e668408770b720c20d2908157c5c8304830349067291e9092f4cc0ce4586b08f1192741ac4e85d2bc27aa089d23233883a7243483136106434478ee27c1b427a478ba2ae3b90d0774e4274b78c527cab07710227c2bc9d0812ac5b17b05d4f48f85089d09d27c27cb911c55c1ac9f2ad5f44cbb)
(br 93
(br 137
(k 9 17 0x9b14222c23c509062bc3384791e2844e8af0ce1dc5b16f13a4189b66c3d423c9b0e619c5788b2ae11e11e7a8beaae4bc9717d20c330bf2b24244954109749c23d2d25ea9815d830508f516c4cd2d10d47d9b12d23e4bd531331331ee5fabe0674cc9727c4cc2456f1ee14119c9092f25c274734ec2821eaa692f08f51ca1b3661c23c0da479ea605530a520c4942a49114a6c84198747c3d49716f07320e1454cc7b91e2d8b795311e2c44649d20d3b33c23cc389085891e4341a4584f50810e6928852a41cc9b20c11c9d0aba3227aa090909eac29084d46b1064353325cb70710cd09e4781a441c7d23c830770b123e04f1d52d25e47b0e172274868389165f89c8478b12825141150d0ae204830ea162458a08b125e2855f19c214848ac886a129989eaae13a8c8a0a424b82384790619c4e8508e61068696e4984789693e0e6a28ada5e4f449c9ea821674b423d6f14158c23cb6a4e282ab862a72188a291f14156c4e483a8e07510ac48b10711614e451d1954c56d4155c978b78f70b12827a95b0f51dc55d0723d9d013d3b5bc9c9272560e54e4a394d11f485571094bc55d4107a91e9ead20d241c4f52f4d4ab)
(br 141
(k 8 14 0xc28f52bd531274bc05d6252d25e4ccbf1553349284e8674d44cc276a993328ab383d48f53412229c8d2cc49d3518a9e850d3d0ab4f53b13b17e629350ab27a9395e0ab4ec9792707b9064b8bf29449c9b1332b6a2824ca2aae12e9d9250712146c892a9266a8210a0b34f41269da8629e4dc55ac64ccaf1362c62929b95529e668ab88f2e521020c9d8ba1b22c2528f51cca78934f42bcaa8ad94290899839a7a5f85a53d4bd0904b4af282a9857a864bc282529490a5285450a1145524514a48a12145799a27a27a5985fa8654c5854f49c29450820d3d2bd09023d6154c44828a5f8f71c48d0b48ba53c449621ee509ea0388b114252a9e2c2284589ea26c5c4508b125e4847d14516253cb9121424214cd24d29)
(k 9 15 0x58c9093d684838c53061262827b88f0932c4504b792e1eea98b192f4dc24d0f56c0f71ccb725e4dc4dcb7336908b10732ac978524ab3dd6316f25c2b67ba1e3589c886a820d25c4b3b062956f18951423d531569e8a08a095314a1cd3d058a8255ab212d2a68489cafa1564f4a7a8211ea49ee15e2345894114a9090613e25c2c48321e28e20ca295b12725c8793d12754c9b8c62823dc9092f24d4316b12918ca294333494a869da86578e27b89b0ab2dc9309d8f713b55c934bc17e286428b724c730a188c9627b94120c2324e4a09ee2b64dd2f58c09325c1124995e29c97a862dd3d0ab8b72bcb18c125e20c16e2aa4b8c62ac214930631dc2525b92f282554730b720cf715725e5f86691f13b5553d54d2b09708333c47c9f2cc2b28481cd090810f523c9d86296e2ea822e4a28a297143439883a6e5154105148d18cab98209243c41d6727c5c426c9393eb58879265f8aa8a516127a47d09047a122949ba8214a4f84f97206b27d3b48415e4ec8f12655c4244d96e11e5984997ea982824688908f172908a12bc16e579190af2144793e51455c55c4795ea98509711ea11a52a121ea14e23c7526a514949826689a8cd0a29350ee6086ca124ec9713b1cc1dc428d925a5f84b92657d2f06ca4e24e306728a5094ab29a95e1ca232948c13d42fc2cd5f2424642948326e3d5630830f546454c5b472a1a5154113d43d3b2c533)))
(br 89
(br 141
(k 8 16 0xa98aea489296150421a578d928653c931333142fc28aa08671494bcd90bf31474862a42ad89994e1414cc6c962073214498a78ad17e6c8588ce678a089d8af0a9242528f51741ea238850912bc97015d4925e488c11624843146795b5044854d53c49c314af1d2485230669b21d219aa09210ea429091412bc25e6c9ea39a7a2a4a28c119a25c29caf10a24d3d14158414ea2a9214536457a4a28a918494a12c22c4204588b70732ad573d419c5149796e2bc514831d22c2a986c8932c2a08b08d90b919c5798aa7a522a625e49c2442852f29a9689e9272344f5355241434f4a7a4e2fc4d56328aa082aea19ea2ae2e2a1a8a49c5147a92f52419a409611829e8a2a8294824caf484f7)
(k 9 17 0x2b616b52c4799f14361c5b9162b64ed6f0af162338504f508b2a4508538c52860ae338b630408f22ca72825784ec671566ca4e15e39854cd90e956c23c4589b29694a1e0813d4938c5856d43514b094122c0e616cf50b09ea458ac94528223ccd0c119c50d270459ea5b850972a583389487a8d9514b09162bc126408b6b584f4b717249c22c8f2acf70af0731ee25c9784b8af0e635825d2f16e35c9388f15ea9ab606b04b24e4b8578e623d5b23425c5793e25a364668f5182212678e64647a92f12c0964782daaea9855d531acf762c2a6399ae1b211e2da4e15235c0e654a5e3381ccc121218a86854c63c4b49c5b9ee0ae1ac6293e4ba961b216e19c53a1e21211e27c4088d3342826c8cf244364529523989785c96e2124649f25c25e1e4d930454c4795e9d88489695219a43c9318225c9b08c8f549c5c84b88c9822849b1530670b64788c93951486a7658a662b60912829e93314547d4b08d5bc47c6289f126ab89d8f50a9a7a16e15d331335bcd913d47c10a9989f11f434930bf314970cf1b22ac45a4e1532c215954ca09eaa591907356c50420c8112627c27c4b8e62d84b9720b13d49e84995a4785654508d434b08869615048b05496e0732dc43a822ae2b84591e2824b87a85691e5889f2acf70f710d1d41d44d91e31424c5ca7a11e434d92bd13))
(br 85
(k 9 15 0xf71391ee1cc7491f2bc1d2578578e60a154c54c54ca942454cb915e15ea09ee5b88493941c1ea5149e8e62e52f0f70b71165043dc8f09a8a93dd633d422cb901f4f71725b8e61ee3643dd2909d84f282b7a42091276aca7257a460c50f51522bc8f21a9192f49c1cc3dc931572bc1cd4b24e4b8398e902bd535245f86b92f504d916215b24c4198a06b2bc174448c6212504d72126c8b999e29c7308f48c498a08a0a4620cc504e9ae24c919d29e83654507342417e4bc731162a6418973d4224849260a99ea5dd3d48c2bd274a427ac0aa649c3495e24e3e89392206952563015e9d86b5053d2564a4a513b2425c8a494151459c59d491427a9ee8d8c48a398a2ae588a0a7a15c4991f15b2ae14555c9aa3e5bc4d4a0a4e4b84f54b2de398304d910a4f427a6c93954c4f88f93a3142c6d58d927aa088c89e93b564495411214d449d632725895e2322c20af4648f49c9682c48f48422c5788f4e42a49f0970c52bc4f4f55043983e8af09e95e15b2649e8eea083994127224c418bf54c4e4b10730d64f89093923d5713d2722144eca694527a5849caa612e2bc52cc1152a09212dc3a40e63496e4f5353dd13)
(k 8 16 0x4f47495e21c5c4bf0aa8f52bc4f46724c424514275094ccb706b8e91a4919332ee4bca7066a4214f2bd4128a3d4b10af112504a989d08717118cb104f0f52bc930f515e126669090b112629d4f0f54bcb709d15e29cd74a415b48d2d292172424274d7093125292b999a3984292e6784f4b723e27a958978b70668af97243497106358568b60b65f8d74cc18a47c1ad332e454c5893a2de1ac8f13b4342de55d0d26613219c9d11e2d95e27a5048f85890d2c24f4af1ae458428b92ae1cc8689191e19a2e4348765848b0a2a762847313a434478af93b1ac1ad530b928a274458918e625d2b2dc4ac2c4b093a54c24245972434bf0b70d6276a999e7b825cb710d05f8e60e64e96e99848827c4354124d331252725044643953924a478505554f44ccad9252b28696257824c7aa6649ccf26d13)))))
(br 123
(br 101
(br 88
(k 8 11 0x2364342ec2ec77067a8645a8a19e548a1833d4353c234a18548d153c8313b5640e6958ee0ee9995e20cb69292b2b98ac9412445042bd5950c56415c5146350c9987704799e5994a11628aa190e938a088f048a1a102ac8afa829a827286ae221aac9412940eeb3956152628ac840840b022aaa3a82364c48154bb4e422d19515130b6a862a57126615e95a52081152949434643041f42fc8b0f20e6609262454509995e204488a92ac4a49a95546cf5)
(br 160
(k 9 17 0x4b9661660c6548ab2442cd330fa10d2343e96e2449710a26a608bb063d45302398a28fa0735149a97626a558a290a4e89a8c11452344296628a16e4e8ab3142c29a952898314b70752cc33ca909d2ac204558b70ab12e62aea12b2664e84e8fa2cc48a8a8484992715612611e2ccab24423c890a5ade56c8d0912fc5d844c23c890894a4971565b9ea27e080a76394458ce0c26c85493a2448f08d9662f8598bb1ca438434a905f15c2a48f10e11e5592e13a286286939ca2865d89111b2265497e09711a2260faba91e5484d5130734cc77085176598235751454cc2a53b13b53c9309da961264b8c522c17349c452661762ad3b0f52023e9066794a13b03ea565590d0f51cc948aa85553d53c2ad2746d73018d1b2529596619e2424e43321249c25c2948311a1a24388f12c20c5d4734ec20c868910a54a43025ec8312221c9d072a9e478c6a182aca914a11e1065589e8831ac3ba761569c81a49d2c211e55a4e212398559ea9985489d02bac23b849d612ac23d3d0ab2c26788d0a3a6a3150d44caf)
(k 9 14 0x14293a962ac8690615e9085788a8e63d52b126b989d9351eac18514ad0e5284394aa95e0f55849a95228a33a7289e9ea0bf52d352ac2850d44c49c3d53b29e484a284848aae657a3627614e2865f8bb093a8646caf05cd27102a191b23c631560e61521cc4b86d102558a71271ea1ea728af0e647a6615e438184a522a4d42948d916394408849220e528652a8a08f232524a28b0902999352367a9261161b2598a292d23e17324c599434ad0913916627a33d432bc2944985f8ab51533026647ac24a41c4ab2a44489e849a8629659880a66529ea0f50f550c5291e21c2e61982d8c62acaf49c575dc4e4438434809594eca5086a562fa90890a860878c631241a768d890a4e1832e6302a1a9e9485bd3b1154a5591552769995e1661420ad106458b340411e50a72564a51226254509ab025641d24e84eaae908aca7a14214286a722e24054544c1295c45c53d2042043992227a514539a226a27a2864ed7146c2a4a28b891694a0226a4a5593d48d)))
(br 93
(br 137
(k 8 14 0x81224224ab1222e41649c9350b74848094227a404a914d27a242b89592124349a880a8a112634aa93d4e48d1211214ec9a849d015144852d12d4649c83e85595e4484649691e272958bf3141cc50cbf1561ad5f27c1720bf48ca3a8a2ad392be0aa2952d1454d4102969432728c8729351562945ca425885b8968b30d65797f0b747c3b85789e1664f8bf08312d27250cbf19f2de91896a3e232af84f96eab8968629451ea8490114d4e42de918c4a5ab897d09e95e1021ad2d1ea8c89c8f523e4ec2452d5648f54c2a64ecc50c51029689c93b0ce4e88f1120aa588b8881214628a54b54509f12155d5515b16e9a8428c08b72aea98ab08523c54c4793d3148685ba6a578938a9a5a11e27d450a531c1f4ab3d541)
(k 9 17 0x218cf50c25ea192656c1b4f52ce25a2aa23c29457afa53d4320c2829092f1ac3b827d4312e2aa2fa469062ac8792d29c20c0d6c389313920d4347c53c2fd63058c9320c126b197e43c58cab55c1dc4a4bf1561262fc12658a3210a96b26b58524934bc2bc5388f8d65b84385b93e2bc8f82b86312e2ac770be8ee9789313b11f10d53c2dca7b0a67caf09e4184197ea9858c6314912e2921f9572fc5045708321c24c554499068f92f09397e1cc15c9306b25c9f02b8bf1cc5fc3190e24d0f0c113e53a8605b61c5f91f21e0a527c55ca795343c41827c6b2fc4a49708117258453c710fc210504af21ea183197e17e2bc31c9315515ca087e0b62fc4b93e2a853c9710e2a68784b85b24d2f2cd2b14115b0b396647a7a14e11ead8b3a6a4ed0115b1ea27a57a3215d23c23c4f4f556c9687a8ada32ab97e19f2ae20c0e62a97e51c2fc5c94557421c938af23cf514e1672bc31ca290612624d472bc28a399065f83d4bf2ce2bc9f1672be338154bf5dc21e2bcb321c5384382d95e47b0214e33c41a76a185984ec2b14e4f83b8368c527c1b4a70fc4181582a96620c5385387e578578809292c251d572125f82bd392ba2e2ab82ccaf21e7a93b50c23459c832dd2b0bf11e13958c589562dc23c4d495ac650c9f0cd0c72cc478368d12e457d0918a18226a8087a9624190e0aa4a4af14513928ab78315454253b11915f4248147d230f50af2861433d443ca1a8a4ed531ac3d52329e28643c5592615316350caf2be18211e29257aa6242b18b88af28aa185054525a94a9e418a284b5452944a44a5612927a89484a52d53caf0af0733344a4f558c2ad272fc1494b4908c28c14a54f055d2929e4985c8a1126a494125aa285248514916f20caf1429381d52d12d4f49482b82e88714523c8d404404b13d4b317d2aa57c5c434a024b44f5211454a458d2f29d1b))
(br 89
(br 141
(k 7 17 0xa692914f05f2957712953ca484aca51f4c70e63044ba8a25e18e5c90e0959b2304a4a8ab189109592f514a6855c95a8a9489e8b197ea484a57153c36421ca788f27a49895a8aa099a1b2292364cf1422fd2703594f24c2346305f92d54c5717229e67867a4e57847846a924bc514a792f27a508b892230415c499a212d252a9ac22c410f54c49cab97e2bcbb92f4f42529ea8a15325e9e9431715151512f12f4a549404f5)
(br 149
(k 8 17 0x10d226294364cd14318c27ca294f21294866926252a08c112e7a94f09f44c27d2714d2aa1629a939129504cd07d0bf2123994f24eb088992705b07a92e2c4730f54a4555141d4a291314153c28527434b712914a1222344999a44c5704188b0b11dc334b72fc5389f10e25cab0a11a2584588b09165c839830543434af0f5139282515090ab58ca7a5e292424898a09ea2825785b8bf23e5042fb4e23e11a5f94f15c14115c438ab12610a5e12f2ac54c5790e16e4984bc1f942294571290b7604608d11293a45150923429457a822a82bc572c65043d48d03f07115c50d414241322bc5714e978ab10928217cb75ccc7)
(k 9 16 0x11e1414f4cf0732825b819eb3a321ea9e8ab8609ea3644b07314533c5c8c750c2dc58c4b47d4b055d5313d15c56d4131c3385147a89395ea183b8af56c2b6a18af55c2c46733c15cc595b23c2c2504ad9ea21c8f8b924e5b9161412ae1ea5057327a678a095b15b3d4ab97e27c46454d3d08f5044face2ee21d1f2ac62c3645f8b71cc33d6304b02dccd0bf5146b25e33c7309158d6b0972e433d2705dd732c211e50d8b33c4bd5b0cf59c8f83e8428e629449c49c7a91e11933d773342a625ebb9273649107325c608b60b58e65f8d6a585b86707a95205b23c4999a3044505f88f5dc938ae17e588478b71631dc2dd734bc085464cd27c4b91f2ac4343595e9982dd531532fc2fcb396208b2fc126ab8a9916282a198e15a668b22c4d90f53044b90d0f52045b23c1eaa091f1261d25896ea58669410f55c4a697d28619d9b04f4b72862a650463aaea58d616228a2c48b1451ac1226791f11f48c2e2aba961165faa6040a962d93eb584b855cb70ae45833c8d16c23e2fd4305b23c11e2d99e27e5149e96ea986388f05b2fc3645788f33d4156c2324e4bf10e25c9f84591e1020cd3d48f33c3d41cd572dc36456cbf09399e7a95f1574fc264264cf2dc25c8f504314464969ea4d42446712e5884886710a25c9f2ad13)))
(k 9 20 0x90972c59162aa95aae116296a29530ae2e54309928686828a399531352748b1554ac86ad623c10626a484972560be13c8fa961d88b08d14b086a969f886a3e2f857c4711a52c4f08312e5784e91914234425c1cd35404448399ea4f8d60a98aaac23991f22c4b4a2939116868459725f88f85790627627c3b23cb707496e2964b49a85b9532869d88d1ac27635a822765ac7490d15e2d99e0e947c08f2dc508a59722bc6b06b4ec23c458761992304795e2d83588e14216e2e53b1520865785b20c296358af4ac5ac9582d92b1c460816d532644797e6382bc15e27aa082f1ac314a2813d273d48f0a589e1614fc8f54cb71620448d62e6478ad27a5842502b1dc19c2dc830771f40ce2a52d2422969a8d6398479672664b49a87d04091ea09ea6787a93b07a99a2a48f06b31c9f44c0832dc1ac25ccf03599e1dc20cc719caba822fe20c3baa608319cb1153116152678578c15045891e8992f56c4bd1b0126238beaa6978e648c8988304bace25e1724089e0af1ac2f0399ea23835a260e65396e25e5fc9f0ee9589e863906121272ab8b744c3b816d2323c20c48cb70ee579330579060af1a4b725e1dd2b47c21258d5728a49c589412ae47d3d2565849693928a2443d4628a28fa4843050d5042143ead61450e6b689c94555c515412c423c7a84791611e6687327c9a822d410852a4b744c334514b724e08b0c14fc8f03d48f18c4196e2ae39a2624e99aa60ee1d24186083b95e2a44891e0a923ccd0e51822a4938cd59c2563e8e60669d239ad60991dc4189f13a1cc5048507311e27ccd0ac1621ea678e923c23c9f26a2c247c4a57311f252959670b156d570e9226a091607d0d2504939160fa23ca92dd23027a4e22c5c83599a28a3989a9272bc4f423d013d51b2fcab))))
(br 107
(br 129
(k 9 19 0x20c274a282b89f24c24cc716c2664fc8faee0e62bc6393e35843d77274638a2aee2cc4985f8639d246ab618e4f8b894d28ecd84984fc9310635ad617e44cc35fc234578b590617f20c9f26e30d3b14727e56c2cc419374ec61b265041771cc418b0a8213a5146394116d4b0a717129a80899a823142bc21d414545dd5b0a78c6a3813ea2a664985789354c9b14f21e9d89a89094151c4951f14b2022fd4509aa3e404a0a6e26e3989a97219e2bc2bd77282ad916a1822c4db1224c8c90108b10124d7704e84d91a8a89318956c24d1f059aee809d213a6188093944c2bca191306b33d4113f2d643c8f90e3382fc2d9260832fcc70499152661062da964f824c8115315224c9d09f126638d62b60c71ac4ec9d20caf05b2b66183155316115e4e84e97e22a639368383149b056d3722ca39152bc598808e920c0a7454cd1d205999aa0a029f85989b2025f82b659a7e1521166c89ba025f82794e4388089094b22ccf07330d1b080a9621c49422654a8a4d4909020e636443a6e26647c6c90122a6082b9692bc33c8a90113f1b24392146c1275052104fa42584485011e44fc8f89f30c17c16c3593e2bd130ad14e4848704695e24abe94d14a21ce9274cb)
(br 101
(k 9 18 0x10f24cad03c84f2044988704f1cc27ebb9165384088b26c1cc458752842249f1012323a41ac4289310e20c18629d3f0a743c998cf1cc43c5b24e408418408e61d287840a4e2c84ac73033cb715615abb8e62353324e3b88982b88f294478ad30c144b712653c23461a3ea591b08f49c3a4cf0911d28791606b0ac4293e4e82b4294c322c5cc7710f4cc21446c912cc2cc4685389494a618a48b36247913f10a13c9f0c318a2345b86195628414a2e90f05688ac4861a3618694852a9a4593509d15a2ac4d461a663b8508910c329a4d4a52cc244528458d6a0a7a11b4fc30c2d8b30e627d4b21c2be0c352d3f22c33c9fa8249d1336451c42589101047a1e535335dc4cd3b08d9660851cd3308d50c5d0934841cc5dd430408ae598234cf094a1e498830572cc43d331ac5dc4f0934854b14b0ba4f89e84581748f0848ce1cc6b07333d3d46c4cc90a4e0ce24239892827a7a4584589e9060cf22cb31264cc6b52d41080847a522c2c491a23650c4988da7e0a55c4515a14cd770b30929024e58920220207324c8d10f1822baeea58a193e13e908f20cf29628e1cd3f13349d410808d922c11e458ab4fd8910127d132a431228620c8b1a44a43988323422c2245d5045dc4cc731063b8a08808a7234b303ba6627427439827d332244cd8313b56c2a499a362cd410948a50e62e87909f1a5430c191520c59b129084889d07712213e4e88b16c266b98e618a2662d91e13e0e6a09560e6af8a093d4dd130aab125f4a692908a13a928275255044a444a6a0d629c4f89d112113274558ee5285989d8ee27d153a4af)
(br 97
(k 9 14 0x2044551b10f0672042968d8e616ca723e0b619c4f92628a40452d1f22c2765250f23622686843c2f902398a592b27c46c27c8d86e47c4788f8b713d1cc42a7e11e3382769ea964a50f0bf49c8b2741064782ac8107713c509564f8339669788d91e0b713c5997e998e61569f84f4a58929351cd1b0b350c3588c8b323627486a7614229c27a5687820429d2f2263387749c272a18bf1434fc8984993f2dc2043989596e43c2044f17e24a47a961472648795b14b23c9fa3627646c9f91319c8b36447c5057b2924790f4f420d2120e13d2421169cb1611e43d7b18756c27c87a76a1847c47c8b11927c4f49b11543c24d5f50c1ac8f52c13d5bc574b4a2a2e6ad855a3e9d855aa626c0d65689b1eaa5a5e0e627c8785388710a2752f14113a3589789798258479052c6256f3652f28e4557503f3a426c55a0e9589784791508f40423cd910143c5d12f4351b02748f1264e497a7a0ab4bca588f36423c6ca8e27a50d1f44cc7)
(br 137
(k 8 14 0x3643647329615e2d8670af22c4e51f08d14b15c2bc734040a097e5b89fa864596f13f2962d8458ce1530a90cc6b08f3122d854c86952a084188527c2e4869164acaf24c22d27021d4125e6c86c88b2562b823cd90d9106578469532fc2a690a0215b3642a5012725bd2f13527c9313909f11a296a982da5e2965f9268f98e15227c9e89798e4f92f2a60ee27d6314d2a658cc70e916c48b5620ea58d589f2729984189f03b95ed5a4e12f6ac404a098e33827ead94723e3a456d410ce12857b1227c8b1010c7364678ada7e0cf0854053f1b25786c89e95e2424d49d0a933c4049f5bc5142a52d15e17f2fa152b097527aa09814d45048509d27d331ccab)
(k 9 17 0x17e25e4298e15e21c3bac64984f5730579094bcc70d954cb18e628224cb709793a4b4b1a960c3926a591649c2fc2a68389e8775044f95e99815e97a5229647c8b1394f48780dcb7049a5e6389f08fac65bcaf09e96e18297a1e49cd90c111611a6389795e49c4f94e1754bc4bc5095e3042bc9f45410a6c8f24846686c97e0fc33416eb79b26786089f0f533c2ac2ac9f19e6ca5e1423044f4d919c2ac7a8851220bf3d4968a12a53f1cc1ea3982dd9b14956c5254b4bca9a1e28209326c234868b69784dc9b50c958a689388d106948b92a6b595e9996625e10a639270878b625e6384bd0d15e2e44fa662ac0774bd0d10f204558ce5983390621e45a761b229c1771a48b1212a43d490a1214b2b62bd2f14e25e67ac63984e8ad91615e39820d63073214579522c640a82177282668a08894841a4678af11e1753d18c27a4793f17e4ac5785791228e2b64498e1168681025cd3d33c36433caf25ead90127e1252a47aade39aa627a25e4e8274811cc09e4099a2c25782bc7317e1062786711e54a660c13d43d4a988331c2a622443ca73d48b04084198ea490a13a28620cc72841cc948c514e33c63a5a129073404538c522c5581d50125210a6791518caf13304099e284214690853d415d151cc0af33c1149d1cc3388f2ac4385588720c3349083492d242678bb94e319524d8584678488a7524848a9a425040e6678630a715d4f4f425e9e853a66504428c21494f46781ccaf5040ae53a423a84bc15ca111a2bca74a4214214e904bc731acf50832bc51457a820994bc4694e808468979ea0e64294108d142638538488ea57a2a1162bc39857043aa6668a7a96296116ba8af29e20266a8207a85fa8aa9848a822e8a995a122428a994110652a7a13d29e3381749910e292488e6156a08808a710e204a08398af2446b4bcd92cd1b)))))
(br 129
(br 103
(k 9 18 0x4e419cbb276898274a29062ac464a759c12150d6128a46ccb055ac2106a182ce4197624c5597254c8da0e24244c58857a72524c50a491a2c43342fd611a22c5251662fc589ea1262cc1ad4344c44caf1433343353b0cd48c3351b504106a08c7236584a988d96696820c2bc850e62824988b50c10a5cace116214b30b931449ccb4844841cc529130b162459d4119aa28c4889a82b0819d590671a4b909d09d1a4c705786b50d534655b05b4b0a269c94525a16144c5856719aa08b3913166908274bb196a1862c89943504f50f552424e5f8b68a0ac2898275135f427cb90b38c544ca1a8a28a668b895928a588838c554d194cc2e45242c457a4aac8a08a70af41c59a765141622e5252442444690733405788512e55ace166a79435040ad2cccd13f2fc3ca927aa2a11614914a53ca1a6aa29271350398ce25cab44c19c459761566688389fa265781cd1358428a6682fccd5045d5271452951b14315646d53052c6b083176a1a6a2cc91859a4e20e0d6a1a5e63a022424644849d1193d45784896d14525e5288b0bb23222cf515725e668a495e558529492422a69688ca8a15d494a48acada312a2a722929a97213923452c8993e08344d2106b33450d530b98d619a44cab0ab52d2f31d1f)
(br 101
(k 9 16 0x51c4d4f529c4f84f8d92269988909f12221c8797618662827d4b12514e588a0a2608944c970a71762c44f90ea291f04ba8a17e464585252726c854a2a398af1590be1224f90f10107d44cbf08d1ca578404af28ea7844c970c3484748898a39d24f8a38bb21c13e9997e31207d4d50129c4949a8c30e96255b49c2942021a28f91929cc30c30a527c6b060d412664f91f1868983e96214a26680830d3344c5648098914126a99a4e2264548f88aa4a4697ea28a791513e2264653314508ca668998614144d3505293e28e50caf484143465470bb48430d330c53a427c27c57a2629c484790a53a50149d7d274504395392320ae0d62ec4584cc7d11615a8fb064f86344c5048993628e0ce8991553c5040eea791a4696250453d3525a2b85d8b15a547046b06998b4a3e2fa8a84d5152b63995e13e2c451d410574cc5042b4bf16227d153d537056d692022828a95e08d53ca704b11a514bf056d4153c6194a24a4d48a9ea20215ea3a4e8d82428993e2322426289c95e6194108d95e5882846293944c9084f13f25c3a4505130772c4af1711d2504525352ce5fa660bf4647a9252266c82825f9ea2ce5794545452c564a2a8e13a3042c23b95e9989a889a8a9f8a39212ce15e2fd3327e5144cc5f9475052740444c4f8af14518b5a4bf98613e2bd3747cab)
(k 9 19 0x1424d8e914e24c2cc2942249b12e5d8570bb24c2946c9211d428a2b8871264e8a72fc4b50f15e14309f464a71564dc3349097617689a8e13958c2ec908ea15627ca70539262941a2578d613944cab12d142484bb22421c2324084f942b1879135304d90909725641062ec55a428985595e4ea3e23653c0e94ed390e952453d210bf13b4844ed2f5a4af1071071d2a791f0a3a425cab20e22b40d64d8ab126578a0a366685f93713aa285642fca1a829291f0b49369b811a358b35052f3d5150a529a0cea292323e08349d4309b05290e24c5594f58c4e83d4a2a5e33829e5f99a8d82ad2f236578554cd48c2ec5785d97e176418579662ad275041ea3345654b28eaa94914150c5a5450af47c1ea21d4128a9ba2a15e2b653d27041a4ea18ac8a9a269ba4212613e24cf51131f4264b30979ea5585586b21c29c2ac6b1665292706709d44cbb12f1131acaf4d5010ab15f17c9f84e956568d68f8a72c22267a82ad1f1dc1ccb31364f90f13323e54ca285897213e1cc9d2fc29c4d44e97ead85d83165f829d8b27d5713f28a25d1f27444c4d49c8359768f98e26628a5f81ac9d1662bd5b1cc3f1130b311313a3593e43c4388098e18e4d96715e0a3a1eb394e13a2e4af8c756c670f513528a156515674042ac202a0a6624c9ca2620258826d012ec628a4880a8259c9c9253644945fa2a0770af17ea98a728a31c2bc6b10e2e8558a5aa6296a281dd4d29224aa5b164f81424289f14e514489561a263a720a72b2689768fa5e20259c12d3d5490af07312e22cbf0bf26d25202ada3610e25c5784eac213a4d89c94912d56cc70c703b18e0765392e11c11c6b2469d84d9720672e44e88a98e18e21c35a3e2bcbb0afac64ed1b09f176314314af03b95e13a4f84e97e13a2bcc54cc4d4a39620999eaa083ea4212e9a87a90e808a4a2a18b2a65cd5947cab41cc3)))
(br 131
(br 101
(k 9 16 0xce13d19c43a9e0e6678bf1672c4869ea5542797e3047323e9998704192353c67884a6644d6f02828d92921a5f8e61dc2368499e10243aae19e29226e4f45fa1219e9da3618289a9601f95213c44c18ca92fc730ce13a3b87a90907330ca70c321d3f13e10952c46c46c4244f4f552c931a43d47313b4cc4042324e8b09263149f44c1eaa587a89f4cc2c24989f89f2ad1308312924c99a362964fc2ac8691b27a99a76a080d2998933d42751307d3048d04ac9d09d2ad130ab256b795b23e0bf2744f8c115947d330ab13f27486a761294245f93b46cc325c2de9187309311a17ea084d93e2c5331490bf4251b13723e9d85bc9093d26e9184852319e8da9e09d266b087326e29eb7a265d81ca4184f92e5dc10627cab3d446a6611a8d8234f52363994f02dcb113e1624e9061068d89e899906559374ec46cad82c420c8d46c5fae6162958c60a9504504468bf0770771f4b10631e4438a090a4e85053b16f5650d08d13e55d2905d17e2c4439561569ca461ea2ce9d95909f234122868872423b93d30c30c27c3b8a91761cc691235bc29a998b6a7e584ac899a820c54f499aae558348730734cc55899a8227d3744caf)
(k 9 15 0x4244282ce55854936365130ab33415666a36398358ab89f042a26226448ee24c55c8993b09f1352c53320c1cc6b2ac3343147286b1d28990d13350c9b039a9e334434749568d95e1370bf08516717ead956998e60fa3348d84b4ab15eb38c60cd46d430b38e64dc1cd434ec2fc9309ea76276a084ecb117eb189da864184d963252ac9012322769c9625743d5611430b159c55c4796353c3d53b504504394f50b14ed3d16721250d2109109f1cc4099a91858cb915b30e4b56105fac259d3308f4dc584ab1390acada1eaa689126a5889191a4bc49ade8997620229ebb8a69832869e8bba2a2ee9489291525248d5311550433c285811013d46049d13d13a96815ca0a02ab85b89c97d15b2dccf03596e6c86c8cf4ec1d49eade1b250854d211234f49584f4694d42a54113f4bd0124d130e512f2462829ea7611f27a9594a52c2fd591231232045093b3344f44553b17e3351b024c578d60af28235a7a27c54ccd4acf512d0930d680874a7e55c54c979575bc4d4a10af1572853d44cab0cf0cd276b189d92f11527c5fa8612f58d2b12124c2b28488491b3343353b48c1262dc4f07e13d55cb184b45756cbf19e17e558a79570cf56cb786c8bf24c8091e27d132ec2b22d884976136b184daf6035b0e5d97b4bc47c47c972bead836450b0e358ab4bc2c697a3e1432aa9788f23e9e8a48509026689e850881454e94ec5bcaf84195e10a2344d8813342924e53d135404790558d629c498974bc24ce94ac15e4fc8a8ba57c3350d46c4bc204d90970d92149d12627c9c89c95708f5bc4f9768989e84f4670f25289493e15b5d45393927a5782850127aaa8948bb2144f51f05d0f23352509eab22b2ad93b4d52330cc7))
(k 8 14 0x9d25e998a285ba664bd5b26e15ea186b27602154915b4a5452124da3609e94326c588e917e8d850cbb2ce1dd2322c21a3a51b11b2fc9308aa5e50c59c9d95317355c22c5d93b50c4a4a9ab62e24ec4ed5b286588a1a8a918ad94552c16c2fa4d8868ee4084c8911cc1ccaf5c52f13b17126c578bb23456c9d8ce0af26c5d93e0f519a2d8bb13658a660b88e92353b1534242fca184ed3d2354516218a4d4a2a5e8d96626624c8d8a1b3613315e2cc49aee848408bba6e7a8468c48b3a7a918b0a869381a452d451e42029493713a5f8e927c166468c50598732bce91491d2435890e921a50c9bab213e3a54b4ec26c5d8c192322c4e84485d9361364e8808fa938910314a522d3b13b24626a3995e081464f52c4cb))))))))
(br 109
(br 145
(br 123
(br 131
(k 7 11 0xa90faae8ae952678ef5045944c83e8978ee25a4f84f87d2ca43a82938949210bb12231ca529c2841824c8a10a129d5d3345944ed35344139594a11754b42846152d12129c5494a15d294c29650c294a27d294ec27c47aaa28e5742ed6f2a60a94ecab09d284c54244a42724a4a75e429ca31350a14e55d0979522f29c9a207312f28c5595215253a1216216251a8207d27c398a713d0a926e282b78d2478c3a522528d85083e91e29cab2ecf5)
(k 9 18 0x668af04ca8246c9c9292c27a880a120ea27c53858840a8220c398990cf28c0fa6693e0ea578a294e7a8774641ea9e880a122522043da322ac42419a9c92927e212a087710a8c9550991a29e91e17715e8091924e8d857951034a7a57d0113e09dae28d8b8a12aa857847a7e8c94eb380a54eca717c29d2f12733c25231d011ea4f82748c99e27633cc70c74fc538668f52124649f20c2426389d14146caf0eb0a12942ee8d9592bc9f92f0a2a2a564505293d41f44544c9413d45296d1411a25753b2b228266a021164f8bb3d421cd10f5176344750531a4594a127625e2a63a85494a28caf18a515090b78688992bc4f828d6f2ba27d813aca28b2a12132504574bb15d28a5885895e15e2ed093d51923d4303d50127ca0827cf54641dc3d55d2829787a87310e6882ad1922a344af0b314621c1765984398a4a42ec5f27c51c598ab252578578979321324f8a325253814a538c527c5185f20d090770b28ee2aea2a123450f4ac14e5783ac4c84c9ea1ea15e478eea08298a0a864e497856a8a6889093925253a2a2cc4bc49caf0c783495e2c45752f3acb1875a8a4782ec518b0a664788b01ccb11762bc8f504f516529c23c539668c88c827a4bc519d6514528f5574a683d55d4644f56723c5993513b4851b4dc2842329494e0b9ab28ca661611628c8c1142ae8464ba93d25650caa9352bc9693b544464d10a69ea9c819a47a7a26e5785793b50c5991906691e2bcf550426e15e9e868a862844f4505434ecb1a3649d2113d43cef))
(br 119
(k 8 17 0xa90733344591b1d60cd46c878a91d6c0899899aa21330f650492890a7a10a4f91249d2911b2524349394e28e435372361534a45733419a9ba7a19c3b86690d29c14e928ab2a4494949554e4295272c4af19e152112505291662bc61875061a4210730c93a521869993a16f0ce3b89f28641c8d88d85783ba66a390723cb10869292bca190713d13d484a8929045aee58a3653845834a360a922d2707306946ccd33d3b087893a369e95128e4cc31452a521d42a24a47311621e9f845a8e1295852719e24e8d84da664e846c9d2667584592729c49c46ca710d4ccaf4b42bc8d88c9270af4cc8d93d2c446422c579622a6514b896146d2908b33cf5)
(br 131
(br 103
(k 8 18 0x13d282101132494c712f5bc31cab4b449427cd143c6586580fa3386297928ccb504204990cb34421a5194e2ca34828ca7081312b090627c4d8ab252264518c726aa08d14b42941a48714e10a4daae0a508115a43a8281a4e2c246c4dc4789d14331c1cc47a3608a4182ac818e916256565232868a72944dc40d4121c30e11e214ab14e528b14a489a76086a769290310310a4c88694e66849c5185050d2ec574c714146c504b2a529d8558b3851a82244b090d24252852d6149423cc54b428c28ca521e24429d1b32d09066a0615a2de5854b13d574504588ab11c2c9462824241565748f58459ca0a524dcbb016247b0e5d88150cf5)
(br 93
(k 8 15 0x2128098e0638f52241ec870a724418e3b942af8be112244464b786921c18e3494218e8185387711a31c40c7a94610618e3b9422780f68d92929c3f25ea78252528731022748712510e51a1e10a4944293a244ab8b114e6185049d2422a54f061a26508b3863c831466190d4ec51c6288d29a252968538c54ec16f285651474b4751ca84828c8514e284cd0a69594b49c853a7a1862c5290ab504f523c57c55c9d95d0cd29c335251393d4689274dc58c628f514743c272a393557c96a8230c9090913b57487a02212214929355443044e89da1250d4f24eb0851c51d094ed0d05088c90a6184788142413a429091f430c1f5273d43d4a70428f523c449469493e28651c4a440494a362ac2a45891e58cf511b1ea9384e8f512224a5290a156424a0a2610654446c8740cbf)
(k 9 19 0x49c639031125f85190124e4f84f9252c41ec156638cd0c31563347a91e26c5f866a1e2a43d4479468080ea5091e11e3b84790e24e424948559965f93a28223c6894f0ee58ade0c328c5bc21ca317e1dc4309d1464798a146294548849560c343c9d1011863d4bf16218621e5f98a14630cab8ab08519c8d846ca33d42d91e1414045052927a252a896f21e1d44a4848c32fc1ea8d9272064384246194643c8f0b38a327c2368491e43c63a9acb8504505090a353c46d4326e1ea9aa0212753c3d54107d33413aa789f4252914f1275053d12703993e2fd093158315c30c3049d18a424508c325a19a428668a128253d6f28c13c30451827aca878f526c30d5723c5588785193b19a3d48f52c2a451816c9d9462147a91e338b792f18a2748484e88f43c588ee0b113c54c3046289d0a694a1e4f84f89d18a818948c32fc27611e50847a5a518f5206186338cb08f2ac3d4bf46d4709d0bf1528d84e93b15253d0308d0f510e0b117c94a9e1d8ae94b23640c5713a2123d4810509863d48f13721a9794610227a334848a52844a5211432123350131ca7)))
(br 135
(k 9 17 0x25a2bc15e99a4a153252b399e0ee18643a020cf1dd0d14721225a2525785889d30c186b3ac6928212968af51d0d09d1672bd3d1511864a4848848cf4354512949cbf1330a28ae30d572022769e830c8aa1a4f49282952521aa2a8e12922a94a7a27a8091e6187713ea388a95e33c84b1609d42414b274608a3494628c358451c84a1a08f19d3d59c2f24f5292724252732c08f2ec57a6611e2ec5fa5225251cb112d28a534c512905d8b14a5814f4515510c3ac262407d2bd290b3335712b215ea885ccbb1334b4284c5196136aba12928534a52ca05f94a615090a314a57a5a0ea0a923c5f89b29466a7a1332bd350c3a525c4a894d3150153c05198e4d8ae1dc28c599572ec1dc6397e1571dcaf01ccbb55c15ca321d2b08098e2c48a86397e13a4e43a468a2a204868c70a991e5844f49d21a5450151c1162fd4713e1cc9c98a2a24249a8a38c54e43149d054a723451504796253c62a7a2ae534a78b790e31c6194727a808ae0a892512f28a68aae4247704491e21a3ba8e272938ab8752fc27cab8af14a2748708f272424c72ec5441764e87334423413c9b1222750912d2763448707305321a4d83e897ace0e68695e2cc9933d13)
(br 137
(k 9 15 0x1352ae8a9272129793a424688ab11ea893f29e4f56f08aa1a14d4345c5151152ac244494a091e434b14bc49c485151155049d51c27459c8f1272ac15680a1a1271dc54c8f121435472ec5cc4bc4bd1512f12f2acbb34451d4f11614d4bd414dc58c212a3ade15f55c55cab2ec51c4c8ab956758c18578b108b344909095c419d41141212b293a08f2bcab08b3ad474fc22cac8758af0cf8b9aae55976a085bc8693951c9904e87d5e42ed0d1662a2a19a29b89e8a395613a8a89698a24286a4e5f822d2125e05faae11e284ab8909252fc850b793e53d3b51c5344f4ab4bcbb08914113a30851c60912184990ea242274c30c32ed1516f16f4242b8c192d50425a5549a93d2652f0ad13e4bd4f084a4225ea693d15750455c9faca45547021d1551c51d5730c0fa979091865da026381121664c82785526d0d0b18ee0fa4d95621caf10207d1361413451524e2b4af2744787a96f28625a25a5cc774bc4382bd2f4dc3d410e47ade1dc97a9e2864b497a4e5d813257a5e058c772de5789b9ea1515bc6716f5949fa5e23d671cc59ca789c8b289d5048092121410ab287d212348978979632ac504ad1dc4bc2a49b10650c2048091e24a56a5a0fa15a26c26c3b8fa9781f49b50caf31ccf)
(br 117
(k 8 16 0x14f0ee28e29a2649b11e2ed3708493a9584f451d1b13323cb7ace17718a92947202ab92b0ab8aea1840481ace55c948c52564388a8531568a9192bc2662c2429455951b11534e3b85045054545494959202ab88c92908f4048d9ea17613699a069b855d3308090622d3f17651c3ba9e15e0ee2ac8d8ae0ee5d86715f1769b88d84d9372ad474bc59c8d87a8ab4a44e87711b55c59d2d2069397e0b122a2064e8ab92f40449c949765f8534a2a5e9593e11e11e08951c3a97e13a959374a45c415e2ac4fa824948911e2525c49d0c34851512f2a625e22cbf0ee27a1dc2fc84ae61522fc5789f53d4704d8775045747d11655d370af25e55c4fa5628e2ac5081a93e4185091e8081843e9092fc4dc8f2ecc7)
(k 9 16 0x998ee54c6395e21c16257a4e19e13b31c4e9450cf2bd4f1574fc29e808484af434a2a5e0cf4348ca4e0a299e4fd4f14f31c93b1625e33ca293f15662cb0ae65385594d15d12f13b28ca722a638a68ab18e5149d89f1dc15e99a4e9b81ea5599e19ea2893a1a4dccb097ae628a15e978c753c0bb544808a2a6652a6e1151574053725e2acf509d0a74bcc304dcab4cc86a4e5f813aa794e10929d671530a70af585670a753d271061092bc25253a9e504cb16729e4f453ca723c4a429e9394329c5348f51c0a74f48c94f2860ce59a4e23d3f0545652bca69414dc14e1869495d58429d0928253c8709fa022ca94843a8e10e1293d4a728ea7853ac629e9b86293d2524cc7a8a71514bc3d5475142527a89d28a61819c7aa7e12514e51c9d17657a1229e29e21a4eaf250c50d830a915e2cc5587b5bc464949091a2306a09760f52a44a4bb15e2c2489091a253a4e5f86693b1292324049f93d26e20257884a5e5388c90613b2ec404af142b290325a1468089912119a9e822d474eca712d1422bd290cd06694e47906a78af85089d90923c40419a9094e454af51c2bd270a11092bd3f13b27e28e4789fa1249c8350c2ec25a438a7206938809272bc29d092fcc715715614aa288694309095d4dc31d4f2953b0bb424968b292728a2060ea21caf13b1192e2818af22d4f0a799a2bc84ae615e9b94e2765cc21d5703995e24a134870872154f0af0cd24e5149da829b9661164b421d0312710e40ca52125f853867043aae08b53ca714f4dc1f5632bc4eca09222c208b5053d25209150421c5394a8ca4e12719c29c8b0a52a5450538af53ca0927424cb33d1b)))))))
(br 151
(br 148
(br 131
(k 8 15 0x18649c256a090121a16324caeb4a2da286434618b1594a8a5a0b298e39897284a50668ae94ab285298614a508a712d085594930868a929484afa9d89d92d093204a485592642551151284d88b10934056506194a428ea152102b28a1a5a1d625c878b495d2a29d884858a1e27475aca4988497d2f2594a89426284fcae9414eca881f565075b429d9422a24fd49494060ae635c75ada4982da6098616d30d5128235d3b19a8a857c8f1562fc4d8970fa2941563683695aa085690224e664b116528450c30c9294633551127524f5)
(br 119
(k 7 13 0x27a849492e20a54257124c424a110a525a50932564f46a4bc8a14245f54917128242a8a050ada8494948424d19024c1e4cd6940932aeb9b4a2fcbb2950d09f21a0c114284a76276a491910a928a88cd0da2043dc66ae2102588408b1266548504f72a242825d5114f5c4bca3615633429ca9424f5)
(k 9 18 0x24e42415e25d6f26c730af31c5d827cc524c514bf4ac49d331462124782bc5093b25c2146724e0811acc730c59c5789d84999a27657862a1228a4249daae4b8b3a4e59880828d3b15e0ea99aca0c35bc999422562854516d1734b4930930932a44095112b284c50c32328a850a4a6b86b89daba334565254dc15e14e2bd3d59c51430ca294a424bf0628a5284202b295e6b859ca894e099102a48a110122429d5135c2645cd3d2fcf50a71272fc2cc478a497e5e4f50b35cc2825291518a10223c544893d4d74641260a331ccf1ea51c4b8b995e47831c931461664b8c38f65384b84b8e652cd70bb12e424294af1ea29c17ca89265fa9e17e2bc14a5f8a795e498b198e35c25c2bc9329c25ca30a10d71ea53c971092fc2ac53c972bc734ad1b06386b86389f24c1f4af06b09335c2bcb31464ba1215e5fa5615624e5f89713e23c304c715e8c8638b312d27a28aa48a79ea4acbf14929e2bca987b07325c518409666ba36758424ab0992124f84f56b2125788c9091ca16d424f528a2828a88c8868a924225a8c8a32942b45290a27a848464af1467285c5015142ca56451a02544a0971081424f553c3ac29e86839a32b29151533d451a6e478594a288da7a66866a761263e890a4e1432950915114359450ca51ca578a28a794a39533023d4f24cf508f15e2048a946538558a10af1422024649e92650c5194a2d65b4434cd2ba19a99829d010fa0faa09511425288093d4244ad455946644c8a4aa214e46c1f5492a4408a104ba0254454a1208129e4c850c8f425710890fa204848a5504f504094e232434959268a9ae0971453ac669261d43347590a12b3ace5081097214a1053c8494ab991b15a25caf042a7a52440840a8653c5b4ac94d29e8c852aa226629e4aca72c45c428d09284464464810faa09ea0af264544f5099505152ccf7)))
(br 103
(br 129
(k 8 14 0x14124a5284e84ba1a578cd0434af0a546ca74047a84c8bc8b494f5b49c90d3443592225d451f4638f52da28a3441dca5434132528639ea2148916d2b450c8697ea08578bc82aca8acac58acafa2a2a28b3a1aa0a4a2ce09321a579a210d15268a8e236a783d4af2b2514990890a5264c714f1674b42a4a7a6a34412ec58a928a28aa38b398e12e8da823ea0289828c3e890a4a3445faa62ec539252f24e4b68910d124aa9a261467a8cd2420ce93956080a265e42b525504538a0a2a484c70cd43507)
(br 137
(k 9 17 0xa3a2a28a18e8aa8253c5046391b29e808b88a3a8a4f431c314a94050909d15251caca661766889a95908a9591c49908aa82928299621475c4495411f410a3e9222e24950909fa822ea4c852a128083e8ba89aa1a4e47526e2b29288522a6895e0cd1528788789e09d21e398ce2829f8424ab17e2a4274ad25c2e299847a12504839762f225d1b0ab13a0fa23c4c94a2a4c704fd1b1672ec4ea8227e1024e9514945053d0994e4850499766881cc3695a24a3e8890991511127483e925465732363e8992ac2250d0992944d537504711251371594348c8fa588a796d2a21dc4d93d2828485e4c70c72faa08232b88fa8d8a88994dc5050d11b53c46c86a128088d83ea124881d43e9562da2443e93a43427492a126895eb284dd5902b5415148096f17b4dca90a954c5b551133212494e505d8c495eb39a2187236a09251674cc1dd0929e4e4504d14345bc43443cc52ce46d9713310d2bc4fd411652e68d89fa4a6b8479670674fc8791b61c53c1f51927a2b4c75c53b1510a08e62828d92727443c43cd70d1282938a0a3621e9b9522a21562026b8d113ab7840567272869270d72e68d8a78ba9a29b95e14f27c1025982a48114a0ee4e83b90a3eace0ee47868a0e2020f66886890a23d372ec1f42145bc991360fa5488f15a8088131d2d0ab0ad1664dc7304ca6e26eb78358b187d51c1f5370991631f4454d159c999565784d83e95e9382950924a156224184809432b54131cf5)
(k 9 21 0x574928a34dc2ccaf080a6e6681dd0d424066839a123baa659ace05899a9b9092664d880909109274bf1511192442449d0a5434495371512124082a553404d704253d51424c518538be11e298bf0bf1cd4f0852cc16666a6e16626a9b95e0e62e2122b28a5119292a88baa42504245350a7454af0730a511e548558af27451a5a26e0991cc59a020f628a29a7a25c404a3214d746c7a853d1b49ca184353b2c6276638a592612515d4ec3d466a92be97b10111552d7313b4dc5cd6f1414343d58b0b3ae62128698b58c5249b28c5244948aa760d7544848d143c2ad271273d42acc754c29c26eb194649c5f87a86752c5da86838a989ea360a546d0109694a8685d8a942430e9da42119212524454af5cc514669494342125289110d2bc93a5a2924f484aae0a9891282b994b46454d153d4b30d11660b33d51924249c57852a1aa188694f14f52c4ed630851264ec24d091eaa987aa86838a09190ab21ea8843541052a822a4a9a32282a188c91b53c61141202528eeb28c514b2a67a8491021524791b464a192715141c10227462a92878404af25a28249a1a4c8a08a0a1a43c53ca0a3214a5049693521ea88fa21a0855b5414842ac244a78ea3144e94503a95631457a1a15154d3d424d7066932504264a09493165b4d71414ec504f502c55346428d1b1665454f2421ea68a6e7b846d4114f092a9e2829ea124dc9392121aab82451909d28a9289aa3649d4911b28a49c9290a141122544d70f74244945297628693a5a0f721aba88689ea366292513d5143143150d1092364357518d494a286bafe9988daa29d84cd193d4ef)))
(br 157
(br 123
(k 8 16 0x9f11529e578a7a120b613e4842950d1ac5785388a8a726e5d83589f2bc530448a4a0e3450d1414249750c5584ad412aa54c25d4f2122922bd2b27a3bc838c513d455410a548421a4f8af14526e25a838eeb58434ab42446c90a9eb98e60d14544052b20e53c2562563894f11e528a094f3344acaf1a28683ea1e296292778a746c4845144aca54347a93d4249304352109746cef05549714114965cbe92120255a3612165c2343bae615eaa94f434524a88b995e879ae9984854f0b69ae8693d1411495f4aca6e1515b4a494f41c4344553720e27a454f510d424236a08a0a2a21ea49392426bae610d23c25d27141455431091094848095529a4f4a4886a725445ac68a2a1a24250f4aca3)
(k 9 18 0x2924dc524a08518eb24cd7089a1e4249f1192724dca98a0a1a8384350729c2ec758689a241cbb12e898d71391767786893a20e539091034842bc5d95546c2ca30cae9092ec72a1e23643c4e8759ae16f35ca30aea0e5d88394e20e8498aa88848519ae1621ae8d90f1ac23c6895e2de28c890ef1ae43c47887925212344af06b30c43ca32745bcc70e906ba1e31c8d98629e8c909077a36a084b9a2498a48af12642446cef0ef1468c86189331c9390729c2ac2263b95e2369b92708f43c46c8491924e43c9720e26e41ca70539424246a444a82639769e826e688c311e898d70b32ba878578c71ae1a2274ae8ab21a31d0724c23c638ab96f35c2745590d41d4109593718e758494d71861862829295e21a68a2609f54c9b90d11e28263a0e1a22cc6ba36166344344af2ba878d612249434440d0d23623caf10730c30d0f0c331cbb09e9594648188d9a218e9c92129d1515708a94e2e222a6890d44c10d595132425288990d554af1153ac25c28c57886966538478a72ec2cc731412123442bca71ac2e6899268d84b90d0b30af1dd2b11b15e2742bd0d13e8988f0479866b868a6e878478a9952068a2abe8a72749b94941d0113d2da2da59c4b8ac8b882654125d0d10d5bc2ce4b9563b84ba365784f9271530a5176868a0a8a46c973bc4f4635670bb2961dc4b9de2bea790f23c59c3bc90949342534a08908909de0c5245490ef534a0a361deac84651543c9717321a5f4b694910f2bcab9671563ac7704b9de9396621a09714d43d0110d46d711494645f55111b4841128d88cafa2aa868ef50411925c4344e88f5c51310d3bc5345cd651155f48c93943c0af44d7f27a524b99560a617323c6b14925c40423c9d5c51b64c43c4e85790f0a53bd0d17d21a55886aa615a2ac298c321e13c2924e8ce2cc1ea3394613a4549095e8db1a6b84b9092320a310d19c24c6b25c55a3629e59d6524e2fa8195929d33))
(br 166
(br 123
(k 8 14 0xd129e5793719a51541055cf552451541404a882da6b86ba9e808b694a9086b94f41c1ae5147a9492ba282a7a369583d4b324250d270a7932a483aae6ba88518a29e968478c508124452aca1532e250cae9320b3156b79375042a42bc7d1622cd4f3d411eb29a28c84ac1d45291e2ccac95e2ae16d5253303e94a1d4af07d2da4cc529266b849a8a868574cd2661494ccb19790b3514d743c2ba484868548ab4b4abaea1a235c4342951923d650b308c93d54ca1aea1ae1ae8694f594af0488a50b32041f4a9464639ea51509)
(k 9 18 0x10f20e0c9aca2154144c28484a362126885b5132f246c345190f53bc878344af26e1868391923643d3d10d272689212322268d95e27c30c8f2ba0eaa7886857a3215e9085791e3e889a1e1d677a8e58821541063945504610fa28a11e50ca8986bc887aba53c4d4ac88d8b2aa23bc752aa514d10a50729425456528a84844c8c91b5e4779072562ca61caa945344514759272c6ae81dcc722626e7783e95ea785782e63aa2646d650a12945948da8a28a96a12a397623252421eb8919119244a89321d62ca4b50713d46c77a8223620eb294753c4ac57486a0e46c3ac8991b23c274ef0a389328c14649a1e6b986628a28af0972da4f45cc435970a0a1aab955065d1b25caaa7a5784b94149c5b451d732824fa261734f44f49d09d4344d42124e8ee1825448927a8988990d46c4e49090d314d705557144c524b88d746c46c81a42a7843496a2640d4304b95731e8984ea4208990925d5709735d1b1534b449d490b13d4ef4cc46430424ca09520fa5d84b98689881a4209744c35a360a129e528898ea0a144cf52868489084cc6b13721a59a3614f21a4da0621a21aa385bd471dca388527426cc7236b98472be2824cc6890d26a5581d50d1ea214688a91551ea2a48d27aab88d85493a4d41550d0d11561654250d10d4d47525c3d49a90d4dd132bc2ac14abc88521a2a454ca090d46c992422824b49a8a90528b315624d134347a92129299899a9e10d5cca58f530c264a78899525249a9213ac2ca3a89d2422a47aa126b831c9a8d144c30ca7a4218e18e4b8ab54c53c3d4d14dc44c9094923c3444b51309730ca09092750713508d90d179515734ccc38868b31ae4f4a493513541c31c4ba5661896889aca5150943d01))
(br 175
(br 85
(k 8 18 0x4ac1ea9b97e05daae398930774f43baae4dc55c0d63e8e64b855c7707d4dc4b9764cc9a8fa19c7490d24caf09312e12e59cbb2664785bc99843533274215012bc7585055726a59c4b9764fa261332fd2714e2361269598e049a1a44cbf03d46b1d644cbf4dc1412ec282359a2898bf1262269995e8183148a84d46b4043ac9e9091411533ac4f50925c930a29411dc5cd7f27a99a2629cd719325a12e89889aa60fa428a110152444c499ea13f24d731130c754c6b06b18a45480a060eb40c939092e62a259c9ea262e69597629d070a493d25c27a899760f527a499d67782da54496a32232b99ae2da232968a9ae67785b55341c46cd19732a6505491411094cc539154f4132a98a74dcf7)
(br 40
(k 8 15 0x17e27c57901084a7a4e90940cc1404548911122024e85fa7a3565bc8095e358598a91032fc4049f146628578578990af30c30c57a0610231c2a48f3d46b1468a8a885453d41c54557084a7a6b827d0f17e35c5791b40441c5f8af1ae8a85791517e6392613e236578578ae8fa5f90f18631c4b5092ec1668782bd132063b8b397e3bc4348d83ba26ab8398bea2625a5149a89aaf24e4a8a1e6b87aa4e9980cd5cc772cca19070b312628c4085793a14928d0d35c2242bc7d31c4348793e101264689594dcf7)
(br 58
(k 9 18 0x99a4244d01081a028a95121221e3dd490b288f08f35c9a847839aa25fa2649c27444c4784325c5185f8e6838f718b2e65e4b694925687841c454d743c5383992e3dc815bc41c11ca79764cc9723c4ccd724e12e2bcf70578e6248399331762bc0e6a79433dc43c9991e3bd9f08f1225f859c1cd3d1eec58b2afe2742bcabaf21d6a4aa20970e65f8af40c43c28c5992e2ec9383d4773dc25cef0f72666b902a987b82bc992b2345191191a28389a8d14842ed0316f1a22a2a7a2649450ca74dc0af4b466468aaa8087aa922a29a8a792b26e5252121217d0bf5945d4af54453d2d0c31ca3d493a928ca362320bf4e484a66139454d11622065bd21292266b284845fa664e846d33292538508488a35c49098a1495c42653907d4848481dcb312d4cca71093442cc933dc44c7b8d716d2b220696868555484595691554548495e242524cd4050d171093454454a703985f94a21e46caf24c10d6f11b29c81a0224e5c4909760d72bc2bc9314629c0fd433dcc7)
(k 9 18 0x5b5210e5524878b2a4a125564b6a2a2b2525271332963dc809514242ec878479d63dc93823cbf1331a24d49744d6f02cd3343c0ee08e4e92727c24c26a3b93a4b835c772fd130bb3bc5385390f2127b85984b90f35c35cbf1de3dc73059d0f44c75844d0f14e4b8d71de47844c9f0730bb2fc9740d450eb1ee2bc8985991334453a6e0911125f814a2f8731125f88991e11e2fc4995e17e958398812cc9726e119204f711349c19cef14f19a186a28519ea28a8488c9092049394e8d89e92509d30c2fcbb10729c242539ee1414f5090c317624c8791b0773dc24c618f729c81a02638938579090a543c9393a0d641c938b79422148188781c4a092e23c83aca14aa88bf142498b894e62825d030ac8d6578850a91466284788197e2ae5785f98e4985f8504af224f515129d151150d71cc2bd0d11e15e8d841d1907309d4dc478bf44c2bd0d0af46c27442a1eb78c70d70e61ae8391b0ee1526386391e1495448197e2bc9311b13a2bca74044b5712324d492862a1a1d24e8b9a026b84b8f53bc5f8a289d07309d19924d650734b4d710f21a2bc6657d59c5f55744c5384ea4e04692e899273ac21a578868932fd030a721e2fc5dcb28a79132bcab8f525d1b4cc50c204518b315e21e4247322aa9835d0f51414e96853a9214a498a995e09717c57a86101294a14340cea191521e638b98ef18e28a5448097329d1b0beaa625aa19070cd43428c578f546d373dc99))))
(br 184
(br 85
(k 9 18 0xb197e27a0fa809351ea51484830a2a6b86b9662c653855c4cd732ec9f8aba361334e44554115709761d51086ae64d44249d2024c83b9a2be8c58594774348aa822e6b4a8e12e24a22aac93951d5305093214268a7a0994cc68915086a6612e688994045a43b976b395e22a0e62844983990a9984044293d2a6398932a416d55c4357324c4292e109274464a893d4044cd152bcd744c46c126a284ca7e1328d83ea128082cea084ea4a89a2a17e5d8a731c24a1421f54716d2fc9e8a391527a6383b83b9a223c4549b59c2123b9332822da5f896a7a6ba260b7aca56513464eb11b21a1262820e91f4a08ee2fc3d41dd1524a68892aa657a260fa4942a6ab97e25c9b092a266384d8bf29d0312b0cd1ea0ea2949590d2cc992660b31ea515734244aca713d13d4cc5b45dcb1a828c846429a66868b98184a518a1d4408914643d50127a2928d9320911512651918a8484c850893184424464499323b84caa61329ea561022cc4994e6b9ee2120a8aa658d191195cca49ee14aa388d9454f414a8ca422324f52514528e46d0d0bb08551c398758ee4f43d49744cef)
(br 40
(k 8 15 0xd713a404af0999ae8d8578ee1ae4f8899a11135e4a398e1462122648f11b21a5984c945272454d7115344f709309d3dca38c50671ee5d93d0bb46cef20621208f0a50993d553464f71471ee8691508c9ee126638ef21a958ab8c705298e478bb1571262c44e9de11e13aa988098e57a2640c5b031caf44c31cf713e15e51c424f723c3ac4f9de18e3bd1b09b18e8188e23610d4ccef11b07a96621a99a321666885e4a89452cd093dc404a78f731d4b05443aa2aaa8aaa42424868a790d212484929030c3455730c70ee17c21a9c8c71d49295144c46ca48589013d486a325f8848af27a08691ea384948f55c08ea993e14a2c42ecaf1dd131192562568a98e2ce27c23cb994910155c7715e598ab89cae60ce61892a122268185b55710d40c9293d514a497e0a28a5425732927b8968f712d272528a2a7a5444f44ca6a4544552535d0f)
(br 58
(k 9 17 0x12122620626a23d131ee26a8794f4044552529242427a55513292226b388997e58c75884a8652c50cf71651574049686ba924848493ab7822a8995e1092bd2b12135c0ee89825d1540440d211365f86b9ee3bc29610a4b92e4cc6895e8c86194f2fc2ed25242061a26579671d68a96d2125fcb3a322b29e89b17e1794e49e884a4a26d1343c4244cc972267791e1093dc4d87b88c9d6424b329e12e465130f70bb464ef051a3244cd720412eb385ccb329e7b8ef0af1210af4649292e43cd704b8d716430c6d2fc7354c21e8086190929e4e492a262c644d3d0c32028a88091529c29c849ee6388a8bf26627251c8085cd392b28a84897e5788492e1475cc424972ce28e049a8e89a72524af17331c4e52b080ab2524b197e878a715914f17e28e4d9632bc4e454d0f17e25c4055944c31ccd40c43caa94b242524d70971190ee29e4b8bf2ecef14929e1ae538598af4ccac81c491132668ba965424424d13dd0d1631331554354f12d0f519aaa81867aaa28a8618618c24cc3d4994f50109eaa229e489a210d19aa789e98620229e7b9eaa48b98b9aca2ca5d55114b2a65452d0eb19aa48618d714e24c8114f04094ea89ea8c8909654251b)
(k 8 18 0x35c4f4af0e60e62a45f8c28d839a1e1ea46c2a46123c86842852ade6388d83984ba32358359451193d48f05796554d090a28e623d0f18e0c2869ee1732cc3dca288991e0850d67aa3643463a028a84cc9694a3948a82944887d2fd0309f2145182c9090fa0c44885f8728fa2086d2bc9d03091b0509ee3989997943423cc70c70a11cc31c8f21a2c8c71643890d14625c164a9404434638f215e31c728fa528578da0ee1f4308e52740e6244578cd1b4334a295a8a83dc731020bf4543dd1b0b43e9ea14a1025987d2149308da0245412252a32286455031022067292502fc8d46cf50284a546cef29c1ca2a4930a94b4434ef09d28c35c3b9d60e62ccf70a52841cc4e90a12e27c898a740cc5))))
(br 85
(k 9 18 0x15e49c59d5718e2ae4b53f44c538b3096a263d4ef1633dc17692862932424d194b3ac29c929490a7484434d11154050310915711b51c51c8dace28a9f8bb1454344352544c0d64c8d72127b8a28bc8d144c4050d2922a292a06b28a5883a5611b4047b9ae518a285cd154344541ae89a7a2e6a294b65c2ccb1ade2e627231d632065d8819732c6538488599732324c8b1aba2e6256a5a127bb122e644c6ba662920fa14e8092107d3449714628414c8987d266344891330aca268081d6ac9128a8809ee4c82ca68a26524868a8a7248a6a1ee21a5194516f0c521a51a56256599271a33ac464909274cc1cc51a362e646cef07308c90a3d45788f3dc5193358c2bc8d8152aba2a358b3a664f40af4546b18a2c631d01266ac84fc4cd5715c55c778d6a8821421467594214eb08913a1ea588b39694549395e2e6aba8e09d12e2247711e24e24a3b8a52bc59496a6a1de4ac852ed130af17e07d18b2d632eb98ee06b1dcd12bc9389b07d2fd13092b164dc86a0e81a8228e0993dc4dd031491ea83aa6206b1854d2d42459cbc9091451ea68881a028986694e2fe21224ac5a0ea581268395d1195e4928d154c4ac7bac609bab268859cd146492896a122f24f56944c41c41ca8a120ee25a849ee3448d94628a434435672920af345130d14950359441c59d1315149446cae9672f654d3d103524236498af15324a968b31ea2a64f44953f44ca4a322929586891921249495a96c483e90d24244c1262bc7109319c598a3344081a6e61cb7a26808a71132068a93220644ca3a4a9a85452b2b255c55c868a4a36bc87b9095744254b24a2322264d57910957492ac61263bc83859a565382b255caf1572ed130ab95144ceb16628c3ad0734440425cd110729c4852540d7d0a4afe1ae5f5130d70d75f56717f3dc3dca74cda7)
(k 8 14 0x8c83954928a7b91511b27a0a759492a32454d11d21d622a4d44795e28d3909d0ea848a48ae8c513918a24d09081a4a46ca71d217f43c84a66d08d12842a68791b0515894545d49e9256b42268a94524aac8878f7395571252fa4e50309b9ca554a2a5a23643c92a9225644c848498a30e633aa9a32232524aaa362a6928244c30af3ac3454519a8aaca2f24f44e88991b4cc1ccf70cd29d3554455c96a8a4d50f17e96af24f44356d3423d4849191190f54d54904559930ca790d08d9ae5147aa922a28489b8898fa22a7a854a3228a8688d84ba1a464a55e56514f13531c2a4a507d46c554a99493d42947a91523c4549d03aa928689e9650a925a528f529654486a12c484285793711321e6386890ab289aaae28a818a294b21e86861a920cc95e3dca591e454f556501))))))))
(br 148
(br 135
(br 97
(k 9 15 0x6084790215a19611e435712944344f4e524a454511090fa494a11495140a135ca320449c4589b11e1f44b9824e83d85f8f6454cb51c9d86053d55c9392b20e12b2bc9714512e509620da264428a50a5274408b131452ca292b0cb14a14a95895a8a1ae9dade19a276528958cb5146b10d28a525330a299641d471332c621cab94704eac24f53b1634ac2cc5fa8a9a82d85199613a5085f91662a022c22fc2ca9d89b1669e8584d70c09ae34e9da7a51ccb0cb02949d584d728e26d0d01ccd75fcc389f10e31ca3a3217e28e2fc970cb464c395718e2324349d9ae276196a3a7ab98a3866a9222c8c84ea7a10a579de14916159451d730a36055309722a2a64d45855d292454509462da454c74ed0716307d18e1424385093eca883a1a2cc2ca55c4bb2a1ccc09ae1461426b8424a325c7298a30265455d7d15758c5ac5ad6361c284528e5425614ac9307790707127c4b83d89d8c141c931f40c54ed0715e4789589584f88f4ed07284bb)
(br 169
(k 9 14 0xf719e838479de29e4382fc5b08f0a518a8489b1aea7a5a07b49c6b88712e5981cc838bf1662daae0b6335490ad0b09334ec1c57113b404a510e11e2fc5988caa22054507319a28c4594f2664d84e88b2669390a09f10e3989987d1326684da4e17628d0907b19a18e41c870f711220e628bb27c5307b0a32746288b0a33dcd707b07514a27cf71762c4b328426447828c4792b1ae4ca661368484d86b1f42726b88511e458358f70bf0c71f5710b14649d826c714240d6929ae39833c9924a1ee8488f22a085294509092ecb306b89c9324555103a9326083890e0ea50833c9b07d23c33c99112274a883a9422a2428f61821de388494ef0fa448429420d615c9b27c532bc35c182578cd28a0a61f46694535c28e388d71f5711472c422ca12954f14f20e11628cd70a314c4389b0a13355d033a52a9e4ac4da8a4ec0f615c8b35c610b30af53c1145ad2b15f10ea7857d4f1ecd714f5646042bd4f20e1cc3e8870452953b0c11ae284cd26451435c69c8f0a2936a389f12ea786b8570d723c15eafa9e2fc4bafe1ae95a6614535c4f4ef10128a28e868ef09b314608b29ae1ae59a9e161314314a541c28c27c530c535c3149928a3052b42493)
(k 9 17 0x28c284b31260a15142cc930b352ca50cd26c12e3dc6799a99841c9314b58c99a121829382cca10a15cc2856319613a499ae04b146425331ca49c46d632bc3345796317633c15e3594f19e598a590924c334a30e519a26c2bcc10c11ca848508cd2943dd454cc266424c1135585270a796623214d3305099a2bc1acb326432c8b2129d93e04c95e21c8488b1ac35ca90cf2945089d0af3dc19652810265a121966b952334334850c50a52b53b08d94a4249597627a404af0548ae3dcb182b95e18a4f8bb276508e629e2bc6687b93d35c09d264d719aa586b88da9e4589595d19a19e574d708094a27c578cd53d3b080a962969e90713f28a27c25d4b0a14f460a5629e20e4f93d2569da12498928af11b3349384ca561ae27d3b04f9964ec83832c713145088f424a314519c47854936292518af35c3d8b38b3a3214532c7b25c29435c971962bc3d89b17ea786587b3dc59c6084b9ae2052b06b95e335370849ae1ae578578c1334ac9450a311e60c4da9e0c12bc52a6e2b8a78f726e4f8524b38c1a6eb08a149d3359410226c4ec4b8a1126528c211e57849832ca91765286795e102275271f415ea78a30cb1462bc77a7649c49c9b22cb1)))
(br 131
(br 97
(k 7 12 0x29d3f17621c0a731d3b28613a9f843a4e4f8569460e60a5274eb0eb30406d29ca109d182464ad31c29c758c70a727d2715f0612743d4b109291e778a52ec830c51261f45db0e4f88706393e41822aa196323654d8723c0d6638a1926126102479461d6a381cc6091e8d92709d08f13e50976af88e0f5126c38545191872849f2de35c1c43e9820bb284236304a15bc3d54710a478538a4a3213a6b8c14fc9711b12632c7a84e927214bf)
(k 9 18 0x12e47a122fd4326e286938778cf11e0ea4985394214353c9392e10a5fa361562741ccad143294334a70bf12e1025384e9762a25685d9820be23ca369c9f9512ae8d9270848a7292b9a5628c54495ac627e60b1e1274fc24c294bb0ae9265584994e9d84c90914e518518934ac232478c11ae20c5f8a758c30417ca350d5f13d2c657c9a866a9208f12ea7847abe18e5fa861d69b88d94349c7b0528668bb5453b08550c49c668f60cd4ec5454304e88ab09020934ed0133c14f5cd1b0a51732ac50ca115d3050913f07aa36b9a4a236286848cd29c17e84a562baca18e2ac6084295215118135c9324e3345442ad014ec26cc12641f4544931ec2a2428c149433c151294ab0971521ecc518249a1211e35ca10a10ab4243ac314284a54257326e1d65646b9094945705495611e26cc715f28c678ad17e1522fc19e55a122b9eaa98678c51190a61ccbb03e90a3342151526a3d49909926a4546284194aae84d85099a24e7a89329c13f584759062eca88758bb1cc5447594613a60a4a1431527a8a31261eab182ecf5182b28495870a32ac60a76127284550b19461425d98a152494284c554c2a620d8708f28ca54249f053a4e152142518bb3d427ceb053a6a3d4cd0518973d4508a50f5335252c409d24cab07307109e92e8488124c969521431f41f4932ec4240b1952848e24988928c1f4cb09b055aca7590a0146b2a122f884aa23ac9324e2a224296aae0629263987d09320c58849838abab283e93e9d85189d15265849c30aca2a49090a52835c75b028a82a421c528cb1f53b0eb14a58c8549412e4c8bb14a08a31cad07d2c42b46d3d541))
(br 123
(br 141
(k 8 16 0x2bc4784ba9e1ea4b4a5a8e1ae2cca194f33c5cc5cd5722c2f8ef11e334850b3286498f51332bc614959792c2a7847847a661ea3e8830f532c202cc84f1aea792b59454cb987aaae4588a13350c51423ca52caa78a789920c0fa669272cc132568509662bcd71ec514778af07b29e08117c80abe284438af594a7133116286b2845a4e2667a86b8b796520c4cd7d0f55cc50d4b53c5709d15228c27a6b9431de29e9594a25659809324e9e9de10a5994a35c9594565411e16675a321192954325672854c908892565295e1328aa822822862cc7a8cb46423c778af29c1d6a288c854aca528478a712e7a8e553c53c538af4acb1)
(k 9 20 0x40a562bc29c5884faa614e9bad65e435d5d24e14326e7aa821020f52049f14b286b28c107d07a9ae478af35cf55fc28d6754c1264f96611ea7824d8350c65853c8f0fa0d64faca29e27ca74cc49c25caf093a86b28cb1ec54c15e7790a24c579661ea448c991e9986b893966a587786b9eaa387a8264f524e59a7e0813d4a496553c10e22c57a4e658938939eaa1a8226624c23c779273d423ccb2c416529427cb32142943683e952524428428b161423c599ca578578a745435c394b294a162579962821465ac35d4114f23d530a991e28c4b9411532bd3313329c0faa086b86691e998a727c22c295412a6a184cc8f28229cb13d5370a70c714325c518875043bc43aa610e6586baca1ca2c45395e1450a93d4578fa1ea4c8a727d2b4641d69989b855a66528a98a535c8a853a4e9082bd671de0af225370af4ac14e2ccb18c0a660974cca528657853a56a782253b56426a578b316132c12e5794e9385789908f594505150c11329a84d4448a511e9992611e4d4b2927284cd081099aa649c9594a15329454d4f256225350a9a6e3d86685794a4f84ac44b2a25657a82454d74344f427cbea56166a08196528a995e9583a857c7529e99a1a4f44f4584a549d650b98a32a69585193e1ec4ad4f61457c4ac548b993315c4f85f52b4ed650b9a5623d5309f0fa29c584a793d285270a50da132b8a827a85085d8a753c53ccb1674ec12e959ea256a193d51509))
(br 141
(k 9 17 0x2fc54c54cbf50c95866893504618958598b294a2ca3d4eb0a50f52a5092fc5297e17e558b310e17e49a8204753d4118e24c439472fc3ac5723c32c7a96210632c4385f91e13a399861864ac14162ca51452126197e1092fca98b10bf3d466a9e4ec974fc1ea24c4589d8c331c58a7e5385f82fc2a630d955c48ca7e7a93b0a709d27a5f89fa4a8484fca993d2fd4f2bc2bc4b85da9e0c321430ca1996186578f52fc29e5f9660b12ca658b39ea2bc53c9e94253a4e2e627a4ec595091412c65799633410ea293b50c4f432d1949c18e1cc424bf24c2fc85085126598b115e0ae25c8492732c334578658ae5384e8cd1ec30e5989315e25c49cbf54d4f33c2bcab8628a70a52bca114f49c2669693f0af49c2bd4f0a7a8e1cc998a793f15c2cc7b1732bca154c2245f8399522bcf51960af15c32ccf1534cc25c7a8a10f65ac5794e08129c679534ec54c6782fc6b14e4183da8615699aae17e1141ac538424af0833d45719eb98578a11ea99867a861ea404678a154c2e699a769f850ca9ac219e8ca4eb283e89d09713a9283e9125148a8c5038852912b28448c52563e8871022c653d2522a13a10254a8a65a820c70cb2753f17e1969394730cd712504998a848579092942949a99a15e759271612bc8955c5707a8aeb78ab99e2960ae448d725c2d2abb4e276af89690e12621c6bb0e16125d4f0bb0892bc3982bc9d0ab2242bc9715c25c2647321d6716149d530398ca94555c439261125792508912e24a2954f0a951431527215410a715e20c27a5794529e2e822c408af174f50a715e4487a89d94e53c932c4ef)
(k 7 13 0x14f27cd754c61a8e13e50d3f0499ae57a120c74fd191194dc2bc8c97e1868a85bc8a9ae18ea78b308a9ea22c6185d90a5f8a12429385783aa4e2565944f91535c47a66182314508a5041a76282585531868c8868b59ea55d4b2422a618a9d8a99ea8488c8a11ea29e84a660a914a968af1ea214a2a8618205592ea98c30c527d0915709d27c618e629c14325d8726e55cbb035d33162a987a9252a68493d2bc315214acef)))))
(br 154
(br 141
(br 116
(k 7 14 0x4912227661a66454244cf07d2c51308935c758266a8922368678911892d25048910d4541f4b11542c2a3a4e2c209751c4ecbb13b33c75895a4e4cc7d15ad4849ca70b29424ccbb1a92c42b53d122454690498cf2bc1cc3495a2642bcb111519e488b988995e2be819271514ec8965443449cb115f2a25d8778d74cc2b51519ea282bd3d2a22424b85f85faa25885052713b5445f9762be2fd330af0f21c42c47d0b2a2641c9333ca5)
(k 9 17 0x892bc6584b83995e33c448cb1f5130b315e4888790730c0e630c7b92e4dc5da8a1ee26e41c24cef25ceb13f15e2a62c4ef17e28cf516b12729c6b4a899a2c66b89e9eab5829cd71ea49d7909dad66091a12721ecda4a0a59de43d3d08797624e53a8e15e30e4c90f3dc2bd1515109119ab1886a7649ccf6242c64ec67945235330990af29c2bd7915f2a241d2514524e184b88c12fc51d330489ae8785784899a49ccf5941ee3bcf50f54ec758af34433c19e5687b4cc28a99927276608568b317e133304c095e40c3dcf50f7284991630cf3342ed271ea9287589393b2bc7a9a2a98838a395e27a5c48a95f2fc2850f0d74cc29cbb30d4913b13b2ec6789e89eaa6a386ba660a315e4b8bf18e35c1ac6b99e1ae4ec4ecb129c2fc44caf1d635c7b2244dc44d071de33c30cd707792e33d331cc44c838539ae33c30d3b32c3acb186895e27a9d9ee908578579375dcb8860caf5bca38448449373dc499321322c53f09d1330af455472fc274294931152bc112938c711341cb78b32ec9f8ef0655372bcf721c2fc2fc44d790cd4343dc22c43883274d751c51c302a39272fc2664e9aebf83e8bf5bc51d3f16603dc7d2bc494cb35c838b35dc5449e9de5584185d92741c22683a2a2cc6585995e28a2ac2bc86a2a15629457976176455272fc224ef0ef4cc41c779370b32bc659eeaf89b81f5491034949b93d49c60424ca1aca24a544c08fa28628e2b56140c07d25d3f20e4dd731274b51304b903112a397303ea8e5585598e49c59889a6e578298c390322450cad0af2cccd04b85f90e22d031562cc3e8594264531f41ecad2bc2bc52949156448a28578711f44885289d1124f48b32cd733d41))
(br 134
(k 8 17 0x4892719e60420e3dc3a8cf49c33d0f59426635d0f099ac2939071273dc2accf27406ba6632c5fa1e4dc7b92709f41c4c92224e41ca745450c4cc17ec99634cd472ce678a398e898455034dc1ae999ee09f3dc4c86ba6657d2b13325a77867a0ea0828e5947d14212252976107584a70a0a6649cb899e25644c939621135c5153a42bc4cc68976206344a719e2261132bc44cd714e9986894749d791272f27b82bd3318624e7789291324e2f266a8e28e7b9620e222429c878f71861eea09221224c84496222668a2a9c88793310f26657887a2a21e21e2e2a79412bd2b0578cf53c33d3b40c59c8a8c7256618274538a540c52cf7053a0613a2bd0f454d71412062ec35c81a8e28e638a3a9e2ce18ea789f29a12e9584fa6e4ec33213ab0a665bca28a551ca995943c14a8789729e2eccf44d01)
(br 99
(k 8 17 0x504a789094f3064eca71769b8af1ea27d471214dc5f8cf10153d430a7a029692740c30d2b24a1122822fca78a19425d82828aa8e4988a8af274908b089387494351c1857922aa092133c49c9f9154f451c30855453286a788a850ccf4b49f850a8e4c8969162de4545798680a2609327e27c608c345449ca707124224e1127aa82678b2890a2a2422753d1425d83054f2822641d64ca2a29c27cc325680a0e286484484455434dc9d92b3dc142618264265134b430c8994f4ad010509329c835c7b22c33ca4a4a12b14a29e4aca915e808809ee2025d9471f50f)
(br 85
(k 8 18 0x2761ae15333c9e8a349c96853a768382fd3726649d030b393b41c74875a0224ea4827c579ee29c83a6e4cc3a5034542a6939de10749c77a5605d9033d454d271394ec2eceb0cf35d072669286ba6650468987116a39632de57c162928a0a669f9370d749c4cc4f867a4e13313951d2707133caf14707d2bcbf0eb24e77ad60af07d09135c4fa661ae75a8e0fa2827a92d49c3acbf9274dc5309707d0bb2064fd412024e474a8e4dc4049c9ae04ea664f54128e2ec1f4cf49c67035c531a20d751c7d2bc9b893a7e2665f8a386892e14725c399031f49b83ea4e679961d64f44fd01049a7e8a827ca39321f492a060fa678688eb5bc33d27081a8e2be93848ade4ecbb41d13)
(br 57
(k 8 16 0x41c4f51543c778af14a26435cc3276878ef10f41ca0a5620e9089991540c43c59c2650727c5788397e2f259ccf1072ce7784fd0117d504d744c226908b0a1e5441ae67a069282026193317622a6ba5633c455031de21e099aca2d695a1e53d6717e3bc50466c65a7e4acd744c4549994110f404b094f25a7ba8a12140c9289da563bc4ec4fd151ee1269088aa568382024f8bf11540d0715e33ca78ef2ce2ed130b31de35c838a49252c29e92d0d70d141d130999ae30c8aa022a22922769cb3a1a2a284f55135c5456913358444c28cc34052b43d5312509727a2825f8d744c4850314943c27c28c578578d62265da1e14144cbf2422de60cd740443c25d1333c4ac688b18b30af4ad0128241cf713b0af2826689d9a23ac2fcd745537)
(k 9 15 0x9288b11334450ca702425f94f2ed0316f1412ed1311220649ca70b321e7b90e1a229d151030968bf2ed1314f35c7783d5074943450f1ee2262cd27081a828ab060fa12d404a8a2629293a9a21e07d25d1310721e2263b8af54ccf09589730c43d151453ac33c14caf13e968a10ce2bc439761860f65d8af25c4b44cc5d8fa5fa26153565250758d74546782bceb1ae7b8759de4cc14e30d1515e81858467a0e2aa688a126640d271150998cf58527081899a5657a9e186a281f52b4ec25c2d628d2b4cc2453d19e28a30d15145544d743d490939d617e8189e9272a24b449d2b09b93e30c35cbf4542066b94333d071475546babe54c9b86b8b08af57c9b93e53c2bd3f08a93e4f421cbb41c1969f9272a62a283881a6e5f832c578c09ae4b8578d749c0a6579762a696829ebcb2641cbe9a91654950333d135040c34547587d14a4f8a9844d7918659d152665f8a08518af454a789b97e4b4839ae1d67b844d0717e958a79330a7a5a578839861868a84b5672b2688a51164cc1dd7910730c6b04f8f621c4b92b1f42bca144c54c3d8c32661868a9ae87a0213e6b95e4b8a922a4dc266a09152fc15e6b99e07d3bc5f9372ec33d2744c4ec51d132861ae928928a3a861ae12e3da26578a390122a9b88a86ba665f8b099e81813e5da2654ca58969d612527c57cc314e81881a4e24a5188199e838a189b9ae4ec9386b8a94ccf74849d))))))
(br 160
(br 123
(k 8 14 0x628c1a0e2124e9530832125bc42553204a2937242404654594728b14b42ce584a54ccaa84ea8a1ae25a4cca5314554628e528a0c527ca7aca95a1a1ae0af58ca18c51ae555274546348699d50d5d2c219e3153d29e21aaa8314aaa7a31a869de32a908808b0a1a1af5dd3d15553c244d15c40cb51472ac240453c53d0d5545cc54cd722a29e2bd554f58915d065ae686867a0e20e5bd3d1451714f4579de10d1464857319d1ae15e86ac69b8afaaa17368c5957153da904f5652141223348f11257c5782e9a28a8e508b1522643e89117628cc55251b)
(k 9 18 0x22a22a4e8932ca53c13a404af26626621a8a8ab98a21a808ab85793f57c9325c274c71214dcd7019caf10e2fa584cb899ace4ba7e0bdacab398e24231d3733d130d713d18e2ed1949c0971ac1454650111215262a7e2ee5bcaf15716127abb96f4ccd729e0d615f1ac9fa2a53c498bb31c296a791311310d18aa792e12eb991959499ac25253f1161565994329e08e519ae05f53cc703886b0fa166a190a28a3982b5431a4485131210b194a50d5d115524cb4dc5942baa199610e59a4e67a360cf16155c55d6716b2aeaf9ae50c1134b415e6ba362ed652a2a786794349c35d3714f0d7454c740c4ac4ad1921a176286584a294f2ea494cf2aa2a253cc546c46d270aba260c52ad2705297613712e3988933c295752aa11253cc546d3d09f8e616159c8f035ca518a5549746c2c2898b0a1aab88ca4e999de18a2b43443e962232a89010a91252364e8b6aa69f8c70c53bc2b46289e9520aca2a9f93a086a2a4dca892d2749f0558cb11527ca94044fc75903236588d62322e68a85489f95622a18a9f95113f4049706292ea78274c522a478c71de8d8ae9531de4553d10d4ac9318d12e18a49c3e9030ab1cc9f29e31c2a28c89ea4e495370b1a4a478528ab3bc524ae8a4a9e12e77a360a53150d2ec18e2c65d9032929288aaa62ca8693710d1252ed2d1651655f48194309d156418a198e1569b95349c18a4984995231c24c3986b2ec112628910d61f41f50d1ae558424a31522ec4647323c50c9b94b21d1b33d07))
(br 178
(br 135
(k 8 15 0x2323b9162644b4939a211e2a60e954c6291e31251c23d734352d14911951d330998a3244aba36a78b19532063583154928a27a80951101186969272720479862044cd3d18e498cf13d30662a3221a5249ba2a6b814a4ca5a14f2951b2ba25a102244bd95d2ed091a22ba25a8694930c46468a7245493a0e232425712924044b53d2fa4789d11943446486949514464a78a79ae21a5786b90730c5255d1452324f50946c4f48c8d117b4b5371371868a8678a493a939960a796155ca98678d14dc6146184fa9e584871ae31d2d0b891e152408a78d14dc728479372bc63a320aba0231d2d133424ac94d4343449ba2a25a12d434e916118a848a69450bb545190c52129ea368988a89715e30c51418a8494927444c9e90920493043a2625c28c6ba7ab78618968812122749f0c125c274af2ec26e25d014344f48498e2ba2d69c89c94527a84886a9e10d2bcd13dd2b)
(k 9 21 0x12521a6396708718ea7823ccf4fc31d37059d2d17b4dc3a52518e6795e27a4548091935c4342ed6711925c2bc9c9ae55c2e2a3a9e99a262c64fc434a495e0c12e2a491504097629d1911929e3a49eac214e4f4a793f424c708c8e929484853c6909325cc394b15653853ae62a61d2b890d44c24aa7a7e49c5247481a549435371711d24fc5850d2025744fca7a125442bd4932ccf29253cb0847a8e454a88c312529e5794e2fe5cd3309e94f069464578a8a2a53ade14715e122a7a925449d0a3a3253cc50be97326e245492d22c253d712a22264cc51953464cf0ab0b3aba1469b97f23c57853a9e30d011490c32028a9612a29f9ae8d88486b94f27e898af14e49d2b08305393927e4b4ab92559c4652710d22654c8da9e226226b398a10d49caf84ba36a199e19e28e21a6790644cc714f14e9b8b0927080b0e2324084943b081464971068d840aa60cf29e1d9014343042964cd495848a951274454a78c52029b8a798e6ba0620630a4089eaba102a487321a54c638438a725a4942ac9388d8b10922ec59c588c52ac970a335c4545d8b120446c249371022aca71151cd5f14f22a638be2122369e86185da4a425192722322c45d95718a8684958544c544929012728a89294f0c7424618d14b48f0538c54949391515524a4251b11554c2922d29292e478c74fc14f394688a34b4a98c714f232524688a74dc31d2b1091ca2949594943427252468a561a25755321a4dd150b117614a9c8c510d18a84a4a048a32574b484ea1262868a929393e24a2ac81840d6721a5d91322a10928c4dcbb4644e454d09292286434d149c4b49392531c2b45d8a8956574294a710d494245091628d99e83829c544d1454a789e9152c205d902a49a29390113d21a515091094cc08395649d61202344205811730ab27d2b12b5c5092b24e4a8a5a2ba15f29c57883ad6a48d4b0258467d330869224046252d53c4555146cf7))
(br 196
(br 123
(k 7 13 0x12d0cb2565150f2920a114e96955292345390a2a1e2dea9a5621aa7a5a1429e9672aa8488789690f4250715521a5242ad3927a9386889c9492a215e2a2b784193e53a565744ca2a1ae14e43421a52a123452b15353d210434a70f52345cd3d1a254d490ae91626441cd115f15e53a0220e2ba34ac214a35d2113d048a92b98b9a1a13d5cd210b128c61d5353d1b)
(k 9 19 0x25a484292b784256f48443411e84a2641d2d16749c584c68894649299e2a249c9590729c40c4ad0f1de41c5b52724a5886782cc8ca4e1ae49d213bc49d2b0a50b31aea28a2a4e16672a1e1d22ba49443c479552a472887a92b08639132ac4255323283853859aee59c678c70cf35c2aaa98a741c938a79091a228458a1e10e29c33cd70f512632c6792e0ef25c6b95e31c212a594941c52527059a8a8791a0a119e8492710959c20d071ae21265867909126a782ecef19e49ca7a4a0832246594f2e6538d20d7166878af30d1b4f411e8d90711906906931c4ba0e32cc308f2fe4fcd715e8d88686ba3229290a061ae938938af3bc41d2b29c89861a1e2722c64e43052d41c55d2120629e23259c74abe11e5584794f31c57a3612d51489a1e0a720c55a4e16f14e424ef21a3ac938a320e9597629610908d14a86ac24f468a364e4968584ef49c0c294a308d28c89e88da5a1ae93922544236868c1a2614a818e9484cf11924a2743a48ca361deb7877a8a11941c8992b2363bd0d0ef49c4b49e88ca9e87962a3883815e6b85899e538a49514fc23453a0e8d90f09921e5752b0a749c9089f9271552725450712743cd1121256206274d70d746c46c5246389727c4793f14927a8ca0e1ae4350f0af13e43d2730c33c31d132562426b88da4e139345074951509095e24214f484d740c1ae89a3218558421a2a4a553d0f0a50a529e43c53c8535c9f89e90d29211a6b95e2424b49e8b0a1a25a4f46890a0d23a99e29e7a8538cf2ce19eab8aaa7e8aa361522d24b44f5150a9abeaa84e93d5244b4a546c46d1941c41c43c8a93a434538ab4ad01))
(br 166
(k 8 15 0x2ae2cd4f1962666ba362367790320e10d40537121272524225b149c1329ea5629e54495880a1a232968d109d42440c7ba4221e998678519ee4cc4cdb131a9393e2065c4459692a2242ae874a662aa53d39119344b129e878d71493bc8388692127a898f726e27a9592714f24249d3312121221e425011513443dd3d18d53c5448c8f715142449d6f1374f46354f33c35c46cef24e998662d229e8c93903a9a2a88f713d4ccb116f1212dea795109399e28a809a224e524f71214cc9f54c43c838478b09de43d3d0d713d43cc5097068aa2839272c446c9390f5bc4844848792b584a285852123c28c47a3221e6387790f22641c95a1a18e2bc41d0f46d4714b0d75cc1ae9ea1e998ab89e8c5097434a4a1e2ba838af404c3)
(br 190
(k 9 17 0x24e3dc4345651910d4e4a7046d1929d510af0a74cd210a7242ae853a9e18429c4651b0e54844e52722c242758b69454e4ac9192263d4d108a9392bc7aa4a0afa2aaa8b69255a42ad612922c220613a40d61286a39492de2929987ba022e68aa4209f963585471494cc2950118151458915464122344908a1a4e34292a8e21e49cf7053a32495331252aac683dd211a28a88c90711e43c16d2bdb115533452981434b14e423241d031de3dc878879214cc232344b12128daa2bb89c8b0a420c298a5cd510629552ce959ee84846483a1248501067945544514f7119214aa9011ea6884e457857a1e2567b9a249d15101232a789b92720e2ed250d7a4e0a653cab91b35c46c46cb31aeb385dd0f2ae2ce778f723d3354c1ae8c9392421ae0d743d131de13a93a6612255d8d11b06b9261ae87a6624e58899925275830c51214cc5250d5bc5442bcef29c2424655118e43c9397613f524ac8b141c53a4a40c8784793906b91e4351924a998b78eb4ac2c2176479de434759034843143bd0d28a27487a4e10623c27e8394e32c5850f16f35d1b0a723614e3a90f31d4709d1132368792b24241d0112b10d09ca1a4fa0e23241c8d91e14643c28c9f35c23c59a7e13a27e8d90329c43d2710d24e57890939232304c7454c3)
(br 184
(k 9 16 0x14535d131133bc81831545232878879ee12e0994acf729e33c4b48a9192568790310f1ee77a1a1874ac4acef14e2266b8959eeb7829d150f53dcc710f25a50c909250a321e21a8096128e5bd2b0f73ac4acef2062322fe23c434f7464b794524a65a66b990f1ee27a4cd4f2ce13d15d5cd3335d1b10f06127a53cf74ac2427b827a8da9e6b8a799ea18b7853d3d1ee8d9de13e1ae6788da7e14e5785398e18e87a0634886881a420c72de87853a1a958819334942669293d0a79ae3dc87a0210a494e914f24a1de868f74845549e9254551b235770a2a264f48c94329e139514ef096ade4ad0f1213dc4841474e51943c3dd2b0a794e818af8aca1e8987b9de868458d10cd29c5784184645d25cef13d13d43c174ef19c554a894f2427ba36588404999ae4fc8989988093335d1b18e1ae27aa788d93d3bc46d3333c12ebb84ba2613e09927c7712e958544d13bc6394f10135c11e2cd774cd0f03152d1a28793328653c4ad2113d46c345153dd530a1a3644c23d3d10313a27a6381462ea8e1969fa3618e959ae27e5784cd0d16d44ca28ab8c70c535d2d14927a8d86b832d0d46435cb345412e4e9450b792e3990d18e95a1e2320af13d2ec8f2c254c4e899a1a8985d89d1571cd2b3bcc3)
(k 8 14 0x7b85391549c8093318a628f7202454434495371255850726610d20283a06ca84048390a166728b9a2a53d0f03ba1e21e10f51cef26eca9070cf31d130678ef44c998f714741c87890a6e28e21a7b93310d4552723440c31d1320e43c27440d214b44cd4509d49c23c6293318554480a322429294a09744c9b85589092544cef1ee09f40cc2a0e1162323ea1e25a49c2427b8a54dc464ef047a2a8388ca1e24a89a1a588aba2661d0f18e4dc465030c7484484f70d141c20e7b87b9553452722a26e0c141d1549428c47a66a9841c639150ef51d2510728e968928c715e29d030ef4845cd330a59de41c5bd0d49c5449990122a41c5153d43cc3)))))))))))
(br 145
(br 119
(br 117
(k 9 15 0x2664d4b10e915d0b74cc68a4217324d414f42bc584e90b784295229420cab4f5412acbb8af26e57ca695515d504504aea86909ee09e9569d94d0ab2fc498a893d2dcc50a7a7a2ba16ea7a762c2968a114f2bc7a8508f515e9283dcaf17131d434a42c41d29e9261a215e4ecb11eab7827c5b9415bc4f4669262c4282668459622fcf504392657a520b12dc6184e4b12bc394a284ea7649a6618e2a424cab0638f630c9d0ab2c44f84989d16257a3e0a515257857854c57926c290a1561415449c95e0af15649a7a156ae9ca0af394544a50a525e5589f47c2822c44fae6a281d445956156498a283e88f5045048b2dc2acbf15d1162649993e7a9ee8c8938b71190c55449d0b713aa38578f528e5044d42bc50ae6a8962232242b582a29a862a9a4ca7224e26a4cb0e11611e7a854cf52c25b85b85baa64989698e27257a8210e27c22caf0f615e499a27b84e4478a5ad630e9795625e3a4c747d13183027462ab25353724e9989313330c1372aa57a421629ca8e0b151c499252ac6384649c98e1564586709d232544a28b592f2ac8713e23213715c5c8c74e4af47d03)
(br 129
(k 9 18 0x33463830ea7a825999e2bc1dc7b13930c4d8b884699e538618e92324e82440a69386722c4e99e1ec4d8c31392bcb10579161ec4d8579563342bcc502bcb928a334b124c2e421c5c99a2bcb315b1725145588398a6185884d48730c2c4af2743142bcb929c41c5385cace14a4e99ea88438204c129c434434a7058a1a3d95e14521a538a2a324e84648392f30cab09c94f2bcc513b11613a418ab33c2aa294a2919272539411390a7484a0a5e63a8e09d1265f8ac9192cc9cab624e2b88c9260572cc9b0e517e24c9d89b5448728e27c494599351514ec9c94e053ab26686692526c10e8c94a638939391195142ea6391b5045853508d88b545250a7434cf093a5e3d43d4bf0a721ca39566c84f84c94e14e6689093a24e24ead8908275371f4508a7a1a4d8498a73342e56b090a1a2c45649d4ecaf090941132ca9712fc2ce24d3b33c27c5350d0a7a1a204a72ce19e29cb926e59a6618b26e31d39068a5e18eb88b15144e4e90a29860e9514b915ea888c99a14e24c5582e4ab09d30d2f12f2cc418af0ce08131c578d10d118e5c8f621a62ca293716b19c8b5651f)
(br 97
(k 8 14 0x18e1168c8e92a243c2fc5cab2b8921294a298e2b22fd3f4a4488464c707923e8799a21e998259612521214a45b8e614a23448a1a0711074852931caf0508e61e493843c50a5210223c4c89b24e999823c8e92720cd41d5b09aa5290824d292429e89ca3e23e4951931c3348c86724e4884f44d5214a48c89091923c4a490a1a2869595e5384799a1dc09e4996e25287916244126458ce4cc47c52c771193d423d0f2666082ac4888f4ec22ccd49c15c49cab1075bc4a4558d11162529d91e0771ec9088b2322ad0d2bcb111f12621a10a94890962252508b7aa211349d411131429c95e1622bd0f10d2721cc9131441c22c2349e8e69084d50f1334846112128a584485712144eca693326a938938588610e62d84cc7324c484a1093a4257883b0221aa589e92121418442a3e948a5857a7a276948a70994cc2bc514c727e4991f4649d)
(br 89
(k 9 16 0x13e0f62425395e33c4282e4f70a72bc2bd3b0af22c2bd3324c1846789314e28a4f92f47c4ec5c87b9265883e82a47d5142ac75127214282428514f725e3e8b129414a39922204d906696e040a52a090e04c91e2ac45a827b8a70f715e4f8559534bc1527b82054508f106948b922c504b8922589ea18e0559b20b67a9ee0409366c93b27a63a820c7504af0af8b124e7b86ca9e1ee49c559b21b2ad8c22c43dd511614f54109ea826291f22c0bca826c98e18e8f85453529a2729e86c8f55648c83d56727ea09ee1b222cc526419e9f96323e1d2b7867a9618e57a4a898ae84589924c24d3314e1269a87a8ea28a928c50a92c414e22d5915310e2dc538e60a54d4b092531cd90f70a529c588c53a422c5e447d5d2663d83d96153c2bd2507b1b2a584cd4f26c31c1eccd14526cb7074aee29e4f8b127a9da52878938af08b24e11a9d99e0cf4ec508af14e3a8b103895e244c50639722a4528cd0cd24c29c669272bc22c668c10cd0cd24e5395e9da5219a19a948668c716149d59049d591ecaf3641168c8c747d0d066a524f40cd5cd7129ca08b10b9314334cf09e99a4a45049494a15ea89b210e18e2dc3dc870af29c5899a0e667829e63a32baa824d4aa9ee11a5788b3349325a26a5cac62521264643dd4109327a94ae613554494833d5129453d5325e2c6334b8955504d90a08f727a5292f2a296a8a18d4a46c86c821cd93dc15caa8c51b2578428d933d4149c1b21b24c90e2ac5b84853d2322a26c8bb9452a253caea525386c88b2c414e4586715e0ce5b8a094f31c930938c726ea09510672c4cf0a72822ce58a669d8408b8853a7a2cea6a522666089489494eb08913d51b)
(k 9 18 0x10d3649e8b91422aa504a88c0a7a4a4af1410af4a52d0d925a678a095106692629d3d0669532825786c8a795e4b4b725e9984bc9333c4ccb958c10a5b89d1524b44b4c7096a9e14e9f93733c5c48695536431ca15141b2a08b0a5228457a4e1b22e228a4f4b74a44888c97e29cf508b27e1ec152a089916113a2e4869161723382048b13ab18688e65b83d8a984293a47cd106690d1f54102d89c8f6a983d972434990b727e4347b96122caf09cad627c2dd4f0b5a72544af43c6785492b05552b1522149914aa08959a211a344a0a7615e2644e8a123e4598e093aaa578459423d41d43044e8c7282394548639023e8639712844950d36423c504d915e9e813c4b5411413647498e679368982bcc4a3616731c2c28d95e3a54113e236588949410a949441a8a27a4d814a245414f426a3e95e31431ccf504688a71354a50749c236579720990c10968fa49caf5045388b3dc6c88d8a095e949ea0c74ec4ec6895e2e52123e04796259c5285793a116678a70a531d3b07b87d13a2c4af49c49cd923e27647cb90589163040b73047d23e23cf712f46c27ca095e7aa3218e142365270e62429d8910b124e578458af2e50d05b8d923e45841c68ade47c5449cb0e0b14e46892151c54d3f16b27ea086293d1b29395e11f2dd4b15328224c59c6c87d276678a9ade1b2a393d12f47cc707b13527ab58958910f69c82bd39057a72b591927c26a47c4f589139296b39275ac4789a962458479351ea2323d4b6859d355e47d08f5841f5451353a42a4c5504f744cab)))))
(br 117
(br 123
(br 95
(k 8 15 0x8f39457cc708f8528c210a4498e4c82bc63abe9086386395e39496863a3e9488c828ae223c15c9928a6887a84e90a22c20c3b8f515328c3d932344d1464850733d49987aa122424d47d02f93a4c8344b91431066387b47d5f03ea3e3d4b9842a569493e02143f22d5f10923c9592904590a4c87b2dc4842b43e8a531c22c275413949984c891344751330b9344a081f9471322322653921228e998688b9454af052a1215f0fc9fa269681f513084a26aa9190d14ac9b8b8a862a84f8469a21724585c93228e418154731f42648f3d40fa8c9010e526e4248a9ea20295aba31822c3ba3e1524048511f13e13e4587d4d427c4053554c4d42724595e25a5cc7713e9087492d0fa2bc1844848b1655748523e11f404a087d2648498e16507755c4ccaf46454513394ab)
(k 9 19 0x7d2748d8b9212578319161a227d5f0ae19c4244f8be15e4385bc9f28c46c3448b176394236319464bc4f91e4fc25e0ea4191e10e5785711927c23cbb05c8c623c8b15f08f2bc5289f25e3d98e16514255855aae0aa4d4d18a3b162b4b995e15e5d8b2a7e31e4bc3d8484a92bc42411657a82558b2a7e0f62328cb1eb9a8254ca894d1414e494857a42558c739418e2b47b0e6142319a2242424728d12ec424a08d128c8f4dc0fa4f851828c9d1724195e09f91527c830a194127c29ade282424ab95e2824252f31c5ba5608f5c49a8e525627e5585cd2913a27e5593e09f0a94d4ab1ca4189a8af24c1dc8c82a477264424530fa102212212508ad574830a915e284d102a95e2b48b07d15a145464d10754244f8c10ad212154af1012947b02315d2124192f15d15d1dc5327a5598e26e3942ad35256424a30c712b1ca202424c70729351f49593e0411f4775740ec6387710e2024783d89d2bcd12ed1f14313913e908a91374ac54c8f0ab03e95ea38b8aae13e20c4648f0eeb398e0548fa5b8ab0ee13e1525b91e9f83944f95627213e55a7e112305350ab2a44d4a304793e5b89fa8e13e08f4fcb705291e27cc7504282a989c9ca4ac9a95e4c82ac9f0770be6384f89c8773944dd210ab5044e4a08930fa6395eb584582dd3f27c2aca904e96e958484a92bc1d49f9650bb4b49c82dd7151423c5092b15a5298e84851450abe20c4549693528211620c3b89313e5c84296526ab084c82862b8c621c5313a0f68ca6e5784693f15727c22c4989f2bcc734513))
(br 99
(k 9 18 0x4d94711ea78b091950c9b92b0a0a8e2721434e5470710893444a4a15bc225212bc0ce4c8c35d409b51c2bcbf5051b4541121162acd1186574b8a721028c9090c14a51f047a7e45445423c52a324a4284295594241f4464c321241a3e22a4d86886882ac3f4e51f2828992609b3a45f93712750474aca28446caf3022262bd210bf25e44d2d14f4ec2144fc932768ca7a2422fd092062ca504478a0af2282c08555475c4265592523a45083454148425e51d4330c44c8c83ba5649a2a182464152a285fa32688ac9d21d22fd2947c9d052a321427488fa260a29a28a857c419a21f492a321a21064289314247d1307d1a29088f9864e847ca08a54644657113b23e68868942142909ca11f44d2d12f0bf25eaf88fa9e1429b8a785f14f1dc8988f90623e5fa8e8497625a2423a49d1215342754106895917422d4d1321955042e92127a0ba4583e932aa90a13a152344850d42aa428ad09917109950490aaa4f49d114275750990c088216e3c83cab21a45f93a0d25688902bc7d21c27c8909d22c20c931553507d15a0891f4ae91907d5049e8cd0bf16e2641a4ad184265592144b484976b28b388f818c99212b397e24c4d88f19a2125084987b15e23c4d8fa11f24c4798623e23c8b2941560c24c8ce2a4498aa9352824e842a36284618ac95547c2244c8c312657a2a24e28624e8994f09b2869788f60c9b84fd6511526aab8abae61a2428908850991868a95eb785784bc3f44c959262ae2dc978454af50c22d4f0558af5042bd2144c1dcaea6e0af1f49b0592fd470ae8cd26aca86108f294534ae95914a52c770af5544d44d4af4551f1d501)
(br 95
(br 143
(k 8 13 0x870ad21c8b4fc6196f0ee5756f1164fc1463b9ca4789e8a28ee11e9f95613a5c92f09e4f49a8ee4fca79190874fc8f0a92ac156439a2b78a893f13f3449c93d19c0d127e4d49f19c19c9a9565cace4e47b1ca4d44f83947b1863b83b857ce51514fc8f5142a50926ab78a8a0613a212a29ca0f66888b21c2741064f88b256af9720755c4b384ea6a22c545030674fcab55c21c55ca915d0ae21c9a93e948688b909e9092bac59450d122c549561729585152b4a44a45c9caa384e88b13532c4cc9a84789932a2e4d11ec22ab3821c45aa255d031654fc2a280a6a558424e54a537)
(k 9 16 0x8d85b85793d15c1529489f1163458328e24a16e55ca927a99833a064e88d929089a82a38b7a324cc2668ca06588548af08351c3b8b709596e459033142c22c24796f59c21ccb08746c4a48d95355c424b711613620c2748b0b72ac8da8e808a38cf99718f51c871651332ec8d909504e51162821dc3e9a221222c3ea420a32ec99a061769a9561ca34422a4c88b2bc4d43aaae3d44cd03101464849ca0fa9093512122c2022ec8f13a51cd1101146315032ac22c7296e3020d14fc72aca0b2a565056f55c55cbb1151ca7a8aea0643b2a14628c7b11e2ca558b294721c9a9a220695881a421a2a89092ba5d94726631440cb13944f48a9471191192ed6513540440cc52a445abe22a109574e526a48445a529b88084e9a22269f8808d12821472742a44ea024cc554959763baae244479a24846890e2e44797626e46ca915314c5189b11b30c1dc2cac589b59c1dd132acaf0899a246c908e54b4282688e50439528089f3d459ca785d89b4dc4c85d95660c53d3340d2f1010b10b14a4f50d115210a10e6593a1965887a9214a56f0688428cb2756f2428a85585888da029f9152522367284a49d4854709d26a13a728afa429982324292d3949098a07710630c5ac634cd03055ace51451468a06574275351034842524f5192660772acd104fa32819ca0fa3452d2ed27))
(k 9 19 0x48454c8f0b92a64844795753c23c7708aa8e28ea6820654cab34490936242478bb4dc4e4688275471364f8b905d9ca26d3716723c1a24e8b7a0210e5d85d93e3b8689410ad4e4a909b1721a22a4ab4fc22a3b93715a9aa2629a0be26c5c47727414d374ac4dc4fd2915630e0ee9784397b0438ea2e6b38ee4dc9f91e24c44c77146b389c91628e9e89c92527abd8b2a7e0991dd352ac1dc559352e41674545727e4e9a22724644e830c8f1262750907b0ee5c9293941a24e8b94ac28c0f22b8b11560f65189c90e9b81dc959351065197281815e3b91251c28c7482bc8962c5d8c59625c85d8ab23c62c808a698b5448c93a1622ec20427e558812241e4b913b24c770871154d48c8a527409d1dca307d20c49843996424274c315d6f0c30609561065886191eab821cc31623a49d07290e2be478772665d8438899ca5dc4694732d4512b1125744ac40843abaab8749ca0e94ad471574d52927d1f24e1091329585088f44c728438a312f12f2ec53c1f4af25e8c8a99090f24791b1627284792b0af51c8b1154d537047854933116578c09950a95cc770af2142bc42432c7d5bca3a76285374842262ac40499a6e32ca912b0558854dcc519624ce507711e45a7e15323c4042ec774ac132535531352e51327c27e53c4ed2111647827a8c9ca4849b054a8e0fa4e8b3a6627c5d88b32c27a4d4a90cb4851349cb7))))
(br 123
(br 93
(br 104
(k 8 16 0xbf55c143515134b45451f11323e9d8ca97208f15b62539153202ac9413d40b70f650d2d44c24d090752848f8505134ec4545348514e4ec8f97213715c5389f1374244dd4117246cf56dc0c61ec3a97e2dc438b79675c4a28e649c3e8519222265c8f509d42428d01232679061221352443d0e623623cf503d4244383b83ea262aa848f556c4843d55b10a5c8285274bc24c5c95723e8ca0e0912145084649d081232a98b895b1cc21537096aa22748f8a15151314310e1f53b13908caca3a846a8a8483b91f11528c47c51aca24c594468e2146146b28b3214a69720e62b65c91b2b213d1cd71109514f557c56c21c1f8891531547302aab21f450c899371ec8493a13b16f2a6adb1216eb993723c2143897208344ca18bf09d41c0f624d0723c2b68a9092329ba8e1ea464b8a360712e48d9094bcaf)
(k 9 17 0x1210a149c14231d614a460a0e14a9584d49f544809214ec2ae47cb91268c8959192c2232585395142ca948a2a324d4cd13915623ca28958e5464f5041a32a893d2525c935055a3e23c9f2e44e4a151443c2c519294564a28a11ea10e8f93533428a9591f5dc2cd270b94840b917d1f0ee23d3b11913547c15e8d8cf0ee1ea24cafa321193347aa3e59821d0f07747c514b316e27d2b13519a26a9392b119514565212ee5fad644c8b0548630f51d25597e17e2dc830bf2566285789310e598464af27646c8988717c4048c87717e3d4cf1130f52262f93e1660751a4939194847291e0f557454881464b396641c24e83883a6e2cd3502ccaf49c304f527672841cf515d4ed2b1074842fc4844096614a2cc9f15233c4b4b294524263883a5613e2b62dc59d0733c154bf4d5131f459417eaa84798a33c4b53544c44d450c50cf41c41c62a4e4eca50b3162294cd0679664acf51854115f0b893e9584ec7a9454ac6d13b46c4085150f2364586385c93e49c20e3394a13e7aaba06d27cae840901234b312b2a42baaf8949ea12225231ca51ea8383d55d20c5845550149c578948f546c584814d44ec4ed7310246c49d5d1729094e0b90e63b9190733d423eae88d23c55481057a521264582945c8b24389d1560ae518b71021822dc234a30e22bc1dc3e8913144093e2ba1425589da6e11a9489d10254a5615e28e5745194a1469d8ac89da824b4c54845c42344ea8a1552747516116d1d4a105f92b15c4b5071074ec4051f121284a531d09))
(br 89
(k 9 17 0x16b0a3344585410731191d48f84598a84845857cd944d4508708990e9697349c2043c87d0309464288d2e44649e88995324c9a8a08d914e1cc4688710a1b245a5611626a22c5b47ccd11911927a9789e91b43ca08b88a2a1e2e52b1452a64581cd2b08103f4a48b1410b62f8b94fc15c1462f8b622645a3e15325228c730cd2e49f0a5a3225e8d8b9a7a2968f91323c4bc54c2b91e559ea11e1b239824c3989691e47d4b12c9b81cc8b56c1221cd5708d3445691e2122b8992bc132aba8a0cfa8257a6e1264b5291132128f894913212132a29b23d84d4f528a264488669260cd24ca512726a15caf46c1cca285793214557452836545425294ac1b29388c92908b4f49c872a824d4f50730a90e6a08a508b0aa182a09211f51301cc2babaa983992726a9987b07d27c55c6c8f514a2a5413342447a8a5424ab2fc08b21e2bc9314e28a2b92f2e4a083d84988b5ac1f42151908b40453aba22aa099a1615748d95923240458c2651915ea092129463c22cb710e2ac55c55cbf0d90ab55d3f5042bc8f88b102504132bca7e2b84f45689e9a24ad391411a29091a8985781cc450fa5354515b0754ad2f16128a3d8bc9372565348d15b15a2022b41dd371ec1328f95612615cbf021cd91f44ca322c24a4a28baa829594a27e1392b447c8d1423a9455550931c2822e49309a8fa22c9999a49c58d09011663aaea2859d190c756c2a537424772260518a94250106894613e55855a8289889a8696814aa28cd4649388c852a12b385151950c49ca2a3624e0ea264a0a12808505192369b8a08a08a0ad6558b10fa899b211e0b3aa62c48b3642cea594326a668939460730ee49c438a354ca28b956c2a64587d10a244464e52acf503985716d282adaa62261168498e1165c884a6e1373351b2bccf)
(br 85
(k 9 15 0xaf095a7e2bc830428af20ca909a95e8382a54120e47c8f04393b41c1ec4188f142579ca0d21169094e0ce0ce8f88f06691618a8983486293e8498a27c7487d09f1b541045a123ba560898458fab584f9325052b12b1dd53022cc544c5292721290847c668668fa4fa6a25620c3e822c84a56628b388b1dc18a84a4223e0ee3d43d47d59c45a6a0a54fc66852a12479520fa0fa898f52361dcae846483a4e2bc214f5504514938b39ea999ca5f84247488f0fa4f84dc3ba7e18a0fa39a265489089097e4584f84f83b95d102838fa9a8938f51412448d87aa7a0f549d190830ee578a8a267299e0509321f44188b1191422768faba6688713b2bc0a92bd071152fd41050a2a4648fa8a0cf28e2047d13e3a42f23e8e92245e49097e28a2023e83e94a19e0fa0ee57ace2fc74a824c83b81dc991160fa284532bc1f40731dd675045699e1421f49f0504551f4bf5ad130a5276202182a2a3e14a508b28408fa47c75424c7)
(k 8 13 0xa94fc45935242a9a12959210853944787b2fc0bf2e48b11e5784f81d48b2fc548af5042fc9905797251410a4593a204d10a1a766785c49c916584908a5854a76a0843c578bf5ad2b0a105c8a12822987722d7917b2d627e9d85955509f2852b42422c5b8af25623e9d881344c707325210a424b91211ec5044c895a120f668a262429385c9ea1ea8d8409292a6212578a08b394e2fc8f820c81252959ea15e0a74d4f549c1023d5530e689823e8a9a24bca98429ca27c26443c2f84c93ec391925e959725b841c9f07a9a24cc3b15b22611e59cd116c3450908f17e458a9a366788a8a750cd141c4a51f11e10a458ae89f2e426e2e51521e0f68f94e0ee20c874ec264a094a13247c8789c9414ac2565052d09595e2e53922c23463d4130e9d823e4394156c16d6d116142959a2898a092924214a1429092d08f14aae852a76398a902954159495856c7161450a720ea0ea909395550931ca3))))
(br 129
(br 103
(k 9 17 0x46c7a858a324945183384ec5d22c464ab92156c56ca325e2428da1a14553c40490a1ac58868a913224c97857946628ab1271163129d8731460ce28d0d03f0ce5592f59d2527651446cb3aa25e4938a09ea5b413e505255844348da0216710293822d272c44fa3224e0a54348d8b92c4a0ab61611b2ac858a422345146cb124bc5649aaa214555c8696711515e639275054f2cc4348095b0a705451919aaba8a14e45a9e21a5c81cd571567a82e4bb146146458f5156b385d8bc90146c4055b045a32484434bb2743d419c9f8a3464ab49cbf093852a328d8ab24a14a4843ea1a0812cc869255141f455851ac22c2b39ea65863831cd10d12ac3d5330d12e45849d8cc9612e525047265670b92ce2ad53093a828d853d1b1720568339512ac4728c5c83995e21c3b855996b3b1624e20c5589c9723d420c5f87a8cd24e4ecab0bb21d6714f17249824e5f8f5119334ab0ab16c8db1615e2824e5271611ea559963e89393b1726284855904cab28c857a9a4d40bb236a795ea0a1a8385d9392324d45642ecb90a546456434497972a8a8a119202a78cb1565782b222cab24a4fc9ab16272a29532024641468c9027a89294d26a24aa89193351f)
(br 97
(k 9 17 0x998a2264af976274ab5645853b19a838b327e20e1565d92b28e9781725d8d90bb1572749f14743c51d2f41cad93f21c0cb4cc434bb1664fa4e1961ea2b82b9263162b28695341c4ac2e49ca0e09f13a2f95613a298cb1664384341b93f0bb2a6ab93e3ba3e25e15610e2443c8a593a33545097956c584ad0123286a3e4fc56443501272878ca85593e9384f90f4eca7028d1f2ac538485410ab0eec593b41c56d2709794e3985046d10749c958cb12146c10e83883a8e5595f27e43d610930ee2ac2388f8bea98b694d276242938a6935242ac832d2158451d0715914d2b293a320bb41c32d4727e2cd41434af05594e136232a3ace25e2cab18b193b5dcb596712f55c5783647757c4050f4ac1ec93ab62824e42eca08ac9268089d94e56d070b892d2ce4d4a58cd1d24956306d0f2a281463b92d28ab98aba0e52c9c8d15644e51947cc70a72b65644fc9589face56d9525e0ea8f825eac93a08f93a43a8a0ce1d453a1a46d710a2a5656c4348b10d26c8d9321416544da0e1b240499a4e25614555d1f2ce19c4cc49a7e2669386591b41d5f10106725e13e83a6629c0e65390e22c22c518218af21d1f11920e435272acbf)
(k 9 16 0x30aa211617e43a3e23e5384ea1e1554848c935282534274a384e98ab082348746caf13317143c484af18341c9b04e8d91354048729a51c9993f15f27e51cab0570d12be4e8ac9352829b88c937534868a09472acaf14543c051156998d928e4047d13722c9f0bf29d2710721e09b2fc5385f88115e4384093e9b89f94d2328d8598538fa0fa9b9567a86c9471412424e424253a1a3da8e18128d0107b47c5595e0a51765953b20247c7d11525a22a2942bd374ec8fab21412ec4e8599b229c50a8a1b21412421328083d94e24caf1212354f26c2ca28a9c81268f8bb4e5593444eca110f11951d6114713b29c8aa425c88c815529caf51d2112f0894dd4114f0a7136a385f8a0a8e494b2ac6454bb17112558428ea783ea5ea0879364484554a725e12f58c1368da9e20c3e89f15ea0a022028f99a0d12fc908465412726c85d8aea6e1761362cca52ba1663aa82282aa84dc8714f29415e4cab629d3540429c242578a78a78f653ab65054749cc7)))
(br 131
(br 103
(k 9 18 0xc7063ab68793b06c8a08d9302b392131c2a49095e29a5044b457a4210aae886890a12242a7863a4ea9a3622631ce526c31c19a42454d1f1eac584791944c08a8c906404c71023945492f18125a908939130af424488f53442dc688f510d2243d4ad18a23d4156c61c334c727c5b0a90a098131d29063a52ae8e51a215e2a49386055b2946685796286816286a4e31d374ec16121a2a5672866c8c7810a40a8263886af696884a423940e2869212bc50cf526c1cc31c434d92a62bd0915d21a3452710d1b26686388ca1a9da365184f84f92f1d22dc7d093859d2d44c84884aba3a5410e92ba2ca4f44293524ab3ac210a8098e1611f4464750e94d42ae94a4a15e15e9293550427627d6108d294978518a55050943442410eb384109b28c3d4bf1273a54108f21226e40aa214126a308e92b211e9c962728ab90915e9088986244356523423ca9282ad84395e22613a578b92c428c9f01f49f3942c4754642bc928869794b40852e4b7ace4344995d5944b4244af4d431c5ca3e97828c8f1727a9a25d813e5d8a318a9b92113d1414d490861d6159c9d1354a41a24d58f2420c63ea362122823487d041a825284d5272bc15e588a34ed0d32c23c26647ca59571d24fa6a11e20247d352a4132071584548aba524047d4d413a9a8ee13e2a4a3902b3828c9d8cd4d55d027caf4e455d2154c13b2bc424cd55c2c4668504af2ae84a66266504a30631528d89a890ac293a1a1621765c8b2a120bb1f51309a95d1f52704f95e153174911621021b4a09467a9a211e1f42ec49c5793ed58418c511e3a43f09107d2bcf51091ea518244f50bb10a93aba0c68d9ca15344c2bc3e86894125a405132ae0fa9dace0fa66880a3e15e908909570a35050d04d54144ce931cab)
(br 101
(k 9 17 0x14e2a4434af10e0a34844850d2044d453c9a90f20424a868af0bf09d4042bd2927a9a9523185645895e2aa31486a4221a2bc1f5214d421286a1e3b82de3e8812ec18c2fc4249d5bc50490a36c78504a38c6868ab051a9e043a424e95e434878ee7283e8771024dc8d8999563e8a34d41f55d057b062b23baaa2121569c94210e14129aaa8939424e8ab4848f851c631862963ba1a68828c5592908746cbf0ee2dca784a4bf0ee1a24382756108746c5f92921a2f97616e8f84d8c343c4a48d88d15611b1f53511b1561562c48d946688314ab3944249d9271212ac94a1a57ace16121a4a4af2be47c4244252915f44c618ab5bc2ac2fd5f16347ca310952c4a459d6121a87a5613a20251c99a4213a9584e9272669a862a762ae4ec5194d26a2ae579272669b83389988f90a5787292126a93956133176938a30a34ac3d48d4a40a54cc94a4e1564d8af052a761469b8998d952ca08c52524843ca1212728cc34349f)
(k 9 17 0x29e4245715e36415e9094e15e4982a631a021392824c83a96e2cec19b227c5044ac1549b4043942843a8bca72a99b225655d3b24d1323e0bf27a15e808a549c405090748968fa21250a0224d1313b2968f85399a558528a0a4a2b24651f11f24c24c52a1214114a56466a7a4e4848ea23e30247d35126538508af4d4468a10a115c4d56529c26426c284af242538cd1d41ec53a3e2821849d057a6a4985049325a4845789b11247ca514124242a520ea33414e3a91f1ec4a4a68a08ea2a86890a21223e1649929421455855099294295354bc24c9f40425e4ed1314a27649ca79412bc4948695d3343942825f89395ead8b715b4bc4f82fc9b15c8f8a51268489294e6c946085142b28a714d156604af0a74b49d84f4a72b221e56424caf4d456449d35274584a090a24210f28c930f25289ea4a94824c9a93b304424d10752aa4d5810931a29c85193a8f88f81e430a6a4c89e8e9106538a313e26c1323d8a71422940a31d52126c8f0a08a549c505550834d49d1810734842855d1574d49340450492929066a4a9d850d0d2765047527a4e41d447c92946ae8cc95d214404a094a6c9861290cd4845c89b1025385089397224a9d89d963163494cd09f44c06329d5b08d99a2e52953d6120227612126c44ca51841ca4d93511e93a8209f13c2269794f1747482ad132fc44d210631254a4b90469b226a5099a27221e8988d99a19a8fa763e824c3e85ca7250444c7356c535013442e4338550671392425092d1d4505250a128240421521294202504a30a31029e9212744b43381dc9328c4b4499d29a84a53b2824f490a366182fc509262ca5748d043541097a1a4aca1594408d11d41c49c87d142c28a78b0ab29284789297e2b6898ad99aaa83a9294842265084991f34436541141484e5424bb)))
(k 9 17 0x14712f31c18eb88bc95217131ca8a4a1d2728b0a1a15159ca190121a6884890d16715a278c516e849362129d92d51d0d2860e631caf1ea3a49b05347c26cc509b27622c8f85798e136948811c43a4a193b23e56850c8f89b15e638ad967286868f529c2748688b2fca310912d042a8a9284255b4043a53d26ca1a3611f1c45181f4749364044251f31c1dc4bcab94728a4d8ac89294542451a268684f47714609f13a3ba2656c4349b34431c344a2857a1a4d91350c21c46c86a8e1a2ab9271574d4bf2ec2a427e404a9102948a88949022a24e9ca08d102b0840a8a688495090e94ed1b04cca292926d2715e0d156474a761a289827d1311329414aa297e28d09434cb13d17326c18e18ea18b996e4d8b3aaeb8844cb7146c3819a5b936a289382644f26c31c4094621ca1ab62e22dd4b1712b651422c57a865d8b9866a122bc4394346c1cc2045c83b8e64343454355c29880a4e19c1cca308132c334a727c49ca1828c578cb29d870e630e46c8708110eb882a4930f527a47c8b10e1ccb705b27a2ec298cb1dc10a68925212574a682dd534e47290d13d4a55b0770612dc938a719aa284083b83ba76b88d10d147cc72344f44f53b2021168f8f507d4cc4f4a71451464d428d393442dc868b9252176a28cd1ea929621ea25a928a284cd5929a50c5655b4b4a887a95e4d8409452ec2ce398399362ec6390d364ab8b88d114524a84886909404345395cca591b4bcb3))))))
(br 148
(br 117
(br 141
(br 85
(k 8 16 0xa11de484589331ca1211ae458630c64c87d0c209e418498b122cef05f88fa42458e50fa3689081324992e778c113a28c8107d13f1de748d714120c24d2f17e47cc70814cc8908498a5484547518a47c47cb12cc56c2a4bf1664bc3383d4bf0ef2cd5704bc933bc970ef17e4fc9796e121284274ef25a6b8e62c224e2a697a920a135c8fa7e2be334439531534f4274449d24bc6188f92f20e4998e07aab6939cab2854c5997e2324f4a49de1661de2e63e92617e47c22cef10627a4bcb32145cca157417f0e53bd5715e8c83084119a9e8638ef41c394b2a92a08a089d95e3bc3bd2f1532ba544395450b5aa657d491534bd190b9abe2cc97a3e4c852472afe11e839734ccf7)
(k 9 19 0x26c18e9d92e28c1250b91f42a50920c4584f4589de0a64588325d3b2bc31cbf057abe0f72a4a388a95e2565187788d2cc2ccb120c47c4ac20cef2bc518b111f2cc1ee57abe4b85785fcaf10751c50d5f25d530470c70c50f5174b307a9663992e978a196516b2125988919620c3997e438638b986292e7788f0239de47cb30116b995e23cf720e0ae18e282578a927a239de0af27a7788c8cd2cc2c259857a5641cf725d53025d1f2bc4da8e08e08e23c5998e26c4acaf02ba62a9e4ac7a8c71ee18a4c96647c974bc234a08af09088931c7ba8e4ac1f4639de276588b320c11ca30f707ba8e4b93f11e659260549090c711e3bc7d24c504b31161163bc7b12f28c1413bc3da9e2a6838cb146116598a9a56af88e25e464959264ec7a89594277849a9e28c2bc9b0f72424ac97a662664783dd531622129e88ca6628c2852141c4ac999960f553c24c5896124a77877849a829e89da421269592714f3dc3dccb2cc970399de5bc3bd4f15341c09e17d3f15e08954c5ad4f09329ebb9de49c3307792617c358af1964ac3bc53d532564cc9711e7b85bc3dd4f3bc93a761ea1ee8c92b12141d5f5cc2424283343e90a598778a316229e25ea99667a80fa7290a2cd331965f96e15e23e2024188f12f2742bc41c8faca4998e08509d2c4e52425f84ac5b92722c49c529ca658658bf23e5984b9071ccc3))
(br 131
(k 9 18 0x284930cb26612e6296e28c47c2f95612e1966291f30c314a09091422924b4658a11548709318a3a82e4c52145251505d98a4789d85a5211531069d95e2a615e18c9703e95e4188f13619a494bf13b2865d85091f10a5190e2a61ea3089909fa768487a94249823d490c218a3d47d0c51534fc7aa1225e54d2513f0f7525330668f71623ea6a5585f9151093d429a3e90a26a4fd252dca912b0b914215d4bca50a52a425e95a4a8492105f9829a861c4b87a498cb142334294af35c27441897214214bf0a54bc4fd1909090a2424d5332ac162a79411094aca49ea07933497a4a3e83581522b8ab2827b9ea21492895880a6a304891352568a8409011824e93210a0c14d49d0e94ac1829a92f19a8084e8a50790e625c958a12da498852929084e84ea428a82e52b2422565088f2ecc327c2dc2ac9fad64ac282b59061ec13a4192b27c1ee4f8c10e950427c63046ae627c73083084ae6409411ed3b09d93213ea090950c40495a5e0f510a284284c10ab2bc890f54042fc3589f27417e5589f0d67b8428b724a1ee9d8578d63daa60f22d67b8808c11424c8afa56132a988aa820a51f450a4227e2ba4bc750f527a3dd530b0a760b25094a4850924c24c5788f04711e5284789d0d64f83a49093d25e2bc5b09f12124c8aabe508749561721f44989093a2125092e142142748ab15e22a4f835ab21e427d2119a41986638578588fa2ac6186193a0fa548a11321260b215e15e61a42d28a92940fa548a10ab31418a9d95118255c49aba15d1f49982aca530d2165431451c932864eca982fc5ba3299899614544ae93306093e618a51329a8559ea2a22dc528504a90c5484af0931593142953d4ec27652a5a07b48497942151294614a1154294508ea06d61450436b3207924c81047ac2549ea8484293b16117630caf25e2a24e8478af30454d410851332bcc50bb25e30ca1494ef)
(br 132
(k 9 18 0xc524c53ca2a5a50c9285b8934ec4949b13b4f453cf50871860bb13a24c59a7a638909ae0d718a284618b34f4b713e1ae5186589309351c24c9f186a58a98284b714331c59a7615114650aca2a628c599ea16554ca189b0b327c5195e3157d2e22cc31d3b0e52bc514f51694f42cd6d2ca31661d530c528c930c394b2dc6389715e61a5e09730c4f8b72fd2b0bf0ab2424ac9e9061063d8a312617e66c4fd655ac5e49591a2e657d7702345c9265789098e21c5f8b988d20c52c9593e1ca4ad4351c1ec2b29e95e13d1ecc718327c4f472aca11a5952b4ec2a251872a4224c1ae498bb0b490ea1a5617677824d8327a126958bf31c27227cbf1563d49e8b494b53cb34bc13e28c578ae28e5f82bce51de2042fc9f21c166658659ca1262749f25c25643895a5e1e427d2131cc347c27a8f863a560b60b35149309f1ec514ab1140fa25e50a562565988f19613e4f465a861426153712f2568f84847b25e2cd4f1512fca50514ef18ea782cd9d0a165454c9db0a958aa25614a152638a31532bd2f13f15f47c5d9610974ac9f04f98e32d3b12b17631c53cb312f2a42cd61047aa69e89f95f47c930514b2ae625ca5a562565496127a5b89b824c41a3e4ec205373bcab3d4f7)
(br 140
(k 9 17 0x1662fa499ca282428ab9ea29aa58a08c12a2ae84e8c14b44f9524bc9d96b18615e10e1024b93e28a9d9ca0b35ac57c3952f57427cc33bc0c152cb89862e2978a5a7663a3e16530c18e55c9f0c730ce510ea182dcbe9ca276928f54cc2a46384e897926779ae2ae13e6182d649a5e4ec5b8598ab54c1ccc33bc2dd331531662a44594126627cd7092a5e14b274c328263a7e0e528654d2f4dc26409327c58abaa594f14b0a494f2655314616d5244555d28212652d4f2cd2f0a48e54bd430504f514928672a5e9f8428778b311e4c8c08af1eaa082bc9914622a59859a8697a6e2ca16655823cd717e27d5316e1451ea6687a95228a5ba7e2a625e598bf0978fa1eaab93e28a5b9de0f6156978ae97e0fa1ecb70bf1664f84f95e72a660bf5acae91f16b4fc4994316b27c5b9167b8558f717b2fc5b89f02149d394c70a90f708b2fc5b9cab08a093b16d4bc619de504778c715227c3888b2144085b996ae816632d4121c584c315627d3f07110e2044ed4116d2c27aaa60ea2ec4e865a8a6089d84fa5e1525595d0bf54c5b8c30bb0a93d44f85498a294b30b290a30c8f8449ea294c74042764187a9de1dea98c30c52caae8658a92ba3d4b32c5271330ae9d2a08c31de47c2dcbf0631864f89f8a09ee12e7492618653c2dc9f1dea588a9410d74cc27c870a5296b285b8f523e21cb104fa3e2bc5f8ef30c52c2dce91ae49abe17e10a778d70a0a9622c504f52dc1ee4f95e13e55ca78395ad3bc9309330d530a51261d2cf87491f30c3bcb10e928d3b0c12a21f4b68638d716e2155d07d21c50ca993e1515b4be8e52ca2caa58b6abaa084395106098eb285455327caea4a08e2dc5954b0b325c25caf11f2fcc34bd2b)
(k 8 13 0x12f24e3143dd5d25615d19693832d2718ab58aea56458598bf0a92bc2a4d716e16e9386b93e18a97a6617e4bcc30892e62cc3d42249f17e1260c24498e4ac2145592f2765993216927c2a44c90613e5183349331d4f14f2ba15f5745f8874ac548a510a3d49f2c43d89f09f60c27ca32ac24e4fa862cd6b06b93f53c4395d16b1462ccab4ec8b06386391627457a5625652cf503593e5f8b330d1f09b96e1272dcb313e0c3274a098e26e30caf0af26627cd70508c384c966495510c713e15e92ae2958929520b94ad5d12b4852f0a484f897966959371712a4993dd15)))))
(br 119
(br 141
(br 89
(k 8 14 0x24d5319e4ec4ec5b89d862a7a439215042ec214c716719c4f48b1ec25d2f12f2a65f8a99ea2153d3645094a2323e847ca51714f5450bb26c1ec9e95e0b1464749210c2a769e8bf69c2dc514cf2766684b85896e162538873d45d0a519a2820a72953b36429ca115e14e36428453a8a6b84f445102504978a115e8482852f11a7a8e614e0a724a418f63142e47a9620bf61c29cad90e9784cc7b176a982826c89b19a2e8928f55843d52d1332146296e04091616e398b904c86611cc72142e2408a4a82544b08b1364cf052a4215c4f54111a54c588cd12d05c95e628cd3a42a24b8f518e97926a7853ccf24e24c558528b0972728234b91aec288f9274d45dc334b70b12ac29c24d4f4bca984992f4cc4646ca82a2843829d771624bcb70b12ac4cd533d4f7)
(k 9 15 0x3d89d8b9141424276a08af24c7a9771cc588514d709d9411ccaf17209e1cc548933d40f552c7325e849270a131c0e6578b110a4baa613b29447caf07335c35c579061625045388b49c2c4728c724c2bca88b13d489035d410a941c8f9494ec28220cd72bc5c835d5d17329c25652a82a28b588b3d45ccb08a98af20d273dc54c2c4b70d90408409b2a996e1093652f12f29c730d90d95cc998092aa6ab8e6a290a67853926149514728cd0e524c428af0811ca7a9272244b45dc2dd2f266b996b12d0c72846c8af54c1caa99060fa3a49353c9b07d14a2e65787b8c120da71671eeafa861cc484a08a74cc25c7b84298ea98418972c42e428aa1abe0851724b8a62ba878318735cd770538e612720caf057a824955317207354cf5153424ab04cc8525c5f8849569784246682847323421457a82b98a0a661674eca79332c44cd2f0f514f1ee3e90925e15e23ccd54cb70528e611e9984d899874aa6529270b993625ccd2142954317347ccf028242aba3e88b172052a8245841a861ee5242e53d20eaea76276998a996115325e2dcc50628fa30a3094a136728628b951466a9e1ee53cf505b98a2fca989ea5e3350924cbb))
(br 97
(k 9 16 0xc72ec9c863a1a22c22d570af5f46292d4342c51f1422144345ecbf294a2a4e1614353f05da1249d2f062a4e0bf1ec2d8468832eca495e4d4294c715b3d5071430b095e868498f515e8c88c8cd0f54bc2b29292d3050714903e9821825799a4b4c084e8cd176ac8a291912658a1e9985150f18e21e4285088513e938f508b47d4b119119584588464e51ea5242e28c98e9794305094e2ec9f94b0bb4cd250bda7a90813ab08a518a93824c4e9ca2c51943457c4f850a7223286a3e1351761769284e8bb3145b11915e0bb5ec86927304830c157c2c4638e910e49cab41c47c4388ca8a28a9e88c96211952c2cd3d162728a28a10ea6686690a0cd584a58b11714f4a51610a54f45898a87a7608b4641268c8732726388c8e91425d8464f50e94ecaf2420e92964fa3e0a7126a296d040a3e35c578c14f44ecb11452fd0f0398af116928e51ea13a8f8284af31451416e6389d4f49785299a498204cd25e484bb4252b)
(k 9 16 0x9386684d99e21454c9316e8c860a7648424c3dccf16e4ed0908507a99a314731191ea54866a4a2126084994f23226c424284b74949724224a4ec5283999a25c62a1a0a14343d51949d2f10923224caf83da765783d81ec9f26e49c4b8d754c4244d8cd1ae5b82c49f0a7962538d71532dd3b43c0a99ea3e8af27624a2a6399ae8c92115d47c1ee28aaea3222c35c97a82484930f71694bc1f448424c574f71cd2f07322c24c24cd7505730d912627a638a29ee0fa57aa62a628a7b90615e4fa129584bd1911628e4bd0928a43c4654f1f41ea5ba4a47c1266693d4244252f54c2ae2dc53c84a1ea98e62a6424ab03e87ba1255c92884a3e21255aa64182ae43c9f16e4bd4515e2a62a67b84991a126a08a98934bd09050a121628c89ea3e7aae620e4bc4249293ea18528b0845a32574434a749c958434b90c523252a5e2e62e6ae91947c4e4aba4a30257424e528f55044bc4688329c5cd2541c0fa1662a62ccaf07d27ca51531629a84f98aa78a70e91ee3341f44594aaea1e0f6504152a08ab0831ed730b70a11ec5047b91e14a66aa609d1cc50a5e24e3dc9f0c502952725e3d8ba2424f46b1253344bca28f53dd4307b24e4bc4f9662562c29e94120e11e90862a5e49a129d8464cd28a2425c89693b14f2ceb9a12067424bf13b1421ca8c88c85893e5784d4af28a608b993b1ea84a4e16e28e849214ac1614659b1472765884b59b1626787a89d98aa085893e0e64244d4b73042fc25cc54bd070e920e0f654d3b08d2dc28eb597e0f615e499622325c44d4579820fa274b127d0f4ccbb)))
(br 123
(br 101
(k 8 15 0x2ad650d74d4a28f51411260570b29aea49269589da1a10921a9d8f61ea5149a8959062128696e0a5434a591b33c8b0a788f574a794a2ca999414ec33c26a67aca14724c8d28214111e3e8812acd71591352952705ba362acf502ac572942944190d05594a2dd2b5944f47b42406791652a7649c234f521416e53a2a548a087a96e1ec5acb10f5234282a5933236af84694129e14a9391528a3d48499e5984353b08749ca2821ca09334ec22c3e99e0e2256a0a8a0614348c8a72aca50558ae234a89413d4e5)
(br 93
(k 9 17 0x21e232b592f28223247c1f45083e90aae94f05f9162cc419260734bca7145504cd1630a38b2a5e4984196ea795e119514514a38ab22c51d4f14e4bcb90a2a82106a78a720e47cf505784696eb58b5a8227c31647c9f0b293e578a28f52dc2cc9311f20d530a113d2bc7aa8e0935142cc8f8af2952f4242949341cb384f8935cc126a9a9e18ea1831d074dc21e10a52aba958548c713e478a78afa3e4ac830b98ae8a68386b286b582dc47a1e2a68f8498af4342ba8f906458454c70a143447c5089f29447c8709f05b50c318872e42a48692b25e394af14623e7a94e024ca543565106514728f515d4ac9091550410286843507106528529611025c44198531c2ba6144fa56a28a78b898e7a84f8a348458441ca52a5094ec334166a293514249c3353b22c2cc25a5985597ea085594220ca5050a762766692f29c514a782cc931142cc8d0e52c420ca514e11a509721725942cc4194a4d4539412bc25e59454458a8a49842935334121214b94ec19ab28750ab4d4a11510498b9aba2c98526a3954524210a9d8559422a4a50a90852cd27090a9e16652854aca4d4af1f42cc5f8458b725610e548b353c558a73d51b)
(br 89
(k 9 16 0x12621e6790917f0af93735c9f11921a978d619a2e4a796e2321454646799a1ca5c8f524e13e868b70f54254b0b91193347a82051911925cd70b9484848938e54dcab11f08c93327c27d090972bcd709b9ae4386ba1e282a78498cd2fc1627a96321253c3d472a822fc808b9142365450ea4d4428a099a1714fc8f94f3d577040450aba4cd452822827a96129e28a84aa65b82a64396347c22c334b70b747d770a51774246b97e0853345ac9727cab0aeada4f443d450a52da8487aa822daa48a087d5343d55109914228aab94f15742410284884a822a4f50a09eaa488495ebe86b8505193d45143d48d42431c398639325283d487132204ab14121426449a2ab8a5e95847c7b2be2bea097711e10a1455c49094a2e4578968a78f614a25cab35c5c4e524e2568a829d710a890ea48933d52f1150ab35c11e498a0ac62fc438b8a5e25e6ba8a0bf22c23d333d42ad27015e31c8515249a5aa7aa619a3944f53514d11a141214cd5143949aa4e27a15722d6b0b8942584a8a9e29c1f45396229e2e253a5e7a96e2a609354ca194a3948a857a6a1261ca8ca8a149286a2a021451328094f099204b09210a55053d33d1b)
(k 8 15 0x518970a921c2a41ccc72bc31c2a4a14242125b8fa9793306395ea08d62824185b8514b74253f0638869269794e08b2dc31c5488b24c538830f527621ca347c28c8496308314e424732a64f84d44654522a668668a9294295091465f86384c8bf5743d4a2a120fa424a90af1454249f8b58a347c8b0631462a64593e126538b885f4f52ca848aea425452f0a31ea594a2a8215327c13e2a47d1125793f0f52053335c2a66b8bf042a92099524589333d4a90d70d74ac8109eaca54c54d2b4d41ea5f9ca0a52826b8e548423e498358a70a120ccd10e2d64bc5f9ae13222caf05f9164bcf531c5742bc9a8a54843d41b25289d9ea6b86ba4e5485b8409ea33ce514f0b911e5284190e115090916a78a7604af0a09562a4978528a15748a9ae3d4c728d1b))))
(br 131
(br 99
(k 9 18 0x504509430a11095842954128c204cd0811f42e4e908f4bc1d23d8810cd27a4bca129c2ce575410ad08123ca319a11e0ab5947d4bc25e4f5411c42cac09d2183183434b39461ae9e8cd1d2b089684b48fb0619cb39462ba5f52f19a26a2928a9d250849d4921a11f1d55d15915928d350a14544d4e930414e20c20c9f27eb581d29f83f16c4793617734e9cab613e58d5f09f09d57cbb10d2922be9aa762c622a5d9874bc07557d6509f13557d1f25e10d28c668792a64d490897936528b39352924e45d9ea13a4bc20caf4544717b12f5bc4055f23e2764f93f25d4330c4bc4bc9f13a1462824f8a096e8485053b15e0f5276358e917e2dc931411731091eaa0926b595f090897a122fc935dc4f84f9412be4189289295e1068494606b2bc4254110915c9789f54cab08112e43c146af850ac2604932021e460a1e0e64ba7a27a558af91f20c5a41ac8a98218255855a821824b825c4324c3d5014bc3643585097610ab08c094e15a8099a0934ecb19d216d4552130d2b0cd010aae9369e9212dc3d426d211d22fc9d92614121e4d82149b3a49099e26a11a4c94107b0d721229d61142304575414ec276528f515e49866874a1e2828499e5182147b1535dca0829d272a64247a8418a34ec3a5415942943e8f52242125789b1ea4995622a334ae8791432be1435f48798733443d3d0a3304534a9857ca350c5753b0d74d581282b288f9350a0acaaf8af27e7492130d1b)
(k 8 13 0x24e334a926a13729e4984e95e8682bd0d59c3349792127c26a5788f0a5424a92ec334939091ea55a6615224e8d88112127d4314908109ea093325e156b3897aba0fa5454911e4249f057a6a549769d833c12e43c870d91425b9465487b04092e13e4ccaf14646c4544fc7a8e626613a398a312695857a5e26628c9f2a4ab0508e60e625a24d3312e3650d09711512e4e9271824f89589724e1611b4a084d9028684f93514213e8a8a523690946619ae16248430c4f1670c5485331214fc28c90a562b2485351ea046b06868bf0ab1ae9a8608a3232ac84e8791860af30c87061a1a8790960cb39469d85f8578fa1ae3ca560ab18628e6ba669093e09f42409f27ec1a1a156b385184fa1a5893d4ec425212363183e94f03ea7615eaca4a3d44eca712b13e848578ab0b73d42dd3b19e14e498a0a128d849cbf0cf28c5ad2109395e3d4b10a31629d890915505332a4cb))
(k 9 18 0x1522762dca305196e4589d8af1ec53c5b8404b714e525330d90af4cd53049945292999254bc5dc51492a5e12f14a49849a6a49424c7554d2b2cc30427a15c3045b91a499161162dc5745ba7a59c519522ce3d853c9987b1469d9666584685193a30416152c9e8c512e1964e85b8bf36421ca14ac2c2a5a764588a85152b24a3148b09321a514629154fc435352042941028687930436492a5e2fc30465a7a0ea3996611f1425188c8b2a7a0a5464a4a1a4ad3b0a359c4ad2f06c92d5945951f46cc730c22c2cd0909b1523649d96e214a48af2ce19c14d372cc2cc0ce59ace24e4d859a6e3d8869261272ccb393728c4bc408b129c276468b889b4bca59ae9982bc399595ac9e8a2927045ad6152ae9aea586ba4a05752c52c9f14b1ed0913f07114b544e50d72045985f93e28a58a66658ad85149b35c49451484a7a658659090855149d8629269f851a3e29629c3349b25e28a1468f9d263810aa28ba0853347315e17752c9e92f35c1cc4f52542465c2e91f4ec35ccb2cc4ec1f4cb10926ce546ccf)))))
(br 129
(br 85
(k 8 14 0x3e939454a08b3a4e4850712129c24220e93ace808b310d3bc0ce8a8519a27a84487aa8220251c839320be5e441c73063a827a8fa28226417cd117e1dc39a1a2726284b49c93229a4b4224488969ea9c9a21dd011cc7d15a224122b2915344338fa0ee4b8850d1224409ea1651f444a1aa0ace1221ac112358359227a8489664341451cc52975504610c521a2cd330c717e41c7d5b51317321a1de8d9215240e2404489324cc0a895e489a21674e45e54525a4c9ea0fa2bc3d4d12e44b45e4245395c426abc8ad544594514f5165454d11394cd130c713a538a890124266a3e316564688b38b494b62ca2aa25cc5457905656518b2caa8a2609a8fa89af207d44c66a1a21a5f8a89de16718e8a8b3aa259a821723d45793b52525)
(k 9 16 0x778cd2260af44c5690f50c48431d130bf2268682e50718e8085caa25051312119a538bf50c5444e95318e3351f5ac274898a912223e5ecaf19aa785146398744c504a890141c4ccef06b5fc434a0886a42a1862a929d84e88f98e23e5c82fd4343c50c5ca42a5844d0117e33490847d455240cec394b0808a6484a092e3bc55cbf53d1b1272263343598b0358e629457a1a1122265683347b29cc70a9ace274a186288a98e89844858a0e20e68a1a13a15e8694e9d8bf08106b31c9d8cd13aa580d6a0a2623e53a365186685053531c8988f91351421e6392123e204334b952c61c454868b615e2a2688689225c82386688715e3d98e2fc5f463a96b58a7886886a9e59c434b945459c8a9435144354910d404524a2aa29d88f81ed730cc2e4579a229e5448088e2ae49cbf46cb309c8338a514625c891844348d854525334484b914c2e449430a9e21e2e6928ee5984850d12246c2cc35943113435411492425c97e086a02544a4825d014d54f063ae2545391510a54355d17149412e4d44344ea8a8994928614f44cc717e49c2264b88697e8d92520ea08fa03393a1ec4b8a944c2fca31132cc13a24d4512e3e84383306b23e2263b92e578544aea2a5b449496949272b289289d564524a897d514b9344bb))
(br 137
(br 119
(k 8 13 0x16726c2a249a362364ed3f1cc4cc9b3647a91f1334ec14c9d91f46c46c9d91f1ec9710d49c46caf89d8f51cc5f85b2cc16c46c236a092e5cc2e45b0b7152689262ea4b45c42cc8121a6c8504813d41f4d126cc70930d21523985493b25a9f84ec9764c25c8511b61c9c8ac89c9a21a29f8d5a821cc2151b31c0f54e41cc8114524a548d131d6307a92e9395615f4cc8d899a3e26a51447c8534447dab1455044d4424af8b3a66b88a288fa726884cc8d92621492a82b985289997d091425450914942253513524aa09b21331334d551171494848514a51794d486a821992e25b5672865e4d14b4bb)
(k 9 17 0x5d93b16c504ab17d26c2a55315916b24e26cb1a82cc85daf60bf56c9d8b387a98e4cc93859cf51f4ab0ab2ec2148a8f55ecd116f26e54c266b39272ac6383b85594618e3587b1670fa5d9433445bcb19267281f4c72a21261121223e8a09d20fa68901125544ab0ab4dcaf13306b59cbd8c70af1dcbb09997650c2ec3456f07b1569b868946bca5a09698e2724f8912ac4e4933d53516713a4d47288ca361362125d8c51092cc810488c74b4578869762cc7aa4a10a24c17c39aa64d91b2bc24ca51462e6628bf084a1a494bb166388b786c8e51533d4b309f4fc365355442b65984b87b10d1dd3315321a4d830946588b28a290d1f47a824c730732765983d4b32ce638a28c514a14a28a4ca5a86a124d41464c90d1531152a49b5ad011591592eca282bebc976564b8a6a2b62142140f64e95e5daca22a2442448511524a2729a94510a5dae62fa176b89894ec2bc26a969460ee2bc9911a2a24e48512d1024f96614618e2cc6b0a34ecf509904caca2caa2a5a18e7a8245251652144dcf50b5aca21ac4971454af26cd143c2020855c4265014fc24442a825784c82bc735040e63ba02868810214731029f81dc9f8e620442a8211e2644289fa128095227e4244fd3314550429a3b899a820eeb8a1a13f4348103ea764f92620204fa82448bf434a3084a021329a8368a926a4894111b4ec4cd1f0bf11a2050d2ccd7))
(k 9 13 0x21a2e21728c9411714342a442a4239a5a4ecd71028687a93b2c42a4868815142bcd10a4aa652c9d881544544b943c55817d5ad7316c0e5244394a946490866a1a55849c6b9562e484a961724343d45cab6879ee47c2428389a92d2e52126a5c95143d5910d3bc25a688868e52428385052d3bd091511de2ae4b4b2a1a54d4f0969494344252522aa28838348e5524504d909b29e57a4e20e2ac2acaf1722cea2a3e0e6a491526e59831cb356ca1886886a922929b915344528e55ec294c741c11e518b310f50d2708a8399154dc770a0a1a1caa48c741cf70d147c5145c49094143439499a3208f1675c5330e650c4253d494ef4ecbb13d18a4b44656510939426c5c4a8966a29350849362ba8c93528a8686b95127628a538d15242cc2cd491514d4b2a6e0934ec294c715b2121b22a5731cc93853c50484ae63985289ea8a499361560e62ea4da7a1568694f23eb184b8abae699884a3e4f47294f24c5283e8869269a82dd092823985b8ab92e999761414b413242a7a2669d951141504a48a2af21329eae215314a398bb544505353642828686724c10e6386747cb33bc1dea98a088ca92404909192b66baa631cab05285c956779261ae518a285054515eb98a284c941364a48af35c574a4a4e2e23641ed4112124c57a9e17249c3e945344b33dd1b))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro c c0 c1 hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [c0, c1, hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, false), (121, false), (109, true), (119, false), (135, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, false), (121, false), (109, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, false), (136, false), (100, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3.result
