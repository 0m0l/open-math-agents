import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (2, 1, false)
on 9 partial colourings.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4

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
theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000040004400000000000000000000000001, 0x4a0018000000000000000000000000000) :=
(br 132
(br 148
(br 84
(br 144
(k 8 17 0xac838ae651c192ac820e418f7176c085daf235d730bb19e2ac6da0e4347a99d23eaca8e6252d1791eab888394305da0eb981ec71ae69b8c685cce351c0e27b90725d0d13b0af5cd955842ec93841d611ae4bb0a0db29e56ca386387195e4b473a861612ec6591b59c60c33d8535d0702e6b0a8eca98531220ec08cb0c928e4ba1a0e207160c3287b6151f534294c2825c7119420c8d12314f4ec0e239d375e41764dd7947c26e0e28f95b4eca5b0ac0826e9192721653d3b5845841c51f4ac1066b89f1b61263c832c3c84f91f20e4988a6288f8b307324c38cb908339c1eca723424c5cd2b13b28e8f84ed1f39c29c7192b4dc6d6740be498c71362566589594e33c47c4697623e0ca5d85da0e47825e3292632cd71a55d)
(br 96
(k 7 14 0x52d0b14621e21e959c613b52ceb0a339c4fc4fc8f9d638c63ab217646c9590b112176838988438e2224bc9d697821c35c8913620c57a565e41949d87384b88b0e649aa64b44b52711283823c4f9ce1ae0da7392617657a626d91f0f64482b8891b44385789f9ce538579320af1945c89b11447c9d07308f1ec5383690621c6908235c6d08a0e24789908329c448b906d1a493044a9a26c499651341b44d8711122e85e45cb3a2ba86931234f7)
(br 152
(k 8 14 0x11aae8a51cc3883283d88303d9d620c20c73234658a5574a309310f1c651ada126235450830d713f43c9309322c19439c6d27c4f8610e64988791e1ae458938a532c1b4e757411e4989f05106916e3090621e45a8a0658e35150f12351c5b5271ec27453c7183d1c54d36c19e39c930e736c12f24c4f8e621e3d86787b11e22c715b4104a311a2e824636cb52f23884187129453c9d0832342ec23c43d730b94ac719260478d29d96e16e4ad570879c62ec9192b47c14c3286d13638ce70710b265aba05b9263688d65420c082418650610ba38c328e21b49305d12645847c7107120c3693e1c626c7b5b4f7)
(k 9 18 0x85a8645c1aea1a367a87aab657423c2cc7186b996196528af1d63c85d89709d9c6ae9ee09342c8d8eb1c643a3e29609335cae89f36c59d1f0ae8b336c36d6743c18a16d43c9335c4eceb4bc2ce648aea1e2ba25d7328e7ba561c642c7598d2e24ac43cd70eb1ae6488394b1aea3835d0b22e43c1ea4ed5325a49d0715315e32cb2a566d857895aca4ec38d2d0bb3d4870870c714f21e498cb36d5d10f09352c9b89b89b9070db176a18499921969587ecf820e4988935c458b691e57411e55a6e196126ae8834ad730af1b6324678cb25c31c578cf09732d0d0a996741c9b92b0b518e38c20cbb50c2ec57a1a0d2aea8e7b838c8709d89328d0f1d61262767590f0b71667188b8eb32c4eccf52c38d0712b16609316522443a566b854d3f08959c53a0e27e106638b995f17d4307a8a1a5a24c63a0e0ce8b91e6d8a39722aca38a711221d2b0d24dc9682f9ea0891065b87b59c31c5d8529968680fcc709707e6482f976a186590d25a24c064926aea764b5070c916e20c5293917651c329ea479ee30ac22561ceb686056d41c11224e54cdb41cb284e8bb1c62252b6445b53715d1074b40ca7b95e1433dccb041a56276839b6b083aca31963dd0d07583248f41c418b60b710d089574bb19216e41a0e1ae10e41a5638c33c6b966498448a1b221121750d39c4ac7b89319e23c2247b0ba1ee5184e906658c209b1122cc9d844996958b392f0893dd3708ba5616550cf720c1cc1cc50c8305f1ecdb0d715e32c32c893dc20c5d8cf15e2344490e8386b92f0931922dc578cb3dd0d1043dc11224cdb13e6587ba761ee1d63dd6d2bc50c49caf19e7182bcf70579ee32d6d25e9b8ae92d12d0738cb36d8d0db6042bcc08e759d6d16113f11e27c4fd2d19e39c5788709759d6d28ac887c86db2259c9d95d4bd0710704ba563ac32ce31761262955d3dd0d1c541))))
(br 92
(k 8 17 0x73946242578d315d4c46082acf70ab15e2ce35c876145185b86d2fca58304989261ae88aba21e0fa1c4988a88cf4ec4c4af3dc2bcbf0d71e460a1a1ea4443c8871ee8b8a6824c5da1a29a7bae655c9d9111110f74ed5d1ea14a96a424584b8648da126ae8b2838a7e16a4ac1547112b25d8511f2ca12e9fabaa881265d8eb3dca58bf43428c136869ee07d5752b4c438ca58ae97e25635d2f4442244348d30432a56518b515e164534311f443825c7d0b2304730b51ec22c1ee4992e1545a8e211a3683ad2f176528a58a692e48c618cf1c63ca424f80d754c87946c284ac3c946ae86b8888648da515671675744ac51a962d4574c121c39d0d0b6846a62ae81b55d25a888b698226286a5e0919ce234bb0a6849aba3e93e0eb27c7906d1d61d63c99212f574b0a562560f2499ae0a73aca5484b306101166987a2d4368a32641b51f5441c41c551294988aea420da468468b52bcf9)
(br 96
(k 9 16 0x1f49d11a23e968329321012644c4ce861acab788792e6384ad0b10b39c2344e89743c4c91628a58517095830c710ea4c48d0c45b49d1324f83e9b60732741a4871061943884ac9d23e44417e0c52b23eb88fac28890598821ce4047d0311d431c29c22a023483a84f86225609f136838626d9121b64ac4c8450411123e8b324c8887b8bf12b1ae39ca30bb1264591aae92b132186d693e2cc4c42259d36c5144c88965424c404959b626e7391f6145c52d09f08713e3dd1f27636c7391157405713eae91a2cc2354b0ea1f44ac4f92d0eb11f31c6d8638db28d5d06b89b2356f2244f0c70ba27c7b8209b62562ca4d84dad21435a58525ad68c28b9a02ac91228c28cdb1661264f89b0afa024c941574126468468c32624f87d13213636c5f8a72256f0b316145c4452b0e313647cc2b5a2562fc7391f1ee1ae44abaa58e62ca29c3d07385fa162368398e3dc718839b61ce8b83e88d2cd271b42ecb0834a020e6bc9850ce97947ca688b10b1c6404574e72cc535612344041ce4589319d31d5d13a6147d16129a5aa422ca2ec7584f9ee1232bc22c9338c1a45d827cf71462fc9192f1c641c9357428c368638a724c47c9f0a322c38c55aae1a63ac39849976968879b60f70691266dac25753b2241c62246906d84b1a49323e4b4b50e30931b6126718b30933144688212636c892650d)
(br 100
(k 9 14 0x38845aba14e25657a0216540451911045aca2bd7112b09f3ac51883853a2263aba2c93e29c27ca30c72bc8b8538d722c3acb30a0b3a405451b416412e8f89b3ac31d0729a0b27b8ae8f711680a4207b8921074ece70a7184bb06128c6b85192117e61a1a0610b2958674c0ada36d01036d1120e2c8165454059903ca025458504ac36c93584610498c2a888f81f56d4ad111990930db2bd9d3021b6738cea8a15628c57b0a808da18507d0f66388b40441cc0883b0a6556110730a2c83c861675212740da9591707d13b404db2421e4c50638a895e15e7b82cc971ee31c7d11a1663a8c51c41044341659d1eae0836cf718a2cc715041ae5184acab3dc2cce70f71b60b25195e16630c26ce708da4e578859071464998e809320a72ec95a0e2ac518c30f7584909231f53b09346c1f420e5d97e23d0f31c2ec8b09d9166585fa162cc1ee614590c722e4ad710a30b313e978f757458483a4275814f24c2fc6131c62820c5fae25d8af1c4615512420cb07d24d0d13a4844345107a2e21c4908f2b0832d4f049aca9589b16541c1e4f50792bd0136ca5)
(br 76
(k 9 16 0x288bf05b0da10d1b65f8b31842fc5a9ce1b67cb221b614634c49966274411392bc2cc0af22c5aa56256574b30af36c4508f93e2bc5b4c29660f42ccdb1b413e2ccd306d07a5786d8bf274f90c51862d50d1c40d71b63dc4cceb10f38d0d1362fc53c50d173d427c564ab0c7294674b98eb17e638f95b486a8e15e2944396615618e598af1a649a3e0ab31c25c31c932cc5a84995e1067b85283092623ea38db15e5fa563884985f85798e1262bcb313a3882acc713a28d470af0711f43a8638c228c4e9b620ae20890c21c50715d4dc0c2498aea769585581b663956868c50c71465f87384e9265982c8db19d0f43889d2bc41052aca4341ee52a7617e91838caf20e6d857857a1a9688690739c0f75b45c5651ae9590705fa0e3dd0d0d70f74acf924d910d720e0825985199e0db104b897e7aa821a61b63a8b315912623e2fc59aba534275450c76445643155d28a49d9d04e97e0c25986794a0f21a4c516ac288a0c31c624cbf09d29c1ae4e8db2cc3d4309a60c22fc0ea308e731ca301d4b30fa2495e12629c578d30f425e6389f1462ccb516413e0c26d92b2fc41c43d2b23e0db2bd1730c17e91873ab224c5b4db0d31ceae96605f8962d839a461a6a388f86794e2cc930a71a4ab8558b339c2ca5185999e49c8d95e638da14622c618b30d71b62ba7b8919ce638678a39c625c6189c9b6578b543501)
(k 8 17 0x49ac215e15e61836d2b2cc712745352102fac22ba5846381a695a1e21a7b8e323eb88e22ba9094a01ccaf19628893062a896a09d2ac41d0d1ae4ac49916185434499b623e4e88f93e1b4aeaa20109165584e86d11613a4faa221a5198a17e544176b0979342604f91841e4868711f211e5840c65f8cf18e868c2164a5036cd313a16732cc712e22c968e72fc21a18e3094a116434ae8b20932fc59ccb0e225a4e9f25d88392b2c24dc7c90d2dc1b68385d8a30e24989d196628156659f22da8696aa086d82dcdb0bb27c658a297e4e8514b714a29cc711718531cb5024cbb4ec5a84fa3e39d0d0a71563695d40489))))))
(br 136
(br 92
(k 8 15 0x46976484bb0bb154ab0ca1564986d0f92924885f85f90b2344983447d28c96aca0770ca2ba3e95671839c6babe1768b90208738c528a71760e31266086d1491e45391a1289f83ea921029693924267829d2b0f943c484d710b1667385251f27e25e9589094e242859d61ae4bceb1ae90937097a3e5188717e1f2878409ce5d843cf927e2169099e2a613b47d2b1f22565f8a18ba8d31462ed1f2aa909c6a8838d3724e5e44bc28ebaa3e13e14e958859aebe89788d6854925a0e319ec69550814b5611494c45e43e9554e412e47c47cb517e21c931a612b2047194607d4ec43890855204a70908fa11a5f92f2ed5107584f88735d2b08997614e6b93945c47cd108738c2928b93933c7caca268698698cf19438c2bc2c29d8ab38d2b0aa9c69094908b35c34d1711733c7d11309f1c69589ca2e22e42d49244c5)
(br 104
(k 8 15 0x16689855455a3e29cc7182176579d623e7186d89b976196878a383a94e4ccaf1761469c8ae93e5551f3ac55446c8f96e0ea879c6bc92a292c685d93105589f5751f26675831ceb42c87af20c136d8d0879827191a08123e608e359467824c268678ea85820467a16b2828d0b14e6d86389707547c1022964e47947c9303aa3e539d65a8a5843d472ae678ab0951b63a85787357c31d5314710f52c27c4ba5eb882551f0db0932fc63a1615ea388f851a1e71aaa2ce19e9b93f10b19e87867a5e1864ec9794f27e6dafa0c715547ceb24e2fc4cc979b626651c5951f17e8b84096333c49c2bc9b94b47ce35242ec8f92f1174cc6d8aaa1633c13e8f9c69082fd2721e0e645c539b63aca38938a395e7183ad1752c44c9899e22e1b6878e310f28e678c21d644c6d88799e4dc27c1c4af38cbb4b49d)
(br 100
(k 7 15 0x25608f574bb1f222e272544db1f25389f08b06d36c43c6b9f24984f8f947c4cc3ad1f4acb8851aba47c7c87154423eae9761762c88f88faaa545212342cc244638a309b0e2244af24c790911212ec244af1823e847ca890b24c7384b50b15d39c3e5652eca503886b8db1b4910fa6283ad6105da8e4cd130c50db42c36c85a5627ebca5a28e39c628b0a66a0887aa21ce4853715147c9d)
(br 124
(k 8 13 0x5447185d869aa2528184a528c6787186d96621e6182c90f10e6793a0b323e4e98e2c233c6d9312d426c12b584bb1841e9ae0db1846daf20c26b88faa21a6529761a64982ed0b0bb35c7502ad1f0ea49c9538c67847ccf21e0ea898989b65a833d511794b447d490938ab2fc47ccf15e14e5d9c61765f44a82fc8d99e2bc5d8879b6b6a624e92211333c3083a88996a49885a3e1a65289b88790b4ac8f93a0555512bd1f0b723e4e84e9272fc47ca503a92a16e4ea6e13747ccf38c79)
(br 72
(k 8 15 0x27430ca725e758758cf44c6286182acbf1ae17e2eca742c2ac21c618a32bc4b8a70c343ce311f1ae30ceb0ba8439c6538ab196a5838ca334d1f0d31862ed0f03ba3e978718ab2fc8985391335c9f14b24e1c62742ad0b21e5f82fcbb0b542cd722d2b12b0d710f1165f92f2ec17696a6614b34c254b0a826289b91333c8f86284a8592bae0a7215632c6189d0a70a74cceb0af3142744cd2f18a5d85f99e34d4945c12f29d1717e27c26d1321e2c2226bc84a92d12b5249d09d1844ac9c8a79ae256a48ea27222e9583aa5a5386b91731421e4b846ca71766b8baa4e2f2246539ce98a6604bcd72ec1ae4a9332bc0872be519ae628998439765fa56a884d85a8d70d753ca704b96a9785d91e1468784e8b51827382744397629cbf42c55c9385d85597e4e88f13e24630693a9e2720a352d3129e21d0f10f13128cc538cdb)
(k 9 17 0x4685104f87303989e23e5da924081ae39d4913e5d8932345040c66b8e71b638d4925d8d04dcaf92a2be53836926bc8e316a204391491561ea1b6959462aa39c458939b643c26273897292409c627c1b63e8410a323e27c7186d9664082cc814cc9304dd794841057d07d574242518738975242cc9f262409760ba07352434d551641cc9712b09e9894e1ce31c6b82266b92f39c6ba3eae8738959aeaa8958979ceb697616e14935c879664ad0b0e71170f539c5b0e725c39d0b10b31c194408333aca71792166d82dc39ca309bab257a4236c6452b292127484969552565390f38c9511f25620452446cd711f3aca7098a9e256a4a165a8ea2da087524db2b20859b6baa621aec28898db28e0ea85a5a22656c56d0f11351d551470484af2ed371494ac2b2a397505790ea4a3e43ce33141641a628c8111f234204134db2ec4ace318a18e102759271ae39c14e97a2e18a6d86d9c63aa924b56507d1ce22e39c39c39cbf2625da661714c50f0ab51c5251f05b53136c969211494ad0b12b21661825d0b31c1ce3985c49daaa2aa2924f8e65951f09f23ea389785ba8e39c8f976758738145271b647849cdb24204590e93a565f8908b347c28c9588b1312ed0f0a7a924849705bce712e908db0b74ac7338c9d))))))
(br 124
(br 143
(k 9 17 0xa883c902a689d889244244d105989f534574a69463453109128e5f92d0910aca1e658659130955642ad2f2425d85d88727414a10e1225389e10e959961dc5b94626233c33d2125c1964c4bb04b9965197e17e2d6564cf0ee4acc30890733443258517e63a1618e52421c5f98609f98663933256908254555212969992b2462929d99683828d331962fc30c65a0e2429594712b4bc50c25533155484a5a2e29605daa6989472aa2caa6ae6266c28488bb13a5f8315314e444a26044a5a2924097616f12e9095225eab8a6a1e2622ec5352149c534a493111263a166b85b80992fc7b16e51a4629a2622452315316348c4498e226a59331232dcab0328ab44d3b0a492d2625584c5232fd2b09f0f624457814c91044aa2308918af345391734842052d15908157d491732462462ad5f25e2dd31098a9a484a492d54c53ca889cada4c448c8baaa594a4a5615f4845353109da623453944cbb0c7256126294518ab15e26e43a7618e0ca9dabe2264ccb7096939242308488a512d1732cf705a912122a885c49103b96aac8b19024ac5c4b8a8e1724994d13b2e2ac922133564a88b92055505c9025ac25d474dd490a91845c4710910598b928c25424c752bc28e4b976a48a593a1762e45c4a69221764389d12aa89a20c2244244991a21a21226189928e294af0ab13e2dc438a52ec13eac9130912fc344a32d454a721522a617eb88f70870ea5785da8e4888105d90e16e4ab0213e1cc534f70bb21c54c919472bcd10b7091102a98408a59533455905b90285821d7115ea394696810eaa843aba5485c5550ea4b4a892a1511e4b50b52044e8ae88d25a554b90a91721c54d48425c518af05ba9a5d89d94d27cae828c671472fc4ecf714d2dd630488755b49da561a22a5390b518a146a8aaa0c50c524c3154716e1ee33d792a43a868891275714c4e3)
(br 101
(k 9 17 0x5149c85b89c8612ad41041cbb0613dc7114e26e4b57907544caf10e898a71364c4f717e08745c9711327c33c21cf728c42cab344910519221ee33caf16e2cc628f203dc438a88ba1d4bb3449116e2cc8105386916e5d8911560bb34434c6103a95e3c8578ac97648afe17621c598ab25c34c5b8af079314858958a7a2e2be9181d4af15127d3b2ec434ad8918db5446290b46c7709703a8e61763085d92e408af5a41222044fa1e2fc48d37186272578a69ae5192a11b0a342c5d886a0e1414ac988771467baa212a1a498879179262488ab22e1c815ea89391e4c50771464e4a0881224102b08a79762fc4781e56143c276a88a8abe988878e218a16441cbb11e2c28791202527659561302544584638f24c5390bb0969ee388a33242164ecf726e41c8b9223094a14a1021cc4c4a504992e0ea5d873244348960ea4e4498f20f71c63c8a51221022ec43c8b92322636c911d4770538771641dc8f2242044dd0b0893dca3163039a5a1029895143c25c518912ec43c8ba7211e4499e5a8504ab13f5344fd3b0f745c2767b94d0f745d0f05d88598a4a883a4220e4ece310721689885931095aca22462a762264b55f095ae6485173dc7711326e57c5b92311b18a55838a2e12235c890910a511e87847a2607e23ca69171a427e1f8e62462dc9597129a2ac44d170934845f117117484989ae3084ad0b236242a69231212ac12e95a2e29a6d896d58528812622663144ac57d133dc85a2e18e45d3b087a261ee95895a0e6d87b863a1622e4784195e38cab0419ee38c2ec8f09522c22ca70d7224b713ebf822650c9310f42cf71560a543d371ae27ca304ccf745c41c5da4224298848a360814cc908a797611287899a7246c175310612451333ca9)
(br 87
(k 9 18 0x4894e0b90a72550f2ec628a0889a1a20c5c87744d3125a4844c52713146c4c4b309926c14e878b32369b99e0b30d1434cf13a1a6538c545c1769791715614625e5da6648412209a469761764e84eaca1d4152989552820f22552b31415298921282244cf44cd7026259a1e35c4d82a49d24e2351314e9989c95129a2a24ad1b068aa235c1c52f24e988918bf14e4ac6ba8e16914d4bd4713335c51d27141595132ecdb0971ae1722942446baa211a549761ae2fc9d09129c49c484bb137282898b3a7646ccf03d89d0ba1441c4a50a91b44a8590eaa08792ca152aa84aaa262a0e04ca465f851c4397e89851d4121a5249b81d5474c436c9194d09a4c4b293b18a9c85059515695a4e13f4c44c5392364b444c3aa4e1529099e13310e46c919130a929a9097628221c9b9130791329185494d4855509992a1722ec1d4794844852304795289a8e839c61722542344a89d1c435c3a8f26244e4a49a20d72ac4ac5fa822a6a78539b613b29a9094138c48c4acbb038976244314ab5050705fa56246aa94f12b38c62a721414e41d49109d13b1e52144ca487e24e4cc9b8132a88c5504504d72aa9589b93b26636d2125c484484a918150424d39083a462764ac9312b54c2c29c94d27648495a265d86749c89944c9594613244c2a44b8bb08d2e52113b48c25643a4e7182652b12b26c479b6a381b64e9231d4a8816c391271a23a89d0da4886909192227c498b72546282d91a2a2528a889d1c45441c4912e41c419e628aa9163486286d1344a88d06d0db43c8993a244a94c4f7)
(br 73
(k 9 18 0x2e2050cf734c4bccf26621e6d8d71c686a5a04e4bf38c9790f50d232161c64bd1b09f48451c31cdb09d9a62cc6da5e276858909ae21e9181b6a18ab29697829d0f4ec2dd330bf42c5cc3a93b14e2ad233dc51c5f8cf38d3112f09889f17e6d94b0d34bd0f09795212d43c42d6528e438598a71d42fc9912f2ac4cca335c4bc36d0f46c46ce305384396a9f8b904da7e5b8b897607e25c544a70a734c5ba5e1494bcd70972de25e5d8d70d7324132979720c65b8be4ec4392a2244c84b8439ae6d8d309720c538c913b2c24c4b916e87828cb51a62ec38cb91ae2dc9f05189942c504ab24621aa397e7ba560a79ee2ad3b14736c7194b0bb15509f504f71412fc31c5d850caa8a74ecf751455a461ee36d3f069a462ed330618c71692ed3b21e33c5f92346c1a2b29692764b42ad6107b97e2ec36c9f504a4a560ea2564cc4acd3504a68aca1e18e918919a25452f0ab2c223c1d455aea17e4384bc3aa86ae84a8a92aeaa81d5552c2a68c8955195564b48b91565352d16133d2141c21638ca90d74cc7b85f8a58a94cc8d87b97609d35c5484caaa95854a72b289c95727e4bc8796a21e2667b946099aae6b8ab8bf15727cf729e26687b021ee534858a090727253ca6aca4bc9898e20e4fc2ae989331234fcf705d9ee16e4785b93335d0f0db1eea7851cbb1b61b699a5e1c62462acf71765f87b89f85d91e9093913f17e35d310c54bcc75cc5144cca28d712216a1522e4610ea3144ea62b9841c4fcd75cd4112f2629c898a36484cf13109096a31cf718a19e558418cf0f753c6393325e5d8b317328a6190b0314c751cdb11b38c38c678c514131d074ed13)
(br 59
(k 9 17 0x28e9195326e2628786885e55f19e296b894d08132e3aa628588b92355442c919c61ee36d4f0db0859766b885a1e38c2a6b6835d6d16aa09552422b654ca7955644f709d0ea57c3dd0f4c52b0bb12b0db28cad94b091172699ee24e718cf43434c28e918919b65d8555231761a6ad869a567b8a392313e718cf41c0e354c35cb18e3156858b31869386d8a39c68383dc35c910914c43dc8142c83a5617e26e8589899e4bc17e2ad2718e41cdb46c2166985d9ae2567ba2ea4843d2b1c649cdb22641c9d1270e336c4b8b329c2566da161b616644d0b35c11b38ca9216678c30cf08b11b33c4dc5f92e17e939c65a8898a38a91727187194b2d48589593116a6d9ee14e1b6484899ee33c8598eab8262a395125e5d8c504e9662a295913087886aa2314479768383150725e544a736c43c12287a2630c46c8b9a66789b89798e25e89a1613e28e27c598a34dc9f92738c11628cb52262ac13a6d89c90d2aa524989462a4c517212e29c6789f15613e4c4488a314e5a9a614e34c5185a9561232649f98a156479c625a44c9b92f24218a9898e21e26213eaa84f96b31497a5659c4ad4f15323c48c939c610657c57521262898a089190d4b448ce32c644c58d2710f4ac5cd2f41cbb3dd3b)
(k 9 20 0xc709d2625d8c517e102224b513211712a5d85398622e5a9222621226d95621621e13e43cc731434c899761a66182826292f41cb794716621e26262a264cc539b620e34c5c8448db29c314ab09c921262528539566384c54325613e89893861d2343d0717314e979767b81b65d9ee0bb48d0738c4bc908b31c64c41762448f26230c628ab12f2e459a261472e53733c29c998b089d12e29d43292554479761b6559ee24244cd31270a743cc31071213dce3083976678584810a7484b517113704ea8a91ac2484c7048c2ec8714ea289c98e33d61302524c50c50c531c4b8cf14e275311a53b0274db13138c458b32a42cc710ea18e262549021861ec564810711743284e8d11843a9761662a45b88b18e3c82744f89590e1a2978bf2ec2a50b1a6448389790811a25e44d93a64821c890b21943a84e92111e27c791525a8448909025c816e275311715e4a907507524e5d8bf10d04a9762fd31184678388a70bb2e24a89897e4e9221ee2544eb02224244528b51522624e9021075e42a4710aa8b73dc478d718e2fc2a4cf4c5211a44c4689431ae1ae9586b8d1051ae69888597e0a342c99a56878a384acbf42c539b608f08f36c6988718ea184ed3129c5ccd70b94dc42cbf05d94e2ac2648b97e2ca5ca567b847898a4e24ea39370b74fc679c61121761766192231c5e4a90564c32442ecc088f144308718e24e84894368413a184b796924e5d82ec8f38c2a48699e2b663a8205d923274f70bb33c718c73442825649d1720eaaa9794850716d2d))))))
(br 133
(br 144
(k 9 23 0x1491710b89eeaa84e95f18a6382fa925453f0b91526b8b893b53c31c49857cd75245253b4bc1492ed2d2fd2b09d0a391e0b1aeac4a9e1ce51d3f1952fc2e4cf0f74ac830b493a1eea68b215225e30465a5629e7384e902b8839cb9152aa8af8a79ce2a2be84ad7d5245255517d14d09d554a932c1433dc8f14e2dc638638cf11eaf8bf1ce9697612b17c9794f24c678b896e52457d5d2aa549510a92742757d09d2043054d0c12d4204b935c17517953ce72ba07339c6b92b5f4c13021825f53b0e74b4754c44ec176146afa76554f71ae2fc5a4cf0c70f74ec6b9260a94ec648d760418e8b852cb74fc2ed5f0d72fc35ccf08f08f2a435c68abe0bb2a4cf0bb2fcf74b41ee5d8c70f713f1dcc917e102678549ae65a2618e2fc0a23a87d2d452455cd72760fa1c623c8d17e29e2fc9d39cc10bf1841364589f95629c638d21570ab39cc10972d47114d09d5647908b9962fc638d706b94f17e4e8a7a8673873a766485344ecb8862674c10d714f39d570ee1e434824cc107268434a924a8be961295010c2a764fc988a7a9a0b1a62418d71921923450112f5e4106a68d7614ac94952c4c435d85292344bab360808d714aa58a5b12ae94964424c9595112b29e5745d5954c4bc89db0a26240468a9a564604ae9855255f04e8bb3442eca917227e64826254a9e38c5f8c95c40c52a5712be34d2b5543045486396f2ec564d108714a31cbf0c735c51c750aaab25c4c90aa9765252b4b51f)
(br 150
(br 152
(k 8 13 0xa989398e24e35cdb06dabe959796242541cc8793a0ea2dcc5296b889390f17e0bf49c8789d9ee958b88bf29c7b8bf4ac51c95b122e211e4ea9ab3823cdb54c1ce2fcdb0ab5c53f04ea56315492445c94328a534479761cea9854d712565b8cf14d0f718e29a5b8815541dc43cc71ae23c44ccf0cf29d712742ea4087b93a2683dcdb06b9b6878b898e5257911f19e43c51cab314a914d1020398c2548591822d433c9106392647c8788f839a1e3d8cf0bf2ac31c538cf2049d5c4d1)
(k 9 17 0x1a21522e43050f149264ac8549611c42ca54992154182a584c8c21c6549495c41b64384e8a9324325713440cb18e548a717eb8a560cf2561f8950c945c2a65252b36c1566489310e33c2de30ae268922cf84ac9d13f1451524ed2b6445c454a261170bf4ac5d9222e418444d551661ae2cd2b2a5610a918e28a2fc31d3f4ac0f64e849a564a84a8b313f4ac750c70755e426a2660b120db0639322745d8e22d57117252444c8f8878a497e9592212a1aea1871a3e2c22552b1595243d42ec9d113584718b78a74ad713045c45d94d2b210e0c68785fa5611e648932745c8a191f11e43c679226898602ec9d55417eaa8aa8b3976958e207ba56488995b436d7911f1334ad495c413649cc70871465485485d9275249592a2ea30cb38d32968b85b52b2926d9822920f74ad710ab5e4478e30c929a9b89bab20c73ad1f34547071aaa53450c9f96e192638cf44c57d3709da1e57d2b0952cad6ac227e60431c6d8b344c21eb08893d431d1f564b4838d5915958549064844d3f2beaa8cf0a92cc47ac20afac24e9ea47c2561664fd13584b962422423c3253721e1eea1887a56b082254947da119d13b56431c5653725650d6112b2b2b68b4959524c115908f8b55644a91217624e17663ab22aa564f716715947ccf274554a188f16744c57d1f594d10a71320f718e33d1305d9ee31c5ba560a9184b35848f88f88fa864ac9f94b6741674ac899521c468aaa182a485988fa560e62ec95ada2c2b29551d41ee39c1365498e15539c63a1e14b584b70fc1ee5d84a91331c618b307b88e538b717c44c5251f33c9d5c481))
(br 152
(k 9 17 0x57ca9574f50aa9a25745749d9521ea488a21792a4e70072bc952a48ae9a2292684c714915217913a548d1144db07a98e1ee6882556d52431da11535443d44e9492aa6d902a685340bb65555274629520f54bc26d131231ee0f52a44da5e44d9517e6387a9b612b11f1ce4ab2a1ea6d9492444089585f8e716a6d94906286d9762dc65aba524a9684690418772763440da548a532c510ea1c46086d8174958725492208d31c0f74ec4998a1ee525790411364e8524f752ca904e8c5196548628910eaa48549826d9131a41ee9592f34208793a21e6795128c4bc75065a5631c549eed682c29d93a898a8860b5a6d8a88ba40afa21e2a20ea9390f19e6886d9527a86db020a543ce70a69ce638aa8c70d10d12dc52a9a8f8898aaa3e9dace0f523c35c73a9e122678f72264ec3443454b0b32543d4c747d530d112739c8f87ba8e15244c7ba769f855849ca71ae2aa8f88f98eaf8898544b196f5f4f70f75d53b0489965fa56c481ae549ea0c50c536c43cf70f725e17caf84a8f743c9d2a45f843c6b98a14f2ec7516a1ae43c9d0751491526292e1b65f92295813a5b92a1742a4639462fc53c53d0f0f54bc5f8184a939cdb0d084e8d729e6d9521d44a9028d818e9d95219e2fc9144c34218e4ac489460a324cc513a296979132a431c598b50ea2548147c5249f91318e14935c2a4f74ac4fc5152b07ba569d96d29a8786394721e0d757d2b2962cd1f0d717e6d87b8b317e36ce730457ca68aea3e0c257cbe9ea52436c3dc910a71ee60853949254750cb03b9ee25e44c7b99e06112b4eca31b653afa23c32cbf29a21e28e63aaa0a35545f89347c9d34571)
(k 9 16 0x59a369f839c598f717e9fa464bc33c558a716e2a20812a4a8a7e10f4fcc1060a7e809668f839d010ac9372c25491308995291a7e4bd5d08125e3d44bd1312f27626e12a878bf47cc104c8bf1532251f1674bd0109b17e918ae937584c705da5e34c5f8c70978bf126a795719639caa93f46c8787aa466d81ea6251f2b650c449614ec34c34c598cb584585a14dc1ea43d612ce5549b9014cc286b88b88c71768091f4bd170c912a13b615513320b954440b42276608a897d64427660951594548879470b7a1e2a4baa761ae21eccacab086585f4609ae47c4096d5942fcb293b58436c608488c13dc9d09d972a8b121ee5945a4cb0bb065aaa7ba9e1966b8152beb224ed2f12f0db196598979761923d45d84a996b38c894e2dc29c5d85b93a7ba1e2d232caa97e175254554bf25e8fae2958639026b859ae22ecaa86d8618974cc69897ad68087aa8e2029f859880a5e9d85d93350c10e4bc5d9015f4a3897b422fd371631ae4dc2042043dd3735caaafa1228089990117e38d470aa97e204db00e48912a808a9182202554d105995512e809c6aca4e1b612a12a6984399652c49cdb45c4dc80a5e15f4ec9b880a5e2ecc703b8608c33d52f12f49c9b9ae26638c4fd3739c2964cd7126e49cbf02e8d1404cf46c36c53c938aa8771968b97e0973dc28eaa97e9f8538bf16535d2f26e2ca4bc58c22d652fd5f0b2a2e16536d5f0b2abe5f8f726ed689785445ca5eb28b195724eaf8f726ed087b831493a9e31c6b9b614e31d3f0b88c30972ecd70548c135cb314634c7ba5ebea5615563c5c44996b4fc296738a705faaa9f8c756418e9d8d151c296aca4e14634c599014bc31c9d89dab251c564a3a4eaf8ba9654ac5ac1c66882d4c716680ab235c1a66395951d3747d49))))
(br 139
(br 128
(br 109
(k 9 21 0x4eca093a4bc4acc11710f21a4a092a12a34425c9d14a1223885b8f214a2543c89d654274ca9452826485999515727448982071324274791822564bc955a4350a505588f3444aae25a54529a5049d0629ee4c8528b31e41324e91613a448538f531c2ac910b734c3247387391214339c912ca2662fcf50a28d22fcb28e7294bb18414e628558911362ccc11231414cc43d2b1414bc4bd4d03a8ab4bc4cc8f17ea48324a714f1ed21274484a48911825785c48c8b21612450d05f9769c8c290d2249094a182097156a49892ae0a7524c0aca256ae9452723484e9ea12e29c9c95e4c896059aae2aea095f48c2ae91a9e52c27257a8e514a489182653916657865a1e14a2bd4f0af46c4642453929d3b05bd731cc9c84ea961eeb18c30b32ec5cd134bc4ec52a421411a66284b92f21e2fd6706198a12e5fa92434514b31412bc244528af1329ca563b8608bb16e2cc5c42ec23c97acaa485253b574266a4aaa2769085fa723484e949182ab85b84b9662684e859a9248c1763dd2f12f17c4ad0f11e9d84792f4842ec48a723b84b8f702aa665d85d97e22c2fc913d42662ed492aa57425e5da4212e4cd45272738ab8276b7a364fd49256181435330a1a92b48b2860891435610278974cd5505347517e4ca721222654104794f5541d45d98208f30459a9a525212bc8d)
(k 9 16 0x25e0cb15d5051310e16a44cc325e14d266658b718622c5da4225507022ccb504909392922bcbf07a89095e17d3d5450955041754941c484cb31c2bc2582ac5a8bb15e25a361333045a8c30953d48f8ba1822bc2ad132dc224cb0579322746592123e649ae2762cea0a4626e525210b34bcbb0bb54ca5848497976a182cc2ccbf48ca591613a2645cc7909f2425d85d92a25d330bb26c2ecab052891123324bf0f211216a48a96484cb39c1272bcb718e33c16e9589597e47c31c5b8b0a4223ea2844a72899560e628254ca4a5650c4e48f864a86418504952ba27690a4615e29ac49430aa2823d52714d484a285baba899760a54ac39852ad6286ad94b093a869d8ae8a0a4e5342bd39143485730b510d1125283e88715623cc944c344524b50d125d3332cf70579225f44682ac5792a12253a8e13b1124aa4610e156489210f25a88f96e2e223e5341ee90ac25a53b121554b288fa320954ec2dc9dae2a288f8bf524c10bf13b28e2584a95e1852ba2545fa7215ea0a4627607b17e9ca462cd1f264d3))
(br 123
(br 137
(k 8 14 0x5d8b8a962962968f8a39456254d2964ec5da8a49c48d435843129185d94ac8847d711235855d04ea8a133515615542049d8c96042ec3b8bf0bb17e2acf519e05d93e2acf54ac3d4678a94cc1564892b19265820c39a665785b8bb16d06361c1ec40b3a574cb1471965582549113a136608ce9567aa4ea08584488bb4ec2445d89b0ab224294a90558c25b9962e28f8264648ea122b28a09913145c95e0af26c26ccb0254af48cbb345390c916e152c486245c8c916e39ac22821b4b88c714527c5d8b70bb2543f05c49d3245848694a2d4434891722a8488bb19268826cc71a62aa53c4789f2be5d8548d109d254b70d32e4814b41822e49f19211a2aa5486125a574bb055aae2aa3d92d14f5343259934216e20432cc95c42fae08548e2a093a0a95046495d0528e2b898a1821764e89f12a29a6889b1d521)
(k 9 16 0xd318a14f34c99a8209529ea0a861232a6c497155c176a083e94e0ee62943062ac25744f90617143ca0aaa32d3b0cb12726c2dc832de578554b09222ae6445942fc4f8a931464ac2b88659651322a4314775043244c815c4398a488b08b9594af15531213e21d653453914b0db554196a184c89131444a822e2b58a08a0883314b0afa2aa36cb88ab95e13e2fd6b14f13e18a57afa608b88db2fa6885047d1961a6aa902a48c48b28b38c6b1223ac2684a482a5550bf15eb98b39a6106a9ae217e13a4f85f9962bd4106705b8af5cc5c90654c918b885293e6985b947594c54b4286aa85b9561551065da762724ac9d94b32c14e2424b891156658408f62564185b95e1965fa66182344c0868a72918515231454cc4cd3915d4844cd4906390624255ae675855481062ae268545272342a48b7155102909a68f847d2b13b12b18c2bc8f9412424b483053a562825154323e919760ad97650d2326c99848ca794e15e26c4187d1654bd2b05498e1065da866d8aa834a4612d5cd4f12d20c4d897ab60ee29c998830af4b41f5494ac2eca2896ae24851f3ac0a491e2e2aaa5ab9943095ace554a1a8228293850cbb4841d4558814cccb3d41a6a584d8db4bc9f81d49b14b32c4d8bf5c5490b7344112a6965605330d314d32d610c0a764bc47d495741b623e758b89969986d8bb19629d3b55429c5d8cb161292aaa4e4ac26c998978af106958578a9256324cb1332fd4114109114a325b50648a9504554be8c9244a68648ab16e26c4cae2b998904ed2b5055d0913444cd474e4504b08b6995192b985baca0c215e2dc4d8b55cc4c8d15c4c485a8649522ec69889204136758db176345474b50d))
(br 143
(k 8 15 0xab0598811cd330f60e213a5998e18e6181d5132564cc64d6b1132565b9761560ea6088117218a4e4991126985b88919229644c5f922344cb041a660e65252b0c748c2ec6789798e2669098614d59c624bf12326648839a960b74cd2132c156608c494d2541d521132102489a68389f84b8555210c12545f966998a98b325e2fc908908810ba1024a8bf4ccbb044996638176c49822445f9391969182ed3313332cab39c1dc1d49183090eb394b1714842aa524555812daa686094b1a2485896544692b59c872660812cc61a5e1664a8a695544c90ae24e85254b242d08608d114b29c97868a26b2816b2cc95ace438a49470619025ad672542aaa6868ae2998b6971186978c099148c4b49b868a7251caa891a9e899761672969597314b4e4a79191456542aa29571484305653140eea4981224eb)
(br 153
(k 9 18 0xd712e40840a922fa3a9a1484969452720ea4bc87a9618634d650e7242b886997e06492e2d4811322725940b62c286ae23a922302448578b51522243d8813443252136c15eb889724234425c611522e26088925427c8384f9ae2c28782542bceb4b42e24aa8a12aa4859a82b384a9ce0cb15e838aa96630c1cc5c48309527c504c93ac3245b92735d210d70649d683a5e09f9965b86b8eb23c1cc9f0732bc23d2744c0c2658d724e43c4b97e05fa56a298129a0af4ad412422561664ac55afe2342344895e15e938b397ea483d87511ea183d823541102242478e617e1ec6124e899b64e83ac25c5390716e27d3b16c2fcd30db0eb4b436c75a9214e698d2048a267587592a1d6908bf0a913e6b95e2421b6106908915fc23c4b8a091214e488c21b6484488972829399662848c2051309527c2e4654a992a579d6226698ad8ada3250ca484b8d341d2f04a8b759c4792f166226409ae25e2cea09ce2921026b8c327625a4ec9f1a608123ccb0a7196738a494d4bc28e0f6548b613e4b8548b913c35c738e657a421ce272524a095e49ca38971a628e6b90f2fc2bc59c11a5792e1ccbf08123250c5f91e2cc2868c9ae292504a18449ae0e65f9ea0a391e578bf0e68986b8a717e959b65d8504d709b1a6838b30bb1a213e43c911a625cbf1491a2204245a1054a32b88f206b9968c8d31ea41d4b0b0a9a1021365485495ea09450cb4e42a465ae213b27c4b48134d1305d8af2e41cc464b097654897484cf)
(k 9 16 0x11e15e23cd70cb1ae5f89196727616f2c69da5e7387a93b15e12341ccb48411e638af276898a482cd692ba2bc61a5e26e2cc61a4244c1966485d2262548f3ac24696a1e0649ae4784ba5e0d744c4b8c32bc30c2cd2f12a166a5896a267590f1492fc30ca182a54144c4bc438528b744ceb0a09d69183c8bf0611728989585d0592948734c2321529c92d584a48990a90cb2ac4e4a50971dc2a4bb025c775bc9950412b21c4c94e12f25a21ca75c45c49c94a0a51dd410a72a4910bb1062769192d304db5945c42baa09929098a2465049c94915b20e25a4dcd72e24e44e49ba1e34d4b056d4146c41cc31a6978968d7276a69452822766997129658c9f8d709f49c34c34c911a29caca8982a4d748426e2cd0f13732ca790712f35c48c9dace17134c58c534bb2e29695d0bb1a65c5451ae0b892269a728984e88f11a3143a85d8c527c4b8834856f33c12a8388d9ae1060c35149c861a924a9d60c311b20ceb28641c27cd348434cbf047a762fc3aca5a5a4e4958579211192e69da8629e4b4aa9212322869ca4601d50d244af18e618408af34cdb05fa0e2265788f13743c2fc418c312144c969ae0b748c2429185392b30caf12b27cb096f2d25b48694d2bc9c9650f52724fa2675847a0e44d3b24e4e49589089597ea488992b1dc5549d8bf4b42467a89184187714e9d895a9227827a5a12320c89891ade25c8f53c14e6184e8a750c6983ba2607644c8f11335caf21e6d97613b4649086da564649c896a826d89f15e1412c275a422fc242504db31d2313935c36c5d8eb15e172909862920c74b4bf276139244af0af43c4f9a60ab9272425795d28ae09390655212bc9cb02282d084848c8d32bd7144cc50af24252c5f82bd1314148430d2d2768381222a4ab2bc618bb29622cd733d47)))))
(br 115
(br 145
(br 103
(k 6 9 0x15e80946a98bb17259828d532a4991522ec5f8b9122ae80b328d1950459d31099404c70cb17220c24c5c88d1065d85c9024052105a97e2bc5c8a91511e42825488113212726452a025185d9471721d4a89014850d)
(br 157
(k 7 11 0x55413131c9559c47d4b0bb14eae85b85d93131cf7098a3e5184e82ecaf50c59c325750bb53519027c9d564a09514dc5f43054d15950ca8a0220298a420a3242538cb0772cc4488385455943c57880a4227cbb15104ca02a689147c2b25d8b524271a1a23259c53c9c9c6b38bb29e2ccaea02202aa85d8a78af38c38c5dae6868a788f13e40453a0e0af23c5988314e28ca7a8620229a608a94c4db)
(k 9 18 0x2022320b35750131c57463a7e2825484e5011ee38cdb059a0286826d310c11674c4db0c75743053f2a22a28c88093f2baa081cc2ec951b6282579821e464966089504988bc94124464a1a101101274c9034881554ba851aba10253982141304b54842026389f9662a64fd8516716618222480a7e5449509d2a42aa719072320c12550136c4dc718a720247d5d057a0286932ca8448a09920a7192869221465a85548d12a2d4aea4216628c2bc51851aba27d210831466d89091a13122d27304296598a708098e20428c9559c4fc5993e0b331d5d09b18e54815e80a82868808608bf38c5148d0b328c2cca736c990f71760c14fc4fd4113f50c9895217228c9f0c72824c55d10109b4fcb30bb1843a83093a13638c8d08d53c4c49f1462e55513329eb187baba172205510aa9824c4a895d4052109b08d14e2ec5f2de1c650caf0b714e11a50caf59c8389897e0e64fc878c221e2624848d53c4c4a1a4e04f53c879466d8484bb1634c438d410e359428c5c95521ea88b995d26280a1a31b060792cc2cc950e32bc544cb08096717652c3c9661522ed2f1eea98718f71464045daba26616751d1905d95227c2ed191727184a8a94c42ec38c950c12ae26c9789d14a2543c96680a42146504254519852728088c8bb4842ec20c468951463087b9824053131c262504545831794bcac8a8a425d852848a5e1e44a85d9122650105d92a242549c68685bcaaa8632c8394f0989ee41ca7a8e0bb2242ccc11322442dc9b1572ce53c5bd432bd011012629984054f27407327cbb0910e65489b0752bc658b307516e27454982182244b509b264e336d4d)))
(br 151
(k 8 15 0x87887a962425251f08fa022b687a76039966a4839a4225c59a4216686902999664351f14e8f84e9664c4a929e49d4923223eb98ee21a83a7631cbb11f1072a443c909664fc9309510707747ca918e152304b32ac4d826c9b99e29c29ca30d747c49819235ca319e24c814844849508c91f204a68a495b26e47ca92ec146548912ec399ae19e1763a9362b633c8917e1465386794724c48429a48ae28fa1a0c915b2245f97624cc746c484152255214cc8d86085197629a5c85592a1ae0ee2a4bb0812e4574c94842cc4e49331d1f0908ee50c4789b3dceb1190931ae2248390d242808a195114341c41d011012cc46cbf11911935ca794317e9997617646c4653329c4ec1763252150c16aa1a1a1dc434a73dcdb)
(br 157
(k 9 17 0x67a5a1594b46d97615b2e6554b311936d33262036d3f554e30e351c4b89138c4c4af0a727438d431461464c53359c146999962621c623243498ace5790f1965d89899e8d86385195e9b88c8a3a361c6089564bb19e8682aa4b88f13e718c08e315f21aa8976404db0a095299a0e1b61721563245f4a897632c32c8f4dc988a6a02908077524579769b89b9962a2988e3434f70f71661212cc15ea4a66b988f060966ad85da8628656c518a1a022cc2cccf1214cccb0ac94752423c5995e0b333d5d0b34fc52423cc892220257a1a2b22ed2103e8b32325794936ce349c2dc658419d60a73ac65829c56428ca72eca39820872249152498952048a9254aa60488c1524a90c12dc95049cc11524a951073176a994b09d2a63c8a89462b22748094d524b30712320f66083887b8a330565112149205812626386357129a56417629c91594c08a49120b52246585a9222cc3ac599722b2254bb5443245a8b314925501434192a88548b91811714654d0a9644a49510a71661525d88c992acb1a0c92ec2dca692a2d465a020f615c808a7a665249d4851f)
(k 9 15 0x9503e92624e4a883107205212a609097e2bca694626c4853309326647d3f24e8d82ed210908a35cc31d930b5ace64c484a320c4854347c28ca9a6e23e8d829a8394f485331213dceb10f02ec754844c902242a4851a4e57982908bb17e3dc8791b22c0b891b2bc2e23a8fa60a42524950a5a3e15e28c7b9826042ec2754d14d27c274ab10733d211214c4a90404b516e2ec2ec5f9229385c53924e8f843d314b42a48fa4246d0d38c21a9085f8d72868c85f8a194f38c4e83aa629389384789388f38c3b89b484f71530a69760af3051916a7187191b20d0f0a6aaa4b42de9097646c878a1a32839b6152057a5a2fd072964fd0d2664e412632c718184a92ec67a0e1d60bb41d3305d8ab41ce33043047582bce33dc3ac6345d9ee274a94dd212620f736c809530d70cf1491025d9661aea98ab0449522cccb14336d330bb2020489524794f0a933c5fa921669f81025da864649c8a6aaa4c4db0a797613aaa840952909c6938ad8c79530bf4fc6da661761764345aa421492ec9090d1325fa8e091132578438992fc2bca921a7185488718e484cf46d41))))
(br 145
(br 123
(br 144
(k 9 19 0x15538d3f18e2ec4ad2f15615650c8f0b7282a68a895f2fc31c17d6f0a717e3b8db14d26c27c4985c95639824c752be18255aba12638c6d83b956548cf55c1929b87329a2e6a18418c9256548a894d14d2a255d554c4192b990149c5549b9310a9505810555810fc2a6b9a624bc9593715533a305410d1544bb04ea9a22c6289895633c1e4404be8b08db12a608a95cc67aea2c2ab89e07d3041a4a912aaaade6741165490113a2e5811312f22c25cd550a96044e85c8a922c5555133a5d8b9a4ea395e20e0bf4fc12a56c9d5355528209f09d205550ea155534c9282a188381364ea9a548aaaf2a381a22b6aa93a1d54d4c495a5a15e30427c57abe11a5f8af95d07d554b70c11d42a4ab19e1a62565b902102a08d09727a86993108f0534c12b6b399d15d3158d08f15e2c2a6a8611e20d3113758cbb14d2a25641823a85d93a3151308995ead823d7d2ea544585594dc23c13caf13e13e5485789f0ee5d9c6a3823d610bb11e8982ed132a2ce99214d2ec5384a95e17612ab784faba29ab09820b39824c49d04f2d452afa2ba64a022a2624544808c55742dea8afa2a2a093f4ad3b)
(br 109
(k 8 13 0x83860a5629c4c4b5131155176c79672de989c69c93a3e8c52ce2fa5bc55d0f4c41dd414ac2aa2c29595d514282ae91e59d0708f14e57d434ec286808544c50fa959672aa157146958ee1454ed075940bb38d430b39554e52b053ae61732ec4a922202608c4828af268a6257854c8f0b713e12a579c615215ea18d159c3b82d4e326c4c4a70549c63444aaaa0a74ec5189d87727c244af1362824c8ab4ac24424e5488114d43d61147504244d105593e95a0e968838478b38e327cbb04fa0e5489f8bb0b719d5556713253827e5b8a34ec4ca5611e2dcab14712b2dcaf0a70a941cc90a905f0ea5bcaf88315e5d89b50cf5)
(k 9 17 0x1563048f13929c2acb708f95616a2a4e318216c9f0c10ab2a49b0e31524082825496e4a83d4b713716e9c88112a29ceb04d9672025b8bf19e28e5591613e13a255310af3148f82fca09322dda710218a2648b1450ab5442042fc952ba15eaa8c55040c64895d10298b2a03089d4c4ab2a42a219d544bb51480991152151514544c55f45f42fa2ec9f204314a94c415227e4089f4b4ae9452026444e55159438c27cd309f2bc614bb1515743045792a1166748096e25a54b1212a12a176ae8ab16e26e5193e1762aca90952bd414ed2b0b084c8a92ac4d93b16154d391822044ec4fc9315b28e57a822aa54c8fa5a0bb27225a54ac24dc608305131131dc26caf2b613ea18bf5041554b53b2868391f04ca7280ace04988d5cc20c498ee13e4d9522e607b2a56725440a621021614ed4507d16f15e9da82276988608b2a82112968ea0a94b4a2932276282559612629ca5613651c898eb0988c2152a084ad572243a8aba0249827ecea82152988ce9129d820e44a761072249328e5e480b0218220458cce90128617344c95926a0aca262202a6813234a02234528a94e51f574c71652aa15e488b759c245532ba2355909f9592a54d09f2562bcb90bb15e5642bc7514316747c899532ba4ad653242f2ae92a11f30eb3860d135cc2bd6d0af0af47d5b15b5541225183a95e17646a022b65552b62429c07d5949f081224bb09f19e4e84acbb2fc24c5d96e2ba4ac9b5142bc244aa8ae95525423e5d8b7515890eb1452ecc90bb2045aaa229a028d8123eca99d544be8254bb2748115f1671672b69c88fac6a68b3828d83275551510ea958c0ada2a6a28aab3ac4a6216e1262b6b38b3a9a649310b08950955345859959c255312040bb41c41c8159c59d130a6ace8fab231a274b28cf54c6452b4b4d1)))
(br 113
(k 9 17 0x9daa249c27d0721e102574548489011322cd0d05a8b34ec9385798611a5b82d5191d4d15645d96e5b8bb1dcc4a56344af21a4046895e9382bc59cd147d470405272bc28e405272825ba7e16e5042cc6892b2bd3710d0bb1a213218caf59c3449f41c2a252d0724e5384fc2bc4fa1aa6a1e16e938a6a0e11e96ace53c1dc57a3e0c68785b8af0b751c32d0f0ab4040ee8f90f27d3f122544af29e4fc4f8a8a3e29a879014341565b8578bb47c27d0f10f41d53564950af15215e5d8a797d29a5547513a0ee3458d2bc4589513a2343c9552bd0149c22ca786195e5389d8d327c2ac4f81d4d10c6c18ab2824a8791721565495e17649d4f054aaa09d1525785791e5d89f202a6a0e0a3901196578b749d3f4842a4808811722722cc2ce4051925a2b22d5393448688082bd4727d211e423e9c94521a8799e21e1965486993f07743c468b927c4fc4b49ca1e11a2e4a988f8eeab9371831390d130d4d10d26413621a33a8e4e4ab49c26e176a0947485072bc52c4853704da9e9392b1012ca51d3f057a4e4789b95727e4f86893f47cb71470d14e48794b0d149c224d30a9484cf44c13e29a3b8991968785a85a8ce27d3f16507526c1d49c9270e62650f0304751569382b91e1cd57048a4e1f41cc8f11a338a6831eb7a9a938182a68ea1e449cd1127265470bb2725593b1dc122564751322429d94e24e14349ca89412446096f10f2a439a7e578574a284f94f4b4bb23649c4b50f41c14719c9ca4e2de4789f0608ea5796e6d822c0ce7a9b62bc9c93215e16a4c89143422c579414ac4045789f89f2742bd2b1372ecab13f33c11a2e4ab484bf)
(br 117
(k 8 14 0x9c84a98a2a415e2a5212ec2bc4ac968b3a625389593153c29c9685395ea184ca260db31489aca27612a4845f13e44cbb048498a76538bb4dcc713729e4b44ad6505495e0ee26cc70c723cc54bc26e2ecaf4cc13e8989504a976518cb15e14757cbb0bb2249d84e9562723a93e68851c9f15113e5da1a14624c5449d85192f5944ec3ab2a4f857932958518ca8ac96728cd112d4342a249a7e5389c84e47544c3453b1022269892b12b4bc1024a8c104a89d624caa6213e97ace13b2a47931d1f)
(k 9 15 0x13713b25a6391f027cc531c5d8cf5744b45351f0bb4bc9b8af43418e33d4717b1ea80a420ee0bb4bc5f8a884ca72b3a560c147c9593112b2ca2bca6889404c712d2ca554c09590772765d95d0891262ed4d14d5450d0b30d10ad92f345674c456c0af25aad94613b56d592cc4c4bf43404093131ca356c28d4b1762965fa3e08331c688578672cc3b8689610b0a9a2dd0d15d4c53b07310d1a23b8831665d868a968999e87862848863aba1522fc1e50d2961671dd1304f881344a333c2fd2b12a879961162ca0af1dd0129e638262b7863a7280a5e0772bc0eea798e5d89f82653f1762acbf0770a795e59859ace15159cbf4bd1b022c7a95744c44d4351c99a4e28e4ac276b085daa2434c51450913151305b9672ec59c2ed4f17ea3a6229e2625446594d435330b313929e5b95704ca725785199612255c534af4c50143cdb10f1161022764a85ba262fcbb1212d416e3095211b1dcb78a92bc176868c513348480a4e0c3274234bb3445aa421213448b12112f28a5d8a692149c9f12157428a68aa628e5d9670bb23c62a422448795d12154ca9054a8e43c20444810290952279762425a8658f22a2504bf434cf14d2aa43c29a4897615f584255452822bd2b16f2969592a59cac9131dc25e5383aa3e132958cf204282978a0a56ae88688692aa98578968ea4052134c15544c5f92b1414bd6505bd672ba514cf2ec3149792b0899764bca6a1e152578b392b2fc2828999ead85644bd673442acc10f22865fa3e25e2fc5792b09f33d21057a422ce2254114153450490a5e132ae8aea5615e9ba0263818ea0aca30629c9d15d3045480eebd9630b2a9e628a8a1e9d8f52ec4b57906598a4b56f11b1a61812ce9694d0f52ac2864f95f2c22beb194f4ec6048695d2a25150f2ec22d5704e92d1dc9d98aa389d84a9412ba484bb2ae32d0136d07))))
(br 151
(br 123
(k 9 14 0xa184b857a8686856c485731dca1a6e2e613ea194e322525070538af9495655d15d2be525711735342be68aca156ada3ea48f523e1469d82792654454c8f93e13629cb710d151484a49412bc5c45ccaf0a0aba544a2aca2728f865551062a62515711455940ee58d0d26250d414ec276be9372e218aa0a925da562a623e4e4545312829585c54d0914b49889689b5050d08f93e2eca392b524204bc8c50c894947c478ea01eaa2409472e52134c4844e54b4cc4045442ad7d4ac9389d8b992b54cae94d24e53d3105cca74841d4a689926c2e2b994d23c96a860ea24250d492563d4b293b0d34b50709994b2ae5949da9e41c24c6353b282524b2a8618a14e5a8a794a2544085c547264244d14b4504276988c696f504772ca05f14f4ed410c94e4989261534e4af4ad0d0b99315b4276a883b83ba8a2bd710772ca9ca5625a83a1e6d841d3310754c9d834d0756c57d4305e55d484688af98e8f84d8909ae9885184da422ac575531a69b85185b05cafa4b9372962faa98d34aceb)
(br 117
(k 8 12 0x14923224c4fc1d4254ab29a908d141c4fc4e45b92659d131490d122631d650b3131344a49512bc56ca8835c9ca32b29494ac4ec23c5252b276be8a4a9a90899840a2651d2d2ed4f2a4d715d41c9d86ba9218e968898c72bc25c639662b215232575292575210a8a3220e9084ba623b85c43a9511652dc930932e2a48838b31512dd3b1472a22a49c9652bd2b31444c35ca314b2cc25c448731131662322d8772ec9f0bb1392ccc71a615168c27d331a644c27cb30d331cab08f12a13a1d4578773442ec1dc954ac638b318a618548578a693e2966ba421662be4f9a22722bec998e3265c52b0951712966886b97157c4c55d068ae2a48b8a42a884b89f0ee256838ba95f31d3b24d1f)
(br 131
(k 8 12 0x1561512ac52d1f2929588112a2a4484ab4ac10290a665d82aca90a0a5649a261762a2959361761861869d84acbb2ad5b0aea764ad1f0bb0c32829589b1568082baa098a15e24d0144cc70d12ec86a762265249092628aa989b29606893e5d84fa1a17e9082e5211224da6609113a68868a921a2a98a0a1a484c333c28212a5d95d2b2266a494d4342a24ac4d8538ea4085392a908126629494acc734c2ec52c29cd321e534534a492d2ed470504bb434608a08935742aca6a8e274344a71495456505da1e464535210c118e2ed49404db)
(k 9 18 0x5782b8809ea29e5d8c525c2e64b9260bb101122264af4ac7713b0d11222054921a2929095d13b5149894e0991664b87714916f264930b3080abe2ec9350425c498e60934ac599732ac2749983b9761a65385589924d712fc12e2ac146404991dd4910114e7a9410989ea26595080a6629c5d95e1492ec2ec8ca660a316f2643ca921821324e8bb2bd015c40912bc5597612e0eeb784cc971331ccaf29615e5da02a69ae0518a95ccd70d331c324a3a7e2dca90c727c599324048f8c511215249a1a1311cc518c754c434d31a25586b86993147c1666b89d2bc4342bca91a66789346c4e431cc54ec1460a9505651a662a560af3149b02a4ab2bc6984ad6f24c6382e6a6840a5a868c747c27d3b0578a9434cf1a25d831c9311b51c9d85bc2cab78a6a4e2cab495ea393b25a5d8a385d85d91a28e4e95e0bb2bcb713e05d91a57ace1762ca5785cd2d2744484687314d2ec9335c2bd274cc4ec28e3b8d717e2ae35c735bc13a57a660f55bc5798e24c0772bc991229c81aea695e2dc2bcab1265da026da26081544598b29334340d125a5d81dd734ed1309314634d5b0a705d85da7668a269b88d8931131a67a8a88a29a22b6b89314ec15e8d95b55c46468a5a5999e19e46c5d846ccf28652d0d0bb4acbf00ee2cc5d8b667a2650c8d86789893a31450d654ec5952b31c24c46c46d0126659851a5616646c95986165139266868b2a564997617617699a5a6b85cd4d2721452da6b92744cb38a989346467424d19262a88b89332a21514ad451394348c9313140935b4b982ec9323c2bc7744c1132ecaf59c98a8e0e62325783a8774e44ac4ac5349cadad19260ee2bc4f89592e23d3b09517d29a4685f4d729a2fc914c50136d0f))))
(k 9 18 0x2560b70b71dd2b0594cb1668c8648711225a454561182959132626281468c90d32c29e8c95516e5984789f44d3305ba3632c15e8da261460fa25cbb15e28a5b82dd452cd2b06996e32d3311325698a0287844848498a2658444d4f0ee628a692d2e257498886886a7213a98854a7e5751343c484a71c611244c53a56a381c68d98a256a393349c57c9588791943429c25d670a7976a492b13aa384ad4105da824ad5110f464a398a0d12ec4e8a098a9684b82a453aaa4644789f2c69f853d2d2ece30b49412ce156a4a36282a7853a3227c47818a5da5687a0212e2824b4aa98a43d2741c15e29e96825caf5045049f4ac4e44f8325654b5550aa955594b7a562de6588f0c50a55950d4b40972dc2dc9d1712a21f4a54ad4504357d0c5634aa96f0d15952b11e9ca1e16a0972ba4fa565349cace52428c25c51caf38c2aabe9613121569c8518af5052b49c2de4b4579394ac4795f057ade93a8621a272938869c653d3312b0b8a562faa8a1e2fa808b792b2753104f94f202718a788332ca1829d4319621a4c4831411f42a4c51612a29f84b97153d2b484f7)))))))))
(br 148
(br 97
(br 109
(br 76
(k 8 16 0x1043e86d16442a7a2bc750fa3d428c57a5641ca10614342854903e942a8852846c5f8ef1ae41c9318aa08510930a2a4a320d313d2bc930ea18e50863a163144e8e21421ae13e838958a121a46424d0743d630d715ea889e86ba5624d512568c8a71c648c8d8c0a0e9d838d91292938a481e4d32854510709fa3641c931c6a09f21ae28a7c8a388793b24c9391b24642d3d0bf0fa27a778ea1d649c859171153bca70d725e3bc8b9ea0fa0a124c24caf2161269d8a75b429a3e88329424c4289751445c859ea9589f87aa2e14e7792724625a8c89aa2a24c85a86788508b50a115e49c7d034a7a41d0b0694342bc650da12e2bc1d50f38c2cc9d30413a8784e9ae11b3c49ca5e28a3027aa2e1426085986394e0da4d49d11634c6106394e29429c9d13e83841c8b84ba5e7a8a113e2364bcaf03aab22850f12c31c8390f13a34c2849754c46c2850f28d01)
(k 9 21 0x1845281ae52a0e13a95857a323885996a0a51c4c524210e20c5f89b11e13642828c85085144c509d0bf40429d0721a13a958f51b41363bc05e5d88f13e838889072fc3bc5f95e4e8fa13e38824e7788890127c41c8f1364e8a31e410a30813a126638b22bd010931962bc1853b1042488515114443480a423e89a8ce91721eb8883af22e2b0883a423c821e639263144bc419763894a6485d846cbf04c4f955c32d4712e878a1a4e28e4ac4f9de2da8b88090f35c9d1211f24c48c94a7881161c425c90a7a3491e4ac1c48303a90624cb50b31e40ef1b49d0ca13a388e326c1d43bc2dc3bc6911e9d843a564e89b077936888a30478d21071a4b524c38caf1f4c106b8c729250c86ada41c31c23d070c135c5b90d58c41d2708f4c45c46b9ea14a21e4bc970a51e443ca31072866988d86552b27a879170af22e7a8aea0e3a83c9368084b83a8d718e3884b8d215e3d81cc6923c41c778af21c31c438970d323c4c4af13b28a18e9e863a6241d0f15c35c8383491e3bc8b12f1de1925789890743d2727409d93d28e4b85aaae658c11469585920222cb993d35c8688f09725621cb31de8786b8478a587335cc742c31d1b0515351f25249706160431c60aba1a62e6514c11cc1cc52a7a2c643c9d9812d50724c274879171ae3bc1e43bc13cd71d43d93128c2950713e6281a42b92e24e28c1a4af21c4f85192623c13d1648390e1462748691e27c3bc930af10723c45c6325c7502f85b0a63a88713e4283a8690c20c2429061de1de578f6538086a624b88f0f21d493a1e4bc49cb730412e49d0f25e5788787316a49d0738ca1))
(br 95
(k 8 14 0x5a90a18a57845aca4f45914713124cf913d484544ab9814d44d55912b4449d1011f25285787128a525712da49cb0869274184b50d70d2908f2256116505170f30a52d438caf2cc49cef21a04118452c698e21265154115e49cf909315e116868578971ea24c35c9d2cc47c6993e808368591162145789f1173d443c6b96625a2bc7a9de789320d722c5288512709094e24caf12722c7a9453bc3ccb30b325c0ce938d727c35ca332416a38c9f0c62143684c89324e7781a48896a1c6858610b524c8b05189b11677895a161364ac2c94e18c58c989f208d29c6d34cb9)
(br 81
(k 8 14 0x24e27c3ac478758759724fa3e0b927cd712722c14e8f89b1164bd0b11f11f29c4d8cb0f333c464d73e414e9598e27a52c0da868b998e2627ca3e2760b94648f9f209914263a7a14b2a69da1a6b89d18a2943e8b935c52ca706b9f21f46d06bac64c49da1a27c1f45091122d2b04594265a1e0a48a58bba4288a562220734452b4c421d271353d44349b2845288781f5510f529d192641f41cca10ea1420e40ca3d86d1591f49929cc10a707d0872151112b284308f508f14e1f43da3e0592145087d12b43c9311122a43c792e4ef)
(br 67
(k 9 22 0x121142759432ce34ca592f23235c958e324e4f90f0eb31c1962bc8b14e59c87a2e0af3145389d0f115e4c8238e330434c429727785388b91f2845d883a421425c8b52967c83c853847d21274a113213d20e3bc9d14e27c27cbb3041ea4c86447d1ea4e86117613215e5094e788959210219321c4b30711591a4a29821822744c9de0bb14e838cb1664ac14e4c9ea78829cc11765c82a9a83c828434a92114c10711192022d4a488a4c84188096616660a6a1662c863a42099304789211b42642645992b464509de0e21662d4a10a15b44f4990bb514f90909de5c89e85d8b515e838b31961968c91b1d60a143ce30e316631c43cd742c2cc509de4592611a5248c8878b31ae27c304ef2e4126608f23148085a8c13c427c304ef2021649d07591f31c8b8639ae18e12659a1e11f2bce30e31d65b49389b14b3d4ef0c511f21e7193e50a22034a7a4e8b2a0e47c3046388794b3bc83890a7a1669394246430463a021827884e843d4523647c5152b10718e34d6324e509f20fa31cb50509a63bcb92dc29c2bc9701265b52f15e9596623c9391719615e2751f3ac2cc2bcf322c22c1ccc735c1767591f27c61cc586bafe59c8f9010994650f0cb15925e75a0e15e2343a84590a0852bcc508531c60852441c6d0611657b10a14222c478a71cc256578a727c9d3bcc9)
(br 60
(k 9 16 0x20e31cc928642cc716e26a458b54048884b97212609b41cc71c6608a491911943c43c304e31d68f8c710b21e679661321663a8cf126314529110c10cf34cb913a0e2649de21e22e57895a0e35c5b85a8af33c9a8649111492840a15249330435c8585090f15e8389b4046798e27e12e8b88f0a11e638caf1352dc27275901216638444d712638c60a1e172202508a4982938444b933cb30294c71112bc930d32e44449d11926426cc13bd3d050a0e38c38cb904ea566b86991e26c5245089b09b1266b84c8a10a116449d4923cc706395e2e46d1150eb45c8f857a361ae8588b8d711f25cf310b11e6388099e12b2bce307193b4f495a1e598478c70a1274648c13bd2f0638e2069274a10839425783bc6b926314314af04b8e24e94a7c8a88a118e18e8887198228a808182ae8f52cc5c8da111574609de2ba2c86087590112e1594649d093304b30499825a88784f93a33c628e30c7404a509ea8a1c652942b884f8d709f1453bd6b06098eac838c9f142888808c132549095a1e45c678c70cf3bd3509593d16e24c5289ea8a38ca10d30a50b34649d1c4295513e54b0ef23e1deac88f093106528ca8a51366284f8c7274256b09012923e89590120e47c7193e1d65784da2e22c3acc71612567785a87d35c22c2bcc71a5950c727a27a4e425ce32bcf502792627c27d0115e0d724cef294a10b312626c22c7d03a83a96622c4f8ef136ca94211e41c42c932d40af41c8b23e07d284ef38cc1031d3d58c4ad3b09b49c2dc5294223e4acb53e41161664b88f3ac27ce316a1166788391712e2dcd32e521)
(k 9 17 0x1311722b24c834c608711d44c897049982256434bb15e25c8d09918225c498da0973c45a89b0933ac1c4bb0bb3247d27c2847186d1322e46490a14335cb38478499ea4651f0d716743ca72e62160e66ba562164d85b90d2920995b4c9101294304808a5176325591631a61421d4c15750731c1cc498eb0f323c3acc709318e3ac8d02e4672d4508a716e3248508d0c13cc7592e1d64ac8d8e32bcb304991e12b4447894e132638c90698e645c8390d2841f4398e3304ef0592b21ea2342c94a1a438c1d469126608434970959925989b13e2ec184a7049294788fa3140eb314c90c92947c8f50d2428348e312b0d2304528e23e4b511b1160f325620cd31165283e8612ec46838c8d126116349820fa27cb50c11b409333cb512e429720839a608f10646d0731d6310749c5cc47c59a7a41c31d2b07b1264584bd0727ceb08318e2164b88b35c20c5752b1ae4ecef13610167c14e47ceb1ae9e89b2a27a84b8b51810751f49795e24641c9f0759de25c4ac8b1a427c459ea719420832bc4b94215d2848d09309329c731071ec1429a95d1f4302839392141f4a531c38831c8f857a7aca883ab26084b824cc725e399d635c831954ac7993a50852842942274498e32bc235010f3256788711270649e635d9508d564c119e59818e5090a25c58c529061424984298a7c85d8b311a11a369721420a73ac454c727413a5389b14a6984185087b1e24684e8d224c3895e0af15d31c3d94224e7c90a2e41f4468ca87d28431c9b304ef10521))))))
(br 90
(br 117
(br 79
(k 8 19 0x1ae4541e28b888942142538aea621ce598d70b12e230e9892f09d10e6ba2a95844458a5622a978959ee22a9392350c4441e45892f53c32288891a9695a3e25e7187512e1ec4187d2c44c84c9463dc3c83c858942265710a3162548539722ac2a4539ae1260931e44c936194c1050ae22ac8f9c68681c4a90a12c4a98550f10aa608588fa49c1427b8790e25ca0e0f21825c8312824c42c8711520591c4549e20792bc5c93210609a49d0d0311f42e8869711c44c8a92c519)
(k 9 15 0xb145c4512b12b12b3dd3f26222ea785891eae88b8b222210e8ba9222250cbc9311ae9a835c739460cb39c5b817c95abe20ca70f323c8388395e5883a84b89f95f13c47aba214938d73dd0d08590722c4ac6b8be21a1ae3c8a5a2e4792f12f12f35d1b073a368f89784789888f2143897617623c8304f014d0d4ec8f1424bcf302f90621d4707123e284d73dc08739c65a5623c558b70834e47984489b16e29cd74fca90609ce142564988f11522945ca7a2722a2338751323c85490e7392722e26a6ba960a911f35c5790e42c7384c8959423a8a528c2226b84e9ce2941e49311510a4e44b9492bd2f2cc51c9c89f821ca10894ed1f11ea582ec7111214921ca1034a7e548b69591523c85d88929498a7a1425244acc1087264524890c108918249aba236548126b89822a4794bc24c0ea9590623c28e41952152152a19ae0e2136988692ec2966083a942448564c1264f731c08926cd71260974ac9c8f30549121f4d74bc24c4fc35d471761fa0e0674bc438932cc35c7b9060b335c28e2ec970970a315cd70972dd2f53c1066b94e12b4448c859a5e22e4185da0e27e49c8690b0694644fd1135c4ac83abe10645c7384488b1065385396e176838b308915222e42c539421164b84b9326ba9e278b88591612a42846baba4341622a4e710a23645ca15b424c538a10934bc7d30225eac8538831ae9885994714320c2da7393f25e2da8b8b74ac4e4598a8a5651d370bb1062da95a0e14e20e508a91762647b9aeaf84487991631c4c8930a726c26c538bb25c598b720ea78be12b1d44ad0d095926274b312b29c4348b9e60fa038a1a5891526c78a8e14e274d72bcdb))
(br 107
(k 9 18 0x16e858f221c46cbf0e72ec42d4310132c2e43c9e607510726e34850a22ca885b0209d1c4591072943c82853d1ee2ec83972908908f717e12e14a3c85ca423dd0b14632d0d09d236224a58a315e43c5f88890f2ec43d0b1211427ba560f333c7b8b70b9136858d21c41c4bb21c42c5b8f224221c4d88311e558388834c44487b93209091e6585d83888947c830831a4a52a42e42ac4585588b174529e617e52c7b8f62963dc830ab0e699847c4d0b92bc888e728c0ba7987926c9f16307b95610618d171168d93b0b591150c11245935222a98458e62ad0b0a508b90e42ca12223c423ca932c32c4f469262484295010659e21a4712225d98e15e2844b41c4579e214e508a9294524528529522e860852875284550304af196b59212022ba484175492847d0a54c41461424394a1e4b905194a4843c4808c11f42944ca7a14611b1848713d2ecb92621325fa6a0e225643425d35236142ae8909823e879050b2a3a8508c14c5112cc20c43843c21ca71a420ca72369e92b09741c20eae93d3dc52c97a169094202789f20c2a4870f622cf713a2ec71015251949196438831362bcf71e41c5190a514214aa08e70d2544890b1a322744588c99628413a16d32c8905f2853f0a14bc5fa3613a15c458a9933224224bb43c4ac142b6a928b80f653942579e20a74c42ba85b2a176388794440d2284f126431aa49712ba4342742ab2a2ba1491422a8508d25c56d1792c2908ea2421954849d1123e8858a10a12753107b10e04f21c4b8418ea4c43d94221e5189f0992bcf7304db)
(br 147
(k 9 19 0x2ba2ba4847d282594285611ce1e55d1b6584575570a127c3492d2222ab2a52429c2a448c9939c4f8739b609f4345d9013dc2a42ecb32c6858a18b33cd59091a0e196718f309f36c4e46d88089f2923c8a939c1f47890a27228e608f11a56d060a8e5245495d13e2ed3113505089e9b6ae90703cd3d57469121644a09650f31b64045991120eb0883883ac23eb2a1824042143488a0db51c36cf3176405490538d20d2a39520d241c8f9f2b686d8cb23e19636ca311f13e22c6d9e611639c7ba8613259ab24381ee4d88f14e28c2ec5396641c8508520271850c53901214f30b31ee10a798989c61a51f016654a82428694b422c4f8719e614e598c72842c51103497643c5585da32152448509e644418e44a021162241c64584397622e33ab621a8c88c86736cb132ca500f6338f938d470e321612e73a1e12138c4848f9313dc21ce7121444bb0919ee39c9f1211214f48c8598e330448591143142b09e65c8738b323632c1d40ea5889d2fc5087b93e32c598a736c29d3908d9b64842c460a1a1649c9c641c1ce9180b15648b39d0d05293b38cb318e45c8385899624627c719ee46d0104cccf2cc2c4db0b321a284cb1310589b611631a1a32c1d4b338d0f058a2e27c8f847c9e90114c2923a8e33045252f149464b30a19c6236a78a4a326d8f93ccaf)
(br 157
(k 9 17 0x21e39c698598f241c27c264b30909523c99e0f32cc33cbb13e26e1e68f89f0b329c47cbb256878259ce0b333cd30e741c870498f227c4b9c61ce1663ccbb11f34c7194624221a5585d89313133c2ace32a424d2b0989510854849314219e4c88f90e7c83e871a4220c608458e22843c93e7b863847832cbb11267865a020b734d2b42c4f827c872ae599370b329c2a4cb33c444265190613e4508b134c4346388f99e44832d0d1666d86984f89336c34ca70a731c29d2f4ad0f09f11f13d32c5985994e8784f8b32024349e854a32679e611f071194830419522c4508cf32c194a7015c71097284284b70d241847d3d32c25c994ac32c9e91e11e27a5096728647c1a459202449ee09709327c2848f3dc8593709f16e8f84f8b736c59836d2f29c2a44f99e7182ec9f21a1c67c87c99627a0e2196a09ee4bc788b12a4504388a11e263810e449762c4978a11060be9593f0b143c4bc8c93e6da0e5288384f9e646c958869ee1e64ac4f9ce21e6987b9960b928425cb138c28c2852f1ee142988f13e438c8f94908b0fa8088f8d319638d0d16122a958c0a7a3e52111925629c8d9071ee6389092b27245439c4c4a317325e6789aa7a87867a3e27247ce30e346c48c8f90f11b4bcac8a090f11b47c9715925e739e65982643050f2cc7c8f11620e622c4385f0a6508878f70f72c4cb075142444a736caf)
(br 152
(k 8 17 0x4f9460e328c28ce743c42ccf10b1562ec41849a1a15622d2b0509267c8499231064f9ee08b24c738850d213e388f92fc28414e958cf08fa56658679061725f90142c2cc2cc508b134c34d0d0b132c7c82e8a31625489798e126162509b6878ab8215572a42cd1f07132c1c45c8d23e443ca1022c6936c54962142809c60b21a47c89585b92f38c8d9352164f4a115212636c2dc6d9421265d8ab55c20c20cf918e8f8348479522e2388a10a13e4809967b94a1c61620ba2c4a918e27ce7041a166d8194850d21ce32d0d0834548d9230e72eca91c41a4c12023e442c8a9420852a4608f928c1a44589f0e25c85f90b2469e9ee4d80ea50a1a21a36cb11721722c8f10508b94342e4594541821623dc678e21ee5c834c6d96250a1aa6830447c691e22e56d524284718f73e43c4605714f443c55d4d091ac64fc8f8f76945e51b4d4af)
(k 9 17 0x1510a12c29a9010c16341ccb10974541824baca26a788274678e32023883483490e2a67b83490f36c1a47d1465081b65091f21a3487d2c58111913636ca88434f310d43c25c9c9211ee4591f2c414e6d9e210f36c9191f1ee60ab20b28d878834cc711420c508799364f8b88a136c4ac8c90122e1e68f8f1524284608958f30a13c5492cc284591192a61b638c3dcf33043dc589462a65084f8718879463dc8b4042c4cf43407954c7312e4e4bf8cf0cf3c4f95b45e4f31b641c7b8e3284288538b20a12c408b284b10b2584db1a41b6588e319e3889e8459628091910126488829c7b9427c86d8b119e41cf129438c9582ed0b21e5f8879a62422bc50a2e22e7989c95133c8887b84992e21c798539211767387192133ca90d317e2a442ccf0bb39c15e458c13cd0d0f317e1e66784bd0721e7193e2a248424223cf70854bc22c8734c4f8af0f710b484a899e1213dc4f9c62a22649097e7c84f8519e61ce29d0f0a746c2a287a162a239c8897610b29cd30e712e4842bc7913e71838c792162a27999e598798e710d3dc8591f0e3242242798f75840f49093554434c166919ce11685a2211639c7b94721e27cc1564b9))))))
(br 139
(br 117
(br 91
(k 8 16 0x919071231ae9e83d98151d2312e52d4f09193625c43a561dead84b8a795b2463dca11ae31856d0d1613bc57d2b20e998659a613a13a398852cc31c6d8609de15b176588a991217648c8c9612747b88c937256998c62e627c4cccb10e1de4b86489f26c331072e64348c877ab61de27c5892f4ac7310b0a127427cb118a598fa1de1524dc1cc6493a27a4dc99a722ec8f0a91a643810e3a9422945483993a598478ef1ae3d86488d92b2cc2cc284731f43dc8f28e2ec9718423cad92b20e11e398a38f748c1727b83c9623e8918c932c584c509d35c314324b1256598599a64584287b93a0b14349591926e998548a393e1ee9593948c19628eb9b2e4582854f34c1167785f0ce23c9589f2cca7)
(br 201
(k 9 17 0x659160a131c5d9522ac17cb307b08929e2748b35c7785088512e1424e8bb2bc3243145d8ba2948f0a929c2949a9471120c22845988b32418a5788f5042851111f1de23c578a9304870730c715e6b8779a62ec27c5d83c8a125c25c4e8bb1ccb30aea6e47a5e1922e46295b0e7181584968cb1535253717316b53d1f0b318a196284a50c5324274bb15d2a6584c10b315635c5d9729e82824e99251c5d8d341c29c598a39722ecf548454c8f8658b59062cd4f14128e2ec47ab60b94d4698798a293e2bca514f256918bb222c8867456cb953c4d4b89ea9084f83256b14a444b315e2ed2f0a71de1de6986291f25c548bb0f507121c5089d1161924783a94e59853871106152478a12bd3d2c43d4224a793d196508658ef4342c4608c717629c65a562ae4f49795f2922e6a7a3e1534f4a494f23cf70af10622c3d8b329c608f71ce4bc638af12323d4f0a79e62cc419ae27a1826b84b8ab08f2ccc90538f6a39de1a61ae23c53ae683831d4f0b329e4b8ef0b32bc3bc874acdb)
(k 9 17 0x13a1929084b972246444788b929c4c8439120612a4598b91323c853cb313a978558a70990e2324c50a9304db06392b2a4658659921a65c9ee1a6106a386d0a94ac314db16628e1969193e07d21a23c4ea4615e6d9e608f1c4184790af1f44499258826c558b313a648791321de7b9230f113a324449b603e9924e8bb16629c628794842da4f49d44432c2bcc521a1ea3149b94723e4344f92e1a6324b30c927448c868959b6222598869125d96219567438919292608ea15e6398e6d8d30a932c514c12747795e31c3cc8f07525c3cc4190e6289f0d309d4ac274ef23e32cf716620e4188711e638d319625c25c638484752745288d10e598b918432c1065498e29427c7b9821846d9121de106578b30d327c13e698af0f31926d92e5887b8c10c91824486098a0c2438791624c83ccf706215e0c4db0ae9ee27521060a9244844a1a10d27c6d8b309d484b11f42961525990e31c4f84e491a7a1aeae8f309e8f631d4710727c4b49e8b9525210a919631cf709f2c411e6386992e2a4588af1666d94e508538c514530429c4382e98a548b90628b32844e86595227a6483e98214e5c86b8c942d2102944298a25c2bca90872cd3d0ea3c82bc7785999634c9ba9e14e8c853cf327251c9ba1a28e8380af3d4c9232c1ab6166958af823d392bc838ef12e1922e4ab0a129c2bc558579e61231a4a731421c4b9a62ba0c923c9710e29c779669e9620ab11e11e6390628e53cf31a6192858af0c51523cca709b26e14e478a39de919b61622a4478a7841a561426587791e64858a1a25a3bc958524a134cb93dc8b)))
(br 122
(k 9 22 0xc936c36d2b0f74cc3bc324db46c4ccab13e192658b31e61160fa23c4044f87d4844183e96613e405352c44d4790789b644842c22cdb2363dcbf2640e66d9422960e290822c4f96225c59a6a164a487932c9d04f81a4db2dc5094e10b25635c22cb32dc610398f7184389920ab3dc909960d72dc418710d728436c909664e822cdb1964484b849c9f32c5584196e29c274b32c4a90c91ae2dca187d12b0b146c23c8f8bf3dc7384e9ae33c9995624626c958539de11b2fcd719e5985481c4a93246b99614e3c43c823c4c9ee29cc90b714e1e411e649ee508788a12741c44e95213d48c9992b2861d4509626d84f48f838a425883c8bf14e4c8a908b2e436c589421964e9e65784f86b96e2fc23e5b9ee1625989e8b10d72dc4908f0b12dc6b8419522cc2254336c42c8d84f91b18c09b3dc9f14e2fc3dccf09093e29ce748c2fc1f4b14cc1cc50c2c53323c4b88736c2c44e8a50af2a45c966b386489088f1122ccb11d42cc1f42bd1b2ae2fc5cace23d07166918419ee36c958599373cc20d530b335ca1832c1c44707d26c4183491e0e226a3e8aa2cc248612c45c8a09010e2484850a53c42144785589f194a911425a5489d112324225012223c5491431e626e578589ce20e4f8588db2fc2cc8594333c36c5f8a535d6322cbb01cd3522414e559430a71564182bd1b22c4849b0e72cc29c4aca1a6a8594212b3c48d0559421422026d89f176318b3274284599111e41b64e91b19642c25c418c216e46c389760f221cb30f12241cc508b329ca908912b14235cab2861ee46cbb07308b50c55a160af50c2c631942176418439522e62e6509631ccdb10b1ae29cb3324c7)
(br 107
(k 9 14 0x50850c8d9164cca703388b1425389b3cc1162dca136c4f821ca7172598658f305ba9613e4389597e1e69391615622c39cbf0bf0ce2dcdb05b9425986d9968d93629c5583c8cb2cc41836c732fc4ac9f0734853305b9b61666588b17e8793a1660735dc2cd2f24299823d0f1066d84487949c2343389b09b2642ac8946c14e2dc731362cc2d90e0f22cc52d0b12132c18a284908f21a45d05d0c519e3ca7a06929c5c87998a438438a5216224558a716e6d9165482e89e8f227a242608b918a79827a8da425580cc87a360ea242539e64acb304c8ea1664e97e1213244e4c096d0fa50846c93a4229ca932c23414ab989d23627c7d1560e627cf30c923d2f07115211e508a509d1f45b44e93208f324a71166d95e0ea29e5392b11f21c4e88d839a5e0b346cbf24225a47d4b2ac29c21d2b50c27a2a51b09d2cc2ac46cb32fc90846cb352c9b15b0ab1cc2843993627a4b4b308f292a1859a3e8587c8558b994316621d3d28413e3c9520a92952132c29cb9888ac618c5cc7310742c2bd2b0c0845a36508478cb51c12129d6913a4f4af29244415c53ae6a19b6638878bf21614a17eb38444731115752f11b48428e5f88da4241ac608f9114f47390e08b46cbf12b11121c39c9b11e97846ca9485530bf15e22c47858d4f20c4452b36c18151d6328a1b639d270cb15e33c444bf1ce8da861161b64e8ae94a10e5c811a7390e549660a713a5589b0ea29436c448b31f42fc8d0f91122a4834ccbb)
(br 147
(k 9 15 0xb69b651c39c2fd4316626c479760c936ccb0db43c43ccf0599ce52c52ccb0a72bc2cd2f053a9e2caa19b6798a38971762ac478b6996649470a15849c8bb0db4442ecc126c26c2bcdb2cc2ec9189994332c50c25d6136c36cb329433c2cce72165ca1a1b63245d8c10db4647986da8aa4852ccb17e2163cce714f3dc4cc2ed4304e9ce918514e72cc29c598bb13e79936232654b08a78559ee1e6978b30f759c2467397eb695e0f332c3ccbb17e15e67832c8b16550cb09ee31ca540446c659570cb5cc32c6d9ce14e32c2eca51010e72ec9b15629e59c59caf2866da4614a0f21eccb09b36c46caf0db09b48ce708594336c8d90e1ce5c9660589962848b0cb50c1965094336c14e5d86592e23c4e8b98c12bcb33cd3d0c90af4e42bc29c8b10e87821cc91391825794716612e9985253326c2c25b4af48cdb04da4611e6489f2ac634b4a361ce1625489713d2325589d0a490e25cdb1210c52ae50d3d19153c304284b136caf3ccef)
(k 9 18 0x234869355c4b29691630b111b59d6934c588bb1ce3cc1c44c8b12365faa61a61925f91a28e202ad971484234234a39e646cf702a51933ab49b6c08a19810db48c8d88d8db13677a222b607d2ecb116634c3c92f1ee678598b991b282b88aba3215446c658db1e616236d0106d996508d29e86996b14754c3cc6599227e588db0325434e48da7a09d36d1111b33c9b2fcf31765f879142258b89622ceb483c480ad26d8658f32022e28da7a27a918cf043942314434b1444690f313d3243cd6b19636c9192b4642845889ea461627989e82cd3d3ccbf08da7a4389f96360d5b079ad234c8d84d89736c5ad530d333c88a5eb689e812ea18833dcad9961769586592148c264508f116227cd309f256778699661852e29e92b13950c5cc2fd430b134c50cb308714e25d2b5a4db041aa636c7b8314a11762c480a7a0b343c7c97e1423c48d3cc2363dccb1666794a03052319eb389191643cbb1de21e7b85d8bf0f720c7789b4ac50c678ef46c33c43cef16242cb30c095e2842bc9ab221eeb08a595221e5a450947304f30a704718a3481cc1848329c3d8791362dca106313257829ca111a142458af0f22c8588da0c22849790a47c43cb334cb9010ac090e1665b942292604970e716622cbb15214f292ae9651496c48c8cead24f439d8530413534cb129214e54b2215229e2fc4052b5c4504f91191720b280838952b28b28a93c43dc558a190736c5989e9911396046050734c3dc53ca19a67794219153cb889e8f13bc4d81c5711de5f89eab616d51c9e8bb41c2c5194b43bc918639761de27cd30cf42c2a4f31668f8548548f72244ac389920c93dc839421162ec2a44589f23287854a3641c7b83888c9524e89e9a658850c8b1431e64ccdb166073284c7404cb29545)))))
(br 83
(br 174
(br 117
(k 8 16 0x8b04f25c1a44ac730fa22c4f98e1660730c2a88bb13cc384ac731e6234369a65c834c4589e31c4f9e204105ca564987b46ca90508d21ec3a89f05c8da549821a62b21de4487d1426084aca122c2cc60a4218223441c6d1074fc2dd1b2a48713708b2365491f0b91322a50d1110a11ce858b72365988f854a42958958b70b996e4e5233bca304ac4389f2ec1a4ca85dab29084f94254835c7992b4844f88aac225648d3108b08b4345489f284b90419260ea5085491a294c7161142448509322a45d8d70874ac6d1422241524c8ca1f43a89598e3bc4345093e609ee06931c24c5b95207531c5490a0d27886996610a5d8891210d25285098a2a24c9b604d9e62250d1270869de32c71a4656c8d8a7a3ea3886853d0d3cc598a94dc3cc778a94f424e8691f4e41ce3dd4f0a5a1a9f87393e3bc57c9a92347c1428f82a972889314acb1)
(k 9 18 0x43ca32361622848b0f30a138cc10cb1827b880864a420d2609112ec13b3dc44ac248498848424c559ee24241ccb16636cc7284215111621062244c83990f132398c225c25c830b119c184850855141cd3128405921c6110a889a611a0fa309111121a4989761422c4449e252831c608a4a422c52712611a0f91c6549262941f4b14c449c448a903d952989960c52a45d9ce1623051126c18c368e7039a363dc46c7b8c21ee988339425487781ee87824c4f3cd3110e2363cd212a4850719ee10e5083bd1b24e3dc48d074845f8b1222458738ef07188715648cef1669589f0e723e2fc869e613b3bc8684493e7b98224e1668781268784996e9192f11f14224cf312351c2dd2b3bc24c9586310e3ccf70b30ada1ea88c11ee0f74353b10f4cc4c51b39c3dc3cc8d9de4449b89794743c29e879ce7194602d93e20c20c874ec9588fa460871a447ca90fa79845859859a4222cf312341c8509790a41c879c624e88890842aa22c68885650d3dc6091b39cbb08d8f324698846c43a1e19c21cf33bc1653503bc731652109324214243a562362ec41907222142958c609da1e778f326e2762be88a4641c41d2122c44450811e528d2908831122c50d0678ab2144448708720cb30991311112dc438b2484588da699720870fa6086120218e28c4683a8614ac3e94217643c1ce47cb3236236778f328c24cc70f118e2a4518c126297829e60a162ac658bb024cc74acc91722164dcf913b3bcf71312c253ca48a31493bc53d3711b40493898a2a444db104195154a31ee0fa4586903bc7d2361b4a32e45283688b2ec1ee46c4ac7328429e6492b1363e98e2c20f71f4b930410e24c458d20ca46c7b97254a420bb13b1ee4accb43c2423dd7305c9de484a310f58c2acc70a11962acb346c1829085d90e24c2be3e5633dc22c1d4c123659a161010a13c51b09394246d2108d8ca5491136c42c2cc778db46cf34f4d7))
(br 153
(k 9 18 0x28c8d10a404608891362645888091104d8fa588c11325786096d137172a496549c1727b8b13ac5b460a621ae2c50d1ea2c5670eb4fc35c73a922924c42253f5641aeb393504ba1a5893f1742c486a961e646c5248911a2143050d4bc38c3acac93541c1765c8f31ae968ca8a49728691b1ea908a795f1072bc8789094652d2b0af0f335c7a8eb07995e658369622e42e5311312dcf72a42dc2a4309512e44b450a5e3c41425c9462c2909313e42c45d8549311cc87839cb1304428879a617634d2f0b924e304bf13a0d72ac4d8609a63ac988a93dc9f067835d8353d0f08ca1e52449ce34bc25c9a92b262738eb09315f42c91875a4e1d67191b48421649d2125eac833d0b1464bc93851a1ea58758750fa294b12cc3045c84da622ce7a8c19ae28e9388d8b90a553c3c4f524e1a69d89b4bc0e728ca4a2a4b4a8897a3225a86a960f321e4c4549463c559027cb924e6093111b3c46497e0a127c46cb712d41c28d0f2467b83cc518892e428c9724e0f65289a9ea0fa24c7a93617249cb30af3ac4ec579a60da2629d8e73041267583d95e3d4a92c4246508c122a3d415286a965cc53d7910d5c457d511735243ac6b8f50c0a1a9d9714b42c283a6a2f258479949565213bc14222497053cb11424b9ee16e7881ec973ac6983ac7b2a4224528a92ec3ac7b92f1de176a788ca763d44d90a1922c422425c8508534ca504796e758a912f2ec0ce4e8bb1526b8c213a2fe4287b2bc13a578851121f44d82847d10d224d70f62da2a53128c2c446caf0af284758d74442742bc990991424284f8af2323d8892c607b324f749cdb)
(br 167
(br 92
(k 9 16 0x1a48b0651ccc103d91a5481cd0f2563cc851471b41ce34d6712b3bc548c21162ec2bc854441b41142a46d0fa60935564152545490a921c2ec9f16d10e514f911b10e25c4acd33bc4450d4bc285153cd1b24643cef04295259436a562225243bca92564588a86095214288843ca94ad8514b2463e92b3bc21e459122a40fa778da26535087a462229c8f69a8c91352dc44464a920c13bc8886110f1de9a91b21c5b49a92f4acb30c10b31de1b55107d0c298911434a302a581182a48ef0ef44498843a6a1427ca7a17613e42c798e74ac50c1b4c10a306d305511354c4889de0c244460a1a2a24c4f92fc2a43bd49181434214f906d06d2a4614549de2c27c849a1a3086053d4c42a4779827b82bd0d08909b1a6778971b40da25c579de9a830830a1a1121a4308da0d352c4b879a729591613522c6989721a1b4b313e58877888951292958919762769c8c90ef51c2ec9f1690d33023dc552f256477877a7225649c91a8e8691b0a3a0e42c675590bb545350ef0b30d72a49316e3244f81a4a508b0552cc778fa2c62ec85434325730459d63bc718d320ea391b63438c9191b11b1d634c42a8e27c10a4389794a27cbb19296846d4714722c5984296914a5d9391920d2176529ae11b51c444bb1ae325494f521)
(br 82
(k 7 16 0x4d4b88691ee22c4d4bb15e6d8514bb27c1166d90721e6384b8694350105921a8c832841063561224788c24f4f92624449085983e9b634c1de598909d63dc7304693d34c850b310e578858598af4f4438579ee18e6d9960e65b81f4932164b83485d0aa6294210d3cc6b8ef1b61167b85083d9261ccc70b4a024f4468490ba1de8882844948419c3d8aa579920db2bc1352842e8d30921e83108f15434c6122c4d4890db25cb1)
(br 122
(k 7 14 0x9f2fc42cb31011842927884f84e9b6808c722490911024c8392d31d210839a61f5350c72bc26a1b69088328c256518832cc0ea20cdb10a6989f2dca10db0399d60b73ac7d22c5c442c80a6a484a307525cb10468fa21c398188ea524584808da1490f7146368b48c28095122436c9903e89711631d35284c916e3bcf125e3dc3c5270f148c8f90711b041a3635d3d4840870c64187346c429420934f531050ac228a98a162c4a9)
(br 117
(k 8 16 0x42c304b30f11322367784c48d952246778778fa608304a94d439c8d8750bb42c35cb72cc2dd2b28c1a45b84995e3484116e4fc8d952142628208d72b227c9d10b13e0d2509e218e3e83e9829082423a98e2a4788890c7274578bb09d1522cc6996e2642849098a6d85d820ca90f6608ef1b61822564998e2764ac458ef2725b8778c7264f7127127151434544aca4224e9a88691b36d471374e427d7110d1667988890d1b66447b91f0db2cc9b9214acb1)
(br 107
(k 8 17 0x9a89a9671de5192f1353dc4d5651111424d4db21a25d0b1de3cc9384ba3627249ca893f60c28c46c978bab3842c39d0f59c46d2f21c4ec4dcf310b24cf70639320751543e9422a4db5b4272644a110f1327886d9494041d5114f408b43c7b8b39764382351f0a13bc95a5e2d249cdb0438db3c44c9010b71b6508f764442c3128585ba36b8846cc71768082e9829ea8a2163bc8d89d48436c24e6d98e2dc2747898a2ec1b4458c73043c43045d2a4305211a42ec79852d490db3bc083614579b631c5c4ef4f43bd6709e896a8e6d9774851b0f308736cf710d4dc18e3e4cb2368782cc9721e152458f708d9525da16c08798799ee42c174c11b60a136c7ba8a0592844685e4a14d47c85b91b106234a94f531)
(k 9 19 0x1de3c432cb12022b29083bcc14444442a4854343e4779e620e28c4dcf310142c514b68f346c38c77a1e196514f70f9152304305452ec42c404e310f3cca3854966ac90e126152588348850fa2344e858a16a2858a2a4348890113d3e4788499829893b0c91822c40c1584b89422645c4b14d448c264b318e8a86d91b59410436c5490d19e34af2589191f210e2c4464db3c41b65890f2642464c863a6a4844848b21a8081f4694441de2a49d1231ee39c7991a0fa4c83e9626484844b1230fa2362091a2c46d8104590db0826494624231c6da7a0cb3e40f6659523bc6d8c71a4a16043bc548f92a208218e166438c912e20c458aa1b6196438d25086d8a13c408e2845d0da1d4c10208958d25483a9160ea6d8458690691b50d1425883a841075404348f12141cc1b4290c11945087c8451b62a44e8820ca0ca3984121c2c85f8d307b36c1b49310e162678d206d91b31d011422cc852641b6284c913221a58838cb11ee6084c843899304434b11b6518918789b64bd270c733c7d5b41e68c90f21a21e3cc2a4db3c4464c92c21b6435510919761046d8839922c441cf148436d111210b14344348d13a1474349918e8087782cd0f23e4eca49e60d25d8598a938cc15641827793f1b621e7c8498c10f72343e82347d2853509d9528a83693d0ea1f4b14c4af))))))
(br 181
(br 119
(k 9 18 0x4ecb912723e758b09361710f75653b1234448fb0a4c436c799ae2a212b55d3b2462a298898a1e23e172978eb10f48c35d0d4e44e483a862562ae8f9075244ac3ad1f21e21e7b89ca461ea5f89199e1c6978db4fc4ec9193928e36c464f349c1aea487c9495443cc87a7649d1b5b45a45843cd4349c5c9392a25242866b893972172a8895a92b698114b1574bc6da621e643c93ab213e41c919d68a87581465c9123d4498da2bc528648892344ea7624263858ab24c4518c10909825c87192b0f322c9d8db2bc2869c9d62b23cd271f424e7597111f4e449d0f1ec36c36d1b21e644b394b1433dcd712327612b46cf50c13ac25c5794b29443cd720c4ac8a9071151e28d94b21e49c874d42fc1ae2e8c908525e958449622567ba3618246d27093a329186d8609ee21c24cb145425e3dd2b28648c4f895afe8389d8e343d45095939444a18eb27652c938579e64847b87589c9664ad1f11148c21c55cf31062d26494511f0d73d46491110aa58988a2ad2958a2a928d82c94341d3d)
(br 141
(k 7 13 0x17e2565790f0d74fc678b39ee4bd3d23241c8f8f32bc6b8cf25e2ce31a9221e3246ba7e1c63dc79a565484ac71a5e24e5f8f72427c859cad8c615e43c9312120c4f49094b112698a394928c4c49397e63847ca327e1469788f96248c2a4508c11621ae758ba25e2bc3cd1f24e4fc872cc3dc429ea224b194507d4c452a5e49c2bc4b88335c8389f92720e2aca384b8a54bc25caf0a134c5f02c461514989272fcdb)
(br 75
(k 7 13 0x6b8f710724e1527b87b9ae43d2f31c6d8cb1ae38c7b8ab4fc2e4f323e0d328638d070ab12675875a3e4c49ba565c48f850c75b1a5c55f0932866ba161264ed0f0b33cc5f12112124c588799ee11949cdb0db4bcaf09314511631c34d311ea858859c61362bc989b621a3e4f324e5f88790b1373cc42c8791631ccf)
(k 9 22 0x202309511e21b631c838639ee28c8f8a2a1e1f2524af28418e2093a10e08b1a43e94927427c939121eea29821462027b8db1f24c89f94912736c9aa9611f1f220972101222b384ad0b2846b863a3e9e81d43492713e26a3e942908598c10f720e4ac8b21e1163049f2c42c42c4f30eb47c49c7991f4847192f12b28a1a6ac92f1d68388392b36c28c93a1e1d63cc7590f4d4978cf31c484638b20cf29643c5fa6a368484c718c43d710c759c41d4908d1121567b9210c72153f0c74ac294788b9063a1e509213e43ac838850f66d84d8649762226987893a3ac5c8c11b64845893e123256838f70f949c1954f5014843ad1107c94a35c518b91628791614ae60ab126639210958f716245835cf714663a1e09798e7b8871629f89396610d224499b61ae8f89385d8eb47c28cd707ba4241c8b0b323e9584489f9620fa509b6075484518509b6146648509ee1d66098e2160d728c5d9b697848cc71728785c8959072846d889182868be1e61ee41d2112f36c24e6d9921b6638454a125e59859982162484b92bc2c4cf03ad2131c698bb13a46436c5d8d313a80875a2218e788c10464eb22cb102e98218228a5d87bab252c97a023c4304b112736c890839625c93e2a89584350f4bc63887a7e15e6d852871836a163acb10b15642c4508a917435c798eb21647c9394613f42cdb4d436c5890f05d16297a8a1521a649c75893a1a588979422a22c4939461d6142859b60b25c8588429725fada27e3049a8f324649c31d1f12b25e47ca911f3e53d4c433c6989a90738c6b92723e25622c4ad210bb1168684591f256549e61a6638838f51ae2bc939b611620e4f841d2143463886a4e0bb41cdb3ad47))))
(br 188
(k 9 17 0x2c86d9321a6508ef13d3e4b88699623c4304c8834d3d0a938c6090e3dc5f81f4918fa348890692a442c6d30412e328554d4868154429e621aa385497627c0fa3498290ab218434c15e4d4908d2ac9625c85093511a2748a8f91e21626087b8b12a448c3cc91a1e46d3d0491822344e8f129209310b21a588d2548f926c164b89011f23c4a506d13f27a514f7146173514f916d5248683ea6a0a39de27c7d10a5f810630a6a58972988448799822940d2224c11b6548798548f322446cdb0f7584a10869110f34652f0e71e22848091146c46c7b8f347d9114b0ca2c24492f0c11524da1618318352c17250a861ee9896342c7789a9e614726a4fcc11492cc4d49f94225e638509b61b678a362ce2369f8f926a87831c309421d43bc8d4453d0a10a91ee858f31613042849e9720ba28e46c3cc8591b6545c8d21b44f4750550ab46c9d58c3e85094a909ae09ea429189793f46448c889de3dc52c7b8f30f32ed1f1352425249fa0e29625e63878a9218e2a53f1490d341cb193115f48c4c52f16335cdb42c2a46b89f8b328e2c5350b95242a48b0bf1ee4bca398e26a59c4f4a914727e514588a946420c4d4a14c44454936c444799491e22c42a45099257cef1350831672e4a58b11429e854a9290a367a88f93f28e52420c9c89f57c27a9f89f96627a9a89b9070a947d2111127c46cef21c28e8f8508870d742d2152c4842cc459ce3bc22c86a8e23e9b82ed1f42c51d1b28c0c227a909372a488827aab95f46c9b9421528585da0e1e24c9b621a21a6091b1322be2e422d49060a86aca420c135c7989f4c42a4909232922426d9427b84588d90723ea38b315227c4448f9072e22b24dcb29455fc6d086a8e5c4368ea27a4dd392c4eb)
(br 117
(k 8 16 0x224b993d10d18e4f431d1f48c48d370e349c47d1b0b90db1ee548c12ec47c43547236b887386d8b705991624c48c8339d3f09331c7b839cb111a1ee4fc22ce720e4988a91121caf02c9232dc24c67106222438508b136cef02cc932a29d89d893296af8548b339c24d2347d2b06d8ef18e6d8e710e2bc5ba56242599422642462dd2b2425888d8a5a56608bb1d40da2a49313620c216499431764384396615e25ca4a4221ca1296234448498438da548ba0934ac5b8ef28c4d4499ee2320c521c5b95244431c9936cd70a395e2cc51c7ba1a4dc43421c909661664852b47c51c9391636cf30b11ce4fc304588b349c6d8871153dc2226d8b10789b62c51521a2a2908589213dd2b093962544106608b318ea5895a4221d1f020d73286958e341c9f)
(br 122
(k 8 15 0xa51521e24c96e31c5c854942106778b11124792116228423c831ae2fc8b0bb116438638b117e04b34d671ae2ecdb1a43cc5089919e13a2a4870692242649090a3086d84fae228436d490db142548a48b11524484fcdb1de11a2dca320e2fc2bcb120c6702909e84998e5089d4844c877921114449491493247504112326241d612a2172909012220c2166808b93241b61b631cc9404890b31ae1527790b3c434c2ccaf1672fc404611724c8da13e31c2cc992a21663dc184bb15e649312220db4d4f12420b718e28c4fa6a2363cd212844d4678af2c47d)
(br 107
(k 7 14 0x17625687843d671de8d831d0b23e2d28da420ea2ec9586083da422a50b0a11822a48910b1764185488f97613a2ed0f21d3d0b195e256a592723621cf30909e60ada927794746c3cd2b11b2568794613b1067994b14626c4992b13b2ac21e9da3642c24c5dabe7ba7a5b48893727657c4f8af1ce3bc2bc46cef49c19277a561922bcf312742cdb)
(k 9 19 0x2867b85d9e643c6790b0a19b6778858f310b2dc5d8db28c3cc8d8b0942598908ac8b72a44ecc1176718448610db18e18e4993505d93e8fa023e431cc905998e18e778639b610a6988728425cb10b30434b74049a8429f2448639322022ecc90f9192a884bca14443cc64a4212e224b14ec2746d8f31012ec428b31c69394a03e99e91860867a46242799160f348c7b0f32866d8808c12ec2ccb32421ce5193748c9391f18e21e34ccf1761767b83dcc91322848887b96249cdb0b6aae544ac94912b50c808ab9592924650d12b56c304a88b31ee2c49092b47cf312719e4bc7b9c641d3b2bc06934ca113a3c427a598f31c642811a54a5e3dc5184998207522c2a48a906588246589069a8176879523045887c8ea9e8518b117e2469e8f6578588f11823ea621620548db1a4870f61d44687d10a1c633c3bcf31b657a4e07995e1467396227c42c86a0231ca48f11f210d38c7991523642c91952988292939e22926091210a0c149c8dace14949c63a8615e3e90d2649b0870a11624b8429a62ec6083cc38ca93044fcb30e310f1167988a8a9136919de22aa481b4a90fab082a8858d31b460aa22924fc85a2203d15e588f743409b434f323e41c59879a1622a25ce306d34d215641827987392b4846782ec4f38c0b32144488b0da279a632223e90a7a19e21646cd30bb2367385d91b38c871351f24844650d2164ac20c4286d34c7194621a146308458da25c4f88695e588544f918227a90864a9214a5650d0bb27cf74ec0ef5244851f26e799070a31e641c67879a4291867a162fc3cc919ee1ee5d83bcf3292444879212722ece349c5b42a44f14922a5f8f90958a55b50d0328f61f4a30214a32a4c08bf1ee9e810a548bb645450930612fc9e8a511a1b454a6a07d4d4b14c4b9)))))))))
(br 69
(br 167
(br 135
(k 9 19 0x778f30a99662fce30404c50690e6508831926d93724e3dccb12e42c8392b09f3cc27cef2c40f72565899671821c4794232cd307d10718e3dc891065d89b8670bb31cb30112429b634c8f08520c4ecef0c54b459811e549b63dc698b332c214f12225b94a28e36c0e66d8a31e62fc4187992355c959622cc2c55b07793d3cc5f92b16632cc51230b33cc518b10fa4ac6d90717e4983cc9e8e710e1963044b9b6ab8738db49c2d6aba7207d305530c514a404438609323288684998213d314a95b459d2b38c5cc7995320e20c5f89e8549e6658ab95146c9585f9c67b84c48689891e588b318a06523c1ce2e8f713736c438e227a6289890a5489390d2a626a162a9992192888f112b3047d0a917e4685988305f2c4a52ecaf0f31572c410e499a62462363ccaf12b34c8588f28c18a7788d92615e799661e627cbb0ef2fc21c20d0b0a31769d91b13b4ac2bcf33dc4b454898a6a146509572222a6598798779264fc24c439521464f81949313d3cc4fa6a57857511246959c65c85987b14b2dc2a4e70b317e3dd2b13b10e3dcbb07ba76a98518571763dd1b05982ea6a9e92b1533dc5fa162e60c5196548c107b28c578bf24c2945b8bf42c142579ee12660c25d5315e294bb36cd7)
(br 131
(k 8 15 0x2ba38c67aa61b69d813e5ca4221c484658d321a5884f9b6b189d96319c27c7508d94a2367a8b90a534c32c5b8d33ac24271856d211823c49e9513ac7b89088346caf51c2824788313649d210e721ca91120a939c939820909a64397217257c484678b746c50cf909ba1a9d90b3dc2a4224f51f26d824e578b9126868a911e1ea2e43e829096ab22867a8b91c5210f512123c3d48936cb12ec3042847905b95e24d2113e33c4848589e21646c65ace17225cf710b14746c7390e1760a150c970a516e418930499824f9b66b828e5785899e39c304d748419e8d98e42c0ab96257a422b2609c634c484f70bb1ae1825086b93b2dc58827cb113a284698c7044a6a484b73d42949b36d01)
(k 9 17 0x1490f9292678549ce4acf312b27e3e4cb1a61463cc588bf1962da3cd4736c0b133c33d5715e798931a64ecef0ef07986d9aec1a4e4f4eb07793f25654839dad12b5946d1f21de6647c9e612675a4624636c30249caf0b1093962739ea2946b89d9273dc2952b48479a02058a4275851cc70b718e75a4636c48d3714701e4b72c4eb1c63066d8bb19e35d270db1c61c6598a395b3ac2c52b0e32567789e9850eb24eb684e98a15e5089ea421763ad5d0af3052339d110a31b66b89f25617249828e9396e2bcb13ac698bb19e06d95e33c5f8a549ce305d9b61ae648b91262a6958cf12b1d65b8324db1372ed3b3dc50c758a39c64ec699de02b88f33c3dcd71422cd3712627c7787b9ce2bcf309382c5312ec519ce1ce6d8d31e628e778778f329455c54ac6264509663cc3cd3f18e1766d89f9de0db1765885fa022b26796149c1312a4509ce242938b6a8e7195e28e1de2dcc118e4aceb05b9d619e7997291a1a05798e6d824cc73ac0830a351c4b8af13c224bb36cd705d9b651c498c71ae2dcbf06d95e79848cf333c15224c64a9218eae85b9730b925caf88348415e6481d4af32c25cb118e2dcdb0932fc2625c8af3e4514a5a567b8638f70b92dcad85b9ae15e35cdb09348c35cf308738c1a442893246444cf25677a360db26c3dc2e4bb0f749c304294a91722ec20cb70db4dcd723c157256589660c92cc8f10e11e6d84b9ae192518bb39c20c971ce4dca585291126cd70c928c6987a8bb1ae1ae9b8d30d725cb314317626c518d326e2cc7192721c32426c739767b86d84d9ae1ce598f12dc4f05d8f51d62ae4ac9b1b6738d30759662ec8f17c1763dcb909b524132939ce24e4385b824c9d2ec5c9ae09d36c404991ae2e4649ea5f82dd3b0b91372a42e4529761067890a1765c51109b39c2fc90a022422dc7391135c35cf533d0b)))
(br 181
(br 135
(k 8 15 0x6d95b1de16e20c9586d8a285890d4ecbb41c71841858a6213e31c2c4b71f4cb049c892561f4b11e24449898a0cb1b6628d3284a50588518ab9629a8bf4c49b92b20e142314989370f74ac77a76578434bf0bf34c8582fcf74ac28cf3106256246ac91b0f74ed070b3952514514ef0589914d5311114ace32e40933dc2954b16e65815d4b13b152298cb2be55d8308ca7641d3f24c4ecb99466d85b8cf1571066da360bb4ed2b0549b628c8dac63068585f8299b652c42cf719e0579ee9594b24c4aca354cd7)
(k 9 18 0x18a1921e6a39071266d98a6b83ccd73045c8b10d71967b86988395626c6590e27a5988d9070a142c7b8b331c05094a43a0e2e42cd270872568589d92b21646c9392e1b628e24cb19430f283842d272561d68c9114f451ca335c4ec6b86b97232c9391b2467babe10d4ac32c6ba4e48c719190d712132c286a395336c2c46d976079196528b91473ac1c4509ae4985d8eb38c1ae7582253b0b91369197631c2e4e316e7ba0e4449f08c9e62568d8db0a8a56196809ee24671851ceb1960d724c5d1212ec56c758bb2c455c9593b28e1369385caa60b92ed4309335c509ee1561267590e15648c8084fa8e71a0e578a394718e7a851cdb35d1b29650c9b88da4e32c2bd2b09d18e9187a9a615e26e919c60b941c8d85ca8a2421f52712b50c8688d9ae7b89885d9721ea8388d96335c4ac6b8f53dc4b49184dac61ea598a322293a165f88691904c8b316266454a329391113d46c2b6938798b92029b8831114c42a4d70b327e7aa160b93e48089e9e226446ca90c71a64047909f2c4438a39631ea90a0e2421e61969d8d743454c25d4309b3cd0b10b12141d230d746cf733c1275b52327a1b648c55c2bd4726e4ecf346449d210939d635c9b885126524ab891a763cd0d0eb3dc27ab98b31ae48c7181ae558ae48c5b8e320c4f46bab611248d190cba76162938aba3235c2c4cf3cc19e6b8b694527a2e82e8b720c5f9234c51b07a8ab9114c46b9234f41a69da4229a8c85c97e2ae7ba5613e2461727aa5628e4ad3b14314738c6984f9067592741cef))
(br 160
(k 8 17 0x1de0af4c52307794aa28779233d46b89f9d68c8f70cb1de38c1313dd371e657815e589ee4d816e7b962304eb0b70cf17e988ef15e26e3bc75a761d652a460959527b899137294d74340f9594b39890a95841526d93d17e2c4b398d5b45b549465270e704c8c91312a4e71966b8738cb49c7b89385ba620e72fcd726c1ee51ceb57c31c35c5f2941762467993628e6b8a533c0fa649452624ac146738c935c1623e8c5166498498b1256529de24e294294d70b22da6285f9660871c4314b1154524608939623e82c455cf71b65489e9829895e8d815249846ca936c36cbf12b1b6a28b735c32c48d4549c28a608499452c45b9d60b718a448909622a8388a389193224d6d2bc12636c909822743acb11f419e2dc659122888d08f1062c8652a42a46ba42112308478d7106164f91322f27890129448c27a588db1c4448a50b24044c9493d507)
(br 174
(k 9 18 0x628908b1222272809662023e8889de18a1f5070c532c41c658599c65082a527107484514b11e224c21e9e9271c618a838839ee50871a2221a4442cc778f728414287862a562a5610679520f2b08ca09e9963bc95a1e3c48d863a16448308f141d3b2941a49581767b90638c43c8f069194a90613e43dca112b1c6859111e298891873a6e4fc77891a222567b8678f726e858888e31ee36c798a4839cb340439ca12ca444aba163bc19e8589f2ec448b11825f8db0a33bc7b89f8cf38c38d574352715b256a283cc67a4e1ee1529fa6226277a3617e2ec60a0e4d8958f3098a3634c4c52b3bc4ec798ac93b48471886a5648cf70e31a64ac8da2213d3cc5f8e316228469838c24cb117e98963093564285275cc27e98869a7a8885d8830871462c4b30419ee2cd2b4ed0f0c104f8933dc2eccf4ec28e4ad5748434ca141cb909885494687880a361269587b9e61b68387121a112528b95843dc28d0f54459c2a52b15136d070f728409336c958a543c2cca14c4264509074043dc5f8a3a9214a989071728d850a2212828436c890f74dc36c9b20e152438b3a561325f84a8582cd2b09594a65907086a1e276838a48bf46c9b9b619e24cf30b315222252a160f32e4f71e409336c1266da7616e14665a561525da1e3bc1525d9ee14b55c55d0f0b349c9b8478b1a1e33d3b12b1267ba163cc43cb90f71123bc4d82cd0f284304e70e72fc2e51110f32c2a4cf46c2a45c8b1ac230446cf132683a7a1660c25283dca13246086909314a548958679e623683972909ae0ab9ce3dc6ba164840d742d370cb3dd5f10b4444dcafa4646c24d2b14711e5fc95a0e11111b21643a7a35cac8889b60d736d0705ba562169b92320e7ba7e0a4a428381ee6b972304448b11c68693e15736c55c5cd274ecaf94721a262435231234dc83858857d214452b3bceb)
(k 7 13 0x49a1646c2a4519b6168a10f10514c741ca12942849b0c51522025f824ca9304588d228a1ae5097209343c4290b21a29478ab210119e8d8e3246578ac92308742c5191b11920e42cdb0b919221a589ee75858850a16404788284af0d72cc3bcb946c2369f8ef464f5)))))
(br 76
(br 109
(k 9 17 0x2cc1ae3a8f728c2cc93035c830ef1ae5989b21e4995220220c9d4ac9e90d22a1d412c2150f11b4f50111b0faa089d0399151c4a78f72922755110d284af08513a448508b308909d1263e83e9420ea349ae1ae4d849843a361468590711927c27d0d3ac46c808e30b34543683e87521a218a486d04ba9e35c7d24caf30415e3bc4396641cd308f20e11e0690fa509826b89b0509ae20c35d4f2b251844a4e1ae28435c958fa13e4187593620e9395621641c8092b07935c4d8a1101224a510f03890d23c9592722a3a84547524e4d91b115274af31c0fa10d21e50c3cd4f25621a8c9011f44795e15e574753047a9621360809263c5451a64b4a513921e03d962a984990d1d42c53d14727a8092753c25c9393a08753c4349338caf0e711b2bc21e578c721a41c930b342cd705888da024b88d95e34c4984989d04ba7a809072163a8429c67a97e12611b2a4710935442750108398e508a30a314a1f4608690e22c450a4e14139c518c726c1a41c43495231c1a4c110110f2a4609261e643ca31426b849c63a7e25c41c304d711926ca78b317c21624cd714741d2f0971ae77835d0721a2e28591e10d35ca33acc5)
(br 99
(k 8 14 0x2cc55859a1e4acef11e0ab3dd4503dd2b2ac6990141c32480a165283bcab09b0969469189353c21e46c95a9e5983bc9590f202a79a61011a61e277a9eac95e28e43c8d8b31412ba46c559ce1232ad070739491924da169382fc24c4188daa62569d9ee558b58388a924c2aca103c94252a1623625e27c9da3e24ca312b0a112621c47cbf42cb335c1824990b0419821f50d20d072561f5410ab2244d9ee3c42bc234c111f21619283a5e434a111909b21a7ba9608f136548af166284870438751065c4c128e1822244d9473dc789395643142363054f4ec2487b8be1d4308a11e4eb)
(br 119
(k 8 16 0x33c26c7584395e09312e1e9ce3ac21cd3097146498c210e25c558a32141c4af2e55105c8879522747131410a5c859294559a61e410a5c9462bc10a1d4e30f2599420a52363dc4dae25443dc24d511427589d1510a89567b89d2bcc908c91b28c71893067893946599521925585183ac4114a5498a1567b8d308710d3dcaf5042464348a88aa322da9395e2e448c5185788521a5caa22a2ac8839ea5f84d41f5272bc28428e9395eb683e9260f32bd5902cc8749d3b0b312e274579d60da39c26a18c5589b1b44987b2bc308d312e5c84e9ea58828c938d733c3d49397e78857859857a763e89b06b8c91f4eb10d26aa78574448a11470a112c7d1925059549c1c64ecaf071a8e3cd271471360f319448c752bc4b0a389648ceb0448966b83a8410e41d42acf73256d0e70b30753cc43ce32bc464eb5641943e83287d08706951cac87d13c4f91207b1945647d3143dc6d2e4c1)
(k 9 17 0x1ae0b13dcb906489b1012fcf30b12e453c9d83c8e27195e1392c4eb0b79272bc5c8d711e6085188d98242c1ee35d3f0c539cab06d11e2c4328712bc4fc1949b18a718588af33c504578c907b95e234c1434a90bf19234c28cc51722c82c4af10b0478bf39cf30bf1527184b9d612f17e499ae868579590c12a45ca923182a49703c98a6b86290e1822a4af0d72fc5ca560eb1ae17e2e4af435350c10578962ac4d8575230b943cf30af34c15947c919827583dcab3253f13b0c12e4938d711f15e758719422763acf54d40fa758e30e31d628cb90b9514304bf0f735c2e4f54ac2fc2bccf1ae1820b12e4af3ac28c759c68693e13e2ac35ca90368592fc1d4411425785fa8a04b84f1c4274f114149c18c612fc5094a0c21b41845f86d34c428309460711b4af2e4f91193cc938cf1ae52d1f1a616b47ceb11f4ac73839caf27a16739ca31c634d230a31e634c9594f0eb35c73a1612309d2954f12687857842cf32fc8785f91f13543ce312b3ac1ea4e9ae0af4046291f2163acc90518850da42c3c861324e709594f2665789788688fa9e739d62768781e54f21a6b852cd72661ae53d0b1c65f9264b827e4d51f3ac6b8bf19e34c27c27ceb1ce7188fa560b139c39cbf23e202678869464ad2306b8ac826d2f53caf0d725c75a1a49c39c4bc6b8979ce4acaf1d61f252527060a5e4ba322b215e4b8acad62b29383da9e21a75a3e798518af27634c6784ec5195e7386794a0671ec99a4e35d0f5cc47c759230971ae0fa2e4e718216275a1a24e13673824cc135c698eb42c2b25184395219e3c45094a18a5c833cb934d0f57443c7982754f14f43c1d5272bc25e5784394a48c9390f38c21c9387995e10e8799e3ac33c2bc859924d4d746cb3))))
(br 62
(br 174
(k 9 18 0x2e40693dcb902e44aca12dceb1e6279de0c5294315212224045f9b63c42a2648b92363c47190118a1e4b30bf019cdb26c4785992e93819cb311e7585b8988eb36d0d06d84d8f2484a135c1d649c6b8b32224d8da1e6166758988799c63dc4494926c26c598b735cef0a10a12cc49972608498758718571b61d4a10e22fcf70f70a11b649879324449010a13c49f0b1063224498758718189ae758e324cb90b10e34444294a3149f0b1404224f10893045082dc588392842847914a0f22c4c10e724646c758f31ae5c88f8cb3141e4cf2cc12e35ca11ce06306213c751125b8cb13124e43c7389f2c432ca50b1314db039c3a9ae608a50eb2c4604609271ae508508b14c422439ce318a16d39cb10e75243dc2dd1b21e04f0c6588d72921855124c53c719420959267592323638d112e4ef28c0a25184496226c6484d8eb14a0eb544c90888621e6499720b14349590758c2a25ca421c626c5c8484958bf2e44d926242429ee4f82e51109097217288ac60f32e4678d754480839d632a211e1882a85258864a361627896617e0821d658a1a4842e4e730408541c75842a4e5247384f912649112021d66085f88f2c421e529ae6d97624e0499d67b96324e908a50f71a42ac711011e428c8d09d8449d6498938eb39c35c484eb1212cca10892140d724c5853b1c4a089da420e28f87b9425299214a788c50db2162cc28451a4e4c4524224499424d84d889142484eb304c7)
(br 153
(k 9 19 0x4797633c4497226c4984d84d9821365d8a319e588579921724b82ac659621e638c738909ee16e809463241e4658f73ac35c519e228416e528c51922847590a2b232443d2f38c9b2dc7b90114a2746287599232d210e328c2ac6588c9d610726c730cb1360f271a7249cb10b110d2e5312bc2467a8b91c62ce9590d0b90b12752110d2422e4af0b92429797626a2848688690f324126838e31763144e85b8b945464a421928c8718e714b24275a221962843ca022024481c4bf1427892e4f851921216404648f117621643cc110f25642c13a738879262ac4f9ae13e5f85c9c64b89082be739274849725e2c4eb05ba1e2465f85c99e2422e48793f292738a2a5e4ac2da738d724226a7190d49c162938959ce75ae61c61727390f0b11c639cbf1d69889786b8cf43c5f92146cb304f87b9012bc15e27946146599423c45f88097617e49c484d70891352dd010cb2849d18a1ae13e23c959562cc3d449c9d2fc5084049d14214a2744da4e5799210f23c758478a324e7b88793e2ec23c519ce1963d44d97e13654c498a391110d4c48f0b728c465272bcb103a9ae24c4b86b9662fc2165f8f716e4d8758d723c23c4d91524e2845d8972bcc136c53c9d8a891b2563cc28ce316609327ceb2e4284f10a117e4e85cca31ce4ec4d84e9ea3acb109785ba422965889090a758db0c52ccc90302b6a2a5342e53909b49cb12922a6b884b939544a0835c958f312b27cb92e2908988b90b927c6d949166508434b10b12fc5289d46429e4d51b2da1d6838a78934342423c8bf1ee46859a4e1b68c992578448b11662bc1b65791e1e62cc5f8a323449c1a4d72741666d92e242524578e30f32c49b304ef)
(br 167
(br 99
(k 7 15 0x1b648c4e93628c524908ea1b62bc8712127c3ac9311b2cca10f723409aa0e46c89404a50a516e8c85d9e20a5224c50f708f36c274bf1361272bd1b11b2dc09d46cdb09d43c3d4e709d3ac18c398831267b9761ce3acb33242849387596628c11b28c28d0f36c598eb35c1d646c839212849b0b31d63dc6d8468a31b6454752bcc1)
(br 119
(k 8 21 0x499d6444c91421626d8d719e2fc2c4f30b73142c4758a12cc16eaf9265c9490b939c7a84acb72144685c94a21e4e85c9661ea6787b97e1ea1ce5c9121ea4c45c88d90f2cc6b942162788878a8a222c4c528c27c36cc90b3236146718f72e46786497e2222e4c50c53c4971210ea07928c4ad392c438c21ca30f61d64ac7991b24c3cc18c27926589720f7284518930e31e63c91a1c6598a50b127438c588db2365f84e89389d3cc484589d607143c8892120e242919261d67b91b3242a22da888a6a425c846c8304f24ca69626282c4c53c4af07596e1c64d8e70870a12dc4d9ae2fc10d242919360db21c3d8c50ea5187306320c13c8d2bc16e6d8d717e4e8274449b609e7192e0ea23626d1516231435c9d2ccc1)
(k 9 17 0x11230404f2bc93262588678bb0b12dc4496526c3249709d09796e196589d63cc32d0f1c613635c48d070b139c21e1d858936142659c623e43420c8f86ba0e48d21097242979d65784d48882aa42498890893144e8455210e34447919614b21e7192711f3ac798cf196588879e25185882753521a484290b11442485909a962434809120b3a567390d20e2e24bd210e743cc905510d39c9a8b18af1b44d497862484b92ec9f0a10bb304304509720f25f81e4450f14d4b1095a6aa587aa4211928c5c83ad352c443d4b21a48424250849972142428578b13ac5d8509e215e64838ca11212e4c16d4550579c61452ece71ae11514697855d2f464f326e1ce3ac5b85093e33c6b88a9963cd270484bb39c9396310d3cc3cca348c0ce798578a339c6b8cb43d7306b8bb17e8587186b92627c5ba1e1ae658908a10b727464885821d2b2e49d8af24e609ce111142978888a11353254b1e21721e42dca10ea325213ac9702ec4b8af4d4b91e21d66081b4b151531085ace4ac4ad4b0970c14ac5ca5e1922bc1267997e33d4909d19e43c43cb72c447d2146cb304e8f715e9a94910143426a5189d1011ae578b329a9084342924e8f52ec50a0232c890274d715e5d8b30af284f113514a5f84848f02796e49c8785f28c13a5b93e0521e41ce4dcb75bc7884da4e5782bc732fc1a44e88f0b294523c291060da449765885898a21e25c25ceb09313a07124d530e70e6589272bc2a68d8b13dc2421ea5f94a17e24caf0af23c2745793e10f2fc448831664b976648478bb0e63c4af24e224b110621c598970931062244b8499ae5182bcb11c641c7b87b92625c9b028cd724e7388717e13623c4b8d212e4993a16e12726c15cd70b71cc224a313c12e6ba1e17c38c484752bca1304db)))
(k 7 16 0x779150e74bc369662bc27d3f0a306d15ecc9b63bd1911208dae258a022ca2c82c9713c4236b89820f1275490ce8bc9828a8b11ea52521024c6096231c4b84493e234eb014962164af09335c5286ba028680e731c6d8af1de8d88214511949c2951b16446c274db13e5146d664664c0a920c735c608bb12f1ee36caf4340af24c6d0af4344e962484c9))))
(br 153
(br 48
(k 9 17 0x27633c4346d9121070e29d9625485496e4847c91e1927783dcb71a65084ecb719e3bcb309d1763bcbf08917e0f65982a4f71de2748f1429382dc9d9a623c484bb0da1f25184b88f16e33c33c4b9a659823d3b12e2dc59853ce71264aca33bc28c7b88f04999e25d21107256738a12a4b90711ee11923c4b96221425ca117e146146698b31762c428ca917e5ca620909ce25ccb1de04992e6997233c5d8294db0499b65897e22246417e4ba1646c779667a82249d0b31e40893dc9716e1012cca314a6485b8ef10113a59897284224bb05292e0da518ef1665c84b82e45988796e3c85f24c1e48d0890c901fa7e36ccb0f717c448b91de498978f70f2468e61962743d4659073dc678504732dc5c84e97647851851a1e11e7b84689e1ee77906549ae2722427392712f35c24246c5f25e2424785b8d74fca921a09309711e658b908f2ac4c4b72a4f706b9422245d83245b92e35cb336c35c59846cb332409346c3d84ea2a508b30d723cb73bceb)
(br 122
(k 6 9 0x508b127e0e74449f12e85935236598598519522225ca9210b3dd2b05996213e5c8738bb16232c8d952908284850bb22428e648bb23c4649391127c2c4bf36c5789f2e45f83c875112588b31460f22249d1072a4ef)
(br 117
(k 7 17 0x1210c13dc20c449621724b86091e126579271ce1266b85884f23c5cc959372744b883a36908a69350835653f0ab1823244345cd072bc4fccb16e1732bc9ba567b835c8f52ca905452b1ae49d4b15e16e39c6ba42598274478838649ee4995e1924d8d716623212611a2565c95e9092d13b52c434f72dcef0598589de8c8a0a0e9784d8599de1262845789d35c2dc978859ce3bc7b91123cdb)
(k 9 17 0x5b8bf1e617e6d8a90f333c42c27cdb19e19e79a4e24e324608b116e4b4ef0a309b14625c6d0971a61ce2fcbb146318484f94ac3041b4b110d15638cf71464f828c214bb39c4bccf2cc1a64b84994612e4285b8b313e609de1ee11e5642dcf730442c598f30e725a214e309746c5da421662dca11471212ac484779262dd2f036982284a3049946146aca625497207b3bc4f89091e1e638d430e72cc3dc51c838548a38972c450ada1ee5ca1a21a80836cef20e4bc39cb346438cb99071662843bcb952456459859a1e4bc83ab69d83bd612e62c2c29412b621ab28a48ef162434434f7088941214db5b43bc41ccf1c628c5f8b11ee5c8778c51734849a843d7309d3bc719661de6dab29385d88d9074847b84688d8e74846d8a31ee6487b9371ce1ee8394215244427c7b94202a90a509b6b6823cdb0ea2fc519821b64b8f346c93434db5b49f8cea6a1b69092b16d1064f8bc8b8ada548c09de5882748f10a0f34648795227c0e2548b2286778778a910141cc507399211a609112cd590838d31ce9084f9c62a23bc4f8c12220bb41d2156427ca30ef2fc46c799ee0f627c3dd0d2c4b953c2845c4b10f70a3a1a548938e727e588b30f73bc27e588f75644344e97eb682e4659ee1ee5b9230779ee8d87b9465654d09313a11523ca908f284db4c4af04f86d324808f10a32ec166578a31e409f0939b67391b28c7b91260824c4b851859976608890f2c18b909312e28d4b0bb4bc3bc5c89f3dc8d0a304f95e3043c8a34843045788936c28c499665083046488936c1cca10a11e415e6d94b24295878839982598518a28f2484f910727c9d0879261921425c95626c658515411e22852f0f71962cc5b8c113a43d4b0691191ccdb0b885c9420ba609261e6468f20cb24c2dc8f15d2353104f9062364687928c1722dc790b920c09e19483605212a4d7))))
(k 8 16 0x13a1ce28a479520ce2721129589596654843841c590b28c91b21a9d9125d9010893c41126d8f70479b62ec36c479962cd3b32446c31c54a0e3bc214f92429394a09711e2fc7110a9880cb3e46341c8d89d0a53c4176388389122cc468112559962365d88f1663985d91b166126659060a52244196e5484e8bf16e1d424c4e94a196468a313b31c2a4b3025d0d2ac36ca30b22dc4e912649ae0bf08732ca508d90e59931106588256639062dc4bcb30c74542a42ec8341c14a27a8d9529087384e8cb0d74fca94642c4f10778cb50c274d712b06394a2c51b2cc27e5c51927a14a8391e64835c5298e2ec23c6b96e14a649120639ee18e478a7976548b3434eb0c90b1484f5)))))))))
(br 124
(br 92
(br 123
(br 134
(k 7 12 0x5242929b830a66c08a105da9e6889d91f21651c9b89986789f15d24c1ae95ad651d3b535510c0a9aaa847d4d24eac842c48ab22b2bc8a109d9125e4d1057a7633c4f8b715635c42d595452d054c935742142fd7324c6115e2be96af2126a4848ab210210251c8d922159244a38a54b551068926544be8a6951136a38812b22684085b8f329e26c8b13b29c5352b31531)
(k 9 17 0x1075944c91724410b564918992446baf211228a23647d4f5e41555914f18d2caac902c08c68a78bb246bc822507216ac815e83ab2b29a205ccc09765b4aaa1e9d91b0aaade09f50cbb514ac824c91a0e42c8f0bb47c15e28d0f35d51042a2608715e2045b90aac88ba9211e47c8d04289211f45c859631ae21e44d792460591948f85505534448c9391aac922c88408911915e4a103290a2bc508ab14a2848b1462bc4ac2ad172142bc204a34cc3104590222e258959174cc35c651425485485b89310e2ac8529c0c4d110f13b45c89823d3b2ca9189da4e2846158435c91891a5a1c62051f0b712f2564b4d309742c57810e258f329c918af0d123429ca51265da1ea8a7a01b49134430868a8ebc8678ab276628176ab8a15e4628af2764583096a12e176d0825d4d2764989d95e1461de4985393714679a460712eca50a72ac2ac7997e12626c558f333c4acaf94d2dd1b14f151256a4829d813145444ad4f4ec35c33d5117e4ad2d42c2be55c2bd330c28992d13349c539230af3448f94f4f442c21614a5a8a72ec23c539a69d8344bb4bc15e9d93e0a727d5f08b0a357cb710b09d926898d333c29e47cbb1061572ec9b94f22c344a31a62665785397e79a1e9883482ad612aa23c6115509a3423094d21440862862ac21553155913f2864dc6b9315e48b0308652d42d53b5441e689a7a1160b722c50c9344c2264593d28427d3b0f32768f816aa8a62246a193728e1769da36ae84b4870bb216af84b4bb4ec22c6b99e0d70aab229e91615e628615354f12d10b4bc42d59085abe918ab9e629e24657ca796b5451b02ed5d544ba93d2c25653b29c2ac7187992e09724c2a4ab35c18c718f329c2dc7789713e23c2dca728c4b4cf08314669841849869214214678f31cc2346d14e578106428615e419424c81544b54cc24e9e91f0611363141e6ae9554f455c9dac2898418aa9764f54f45d21))
(br 81
(k 9 16 0x5444993e8f8c512b0a89868f84ecc34cca1242116988990932428f8b18af08124d3344c1869594e0194c354443a1e10e5397608f9324ec930c30f62424989e9326284ecaf9864b44989690e5da066b81224c9ae5f84cc31e21cae8c34eca743cd31270b704ad3b214a712e2fc2145b89717e979a68584f8931120a8a668c84ca26484d717e062932112999ae27c5988d96316a5f8af0d715e4cc194d124d1f08f17e24d0b13d04497e4f49d92e11b25c438a8a768784785a97ea384c49f49c49d332ec4642044505706111f4f4810f60b2398918931191ec5f2144bc5750f03f16630c4c8872328f88792f13224448c811dc35c9319446c264770812142368fa420ee8689095e2a28c8da539e616e26421c4cc8796e25c30c5593335c58c99a8e4983687b0850da24c2147b0f321d471232229e91b06d07b13242a662922568f887a5a46c4f511194a706183b95621c852662a44cca50da2244c98a7782144895e156264bf0af0af21c5b87313e077264bf4bc0aa10a5b8891226884096a2645f84c8b52bd1f13111925e24e5651f3cc488ac93e2a626a7992f44c44c4ccaf2924b49391f51c29d113bce3)
(br 95
(k 8 12 0x1260d12a2799121123483cca538c3cc718932bc0c238cb51a24c838c8d22c47c2644387b0858c24996a2a22d4e305522e29d3d0872249111309b42c236539c62d442c838b522e4889399e41c939162228b8b5117235030ab0ab2428b9ae1ae52843c1851f54427c6d11aa883b87727d1f154d1098a3e13e9788694e3383b8a746c47c978912d458d1709094e244af3ccbb04b53d292444a708594ea884f4a709ea164c92625e1e64c54913540c2452d1311512650f222678184910912ba4449894e14e4b8538a893245d0b51c2644886789951c2652b38c4449684d49e91a57846936224498b50b511145ca52ecd3)
(br 67
(k 9 16 0x2cca70a73cc818778812cc85859a3627e4b48da066796a19e5b88b9ae10b29c51cf316a06ba165490333c8b0990cf24c8598610b35c6785984199e5a92e16a4b46191127a488244cf14e29e8d86138c23623e798469666785a87994e778778458f353c678a73145e422c4892b23629c41a9e097214d138caf15f12d24208933d1923e4849a9868388f8cf4f441caf40c0af41c2cc8b0af2868f99e46d0f09f4ac46c4888f13e22c5788d8c341d130cf08622c8d90742c24258c45a2e12122d4f18611613d42d2d29cd712123e4bca188b8ab08b43d3d15923e2c69e845a4246c9784295e8c9e61a210234455a0e30c46ca70a74bce32ec4ec97842c994f42848da2610742c8d814e9ea7640d0f4ac2845156145c08b1769ea1e38c46ca59632b28390b14f4ac42d174b42249e830cc694f204448b5544628b08a7833d8f1de294a3a76a88c219e2ec7146419e6189e8c545c21e27a9d9171cca705d89a5aa2214a12414e24c40ca5204610d21c43146d16a2bc294a78b52841248d484d3)
(k 9 16 0x6b8f316e2441cc4f48b9222d411a8791b2cc47d0333c11b266339521cce30931561de5992e1e633c4990711f40c47c95842a324448d9c6578798a89331a242c8ba3e12e45cd70d743c2a26789741c23e6792d22245d0309b12e8d84f8af38cbb0ef21e2666788395e2dc2d54f09d90225a195510734443688d14227619e878409e6428429125388788c90f276a89322228b9a6578e313e25c2bcf31ae08d2bc4185790a6787990b15e4584f8af1de33c42c8d9e6538578579ae33d1706d0f319e22c8b90212e35c650a71ae5284eccf1c629c8d2ec26c628a50c21c4c3061a560974aca722e11720d472aa14e11629c8d117294bb0538933bc9b9173ccd30550578a624e25ca7234184a50da02c92638d3312311a2cc7189329c851270939c642c2351f29c215070d310a8b8798a792e5282bc8535c2349e99e5d85d8a70a73cc8b824c8535c29c6b90613f25c612a4410a51632045088508203d0e430885082a896a90838c43c7196a0cf2d51b19c19c8d8b51cc38c5aa0604ac9f3145b8932a48b05988947d6319e4f85721e46c27c8f0a535cbb11707713e2644184192226ccf1de22e22c4c9ae0e623455c77048a3e419c627a4c4908349426295e0bb33c9b91716e43c43c33c91176579a608392626c19ca9111244cf0931561865d9ae19e26c5d9a61a65b8498499521768b845d3d23445ca1122126244d11652d44c95e2082dc7312627e87839a2e09313e0ce5599e3bc30c8f2d443d1b0a91c645833d3323e15624d031de19e798214419262844f89113d234e30a10850cf1c5212626295e0d119e8f91721e41c45c459ae23c2ac6b89313622c47b0e1074cc6b8a3a2e344af08b18641d1b2ec43c5785597642c5b82ec9b33cd313d13)))))
(br 107
(br 139
(k 9 16 0x8f8a705992a44c27e438950772fc8b0954cc1e549142a592f13d4fc4f51f17e39828452d3b30d0f0a589517e4589da7e28293859a66968538508a722c529274841e4528c504194a2cc3989b116116b597e8193a11314e19224e539e69e9030bf14e40c5b8cb47c29c5b8909969981ecf312a206254529164ac40c909961969984a9562064e420652a4229c9990608b2ac6589f0a11ec41a2662888871122264cf2bc1168988713d2dc598658e6409661cccb4cc4d8834f479865a8e5382bca747c2dc55825aa294e5989999685840843c459965b832d132bc32c5988f1028189b08b15e5599e2264ac22c4f50f32c8191227a4848591309b3cc0d28189b14a14a5789f32c2545795621c4ac50ca0a4e27a8c840a8a27a51d392424598a5488185589e93615e3d88b31459852c4385589f44c2949da426299618a32c558ea1660f23d89b0a52ac9d08730c4842769e91f30ca709d0af893a1e9e94517eb092f043a3eb8850a9214221c5292f17e968c086294a2752142cc70a38c225452a264bc2953d0621162a8a792a21ca4a7a4bd2d0a52bc910af2144f48d12131427a4893a07894e4a8b192d1164d8a084b1e223e5b93a0ba488c09412722063228f8a3a32b188b25a5291210315e47d9f13b4bc47d130b1aba9082e8b76240cf40c1dd1316c2dc8984e90e41a8e54858c8323e106295211494bc47c2749586622297abe10e2750f204bb)
(br 97
(k 9 19 0x22c3992a1d4428810951e426625a50a1e51c52c87a2621e8192607307b2fc889221de12e8183ca1e12a5f825d031dc9347c1211e4a50932060f28f9321921044c90a03aa0627a5348891f43c4f513154a10674c4c504ad3543c4f53b28e048a1e9593b23e998f313107524442a4e538285130bf2829391f1070a54f440c694849392b0615c4b48912a25e53d43c28c9391f12743c4ba6210f25ca590346413b1222da4e2764b8879271de5084b84ba1e8f82a88f9228185085283c88f2fc27a8791f28d0310b24e1583a88b0f242862c889984ba0e4c42fd2b1de047a7aab90717e8588194b146898818898a314e6785f91e1032fd0b1de9384b481a7a5849882fd3149c22c5fa5627621ca69314650f5ec1354acb08959614f50f10f1354cd1304588126ab092d29264448889a829383695127a204a4a3e10e10e408a308b2fc3ca32b2845913095a3e49c90a060e221c294794649f09aa0623e8593125a26229a0b35344cd534f52b12b2629a8958db08b4f45fa5a878648810f228d1910b30241c81a423993a0c529424e87820d3d1310b314223d3d0cd1310f21c1c4bf2743140a6a66879472853114a264a309e89ea264e92223224e4c90f33c25687921222539e21032260ee41c4da5a22c950c521e4284a8e212723e4888791f2549084a88344c25417c811c420444c959226d93a04e91320d0f04a90f1464853b2040ee9e8a8a761c490a3e5297603ca3e43cb31360154a128c4fa3e2765292614328c908db2165388791f2ec2ec49c2cc47a2626249d0f4f420c20d1310e27d1f0db41c4f45388f13641d0b274c7)
(br 69
(k 9 17 0x14b0a8a0e9d8a8a161768889b9e63bc29e6d8244bb14f4f453cdb4ec85a1e22217e4f50728e42d0309da1e21a7b94714f3cc819071034441028794f17e15753cf742c1ee54c930bf15f4b50b0bf4e443c2fcbb0f728d0d0f75d42fc5da2217e44442d034f56b0838bf16651c51a1a0af314489e61ee5d8ef206a0a56053d3717e819073145d8968a333c17633d030a5444799411de28e83a7a8c8a083245793908732c5d9ee21e093504bf13e4ea561411414f49c89e9e21565091914144443d454ac574465414dcc5216898ca89d15d13a6485594220e42c3dd952ba3482d0659ee02c9791955d20e29e8198a1022bc8989d8f7256a797629e11e3dc2854f4f495a162162169d9191e64dc7b94e52a420b9a7a10342c4f44f4695356b0f729d610ae8d29092d1614644b511085a9233c524bb2444f4678f702453d65467947155411524e56129a1c433c7b84c8a94f541141324504818a0a3220678a8e1614eca69491035048109513a85829c55a1614d4e485a26508154a14441565d8cf29242c2ed112456d0b30892847b8c227462857d0b0ab4ed3d584a4862a321764089e9e21e22848794e244464898f75054511306da760d25588c9e662854a1629e1b6a093a0c62327994e0c544c8598e2cc2165596e15e4eca786da1e5d94a9382042dd131e64e8658bb1e61768992210f17e48848a267b812a3b8931022acbb18e2cc5ba160f70910b343cbb1269e979040976a882c8f31224e94a17e16e29c8113b2944a85d8b715628c85314049a7a13e3283488151cc51472ba5da2622687887913089902629ee05d95e89a4e0ee4f521043c934f4538bb19e8c8ae90f0cf4b4a7a165486388794e14e8589d05353d44c44d2b10b48429449a1e628b328531)
(br 83
(k 7 12 0x24e204a8840a6215629232c4195e1025d9220a312f2bc939e61b62762bc4e9e6998324f312e31c658bb51d1909999e176978998b333c3187b32c438519760632ecf70bb4bd3b43c43c958958cb4ec5d8db44425a4c52712d1cc09519d3d25e879210398312443389695248412f23eaf88319c439025d8878870ab10e958b31b64e84f52d2424bc4e98e12f24e2be9098a2441b44e8418732a440893922648a1897a5620cbb15f25e43cc73dd0b)
(br 76
(k 8 14 0x1e4504504b309998ac08f1102548a10a9126274a511902823b903184a514262850a2651836c528504a51b67b86d94514a4b84b8a324c4649d314ab020b0244ca083aada57811f20c432751f26a36c628cf216338a084e89b126579ee15e3682bd511e427c318b313d36c3d838a164b878889a8212b0f630879294a32fc20e14613e55a2640c20cdb2fc859220a69352ad130528815049d028ea08559428990d4bc8792709d9422051f314142879133dc2925088faf227a4357142cc7)
(k 9 16 0x1b6838b7a560a918eb2a263cc2ac7989391907710a89a7a4e84e8a31e6a883ccc556c27479a8e12f44c930bf40c2f659455c2ba9ea5e102a396558c28e98b0e898b19072a29589da5a0bf4ac29454a4281815636c97a2611e9d92d4f4226afa8e9397611124e4ec9f893aca898b30a3a26658ef1131667985d893a2613a8c8b340ccf0bb052a428381632fca30bf25e55a1a95828cc909f9566584c4a931c1564e8a32fc4849d8cf2565da262764b5273dc26c499521421b64e95e648af4f48c911156628274db08d2bcb70c912e19213e50842a2236caf1211465441e52d2225b8aa1022bc2c2448aa2341022a93a5d8224c911a1924e881902a0828c9d2cc104214484752844e84e8b71764482dc449462ec810890da2346295215e19e24c464c52a45d86d93a1ee328d2c084bc24c879b6102284792a44b4bb1ee0c50cf24c5d9520e64fa260a11023c8ab1ee2ec4ac9383990244ca09b64ea8a15e10f2cc5d8f71b64e84288131436c658ab0ab42c28c578f724c1560e25790a204cf08d126598b71212265d82bc3392623c2cc8d0bb20c6d85096e2aa684ca9029e836d131ee4e95298828c6d9762844f85d95e15e0da0ea579ee10227c9d0932a4c924423c28ccb08f871324970654c09924c4f706d09f8db4ec47cf332c932a43241ee38847992548a32941b420ca927424ccf0830a329405b36ca525c15228c8f10621425c9d2acc50cf13a12a274a310b25cb304996613a2244994613a11e879b632c27467a161462264e92723e152859565b84486d90b19c908a293102dc95204204db4f42624088f0d29093a2a42744a88f2442424e8b31732a42a4b71732ac1c4a510b4c52d0db1131732ad2f0ab22649ccf09e47c4bd0758cbb18533))))))
(br 97
(br 152
(k 9 16 0x5f85fa1e29443cbb0a542c678214af13a6282fc19d3d29c2ec6116a14d0fc9308f8ef5ac5a9c61de47c28c9e8bf43d5104109f194478779363a85f99e0a743c0e66794619e3a805b43c7510a5395e19e49c8783a94e34d0b10f23e44c42c8799e1b6958939365d92a23e05933c4fa263bc23c6792a11e7189b016c73254a708f0712bc539b61e648c8d91308b42c3cd1f10b06744c3c50f51c26c27c8891623d272fc9d2445443a93e8596613c4d85a9221e618c2794a33d13069a26274c50a70a518e8989d4f421e0ea4f96a2dc538ba0cb1de5a85393a518216538c60a718c9d0ef13a23287a760c72d47518a6d842d1f0f32ec3cc28d1b43c7785b8570be29c4b93a18a10a8789316e6985d82385724e5189716646c2363493a6792a4081ec20c254730e43b8652442541e6a897638c498da07728c55828c9319442c544bb09333c951843bc878cf0a310f33c95204268898af11b15e4a89f90f24e6d8c71d429c12e22c61254850af03194e26c5d045a1e2ec4289715e4a843c311d53d10f0853cc13f20ccf44c14e2bc953bc26c4aa960c21442bc4a8b344c91a7a09f08129c9513623ca311107543c8991b23e0b67990b2fc12e87859aae51c4f4bf0bf29c2bd2736c9d34423671823ce344c1474fcc742c2bc4f89d3cc46c13a11e7195e898b50a728c23c3989116a25d0b18e8f8888939c628e18a88a464841e64e84ec7993aa384e8c21c63a8930c19c662a2614644c44ce347cef10b095a1631c7512b03a9662ae898f34f423d0b0ef28c9d09309d3cd1f0710e615e3a8518ce2049e98a06728c28cef0951466982553d3cca743ca1)
(br 172
(br 72
(k 8 16 0x15e2ec5f8f3099a0e10710359c4707517647a7a8789999e21e4ccef4b444c8793d4d433c878ef44427a878a185a87195e7789990f1464fca74ec07e878750eeaf838c752165f8ca8a385fa823a95313b0ea9ea0e20e55a462164f46755b19d44c27457cbf19e818e32829e83aa260e341d9d2220ea25a4e93964411e26c9d2ca4f4779115256710f222a1842c534e31d50d49c17633c41c20cbb09540c9d4d4b687517927238d551795345ccf32be33d3531a654ba94d2daa88afa924f8bb15e24e11e8197e13f42ca70e220c2ec65067a163b833d0319149d730cf0a515624c21c4797681a0e17671a5a15e25415e4a97629c5f83a946868a889d4442bc53851a061ec4e8544af4ec2ce40c9394685833caf10324e21c4193a29cab0af2161a22550325c41c6783d95e0ca12c8f10629cbb4f51f)
(k 9 21 0xf323e0e23c88114e23e5b89088133c0ea21c5b86994e40871156484578a39e21e50711909305f91e5f92d23e36c83102388851130213440cc811b40b2408ea04b90a4088a14e1022c9920ea1c8204871b62fc4905910607227c2f857906072599a21061234f48f91943c4649f4444d8d30591c4790642668982ccdb0db2dc810db4844384099228c2421d44f52d1c44845922247cbf08f91e21422c47cbf1c41c80fc710ea6d87b0b323e408a308f21cd11541b63883897e2c23c85da22136408908f117e444a71a49d1510bb11f17615e628e34ec2fc9d09d57c5585d9e63884ec6289d04fa7649cbb0b343cdb23e0c63145da263cc519020bf0832cc4d91f2740e24e8ae1de2cc930812426282cc9d286314f31e4a5151165038c6783a3a8bb4640a55120428c3a83a8f23284d0811244cc6787513623e858e310420c444792740ee8f943102434691230999028c9270a347c20521164b506789e95e1d420c2bc752a290833caf444790c534c18a19e8795e1d4710a70a72140eaa888528c2166992e19e25c628f24080f53d0ea10710c2482d8850ee33cd3204349760630b21d41d4388590e610a319020c9212220470733cc812461c46927495))
(br 137
(k 9 17 0x1c48889594d27a5089090227aa08509922f210f2cd3d17113d284798c94849d095a42166a096a17112a28448c99049d832744aac25e53d2ba1614f55521a17b23cbc95513608e4a84e8579c647c9e9422764f523484691750cf44456c8f92326655d792e20cf50565050a6aae84cd79282a685d9910af2ca8f849d9138c67a7209391e5d8bf0a093a176bc9552bc2ec508ea1112e24ea3e1272fd0b14720e49c4e9c6157106578a124c57428d4b2724cc4e52733d3d2440e3184a118a29a284850508a396a324a6a424e48c8ea1335d4c88324611029a8a112112134c3d9575845849aa9a4e84e48c9322764d49c933216508bb0af1324a85085090e62847cc732441050a6a48c4453313543450c999922fc2c9352744a83bcb509d2bca14842d44c8c54e4325191a427433c21c21cbf0cf1dc4cd075e5350d34e447c5050d1d4916042445d843d7917940c0bf164649a20b240a32284b882fcc9142b093a2c29c840c9d0c09025d98a17611e2dc9d15616e5089909d93a40cb34f5450a6a321762469da8215e206a29411429387190b28251462a560389a232448881127255414448f82ed232ae40c2bc639422061844e92a28215e8f93214226459a5617623ea389f95e55c8388fa2e4ac2bca124455c5a57316940cb28bb048c9d2cca18cf176b080c4b29692754108f2448fa4e9e8a68cf306246ad9650c52463a8578951322445aa8e12b2bc2bcb291149c5353f38c1c6919260d12545a9760c50ea5785796a28c534444638915c4791768fa72b68879470af2642c29085987908f1c41e4bf07926c2bc834f44f4b8a8a0b34f441a6a4e820c499034f4ae93947c41c5b8bf42c254419761de27a8f8b720e49c2bc8b0af274204bb38c27c27c9d17e1e45b84f97628c2423c8f1045a7a5084f8c9504af314a5)
(br 177
(br 82
(k 7 13 0xef0ef18e4ca3e0b247c2fcb307110612620cbf4f43bc9b2742fc20e4e51f31c858b718441c26c9d16e47c85a661221074f4850830732040e69e88117e48821e50a7a4348534d2b17e4e48f8889272729e83b92a484265512bc2144093a53825436c8129c2551f10626cbb08b23623e41c5f9272bc15e4a976718958ef1cc839a62fc24c790bf28c5b8778ee0ce2dc8b07111f1e64091716e5d83c8285032229e91928213b1e5212bcc5)
(br 162
(k 6 13 0xcf42c9d05f9030a748c1ccb34f4839434b49d43c0a743d3d31c1424e8c745c274958bf46c4f4998e318a3c51909d17e21625683917232538cf0a70a74f45f98a6986788393e45cbb)
(br 182
(k 9 16 0x28429c5390f184a128c1d42723a9426386d0b31423c828c50941264c50a12bc2845781ccaf1061dc598f203b94e2fc678538e63087928c951760610755049914626c24ca12d411616641887073324324c507910e8f93a1c61d41d47907512d1843893a1c65a9421b60611dd0d07748c1dcc50711468f848cb314e36caf079284990b417e9e824c750c214636c9d216236274e328436c508e31766885d90b32428c1d4af1e42745190211f0b3a3e8caa24344aca110d5346047190b1761e4789515242cd410754e4b51540be27a4d87117e4e8af0a71a643c63838d3d1b61e44a8718ea29c38c9d2bca10a715e274c084e9e24c82553d2ec1b6638af19e23e438bf2d469088a5620ea38246538b249c49ca14f441c9e9762224ac8d9c61391c629d671672464a9912ea52c52ca8a220e3146969030592d440c9d2fc2fc3bd0f20e17e818819769ea3e10738c13c4ac8d9c63a90b0a315e8f81d4a70ee41c930a393e45c8f97614647c7785f96a2ec610a711f3bc8784a8bf41d5143410e0eea388794e21e8890747c9c82c91f49c41c5fa2e0e34b48393b28250d1b33c91)
(k 9 17 0x24257879081a4242c444e3126508bb0a126c0c53bc85942518508a320405f28c339422cc4d883049a7a5f82985f0ab07356c830612fc4d90e4e81e4266b09425e5212a2040966a8a5a166a096a0878c72851f0a74453d33a435710a104e8bb1853d5e4ae850aaa142b4843c43c8390348d3d2862d44f450a2243561161232a688f8b52f215f41c31d3d15e38c7785a93d47ca14846909eae24d41c5112722aaa4883911312286b889ea7252459091a1e21e7791b0a1a5a83af226620e1e69e94e22e43d0b10738ca114b2ca32252cba9675c45454d33a2a2aa85d579083274a8a922aa8885f8a34e428ebc8aab069a87985399e40c838ef04d4872063993a1465f871865a062461dd0708726a4a95e9ea3e1de1c634c8f97e29c29c29cdb0bf1067195e16a38c7791f52c29c578a89c64a83a85f90f1de1de51d5129ca3057ace24e6d9768692214e26c464c516a1366494b13248447c578ef21e52c42c8f8e327243895284264bf0578610af2fc504599b61de5193211f5442aac6857aa250cd1254628c910718a1a620e578b74cc858518b51212bc62a3e23e3bce3284410718c5146508598a11355e42cd1918a3084086294218a9090a0a1a4223e38d2d09f4cca12324e4a08d10a310b31cc91d44644846da0e47c5186897e4e8aa05797e20c2ec579c63bc8704b42bcbf1d51f1dc50c47d3511b52447d112725388fa2e20638c77877a1e1de8baaa1de2a247ca721e868a397511759c6d92310d50447d3b0a74cd0724581))))
(br 147
(k 9 22 0x96864aea5f4ae841c67a7a38d410a14d45353919d44429a9ca1a14611621c9d021c9d4f50f09d27c204f31761766489188529a5a48c85352b1614f52113d102a098a29a19e38d6109d504b50baa9220652457d1f15d2853d2221c69c8a4a1a488aa1191230a73244087114e4e8879232844aa7a4642fcb5584314509531615948f890a861235855d684465692224342ceb4a5aca8bea924e4690a718e2c25d8790c528446c9505da924886253d18946417e8c92b504d0848d3d07917e649195842ca68a92292488478ef16143ca1275450af27a13613627c7111e4e823c9d4cc2748892142c59457857a7a0f64e94e136244388952ec1a4484790af0f250827c9713d242578bb1c44f445d21204c529441c122968a3a72524a70991021e45a89133c15eb283096a4e414230b1a7182726d96a48c204cf0af2c20e3434a1282a3828c911b65d8a6a163a8858e30919c642c51d5b20e5048f1414ac42cb30a4a5a508679470bf38d432746445251147c2722c2a6942061285111393c43bc83a82514c50b493a1223c8990a7204244a50274ef20eb49921222544e9891e25a43c54912b5056708cad643c918811922825296604e9920a71a4815847898a0c1ac23c4ca9912829da8620642c13a59a1e21e538e32842851f4f56d)
(br 162
(k 8 13 0x50c46c91a0e20e20e87af2236a487788b8ef10b43c5da5609d254274554a72fc19d274a492a5d85b4bb2aa2bea48a6af26da0e968818b2a1e9c82568594b0bb1514ac67aa625654d332a2c49332ca166b08ca9895c53b1964e50f069a0e40c9f8838a743c34cbf16e1035845593931c5da46959032462568593926625648c9c8912665389992e12210a40c9d0a728429d0b050b42256b898a6984099e29212ab08819a25da2e9e818a6993231c2648117632431c4ccf11765281a640839a365d88b11b08134c850f24a840c77992264348810e217e2c8604592541647927519)
(k 9 19 0xc24982d4931d41612d4931e45855110a0a12cc5d85a93e4f4811921a62ec578a108c95e3c98a25a4ac43cdb2425849d11f28c142b48b8a32534b083c8f14f41927792b23e908d223e5445d52b0ef6743bc4e51f6442a28f8ef21e28c246779b6868b39510bb36d0714323e25a8393a15e2aeba865088a2e40c47c95a1eb88919112ae33c778b891f3122aa50d9143d511231dea0a7a2a22a28f93d22ea492221a0a323e508d11b63a85a83a8a1634810655444282ec8115e28c5098a1b6484518a12740cf2ec9516a264484a110f23e1767189a92d41c870ab52c27462887a6638cdb1a41e68f84e9de1767188d96721e839221320a7265650539b623e7194b146484a106d93228c5080ee5190746c610ef34c950cf10d3bc1d50707547c9106889543436d4310f2cc254a5a3ea882851f20e464464993144160425c6389e8ef29c28d1f1c60ba6286293d07528c47c9311f38c5508f92638c790a723e25a8792d4448391b23e23e27aa89033241a49321c38840d3d12e2cca58a31e49d0ef20e246818878a128e4fc869074ac8d91936c0ea5192306394e6d82bc6d8ea28c791411b6628478a894e3681a53d06936c5193a4c820c5510f28431cb30db29c8108114714747c71a960cb204509461769185d9b65a850c4c8539a62bc410af176444490491c44e88b90323e6049c87791f104a103094e6048104995e20c3b8970751a44f89d07528c7925452c8b852d173bc4444fd1f22e46c8195e2a255c9f91f23611b5452d41c36ca58b884784aa3ea88a14f50f11f11f43c47d1723667922b68544af22e23e3bd4b06292ab38274ef25647d2120e13a4ac878c51c609f2ec62a0e6d86591f18e51834cef12331c8590310345c48c315171e640caf04998e2742749711f2ae5784baa212a544a743c5445448f23e284c49190bb585074f4a5)))))))
(br 137
(br 87
(br 104
(k 8 18 0x1e53923250450820ce313124c2442699ebc85048c842a6249c31a5aa727184a8852621565a8a09226782842daa3a1a535392c22c648ca6a62272ac9ee3a84c84296a2441c69c8ea1061d5331350912d4cf13947c2644349127249aca13924410d5b4a6886a82488ea1229a84a8754c41364890a122389760754c42063dc6d8f621ccf33c7b22e19c3189b10621c5d12a11f564b29791d41961ed1f1061069890a48824c911e45983a8cb0b738ca111f1664ca7a27a2225844448cada1b6c08aa53410e20c5909547c47c79166ac8ac8792824ac3da6a1b62ec1761642a97147d3d1275049103a9221564185d8f60ea4989e9e21221dd270498cf1649e87b092144854c49d)
(k 9 17 0x3a9652f2a38122a08db49d3d052a421e69c85588720ead88382ad6b3bc55cf34f42a5310ef0ef1c483a8262a9e4298a2344a8508f214253ca50508d25484854f1c4488176389520ea48a8215212293a627b84689508d2441b6488ea27a5281c4871e62acc514d0c62ac43942718438314a92545f8790ef2cc489260a399e208f713a13a1ee504679474f4275351c413a9e9e20753dca10679551d4a693515508f5e48fa7a4893230256427c988b71b65089892a11a444154274db2844a8d226210a648e22422421de3894756419e62b0223c604a108d04d9ee6792726e55433d3d4c4a90590b720c5647121a4d49c919071584888a11e433c9914a0979272ec838930cb3dc5310324e4c49d19e48a6634223e8884d13a1391ee3a83a88324c2069a93a12707724eb695529a3aa624881d52123e2446912106d9211d49a94d0753cc5b83b93e7187987b1b62dc44487274a11592420b24899e0c08ea244e31ee33c4e9325a88f96123227a909410ab88fa724bc939e62428189c9a65d84d8d32822ed330911324345999e0a55044cd3d13d49c2845b4754e42a43a8a10692749e89e94a9084f5392ca5541d49ea822741d50d244f70a51410e24e4c90a51e42e2388f12425489c822d395b4a108c9922858131517))
(br 82
(k 9 18 0x27a7b84e98e059274d306595231cc503ba5e2e24449ca3e2745f97618a13a5f86298e13b314890c724c32cbf1564ec3b8b741c639761762fc839c618a7785d8bf16e2ca558648bb24c594ce9960ee2ec4790a7b818cb71661964985b9461925585597699823ca90d32fc3dc6298e2be1963196e2665989784a96e1dc638bf2ec79a9e08731c34cbf0f323c11219cd32dc3cc6396620e10e638b70ee3dc4e51f2ed1718423e5987794611e5582720ee559423384f571272878810933c43149ca82638338a0869a5e47c9cae228c7897e1ee146718bc93a2720f62ca3e4893211e1a63246386d8c951c9d10714f31c4f97607710d53c1dd0f13e5d88f18e1065b8930950bb1dc4485b91e658649427b8e306d8479ee9d9210a7a722622850f11e2ecc708798e21cef0f1142485071212dc164444651272249f3148b0931421ee2dc13e444a1282464935942a4489760285612829a88f0ab0ab24531179484f708f4cc4d51f11f4e44c4799c60911dc59976308508810b22444cc8f8871429c84d491564594bc88f10aa085093b2ae47d0d0b2a824cc47a32448122988ee24c2450313558434848a2246416521274b5)
(br 57
(k 9 17 0x15608f4bcb70ab1032745197e4fc314ef18e1261e64089c9525944899e0ee1524989d844926558498ab16e23ccb09328cf708f10f2cc5584489d12b284498a30c92ac142549065b85592213a1666785b8db46cbb0cb1111965b82ac5b867996549ee1b658c8d97629a6618a2ac518cf0db02ba9c942505232ac2ac879262046053531c4893217610b2dc71a7e1561965b85d8b743cb58bf3dc2a45d8bf1568385b85b98a16541cbb09097632c5f9ee42d5f0c713a3bc31c4eaca56c8582a4b71de27c264c717e7b85f9c60692822fc504ab13e7b8c712141cbb55c08741cbb10e5d88f136314699ee0c543c778499ee26cb70b731c5f87193e28431cb353c8b06795608f9ee4f93a0b99ee43d6f09147c47d5f10e59ca30ef196508274cf2cc3cc47c9f10f33c1e63b85f9262366788f90e09528aaf93e13e53c9b3dc4d50718e5d8284f70613bc8589319e14242cc71161ee5d96e68827d1f0cf4bc5f8ef0959c642c678ab9762224f85485913a27c5da3e5b85b85b99e0cf2dd1f2ae8782dd1f0cf142978678a11362ccef0b399e8786791e14233c47d1127c47cbf0cf23e55c3bca1216438ce2de19ead8e30979c643cb708d96e2ae5da3e0d333d0b1dc0994e4cf2162ecc70678a6a669082aa821762753512f5b413abc9228396a10708b3ccbb0ef1a64e82aa1612212a8899e27a27a4885da72484f704ec2fd3f26647c67a42435950b89762842eca916e484b4a7a4649c8d219217621aa69554cc3dd2312150433d1116519e8c87b8d317633c999654e58104e8c94f42ec8909c98e2465d9ee42c1769c89d47c678678c717688ada2662726783bc9d19e34431ca14f42ac284b7176274f751517)
(br 77
(k 8 15 0x24645c2d46988b26627d210f7434a285b8629ee31d311c64e4ef13e24c638bf0c71420ee284b504e9265b9ee15267819e989232364acf72ec28424c9911662ae61a633c3dc679520852ac204f719e63828c6d8e319e4283393a5b88b89106922c11cd12ec5f823c852d410748cc70d12ec46cb524d6502ed3d1125f85a89e88d2ec5185d8ee7b85a85d8ab314c70bb1922625a96e15222c5a85a97e2dc8f0bb169266628e327c2ec28cd133ccb031c6993a9e8658c742c5d85b9c60bb344cf0b319e2ed1708b916284c54444f418a8886293e8b9270871762fc2fd170bb4bc32c718bf1764fa0e04ea7a27cbb2b6156264c531d03)
(br 72
(k 9 18 0x19e0772243dc831842047b8204f745c8784199e4385308722c20e9983ba2e4f81dc9d23624c33c8711f27a4c44ed0f27a58c4d5391ec4988728c24c5199e7b8839560852247b84e8e21ee49848cf713143c36cafac63b88b27cd10679331411849893a22e4c4a791f3dc27c8389d9ee4591e5d88388b95633c478611160f723c4f84e46133ca909f28421c4cc9f0d133c459466587b8479762ac8b9071de2222225088893a4f8bc83b91134ca08f31de36c6593921c1969c84bd113224785587513a9888f87709d4c5350ab224cf2d413522245c55c45d0305924c29a825d93a0af93e13a51c8388724c3dc4e93d55c58ccb2ec24d033441dc1e49f0ba1a42748709f0bb4c44448b1d41d47b2d421c176688cb2224f88b25409a8591b630af24e4b51792749e93220646c4d48da3e0d14f49d09d17649d3109ea3e7b95611f19e57cd1093264a086796526260422d112ba2728f8cb047d813cc778f719668a8e2822ca798cf0ab40cae88f9329b8558cf0d147d2728cbf)
(k 9 15 0x5542d561075575210b54644c8ae844ac25c4bca7a0c513ac89791211212d5612321ee13e88a8213a2cc518d10b32853d15429e3451f05a8c23245546344ec9d584bc8d29094109d26e888349421428f8812d428423e5096aae8990b550468a6a05aa3e505350c9135285211171a29c8458c922eb08aa16a2ea14651d655051960459449854a3e38ca10a131416ac3917595390c529a6d818a8ba721766889d32440cb2833d03302315470c916a65a8220431425440a82888548b5282aa8348ab08b976314a914614f27451a220c72aca10a12cd3d5b42a423e4847513a1a4b50b53c4448598e22761921c54750428c2249d12a3145b8a91664088f84f9762dc51849cbb1123bc5593a0f2106a191f2d42864e91f16e408409666883883a9a216a4488d152aeab229e6041428b845ac29c8990b2ac26744e9550a3a06bca8204993a5d9a216e12663885116282718679a624e2568b88b1a22369d9761a216e408819924ea321762ac45ca108b2cc4c8508ef0c745ca94f545))))))
(br 87
(br 167
(br 152
(k 7 16 0xf709d2dc6287b8ac8beae2bc8b8a7a5485d89524454413649849d1b38c7519e1b63dc9d2d419e1eca91142a27992b43c8d92324e17e6d97624c3dccf0a938c3cca10ef13d3cc5f8e31ee629160ea46c1d4f313d09d36c8d0a50bb1d4630b524c27a6d84f459a1e7987b8f34bc584aa93d48ca10f31261ec4e83cc7b314a90549e66794e27a2fc4e89521e26625e7188daa24f40f64ea1e6d8cf09da1e126284a8a3623624c9d11b49c24d1f3dcd1)
(br 182
(k 8 16 0xf74ac4ac659031c633d1f3dc9b87ba0e4ac939031c633c4ac5a89947d2d07b8cf0bf1ee799034e4b2a2e0a1604b28f12a28d833c5d8f745c8da822f21413cc9d2a21d42ec930a912a23e97881ace6783a8590d23245494e8c8488208a50b5345510a51a2b28a91320cf54471036cf71c6688c912a1c42ec48c4b0ee176a98698e325c34495a7249c911d41c616a6d89194e3a91f28425e50854a8262a1a1de19e47c9b9c609138cbf0d122e978458bb0a8a36539b68884ec97a5a09d40c5d8e348c7b8f324e192265071512c624c1b6344bb15f3dc798934b44c8698f329c2ed270a73150f08b04cace4e8cf0f129c3cc3cca719e59a320b9932798bb1514ec7190347c33c6288b17332c4d88196616940cbb10f166a9877a4634c2e2489e616625a5d8f719e3154145d3d)
(br 82
(k 7 13 0xdb0f30b34cc3ccf724c41c8d85aa1a4e48893d38c38c1dc598ae4585089ea426284885f8910ee0b2479320f2484789064e8548912ec34c4444bc95ae2464b089ea421a6a098a1e67b82752d2324e490847c599529e88691f244bb45c0ce0bb164832444f4730f64892d0826452d0914f4592324449090a3c42483d83d90a4c82845d121124c909e8915c4b092d1e2464889211a4a7)
(k 9 20 0x11e47c2647112a11f2d422248cdb0934bc3ccbf12abc91714d63439041a3e678868c69914e41c55122214d4bc8f8718999b633d2d5e475093893a9223e679112a2968839034d49d0f32be45d392c64dc96a06504a893310349c5452315523e8389c8a3ae2878c4a2220623e998f312d43c29c7989948d79047c7532c71865a2250a7a04a9551d50d19e0cf5045e4a0aca96935029c7712a9693508d47c5e4778e3206888b399ea88aa86890d5453909a903544a093a10f54491891b1228e4bd7111750441c998f30cb1b654d0f25ebc848ce31de40c8ba229eb7a1072ec23cc9232164246c69752aa53431a5a89a1ee4857914d25a48c9a91f1e64e9420f32743a9e212d284a6919594284c508f93a8884e5550a14b49085087b896942324752422825483a91ac685a85047526450aca08d99e4c9212223c45092a08a152a098a0598cf1d49911a2d462aa22087186d8ea1424b49a933274a883dc9993a24cc905f539284c509d07538c6784b9ee544b503a9422748d1545fc468cf0f72aa5d41ee64a1a534888ea1031d48883aa366d85d91f21e4448d90e17e47c3455111f21c1d4f759414d4b4a08db1234347526a2828892a23623e5d93522e23e8893a48b0217e04a8a94b50f23238c38d072ec4989b9271e6152879ee15267848cf12222069098a22221a47c678869c64896a1220c558420e678db1c63dc0e24ba3e3bc3251948423464aa230223ea8922298a38b54453310d2221c63bd2310d22243d3b1521b678843491192464f3048d071b664a425384986d8932746789f10e1ec1b6a390f12a5549c8f212a13a6d8e31ee1d43c90a13e1d454c9d8db21c590bb10f36cc91030f23bc43cf710d38c40c2c93a5a84f52d0918934f5031de41c71883848ccb40c71a3e20697859c8fa069386d8e34349134559))))
(br 147
(k 9 18 0x2cca903499253ab22845a8192b0969654282bab4205a8cf244539331a2285754c411f0f2209752d419eba92aac82854d1224b48693910d5a4a484850706896a8c84e4d112a868538d116a8fab2c689197633c689411311a25044791648823cd123e3c8868b345c34451d4123e4c87b9921c629ca115907ba1a464989b61b638d470b333c51d1f2d56d1d440c564f31b61392d4548a50d1244888a12827184b5590a1524a0850a727baca21e21e3cca70a145c839030a71e68f843c4c9661327990733c2ec17691a2e3ccf705da32244508d12421a28f90738d3d023d2122212a988b31429988886d8ea9886929217633c5910e48898a6626254848932284a704a89b17e298b35041e6478b345c0db18c9112e1223b887141264284488f20f20f2508911ecb508f08707123c3c8595b42824792212238ca110f236284db0ab47c1e46d96613616447838c8f21c2ec9f08747c25cb311f2ad5911b0ee09f1d49111e215313449d13d020645a7a46517584a493904f517654aca424441e638c8b2844f5310a90a522c718459311c5410ef0388f62742a48f12a1594847914c50a6610e3243cca129cc5)
(br 152
(k 8 18 0x46cc51331333bc7b84cc9b8a68d8465332564bc4acf709726e778c527e4dc4a91627497a36a089e95947c05b91e3145988308d1264a84fa56998a6879520cf0753dc8b2441de6290f036cf71e626e7191f07b2dd3314ca10951712aa08b13a7ba821262666789d43ca911424c678690959ee0db38d1b0a31b687855a3e136498cf1d436c4893a5a83a838d2f1de3dcdb04f47b8c6918718db4ec1d43dc7193d36d2f2845e411a5d93a166314a13cc43ccf09109e9421a4f31b652858c7524c3cc36ccb1ec18e4984989d3cc3cc24d0f33c274db0f70cf1de9e8db1eca929c0f64e84bc24cdb2d443c5f91f1c63bc9d1d41645093d0919c646c5da5e42819e2ec510cf2dd0f1de4a85d867a36236718998e327a778718ef1568f92226610a17e5da4613e2dd2b083025d5136c504a8a463a8cf15113a2847b0a12dd1b06d89f544bc88514286827d592a64bc4983da462dd1f3dcd1)
(k 9 18 0x1e46486493a18a3027b94213a38850832ca10a731424d1f5ac33c818f745c2a4888a14cc284b51a41e447c7107b98a2cc2a54122c5384e84e8f21d42c8c93441d422c478f21031e49d2d55907b94238c389322820c551d1723e22e7b8931072ec0b3214a129c71832d1727a9985096a2a24c94a1511e42c89098a3243249d11a25a50868a7a2d24649088889ea42314869195846905909d3240eac68a493a5085091a25a142c6850aca31469132c083c8c509d17629d110c522c45cf116525641c998e3284544b51325280a142132a887109311a2145283a9421c4688aa0ea0b5485612725246909514e32a38ca113322eaa8539669e88384a834c872942cc9745c5398a1420a9214598c90a72844d0da2344a8509320f725a509211411424a8689923a85993314e284c50d10d12cc868c55458108508f90728e282aa8b34cc531512d42aa4a8498951e4649a2ac88228213d504789512645287b9422d62068898a2824649d036ce30a13dc7519e2747884caa25a84bc4e4953148f84c92f33c4349c9413dc50443d1112d40c509574f51708b90d25a4449e9421b425c5493a2222a4c9132544a701d47938c594cf0e35447b87b89191b38ca10da1b619e2ec7b8db04738d6707191e3c82a9420971e4b32741e46d8e20f227a208a12542ac33ca30e32cc498db264d15b438c2d42b8721ee1b60ee3d87110e6888f3dc97868a66a89172ec0d10f72d483544931912a21b4a703ba0e3224e50f10746c23d171392925082ed2b26e888564f32228f836c838389c60ee659a22542ed170478712ec8b1320e31dcb50979c62848392b1a253a1a3a847c750d11c6a894920e67845c9597626a8f89b8d140c5093a10f0ef4cd1f10748c8196711f44433cab88f19647d170f70e348c41d0f0e347c22e68996aa843ccb0a7444a14f491))))
(br 82
(br 147
(k 8 16 0x4f44e4c502ca7aa089940c538838bb42c28262883916206a38b316a08b206a08b316a5d88d94e0c62629689920685881a666d85d842a6247cbb14224447cc913a2ac36cb529c478628a71761dc4389f2ccf30db0bf18e9e8a30b31e651c5198a4cc2cc79a3e778868314770b51765388695623d3b053976176a084ea62968518a0aca5b85b84d96a22c798ab2843cd1f12314128c504632fcf71111411562dc538990a34ed2b08b1392ac9107717e17e8185f96a13b244a726618325e31a9e10e4585aa3e5d85d9193cce3)
(br 157
(k 9 17 0x41c25c53c9798e5d8e30c93bc089434bb10d32c6388d98a23c919213dc31c7b89d11238c43c8685050d38c478b308f34c5049720e27a7784f50f2726398a4c8c718a83883a7e23c6985da063cc18e6293e1310db5444c4a331459847ab613131c3155d4f43145d8872750f0c742c21e6993d16618a639de25a4dc8582ed2d43c315311071073145753111b4dd231411de53c21ccb4ac3bc85a427b9161ee1e68f8e320e08799647cc51c621a5590723c5d8b30973bc4fa6607343c4b89110a10e308830734c49088112e628913dc648408c927448c57ca7a861b6868628a190e27a4aa1e21e21ea18e34bc9089792116342c8789d23641d1f095ac205956457458c85aa298895ac24084090d0615848915f29e43c4350710747c4192213d23e40a427b97613e1e65d89e8bb43c43c8b13a59810f3dd235840c24e4f70892169785590a0ee6d94227a888a284f9b642c3dc4f89e51c36d2f2042eca39390db3252131ca704b87714e47cbb0f72ac838b0a1640c20c22c9f14310f20cbb10b2cc242444c53bcd30d32164e4838bb09d2cc8f87b91e6388388f9762ce2726294314353c4b50d23e7b8b0a1665a2e2364ac5d9331c6282275191412b210d24427443a82448a14b46443c447d8122535077232908878894e429c38c6d8f720447a62083a32b387ba8228243d430b0a1e9a8c891947c5048f272b28879070ee3bc4449880631dc41a6221c41244a712f2323bc890830959eeb18224f74dc85a1a0893dc2ecf309a9ee7185d93e3bd1f0cb1c6244146659122648f06d8e327c7789908729cb3544b5)
(k 9 18 0x1630bb0cb3dd0f13e0c514e5b84f8f67785088b0778c27b89d12d2ec5385d81025d8ee7b8408a13151b36c21e2ed3d27225e488b50bb22c0d343ca7087a9e7b8489de38c5f8c20bb13d17614e309a631d0f1b627a7783b8cb2c221e4b54f10b4f45f9eeaf83dc5917e4e84acf70bb46c27a97a1e2224eae231829c8317625a1de4593316a29d2b1411c41ee214a70a72fc2fcef244ab0309960f71424591f13e628b317e05d31447c22d0f1a607a4b88520447c9d09d2cc5f83b8cb13d08342cbf26e0b24e922539e620e1ee1ee31c5c4e31dc778bf0b324c315070cb16642a360bb41d0309720e3dc0e2206a093a1234f47b90b2447889e91925cbf087937232628f720e27a8598e4c848c96857d232ed071c63dc3bd2b0c725623d0b1071763bc15f4b54f1427b85d8f731d1b0631e612a41cbb1614f4598991512b65947b93d1761314f49d13142d4f12d25643a1e4586281665b92b36c71887996166778bb0ab10f2dcf70ab41c6113e9985d8f10f12fc41c5d883b021761429e88158441cf12729185fa62055a0e91a5e1022a2164545432445e4a10770bf26e2ac4e9222843cd2b4c44c57146c0c61965b92f60c4bc95ae251c4bc5449942c262584f720e10b18c99891a629e84b4634bd5f12d25e438988c50772625d8b305da5a659e68785d9590c7102a38799233c42053d1474c51929c5849583dd390d3176658659ee0f2698a3a723cd6558459432d335c432ab0aae12f27450a069e82ec2ce4e8b31423dc5da7ab899d4b4594b49613c44e4b0b0205fa0e5d8f72c231477a820a39966289d2662464cc969764f51945d45)))
(br 77
(k 9 18 0x4f456cae91e4e423d11111434524a693d156508ae93d0b5ab654c3dd41232484a6850a7a18e2fc4fa062a8648bf59595029c8c8b5595612d248438c6d8bf18e81848a5a4e4575491692c25745a939444690690db1c63cc7b90a4e49080f1214b38d159459a7a8583bd495cc5250d0f116a1b638c42d231e6464d10b52cca0a5a1c63bd110e30b531d035644e416623cd10d2122788a12720912d4408bb4342cd415245645da7a10e4e88921a689430d118e4087b942176d08639e219e16a83a821762163a87999e59a5a13a3bc7185098a8886d85d89ca7a6388b98a38d035b40a950d6113a3140e31ee5d92b3442ccf34f4232b09922ce2cc62a8209d344344c94b43cc3152b3c42065f8a09764889e8e3256244a1077a2e9ca8a1de0ea4083bd2d274628b515219e0bb5242d45ba5e48cf705d8955243dcc53cc26e3bc5f8a73cc24e79ad62dc3cc5f8aa9ee91877aa69681ee4899e48ccb0c7063a5e7b8c52851b0b512a0b512f1a27b8bf0b524c17e9b996488710952047505d9ee628a90ef1473dca14340ab29c719de1c667a2212a19e5381d46794e4e8599e60db2748b07b8cf02d92a1743288d1265f94e1764592209d2ec798911a425a458e219619e49d332a41b63a8bf0bf2743496a0832dc6394226e04897e5d8b5102284f725e49c4fc7b92f24e538244bf23c2ecb709d31c1d4a484a8bf27420d1133cd142d31)
(br 152
(k 9 15 0x21a958d10951ee8f86788f12e27c55842c9711619625647c9724c2044994e27c0c66595606143c9192b34cf711b153544a3a5614e8d9273dc9191f2167186993a21e0ee29c5589d1841de21a7b94e3a87189d27c27c4bc8594ea89b65a84f44ed1f1a624671813d0b13e48c869e65383188f029d3d2544f92f09f28cf312e09f2543b9a613a2d44f9b687821e68a3e4bc88847a4e46ccf1392a24b4544a894eca8c38c21964593d17314ebc87b47c9d853ab6276a18cb0db4acd10b513a29d4f43c9385393b12d1a2a194929e25629ca7996858cf847d7916a3085386595f23e1b61e68586329cd11560ee5aaa21a2216538ea14e0ee4a93a14667a367b97610b0ae36c678799565388d88da22a0846d2302d82d9b611c751061065583691a0ee34827cf319e2c94e22212c6d83a92621e4f8888e3216559164e89182466594e2742ec7b89d27cf306589d2343da360679461d453a364ac919260733cc3d8274ae9e64f89347c47cab0771e62ac5383b92623e1e2658f724e196558ea0f347c9d42cd104b8f6236498690932740ee4989707732c3d8730652464589193e17625c4e8a736c752d4bf)
(k 9 17 0x13a102b08aa176648db08191629c8ba4213d29c2aa32169154c494d2ca4652d09f2ca8885993b21638d5d1173cc4f50309d2caa7ac22642c27b8a18b31424587b9192eca709e91645c22ca73c440c4f4f31b620e718ab142286638b70bb2ccd10c50c519e206a3a321c659a82a284e9111122c23491925a594a096a29e152274459021025a853882242388a785996a788b289d4444455d0a9166204464b550436c7b85fa06176858ab10f1de40c5591e286798818f31032ed1f0b493a2dce30812ccd112113d0bb41c3cc71a3245845a22242ae98aac84ad1728e38c584818b08d21b638ca14f451d1f0c91a2a689e8718d20e321650a761428199d5a44f4b08d156445c0aa478a10b493ab08689e29ea920b34f5411911651926884e9e20b541c1568399251c8da8217611e879071c62cc8f881a82aca5a1b6282206478f32ec4f43b96617e2ec689c628e8fa322860e32ec5391e47c31ca10db324408c50c5255115b427453821a319c611229c8b04394e22c4e48912e6d87187b9b65596a040a0e9688fa7209d23c4b8ac94e9e859d5f2364d45b52d5244f48f89ca5a10b12d40d1f1c608134445a0e21ea1ab21ee274b393d20e9ab2209d99e2467b93308712e718b195d50d0723645d41053ab22b27194903ab227ba1a14e38d112ec29247d0b11f46c6d81b696a92a186da720ee918a1a8227a47c2821dc9d11e2ac4f97623e51a062b225a8690323e718858db09d38c13a458611c5112fc91)))))))))
(br 136
(br 100
(br 117
(k 9 15 0x22a0fa22c8a83ea662168f9660a145c154d12bc4ccab18215e48834447ca1a2a2290a618db0cb1868a8c09a29e91720c8f8cb13623d332bc30cc103090654447ca11363bcab0214af44c2bc791b61864390b1f422e9e84db024cc4cc7d2dc9d0b70b315e27d1f28e2742cc638a48af08724263a3e27a7798622aa0857c3d4c747c2acef1152bcd10971ce15e598818db25e23cd70b30b32bd1f13b0c64f84f96e998778e71ae4592615e08747c6d8b314729e21cae9de49c2cc3a9ce3e81667792e244518c215613e8f8a307d25e0fa4989191e20c4e43aa3e11e22a8f90e09347c972bcd102bc4ed4f1f4ef2ba27c9996e26a24c2dd2325627a46c21d2b39c93848c559de2dd4703e96e24e558599ce23d5b0b316e50c89a164589e8cb4f4344ef1891dead93323c23d1315b1de44ca10689429589584388193e26a5584596ea388f2b63e825d3d07522cb30ab0972cd1f14127247d1945cb10d10870ce44c7d012ea7895a8e9788fa663e89083e94709d21d2f09d1624b9a20ee23c959865784ac7d1b607d4acb308747c4849f39c4841f48f9ce9389796e11320c4d84ea3e2cc21c8f11a6385544fa560af1f5130c310644d1f0b111a294b30b32aa4d89d89dab612e3a94f2264782c48f1131f4b745cbb)
(br 107
(k 8 17 0xb31844348d0c314e14e4689f15429c308da03a92627d3318629c369821263c89d8a8901292508498a70e63a8fa12618418a8191b23e6190a0f230c5397211a1e44994a0a108198a4285f91a1e42347528c0b296921256498284a329c3d50b22c0ea47ca1087887a064f48a986126998439162660a66d88b1d4a307542c18642c8689f3044bc7388336ca724445444d4723e11e2350108a0831d426d0324c5b89f15622a6d91f08d05928436c934040da8198a2984ec8514a1d4454cc17e2069098a36c8f844cc51031ce51c878974cc8f9263e89b927044d031ec214e711327c5583a9130852fc9ea2e628465130bf4ac9e9264589d82c87d13d2844ac46d3327a489b64bc498234db08d4f4b307507d2952101d473a36489465395e11a4048584285294f2844692612f1034d4a522a23430d1f0bf09330d0b1843d41cc3a94206d2345587b08d1d51b0754ac4842347542c4f4a529cc7)
(br 115
(k 9 15 0x319170369765385d84e8389760ee51922655270a713a3488b8e61762924e88b9723e82fc8b11e2cc22e45a02274539171331f4489b64055f3148b2e24cc8b8999b6818598b91229990324645c7d0bf0fa2f88190624653976a78176a78afa663e840d4f166166b891616653845b2a1b64cc9ea2e9595e1032ec6d92f1412aa202ae8458c55b48fa4e206c0813a525272ec2bcc509d47c7d12711648840d4f2e41765794e4383189f8485831468183ca5645880891a7a40c4ad1545c22c2dac1a9225a275012b6a493945ca088bb2a2169088087d5752712313936ca708ba9e5c93603e9665d81f490a825748b88ca6628d270508a0a029391927a458a797215e5394a2822565386d1270a146ca087d0b347c2565994e439331412665249f89f94e2464588c8478af48c939b61b677b060fa2ec2eca721628c1669590b4cc8d85d99613346c938858fa6dabe11b1b65d89a92f4044ad0b0a347d710a72b64cc2349e9331226d836d352c425d1f0b126c56c55d3d29227a8d89ea6614e6d91f2ec46ccb45cf5)
(br 119
(k 8 17 0x51c9e844c44c9a916bc96213d24221c11a9e9660911d4db29c2aa9392104b91e50d3d2b613b5b49e826d171564ed134e453d2151c899273065bc9c97910356d3501b49a9211f44d8a7942818a78a712e4649c9b627655aa21568f96203d8bf1f4b320614744c9189d91746c27d0322c15744d1716b49ca087d2ac1f4a708992117e4285f8710fa5285f9226198a57852830c9da3e1362953d29cc702429598636cc51621b634418e2bc23d0f1069d853a6a61a7a14e26c0fa588bf40d4f0c312131417eb6a924d5270919868f8a389194f2961cc52c8f16115e8ba7a3444d51f44c9d)
(k 9 19 0x27c8789984e93e18a2da589152b626a80839a6657a2e15f2663149f10f51c1a2579560af51c458971212ec5d4ae9623145b55b0974cc48a2e938274ab0c50af40418a89a328b84051725c45d3f03b89713a24caf1669790f0912021354049993a5448a8932fcc308d1362942825249a93a1631364e83da4e578c31492845046194a8088990159430257861ada26d1531c27608f28c28c9743c2451f1030a3344bf09397e1865393a13a5b99618663a1604b8a71768b89f17e18e9f89d8b343cc329e2462560faa889797120245d1b12311b6053d13711b4bd3353c2a21769e89353c25c8ba668784f42ed8308f45430c65ade8b85994f4cc0fa59a3629e4dc1f52b43c2cc9304ac9716650ca7a2e4e4256c491b26e5452329d3b2bc2fc45c9b14e2c28785889593a2325395e1762928d83ea1eb28a4887a66b789596d45421a53c9b09d5242bea49222be95a169384f56f2662ae4cc22d3715c5d8930af1332ae245171172747509b4bc5703ea2e5d83da6e1561768b9165f826c59aae13d26d1719c55c31257a7a42c7709d10145c3153f21c20257822cbf2ec2fd3323c26c2fc8b0ee21d2705fa6615e8093e27a27a5d94113d60455c80ada42cc744c46c25e53cbf049a7e8984cd1b1332ec4ba6e57826a3e87510a25e4685094e808ab8af2c61062fd1b2ec2ec15ea09622853345c2bd2709b97e8585794622614e8b85388d42cc73d4db)))))
(br 140
(br 104
(k 9 23 0x26cbb0519861d431ceb16e186538c29895909f01b43a89228825cab1856d30a3e8a18578fa8080eaa1ab21594047d1e41e42fca390f266b687d2b229e8b89695933caf40c30c2b28799e9d88b93607d07d10e619590cf1d455a0693861a620fa0fa21eb68b6a5e57833c4989f15657ab221e0f29395907d2b2439864c4e30c70932bc558439862ce10ea18b333c14151ccf1f42bc49c678fa718938cf4c51311f15b28e4b4af0c34f456ca397e1865384f92b0ea559de1de12f2bd3314e2625651f1564f44bc6391327a0fa8b8a4a3e5d9d64e89e851851a1e1132cc9f0a30cf21c1f49892e27c30d0f2ec9d061897274a707d2dc810ba8811544e89e83acbb19e2742cd131c40e24f559205810166678db2bc4d88f9de28e89ab213a758f219e11333d652923bc2ec8f9d64e47d0759025e43e89d2ea125312d44f417e818779361de8993127429c751262026d86d875113204bb0870a72ec4cc47d592ca4f93d3ac5f48f89e8564a7154810a74c45947d15614e43c3e9312764e9c660833c5b48708199e38c778db56427541043ada9ca4e09d1763e85196e21c4f8bf1de17e33d4344c19e4d88997627531050d270fa44cb2b2a0f644c4ed0f14749c44c3bd6921eab83a94eac81f55910112751c4047d1e449d2d21ab681f4195040751548f02a9c61c6778fa9c81c819ebab325a47d13a1d5312bc1e44c44cd3913147c9f1312723a83bd3920c1f427a8b95e47cbb13929c22e578ef14e47d2b3acb1028c89aca75810e5194911f2ca4f89a272559c61750e35951f24c1c6b294e2b2594cf0cf08f0c6102678518791ec558aa2061d65d85d9c620c38d0f2153d16d2ca15e0fa458bb12e0f24083c8e22a88f857ada0f45d93112e5646d2c4b9)
(br 120
(k 8 16 0x31c35cc50309ea5187597622e31444c7a96620645c899764e828c3e86287d21c9d30c3d4bb26647c4cccf22e4a84a8da2ea3e89eb0a12a4084a90a388408c504eae26144aab209223e2063bdad0eb2544cd8518551272528c28538eb1ea19e29c7791640822cbb15e2862da999591a42bc4b94e4a8ac89c8a72661d6a8ada3e820cb49591590a44b92a03d6648153c23cb68950b6b0a9c9692ea8b96209d8d71750fa75aa218e292ba97109f9624cd85564154564c31d635c29c194d71a53d204b50db0baaa27a87d0eb11f3bca888f93b2c56d2ca4b4162b689992a1d53d1031132ec2eceb1633bc1867798516d18e89a8e26640d0f564c1)
(br 96
(k 9 21 0xb50b12763e810626cb107924c504bb14e3e9314340795441e44d0873149e972a48650b2083113103544938fa3c93113e2e4a091714e36829d0125a4c48b9990599031de3e87a97ea493a09583e8778e349c87045ada45c2fd653d5492261de9893a1b63acb51d42da3e8b925a16aac93d0e71de5aca70a717638c49877a926185947d50439c6383a93327c21ca711f0ef1d48309f94b3d45c8c343c15129c7528e6b881843d031d4bb65429c7a831c7790358c87030d5924e439311512da594f543c05d38c8190e4354704b8999461de538ea136629ae10335c24d0f10f2c443c35cdb0b34bcbb0b714e718c6c18b68b683e8b96141f57510f1aebeab63bc539851b64fcb687d6545f4ba9eaa893113d62435c5447d15130d6916328e44c758db0d343c29e6d9761de81ab22a2a0824c3bc4d1c65c877aa23123a8c507d2742ecb194731aac8779eaa4a761262ec4e8870f50b347ca38c508194f594c29763e85883e86d92e598819991b65187593a1b64f875ab2998898959d635c5c96a1de3ac52cb311f49c6381cceb35c524bb21a53abe056c7d28ecaa8225e21d490b94f4524f545c8104fd592c6ba895a82206a4839c7581e4931766187529e1ce3aca70751f5591043ac7784389209d0c327a498b2209792a22c41de538870a49ce2b23acef1b63e877a263aada099a7627ceb21e2767782753b30c1de4acaf17627a758ea03ea665889b90f1624f4bb113314db4c41de4ad510b21d62c67792b5d45656904593325630d515b43ad3109f1514ac38cef28ea0830ce307d26673a927a839d4945c95)
(br 128
(k 4 7 0x22e3e9995b41e467ab25042d49cb0a4f44f495)
(br 88
(k 9 19 0x7d0cf27225d33116b6869a2e0f2b481e5335645a83c841a2616a388eb1769e83a89310320c24d39165147564b69311311a48b0c22a20af4e56d0cf27253cbb2b21b6b28b294f1654e477a8e43c2da9cb323e85b5390691d45589729c16526244d951f49ca8207d2ca5783e9764b4b49751655044e89745c1e44e48b22e1845384593b0eb544b489ca8e28e44d650579474cd591f5851b415e3e81ec8b8522560e47d0f41d4498a510e3083d471052976309162561763089f16d51c8792e27a4e81f45388b12eb69310b693125a5d8c22624e82ed3922e5d418a7a206ac8d24a85c9412660e25a84185b97614a878c62664f853c7d16a4f45d4a8a8243861416a9591f5d55108b5a53b0478b28fa818b321e3bccf14f21e2dd5119e998a716a0eb4ac2669d96319ee0aea0959d640d515943acaca5a0eb5453d26207d2d591067a9e1d65390f05dad6c2ad210814a49c758f5504c889d0f2625652d2614b68cca7a8b8b28b92d202aa8eccada1f42e47789da06a883ac8f045c95b32b296d1f5410899b640d5904eaa24ccf563407d13326c7a8a716ae096d544b487a840c7a92713a19ea88fab29750cf5b49693d6642ec3e89d12e29c458b50c29882a8f51e47520428c9c8ac97625c1de9c8b54c4272565031de9d8b2833c795b49d85d93b54448c4ed0356415951c4f8f29387793b4e44e5312bc33c9994f0a739c27cef13945cb90e31414cc8f8778bb256a8830a620a727d590ef0af9de2dc7d0af45c3489d94a4c5393ad0d)
(k 8 16 0xc3524524a394e2061264fa661a6678e312f2b25d8baac21029684cd7d4e419e868738eb0bf45c4fa5e17e4297624c204cf1c6a48135491e44cc28d491c63688b8cf0a743419e458da2d52d07d07d525395944ec81840a1e18d4344ac6baea8f823e758f21de51abe2ac1c4bf0a7a0629e75859a5e39cbb1030bf1f45a84f8d73bc8799e0f24cc6192f13b28ce3045976186718b519e438408598319de5190d07d2fc3688729d510b302d48140ccf0d73bc205170ef47c1ae1e4cf07792628d1f52416a1ae439de45c1de3ad4908d90ec290a1025294e1492cc879c616a0cf20443c8f1ae8184094945c29c23c8fa9216644c8b04520640821c812928b90a5da7a07d1b430c5d47d28c4593d08b8fa1a44590e08a528439021025644e46d44cc5))))))
(br 92
(br 103
(k 9 13 0x27c48a26908d112122c86a4624639cb32362266b8244d745c27c4983c96687824cd11c612e38c8b13d52422c2cd331a28684983d90689886956818558578ef2cc89883147147434156b2a261568a88a90608f1632cc4b9069ea061332425584b8b34ec27c3d8972368188d89e8afa422fc26a06459ae08b14340c1dc22d0325cd70599ae5389142c30c35d03022902194870e29e8498f259885a6e17e98a1e5a826d1710f10f4d4689620b12a286a1610b116868859a227cbf03496a1662928d91721422c6d10b1ae40a4213b4d44f5210b539c4851b21c53c544bf0b156c20c4ba8613b23c14a3896614f2fc46c8735c0c64983194a1ec4085f922a1a7a17e10a9e85f8faa4a0626a286be83ea724ec5789da5a1624ec9113b4f44ed1b44cbb0a3a261168587792f21a45c8d852a2633829c589de22e45877a6a4881f49110622c51cb514745d0304394e156478ef29c592143b92626c28e45d03087116398818d252845c4594a26c478f209b44c8311310e4d4459031352c4914e440c4bd1310d22645d3711347c44d472ec0a721421c8b08740cb313b2629a91743cd3)
(br 113
(k 9 23 0x126578bb17e39c49c9794e20c2bc4b8a72444dc4bc579a2524345210d117e43d03019cd151c489de0b73448f9a28d85b3bc4b8831ce1a28789f28c488d3155113344af06d12e2344281b4a31f469aba26e344738a78814bc39d5d2ec43c5782c66883e9de39ca315e12e5da9e1cc0fa1b4bb27c3443451f236b581f4d115e34d39051962ae88ad382bd4f1a24bc5ed470af4e4488a62b206d28c5d8af21e68b2a096a1e44c60d271270879467789392ea7853caf2fd472164589c852cef4ac579271062ec49c2cd4f0733bc41a3628e25a6892b0d30a353d0b0734bd0f13e5384d8a112229c4b93913e6190e1370a312e2bc9f1f44e4b31de0da27ca709f30c1f4438830931940ce3bcc123420c6d34415e9384ac9193e779162062069994918629c4f48b244ab0b714e25e9394f28e0fa29d371350a493e9082b8c313953c27d332cc5782ac9f12e13e5792b09f2ecd147c162ae857a722a24f43389709112e5894e12221cc30af0b26885883e9032bc9f3bd3b)
(br 93
(k 9 17 0x17e8185384ad3b2b243a1e25e4845fa3e13d4ed1705f89d8ee8b88f25e4dd1334c22c854f49b93312129e9592f055d1317e55889a7686885885abe59890845a264ed2709b859abe8593b47c53c558631164ed1b0bf25e25a4bc4d48b21d0f05a88b21c24c99aa610e57c478bf42c26e908a488b4f489a7621e61a06242039a1e24447a7a4389b88f44c2445297e2fa13d1dd3b1161165f9568b9ae13e1565192109f2c43183e827cbf2564f5030b12040fa319669984ad4f15d17c8790e08529449891051abe4848113d1020854f4b321c2fc9093e13e40cab2d410d18c9584190e40842c872cc4f84f95653843d2f07713e5f89a93921e26cb12422cabea2e738588a30939461ae89846a422c4344539172bd7d15f4b41624b51703e962484e704da264ac738d74bc45d1f06b8a720435c8d0fa60b26156166978a78a30b54f447d2112129d5f0ab2c55106095148413cd70ab03e89f14ea8a3e49ca308a93d484af11f09745cb14eceb)
(br 83
(k 8 21 0x459ae27625616a43843a72699334ec10243a16598d113e87890a4e1a61a643c6889f4ed1f058a7618d230d713b43d1b0d72ac434bf034d0f21c908b117e8b89788b9ae43cc310b10e2be43cb30b3146318ab0ab4344f8598c145c2cc2cd172bce7052c22d2b57c939171369184b95615e9d89e895abe0e728c8722e4ec5986b8912ac53c8b93b43d1b08721e49c4298609f95651c9895f4ac8b84845bd3d16295a7608b4f48b93b23e5440da4398a0aa5892213d48ca3861a7645c6713b13b45d0f34cef04f0d22c420c6d1211ec2564e4651061023386d122518ad890a8e0d213e5cd212aa52d1f11f4f42c5270b324e23e9c9461662924f4a8a426ba760d21220d258a761684188b2b608315c34836a72588c108b35d1709f1062c41f4912aceb)
(k 9 16 0x10f061a566ba0634c34446c871862be3e9de1de1ae9d9d61d6778b327c779862dc25cd74ec44c6190e5443c9de44c4bc525213ac3bc878e715e438bf1f41de2bc43a762dc5f875abe68a3e22c3bc4387797e1de5b8d718c0ef4ac9c9471f447cd712206747c4896a22cab08f9a610f2cce716e21e9d8af8a4a766b8ab42c2ac8189d9ae43c698bf07139c27c759031032fc25c5588993d3ac1f455a5642cd71a631a661de0f62ac5f9370ef21c8b10f1165b85ba6605b8a390e2ac8b3bc7385b8879a639c1134acd31ce438739563e94616e2fd1707786d34c9108b8ef34c9707d13611626c27c21c930c61ec07921d4f0b6518fa1a2558aaa2e7784d84585447d1a23189e8934ec1f4489562728b9de2a83688b8fa6995e13e4e43444e4671f42bc5549745c34425d170d315e3ea5623e27c45c3e9ce418738ab0e74cc779172441562b89c92b45c51c970ab22e4f83bd2b28e22e9c96e166939167596209721c2cd170ab12621cd710328c45c2729d84f9566b8b34cc1f4d302bd170ab44cd716e43c8591614934c1ec5994709110a4985889734c8b0d70af27cab127156519790498b12bc4ec5991322c22cc1821c8191616e8dabe5191753cef12d24243c9593b2060a30ee7791f34c1de6b86b92b27c458972ac4e51730cc5)))))
(br 156
(br 104
(k 9 17 0xf50af07d4041f4b70ea3685d840c67af23e93d13d0db2ec75a6247c2ac3a9c61812bcae8f54044902eca71061d4438989562185d8ce0fa29c8b18447c618bf10119e7a8b70390c34047d1e43bc498ab16e21c08aada2a8ea5785788b9271d4498b31e415417436c7505738caf2142dc1e48a95e3e8758af3d429c7791627a1863ac438850eb4c51f0b69d68a98e5084d81d44c41d48326c492bc1249883b8731d47788317632c67819e418ba21c60450d6d2fa3a8822495e4a80f45b4552bc2bc731f409b13e1547510e1ec5087d0a712a21c6d2bceb16d0a39d643c2bce309b2ed3122c1428983695e51821c12b49c871f44d8eb28c614bc95509b11720c508778cf12f3ac4f8fa1d40be3a90113e2aada12609b33c1f8ef1741263e8da1363a8a388a13e21e478aa11e24ca38550d5592bc792c40da9f82c8ce1e44582c8790eb29ca31034045d91a0830b12fa1548b04121c22a4d85d93e3e89215e428539422aaac8778db26627a13e8999e1d68f8578c722632d011e4b5)
(br 88
(k 9 16 0x23c9d85d8af23cab44c578da0da4f85794641880a4e176758a1081926698ae8eb0eb34c434af4c45a8fa0e63ac2dc5383d2bc9511315f15620d3309885faba558fa0fa9d8988632765382bc988fa4d45399e07d53cb522e1130d34345d0ee15e4a89a8aa1762aa29c5595e3684f96a8092215e0af40448d7922c3088089145c574909592d42f2458b53ac2bc898bc8bc8489368999e2f2af827d1321c8b857a761461c626ccf0a339c27cd3081a8e45c8695e808aa843af2758fa20220221a5aab222e759791342ba529792aa16a10e2947d15e14a2aa6a14a3bcaa95d4341756d2847908b8f22622945096a25426c19e33931254529760228ea8b8298da2d40b63a8870da20ca714a2842945a8f25781d56d03a93606a1b64a95e12a75a620ea2a89894216a226bc86126252916248202478739171f48f97617931426a458fa67af2a78498954cc38ca710345d470c51547795e11621c22e0e92215e29d3b14a6985e43e95e2bab69422f22f25b8bc87d2bc488bb3ac434434a103bd1329ebc8fa2f26d8898a11dc2096a2ba25434c53843c9513d5748b36c5a80ab2547195e458eb16a7786995d1133bc39ceb17d2d50d4c469)
(br 80
(k 9 17 0x18a11f22e6592a2ac12abc8878d72c69e88faaa6186186d94e9a830caf18a86886851a420e344c47c899d66985985994e27c5b844c7522e29caf32c11628c9312b29c4d5152ca15e44ce330c7d0d708b92a22ccb0c51b61de538154a72546992f22626cc545c10a254254693148086594e458868fa5785389f1260d229c8b9566380e42494e0db29c878d71de308e312659810e2c90a244434628c20ba125171b627c428578d3174590db4343e94e2c62cc164870fa49860d3d02494ea884f4af314950979232bc8f8254af49c879c661ada2d422c27a2544344a8d25784598e628eb2662061861f4999ae18e758e724c2d435caf18e12115e8b88ba5612a86863a3e75897821ceb4f4d329c18a818254af4ac2bd0d26a11629c9d9a67194a1c61d4116898a30a33bc1de6295e27a15e8f9333ac950a718a38c77a920e356ca382bce328e2d5132661ce38d014344cc31831c778c63aca70a730c43d3b02cc5d29d1505d1b64ec5b9c60af4cc75165310d30b31462144889593b1d66386392a18e5794e12118e3aca753c31c31ca722c0834ec638eb15e8f8276698af43c6da020ce5582bcef23e43ce330c29c618af4ccf5)
(k 9 16 0xcf1132ec0ee6b88f13d33c4f98611627a4bcbb45c21c45c438ee27ca702c8ee29c6108b99620c79021d4709a8fa29e26d17262678438658ea5395e0ef4f48091721e2c66782d8cf2bc0ae21caf15633c0b65794e71845c9694e404678c2618404404c32bc5383d85798633c38c6b9562265791f2ac30c5b22e4f8a88a89562bca70e440c9a8958c326a1c9174b440418c4395e22e4192d0c22c89e86baf24c40c5010511648b2ec9507706122e2c81ece303a95e3486d94e26a6785787d25a1c65383a91621c0af5246945cbb0a50f627c438b21c633c79254bf0ef0439460f66194a14a5f81dca50a52fcbb10d24c0ee6188b0952949f08b14a13d22c30d171dc33c8b8fa254af0bb1a65383d8778952bc32d1703d95e618518932ec3bc4a83a99e45ca705397e1f429ccf18618556453a761768b93e1c88b94919610629c6d8bf2ec4c4529a60db29c9b11724624c618618e31164ac8725e2d60b28b93306d10661a261861de438cf1064a8898cf10ebc95e3498a10d1e44048685789a89aa024f8679de1c8fa0721a81d07720214839c438db24c1c8824f41d531053c67a065786d8af9171e4eb0794ec1761c84f94e6b81ca4e07747c690754c5492d491))))
(br 164
(br 52
(k 9 20 0x6d94e2746981e47514f2744547d0809b638ca70cb4ccaf04e95e3bc27469a5e256202978d70e323c778aa47c9e87930c1566d8c51332bc274274c725438c628ab12718e3bc9d30d3109d0ea5a9422ec0a60bf24e45933274bb13d20624c27a5d8cf22a1764ea2e10617640c8b1c632cc50738db49c530db12a45d332bc2665783a89d2fc11e45c9992a47cbb2ac21a36c75917206578d719e0c52bcef09d2fcc302a9b62fc2fc30c5d8bf21c5583a0ea1c61d45597630c16c5e4bb0e42ac2ecc34042ac2d92727423e618559767592a1de12a65832c4f1166d83bcc33ac699421ae0c32665d9b63bc39caf0db1de6998a5386b8bf13620c39c5f8cf42c47c3a9261365d822c2fc291d4266454428d30a4db0ba538538722742748f90b14e06d89e298ea454a10a11d635caca7a5a9220db29c2bc619de40c53d1731432cab19e4888197618a2ac5d8bf1d421c509021222bc8506594e4687d091019e8191f2666b9223ad3d2541de6187786d95e254910ef31430cab13d0c35b4bb14f2fc3e93a14e2064884e8a73bd590eb09baca1b68a84393a4f447cbf1ae4896a05912a2ac913d4f109b0779d653829d2f23e6184ed1f27a4cc9b8538c34bcaf14717623eb285398a16aaa81f4e7405270e31861ce42c274ef2fc3142fd014343bc5f8ba0ea4047188095e2d48a8c50ef17e4e8a79762563bc939566da621b62bc86849c4c4bf10335c7792226c49cab22c15e48848976618738ef1f427a53cef21617e8687793a31ca706b862a5e5389d09394e4390223e43418a8d9270af30c498ba26249c31cc327431c49c979de0ba8694e1de3a83186d8ea9983a8e723e3bc8a86193a3e942b6917029c9d4843ac6ba2e1165582e89d31c38c5583acd74f4ef3d4c1)
(br 44
(k 9 17 0x49c27c8b9d63d430c599de409312742360c65789f2ec16ca706d94e2564f8e309508f22e29c3b93e10625e27c7711e6d849ca710623c872ec20c539de4e86183e95e13e2bc2065d94627a618e325430ca733c25610328c4a88b9b614e4395e4e8ac97665822d0103e81cc7d1449f10e0e310322c772349d2fc17622e4fa4e13e21ca70d74ec36c47cd71de14e6783d97e20617e21cef1c64f9861031de519170512fc4a8872bcc52441244e87584e94e599171330e729c8b95e13e1ecc513d1c65c438c4888f8d74043b98d22a3149ea7614e2351713d0ba439860a613a244a708b8d70e32bc77922618821b614e5784388b8ee10e31879244550274b314c18e4289893a1b64bc5789f10e2a89129c29c4bc21d4b4ac9e877ae66180ea29c5531c1d4b312b09127452d1520261a2e25e0ea45c9988b35c27c3a87b49c1dc9e9864ec0a64ac1d4cb154873156d28417e4589093d24e3bca70a71165783bd3d1730a74f53b0af38cc30a70eb27c3d8998488f614e4087e14e23e22a53a764984e8e322a61825427c910a739d010a14544e853902318538ae9d60a62fcd71022741ce3ac9513a458ea988988498a71ae9d8579010a7202488c621c30c9d1f45c41769b95e07521c1d49305198a4a85f94f1de4e83147510e454af1f442c75a3e4cc9592f26249c3bcaf1d442c63085a563ac9390e5382bd2b1de3ac17e9589135c9e8858af07d35d371012169891624e12f4ad713061ae3bca591f4f4c31270a7a3645446c95a064cc859ae2668f89d06193a6385bceb24e1d68d94e14e13a8f9de9dada45c0934f4eb0bb40435d0b10b2741668585993a0b31d44f4af146244bb0eb2564f84e9020bf46c9339c7782bc49c870bf42c4991630ce33d4c1)
(br 60
(k 9 18 0xef09f47cb50779866789389d07b254bf0778c349c9b871a3e17d40d332bc91051caf4bc1362750349c49c619c616a8f847caf24e7782de8faaa25e4f9d608192627caf1864a9a20af1d63a8ef07542c344979331867184ece30eb1c63bc7547cc104e88f99e1361a626c9f0d33bc3bcc30779866786d9ae5a833d1711619e3e869867a062069e8db2d424c6789d30caf085a4e0824e89392a30c6b97e4881d40ea1ed1f5549d11f13a8084bcaf24e3ac7796a68ba206183a9d697857a4e0ae4cd172cc24e57917166478cf08f3bc4f8938871865f82068095e33c5f9371de3e9a24e86783bc5f98614c8b93a0cf2663bc9d09d45c274c31165792203bc8f98615c3447b274af0d724c1861682e9261ae27c7d2cc15e68824e8b9a247c738d726665842cd131c752840e31d4af1d62e21b6938d70d74ec4089f4cc3448f8eb24c4ec47ce31ae27c7798612212a42c751264588088fa2a3e982b682bc6788b9272749118e30c5985788b8aa9473ac33d0b274778404a393a13a8597e6880ea598d742c39d011de08b3bc5f9c626c49c4395f2bc4f917304f5)
(k 9 17 0x7521c59a4e5a8eb12a0db10b1d615e33c7525436c8110a1762bc7596a688c50d715618a2e8628629b6af86d89d4ec2bc7592a50a6204389d2847d0c318e2746790a1d4544eb1ce27c8193a1d4718cf27a4a8bb08709d0eb4c4952045f84a9e212a0d72545090262ada1792020db29c438ab1761d65790b17e4e85d99e27a779a21667888d3d410226d2f08108129c13a738fa1010ce3447d2848707d2fc0af39c7d0c714e2ec579d627c9513b10b30c4ed1f05da3e14e9e93325e7588f88faca45410e738e3404628a089d986aa8598bb14e3149f49d5904a89594e2bc5089b17e3e9ae0db4045f853c71a02274274aa97ec1855a2a31435c4a829d831b6758ea17e4ac3bcaf0d736c3e829c753ac4eabe0c331c7786d9ae3148aa7698810e4189729c30c758598a742c2ec80814cbb27a29c598ea7385784393b2cce3254166166858ea4045d8fa17e21c59821cbf2ec21c8127410e0fa5faf6594ab3d4c1))))
(br 172
(br 52
(k 9 15 0x8f4b49e8b261833cc33141ce628bf4cc3150d14e08f8ea8696a15e1562bc4b4bf0bb18a6184f4c34cd030eb29c950ab13a0e72ac49caf22c2545d9861d62465782c976538988bf21a5a8274bb18626cc536c15e5388f853a1a5a81b6988bf11e4e84a95d07320d3d30c29d150899232bc21cc313a629de488226478aa89128e29d0d4b4808ef0a70968a723c629b61d64b50323e1011766d90f4cc47cb54f42bc1164cc952ec6b4aea022d6aa84a8af43c14e75857ac657451c738cf2d42bd0143429c878b50eb574454b6a8e554ef4c4b10968c32bc558e20ef1c49d14e2c443c8f96a9e877b3a2664b561097ae2aa9e213a1d48a9850af16a07a0b5674750aea263d475af2a38bc84591e2ba3e91f2ecb109d0ea2d45385ac8b0b553c16aa789b91322d790f529cb155521014e48901082ae8814f43e889971102968bf11e53cdb09d1f4538b508a13a11e53c4049b1061dcdb14e3684e83e92e26c5390212e102a38898ea1b630d0f0812443148f8da778498779622ec538c75753102ba89a8e1c620d55053aaa2baa3a861de20d1f5e426e3e88f23e5da421061264582bcbb30c5b84ec912425388186d8664847d05b14e3a80e67784f08331ca70a72dc81164c1)
(br 60
(k 9 19 0x22c4bc899034847795d08b0fa3686795d0fa86a8e0b512d40c9e93344c40c8b58d79075a5a29e2d52112e49d552064ec6791f25e4f8aeb1a13e9982bc7d266a3840c9f0a511426d0d2d422c13e9096a435551c40da5795527a2ba5283e9ea878ae8aea0680962254618458cb05fa7a5744050d1025a82d53b1f44f440cb51031f4778bf33c202a89150af4f455433c99a7a2269da0621cc3036af2589222764549b89da4649c0c658a4212a1d42fc71a0621e6d839d0315e80826d0113b1f4b313e99821647caea263ad7922a23e2269092625ac893d2025a84989696225a718a39032160ea71a42404939161012dc38c8088725a12e97843a1e1ea9992621e319866088185790e27c2cd130af51c51c7185a99e868bc9de06196f43c5547785998626d0322696833d0b0733bc2bc879c613b19e3bcaf40c1069d9869188189da263bc38c81a162062bc99936978ae8c310f5bd1f08312d554eb4f40a19371d4e3216aa82bc9d0752d4226778e31d60ea8196213a2ca8e1b6304718aa9791c6978951552749f484d1)
(k 9 17 0x27c22c2cc7d08730c3aca72741f49509d023c4f93a2bcbb1f40fa578ef10e6282747d15e21cbf04e9762bc0f65789f102629161a60e3314af19e10638cbb2941b65f84e91510e2bcef1761b662831a1a538578bf17933c8a90d23e1de24e318cf2e61dc43cbf0db455311030bf07b3bc5399e18c2bc539b621d3d30c9105798a0db2bcbb17e21c06338caf30c2bc9312708730c7594e07329c4385398622c9f08b08f0b71ce3e8c71de11e3bc8b0bb30ca313322a30c9f07d3141d6638938c31d67788aa42539020b71c6909312bc38cf51d63a8c310e16e16e16e5d91621c38c5d9869e86187b16e27c40c7513122c43a021311d43ac578914f48094e14e1229982d849d2121c9d8fa6292a0eb12245821cbf16e3bc7d09129c29cc30670ee39c6384f94e2824389f8ef23e619062061ce2dd330eb0ea5388b0598a738c3bc639ea16629d3d30c5b274c108686989d2fc18c2e86290e4cc2546785d30c4695e4887784f8ef3142440f51d49f274274af2fc15e3e85f9ea4a9e213a254409660338808ee0833bd3d244c310e528e213e38c47c930eb29c43c898818ef2bc2bd270db27c1166798617632c8708f97643c7785d9ea3ac2ec5f94e0f517cb306314e1b44398646817e618af4c490887a4644c10e879c63ac48c899de22648477a064181d4af10f24e24e578c621e2fc8713327c21c6191f0873ac5798e0e621c4f9de17610e8789f33c30c4b48729c5b274d1)))
(br 180
(k 9 19 0x2fc7791633c1762bc4ea4222e9697923c2bca708b3143ac15d57c8b4ac22cbc90f2ba6d84acad8e322c67a9e11677a620da5548a836caa976ae89b94f4843ac1564ec899165d8af13a45d35039cbb22c478cf0ce0bb5549a93a049a6a1e95e388fa0e32dc968ab0db1dea78eb1369591322e16e658ab21e4e8c505390f12b2dc4793a13a4b9860a3887a866193b0ea242a79c613a5946594e26a8a84a90d314af0c315e40c256618af16277829caf43c3bc8b11545cd313121630c3a84a84aa16216908db13a1b6b2842d31314a722e26a8a98e50828e4e8274a142c295651624553529e0a79762ac7514e2c21951c485aaa4e8859421614ad1509d2942dcb1484f10898c30a709530d7105794e30c69a1a12aae86989f887aba6d96298a0203a89087538d5518a574a12da17632a9b82745da3642c55a6abc8284b69161c6274a729e2da618899622052d20209d26a5f839a261b613a2ec631561b63998610130c628ba0ab30d0d0db1751f49da9e08d4055d07317e1748688129c2bcae88f14e05d22c7d08b53c4d4ae9de58a626084ecafaa227620c4f8a7a1e19625a5554f51c3a9160a13ac818d345c196898f557415e25c779d66883e8a50d117e1ea344c114a49843823d0f2744ac8317e1826b98628e0cb21d2b0f52265f87aa1e1a69d9621ea344b68ea85875875a5e16e898a521e14f09f22c2ba90b2a5889d186090a566192f25a2d69a83eaba16ea794226a13e155951535b4d121c26a41937096a4e87b062ba1a213a52cc3166186608ae8d12c4ef0b11a29b82bd2b49d3b12d1a23a9c60d115d22e53c688fa23c2cd212c46b8950d14b4cf0d1162544b6a2a0979950c14ec7d5443496d1ea49cae8a540479)
(k 9 18 0x5891b26a2069792323e4ccb791512312227a4dc9689ea668186da5e2e28fb7a12a2a23e99e1034b48a9550db26647d3527a34854440c7d1b4244950a899e869710450912553d09693340c8789ea5e46c8a9a22e2aaada081a7a4e90b10f38c21c71aaa56c38c77a8610e38d1f0b533cc304f4ef19e11671a9e29e80848cc326e434ae9330c321a31d2d5b4a505a8c3085a422a84aada1f4a109316a42c910af33c2448094a6b81f4830a39a2b683449a8fa4f84994a28e18c20c8708727cb10688ef23e25a4588696aa385aaaa3a813e9a96a22c24c4e98623e739220b7182998b535c15e39c638b751c1f4af93e0b151ca5051d233bc8f8e7244454859aea79d61c60af4cc6b90b24430ccf1632c4154d10ef055199075154d151c348a394a35c25448c9b91648a7a16a38ca7848a7a1f55513f26e0aa9425a88b1a225450c9f88fa7a31c679060752857109994220d610b127d9504196252828449b2a294d748413e20cd30e328427a6783e96219e4e92228eaa87189d5c440cae8b718e52d014d5130c10da30657c4fc6da6633c9509510f3442ce878ae9ce15d3454748c6b868a5e1423046b8679a299a7a25e23e1a2918c34f55510f12f10f1628d91f57c288aa88b18613e2c4c120223e6890e12a2665899e04f99e3e85891648a6a07d27c3a93304f962a38c30ef0589dea38aa89f47c28ccf3444cc1d4e304b8ea5889f304304d7484f5))))))))
(br 139
(br 140
(br 143
(k 9 16 0x5bccc8c8ac60b757ccc861ac6ba8baab61a63ac818bb0b7664a38c959c3cc28eb3a5a14aba84056734d815142c49eada1752daa4852c525675b4eb2fc9694727e52c5b9ae27ea78b6a7648415e4fd4f0a507b2744c9ae2766184fd4f29675a7a1e60fa162b68a53aca38b70a51d69d8d709930d391472ce4fcf55c42644e8f513d2c42640af51d392c46486ba022056d06b8c71a6b689c95e30c4e4eb1814f45ca5a16d3029eaea2462fca582ecd10c11322e4814f41d69196217b64d471930c12fc54d3d3245b45d55b4ec35cb751432432c2cd0314e1825d9ae2ea1e2b68b69924f4eb0992da254648b6a8e4f4af18d14b4f4b9064b2627a9da8aa4b120bf58cb38b12a4608b70a534c4e840c810e0902588a959c3acd109c8b72c4808d11863c89d8d116ea586897ea289d96717e51d49040a92978b989790252c52d4714a14a5aca7895a8a29ea3ace29e5ba5a0b90a90b92c44e976408c11a25c43ad390d10d13ac529e61d63cc9c98609d182408a5ae21824c9ae9eaca2da0bb5c4a50bb1d6408731a605d9ea322a29821824c89c94a202b882ed712a46892a1ae2bc404f51453442046897212a528294409322762766b8eb2a42950116eb88f21de28a3047a84497240868a8e13a344d099228e34452cc9404644a50b30bb18a548c91a20c2808f55c435cb721c0c930d630e71ae9d8529d627e1d652852a763e8698bb1d65c88193b0b93ad4f4840aa2e4bb0b91ec658294bb1a6a284b8af0cf40cf507795e2ed3b17f1234ac7984ad3b2944b5710b914a9c87384093e2ac5b487324eb2c54d)
(br 128
(br 97
(k 7 14 0x17528a15ec08610d23d581246226b6864a9a043992b6a7a0d2a2823cc92825f84592111e27c978961825b93a13a5c45989716e30479034992628275712421c413d2fa90890a9a514c91a43c8952944f4b51651391395956d1652942946905794a4a8595391654ed8113b13d40d4506792a504f504e54714e2756d1ea514304c952499)
(br 163
(k 8 14 0x1334852732c6384b9b65288195e1453cc818db26c698698db58c2c6b2850cdb5f45c54d1270af4e56d1035154f08b0b532c698db083a062566d89991e1b66595e9d814a32cc736c21c5585599e36d030b510e2ac5b93f07d33c5f9a659d4d24e0fa9c8cf27a1642c5431692da09f535210d14e41329cb0211e9e8ea1e640c9d14d314af44c2dc36cbf08932c60865a860ab2245398e2066786dace7a836c1325595e8988308326c2965a8af32c132578a50af2745f85796a52cf326613a0f220caf0b52644f4c140cd7)
(k 9 17 0x40c8984f87a95e1766385799e15e53a8611615e7a87b0db26453850cbb21c59167067167274bb0992bc59cbe94d4842ec95294192c087989b51422c264c71765298a2ae0bb1845a89d15e14e2ec85294256608b13d416e4287526c1e6578cb1b631c5b8cf44cb30cb2662666d899a961ec264cf0a52ec20c6d94b29cd70a734229c899766485398204b274b316a03b9924e95e1661ec539621b629a12c2bcdb1d415e3a99219260c539231b633c8b12f1762cc678af5f49b0a096129264864a9a29ab58b594d5c4174224c95f49f09d08310a27414e2ec6121cc90f224258834999224a519929a0c914a4e8b527a2c5711711b4294584c905794abea4208f26c579a2da8aa1621660992bc6913919289b021326b92705791e21c325271360db44c6496614e2ecd75b41824a822458a82939210f31b6959ea1952ea3e848c899322244e4db19215e0c921d27274524d7162b68a593b13a092a09213d42907507d0ba23c23cdb2c42bcc913d3041b412729cc95248910a0a0a464d85895e2ce648d71213d49d155890e719e32c698484bb0db15b40c5995e2066789e8db166658d34ec34c9b047895162664a55142545243e879a8a648be965282484a516e9384ad4d06929a2dc2dd412540c2a0ae2282368608609921664ca92484f525c2ac2cc9e95e15e29c999b62466786d9a60b48fa59c594c0a8656caf53c16f1dc9995e13b524a758c48c48caf0639368182bcb33cc658c289524252a4e1961a66783e8851966382c8cf0d31e636c7d27a57a26112294282899920a52d4a4932113324998a71321e46d95e1b61965286494e638ca9826b8538db2822944e8b114916e36c9512f162b896907958452565060afa9084a857ade22c608c70cf56d4d3d573)))
(br 153
(k 9 17 0xb1029cc14f449cb15d47886493d27e51d6d6642a40892a52d514698969e22bcb1b022ea4ec4ecc90c5206909731eab08408f109914a15e34cb18f11471856d4e433d750f15842a5211530ef29456cab94b16133d130cf26c16a12a2cc9d09d29c3aada314c302949f15e08154cb114eb69d6064adaa99470f1264d70bb1ae3ad494b45cc43d5b31622662852ace1764d89d9860af2ec5acd10b113a294c93ac57d430484a923c4e85390a1363c89935d3d5c450ca91022946b8995c45c8d118213a35d8104e8bb344699630db2ce60844c9d08134d815141e416e548c1204ccac22da51c2046d89d17f51d710789522e24090d10d2c4a506ba96304a9ac2081585451c11625c8618810bf1b64f4618be58c5fd476052d16d302172cc8344af3325886d8d31aeb19610d33c5390d10793424f48117e24ea38a28539a23047a9b6a4aca0d31e227545089a8a2bcd10f1139345651821a2b8852a421e21922944a858c4e94e548ca982152678214bb14e5ca42b084a9750891a13044c8c91767a84eada2cea28b28538d3182bf92718a6d81e5212e5495f418234c578fa15e5293d0c151433a9d84da4e24e578b3864aa62cceb5d4152ba9631a615257ada081304f50579a20fa6491316e24e4f8578b71ce34c65962058a06658659ce3cc8f0c315e3d495058a56254b19660ab44c4f9ae05789f40cc90af51c4b84f94a2dcbf27419257813e529131ae3384295e548529451324e84c9a61ce2bcc131458c5f84789d0f52fc274a532458ca916d13b58cb109e93a059274c91472a45895e15e6985847a87aa8a9397f2a64f4c12ec27427432c672a4136a38d71065784e9762da2262bd8128a6885796d13f15eb89752c42bcd333d41)
(br 163
(br 103
(k 7 11 0x2860c71e29d8991726184194312135cbb0a797630c578f548c0f632c4d95e31c5da260b144c9094b28a090906898ef4ec314a2a5a698528c30991524789753d672425c91314a24257a0e034d134e5671f451447845a9e2264198a11e274b12bca7a42418f507b17610669a2611693a8611e09094a5498a65820ca511e2424f85295e27444c9935d03)
(k 9 18 0x7796d0c340c798ab8d350c21ea18c929430d671410af206908c135c6254501d422cf32bc4fa861167789d85793b50c50cb934c1e6578b72060ee818f124e5a49095e6d8b794b14140cd30bf1b634d4504d90f34ca18bf1de9c8fa14f40c505570af49c9c996091a4e578cb0ef4ed0d09717e16336c36d132bc36ccb24e15e36d0f0af07a95e0951d441ada658659561064fa0621e1b64196e1132bc5593b3bc8f2c429e48c9596327650c32c1623e9432bca2a266988f18e16233a30c8f05cafa4b4578cb48444d3d0870d32bc2c49f09d27a63a8613622657826caf34c87ace8182468995e12e4d93708f32c1f444c8f1dc4389ea9e08f4f50f0af0d11d45289b12a43c58d4321a5f9e60fa4dc8692b04f4a515ea789e15e15e558a52fc2fd0f0348b11635b4af1131f42bd3b07d5142a49685892a504648893d4254c323cdb05493a26c458db0559161064489b13c2bc3f14313b17290827a0616316e5486093a2ad1312d1822bcdb23c15e8997e6b97613d2964846b89706188735cbb1629d8b19490c34eca292d0b1a7641841a7e12e31d4b36c25a6da561b630ccb1450af16eb39430439722c4b3a766981d5611675b459c59d7d4e44e493aca0b16754548c10f50d272da27aa78f50b151449c458485272bc49d6f13d43c4b54b0bb28652d6323c8686d8b989e1b6579ae7994e0579721a640d9528ad08a29395f451428254a72b28818578a69824b5a1081a9a4b4f105296340c6592d484305450f15f40fa4e56516515e52a82cc8698c112b59c58ca2927534061325451826d8254610a936d391652fc0a932cdb182a08548c917290ac210e48479a920a08f15f4818a0aca14f4e54d27a1623c52d12d484a532ab8832d411630a950469a722e49d834d452924085ad454f435cb29e20c25c52d0a7a7a2e521604c5))
(br 158
(k 9 17 0xd31e619236c324ab16e34cb11961362945c8eb15e59809e75ae61d640843a1e2dc638af10f25cc51410a9484514c135c0e2599966491e5c41e4b327435c830eb097162c58d73cc2747393b50c2dc588c91d42826b84e91e13a649123023cc3cd650d75c43a8971060872a4c93142c416e58ae29c8658649d61567984b89d15e4e4b311216e2a4609ae0a93ac5b893982152578c71a625cc55bc4308311e759231961d6899433245984b84b9d643cf308121e13b1e66594a2dc3ac4e8af1a4a28b923c2bd430712cc2bca5324b104e86930264875875962798ea0b22c443c8f1e6448658408a913a25c8f17e2bc40d0f0af3cc4844089930cc556c34c4ecc90c11a2302409213cc1e6b2a86121102798b6992d08b9a722be594d70b310f10f2cd810a496660847a721826b84ed814842bc2cceb2c43029c92121eb3b122964fc57943050ca9484d7186059ade6ba76b894e2261a25152321e1c4909412e20832e4659022dc1a62cc274832c42b650d3b226b89212825284842062e87913644c812a4484b935ccf093a462bd232da919672daa09692ca5c448d6b1aecf8db0eb514b13246d91e1642ce4e9a21924484a8b12cc514c116b35c5cb121d628a478c51ae34cb70b882a4af4842a8549122e4594b167ca505786914a909570b914a3245acf349c55c23c5ca42758609892caa292e1712da14e529922545c8d718261852816252a4e55d2f12f1822a86b96712f4ec4597212d5c42a834b022ae4b4b91824786246093b2a648c0f56523d4505489e1065986892a35ccf05517253c36d3b0b91a439854841962528c30c135d0f204bb)
(k 9 18 0x282b985b96236c35c24e6ba8a4b4699712049784597e25648c36c4fa26106106639232045cc6d90f3cc3ac2ac6d9522041028998e1625788613214ab988134d6f043d2b25e49c918758db4b48112d5cc5cc184b91329c94e19628a5396f08343c970810811522e5131820692043b8b94bc4bc970c10c1204db0c12fcbb05921a524b09710f2264a098605d96629a4bd0f1ae9d94b06989697632c8109697652852a721766ba261075042c477a7227669a4615208b50cb115e30c50cbf17654c53c515390972fca18478b597e93a061454b4d30cb0a1ad640cb11a630d3b02ecd730d2f14309c85da8ac19912ea24eb3b36272c694b48c27c5a8af18d2c44c896afe4e44e5710d71562044d8bb2a42ecd144d6533c1ce81897a56226256418b92bc2426585b816c3391e5981748f30c30caf10675857a062fcc909695e504a59450af40cf30598cb39c2bcf343c4bc30c40a5a102b8ae2978d1534a793709691e53d1312750c87097186204950b28b34eca78979890b325c39d0f534294a7ad25881829790ea48bf1230af0a54bc5faaea08324bf09397e255892ce22625c8f044cb123c11e50c59962c896720461a8a0972cc478afa8615ea492d29e2fa978978b95345fa425d85985292715e65814a8196230c5f92313b25a5c5210c34bc4b5132ec21e96823c4b8c32ed3b0bb4bc918ce11324e4b4879761132c5711323a80812ec59a7644c23d031869682bd2148c8333d5b))))))
(br 156
(br 92
(k 9 18 0x2eca4a8e438c90578f729ca119e9e821a2a5a1284610c911f5248914945410e4884495d2c60b250a4611f48d1516ec883485548f95e15e5b86491f2ec6d0ef16e868b6a8e4f42ec69aba5885d88f8eb12c23e5f844a26918259473dc15e919621ee3ac579033243dcb734414e918898d751c264c506043aca94f468585292a3844d8127a4dd2324434cc294a1525b816e54ae630c30e34d3751c15229c611b5610a906725a5d8af1373ac58c439ee15e4c8b73442860fc5d85a51323ea38da2942ec22c3e9a6ae962b29211372ca2568a8244684a152c678f219e21cd10c532217668886a669785386122a1ae5da4213e099184cf0bb2241a2b0955594434c898a898958d316315222c29c4d88316e22cd310e324a11132ec292434ab13e2642ac8728a1929792210a264579a2226909eebe88f87b91351c4f42aca948c4f4c903c82945b9ee3481a4bb35d3d06906923e5d8c21ee2bc4d857a7a6482bcc91a662a420bb28a7b84c99e68810a2a8796843d8610791a44c94224225e1d626c508d22ac4c95e2cc2bc20d2134c1f4185212ec488b392113b44c9b834c48a3ec8aba0ef2bca38a50a534d0d0af344b1534226a391f0aaa3e3422428f8c25386844c922678a58a10d12ec978698399424388fa428a834c5d99e1766891f0bb1a240c4890e16e3c81dcd152c34c5da5e1a22d41ec912fc890a1855887132c88911166984ac7d29e50c8f95e2d2644958a6a3e5d8758d31de8686988b0912ed552c535)
(br 128
(br 87
(k 9 17 0x1892e6b28b993751ca78b99352d2aa9610690bf29e35a6856105b1a4a4ac66241a446aaa0eeb2a6a26a3454d0954f4390f70f75ac9e8b5a5e2588193d1561a45f46192a91895846a9e4f453c77165176898479431969d8d736c25433d4f28e11351d6527a226144a0833c951a56108f8ee2e6898539ae53d5517328629e50c644cf5f429ebeac21375958508d0bb1dd5558dbd2440772545110312a1449109b0cf096b985f91330c4f489a8e13623ca787736c36c9e94e4c8a381d42a89144d4d286554b493d095132a796213236cd70552841ae9e87d2d2162678a38ee0cf51c9511a3142a82493d0b71dc2a94213233c6281b499254c309517d36c9a88d19e27a2592234b020693dc9788717e1ee21c5f84c87217e558b151c3dc81851cf314740c9d87227a95b122062ac1a45252f12d7d147113156c28a1b5a3442fd032fa2062ad4d48c23c4bc4f43b8ea35c991621542cc4890a21a1542c885284db0db077644be881a46a0ada12208b5045927a484588282a78b24ec3146b8d22c40d2a794217d1a4488a6b420d2588488595045567c2cc9903494e534a08539321961564c99e2826284d4a7069314a10690fa2444a962b98678679961a11e4c509529c244a08791326d834845a0636c1dcb48f258a8e0a717e20c9114219e3c94130ca5)
(k 9 17 0x35c6d8ab06d9134fc36c8b2fc284528a730c49c49c4ccab39c14a738c3226458618e743c2cc26e44867a4e29c8b0e643c999ae14226c504a50912da13627d651e433c61867ac62c626cd71634ec1424ecd74fc430cf07917e448c09320ba294b122d032d47b8254910c343cab84dc58b1e534154a522429433c879620ba36c439132442c4bf1a40da224254528ce1f86d826d452255d0694bc5a91311e2444d9122a84a9a212b4ec1222dd5d0aa939132c410e34986c38528870438b519c891a208922cb16642ac47cb114e19e4d867a761226b8a09350d71a140c89097a6a3486bb12136688689352c455093ada1226b84596d16e8984a8b1136a2aba12f244818db30d6302822c8488d218423ea69125285290e11614a5884a93e8987e26c2946d4488d22c42c4d113b4bc550b10b296216234a8aae9ee5d83c8a507918728e52a8a23e6193f1ee14317e47d031b651563093a06a78448991653dc224cb13d2563dc4349b284678bf8cb47c2d44a836c79264224a10bb13636c558a158d0344c26436c4d8bb40ca485d8818a736c2ec6da92448bfa3e32c49c2ac6d9326241e46918914e9e89b284d731c2062845151f12b23e9d98653c1472d4244b140c1f4244892ac1f4a10488c30c4244851424a8588d212219e4c8a110e0cf2c4508ba1122649f18e26a5f85f89f0c32ad231b6c08558db0a104c89b114ab48c81ada0fa0fa5096e14727c638b71032766789aa3e2ca5f84d4cf30d4544cd3))
(br 120
(k 8 14 0x5c5131991b4ae96129214e524284b10a0a9e206a282bd0335d370ef29e49c9d82bcdb5b458a861220b2628a10ea3422765d9120bf5b4b144d4703394e14214e4885393e2dcd30db2d458c9d97627658a6612255428547314448a397e0d3624a3962b6834d471232c5451452aad08b70b10b122457a6a062942348b10b10c7225352945b444c3cc5f8d75b47716d51428457489294244d15951f0578599ae4ed1f2c21a677817ea385d1374bc91524cf)
(br 104
(k 9 16 0xb14544489a8c733c30cbb1ee05510330c27cf70a74ecbb0db2062064ac6da9e0ee3bd3b0f744c3dd5316533c286b8a7a57864973165624508b99521765587b9de29c4548f8ef14e619d619e1ee4b49d97611f44cb50b51766252716330c2d427c478a72ec29cc30a72aceb08a88a93d3243dd4714747c750650ee0ee1c83aa4e1641d53d2ec2cab88978ee49c9e89529c47ccf2bdd12440ab3bc4f415236d4f2ec47cb140c53ccf2bc206a78914b432cf70999b61967b8558c33bc81a7615e47c2861b6819622dd3d18e25a2068f8af1b65d84dcaf4cc2445a8bb05d2bc6399e04c95e4d8911712ec244a90b114d4f4953dd1303dc4c89e9923a95e1842a6434aa86d1060ea9e95e588a38ee26caf10e47c6388f09527cbb0ef15f2465544195e4dc558578992445894e13215e588bb0b8a7a2c5474b43dc893ad8109e94e2ec142b1a66136678658659672ecf70438772ec4f8ef0bb33c5086784397681a2609b17620667a266381767b8b344c6d8ef4ec12b2444f52d2ec5098614725a5384f4c73dc1527ba661ee8a85c4f725e5d9d61331d4099ae2258a1a4e254978ea7b849c3b92221444d652ec12a4dc7509921a7b99e12f3dc5090d28624644ca39432069383dca1a26b28a0a66286679622fa2fa3b8b1137594434cf3125a515040c8f1424cd27091ace618919d60552c43dc5744c2ec678a72cc595434f4af5b444c33d270a3ac65d8c704f91308926cbb3dc40c19cbb30c3dc548bb3ad45)
(k 9 20 0x2d20af05b8d2aa9623dc8a81dcb14d41629eb12c08c50790690f70aa0eb29c690d315e2d4754f415e9e96230a62b02b8829e2c8349ae1e48981e48b11f31c1e4af3157103ac834f41069e95e4d4b1294a10a48292b8922505150909131b63a942266b08284c54f40a11dc9e8b892262a3e0aa0aa3e9625788f9120550911b41dc9127ab88ea20c3e8a515527a48424515234af0c222413d174af048a7a4ccdb0db26a4f48703e95e295210af19ca10db2c4a70a70418ee06d23c3b8588e655853c773ccaf09389e94e14ea795e2c411e5795615e529b67b82acf707715614924490a7a0f73158d09e98ac184acf7141242b08ea5785385384f491524584c50538ee1f4a12bc44a8e0d2154b122c2445089e85295e5044f5610a50ef30c91314122629121b611e27c8b08f0f26584496e31c27a4787d1212aa524a10c5584af3dc27c03b98a619422642ac91106234af16612244a3e1425548f845b0a4f457962758528434a51041133dc4288d1563083090d51c32d3d58417eb08538478ee1f44d8ea087104c517147c435150369334ac29455a2647cae84b45d434890b88629e92214e27a529611161b442a4226a13e3688f1131ee458aea1a4f4b10538bf13d12f1dc5f8830c51f4af0bf26c4549f2443ac89524bb32451c9e8348eb314468f706d94e1366288505d14e28e8aa8a50846810e9e942308184459422143698ac086294a0c20f308336c6129c4d84188f14e26cbb0b98f752450a2a082629220b09ee309155043dcb08b88349762ba7b9614f413323e578b099e0827bb1a29e2ce284648b72bc53c2ed131712aa758a799e348a54f58122a041604a096131521162224a9)))))
(br 164
(br 100
(br 92
(k 5 8 0x14d1763dd2113486b1a08b2ec5385f8ab14229cf74f42bc5d8f745414f0ee9093d534484a114d584c5)
(br 122
(k 7 14 0x14e05fa163a8489764cd8d0911762a4f70c11a25048926a18935c478b33044c94e14e4688515222407523c2e9222a4468609665d8398a991e4ccf74f41561124f976156638790a09764283c95e0ea3dc3c93208f1362ac890891f45747530501)
(k 9 18 0x23ec497535a5f49d0eb266398bb2ea0ee9694f2064eae23624490d15518aa08b095d30a5f5a10af94b23eb8850a6a5d4ae941454624cc9413421aec295d2769e83ac23e959ae1ee7793a14b4ac99a2a22a36c30cbf1eed08176a99693265aca5b429e8ba82fc53b8a584275a108b2ed3d09e9d67b84f48f8f3304b08d12244acc981826ba969da2ac497d09d14e13a5f8808d71761765989149c1b66b9694542eceb04f93a2065f9150ee1e45d9869aa8a1a5060ae2674c482587724e4893a28acc9694d458d0d2423e827440c5d90e13a6d93d11f20e4f46d98e13e5f9863dca788191f081a9e50c8fac62b647c54cf74b42fc6da6e1b62fd330ada3636d3d0baa6e4048691f0f71b647c80a6a40c234a9a661375d45058d4f46245051503b88214268afa535214ecaf0db13625a5f93d09d2447ba8a2164f44f4274ef17e8d86d8bf4cc2a50309d0244a74f45d09d27a45429e3a94e6d89098a1323141cc9d2fcaf1011121128a89090127a5385393a639ae22a13759d1f0bb4d42bc508549763144e8459129e85d832ca087d1044f93a3152114f17611225aa791e166778af36c0ef20c4795e31c4f865a3e0733bc3bc832ac47cbb3dceb604244b882fc412c204130d711a2082a093a03a8825084cc658ea47c7b922266a0b42176504312559d6448548812e262836ca58a10a13447ba564ec9992726e8a84ccd70bf0174bb5a48713a1e44da4e2821e4c313324e57a020f21224541e5012bc6289391213324e579ee27617e938c32ec54a1a17531ae0896b8a14b35c7582fd2d22c7b87595e49da11276b40d2204508b88ea174689220854b5810b31e454cb98559ee29c59952c485d9a12ba342548628a91762758d2d2605414f56d)))
(br 128
(k 9 14 0x11b21c4ecf72bc5fb02276b68438a58870af4bc5d8bf5b4d70579322ec4f4c10bb224489ea25e17e4bc67a36a284545b53d35c1aeb8a8a2e2256c49ea1423043d5215f412a7aa822e829c7b18640c5595e4885398e2766986896a2760694845f85f9374f5810d72ce2fc7b84ea427a89e9861ea15e7b8bf49c4b10318e30c43895867a4e5f89393b156282998d33dd6d0688911ee5587b94225c284a713d3041aeb68488cf30c939412d45d51c1964ac5f865a1a93832cf70f76243dc9527a9d82852753c5d430c9535c2546884c9221a42ea81827c9d19e31d4b0bf4ccd708197e3dcaf60410e2ce52cc31eec092715e3e86586b85da1640c558f71a6cf8b38d72fc20e33c95afa25eaf83ba96344274bf30d450b389397e4cc9f09f10e30c30c690999864c94e1ae1ae4885f9320fa609561322c68192b15750c5f5332bc264304950f2599ea9a84c96d03cada9d82fc979862ac9129e16f53c1a4cb28613553c58d376044bd6d0a1ada4ac284cb0658d219653ca1132c08b685099659a7657818e5389e94225e5d8cb30d4503993a1e42bc851e217e4488b0b4b0214e9e9450832acc70a13041332241ed45274bb0bf1762365793f0bb11226c9e8bf4dc30c5da5e14e2ec234af4cc9135c17e5d84a9562bc598558448af124d11351e40751ccb315614f274bf1123dc993d4db)
(br 120
(k 8 14 0x951812da2442ce204bb2258d14218208159cbb16630c186a39412fc4cca787336c9d05a9d6096488639ea216938f551c8f85d8d72542cc579b61dea58858f52b647d2f1271ea23e4f8c32fc9d04a912089274bf33c5145f85d9ae4dc4bc20cdb0db274304bf3d41ae4899e26658d1f595350504a92743a8a11020a3952c49411027a8c68fa29a5f47a83ac1ecd717ea397d1ea4e8d29085c48117e484b5843921534b297d314186514a087516449c890409370d31769a90e0874d4d704d48321d4759c3146086192231c5f85f8ba23eb6a961813ac16693895ae2b68c312b0a917c4dd6735c15253a8a15e5d84cd811d40ee57a766d84e86948515)
(k 9 17 0x35c2ecc689d1a462829c5d89f27410433c7a8d21473d423c690a735c29c9f274a90eabe8275470f51470af9ea5da7a29c1ec29cf52748a86b8f50af94707b91e7a9763043d4cb634692a42747913d027653a7a2063cd47304678b33d48113b1f58901dc97204548850f20bb2047b827c813158d057cbb19e35c814f42ec6453d342b5821c3c9023dc34afa5c83a8c48be8a9274810f714729c1d428e3aa9a4e85aafa3491518a29a5c9420bb26615644a6a4f46847ba8e20436c6053b04eb026b92704e93d604eb2a4b6a820ccace18151c156a38993d5710a28f55c48104081fada3c9424e82cc488812754d08f0409ea2454d224264c484885394247c79ae21661721868f9761eab88a120432cb583cd6b2cd2b0cb0759424186188f17679861a3e08f23ea793740c5a45c481a5ab3a8e2ec41857a56c985a4f51d44ad3b08f2761665db023022da799421712cd4514528228eb8ace152112508810c32649136d3d2fa1b605493aa0b1a1d42a53d04f547276166beb12504f501eea087b13e248392747d1729083dc8125636c2e4910811eea38b58959b63dc9913d16d16d3aca2a5627a5cd3b16b28e8fae217329695893ace28e4785b49e9b6598b595f47d8904f4eb31a1b69d89d912c0a828a8aa8a928a1ea5543d4890f21545a47d1451521e57127417e4e8f515e30ca29220bf1ee4c8bb04a892245550f516a244890f51222bca960433c759720911d6999271b124e5a46c5333d4176a18a5a6658c47cf30bf30d455943d4604a11720cf3d4b323e9e89383e899122758508bb30c5a43b927186a285f8eb2e5154d4d1))))
(br 128
(br 100
(br 180
(k 8 18 0x8913a1e57d08931c2bab68a110a2255d0595c4f50595145282742947a98e2c8c22ce2cc6248f114234b89a29e88193b654b08ae9713322e2c092f13b51555031cd13d452a9a0db53c6b91327e2269b927434031294a28e209d1f42745790a23c4bc9f0af234294514bb15e14a9e8a28af4bd991645b41cecca8a368215950bb5b432c81a8a3d4224c70cb1b640c4287a8e2579a20b3a8a30c22cf52ed5d03e95e86a820a14f4ae93f09e89718e08a578d213f5547d5c42857d13b5342e6938b08555734fd13157534b382064da4ea184d8aaa269b840c6dac29db2a14f2c2a681857115e2853d29521)
(br 196
(k 8 14 0x1b62c5351355d489ae20b15745c4ae8fa226ba88565409d98255d351f46f49a8c2b08638af1762242bc938d727442ada256362b6a9a4545c41a56d10a9e82bd611735c4a5855d13050a2659c6b857a769e91f13b2e6b0b2a908ad82ed2144c5cca59ae14b14f2bd1313a55c2ac538c30a72ec29e5793ab182754b15e6ba6a09d36c4d4a795b29a5b436d611575548195e20655ca5a2615e14e909ae9db0215e214206578214d10b15752711a2254123e2ba11a24a565349d84c87d162302448c091a9a83a935045a7a4c889304f5)
(k 9 19 0xa78a52062c2176a78b1aaac095d0afb0215f6050323e39cbea8a14a9e8a78b0a8a06d605553d53534215b2ba514b0a7a45595087842a5e554c784b95d39cc097311315e30c274d74cd3d21a13d4cc2aa9fa9e1131dd631432aa4f4c30a73026b82a8588fa1b44693d3d4a2a6ab8811326613693b2a6844fd4f5547d143604be824eaa8fa50cad835d81176a79614d410ab094a14a14a35d954f521024e4491340c5d4818fa21449c589ceca85d89d1670bf2eca7a062ba42881ac21ae73a8a2ea17c459450e7206be96129436c0fa588be8ea584af1122b6112ae9712c25f4bb0819121124298e7aa8209b976ae98e274aa8af1a255d3d654869ad60429455c15e99937435812ba3d4a2a9a27acc81ee9d94a28a2948d0a52bc6b846a264f432c44c7d28a55c81a4e18e2ec4f8af332304f50f511a27a578b113a16f13d55d3b2ea23ea694b2945849b91f51436c5f8af35c2bca2a26c0a6a22608a9e9450d745436b421360853d43d46106135c39c654611eaa2852863a8a3c89991b15b4bc57a7608daba7a88d30415e998c713ac0a7a2da604aaa1a3021f44acc083b981294304d71814f53b02791a27413d3f44c2ec2ec8b1ee264578539822c4f511f0ababeb0a8a9aae213f1eeb08d127a08d5845c53d157534af0af1ee0732bc1f4c113a6baee27a1610db2bd814ec50caab2a2e2534a530c27e342a193d654528ab8a5584bea4e0775844ccb08aaa6e4ed8115713ad08ab89dac2b883dd812c213f55ca553413d350a506929aaba7a89a422ce132224f50854f4618579ae27a8986388193a1b4294a29961ee7a8be9760991f4af49c32c22c479762dc2764b95626425e3b9350bb1568188b11e1b49d07396614a8189d16e2acc71841570b759c9d1131aeaa94d2763e846afa04c95ebe9753d41ea5888d5742aa56c46893ace5759d10aa285785782a8578da389622b64e8855b449505c9)))
(br 180
(k 8 15 0x3d40fab88a548433a1f5951ea242529625b48691505092f5c4274b1182a280d74354d6840c113a254f53029e87aa561f58928a4540db2ec2dcf5254344cb0f513a638bf0db13b34cb1020c4ab3e46cbb09516e63889a1a52a824480552855d13a10a5285b81c8a1162c49a114a4a82852b25eb88254a10d725e4ac89ae25b4af0b10b75c4c14f41868a81b64ea7a1ea5885894ab889551444d3f15e4bc2dc274f515e9e82dd3d13d3d58908f5f44f54d2842844d942638bb17e17e2aa1cca136c2e82e8b72543cb2a29a5f45093d0f252844d5516e1eac487a8af0b74fc93867a76ca8578578f536d3d09d96ea686793d1765296212f0db4fc5cca1a8e20644d3729a4ec275616544fc478b713a7a87aa9e60a4229a4ac4484494a09e6092743469)
(k 9 22 0x30c7a84cc40d45294b58c094f28a6dae25f41b6b8a2a28614ea78529ae165295130971ee2bc29c9d3d447d4514f0db35c4cc578b18ee8994513d28653cf507bb2642d1f6043023dc588791f45a9429a85c436d650db294af17511310a17e938579aeb292214aa28918db39c17e918db28a0fa5153505926a52a0613a175274bf02493a4b83e9621626786d9ee067a4e2fd730cf25c99899986579eaa08a7850a2623c6b8688d70d12444aa4e1ea2c82c64890335c2753d53cb98f50f5554b091f07b9eab3840d5d296a38aa8d729eb184f8b716213e458ae9762d51314b21e226aea7612aabb0219693a6a13f35c1815754d27e89a1a1ae585150478b6a06938b1a261a24884e9ae2543442744582489d2dc953d4674254575353d4b15040af09b1861a27a81ea2ca3657a4635d810b69b6959274f41825389d05f93a21e538f73d46786113d23e53c23e5f845a9e4ed630558b316ab190f1162bcd70af0af40c4b8ab93a12ea58559ee7a89d94f2fa0ee5a88b063a9e51d031ee13e33c5fa962bd136053514d4340f72b6918e71aeb683e8d736c17e429221229a84e8275352fc275271ee0f148c48ca394f1eeb193d0f31472ad27256579eaa0932c4921)))
(br 120
(k 8 15 0x11327e51c5c4db25e0f510e4e8894d41b4b105885da2696a8213a1ea1d68f84ea2633d2d09693aa08999122c4991354549084c82ce44a8242caa92a28e4091f2e213a28440d6110759c3e8a12447a8a095b216aa91f2253503ad2b2764491f4549084d47984b5672ec224b151c3d4b08b3a5a41d0b0b0a0e6789a9454541ea41c9d1624552106ba5a484a28aa9451ea9aa3e12d2ec58a2654b121375944ad3b13734c276322224a54ac455810b29d69b8779375142ec4a8bf16228a19e6b92b6450701f49d1a467859d8145444ac215e17628e5890b1f55502ed650bb27444844962a384194317e2ec87a1616213a5f99e7aa6a0bb1528a88aa8e2c43d4cf5041ea2c54719e42c8a811ca11610ab93a3897630a26eb0a2a17e13a41ca142c4dccf0f52c45348a98953c6948569)
(br 144
(br 180
(k 9 23 0x2e218e1dc750c315e619434f4698639061967994e3480db1d5470f332c690751e6ad9620d710718e3a863a7a34820c692c50b09bac24d4b884ea7a8a9420659e6508d70f233c4e94a2ecc8832c690ea0af07d36c33c175476549a8d20db2fc5785da7a0d2658cf3d413d20c792943d49f2c4710a70af4542bd3d14a3d45903ca2a4f45287505501e976274508899e6349624081b67a8f313e1f4b122a6883d4b1053c409762ae29c9d14f2c41d4a151c2ae8394f42c690f307994e4e87512a2c453cbb4f4c10a18831470b3234f513e3cca707129411eb08758d74f4a7828ec688a13aca8e21712bc234348a790ea389e96e0ee4f9ea0b395e9e94a18928e5785794a10247ab65d81a40e29e9ea5d8ca81a55712a7a8114cb13e52a8e58813a478b144c2ec52a7a8584e83489d2066b99105d8a096644ca54f44f99e26e8a95214f20e554a704dd4717e41c7d09d56cbb22a4f44d42bc58861957274c18859375bc4b55b0eb08f31c8d8af4f5810eb15e29cc284fd0730a85b2a09d4f5152840a70e64ea7a26e53cbb1422c4a51070b192729ea383094a5384b49da163a81a43a8610beaae4ea2613a528654690fa9b9760871429a8858a735a14e295351a53d5842bc1f4b111342c2c4bb19d4549e9a2648286a397d15ec68408758579ae348c94f451c23c35d4f13e25e4ed0b6346355b08f15e2fd3d2ec17e5d8af0f28a87a8204bb28ec69150bb4f40f25353d20c4549f33c34c2ec458d34d4968698bb6742ec85aaa26a1f48a836aaa578418bb4f45554d2c4b9)
(br 100
(k 9 17 0x47c9998125a0b92c44ea6a246c68a6afa2065cc4d5810f722a1629a95b6757511507d5057108d083840cd16054114f29c3492727458858c899032744292728410441c4d94228641c8f9860ee06941ca13ac40cd10692d650d276542ec538b10971b44284d98a5caaa10720699840d3328ea6841d954fc3dca3a9e133206ca97350c2957105f14e50d3558444c44c5841cc31cd7285951a45bc5bd131765282821a49d60465454cada2a534a110a2ce28445941294eb08b14a55451caf95b2aa14aa695e32c554e749c274508bb12e282528d10d2a78578538792344b4bb0628bb53465561214b94f426ea69572c221456ca14f58123e2c23e85c53d282534aa829caf0af46c42c8b604152274b0b021dd3b09d14e3e9ae13b5341062e229c590c72853b4f42769eac252877877a8647c2748d88b0b8942584c135cc30be9ee1ae57972039c696553d13d574ce89aac25f52717104546914ab88b91235353d0b911f17226c4f306aa860599584455371030af14a9e99d504574a694107d142aa862ac23065f42c53515f5343154113d275810b9455073ac1eebe814abeb064e8c184fd99654d0865431d0760c2757d6045f45f49b2e555161534584468b94d413caba7a147674555812b617d56cd127a0b252a8289b92175274b091f2822ba23ec296114d2ba0eb23cabac224e5084e8a1057a76539ae17630d1f0b1306306b0a269eb2a0eb3dc11527567142584ada0e0f7584a68b128289840835caf0d71a435d4f10223c9d0592145881d62cace1862ccaf11e4687b88f1622741ee3495e29e1ae27653caf1a4a72853d03cc618eb4f5732be27aa592d1875751f60589)
(k 8 16 0xc227444d9d04b513584690af0a11ae41850448c65a762dcaf2ec7786b91309b51ccf14f11e20627420ca735c0b3ac247a4657cbb0a70af20ca11a53d051c5d8b29e84ea6a09d1ee419423451f12d16127412323c4695f08d2cc2351f2ec4e8918478a120ca70b714e2044e9ae9e8b13d44bc33c53a4635c1767a94a2aa44d474f44f52d10345425cb11a444c9e8f52040fa1769eaaa9a89e94326649cad85bade5ac4d56368415e5d8cf23e1761ce15457b0a589a102052d15e5d8cf16214a73b1a12e2144f84097635cc55340f52ed555f4b9)))
(br 100
(k 9 23 0x40d6714722609f51c5f92f2262c82455b23cbb16d11328ecc895ae2628196b3a562e25b4345670ee225130ab13e2fcf502047111289889ab6479ee0ce8a929e479ee33262853cf75bd610c51122265d87bb3231a184608a9b32b0a6617e17e3b8830459272fc4f91225eb78b480bb675131f4605550af50c6750351c51d6f2c459c554f50af2aa8982aa589ea1ea53c2bd132b6ce84eac23e8cca867b87b840c9d5843dd5516299a6a2260e753c4bd3b15b44cbb09717628e5798a25e15e58ade17e36c588bb4cc6043022345295e11a65a7614ab683b8af19615432ca5055605130cc95e15ec08a51f444c9693b244f74341a22a4b106127444859c9d1122cc2c420c9d0a91c44688915b53c6bb02208388890bb1062ac5988912726c618d71059501c4d11366884b9d61cc5988b2ba2ec448c11d430962182408f710a15e26c8d1327a859c590af2365988b08f1062fc9d13533244865865a862862c83891e7b82bc7111e1dc2cc6110e22c449625284c8c08871a108f604a52a44e88901c49912e22ca5112275990ea2144098a1ee2ac314af06897e2bc6352f26a5d85793a15e53c3d42ecbf15e44c6ba661561027a86895e9387a85d8eaae85d82e8bb23c4e8408ea0eb17cc51ae96b3208f1362bcbb16208123caa9ee11e448d7624914f418a9e8d72ce3128394326e06ba6e12286886a76ca8aa53c4d45f86ba6e0b12bc618d743411a578994f429e434d1245810eb51515)
(k 8 13 0x4b5810911de89848ac62e6ca89989122a4fceb0bb49c2c54512b10236ca39550914343cc13a7a8b136c44c3dc9151d3d2644ac4887d13d1644781627aa7aaa83bc4f9d68a858a1a19e1b613a578cf18e9e8a2a2a15e36c26cbf3dc992aa8d9350cf26a489272264341226053d5b44f51528a54b1211e2fc4f89e9562dc0b73d49533c1ea3cd3d31a59451c750cf224991351121ea1553d2c46748693d454176ce82bc8994351d6d2a56904e9ea2261f486b2a15d2ecf50b71352ec3eaaac4912191264aaa8a13a0f712d51c8908911e35d3d22ac492219909d2446293221a2a84e99951413acc8891767a8b213d13d32a5d85da8a44ad22ae39c5a52d2a4c1))))))))
(br 133
(br 120
(br 164
(k 8 17 0x12b2022569ea7e1892b29fa421154c48f0951a2166798ab1769e90e27a909350750872cca329c2ec51cac93529c770638d15644991e0f34f45a94f25ceb47c0bb13529d1f3ac4da6e12b57468898a3e27a61a5e0438cb3cc6d8c30c714f2cc4f495986af9331332aca749c24e658c10f504ba427597634c344909861a24845a8349864782e897a5626a4a8aca4263a0e127124164f50459220914c4a709149c4cc9896a348488999b6448348164459224e9865f82cc5a8d12669385489116a3453104d8a91a2988b51cc4c4488b51a40d24d848a4e3e8be8b18599e69a90e2667a8908c71661024e8d130ccf)
(br 172
(k 9 18 0x5f90f0318870d11d4bf10241c30ccf27433c3ccbf244274b706199e9389325a1ec4897e17e608478488ce40824c9121e3b8488c121c2cc6896e07d304c728c09d4d54f0f50cf4b48b0cf07d2fc83a661165b92a1b624c28661aae32c8f843a5a45449d450689862144992d4c41a23a89a90e23eaa859c9aa3e4b5711e67594e2aa0b11dd2713748ca185990f2aa7a8938c717e83859859a4e10134cf50a73ac404c70912c51f0c719e20e7a863a261ea5f87a8b320655c9da1e16740c5993b0d1215270598bf3d4638910cf18e93a3e9e88f8f511f2fc47c5999e24e899370cf41c14ea398e96831c6da7a41d1526417e598a31a20539866889899e0e25f8b71070ee4093a0e630cb548414e4e89397e13a5b90116214a254aa89909eaba32d470c343c2544ca0219626cb531c1763896128a4545553502d4cb4f50f05ba4680829c4e8b732c59d2d4c4db04c8b547c33c63a4623e404aaa4e23e615451554b42ad6140c5842fc5884a98e29d012aa12a32c58a0e0bf1f453a3e29e47c5384d9962fc96a62908d210618e20e4786882f9564ed1f0eb4bc29d4f2662c65a88b2ec0ce5388b24432c488a543c4dc2452718e262879b626a43c8f9e605a9229887984894f23e98a4e1225d898a1e24e43c4b90e2622d4a533ca9)
(k 9 20 0x244a693d13d6853110365426248a6a29429c22c21ca71a4534811322c4f522a11f19e98a5a54901061a4644c1029887aa1e5482cc9947c4c4898d2c08b39352562844d48789ea560cf27a4ca3e7a84f51f3ac31c54a2625e1329aa9a0bf44c1a27aa3e18e619470b13ad2d09945571043c91584890eb23ea892108fae218e50907121049ca74b5612a42a51504c9274ac43c509271327a84ac992aa83817e4c85999e7a8a894a13275a3e152186808d29a812ab091f152b58a288094a3ac7a87aa3e1ea2aa8faa29a89a9514548910f16a16e4ea62c4828e6d86793740c6393234425421e47cf5226206344912653d09baa28a811b5948f92d4f44f45f9ea4c915164988b194725a2628992f0cf46c8f898a1e28a8a86588f9d618e8989ea2ab89521894c5215e426e7a8809471e69389394543c595130812d63452b04fcf54ac3d50f226b888184c8a75952f127052a4e50d0f05da6e49c29c5f8c3132879ea17651d0708794530c43d2714a9583d52733c5552f4d412b5453b1130a94ed2f1454f4938a28eb4d515049c6792b3d443c4bca15f4294be8c326a9d867a9e18329c9a9963488a87a8a949c6790f17ec4a620c717e2dc6786592729c31c5390710716e0e64044598e508bf30c6948569)))
(br 128
(br 144
(k 8 16 0x51832ca730c2dc47c839861265a9820d130c8714a29e1766788712e2dc5f91634cb10c713a5385859513b57439d313042dc4e8af9070c74bc93942294678bf30c1a625d4f043a4e2ae899161822dd330c129c31c83986295591a42fa9888f85884593344c528d214668ab225e564c30a135d791552d222624e99826cc767c47c93a8e1164b867a760d261ab22b226c2c2ac89d942618aba26226544acaf213d3045a99913a6bb2a1625646194a3c812e349864ec938618bf0c724e2d44dab260863853ca14c4d70c31e419e2fc5aab268a9212b31c2fd5923e286524aaa5e1e62667385295d31c25c2751f13618e4788b17e61a4e0a730d3b073a76a785b8bf44c1b631c398a109d25c2843e98261847ca1574275330bf1824d54f35cc9)
(br 134
(k 7 12 0x25e31d693444888b56423e349861126b9331321571969184dc991a28f86ba5e2d2619335e414f0ee4cd1b26e6b846cd74ec51c4885a8915644ecac95f19e6193349d4909da9213261aa203091652828d3b1ae2a8458a103998e2dc93b12898ac92212735c29493a764b86b91324e5254712f2922aa2fd1f19e61a6a24e09589b31ca11a4524509822c42445252756531)
(br 152
(k 7 14 0x8b1ae29c3044a986b88609462fc35cdb12211f186a593f0c349d8907d1422fc288921221c80b32744589312229cc114a0fa6383054f0e73d45f8c725459564588ba85f52709543d6909532a4bcb71696245f85a4b10b12925d8a4942292609b60b12920c3116489764a8ac9b69a8b88951ce32c1b65089514ea495931c69)
(br 158
(k 9 16 0x9f8b8a5e07a9035c52f66430c68ad262439c43cf503d55157cab93f0a89ea87b120a8abe5d8a292e2beb88234c3063abe7aaba6487aabe4ecb294529c2851314a2263d56b06910317e2ec59192618878bf345694ac0db43c44c9d97616730c99a06206a3830d3325d2f5642841076056326457440c99981045a068798627e4282ccc332c73ab222632c739593244fd4f09910f2cc43c9ba0613268834d5d10f166608598aeac62ba8197b6641a6aeb0220e43c73a661a640c4ea7eac8688db116304c90d1192b09ea918b892f27e18e2aab882fc678d718ec0932cc835c6d992a8835d5d1a25c49dad219e2fc3450f27ec4a3613b4dc53cd70bf4ac1ce7aabe52d490b487aaba2645754959418e40c590890639eab4aba18618e4492a11216e3244a8855a4489a20c957d49085292294b314b265890f51222eaa4a6a13232c9d9572922ba9a838c2beaa97e2385d8c31644da0617e2065291313632cc70998819a22fe61aaa0cf345492ba1c616a34661a06199344cb15b19663ace4783c8970c9182618990cb186ae861937524b356527)
(k 9 21 0x1994ac8f97912b1921676251f11f51447c33d235e41a25850f14d079143264cf1032fd23564c329e0970a35e45559912b31d2f0db6242e2979924cc2ac4c89b97e132678a533c59858aba30c33cbf09919e538b709babaa68b3956ac89b89915664864ac20d308b33c990b394617e738f21a64886497614639ca9982bca4630216630c34c5985fa0614625ccf2657911210f26433c5fa0658ca8b12186648678bb3442544388931c25461861a0621e21e679321821cc4b879976538448a713a30cc710f18e68ab28f9ea1870ae94f564564992545a88798619e30cd147c30c959929d8264bf04c97ebc85c50f2a22ed2f0bf624d70a298e28a69818e91a7e53c731766040d33d49f99e51c6b867a6e16634c53c33cd10c72645fa46112aaa3eae86b8bf4cc53c5fa9689855d5526e52d4905597e6645186483094a245890b71e4276b39030659a23cc43d030ee30d1f11f11f5746598e10e2d44e8a518630440c992cc3cc4b8c355559068a964cc29c5f8bb53c12ea78cf4dc4cd5552527)))))
(br 144
(br 100
(k 9 16 0x9d8a78b123e9a9510a16b4d08508c24d496ac230a9e82857d5444d4b094f664d08508aeb0a15d1045748b0f706131c429429e875aa218d184a78a8a0e27653c4793a2ba9eac2c494a21a14253d555c42aa0d22fca7a7a2945913b2e223eaa830c35d4f0639868fae22953d2846889eac213b2ba5548f5f448ca591f2aa58435cbf4d5810af8d730ca78bea76a4839cbb23e53c664b49071514ac9a847ac22a2a4afa5c8958a19694344ad550b4a76b08738618a528439cb91a29e825d3d2a20a194a41ca15743e8b92c2063a8e968a193d55c51d3b15749cc30ab3448f0cc8a74b42e45392712eaa9690eb39c9d9510c75853f1071ee2066b9271ce5f830cc70b1af650caaaba3444ed5113f2765c50d04e9863452d0a114e34414ebd9669ea3eca85250d046a1a554c309b23e2fc3e84347ba76a78869861ee2fc8b2e41765f8a913a172538f729231cd111f0c3a7647d4f0751e65fa865844cc27429cc706d93a5d98629430cab0c32921562c4639a27585595f2e50703b8519a223cf723e1165f85f986186454c744d59)
(br 92
(k 9 17 0x1575e56113309897635d7952460c5e55f5542069e975086b1ab48b49035844c4a1a622fcbb1433cc8f8b093d44c44c738b717eaa854867916b18818a395222c294a3849a0622d5f25e6baf2ca830d692fa604a79612aa1e629c2a4870bf22c55af29a829ea48459522686d5691496653d5345a42ec6b8f712d29248ccf14f61c8b06296e33cc30a48d74f4b519919e998b4828eb0ad24cd8d039d2b555511331335454916abe825eb4a2a0e70d733c5dad25553d4d48105da5a10351c798bb544116798bb4f4262b4a560e74c4bcafa1ce0871b5951311f5550bb15660c9d85d99e9a84f56912d4cc68a9a588818a6abe17e35c7baaa29ab58a89032d424e599872d616a409ce1662aa73857ce7204a70d719e458619952d6b48b58498bb30d5706b95f4f4be871a5e4cc16a30d1f4d44f51315f23e98af21861eeb584bcaaaf2102a8afaa4b421ee2beaa8a78a791f29ce70a895557cbf0c11162a50709d9ce30ca690711f2dc4fc22cd33dc5f88391f1d639c819561ee40c8751c266399031ee6784bd4329e14f3dca194e0c153ce7067a1a5f85f89d99e898af830d4928e9694329e22c2ac7baae29e73a0e2be12d34461ace2d4a793b0875551f0caa622fca191f12d41c43585544bb0aaa3e26239c50d0d22647ccf11349c23e869032fc2ec898d12b62fcf73cd59)
(br 84
(k 9 14 0x6791616e0b74cceb226bc82c56927aae89d8a18bca7a6b850a4e5386b9792d42760a735d3d6242465d8968a785b93529d3d35c16e478cf4cc4f409721c55a6abc96a348c485a8cf1a49b15d16108b25a9eb125a5136042ec33cd7059184958b109e88f35c4b95d0eb13310e6b8c2bc85742dd791794d4b553c31a4f5610624d74f49a93f25a44d7908f08f1061065d8b36245922c05953c959ce27a35ccf5a4a5075ad22e2638e723e3dceb2ec9585a4cf23e799131712924ac9788f11b53d6919e29e5b94e29e998b535c5c42d4538688f73acbb14f1ce2dc8f9061367983996b13623c678b544c09329c2cca991b53d3d0cf14e4e8c3a2a6bb122d653c1767b9751765a92b0cf5ad3d0cf16a5889d6249994a23e13647cb88a9a265d86785a88b39c8f94a1761065385594a2e24da8e1d629c3dc67936116529e613616a5b8a38b729e998194771061c4a511529e49822c931e633ca735d794c426c718a71d62dc3ac999ce47c53c44c608af9ee4b43ac8991f2624e9a22d41ee1f88725a53841867a4639c9b057cf744c938e719e21c8b2ec1561ee678e726c4392723e0cf345133cc2d422c33c9d2ec7993329559)
(k 9 15 0x26c71a6211e4e85a85a89596b5f5310c727a49c5589f96a34b122ba3e8a79315340c716e1f59509693325eca9ae1d644c654d71a4126c494abc8f20b72e222c790b08b88fa2947930c5384b86994e25e1ae5392b31c12e698a38d7256638528f20be23c6393a6184e8d353c31c8b1a5690679791274c45088f22c2ec22c89ae25354f0eb29c24e1b68996a0871c5472d54f03eaf25d84a90712e998a71272265e48b07d07553c32c9b1271e65384599e38c22ca78a71552d43a8ee98ab22b23ac33c8f8bf3cc55c758459e6bc82dc5f9065744b92755428c45a56133284751e4b1029c5904eafa5353116a1f4a10b509b09b2ec3b8e34c422c5ab0a0bb26c23c5baa61dd9d1310ee21c2ed2755413d29cc713a1a65886b96e19e29e38976b484e8b5524690459423c90225e5a41f438c8398521a348968b086ba7a0c347ca125a2c21ae0ea63a7a348f2bcb2a5244b4ba9692ba102be81ce5889b1860d739c2053b4f56922a1751365354925a2fc8f93a348738be8bf525794c444c6391f14941c44c61ac210e5f83ad0717e13636cf711f30c739060813dc738458a7926292968e741c53c3ea3e5d8718e717e79ab26085f82745f8a76253113128462416a1465889d18e898a39d614661830c755555904b5131473ad790832860752c50d0eb47d5908f92756555256ca8f22d20538ea20647cc30c324c3e849ca70a730c8705f872898938c355c9d2f2ac813aac8fa5a8a1164d1))))
(br 152
(br 92
(k 8 16 0x9d82053b3dc6b9490b72fc21e5193f13f44c4b45649da7e29ea99ee0e728c8a84aca798a454f716aa49520cf44c236368b50a722ca317e2c5350b71ce1ee1866b83b8a499e5d86b89b22679b2e15929a7b92f16224c1ee2dd593129d8e753c1ee738a8a5a958738a49151dc5d4610851229689696222cbf4341e64acb10b12ec1a658a1e06994e22c9a9629e867a2614e09a94ea792b47c5b84ed3514f3cd0f28c5248988b35cb310f11f1e638c8121e5387b15624ca311f33c2ed1312b2dc2144885d88d3cc47c932fc52414e9d8930bf18c5f549149234bb04bca34ec4d96e16e679ee17617616e498fa23e1dc6d2c4d1)
(k 9 16 0x11308990f29e959160f5274bf0a136c8685f85f9661665b88f0630ea6d839c9da6a5385b8d20c34f4878bf1362ba7a98eac85398917d1348a84d9155644e82ec950952cc6384b9b63a85597e06d0c64e8126598479b631d7111f564750c72042fc29c914545904793a4ac8687b8bf31c20431d2b0a136cc512b1b68a8d2a483dc2048b07310623c7b89d23445443d2b25e47c9335c27645a261160ca9e9ea2e222c9b0830d725c4b49b12a03d2048f05d0d2458419260c52046d0719263cc3d53b1cc47c7b29ca90a383cce725acca1a1a62545a92214f39c2445d8cb21e318458cb10d2d4ae94f1d429cf536c2743a8a71350e625c4e92a24e1b65b8959ce2569a869a1e33c8b5a45c41a62d52d19686822c914d46086d90f2ba5f5695e40bb53cf713b10f32c8f87b91e5a813c4882cd4f4ac879160ab2ec26cb51dc434244b523ce714f0832d411e7a8eb5c4b70911c62d42ec9b33c055a7e419ce2cc4d89e89b23c4acb713f16a8789e99e99897831865a7638c1744099e14f57cdb24429e2cc71a76758ac92b3cc1dcf529ca92c43dc608bf4b44993b10a5385391a2dc5994e7b91a14e6387591e2fc3d4cf13b0a749c7a91f30c47c639264e81b64893a1224287d09a5a81cc608599ea4e85396a3a81822d447c9d204a704a9762d4cf0bb296638b597e17e8aa9207b4b4658f510a12a625495e425449c3ad2d0ea24e46844c9d4ec7a8b2b48b106129c47853a1e898eb136638ee29c639965d92236d0f5e42442d69e8f6678488c72ac26c488baa928a88f85e4f73d48a96eb882927bae233c4d8931564e84689d0e4a79969f89191e33ca59ee1228f92712b31c3dd0f0bb19e5584190f0f517cb76241cc878638f73ac13a39a260f64d82c88f9d644c3d42c8e626d7911f0ba0cf4b57912611e5a8ab2455909b0952dc3ac4194e12a6782546123cb12a4d1))
(br 104
(k 9 16 0x12b624f70bb0b743c8fab223e11f4d4a73cc4347997e26a1761764b491564cf2e45a429cb9051a3e2fc23c9d20e4c88f92b28ec4847ca717e41c5b992067a068f8bb21e0bb47c28d0f2b69a9430ababe2069193309d4fcbf16638c6585ba3e50caba1e9e90d56423e8784e9590a728c9910f19e5c853851d0f28cc916e9d9861762fc7b90319e4ec2450d0b91228aa9e08743cafb1e5ac5b8c947c9b93313b32a54d1b25e2564bc5551f5c433d4d0ae8bb266878f75642ec4ad0f087b1220e29cc946cac8112678c962c83a3e0cf47cb94d414e16e7b99230c57c959b633c32c6191f28eac8aca9a2b232481048992564aaa6a0418c214e2dc8128c48ae2969ea12d09927a2b29a8558afa7a44a3e454a725e23627a91897a2a7b8978968a747c873ac4dca891b17e23667875a5e4ac2a25f92f12b3dc679ea1220c14dd6505facaaa89b9552742756949c52c5b4a11ee4ac31cb311e33c62436cb315d594665592d215931ad7847b169b8324c718929ca10911893243ccb352c5a4648d8a6e52cb1ace9389b833c9149c2e4eb18e30c49c9b95d27e55d5911b1d6c08938eb192a5a3e9e851c83986186bb87587594d0991d648a3ec08758f72e4b685f85f863a86b88b311e33c5e54d3d436c2753549c20410226a3e1ea448186648aa9d61025da3e4e8b38cc96749d3d0718b91868f8f717ea3ab2968296b6a4e12b57cc31651273dc3dcbf0f733cb9095abe2be93b121d630d7145549)
(k 8 15 0x6b90309d2fc6d8b30c33ac6191f2ec172539665b43e8519ea10d60c9d92b0c3256af886a9eb088f84cd0d3dc6253d14f4d48ab0213223e548eb06ba7a4ad4f0fa2664ac9b02fa5a7a89f92f23e35cc35c4810821374d4968af97d13d4cc9a879a9e5752705d93d36c8191f12d2a413a95a6a0bb30d0d1352568aae2051a0696840cbf29e9a93d0bf13a4d49e9b626e8a88f952c0841d1b27a17e9a8aa8d74ac8faa2488978518c329c28cc70853022744882e9812a53d0639862564b4d70afb42939b60a72566b8eb0d72a45c9ee5089b93509d1893429e8c349c27a93a660c751452cbea4e978639071ce35c5194f1ee13d35d2f0d72fd2b0a710730ca289108f35c5fa2a0994f457cc31221f49ba3e24e31c6b9154341d4448958d723e41cc30bf0d71ea4c863986b58638a59ae49ca716d4cc49d594b4c1))))))
(br 121
(br 140
(br 160
(br 119
(k 8 12 0x21a2087d454648d1073946264a49822a424c610ab1a62a424cb517e44848d0d2665795749c49d590b35142bcce90d1669d822caf0fa9888a81f4ab8a92bd4744c2bc484c13d4b101842047d3d4688bf1865196635c898599ea30c4dcbf11625c9911b116548498d72d4cf03d52722624cb109b166548bf0992bc61a4eac9ce30ca284b9272967a861a7611626c5793b4c486825c5d47d484a993121aab83d4b3524c103885987126426c4b899304af2d4e3)
(k 9 18 0x479b65254724208551d2b13e132548b305891e26c9e92e55c4044e8e318a18a608bb0bb2424ac4b9622a47710324232c628b51213244ac8184a8b127a9098212a3154909509538c990ac9314cc5948b2a5270850db29225c525572bc989450d126e4851304c9b654c52503061484f52fc29215e9381c4af434524f5264448408b313b434a913b131434938939ea21a549620af50c404588a92cc5f851d2308f16693a9e8189393b0ba8c222cf5045a4e54a4230255c2cd032761cc49d4508715444c7d26211b4c44992726c1dc5652728e619a2678315330c20a33145493221a2a4cf0a295232c5f9121325a82cc9593228e9093a0a8ae24ca0208b2a4678989962d4599020af314204a90a32244049d0869122745492f4549e823ca90db2bc5fa666482bc3e98a5bc4bc4f8af0a32753307d16a2cc4e89f2622bc5494928a8a9826b8588565212a415e9092a1ae81890a56304869620e333caf0b30c140c26d0d2ec2c8484af182388b684bca33044b8608b3274679020f506d2bcb128e5f840c188bb0bb4842bcc12c42c47a8a396d49c752543045f9121824acc50b112a80821d030af2c48685da42648fa12a0a31f4eb0c935c548548eb6040eb2c4a9514152598954c44ac5d5211532424a9ea30853cc115e0af51c95145262548a7875a6e54c62d271272cc51d2b0cf1d611e57a06589161ae0bf40d812b208220659897a1a166435592565788194925635d270b118a758548955140d71666795e214408971d628e2049d1493047d12b0b3524f5264e7))
(br 166
(k 9 17 0xbb0e312b2bcbf94712b57ce70939961c66d91343c1c687a6e1822a45989d1790c14c42e4e313b4346993d0f52ccb13bc20215e62a8e6b8598ac952292439011492e42a45ca4215e4a88185ca1a20677921286588779a66782bd0d19e21a4f849d1f17659857a063bcbb162176678b318a40c9524e4e47895e1824e8b09923a8952bc2ed0d11e15e314b310d2066789592f35c2ecdb0cf3bd931932f6274609872ea0d8aea8d98d5bc314678bb55d3b05d94740c34cef159434628a392736d0f0c50b118a27a7392615740c5c8f133c27a2c50321a44c6d976868db1a63bc649611492e4434c11031712c4f1256a383054912a809161761ce2b2578579b63bc6ba8e2b22c4cf2a54f08f0e312e778898ef2c423c7790e08f9629d91324e2a49f1470349522c432d2149c20658886a7612740cf1294cf0a38a38622767789791f4840ea4787d49cb10b257825e484f1069294cf23e6b849c970588fa0ea2c5590b347caf09b27c274d730454410a2a28f9de2a2a9860a924089595243410e8f88fa7a09315e9e99e2ec33c61484b92d407d1022a2329725149897624e55c57d513ac44c28c4b96210e2cc13a4397626d2703e88f49cb507d09f12e5a8a92e4cf04399e23e4c42d4cf2e433c9b09b36c1f42e51f2acef3441723d88708b3c44a85c8d22063c4a895b0b551c43cbb0b5146678484899765c85a8c138c35cc52048082ec2cc5c99e409a21761825789095619e4d8908d12742046790f1de518960b51e26783c98a13e3c4bb0cf2748094a0c535c8f857a0223e5d8ef324c3)
(br 145
(k 9 15 0x25e4dcef28647d3b544545470baa3e1a297ada49c1e2a88a924e52c30454ada345312762bca728e4bc2e51f13b4dc3bce714740c93a7a0ef17e998d11b64ac3bc5f8db29d45033d572f252c93a720af9de5391f1ce9e89ea9e0a7a064ac4ad315b49090d51c4c5610539821924e84c91f17e8185889d206598779a236c47c29c8f9a622d2b5158913926253c29c49ca1a7253c53d31121544af26e24228e4dca7ac2242545311a240c44d3933c49d4504c92b4e4a194f053c8b1d61465396225e53cc113225e5caa2059a0623cb1514e70b117223c53ca39161822bc484b913924e2a4b129c172a8932206689debe84dcb15d54f434a588697e4bd5115228a4349f0cf3442c49794b28a28a5fa5636c1331b48fa062c2548819a24ad390c11a2182344db4f56512702cce753c53c59a4e1769b89ba3e2a239cbf40c4f4a28b791520627651ca295220652c39d332557b1330afa7651ca8af62668ab5a27647cd11330b11922d48f27a0b140d371662768f88f9a2c285389d8e723cce903262939de08b0ef544a797252c5ec9ba8e26e75822ac0902172a8839ca314a34c5a9620e727ceb0738e2578d14ec3452f1572a298a1a24e15e5a8ad9514dca389b8e75e452cab850d472be15e67a4e2fc5bce71434bc5cc56d313bc3d4578eb5e4a717931638c1debc98b4c44ed5b053afa55d374cc55c5c9271512fcd148559)
(br 151
(br 202
(k 9 19 0x17136c2045c4579b63455309dab654cef0b192147c4ac5988fa4236c47c9335c1b63c5712421de15e5a9620ef264a514a50d211372b6c796d0ef5c45986baa614629d2b13336c814ec29c998ef39c1b629c810a72ea909713d42565b53b1d668aa228652c172a885ca3e68829d4b2a214b5b4a88fabc85d8f11a2102528951510814ecb930d3105c9a21322a25886d0b5664689b62a486aca1514eca586086ba1a4845b4a92d452c48551286bc82d4d724ea3835ca528e242578609ea3ad330519273bc8698618621c2d4551d668a5a1de28e878a3a9661c738eb12149c2d41dea8ae20992c4a91861868680c53b2ca12a3045aa5a2a42ec853456d04d8429662a42fcdb2d427c578b330c61ca3a1a3bc73a2a04ba42618db1de51c2e2a3937264d30970973bc3bd2712128656c28d6d39d3309997d1a6778779522cc2bc7a92736c5ec989331475e49d82bc5d8d34ec6da861a658d3712d1734ed4b48430c4849d95b2e44ed3109b3450d29d59)
(br 178
(k 7 13 0x27c6187d24e26c75ab219e5c82fcbb3242a2a3ae24acd10a916a17649cac9a21a254478a6615217e68a9ea485885b549304a79591a28682fd470af1ea53c6baf2179324548b124e5383e88f0af53c44c7a97e17e4b83e96ac382bd4724e17e4b8788c135d330eb344db)
(br 184
(k 8 16 0x16d25a4342c5392a22c618a3245da761ea524874eca894921a36c5d95e276988989362a248498af218a324d729c2a25d4a50b31b65789b09c9ae4f496af25a87594b16d1a64ecbea7246c43477aae2364ac4ecdb13b34c36ceb0db2bc5daa22a240462a9213b4548f97d4c42a26d93b11b3bd3d53c2a26785989f274484a7025c6130e3d499204264c517614a325011213c4c311f0274995b4649ae2761de1ae969395b44ed3d29456d5915126c46c578bb0ef2942bc2bd7736c2bc9b53c14e778811e21de6498615227c6d9d69982cd131131f455c3ea6225c05f0ce16c9f274275471922b24c9863acd1)
(k 9 20 0x2422244ccc52e46886b88113230c4849994f053933484779925c82de4c972a489d8eb17268aa216650c55c3bd6d2b616f525434cc1512cca761c5454f2f27a8c38599864cca794a17214f29490890972344a4aa2b484554f28e404698589212e43c49094a266345511515253907a87a9864089d8c32e4bc8a90972f25885448153c19e9d9a29885883046898762c808a4a0238cc1162344b79662668f868a62434a8ada0ef56c4854329e5b44850d3422f618254477899aa6b694f6b5150688db1273bd6d187434a4b220b69de5490d2a234490af20549624cc51cd1202b69492425459d09b1c62f6a194917913336c4dc30e578bb0e6a182a4f55e521133524a70ef54c61c5ca1a24e2cc30e29d3b2e655d211215242e50d30c3bc202a494e54c86a9e1521ea609011a5524a890d1e24c855ccf29243cd15f42922769094e2d423c29d21166434b108f98261849c9b1863acbc9a218a6748f9793c4a8a5a14e49c9985a94f1864cd53028ccf54c8f9a214b16a30d012b653c38db1266204548549e218668a921a64544cc970c152c548549621a69884b9a21c6939493bc29e988c31a629668a1a06db0e538718a749c49c4ed5730c55c519a22b67586791f22a698bc8c6a921cea18a1a4e99a42baab217b36c688bd9de63c2ae545ad3425bc3457954d3d))))
(br 157
(br 202
(k 9 19 0x39c5444a8af176115484b312127c2c50d47c52ccf025cc1564c8969296594a2a4e24e6d90f0ac9de5448a893a5640c33cd321a23e5c57b5645fd5147c34cef19e27d2111f4345bc54a5613e0ce7785992e4ac4f4bb49c49c51caf0bb27c779b62b252d0f29c2cc53853a4e50c89853a6e14e87877a561de69916b582056d31225a1b6a391f0b13bd7112d6041aeb88a391f2eaaf9534844ac1ae9e96b162779470b91de35c578529629086b90f36d512c212e51c51cef0ef1b640c86a6e0a943ca70a715e23e6788f91351c2c4ef48436c59921080a4257a4eac96a1de25ab89510539ae11e224a89de14e87ac20d718277a7a0b10a7304ef1c6988b88b89512c40a71deafaa2565211592545b45d53127c86a3e21a26247c8694e33c7390356d330408a8aea565212e254c1211a65ca3e2544c99e40c47c5389f1662fe8192b35c47c564ba93d4848184aa569382651f0a357d0d11f22640d0f0d30e33041a64c99e7798611e0a327a5985198614e938538b50a728c589d613e5da3e1032363d82e51b47cb68b6a4e24e5399e0cf44c47c57cbb2e423e5d98610e53a1e19e30c23ca93bcd1)
(br 178
(k 7 11 0x1323c423e518644a92c52b0a4952b886495954c20c9ba9e5aaea29ea59ae29e4784f4d730c2ea6ba66818b5850d035644985492b2949f029c5499214e628b535c29d370c511e879b60c128c30452aa22d614e53c9bab24ccb10a39aea586b94f26e6da1a12e29c43c8f0b90bb29c2b24f9868f85888f92721c52c9309d1326191333cd1)
(br 172
(k 8 17 0xe32bc6789095347c49cef21a40c1372ec29c1dd373ad1f163206a39570a199e14929c29d8547c6c49f49c40c4b9de2624dc5ed1f43cd10e75d44355115e2de39d210a758d1f10d4dc679571de40c40c6d90d22a878678ef2de47c8091516f485275ac0cb485490cb15236c50cb99665788a93e0d15249084849750ccf023d4333d0322608a90224e598c328a345490bb0b1454b18d143421a5385385c95e1f493aea12e34cc316a1d649d854851f2ae12733c4345394517516a90a3e9b82d458a1a21a6183a951087274589a208f4dd0310d10d614bd94e26e6da1e21a0b12928f94e484a990311673b0e19e1de28e7395122a55d0317b21a54cad96f2a24550f08696f45421a59aa28fa9e0c116a2625789897216236d9d08f2b62544198616d674a28fa778c50cf14e19e106ab9de2063bce753c1cea799615212723d9d18a1ce989c609f2da3bd6b24e16f39c68851853972d395314949d7547d33)
(k 9 17 0x599029e94921a25a4f5210538e319e56c47cef204abaea292484c90a39632965395708f17547c67a4e1722d4ef059a7a47c9889ea8a879a213929644d6d21a484242a3a5a23eba847d2b2a6a2858d272be47d4961c1b55ec39d031ae9e9751391ae47c9eada25ab088d847d1b5d5490db4354f093a2a5247184f90117629cad84fa4eaf855ce70a49aea38a3a4e578a3a9e21a2b62026b97f40c8999e28e06ba36344a716223698a7a2dead85789ea36719de2628785d54916d4e49ea3eb5846ca70d35dc2a25dc54490b0eba96d1214e4a4830cd11774853d47c2bc9e8a91a2c394f2924cc868d133c6d94b226a388d933242ab8808a5847a8e6289e9212ae1668d99e12155ca7052d7f55c5fcdb27a998908408c95449ea3e2662eaa58c91526445d4db0a94544e4a8ada2a636c315034f54f35c29e6d9512961629886d93314e9e8f50a730c4c49ea261474f464867a2668a1e04e8af2945484094e19e599320af274549920e2484264812d46880b35454f27a528af0af27a4c5332c4ef0b12662669e9212022a429c9989951c13e538778b3256102294a70fa589010a52656b1511514843bd3d324e75c42944acb90a73d443d3128a3449388d933132678459623ac51a56538c310d4cc68aa229eb085ca9249c4ccb092a18a2c5455d44ac688ef26e23698a260990974ccd709c91e2bc4395113245499a1e166778d10699de146998a2a4e1ae9b94e6d8a8943166172172a495b2c209f61d5129c060a36af94729d310698bb294538af0d33bc525272ae6181826b8649de2545c86b8a39de49c8f58451d3109756d330ef0b12e4d14857d))))
(br 169
(br 153
(k 8 13 0xef27c2bc7b0578b64d87787a9c626d3723e38d270bb43c6d8579de478304699724c4bf0518f626c5785285d92726c2c4f54dccf18b26e47a1e0c323cef0d30f52ec5bc8f13128ccf08791e578478ef49c2bc2bcef20d47033c4f9763ad370c52621ec5649f49c41aae1515dc23ebb95b14b3bd5915951c159544608791a65ca6e23ea283e8ac9312bca4838d5947c26c9b8a49613bc8f49c7592e4c9464f84f95626c0c65189f2fc204b51521b61466291e2920c947cbe9124b84f95e13246c5499e0a33bcb2851afa27c4093a6b85d8398990ef1f4af09090320c4ac778e65f87792b0ef1528f8eb12b27a6b92e1760ab3045d14a2047593e15256c564ef23ce7)
(k 9 17 0x4ac5249cb124dc989ad18943c2ea93ab221eb8844d4719e19e939370cf27c44d0f09b9272ec11e5d8c536d0f127256738d351c28e9e9ae0a335d01041a0628e8d99ea785791338c8b0e71814b44ad490f14e423ea4a7a13d47d7126e27a4dd590314d74dc9e95928a43c2cc678ef44c8d82953d13d3244f55947d790aca3e2c48094749c2c48a88aa4e2368086b8e74f41de5f8588c536c3bd131134f5470ef0bf43c9bab620644c22d2712726c4b44b4d71668d99e2567189585f8a32566b8f524e2a2aca3eb59320b911f49c9f28e1212e48999e0b923c4f9273bc2269b97e24e1323a89396233c4e95e09b976ac87791f04d0d26796549c595131d62422428f95e4384dca1ab24f47592e2e211646c9699e27a3a95110310351d0104ca7a0894f59509f59495a3e6b96a04e9de40d472be16b40c8d8bb2ae13a6485591b17615e598a3a069e92b0c12ae51d3147c40c7789c8c9176204304408bb4b48743c4f48793114733c971132562561462051b47c819ae0990c138c5db4219e47c9d11f3142049089095e525150aca3e8084ad495952730c4c427c5d98622617e5ca6e26ea782ed1f51c5445653d1861869c84f93944c23d2d43c226718b91862c48f9de0b13bc5651f20211eb28ac93e9389384b52723e152439571131369bab225c44c274c317216a2ec8712ea38ab9035f42c49884e98644c274b316a2e48133cd1))
(br 172
(k 8 13 0x3bc6891e4dcd11622bd0d1b61869e896a9e879211de40c9e9722a26881dcbb2066194f1033d44b4819511de57a3e0a70b91628687798621a689711b6878a7a6e9882bd3144c23e818b08a953c618a78a79524a828681976292658ab344a586897b29677829d43262314db0a4afa30e45450d9530c68a429386182a48a936c5864ccea423163bd4963c53c3bd792421cea18a1a92bd8528af0bf3d42bca1a4e6d8286bda1e39c678a790632c9b8ef40d33)
(k 9 18 0xad92b3bc162958a59820b119277b0a2e8959272c21829693d2244acd38b686ba5a998959321ea449b61124b4959521633bcd11511794f4b512d1315b41ea6daa223ea28254bf4ac49c8fa7a25649c5451f3457b2a226c57a664ac9396104caf235d2d0994f44b4a894b256618a88959866886b9272d503054ac244c7a8608b10a9585630a54b43258126212d29c68ad205d962294648b54b46b85ca62a8a421ae2da25a99a62266b0a1a1492269088689e9de1ea90a3e23e11690a621de4e48687790d17b2e531086aae47cd143c4f453ca49b61a2304c2868ada584a49de32a5ac6888b0b5a7ab4a4293825a65a1e3bc4e49e8d147c28a8f93935c52436c58ada2da8f9611611e2a2a4e8185b5310a7a626d91312d48443498ac20d34c4738d723ea2835cdb5252b624254458a7045a4254858823c40a663085794e4f4a516d2663e86792b26c68821a3452d43c1de9e92147c2553125661836c9e9312bca8a9e14f1a28784e8af3bc90898a568984c8648c50f2204a3099099324af12129e3bc9d1211b65a8a911b2564c4899166b8968968c929c6194f1690c24c8b69514e4f55c44f42e41884f443916344590da29e0b252cd728c43ca913d24e58a0621e5f8a786baa286881a922860b540c2bd3313346cd70c923c29e57a1e12e43cbf09721a29ca4a6e6d83d4db0db1ea2e4618d1544a79454ac13a95a26b2839d310ef52417228d330cb4dc5252740c28c2e5310d74cd0d0c33445245acbc9610c27a8ca9770d74aca71a22666189bac62660c335c478a7585270a718614a93a7205c95e3043bd630c1176a89614cc9b8584a749c2c293916345314842424594f0a795e778990cb3451310f0cb058a62264a4a4e578578459332948f0bb3d440d370c918a2a460854847946a784995e15e1466294e6b8458b10d7304ef36d7d))))))))
(br 135
(br 120
(k 7 14 0x2268f95b113554a18a711f53c9389fa6e30d390598bb47c6d93914e4dd450c8a3e1535649d95e0b347d270af50c61a6a0ac9a25f8a39b609923648cdb2064d4af0af4eca28579352c24e42c4db49c24eac8689024fc2cd3512740cc34f436c53c99857a7e1222bc678a52a213e2951f4d4aeab20c524422caf14a5482ecdb4e531)
(br 152
(k 8 14 0x2ec6181f4bb07d4541229a94e1c629cc30a71a55912716b1711a48b2ba0fa998698579de2cca71461c607d21a34a9e0d2ae834a6622a4349c95d1ea27c5994eac8538a38a39de29cae93f1a5692c41ee29c4595e0ef29c53c29d0d0389167793f0a5574e315d10d29c5294f27e3b8294e327e56457a661667a9625485d98909f0bf09d2ec2fc9a9225d93eac84e88129c274b31422c84905da26244a9013e2149393a1d4595647d0a30c11462f2274911422c986688ac8acaae1469d97d04bc9f166278af284498a512211527c7d15123e689460bb0bb47c9f1265f8899169a88a979135344a90f716619e898b115e2fd3f09a94610256439d4b1865388d9332264981dca331428c53a7a26a15ea397e17e2bc51848897276ae8d12c4ef15d1ee14656422cf753c29c56d2f14f0d3574b109b94e7b85455d22ab98a894722c1767b94744c77097aba26e3bc2346d13e5397e27661933159162544d1434b9)
(k 9 17 0x2b22ae29c1828f8a9a06206979720b96541468f95762423e5c9693125385c90e5c42e4914ed3d0bf4342765649e94f2e428a5c93d0c38539825cab28fa6a27a564ad8598bb46c4f5330c3166978448bb051962244c94b4f508697e23c5985fa661f42cc5891611306123c8b1625d88f8ef21a538c30898f71b64f43a94223e3bc3bd131b626626a22ab8a9e5644b462ac28693d244226bc8869165895e13f2cc548a789d93d2068f9230f54bcacaa213e22656497a1a54c21a4484f979181435152c21ea435514d417621d1f11f2fc7a869a6e4f503089854ab64ec930d32244d46114b314539de2264f4519272064d48b24440ca59350e322a3151313527697881a7a3dca114b27621a2bc2bd031ec0da7789f27e0da819221661ec71aba09ea465791611604caba29d1f1dcd315129e24e459332ecb12e44ec19e599ea166548ad946598e31b632c4589f17e89847c9d8b128c14653966246459721921465c922041a26678e30ea172538439625a89d98608b44c6d8a712d2fc659ee0f629c58815948cb925e538c354429c5891608b0c34b58b1b6438438b11163d49682c5652b2938db23c162a892f15f1b69693e0b948c9692f3dcbb34539)))
(br 134
(br 144
(k 9 19 0x11f1ae4e41926b8648d71622d4548d2ca808b2a46129a544d70bb404508b129429c4bc959951792fa58ca48b188b19e29da10b9aeea8a8e6b8a8a9a2c4b914d0b91534e49687ba6e6b86ba8248d811612822ba4ac29caf2c2648624a935c099ae2584a1282578a90c0942294b10a935d39057877942648a68d25845298608fabac0895a9a644a89721ee2e4172ae96b2823b9611c6a4a7619e15e0ee1c6579de32c5d8cf0af1762e53b51c4dc9ca3e0a097e8d85a95e1c645aae17247c6790135c3442a4b50a95743242aa82282344aea720d14e45f5792e4f744c25c1163448f13b1dca99410cb57c1f46893e7b85da8e2662e43dca08fa30caf0b11762e4e70f70f728247a6e1821524984994d2e43a9ae26647c2bc9d91f4ac4ed37246539d62ba5842c54d2e26242e45382bc694bc5e4a910122c68ad2312404608bc9725354916b2ba0af2c57128e15e14e58858916133162308a72948086594230c2a4d10a51625cafa9ca620b93dc22c9887b8b31dc3b9ee5d8fa47c6785897e5c8459512944aaba15d22d0105caba6485e4389625485882ec5d2a541038a262a42a49b07b8bf24ca887b8bf2ec8f8cf2e41e5012d417e1724c4b10b92044ec7595291834cb91ee2bcad90127638d2f1230b915e2fd2f3242029da3e53834c5d97204d9729794e404c30eb1861362d4898c333c2a4a709f88191f0f2a89725f82a43c89b0a90e6899621f45f8851921365a81f4b11265c82c4b94bcf734559)
(br 104
(k 7 14 0xb114613b28ca70eb2442a2539860a33ac4d41e4b9564970bb44c14726e5d83aa3e28e51a261769884d55916226e98aa211f29cc32fc26c0b1544bb11623e9c97225c44cb502fa6e26c989460a728cc333c15258824d312e42445cab21729d8bc8c9504a39592fc2fd391392824f85d8a31422a5311c632c4c45492d33d1308f17227c5389d9760bb4e51f3acf7)
(br 128
(k 9 14 0x1411ce5a45fa5619e324a3867a7e919030ee2ed152d22d295a5e12f48d330538da4fc4f89a8bb25e3b85fa8e4ad1f13f26648c5e45b5491925a52f46c23e2d5590b56242ed3907191523e282959ee1335252f0f723e51c6d92f4e461ca7a3e39c4c8b548c55d411ee28297ab257a760538af48c39c8b5641228da922562bc489330a74bd39022c69312a498298867871a364ac2bc25e28c7751c2549f25628e5f84ed7325c4aca747cc31492ae52d3b17e5054f28e2769f82fd032761412fd494dc4ec1dcf708925453d4913726a5fa3e1921321dd411415a446c46c48ada3045aa924d52f051a8e2769a848a9a2d5392620d229260889099a92504c9454d70a384999e47c4dc428932766b89f28c51c6784e41dd3f2fc46d1f07733c990ab939264989ae1ae5a8c32bc214498a52643e8ab18a3245a9461326085a88a93219e9c8c92bcf70d70d72bc8b02b8ae93e23cf717e4bc5783b86495e2fc458b555c4dccf2ed13)
(k 9 17 0x9a8a11ee51d150738d715e2fd2b26e5655112b4cc29424c7ba9a51c24450a6a2a25f89a94d5651f048935115565914bc4acac85345449da3e3e8a7a5e4985d8a329453c8b11f2a2a38a3a6658834c5792225c1a426c51c8b25638c9d8388a0916534af0f4a713e2f27b88f1792bc39d3725e14e77845ab24895215e25c1a41164d84195e2043d2a4490970610da294a96241135748b05fa56a78a705194e979334e41232bc48848cd329c2eca78a794e8d828e9199e4584da661ce9596222a1154bd3b26e1dea882ece748c48d4709b4cc2bd2b28c15e22ca3a5629e15163d2b29c9b81dc24c8b5351b2667b82ecf71ae2bc678c344c2ecae85655d4542ae9191525653855ca7184618bca665f9729882fd491492d4458c30892642645f8ef17935c1dc96a922bc9102fc6baf24493b0896242ed491f42bc54834af24cc7b8b9b326244cc204c517e624b91330c525abca921225042e2a48d20be3bc8107d292c48539528a89d8a714722cb14c40915e4b6a825a414e40a92091aeac4972a891f3040998da4540bb53d150ee9d922b889a93326e2669684495947c2045489995e7b851846c9995e7b942c088a9820fa28e6186192b266b68a394f14f2ec7b8891624885f88918a2f25893326c22a9792326e3dd5905994f11e32c3b92b2bc56cef4ec2ec4fc4bd572bc3dc518bb0bb55c51d2f2fc2fd371de898978558bf07d2bc244a93dc1527ba6622a17e7b8c12244ec548bf15e629aea082bc35c48845a261f4f717625a99a8222691ac21421ee06311a4489935c4da821f417eb185c9ee5386b93b1ee9983e82fd4144c4eca72ec1469791f1424fcc31131de45847c5088f9ee4cc26a50a2ac084cd490a72844557909ab8895913584122628bb266171105155042845c9332c4af4e4c9))))
(br 138
(br 144
(k 9 19 0x2c8498bb1ce3dd355e4c483dc8f87b89f4c4b90b95244dab2ae9011e22f25089d15d172588fa2a42842fc779723ac4ec97877a8e0b927d272461dea095e1de32c2bd2b17e738a38c115228e50935276504d712b2465e45654b28215728e5ca725247d0c91792e4614cc3dc5d8b0959054ab2304588a14ecaf059992c08ac8e62b24d8938fa19232a508c11521f4d717327a4aceb07b9521362049d0cb284524ac9820d22fa25e49ce32662e25095257a6210212f4ad6913d32415e55ce328e3bc9393b2922e68fab21de918565230c92b29d8b987ba769882c53151d7d0b9a3e564bc9611de0a32053d08111a27d314d4b929c1aeca8a9292050a7234b02060ac250d130c15e427c2cd27404ad91f2921c644c615734ed591350bb44c35c8124e4eca4824ce3276173276c2a262264ed5b0af206b089da922e68fab25c96a01e4e314e2e87783ba6a348698a3204a49425640f21de34ab21274eca0a92608509e2057966808a8a564f4a495932404d92b2044294625ca704f55f47cbb09709f2ece32e4c3)
(br 120
(k 7 10 0x9926224ea482653529214f4ed5947c2bd1309914b52430c4cad24bd2b13523e292a2857ab244c29d312a41352fd3f0af11355c538ac8a73ad1f13a4c99eac84f8cf524588a915929253a4e0b52045493b35cb304acb52bc4c4a188f51c1312bcaba264ad2f04d52b49ca70c11494cc204245492d42d4a909796a2a4a735cdb)
(k 9 17 0xfa9c8a70959661425aa265d86b95e28c9f4d447c998f752413e21caf16234d3f0588870bf10eaba3e2ee578ab88733c4f4d740c4f5470a4a8e48c1a6a586b94644c57a6a18511f2c46d26aac9de04f8bb28cc30c22cc8993e51a6a2c427d3f0b35242fc7ba5612f28c7b90229651c9395712e26a579de3e84d8ab2961429a851a5e0811de5185da5e2bcb31ee15e5f87b93e53a625c8ce99312b1229d85a83dda12841ee95ac2142a7877a660812b253a625c8992a4185411132861456644d5792649e859489b325e49e8a19654d5591520af3bd490af11f06946cef0a94bc4bc4d93e0a94d53b13ec789b204a91062c4508910ea2752b01dcb92045896616229c2fc53ab25244ecdb4cc27c4e8b90ef524c30579b60910ef27459564136778d20af946779723ea62608a486d9ee1492cce71132fc0912bc2bd394ac2929e92f2cc1224ad4936ca70db2924f5330b32560b335c5fa926186d8a9057d1f4ec99a92ac8899350991ee27e5f8a193335cdb0b352481857952a09921320af26523058a463e83e8ba0fa4989c96a0c10539225aab24e429c2bc7b15617e2d93235c4e4a10d7224305314d405fabe8f94f2629a87b89dab228d27524304685391451e4448b29621124c5892d248c4ca5612309916a16aa488549c6701f4b552430c791272649709b22626a6b91f28c324bb0ac9134ec2c64ecaca3e2b2939314d4265411590c94ad2f07912f2464c9352621323e9414fcaf2cc29c2e24d52f0a74c4af09714614e57891133304d70525432bc4bcd72625742bc993dcdb09784faae21c0bf256b9a3e4ec9728e618e70959862b28f8e70738fa3245a973132093154872360a32b28f8e725ea3a9e578a085fa6a266a4899a7a26a9c8a7a3647cd740d01)))
(br 137
(br 156
(k 9 18 0x26e48428d271370a349cb312d0ce4dc399524fc2a42aceb26e12747ca327c24e4849b95326a2a447c9393eb1867a5a5d81a24dcbb2564d52d096976c384889a9211f46d8993261d4870ea368f125a162338db2ecd115d10e55c3396ab18a3a964fcbf11614617336c9598a56c4fc62a8e2d49e8b1851a4e22c22c519228089093f33cd70a10a128e28e35c93068ac62ad1f25a51891896a4e45851850a8e35d4b06b95216a47d274fc18a45aae7782023a92a28e718b30b304fae22555726a51c51c5a9b62a52f05e5572de53ce314d4f43149e8751262c498a8e778a38a933c55c55c61a7e16aa38a90b94d430ca3a428f8548b119216233c9a96a16a4c8a384598a40467ad62020ea908c930c4b4c791f0bb5cd4f49c1de62862895152a08679322d4d72bc50413e15ea791611654a5613e2bc4a8a926429e95ae21722c454aba2563242e4a9262a981525c8cb574a78cf17e152a08950a927d3f09f09696267827d8b23e5d84d8989465f9a216b1924587197217e1412c4bb5741163095219e19e5d8519352fcd1484f7)
(br 128
(k 8 14 0x1ae22c5d9b626ea982cccf3441224c8bf12733c57a4651c64a7e0d13257112754c15e2ed2f36d41127064a4ea085997e27c18aa09ee5152b04acc950468a9a24e11f49c564bb33c142939ae1765f88b0d719e2fc658bb0bb17e2acc915d23eac9ee2de08b166aca4e324b198117657a6a1b608b27c22cb30d236d594c4ac93e30c4592714229451c429276642b2608a55a422cb105f88f9823dd591640bb17e7b9270f747d5903cab267867ad26885e48b2d2348458f71ae2fc2fcd132521)
(k 9 16 0x3bc7b84d5471ae1ae1274acaf11e2ec8b09395e7785d96664835c7b8bb22c304db12a27c589121de38c5784e8c115e2fd3d0c13dc6789e8892c4990479ee2bc608ef19e38ca908725e49c618a382d45499e32cf710e26a4dc9f5e40750f727cbb1462c97e1467787b8f50f732c7d09e97e21c4f9666885d818a5789b51ca917e27c7b854827427ca91365d9ee1c62a4ef09f2fc2ba52c9f9275645f8b333cd103d9272bc688ae9ee47c4ac6893e33cb107791615624e2a4af1763dc5f98234830849cef38c578bc8d12ec5e4cf07791633c5da7a06157417e68a7a7b89f89e9de30c27c7ba566281162ccbb5743dc779462bcb12e5310c30f70bf1de5a87b8b51642bc4f9861de3dc2c91607d1ee5a8598b50b320c21cbf274d156438c30cef2845742c4b506b9161c62844dcb11ee5aaf21826188f84faf213e7b8c49352b25f821cb513a679a21c60ef38ca11271a2588cf5a4790e3059aae58827d791de2f2678d72d422d5d13a08f2d46107b8ee1364f8589de1de27424cb11ea439a208f13e3bd5917933c6b8af504a90ac9023440fa1c89aa3e3dc2ec771262bc459ee0fa8fab20c3564cf07796a30c458d2bc838c7b9161766185d9663443bc7b8cf2053d06911f24c678679763dc408c214609d8fa1b4b1976ae88b15e5897205f8d751d4116b4f413d2bc8b3dc1767b8a39de6891f0204d724e51c9d23e619929086b8c302cc9d0b893a57a7a47c9905f9b61766891f22435ca904f4db152484af02fd3d36c68a5e47d5904093230c9892127cf1)))
(br 141
(br 144
(k 8 15 0x47ca485399e32a2021e460ad22024cc4d4a70af1167b9920d229429c9993a548a6a926b857d1f0a7053a7ab18459ee6b9721662826b9370598af3bc4dcd75a42e664a3e0d7324618b95253b18912a189304a1022c695acae8539ae345690b115e12326d7909b292998d72a422c548bf29413a9f8be9692f29791f30c544a993d27648c2fc408cf2a29a852d792924f5a113d3dc22c7b93b2c44f439cb1534b94c41367382e4a4a3e53873a7e15e47d2f07311f29cd70af14e25ead857a5625629c2e47747cf73ac4d44d49e9725743c9950d2266d09715544fd312a2079555350a3869214b913f1ce35d3d1530770fa34425c794d41e454a8e1a22ea3ebc84d4ef0a929caf85395e26a5f8c31a2b4854828e40989304a72021de688b9524f5)
(br 152
(k 8 14 0x6086093b29c4ac459621b6808c30ef1663bda10b31169a8718b31b43bc8f93327a4094611f1de519a22ba29c4d4d10ef48c176a88da5f85788b0a72cc2bd23093344b11732f26244bd2b3dcb909ab123122fd3d0ef204344f7022cc13bc4e8951b6348b212f29c2c429cc560c3bcd10e72ec2ec29cd129e0baa08a727e779c635d7904fcb122c5e4589a2678538126bc9a29786899e2bcf712f0f73441767b8cf14ebc868a9e8f83dc689620af4fc38ccf5e46b86b9b624653a665484985389da661b6a698a15b5e4bb09a92f5e4e301c9a24cccf095050af2518a69354bd1f0349821a2548a69727b822c1b6c4af2608d11d41821827b8bb17e6d8609668087b87b8a318a2fcb96841822cc811a22149a8c49422761372453525e5c9a154549)
(k 9 14 0xa1053889305650896041de36c9116615ec09b62cc428b92842cc685453053d03d4a70bb5142ed331869a89e93723e2cd3b29ea8847c990993dc28e7a9271794d4a70ef26a9985d98617651ca8a9e3021ee45a9a968624f50a70c91736253547c7b8ef0b911f4b4cf0b91664dcaa97e5cc9ba3e25e47c5f9ee17247cef0b9186678538f52853d11f1271726782853d3dc7789e97e08905d972a8a8a1de9d81dd1f3ac19e5ca4e1123bcf54d54934413218a64a565e4aa83bcc9166605490911020d718a489321de36c599920d7304678ef17e44a7a18256c24438d454aca910326a27a648609035e454a6e0b34f44f4c92c41869e8ef17e68a821334d426462549127326285350eb5449da3e292a782fc5da6a17eb49792a29b86b8cf50434430c14e4893535c9d92726453c6b8d22da0c35349a8d2b4830ccf02ec8b2445a95e186604bf1351356049392f2ca5389b8a69ae47c5f8a709133228453acab6a929e9e218607a97e4caaa24eb486d87a97e4ac28495916648cf12f19e4dc9396625e3dc938cf5240d25c5690991862d459b12206a489799208353c5f95d2666d9ae2060fab28b328a1031b64c84392a2cc68a920bf0fa3dc991221326bb1212210335c1ae8195e4c859a8abc96913b0b535c890978fa51435cf71452fcc950501)))
(br 129
(k 9 16 0x13d09ba661ce2bcbb0f533c19e2fcd12c44dca90bb3254109e8aca4e5789f26e7882c4bf0e724e5d8f515e26651cef0f556c678164b90cf0b12fc77aba1de2fcd14f42ba2fcc54ad39023d372fc27a4e4bf4fc55c678c14bca3826cb311e33c32d4f49c33d3b159272272a384f53949c53c9389c92a25625493932a0859865a4e9a95e808bc864c509329a86ba7a564564a284f4cf1322e455c970959534f49197e688c49594d5510bf3241f428cc90914bca28c117217e6885a8d113230c5ca7a565491750c31ea604b189995e15ea7867a4ec98578a3284ac87a861cabab221ca398615ea78d75450107511e1011a2c98f12e2978a29270ea2e4778534752bcb11351861dc978751ae5f83c42d4b164c33c2d4518ab51c5f9a29e82bd2f0d715e788b912f3242d42eca3156688be5643d429453c9a9723b8589d60ee6189795e1a23c4aa90e1d69b82eccf18525e57a8e17e6baa226a1274045895e25e7793d0af27a4d4d72853947c3bc3d495a8e1593d435d2b274274779494bc126c29552f2524e71594dc1de95a4e28e534934ccac83eaba1424acb90a13247d0c9275510f51a62745f8c22b2284534ac9923a8b50bf3451f0aba3e51c2d46893a49d3d0284cb05ca567395e1669b89ba5e24e1a2a18ae95133a959330b94f4172579ea778758d315e8f87a91f27a504bf2c450447d330c130c12e2ba938c347c47d3327c49c5ca7a2e6978579ce25e23e4f83049f49c478974dc2c4608545592e4bf2ec17614a5989b39c1f4f515930c2b23d51f2762661868f94314322c5649c96a93823d271367395e1334bc6197e0a328430c3e88b13e266499821465284995e2925a86493a6ba021722a4808809ae0b91a2778cb28e0b52e4d74f42c45489393b2e4ac84f4b9152b08bf05497268822d5d20213a689413d54315713b35c4ec6b8af1a21ae61a8e147344ab9eaad830d630b949c2ecf512d5651f33d21)
(k 9 17 0x54c2cc57d2b5242fc4a92f16614d1ee0d34ed5927c2bcb34fc21c564c30bb17e7a9a29c834d391593454505f96a08d29cc915917e24e5189d8b51564b9320488f52eca71562bc4c84c5490871125253b0d7264c10af176678538891325f87a83c83ba72b98b317e4acc32541864ac9510e2567b84c9492722cc770c31632cd2f2842445f8f72b231212aac849cc316a608a11644c45385f9862d5490a704e94ec48972242bc49cb51863c83d8af17e30c958a10aea767a83dd3b16c30cab2649f043b161462ed631ee27230d450bb53c28c7b88756464d2706784a97624e618f75653b3453514e38c438f51731ea8f8bf30439c5f8a715e49c9d0af21417e304af2d452812e2bca70954ccb10d3284608608ae8ae8fa29c4796235c618a69424580fa47ca72c44ac9191624e50b1234826c162349ea0d29982ba4d8d29b83495e0d26191f5657911f2c225cc114212e5983e8d12c4578579167a8a504ba66cc8bc91f30c0d2aa9512ba6b8978d1116b482bcb108b1a42aa588599960a193b5ccb52665785798647d5909d4d452a4e3c87389307391f564490a697d4c4a10db12a348ac96a09396a30c3487d29a608f22b22d4c49a2a4836c6916603495e34ca1254284a51762d4ac852829caea4eac8698a30752bc5287d2ba9884596a588938f50c3564588b5345390a123e11609761cb595e1762145296614a438979869d8555350af14eac8468852cc27a57cb31364fc4791f65412b5ac8b08b29ca549c24eae86098614a9984590a274d732521))))))))
(br 115
(br 160
(br 128
(k 7 13 0x10310d4ec9a933103103224d728a1661c6a48c749c2c53145443415e8688b3244885d8af4e4a48994ac0b12ea9585d599292264b349c6d8c7064864a76b888907d254294a29321921f54940d1909113d5744a85985da9e8193515512a33c4a932132868b123213d664c953c9a95e0952942ce8694612219e4c95e5753b09927e16636c952565749a9ea4c523)
(br 100
(k 8 16 0x1d43bd3b0e25788c9662242324855327a6b89d9460a323c6b89149c28c588b33d44f41d45fa2a23228c9e875a2a46c9309d22407135ca91d6232598bf31436cf726429e8aa1a12f11948c8390d23649cbb2421554ac1d690a0e13a0da58860a423bc274810db2424ba3217e3bd1b4cc2422748690315e31c7551c1ea5d9271d632cf71f4206245372564645993d16658a8a28d1926a2ea9085148c97e8d90727a4341cc998a31de1b6478c712121a0e6958cb2ec4345d9669d94a05299624ca917e28c5b8b335c25e958aaa0e18e8d89aaf223c5e51509094a5448d99527e32a2a831d651f423d4546446441ca52366553d3ac49c5192318e2ecf518427651d230bb25624cad8ad9273ac314484bb12124cad8a30a54f460d4748d1902ed193143ac9314512b3ac6ba8e296ad93d46c2fc2ec464b31aea8826c77962a3a0613743446d2b3dc8b)
(br 96
(k 8 13 0xef13d0914c4524e31312eca7a4e2924ed371790891f44dc910ef18d3429ea92514256a28af2a4589163ac314d70bf2d43e8914c51b0990af2a4c489eab2918aca4223649c2c43a8991760a95b51b4f426654471ab29082ed4f2924ed1540c2bc3ac204f55248d86b9212a435c8909dab23d52309e95e3ac6b93228a244a48a4a768aa0e07b1062764a8a609948c1564ac5da66939ea12b264eb0449b643828c8a8894cc5d84c9522626285193a6b815ebf98d2ec525471270a340c7788a8932ccd70a4858902b2a560bb1ea49d631334aca392a2ea0814ccd725651cac94d4847d09f15b2bc9384ac9335c564988d728aa380b43e9ae2da578aba625d81f4af38c2425d8e316549cf522d19)
(k 9 19 0x67a464ac2ba959373dc999270b18ee1224fc830cb55433cbb0af94a958eb0419165784888b15e33c9b46c14a4ec4d9272d40478b29d8712f253c1c446c818ee6b94a49c6109b95e2d483ab229a6447b90d03b9ae0ee8d8429d6bc83ad792aa3dc2bce3564a4916909522244c835cc511224c5d8628930932ec4a95e33c33c0bb204629ae255310890ce0e60f65da3611e718558e324c46ccf1331c633d751754fc4e94a0bb1ae4ac1ccc51c61025994a4386d819ca52554518418a214d7052852843a4eb19312364fc1049d5f4c6811ecab029e852a9a10ea28c222838844840a7640c8d92715e5da7a24c7189d18a18a29e23d6519e38c35cb2a8e3094a0e22055903098a51c314db1c6a2838d1b27a1c69392b4c48b06b9270e325633820cc71ae15639a3612b31ceb04086b8812a4a51d627c8b12b11b35c1852725cc50c727451821c51a7218ea389991b1566b99e19e51c4a83907d4cc9e8a38ea28e36d150cf1ae4995e1ae22a1c4af0af1b449cc70a528e4e97e4c80ea368712bc24e4e4368ce1548d83181892a19e868594439156646d10d4e41d44fa425789c9d6098895a4e36c7a87acc85510d4e4454a6a425d8fa15e3d49715106d0c4434a326407540c9589584f9994fc818621270eabaa423e93a0992625789b10e294a90810a905187711eb8a764e4a503e976294eb0959d62944aa8a2ea3ad311271213ac2464a97628c3ad713d4610908aa1c6958409761022ec2a8a50ba2542ec710f41ea5d9271d651c6102eca51840c2529022623895224e15456ceb0bb24e7a96d2623a8a28f5264265390a5075176368f52248b2c519))))
(br 154
(br 128
(k 9 15 0x8308395e15e6ba061822dce31034ac35d2120e6087b96e4348792b36c2c4638a332c14a25c890ac9b662416495304224b11495e41dc21d2715e649392ec12b30447c893d46b8ac8b149c2c53912325648493992ae84e467a4e5d93924e5650f19e24457a763d52312314b56507127137564c493948443d3110f0892b2256649ea1593d5210c14c4484d75742b64c5235e43242bd392922b22065785d8af4ed231ae16243d3110d2be938c0891927206555590cb284564791595e49ca42a79161394ec11f2953b56414a9d8fa15e438578cb24414a9c86590d17e38c8f8b3564564818e3166a4a4e09140c40c8935c56450a625a84ed3710d27295895a5e26e41d2108704a9211623985d9669d8959ee192518599968f8958589590b328c2c4519969d850cbb146438b89c633d0f013a52992304518254a52249ca761ea564910a31829882c49ca76324af48ca70c91812bc53ca513d56436c6b86ba1e1928fae2057a4248d4f23ea688a895a9a57d4508f9ae558918598b39768f89c956484f5059a7211f57c59ab25252715115d2de455592722aa9397114f484a484a8cb1564e4255490f52cd1f4ed33)
(k 9 22 0xd0895aa214e58a1a4cc918598579c6276588978b12ec29c28c9692f15e5d92287850c1f453a3e2a295a1e23e8a89d87d0a72c50d0c117610e4ec8f8c08d745446d5129c5e54d10d09d46c7d11b0f51ae4eca720653c8f90d1331f5715241464f4a71ee49c9c903246256879166482fcb5071a1eb484896929c2457910f15e43d3d26e53c4f5271375e42bd5b28e38c43ca695b48c8b13b47c564bca1a0911b51508b15e6783896a5485d8fa23e38ca781847d29e5193d13b0cf1569794e21e1d653848a5649c8f886a3658829d1b2fcb910f24613d2e51b23e5e4a48a922a508718458b102f2b8a7a53841962454a91220a9455491728d82b257a2a3e858a4e14913d2a458a362cc498e30a72ad1f12b2b21c68d92723e4f4588b92d49189e834853c6b8b8af231952538588fa2e42e4b543cc14c44f41aebc96a5442ae9ea661de27251cb10ef5e42f2c48b94f422c9eaa2a7851cacaf238c4f54f4dc2ec2ec4f55d0b1142538a3972b48998f217610e2bc3d44393b2ec5c8cf29c4c4458b919eae857cf54cc294b52a41f42e4b505c8b19529e8f513b5cca70a94ccd706b8af4f45289e9722fcc946c1ea53ca92d21ea2ba3d55f10353c57875a9a17267a8e0f527c53cbb5fc29e548b508d96a5c93335c2ec5393356415f604a90875645654d55420c2747d14e64a0e2622843c8d70b14e415eac98215e1ae5395214e564c945521))
(br 145
(br 128
(k 8 16 0x9ba0614f19eac89915d2429c936176132a7a3293856c9ea062561594f50314f36c4aa761654f4ac8518308792544ea768c90d08c9594ec53453d5113b564c919e9094a0b5434285391362c42ec528911a460a6213d6244549c827eaca9e4e453d894f440c869152424e48d60c2b22b28693113227ebc890a32a7a9a0c6ca85d84aa6229e86903122264cf1390ada06b58564b548416681a6621a4854f15921a98a4e0adb0a40d392a24849e9311211c659c36d0d031a424349510727c234b31321b69f8a78b320e81ab2151454a6890a7a6486488b14e24229a3e8952c4614679328ca765789c91959cab94b26e50ca795d36c175465594fcaa89c89ca7ea689ca560a72cc95a7a182988318cf2ba27613eae9824f4aa939484f5)
(k 9 17 0xae88789b91f4cc4eca71325749118129a40ca10a32062a41329b91f166206958819de5885a8a3284b90959724544ed0313728647ceb5442aa778b90a6a56312312778a6a565e4b143c29a4eca315d28e15e5384ed7d048916a695258a1a17218c2c443c634341472c50d4ec15e86886972244cf56415e3bc2baa6a5658a729885d8b382bc8b5349d9522e4c10609ea1627585149893b2ec4f4ef27e2644dc7791f09322c988bb58c206314598ef132458a92629c83bc5f84f8af2c48b4ad6b0752760bb146a88b1a7a458a8a5607d1624f5b1058ac698a9a1272dea695151c31a2a2a39622e4cf09f1924aca8828d0318e49c60a8e4ca9e1722ec4e95715128a36d1b1d611695828cb117233caf06795e27275a7e1de28c5d89da563acc129c5e42ce1ec4fa76ac8930ea27a1d6549321470b926467ab22b2648bb0db5942c65c8a54f48104c8bb036b629d8cf564b29620a31925c89d1810db40caf0db2065d8819d6a8858d672a69889886d8a92622cc4ecef2c5394cd190999922664f8aca720fa574bb0c907d2ecb1a9e1362e49c96a3123243e854519075a666495d6545a84c57d4e47508c8c953c608f716724e5648ca7a564565271194c42a4e353c2b298aba4581769e9524e4b508b27a50c4349ea9e7582bcb127a5c8a78a7a0e99a9a232172324a8959097952564a79311d6aa9470b91634f4a3a324e58329c27a27aa789594f27aae8f5262c48a6a3216f15e8c8a5312a88a6865551324be9722329c82eca88818fa5bd4f1ee38c2c65f5194cc434b5077899ac68c8434af1d62ed4729c15e8c88ca9e8aab29d824c4296a0af2c6458458bb172a3845a7213e1725d96a5485c94e2b22e42ed1920451c4585cac6176ae855c8b53c575390a52d42a44647529cb133d21))
(br 151
(br 90
(k 7 13 0x48850b420931a43e84984d92223c409522562568684357946cb909127e718db43c9e875a2a47d594c44ac2e4ef1b6a884086d8eb564c10c121aa481765c8b15e41766b94f2a4a68958d09721b698a720508ea35c9389d5f5490939762e5594845c48f838d3916686893a921c62ed210a49762bc484ab12726d031394ac4c4938bb31d01)
(k 9 16 0x2d24e4a29191651d640d4908c9761152ed2113624215e9c9c62766dab21195d53113923e2724c4a4880ab2292648b948438c81a4e17623e324eb28e24e6da32a688d828c41cbb434b91315242c4c110d3248a8b48c10b94e4bc8c90b1564565154855d0a8a3641c2450d0b31151426491f050ae286a7220660828cc11b60db43ce30c93ac4ed2b2722b21ae8d8db0579b675aa20db43c3d457a8e4acb105989715e31c589d628c2c4db53d190db0f71c626c4986d9661b6558c75cc26c8aa0620621e6d86d95615e63a8e13a2cc5793918e9588c94f21a4ba024c822a6da7a47c2545c8ef0c514a254db1a125c6d93f1deac8bea722a636c77aa258856ca791f4ec778648649b62a4d71d6b881723aca3ab2594992a260a320d74648a94f17e33249c35d7128a4e435d1509747cb3025d5323e5993f2550113917249d03077a360933044b9471761265484c83e8b9304810815c51927240413260a4ea482ec5ca3240453d5d1920a929ebcaaa53411e518bb4e429e41d5911920e7584b85791e93853d072322329c97229e172ca9ae1727a8a60baa02ac8b8aaa3248c9392922aa2e4a4a9a3ea429983050f15e1cc558f712108093150d0d0a92dc3d2043a8e627658c3307314c5582056311950c634ac518ca9710c911f2e53b2ccbb11f13923e2bd3b11943c5d82929d9662e47a8a7a9624d211212ad3313d0c10cf2a458cbb11928d3104aa32a884c4c152426c524a332432435c7a94624c304ab1312664acbb0ab4ed2146c1225489891b4aca48ef20e4e48a8519012924ed0d11b1764ac5785784d9529888d8ef4ed190b89952bc4e53b11907546cf50a79764e4b90f7176aca42718256989ee2628d9070af09b2a45d8529929086289d1462ec4c50d08a99257a021521468d84295e2ed1936ca7))
(br 163
(br 128
(k 8 18 0x22a1ea909274ac4ad0721e07ba56419274ec1214ed2718e51849d2b060956908a34cc5596aae89919e53c5789095d1321324854f22c11690949254434aea7e9389f1274ac8c89da0e21a879c6023d331332944d88b484f722a15e4e5190a7a424ad0736c18e4ec6ba322d42d452852a9e11e4da4216714f5649e93946411653467a9e2669d89d89da666496b047a76164b5484af02d4ab4eca2a560a30af4646552135c33d432561462bce30e3242558ca8ab26d2740c5240fa31c9f32d1f)
(br 144
(k 9 23 0x46450931292554648529310b14654d10311f2069dab20eb1763dd3b2e43ac5082ed3b0f71625597211b2ec2ecf73242848a98eae8ac8588b48eaae8a7a9a454bc9821c63aca683e82854d2950315f4ac17631c758f76253b0628bb13633d031d638c83881aa6ac8c09590cf2950317632d3b1d662cc19731c65eca99631eeb883ad89069152508758a109b40cc92725645643ea922367aaba2064dc3d51b5e4256284f51d620e0bf3dcf52c633d1b2764c419e51a4e10727649caf1d681ad6458a483a8d22c4142819274e40e281ab22f20ab4c49b2a413d2eca49792a433d0322a1d44e9ae2f2564c111b07b13624c6927627a40881ab25c96a10750c0b13ac8ca0e324750755c40ea75a3e146678304d71922a45c95f0753ad1b12b09346c719561061d61068da3e32cb988ca862869587a9c69d94e2562928a8f712b2324dcaa94946c2fa8c8eb56432cca8a48cb3d414333cbb196ac8559d68381d6548b941c7793153419eac81f4bb07b2e46d849a5657871a4e0af3bd3b04f8af41ceb0c91420fa608b519e15e304bb13b2e4d740d33)
(k 9 17 0x49d030b91ea49c3d551142879372660535512e50d47c8a88684cd372b24f41335b5152769585ca3e4e446cb588d94e53c99a5a182938968a1434c95242ec58843c9996216295a2a058a2aac94949c3ac95a3e24e0cb43c0e32d55949c692568684e45196250827657a1e3dc4ac5387ba2a13f38c22cdb0ef4cd0f2c415929a869624cc2c51549c29d1f2a44ac5390f10f49c8f9729882fcd71b61b67a8204a9095a76588c111b3d41626d93d49c2fc6d8408c12a4959ae2ce46c38d3d0af0a32e46ba062fc2fd2b0bf0d7304db26421e588db18249d315ac49c8388391f24e5d8c19672b233d510a52a48b0b1136b88c11728189888b4ac2bc314db256304b893224e65a9e0cb1769d88691b38c1968f860a36a48ef08d95228c579b614346d2b29c40c1562ece314618228c50cb940c4fccb56441c29457a06588718718f67792b06ba0646c46c819562065d85c93b1ae4c48d946b3849d2b2fc28c29c4787d4eca285d9ea3041523050f4c412e988989829384f8af17628c4988f35cdb4cd19)))
(br 153
(k 8 12 0x23617132480a2aa49510a79952e23bd810ef2953d3243d480afa9089e92d2625c83ad1f0be95e0f54851f0af45445471a0680880a0e16f2fa98a1eac8809270b347c40ca491f455392b654d811535b42cc6d864a06a88baa4229e5b465cb3a5a23e5ac59d1b4f41b66b9622ec6294a09f2a4af4c5710db4e42a46da920b1294648b894f36c28c304db2e2a488d903605651011b6145205812e24842bd390bb1461666d843cdb23c325750db35c90aa222a314a885d90f2c5315f447c38cb90812ec2eceb15e1521665790113e6284b92e36cc10972c4b98628b920427436cb13bc99262518db12a2042e5810c95c4988b883c95e304b10c522a2745d98d30a908fa0a92c490877a7a2e46d8a30ef43ca756519)
(br 90
(k 7 16 0x5c931121098962548911822e55917652a062ecd71212c458c9120e564a49511122643dca8942242608b96241216256b2e215e0f248ab2256448b712129414a9392b2650110f15947c908989622428a89584c9892b2869311034549091f40539)
(k 9 16 0x809651394344c51510d262176808c947c40c2e458a3e19256430549404565154842c42c42c54d2ec2ec2cc75a569089c90f11f534a315b40cb28484bb23e43d590bb27e6da32058a1a4c48d9724542844888194636d01131142a48939312365a4c110d2026489b89f1274044054f1c63bc3dc8d8bb18a24e80ade1714e4609890b9524aca3e2b28aa42ae89583250118a202958b4a7a15267a4225a26e909ee41c1312b2588c14b50f06da1e21e9e9012561ae10641c2a4d72ed0317143c8198a564518c910f4f440d0105995343cbb56c2b216d294ab9625f50320267a321921928685a50f4c48391b0a4abe3dc40d4f1de2369e85899e1ea35d014855d11b2061824040be80a422b881a0240c868be1ae8d857a0e206a78202419b625658a1e27cbb0ef0c524e8190d0bb20619651a1ead8519212624044889ea3612740432c818c51272cd19262244b133c146659eeb591625a2a22e24e48091f25652825cc536c43c6790123eaca321594055d0a48eb3142cc57a2a2742bc6da0218e2bcf732430422a9c886a3e23e8dae22c45c864ab212b4e55109d09d4f42bd1509527a21c27cdb3142048d99e172304e305658512a434392e24e4959628c843d7310349c8f95d4056b2644c4878a48a190d27a36d2b0914b4c913d2628d828c46caf525150b908aa5647c8785496921e8da625888f812aa4a364ad3130443c4f48a90d0bb4e4a4a5641c12a95852a1a8fa022a25244049593f15e0a34dd4f3dc7782dd390bb56425cc91ea272528b947c5a4a485d8c4a92b58778d715e648b49721922928f8ef19eaea369085654920e434182a4a36060a3e75a422366d82a2599d650c71a5627246ca30519764ad0f08f9d62a2434909763bc32d0f0b31431435f4eb4ac6da9e2ce759769096f2c628c2927593e46d1f1731062cc458af1c69f847ca921a83865a1e3bc46c519b60909768f90f4ad6b464a7))))))))
(br 145
(br 140
(br 119
(k 9 18 0x99830857a7a28ca710d1dc4cc9ea0e4548f829d8f23e57cc7057a66266588618a747c8a96e28a5044cc4cc938ce9d90315e0af2c56f10326649830d3b15e2ad1f15128224c8f9034549f1450549a22e461afa13d6243ad0316d08b5f4af0af47c7aabe11f624818f52a2678ad91f266162a8858a8a9d852c56cd12be23e9f97d5b49e89baa24c8af8cf1122d45489968424e1a2a89335b4c089399e3d459c5456d5f427654a8aa0849d3b0c347c1f43493133c2f254a8a2a227a689722da152a28b90d2588a09eaa6a7223e23e28c4d90616e4fc2c9ea1868183e956136718c30a9162498589162748314e106af8a093257831c1dc5459527a57830ccf29e459069d83d9071465893b23e24c7195e14661c93a9615f2bc9da6611641c22ca312733d0304da5e28c579a64f8518c704c8f613a4d84c9b61b631ea69625784db0615e5346384c986818818bd95e36d5f030d0308f49c8b29667857a3e1b6534618b72be33cf50b51a734c6d86d96e1021b6a893d30c40d4f4ec6704583c94623e6984c93a2066888a903304c30b126c272a082d56d16e588655212725b42c4acaa232a24eb6a8268836c590bf226254996045644e4b10b149c38a6214e2744c8b13c44f4a69150a89a2b68950954c4c12bc1325794d0be95e58840d5924e4e84a9815b4f51d54714113b4c45442da5156f4c4b094b0af56ce316f28a25e28d6d173262a6a8e15165515031d2f5b4a28b694d16e5885b951099162a6aea8fa562ce18227436c9095e538890a724c2bc4eaa20a0ada564a695e29a1d6a88a728a608a695127453ca095216611e57a7a5885789313d2a42bc2fc9d1121272bc2cca92c42bc398a929c2763d4b113a60ab215227658a8299840c7594d2c43ad2f47cc9)
(br 117
(k 7 12 0x182908c123d270c136cb70c6a6650c9f15e31c2542bd0321a31c58a3e2ae47cb2a5e27e2de4cd370b3a2a24c9f98e2823d4ab96518e97816227451ace6893f47cc91372ce55c264c32621a227e3b84f8d12bc59d0347c344a70a0a6e2625496e14e4fd2709313d29ca09150833145d98e9c8a785d54d4bc4ecafade09916d2caa6a5e578a794e28a29e628a731c29e2d45193e2762bc27c9909f53c7714b25e638b293b0a3654a747d2b)
(br 113
(k 9 17 0x4ec938b713b18618c95162938a19b613d24e83868ade558254d10b11f4b7127156ab85385b9a29b95e20e14541c772a62e49f0c6a4e5f8236a6ae65442f2a6aae5952f0aca1a0c32dea6ace8f8344a08909671892caad8b9aa69382c52712724268aae578b297e24207949c49c4a89922c549a267855d73057aae34d53153594908b29ea9785da3e15724e28249cb11720db544b0a765788b1a62e6548a69ea9fa721571725782e4d312f2ecb70a08c32bc15e9796e3b831257a3e9f89784593e9b89794e0af2acca97e95819e6595752c8383d4bf0db19c19c5a99e2dd272660f54bc19ccf17e8d8a6849d4d55c4ac4295632c2fcf50c347c54441c9f23e9d97613e26c3d5211726986d87125611612149ca70954cca089909d9b69c86787727c504bb2c44ec23c538ea2ac0eaa691612a49899304484b904593927a5e4ab126116678a70c1264a69522a21334ecb7825976ac94113b4f41595bd2116f1529fa262e45b53915916523c3e94117221a5056d49c53424e8993a544674b11214f531344af51c13e618cf26e4bc9f86889b97b19e2cd3b0cf0cf4ed212562ce9f95e07d4845649e89eb2a50430c2c47d594d117d1215d49549c09f55c90a0e23c5cd3f1652ae5f85345653f2bc2ed574bc1f4b38d316a6786884aace93a2613f2fc2bc564c14bc15e4f8b333c485273d501)
(br 129
(k 9 17 0x671270ada9a24ea3833a9e2accb1b6106b395e18613947c65830d2756c5d95e3b88f8578ee9f859c9395e34c1a20c64595e5142ac9b1ea15e6195732c8f05f55b23e36caf4dc11e5a8d315213e558b117232c2544849f2ec116ad98680855a6627a8f8999263140d1254c32ec4f53b16229e49ccb2bc176528c336d07057caf1413d53723e26647d672ae41c27c9984f976938b913d16d28a939570938ce9993f1511a28f9865f849c49caf6348f8528c304a9a21f45895e838578bb146266578d32a2ac86194a2664ecb913d296a2a0e49c4ec2948f12756c8da9e2422a25884595e1a26199614f2424791f3d547030c629962b622ca093d2cd270ee55c2bd4714547d390a312712759ca395e1cc27e49caf1f441c628b34ec28293890a9e55ca39ea146276564952ae49c264790992945a9868099e28211e6794713d0cf13d2ed2714d13249d47256a785349d0993145d89326c256a7867a823454511527a2be5d8cf29e9d88095b10133c5992b28e2564f51f30cc7)
(k 9 13 0x4f97e2dc27462865a02638bb028c9f4bc4ecc70992fd2b04d9ea31c31d3b33c2fc2dc9f15e09f274c70b933d2104c95e23c5bd0118e0af49c224c711e8a822ccb3142fd39565154849c9625795e4545893d4fc2622dea1962938808cb2766389d8cb315471271410954bca78b289549caf1430b72869b9ea31c9d97605d89d90a9b94a1969385b9ea10a49c7a97e192404c70951271ea4c424e4ca2a3a82c4752423249894e12a22c5449d94e8084dc9514e2865cc8b2ecaf46cdb23e28e15e9396f2665d9470a7976a8ace23e1769e85791b0b3ab2aba025145bc2ed6723e26d6331c698cb11304794a29c93a7626c0c713ebd9274ecc31966d8c096310110155c64aea4ccb09572ec6899eab9335650102bcbb1a6aca8e5457d052822d3d44c5cb1e49caca9a049a02638af5cc50419eac941314cb4844cc33c33cac95e588db53c2669d94a29e564b912f30c534c6a4e5d829caf11f31c6984bd4d0db4ecbb58c36c242564cf0af4ecbb18632d4743507)))))
(br 156
(br 129
(k 9 18 0x3bc4f8c715e1866289d8ef56c17657aa29592719e51c2fc17227e28cd133cf50b30993d52f0519ea778979d61a2264598599722ec2fcc530c0f1162478c50c52bc509960acaba605671635e430cc53bd470991593c42854531c116678679125842e4ef1d632c5f96219e5a84c986479550af2841e4588678ea1ec6196615e0670ea5199e16244a660bf23c6595507b2ccbb159132534c549d3d10f17e19667828ccb51c1962fc3b8338489964bccf05f99e9face55ca39ea0934acc70b34ec08b2c2678678a356c4f8bb2cc1e44d98e1862ac22ccf1765f8b089eb162ba5f4af941266b3857aaa14a2844d87708f316578bf18ead99693a020b11a2b38bf0b95141566782fc598af17667ace7a87a94555c51c5d95714727ceb0b513d1a20bb23c3d95e27d4730c2a43acaf1662fc2bcd30679722ec5f8eb3442a230eb197617269aba1725a8202518d30752bc309322c6324910a30cf2bc56cbb3441e45d8bf2e43bc57942618ee1562841011e5590d16045096d192619450a12943acf10d12b23c467851a025798e8f82c4af1b62cc11f3ac658b691f564af0aca8e1a28f8c53bc2bd272ac5e42ecab2fc284a398e2e618ed197d13d2faae8c096d18d575590ac95e2e6758759de998778c75e55f0404f52fc8f8c70af49c5cb060af47c778c71013d43bd2753537)
(br 137
(br 103
(k 8 14 0x991660ab136699de2a4b928218e2c42ac2ac59caf31c9916a0a313628e6993212a1364caba1765a84d87915e6393e1a60fa26d5d2d65045a9668082a4b5484404938c72c24c490834cef244c3055ac649c20c63a5a146338978ee2544187359c8f9472bc23e5785b16a31ca593b1969f8bb0a30b34ec2344899612d28c830af09520cbb13b1962ec9f43c28c638638fa2f259caf17650c59a8215e15e07d2dc51ace1629893624ca58b38b74ec146b384198e0b720d530ee27cbb3dcd1)
(br 166
(k 8 14 0x13f15713d49caf0bb1791792c4a084a88f2ecaf4bc2945d84d9124f46298e13230c30cbb1475750f14710f2dc5752f09547c1864a95e099254788809422026298e0af13eb38b74d42852134c28e5b86884f9268f86d98a2ba314c70af2825d9d60b90d31dc9f26e1621a2ab9530ab18659cd10c34fca0a5e2d6878ee1a22e46d92151c505372bc2ac98857986574a0a4e1d616a2ae4fcd118657847cd120223e589762426996e718bc95d0930c711268868a6228e2dcb147c16347c5b9a29e85b85baba15e9394118e6284fd470d12bc504758b52dc30d271a6719de2564842dc63ae609f484ef0b913513e5ad0126412b4c4b10518d32c4b918e16218e4ca02ae86392113e2bc778c950412a162ad8ab926578254af27c1cce30e32e45d82bd1f24e55c3bc57ace4fcb7344f7)
(k 9 18 0x1c631c22c2bce318e1f8b30c707e758958b318e69849c7188098ec49b6159344a09792fa59d470808689c65788098e47c254d330c5543dcc08ac9532aa56c9303e97228656cd12c47195e0d13dc49a5a1533dcad868ab25543dd6728e7a85b55b2aa0af1ed3547cef13f0ad9474bcab8b691f4fcaf11520269a3e23e264c515724c5d8629b66383ac69a5e4fc7189fa3e22d370b29472b657a4e23e478718254419a2578eb0b534c2ec8b2dc24e6d93f1462bcbf06493f5042c44acb957422d3505fa562a49f859d0118a2d68f957101284c711e4c82a450957575213dc4fcb588f96e0b7455670c74bc56d270a911f3442657951c59c2c4993dc28c28d472d64bd413bc4d459c9391f3bc167614be8b3a6a4caf218e26a77857a422a45b96a0e33bcc30bea5e26e5b8c496726a8f828c7713f2dcef12d1de2ecc70af17647cbf3442dc7b8ab98e34c55ce31351a27a8be96d1ea77871a5aa0b4e5587b84485a942324c708d27c484b309096a16a9384d92a6d85b8cb16616a2cc5798e2fc3dc9f026d272bc4f8bf36cd113705c9c62cd270aea7e27e8792f2dc38c9f0939b61726997e202344c70d31363445f84698e1a211690846a6a579ee3186384045f18a2bc4bd6726e9f838caf49c1d668a3e25e24e578689b634c8f8b92dc2dca091e0c749c1f51f1724f86d9352fc32417227d5d4844d4a9064a829f8468a1152639ee558578d31b627e5f8b31274d42e4549ee1471d6578589b62fc599a21420c536d3d06da7a7888d0eb3449398e4cb0618a2ec588b708f18e2ae31caf0bb28e5b88a90118a9f9b618a7785b9c60c2aba6987898e1722a4e31a28f8a0828cb114231c54aba1de504c90c92641ea1b44196e38c47cbb07b14728caf3445749f8699de4842bc518bb344b93dd3b)))
(k 9 19 0xaa94d2c4af1420f50d12bd1f12b29c4589b09d9a22d4e32dc5983d45289595d1a28f9ee1a22427b95e5d8264519313dc9397e0f26182ad2732c624c70718790af1863d4d1484cf012a509ee264f50b12bc619a614238c262578792c4db0b90af16330c4d42c55947cef18514e7b8778a918e3dd4505ca3e09fa565391f0a70e323e2ecd12bca09ee23e6187b9b69d87781a4ef28e578778a91b61de4bc514f7344585210b0956a0a6e2761a2afa562da16229c77a6a1565e4a28b3aca68868a56145344c747c1422bc8f9569e9d68a853a5636d311422644c4f11312d436c679520db4c55909892b2c44ca8a0d31b6988ef4ec2be5643a93b2ec93899344648256989622d43c5331321b6548538b516b4c499863a4e8086d93d324a50952761ee958b327e31c59c9fab236c5f4c48ac9016942aa9d895996c797909389eab2678db2ccd109d9a236c958539de788ac97d0f74ac63857cb13bc344db0b512212a588a933c4ac5aa9a988778db324af09907933c38c548af14e598b707b0d133c4797608b09593eae8a72ecf70689765f8a693b1267783c845a561262fcef1352764c4958ee698ac8a58a6a6214d5655b14d49cef0ef26269816e27d2b3dd3b28cb915f1764ec7187787794638cb90be95927a2645e5431660e62cc53a3e6899e146a684f8d1276508658a115929a2ece312b34c9d85784992a0f24bc9f16654c6386933d0105999e0cb344459460b3404db2567885f8db1766498616e08b33cbf13b4ac47c1a28f85b93529c574988419a2959ee19e5f97613e2645c8cf38c1e22e4116579a26786797e2ec5b96619e19e579861a228c27a4c4cf254cb04a9434d42552b1422e40ce808808ee4c45b9666987889918614638c5b91629c4f55f0d34ecef3d50f)))
(br 172
(br 128
(br 129
(k 8 19 0x12153c879370c541c2ac478b31762fc458910cb27c4f41469e92221a9a92133d270b999620e23c479371ed5f17e2ec4fc4f47532c20e6587e0ee6d890a9aa78ab09099649c1e50733c27a49ccb15f36c558d30cb33d47059a4e11e6d8bf19e4c841ccf4ecaf0c727a2fc0c72f247890aaa31451d0d2bd4f26c4cc9f8878cf28e4dc2ad07574345550cf2cc3c42fc6794f25ecca823324f89fa9a0d341cab85199e2bc34d374d44cc59ccf1571a69b92f484f506797e43c5cc4f4bf13e43c67abe04eabe2c667a4e5349d867a82b38ad98e276ab83c92721e31d4709b0bf59d2f0c70ee52ca394d47c4f44f4752be1634f49799e15ea3859d3d13e9d85589f574a88558544cf47caa93b4d42ac5d8af2baa68aa8aaa5e51d2141cc3)
(br 113
(k 8 14 0x86822c9995e0fa5d9620f252836c1f4ab17e4493a067a424588913e2ccb511309f1731d42de57a7616a67857a7a3c855976688ae8d112716a9e93102d9125350d2444844d83a8db1214ecaf22a0b34ed350953d44d4893041b6579271d4448951ea295830ab9a2a685b8932ca09315e4547555c2ccf530427c2bcbb19648827c6d9ee15e15e90a4e53c3dd3f0af41d3b0911161e4468a51a62544499e2c89a90f135254a993f1354542c46785395313b234db0589163b8a392a90829caf0bf24461a1a348ae8618db0db24e57a6a15e3d49f06182d8db15622caf4d4429a20af30c2bccf17e2d5410f727e13e1dd354545744bcc324e4ecb31572de2d45f8454af43c4d52743499)
(k 9 16 0x25ea389782ac77141264a6a8e2ba9e98e28e11a4f4af2ba2a663a7e15d2dcb792f18e5d8594c70c72764c537063aba2ba31c5fa420ee31c5ba7ea38b38b722a26a6390d26226a61a3e16e1669f89a93e0b290a47c9931c1369fa1a484cf34c9384ec2cca19164fd3d14d4344ec22cb394644c2ae29d3b30ca5a6a08b2cca897627627e5ba762cc53c6895e55d1305d95e4ccbf11311e2bc5f9866d851caf113186678a6a3e6388a8aea7a15e294678c34d4ad9960bf08b53c5ed332ba6d8658cf31c86a6228e286618a7a3e28656d3b09d92217e34a622cc658b195d1474fc2646788931c58cae96e8983044ca6a132599313d4d343c59c49cae99e15d2eca094b0f534cdb0aea4e33c57493a7a6381869e95731c504db54c345510db53444c2bccf0cf06922ccc8c12a22bcbb0af0d12964e8ad976574274c732c44c2ecf536c1327a91f15e6984c89d15e49c34ca70b3a4e558638a69b65d8638ad88b2bc698689766786da7661a6a15619619693832d4d30c18e618af24d730af1371dca983499ec08254c306927433caf0db304a6aae13a2ac578cf1a62544ccb11827aa42838698bb0af9625f87a99e08b276244558af24e16a5742d4558fa89a6a16214a648f54843d4ae93b156a0833c914c49f1270adb322ba9a94d44c12213a7a92715e56d3525e5d8898bf0b133c3d4ae97626d210a71434ec89a7a6885b89097626e41d3b0f550c2ec911432ce5789b15d4c4db09a94128e4c423e4caba1264f49892123eb98a6aae24255c8a9352bd13131135264a531cf7)))
(br 120
(k 9 18 0x1671334849aa0e36c44c8f9d625e20e6791f40c344838a71165482bd070ada0620e7aa421ea8f8db1d627a898c48c34b447d15634282b3865a66266b09510c312720e31c5da262cd3d07785da42839351134f55b1074dc4f53116727e4eca89451134b49aa3e2ce5444d5370ef04899e24c588bb23c0b261af20a922c5d98a10659a7a1ea4f51f40c30c3bc5b8d344d1558c3bc13a095274bb0951d462a0e2c434444ca95e5210628ae93f23c18a9f95e8985d98e17668a7a16344d1f10727a0ab22c4c89516267a0e19614677a7a31d671791f418653c30cef4f41525d89d19e2c50723c5e5370c312d27aa79370458c32bd073143444bd3d47d0313d0498c531c5ba261d60e20d2b095e0e28f9de8a8ab8abaa698a8e0b34cc32c67a3e2a247d6709d50cb0813a3bc5895e938bb09d0db2bc658bc9622ed1309395e6786786794616e598579967a828c23c9d1062c857932106678a716661a7a2ce276778a79765744cc9314e11f19627c4a8b3152b399e27a54447c9e99e9aa620af0db32d3d05aa2630cef4550f)
(br 144
(br 100
(k 7 13 0x638af49d031d4af30c30cc7172838a796136c2bceb05cb3a554498db3dc1ec4e8aa89395e61428e4eac22e5072761551662c42fcc540c53a9e778939812aea181561d4c30c5276a78d10d12c5470bb04fa766888b1562b62762ad6b614505550d1584f744c8a829e29d3b156a38750579b62e4b10a392f40cbb0db4550d)
(k 9 19 0x1071ea1ee1ee9f9072de57c67a260cf41d5b26215241c7b9152061ee2c46289319e898549131ee9893e2061de41ce312f20e56c24e83a66a683045348344cf710713740cadabe12720e4e883889ab625a41c4cd7338cc11133dc3d41ccaf24e4c4b11d55510711334481840cc119630c638b718aa68989620f7534b91070f72e44fd131134c4ab05b9ee0ef1dc519621a2638b922a18e81a761032d43dcd10b10a72e48a95e0f25182c98e67a4e3dc5790712629c1b4a7a4e57441d7922c4e9622544285a90704f2c47906945441c21449a263ac3acf534433c305790c10af2c4619070af33c638f281840c8b09513a6085894e248619022060db2bc5f93a20e49c518a70c540c8a9822c8ea16a2bc5184dd0320e2e42d4f714e454c10609ee38c3051513a3c8454b533c3ac29cc317233c8103c96a2542149d0e30c11641649d44c544b93440f46783a8cf19d3443e8f20cf2e4719131ea4c53b07d2acb10ab19e2be15e679135e433c5c9c625a44c15e389563d433d072c42c467a061131ea2ad0717940c9d10710320e44c5291629c3dcb93142d45390d454a927d470759271d4688304930f50c344c7519e10620e7a868a6e8193a18644c8d16a29440c608f720e3a8cf2744689f0752545a8a51c4274810578fa29cc522a18253c2c245a0e33c11e4e8b140c12a578639072d65748b16a15e618e2162988468b120611a2c50708b33d791070b144c811134546908d0af51c5bc988819ea44c3dceb5e424c9b020a0e28e8989b1ea4c49d051c712bc7b84d1472aa36861471274b11030cf0cf56d071133dc1a4a789f38c8b1074cc3dcb522a0a1a0e454632765395213b11e2bca78bf19e898d31c629e8185e4cf2c683883aa21ee4351510715e20e1f85f8459ee2bcab0f715e53d3b0bc8b11868390333d472e4bb))
(br 152
(k 8 16 0x588938939d62fc2d4cf17254477a8e1c66896309d94e38c4e8934f45d84e9c63dca8a6a1c65486198e186176578691332a4db07195226a17e5a9b60d23d4ef19e588a78e315286834c678d23d55d0b3162122bc89d0e612d18c2bc2ec8d4f40c64f93b274590bd93a3a84e84e8ea4ecc305495d2ec2a4a318632c589ea07d0e6ccace12d59c91274ae875152122bc951162679a21a617e9a8589de38c4ec38cef3dc4ec534ef28cb943c2d45ad5515d0ae8ee54c9e95519e5a8d22be1deb189e89d43c31c43c9392d3bc38cdb2ba3a87b93e186186348b32ec43ca93042a4cc96721aa385895d0bf2d43bcc319e27a2ec30c9d1262c85a9524884b44887216613442a7a0cf5e452c2453d43c5917951c15e498ea16749c1650f2c651c29655cb18b2a99352741b4b13441de8f82ed0f15e34ccf0bf179344e30d11521229e89e9161de574b53dc14a2448b2c43bcc52e513)
(k 9 15 0xc8a9ab394717916356c33c5cace83883a9e1de15e1865f8ef31ab3a7a10341ca38eb51432ab3861a3e53c47cef08f97217230d0305794ea18b7a7617697a7a176a2a1e28e30c759630b92ed0d047cc30869869d8cb0710b92ecaf43c4347bac69a87b8eb1030751ee4d486916c18544998f718c7d0ef0b340cc311516741c8190d11321a5ba7621a40c4350722a4f41ee3e90d4d44344f5472a4ab0ef0f53dc454a383bcab15e7b85f98a898aaa061b63bc44a1a4c88184d5035e458d910969361f4890c71033bc938e31ee0fa83840d5513d44c3d5472658310313259515096a260f544cef0ef1ea4dc5d8af40c838ea25a2261de44c7aaba9e889a6a0bb26a81a6e0c351d072ac3bc1163895e1633bd5d4ecc10718ab9ee51c2eca38cf59d132864dc49c598bf49c2ed371de53cc685d966818ae849caf1de81a8e3253d06191e1472bc51c679ea19eb18649861c65952759c9aa0e0ef2c68193b55420633caf18616218648857a7683871a263ad0d34541)))))
(br 188
(br 128
(k 8 22 0x32a3422ba589613d420648834986058996af8cf17e16228cd105899e458679867aa6a54420e7aa9a1755949aa1a1864d51514d09f8cb4d56f2ae1355354b10a07b9ea28d355741eaaf8cf32a9089aa2a89840c83824467a0638d4f50453d15040d4f1c641caf4d426a81871883a6a53453d0d2bca5053d412bc8a95d5b447c3029aa9658c2443dca532a5b4aaa7e0ee2147894b5041e252d4155c0d219e63a6a2455d055a6a574ab8f71b68aa261167b90f2962ba718a715d41c6d883a069a98d30a6542ba30d351b60cf505031412cd7d10319e3dd750f75b427ecc85583993e36c41d034d5650e31b61074d5035543043dc6189f59c57907282a69ea4c8a093529e01dc51a0641c7ba6a57b022a220636c7ba6a528a09155b426a43c9f95731c6586053536c52ca09a22ae868b6a2a8983445d9ee2cc9f89a9b607717622c51a6a819ea64931)
(br 120
(k 7 11 0x29447c8393d544164f52264a9134f54718e4a9322065d8448899762a62bccf40c89a7a68a8218687836c99077a8289a2a4c490854d412263ac33d451070678a72453d226a3848a265145287799ea08f558c22c3bcf5484266b184e8c551c7791f19e9889e82ecdb11f3bd310a7162264f543ca9)
(k 9 20 0x994d4af8cf0f24f44d46497210d2e5890f751425e51c9926a41c32a47c9e9322ed452fa192a68a293d6242ecb930c2643a87799227c2bcbb10d634454f70ef51ceb16302a9071deb1a2620e44d470c71ee758838ef15e214c31ee13a5f8a298e2c5470f507d51ca308399e10a9e85f89e95ea39221de20e4889ea8e3ac7511322a18e8393e4c820e55a2653ca68cf14f09eac661932c68818c30f73ac7a94555451c7595509795e3dc678a38ef44c9109128ea29522062ae2c696a2651c51c869d6040c9166468a7a4d42443ea1a1228a9320910ef30c990d13ad8d09a90d5941129a9eaaa896896a8a5498227a2063bc7b9070b11f43d5554d440c9b9073448682bcef057a9e818eb1d43dc578eb2a43bc818618a3a266d8519ee226a28898c509b95e31d153ac1467b9ea4c844d3d22a40c1f535061ac68687aa0e558388245132a48185893d34486a9a64a822ce53c53857a264bc08997629d5f1567b8cf0af90677ac61c63dc9f21a19e43414e639d63dc77a8e14d3443454747c2e65785b9ea1a22bc7a8c719608b2bcdb57c1ee319220d22c45aa9a1732bc2c49133d0f1630b194d344f70ae97655c3dcef44c15e77a1a0c49a2b38589de5741162fccf23e9a8778f711f5742dd355350f10f1132a4085514a8b126885d9131d686a8e5ca6229e3d426aa78aea261ee9eabe32a2fa0d2ca89f57d550419572c4cf1070f51a20d250b2a3a85085a822661b2a508ea27a6887a8752c43d4cf51c3dc53cbb0578d2aa82065d8cb3d41ea5da2611629c20cf53ac28e2265d9162d4a50f71d644c9f1630bb28e89a62af8528899760369a2a39ea27a9883bcf50f71de9889b976b18c69632824f9561761768993133ca91a10692ec27caa8839761060bf2ed5f1a4630a70d2a385f8bb0afa7a17d3dc6951c4f9562063dc1a48197627ccf15516309f5553514733cb12e521)))
(br 196
(br 128
(k 9 19 0x952c4274b70d12ec345030f73dcb74d45a8cf2944795523e9d9150e343411e7a8bf0b194b2ba7aa0ea0832c20e689eaa08c71414545289d8cb0c71f4819551429a90d49c1a240caa86d49c4a90d26c08f5746595750425527083a823047ba76554574505551829f82dc3484592a2ad810b1176304f512728252a6a26a8a8478a14f513052c9da0e879632ba2ceaaa2647c206aaa9e5cd3529a51c41c7b87aa1e1ea598c715e20e618a99351b618ea38d11668986885756733c63a9e9e89585191f1b626a7ba760a32bc6d8bf53d5124e1862ce5788985550341cbf0bf1c6938239ee0bf1b45756d14a1a230cf523c11e5298e20e34c7b83dc9395e638fa10715e20c3e8e30af44d6711e67893966a081b6a895e21e6191324e8693248454452c2bd4144c504b10a598e15693a423029e8578a08a549cb68484c712149d4f2763d5030af1131866393b14f1134d46185788f4ed0f1130a74ec30cc741c46cf536c28248428cd144c24257411ead9a29d9761412423e8a549c4acdb0224d12569e824a827a9ee64931)
(k 9 15 0x27a33c911132aa58c9db025143dc6793d3d429a55491042a1ab68aaa8a22a55483889a8ec08678f73d499041ce31ee4494708182ac8941cf51669e8448bb4342444ec578fa515153045144f440d6711544c839a2176598b3a5616d3450d0c0a7aaa9521270a7a7a8385fab65d89e9072b65889ea2a1564553f0890af344ef08aace4d423d3d13f4ac08f2ac578bb59c68a0e2263e89eaaa7b99227a4342ec554f71729590707951413a9e9926186795e1b6868aa8c315512221e61a7a21e5553d2bc3bd1f20e64857a1a27a27a779c643caa8ef47c8390d2e53b3442247b80fa95a2a4342768a93527a8f9a275841c8905ca1e688cf0d11922aa2ccef23e41c67a7a0eb3450d53d5109906793243d352c22828a867847a8e28eb0828a89ac28a8634eb544893c419e534e319e87846cd10d12ecf70d115e95a7a2c6176aa852a1e33c9d053d551de718778a78d143c95a7a2aa15ea092b3dc244cf2c453c4f458acea389e84ecef15f4ac505351665885d8f729a29aa3867ac668a260f71a287a3e21e09f1224ac34cef43c2ecd11d65885f88f94717e49d3d0a69a258a2611b3bc21429cef43ca312b14d2aa588428a315e9e834495a7a544b5068a36a989591b29cf72e421e58827cef0d343c43c8999e5c875435311411314f40c21a453a7a2c44f87a0b52ba4c46784e8cf534a0a8e454590f50af1d6294284a79ea27c6790d51d8d0a79ea13d60422ca51ea27a49c7aa0eb389396625a8687b96313d29ea3a6227a605412ec36c262a398e1d69f8989de0af59c509ee95840c779071ee4f59510320e93857a9e32a1ee30d4d44c2264559527a758574a79130af41d3d28227a27a4e8b153429d511071ee4f56121a5287585ad3d44c44c7bac21dea790d14109d30c4f54f41d8132521))
(br 204
(br 100
(k 8 13 0x87a7a22a8fb2a41c36ca28ca9d69694d0bf0c53bcc727e1d427a6da26226758998588ea314ef60c46c89849d1311341d833dc2369e91313343444d450f73d54d1130bf15e7b88398a1263151b2060af4f5150c54349916722a22a9e91b20624e8387b9073d427e89a1a55a822c653c29d550aab1a1de44c758ab605410ab2e441c8991527aaf84f4c0a0e2d65051320609e9de578838ef29463a9e2262aa51d812067587583bd8f30257972052b1eb0a4ea68838c08eb13a778b19764542de628bb22a898778aa94144cf714740c5d45849e8b98ab41caf14740d27655210ab15d09b49c4d581135484c71550c7594ca9a21811ea9a87aac216230630ca797e17e6392f50426a51d274850310713d3d42bd1308197e9f85091315e638a391343c4d47a94153cdb05da4e6045956d02ed413d47d0a393f505133dd01)
(k 9 18 0xa3867a9e44c15e2ec7b85d9126884f96a127344cf18a4894514a10324e13349d0f4f42ed130f520e9a829c694544f4a299534440ac203bcd12bc575136049394514a58844c6926a504c1058a2627a4cceb12f38c7782c4be9c617d2c55f06dabe38d9543c8f88d88d9de31c8f90f095033a3e5a962a68a084589696aa6899abe286538589a27b86d838c75a1aa392b09b2267b8b1a3e5587b889a8e2ec4f448a1e678b985cd0f22c22ccb087916968a723e6286887b8d144c3453314e4ea62087b2a40d3d28e47c8390d26a0d15949aa9e053a6a5b54f09aa9ebe9954044f5450818caa2a434d11ee75887853c7a8db14329e898f74053529a51417758d9510f19e16341c5cd4730c41c3dcf55945745750f44c33c9aa9e8094d4f45552d60451c3dc4992251453d55122a389ea4e44d3d33c911ee41c2cd1358c434435653221c6aa8fa514d10af20628a7ba562062562ceaa9a2182839ea13d344aa8912a422615e3e9a23ac939450688ea1c43e9073d44896233a2c62c6678c72569e9e20910c724c52a2649c1864d50707d38c7b85d47d44c16533c638fa2cd2712719d2548694a57859d2719e09d19e6194a19e2fc910db14a15e67a9e81867850ccf1552fd730bf57440cb30aea06619ea80a824c92107ba7a13d33c7b90620627c5d83c99e40827aba9612aa545952fa53d2b15115f554938aaa6a5347ab422c62aa4f9472562ecbe96209e92d20455aa227a4c8a8a9a58426458aca6888f9130288aea26244ef07734cc51132ec3aca703b8b74f4e30d133c0811522ed3d2d43bd3312b57429a47cbe902689ee34219e3bc69045a7a9a97e18115e47cae8d1534368779222aa49c488bb4d4b14c4b9))
(k 9 15 0x15f3061374553b02ec579ee20677a7620e40c7798615e1328f9d6ca8488eb17233aa2a6a3022aaae8a893d1374558521a1de9ea76206aa927226caa42147604938c098620e99a9a3023ac186c0a262e448483aa2b0843c295071ee575352064342766d90322a21e1b63d489a0e14d154ae9ee9ab02030d0744c44cf760493a422da32a6189094a23e9aaa2808107554c3022d0131aaa881aba9385c89591675a425b4b09511ea515a10b78c341c2ae898899565f88394749c2ae5da0e51c5d50144c41d3b28a6382a42bd270939a25da0e4fccb12715e27e9da3612f1ea5789b8c32ce2669397e202514c740c26a488344bb3d449c990f55b43d4ab0c72561673446d9212bc2ecf527e9d9451550770b39a2584832bc60cbf27e2ac2a4c50a923d133dc26caa96d1354f4b08cb1ea15222c59cd11152644f53544c4f47b8b74aceb13b18a30224ec688392699858a8e18a9e846caf1672ac2ac2acaf16b24d130ab3d4f73bd41)))))))
(br 151
(br 140
(br 119
(k 9 18 0x1a626c0f521cd352c14614e3a98644c2fcf536c34c899560a70c328c2fc9b10e186678ce2ad2711331c0ce1e5710a096a3ac639a21a6544bc85183994e51c589a62263d4a35b42764998e2da3eae24c8264589261d6518b31472ac6d87a96ea6821d1326226c758f52a4504689311622a57d0a6a62344589729c8544e30e322a5259d13b0a927671915061a2a38d574c434c98a8e16e24c618758988f5276ba84a8b92e2b6aa21869c9490c318e18632a759a234c55a9a8fa5629609b29616e6d8e61662745b12e9985c9311ea30c55896a2614b47d2b28c1ea4c91511514e09d30ccf3c449829cc122447cb112e698a5957034d1f2c55117116d23e25c7a9629983e9120d34cc4b91f24c52c5c8b1085274558730b72a49c8d338c262ab94111f5449ca2a7593e07a9d65885893a093344618a74f417e1365b93a16229cc108511e2dc3989d2a5330ab14e2361267596613a61a3e648618ab8618b709928c9d09325d330c751c46cb58265712d424d3309d30c2663ad952251f0ab95230409f654b51868f8b94544ec52cb88b896626c9d8974cc51c655154ac2a2a589746c292908c126226628d5128ebe94e1461ea24cb30732ac2a2a59862369d89da2615628c9733cd7)
(br 117
(k 9 17 0x36c55c930c747c31c871862dc186438989263142ca2e4872ca26c499623e8c316a5b85b85b9264b82a460aca2728a98e11518a274b30d114a1dc6195e8fa560a34ac4e53709d1362244a96e14b30438c4e95e3b8598951a24385b92e23c2cc68a3e41c750b7049a264ac5b12b57c2565b96525a525370c347c4dc5b91e18e4b8558a9043956688559b61a263847cd118e36c9741c19418c438a99264e4b89a21a29582e4d12cc344a91b65797610e30c6d836c972ac36c4984992e0fa2cc8709326441c5998657825c61a0e2048f0a48af166498a315615e25cc347c4cc2cc7d0b330c5496e30e23e2949307d23e23c9d1321324491531cc905b858a0e998454b713341c9309d8ab95e8a849a26b782cc930bf92650d0717f4cd510771660b744c5986625644c478b316c2ce899565d82965ba5616e698991562fe839c629a4e4ac834434c61a564b85190e30e2564b9572cc635075445b4aca920b132a5982cd6b28c958599a612e55c5ac9597661ace16630cb59671211153442ecc34ec7709c9a215734455d315c430d2114b4ace347c9f11f1412ca608b911503ba826291f1762e46108908947c544bb0c1274b50a89495bc498a78b5a928f93215213ea485b8ab13e9084e8a49262ecb309717624cdb4ccd7)
(br 131
(k 8 14 0x2ce67816c2dc9b31c31cbb44c4348989935c28225451ca909f8fa68a2652cab0b397629215e44cd10814844349092667a660d124e43d3b2422929f86b89ea1e2ec6485da0256cc70a18639762bc5b21eb1868863a4e4b422a63a7e898869592924fc25d2109d2553330c1865798621c5293713e2acbb29616730d0f0bb10e43c404ab10152c4da4e1a209f28e579562eca9a262c64042ce68858a1a5d95305793e9fa767180cf2e45885c90e5d90f2041865d92a44c639a61a22862be21a4c8d159417696a9a6194f05da5a2ca6189749c44c4fc8995f113534931134b4a7ae602ad73504a89264b4d70d7186a48176a0a2a0a52ed510bb2c42865da7a1ae295010bb38c31ca74ecdb)
(br 135
(k 9 13 0x11511b13e18a9584f9664c9310c521a5c85c97614e16e8689d93e2ccb11864cc8d89da86638c31762d51317ea988d8955652d2ec59a2630c2742a6ac97d2cc2bd434ecd10f50bf30c26259a3613b46c2cc5b18689821cb312627cd34fc4cc2bc5ca362762e4d30d130d0d33c16a30c6553b1534ccb30932ec22a54a5610130c30c95926638b8861a62869ae0579268d8cf0a752cb34fc33d0d0af3440b66890e296434689862e229c6190d2ec1a244cbb27e15e8693e1861ea9c87a9574c410e61a9a959c61ae44c9c9312b2226a38898d731c5b45285d9aeb9ae6b18a6a5638c31d1324c9383a889926acaca2ca1264c8ee0acaa68a849a02544564a89534cc1765f85f24d130ee23c44d3751c58c51c9bab25343453124e718b895f08aaa64cc9e9322a69c8688d75441c65e49916aa6aca57830ce31710c557c4c89329a898499ae968618899261865982ecc30c5176b88a916a6b85287d1aeb7861857a266889e8acae644d334ecdb)
(k 9 17 0x4f92b3445f8b19390b51a29d9470b728e9595e1a24ac2ad6b55c3449585ca623d54b05596a6985c8af0d14ecbb0f50b74ed3312b1732ec21cab0e64cca598616e30c14e98a561314acaf12b12b2fd630af28e30c3d49d9323457113b24e2bc28ccf0c31ea5fa0209b14a5b9271865da360a70e314e5d96e2cc9389317e16e49d2d0bb0ee29c264e319217614e2c47714d0992fd4753c29c5189749caf021499126b28718b34b4a4871a766189d89d92e15e38d734c41f4718254af29a2dc63a0217e264b105faa2999ea17e2bc544a594e1012244083990a5181f4af2920c5264318c9214264808893d43d47325c304304bb14a4042dea4932182628ee6b9b628e1766185da8213e2a449831c31c49932b888a9332a45a9569f85a8c31765ac404b354c2ca629154ac51c27e5793327c5b89992b2cc29e264c527a274c734c2766982e29d9ae2ecb309fa76548a398e678d109528213213e504954fc30c27e5893eb888113f12b2649986796a5484c52b146a984049b059caf26c6713105b1463e9260fa4d89d12a264af18616ea38931dc1640b2578fa43859d392a6564a399e0af4dc5593e08713e5947d0ab16ea383e9025d9a27182dc7313e14a1cc30c8f12627cbb12d0bf5952705d926152428549822d4d709ca6610aa39a60bb112b292d11b4ecb782acbb22a4982648508f4ec9698a6389988aa8e115272a393326429a1aeb196f07d46c2ad3351c9d82a51531c930951471f449d331332824782f926588588d11520ea1a47d10a29435c932ec30c3045f9322d42b2428933444fc4fd4d24e24ea98fa0fa24d3138caf36d13)))))
(br 156
(br 135
(k 8 14 0x344818c3086ae656cb31311866b8598a28f538c638c31ae3dd4b15d0a334421ca388692671854a961ae9d814e4f4af33c122869ae3dd3313b13b35c7198627617e61a062d82d4a70e32bc27c519862dc5f861caf2cc30c5fa06126404c70af3dd2b172544619332266792b08731c0da6895138c544d70c31030b327c2c42a57138cd112b29c4ccd72bc4ac1469d94e10e719ee5d858824c9d9623d5310b92844ac9934c11323c3b8b35c430c999423c40bf2651304cae66b8132ac95e2ec5185f9226189986b9869da02132588488f14c4112588b32d40a127619c910ee4f8b71662764782b24f90a244176898e31dc5648f0774c4af344db)
(br 137
(k 9 23 0xa68c196a07d2c42baab8d724c528b70868758d32dc488992c449b620fa2644986928416e35c5989f28440cb11d61625d851cb12d61629995e10e3bc2c4b334da11590d330cbe8ae96a989720b14c4508db266264a92e250430c1d4628eb5e45d87d0b685d90327e17657af217644a8e1dead82bc9315216e5da661522b286854a8a8aa821b61b6618ef17131c28d0d15250836c610613ac1cc7d2c4c909d99e0a697d40c9a8b9a1a4c89133cab16e4ac4d8b317e5783e8489ae5d84ac4d9322e65082bc991766b94f31c2ec2acd72d4017c3ba8e5595e2845f89d85b17e28e4d8578a12ac5db0e8198619e2c46185f96a12a5b89f27e0952ac5d81424a9562ed350954ac30c26c1dd675cc499472ae8685593528e21c5b9571364dc9f2bce30c30c329a0ee1265f932578284ab099186a688931cdb40406d31c2562c93e28458b32099162369de132132369b60ce35c558c317e2dc2ec9f1d63bc4f4999b618a17e5a8c74fc28e7786d96e31cd3574132589331760d262ae21415e45e55509928234d5d2b2132be8698699b69992a78851d0118724c5d859c2557d1423384d8f24b423e3a95e6381f45f4468ee558930c74ec17e5d90e6782c45d83e88a8ea2ecab0ab24caf13725a8f9d609b16c24cbf18627c16c959463ac22a9f92d2acef0cf04c9565184aca38ab9565792617615e5584d8c628c16c5589b33c28c9326e3b828cb11472bc61cc3176438958bb0a912a2845c9562ae9b96e26e26e1351f4a387710e5595e0ce15e559372ec9f38c1662624a83a92216212a718559763b826ce30ae4cc808bb214af1de1332ac2c5710912ecbf0af2ae2fc9336cd1)
(k 9 20 0xa39370790b134ce302c57d4dc629332bc29e578c34043bc156ac94f28c9f2e45f8d30d31566182e4bf1a65d8404c31ea186b18bb1a65784b4b395f2bc9b83452d3bc19c344a38c32bc4f9570af2ed513ad1f09b17651c498264930993c45d8564579262ac5d9a229e0f2618af4051f0689d630c52a7a314c70a5a9e156574264a894f0bb3442ecb51a652cb90498a32fc5c84c9a631cf505c8772aca795e0bb10e5c8b9a0252cc347c5253b33d030578bb1593452118e7b815e2fd1f052c9318a10e5fa3e23e5d9861712ba53c5c5452da8f96527a63a0638c6d8d70b9a3e2ecf70618d318e8f86991223e628e327a77a5615757c34cb30b326e26e4ac9aa3e26caf14b23c2ccb70af0d126a4851f38c2bc9593131c484959ae36c2e426e759a22e29e85485d8e31b668a6227656c4f4e326e47c6bad60a926a71847cd1262484eb1b6bc83449a9c6126758d353c53d413dc2ae688b1095875a9ebe9352e43ad311211712c4514d126a8f9de0936445a8af8bf1de31cd11650c315eb19590b95b51f05d92b2e45f4958eb3bc6389b09aa565ccaf53c2fa578eb28a9b828453c912bc30d5914f4eca2a021a229e578af9d62e53d40d150a7a0652440cf5262938488c3142294588264a31ae24429caf0b134454c35c1dc53c8f1ae9d86b9b6b989594e4dcbb0a32e64d85053b056d410a1162aea764c52b14e558508989626985ccdb4cc2c4988588bb3443445b8bb1464d88094a719ee0af5b40d12ecaf1b6a7853caf13e488a39730bf49d5904ccab49c49cdb1a61b649cbf26c49c24468ab227cb90b90e32bcae92b18e9d89583447715e2ce31d5947c4046899e2ce5f8558bf49cc340c1594843dda11a11a648819cd3206589722a438ca493b4c430cc93bd0d)))
(br 164
(br 141
(k 9 17 0x10a4043b9b62cc5d9ae32238cd10c92024d82bc3c4808c935c719229d838c35c809b623e6886d9925144386899e48a9e0b518631c59b163049084c8449a22cc6199228a24d4f0c94eceb080a9e1aea287b9d63e81929e8ef0c33c4910912822cd0149c276362a7853c81315212f26442ea9e9a21a249d3509a9a22a264b5a684b29721b62ac9917e224d714f24c35c9b0b9a7606d976b98b335d3d14749c1ae868a59c6618b89993445c4a925a12236c5981f58d0d7684c10bf30c36cc6835c91404be9a12642ccd1152a08b95b429c2e27886d8b89ae538890c7206808930a729a59a7a1562243e8b918231cf707b9a21ee538c31731de5f45fa669a84ecc11a29082fd01172719ea13a3ac54cf709114d16a29d2b176404405710ef18e2a54124c2acd10e317e35c499860ef2a238c930b93dc3dcbb1ae408498a31a20d730c5fa0220253860848a025d8578a717e7185398a08114ebe9a1544549b61761726b97133d31)
(k 9 22 0xab0aaa665d8a74d46d8998db1367b8cf0559a2718649331e29e82b25f4c319e81840d5938c40c71a6a8089d8f50c317e33c628bb01e4f531c67a0236d011864eca885fa6633c404c91012ec9595e0af4cc69053455a66ac8aca023ea0635c1826da6226613e679722b20793444ecb540c988c30d12e4e315909f4cc344e33ac08135caf8cf5f49394f04d81f4b92ac534eb51c286608539523445c861853952345790c11f4bb07533a2be535432ce648a682754d30cafaaa1362bc2bc5398636d015640c30d34cc2a4a75dd7d0c113327c3050107babeaaab27aa0e908998999a226617675a5a52c2669a875ab278850c555335652105594b344e30f134c2e46489aa8a5b4324a284f972067972b38c32eca585c9c6ac822453424571344324a14b414d3452d28c126649720689225b45ca5a6082d5353c4564688789222e53d0d1172909d6818818a594530c9da0217698a3e03052711f40d6d13316d3dcd71711229d82ed2d282ac99218e38c49ccf1ae36c49cf74042a480a420ef1ae1ae678bb484698908d33dc508c12e41ee629014c50d))
(br 172
(br 144
(k 9 15 0x8f36c818c11d620e6183ad791644087582bc698a741c5a8819b660aaa0f5162aa8f221a1645e48f83c8cf16a2ad47162819a22062d4554d31d628c348b13c4206618db27623e3bd550db27610330d1f1de8689b8a53dc3dc998cea82454eb3240b8a62719ee2f2778eb024caf15630c30d1f3ac57c559b61b610e2aceb5e5070c90b95542c438cb91f453c38d3723e5a82e51f20e61a061032765c82e4b52a464828ce33450d27c2a45c89890d1430a74ed73067a1aa7824cb1344f70969c61371867195e172698aa8654af5cd4341c41c579b60c311f3442ad2d41c9d9d617e18d5545aa3e16730c5553341c53ca8a6e20e4dcd10870afa2a186ab8d347c2a4a085c8fa345070b54dd791470d12bc6784b4b92ae8f91509734d0d40cbb053453a9e26e53c5f4d14ecf716a1b661853cf74cc3dc4dd3b0c14c4618f538c2cc5cce349c30c7ba3e15e38c5d94d1561c63441b63e95ea793b0a79b6998cf0c92aa2aa6091514a274ab98613630cb540d01)
(br 128
(k 9 16 0x13505cce326631c9fa821862e69989e99e38d030e32069aa0e0af36c434989c631c59841d3b40c40c868819b661a2a0a5aa22a22ad3540c52d332763dd1f103027c7d41cab1571412bc2ae5d85fa06688c71320af2dcaba666d89a8a2a062ec4d8818bb0cc93263a82344cf04c83c9a2294498b395736c1823e8d14d4af0a32fc2823e90d2dce30224ab38c4d96a09bb264d86889f21a7195b0af09fa8228263831d4140c991414cca788684da0624c5f9a26d8578c716a167264bca0667a8e0bb34454c9aa0e15e49ccf02d9764ed030439764d55f09b2fc2ce4d4af1474cc27d030bb31c5b8bf36c31c2549ea06192688b383e9c62ed352ac1c693a1a61855c2ae6d8bb1a4c316a98a2610330c6893b0619c631d6b2b61a22cc4ec5799e31c33c638bf1c627659a061d88193305999e9d8f70cf29629cc7061a962bc868d138c5b10727a6187717e224164b540c5984d4e33448688198e15e6783453b18e54cf72ec1c6578a504994744d3309115e689310af1332cc2cc9d09d2fc51d070bf16641c9311327618cbb0af38cc336d0f)
(k 9 19 0x206554a18af49c0b3164bca2a6192d1ea13e0935cc4f4aaa063d59904f4751649d9761761229e855a8e5b55d1528984ed0d09921a1352ecc341c7b86d89da863dc778b3206938758ef13336c5d8314991de5587d15f30c4549ea7615e0c345503435133244ec618b28594af434bc95b1924cd0710d51c9e82ba5cd9b4f47195b08699d27a5d8488ef5e4adac60eb0ab2ece327c4f4c917d13b67533071a1a21a3a8cc90e33267a8e8995534426e266176244172488672ac674c940cb7a5a4d4206cea9625a4dcad850ccf1c632aada7a071a7a619b6879a22f28aaa20a73dc3dc58d3b1731de6d91f02e4ef21a2a49111f2ece30b13ad150bb13e2cc4e95d1462ac7511527c5c85c8349b6488bb2d436c4ec7d50455c4fd550ab51c1dc5c93e16e2bc678c72ecc30e307d1365a9412c411e5895289838c19e4e8a313e5d8368852a42443a8851029e84d9621575e458972899a20679c627a9d97213a2bcdb13b1131266d823cdb38c4eccf30c30c348a70cf1c65c9220bf2d4678d31c62545c8b313b29cb10b519e2ec898db2a42b650c59a760ee8985d95738c1dc2bc750a94ecdb1ea68a1e988618af0489de4ed3d0ef3ac9885d8d318e0ab59c4b4b38993aca295140c27a8185a83a98e7593b3bd1f09d8ab12d26d0714636c75a4e15616e9984895504097112a3447505f8b2264911524ea7a2f25889e8c33141869e85589e95e27a5f9b627a2d4c7199152344bc99d2aaa09762ae2ba5d8c515747d310498b895e2dcdb1521a62624f9de0a396a3a97118a6381f4db17e41c699768aa2622a33c6d86182ec839862fc2fccf40c1cc2266895e16e618998478c344c1624c9221ccbf36d3d04f41f51544cdb08aa261b66197e29d3143cf1)))
(br 188
(br 120
(k 8 17 0x9e82ae2451345481877a361ea4aa823bcaa8eb1644f4d113d574a6855843c934554511502fc594f4ae94d0a75149136c24c678b104e8931626d8499de2c61a24f51328a81922a0844c36d15504ca95529a5148f8fa1b610324444d471ae9e94520e1568f90f3d436c6790729499046cef20641d4117106b8d15c477a3641c51d450779ae27c588999b689932969312422261de122968eb06d9ae44c2266b90311336c75a8a22632a7a0654f4878b10db29cf55c435c35cef1132bc46ceb049a2a40d45504908a508d9de4843144e8bb44c8791f4c4a9)
(br 128
(k 8 18 0x14a36c7b82acc35ccaf5bc998a32a64fcab0911b6a2a068994b048a063dc71a1a9a817e7aa6a36c1c6869455350f0db46ca88a78a896340ca28434db27e6b8214a526a14a31c294cf0c351c19933d1b24c4da0609140c40c6136d1303b8af40c519eaa08618898930baa2648a8223e44d4508f9869aa2a4c8a786d8c351465424c61a8a688a794540cb285345b8bf18e20667a261132364cca7a9a6ba1a10f36c16e1266384995e26618e4c8e6454db14633d130aa9eaa5a6a3c8b890305c4c740c57cb89b68984ca0e046a266d844c9d40cd11ee08d1266d8731462065d855a3e35c7b89985593344d074d451489a1e0871861864c8ab5141b6a28d22daa8a2a11a28240ca50b494aa6a1a6486186d8c719e5443d45293530c3d54f19535c7948443531)
(k 9 19 0x147264a693d048a5a265710c90579d6176a2a3e1d69b94f0bb14d2e264a7a8d84d52d32a838818f511b2063d45da5a87843cbea8a132a78ca8c93ac1925ca6a29e2be8fae28a88981f513434236488f50f54d440d2d07d11318a48a1a4c844d0d1325149a8c315e244b8a2a11b514a902bcdb1863ac3acef28a8d90710d40c2a431cbb27a21a27a968ee0e22444d4b118a1325495e1de2ec5b97d0ea4989e89121428a5d93340d130549b613e9a889a1a2e62268d9031863dd4545440cf53241228a88a9860cf206a78e326e3bd1b28a2ae1eeb289e97140c969d61472742bc4f5572365144d464a5a5d82456309951c51cc940c2c65d97f0a35c455c4c93e0ee514c945427c51c9a99e126638b70cf2da5782ad4721ca944c27a819ea68a8219536c77860d734d48685a829d0f5cc21e44c6baae3ac7710a2845795215e2be2bd0f0a39861265aa2623658c46d0f14744d572e421e319ea04b8b19222ed351521132cc35cef534b928e5c42a4c147c0ee2be428bb0eb27d1508546c2ed0f1b621e1dcb75c455844d7319d10aab90d0bb46d410930eb2ac6d06d2c41eab890f234a90479623e875345310f504f9862aa7ab2a0f52c4a50f535c6545547914b1b62ac33d1b1d66b83d5552c453cbb1a45546549f3440ee16a348a729e5c4d70eb11b5c429cd74c4236538d13d4a91352aa2c426c1f4eb40c5544d5310b13aca797615253c690c33420d24d51b1333acd72e40ee6b8eb50521)))
(br 180
(k 9 19 0x1462c45d88789f21a3bca729e11b53c0db2bcb129c6909d93d204519860d21132745d9862c4a78348ef21a539820b343c718b893b3bca9043caf0da26d7104f8ab2bc758ee1de13b204e319e5c9a232211213b2c45143ea0e759321d6b894f6740eb276ca9320af4ac0fa4ca0e3a89d976b68c89722da41c5c9928a89ba5a2e29e85788a8a191541c9a93d30d0f06889d8cf2059526a98aa22d60af38c6ba3641c15b4ec7d08698293869858a3698aba0e3284678bb22a173454838f214a64834c8d90325656d6324e38c4aceb2765c83a83ac812e53130c1f413b2e5952c446d3134433a554869155c43bc5d51b4c468886972a7a421512945ad452620690695149090d2842856d081a8a0d29096d3242fa6da6261861cdb16b43c838908305311a464986242a68fa0aa886a6211b554a6a425146908791b276989450794557130c448b165410353498a1a484554a693d22a51436d310bb35d7120e0cf5351353c30c448c90fa2bc2757d29a0c3544a694565429a6d9031152c56d345010d1030d7124e16289a7a2ca80831c6d90f12b3ad87176544644d3455450eb24e41c8a99529a13b28a4dd95674808fa16726e0d2405556546894f4842029094a0c511511536c908cf1de6183bd1b21e5394f1a410118a61a5626ca78d15f5313c421a688689011621133448090d5b4890b12f627cae9711072ba448d7202cab3a3049080ab2ec893050d0895b47d0664d12242543ac44c993445884c9e2ce8c151410d40444c61132448b1242529311450eb4c44d8af04559d51426d311312bcd10612946b95227a27a1f51324246c8a8b6a1a21a2266d82c50316d36c7d07d2366ba022260b346d3d02c9b680844d0140c44cef2421328694a05fa068a92b0d14054532541)
(br 204
(k 9 20 0x24444c4892b5149e91b2aa43475a825b447cf5344091504f12d43bc6d91529c0d729cf130465443c9eada1d6968818eb51424c8f8a2849a262e646c8194a1827a8819734553d21a1ea43c33c618db18e8981e44ea262568794a515350af27a47c5153511553c6baa28085282c88511b36c33c810b18a130c31d131ea34847c4e8cf14e2c9221ae2367a87aa3e3aca7a6a17e44c44d1f11335d2d5c4226674a78eb5c5153c44b449c49d031a636c7592b41c4043ac9312729e5150310d0489c62cc6da021a29e88093d294af0d14b51b1470588e328d3307189d162488a54f4678678ae8914349e9a212738c4985a8c317e05b294cf08d99e28e7192615646cc740c156b29ae17e28e59caf16731cdb405130a39a2304a28ce858aca2e62cd454049ea2aa093229a0ee2ac5c51f34447ca706da360a728438c589268791304f93643c7b8db12268ae60a71628d8e323e7aa6248455487851d1b21e9685d40b746cef2261d66b8f757c35ccf47c34c4ac899ae28e71871a6ab9823633d5d2aab9a1e9885a8af16230c1022c5313457d17531a5f407aaa2ca871a063184090e186a68958bb1d658aaa173454aa9514d5212ca5c8b890f23621e9e85ca2a1075b57d29a22a11340c4ad0f08791f4d5510f55557117d5b42da8185c461a2a46cdb2aa3dd45030d0f1ea2366b8b9a2a44d714f5011330eb26612718e6da7a27a6ba2613f41c6da024ac44cef1ee26610149c24c7744c59ca195551ca8a0606da023e880aaa3dc4b4ef1651669e87b9ae8d8b1901455410a50ae9651f415e2ec750d73dc448b1245411725b50d1511722aa9a88fa9a504544a5484c9)
(k 8 15 0xa503ad1521e5159d5949e8b693d6b4d1046cd15545b5b527a27ad6ae212b1b62567585ca0e8a8f519d4857d544a685c99d68428a9a8898879133d49d9452da22aa8ae21516b4c6a7a2da86830c3d5351334357128aa68b88b894a9088693d6850112d052a5624477a760d724428c9d94a0a54f4eb46c14a9da0e20e3bc574a592d35d6d1015147a830c8da7a40c80a4e26e50c6b94527a4351507d4845544ecbd9575f451d750bd9b63bd8d0a95343142ce8696d4ccba848a2a2da80b621b63bc29a6daf619d45503256405a10bb09d122c6862901176d882fd012668184f459304245151552a57144d41))))))))
(br 154
(br 144
(br 128
(k 9 19 0x20e52852a260a535d7105da263dc1b6838578c71465ad13295890a50a123ec494f2c28181ae1ae818c1a0eb995f1f5990a52ba20635d4f1864dc3dc9ba76133156156619ae8381dc308d12741ec5b8bb18e2841dcaf1f4116344f720646a26c08a791f24e22c1f4c30af84395f2c48f8cf3d42065291512e57852986bc8f20f52dc9515e13a4f88708729c41c4ed1f30cc10f72ae29cd10578938f718c7d19e5a821c9d2345285b89f0f718e2dc730b521c44c9d08d16a24c4e95e13a7a8a50931263b89daa68985794615e938a50af1b67a8ae81f55d38c8708b11f3445292e58841c9319d274c30458a52c45a8c333c7907192a15e28c4b86093e0fa4a89d9863c82bcc12345287204193a6086987912738c1e461a0e2ac6792a2c44908f93310e2e68993a07b9b64695e0fa2bc498b71272fc22c8712725cb103e9825381031f4af3045f9861762fc49ccb18e30c8194a0b720e698e314e30c951a429e8193712731c15f30c55a062266d85d8c30ab2bccb41c0c35450347c2bc57c6d8cb4ec899ee64ab20a11553dd130d317344d1f057a266b889853d13284db0aa9ee0f52552738c1a43c89396233c2d4d740d39)
(br 138
(k 8 14 0x2c475ae216a44cb544ca1ac2838b514ebc952226af9792c25d89f3049c8b10a7325590a12d23acbc84cc3e8b5614b0ab206944c648b14e4053234c90d22d4274f10c92845895ec08107284696044e9590f23445e4c109d27a649860f713a1852745393d32478b022d4608a935c20641c38c7b27c57c8319208724caf9ae28e38c57cc308735cbb06b8bb04fa3e2bca757ceb19126e15e47cd71c62b29389ea069d81a48fa722c4649561a615e1025aa0620e5d8ab1ae679721c63ac77838c5da3e23e778f70b50c130d13564204d702851330c68ad21d623e7b92705a8b25c5132a531)
(br 129
(k 8 18 0x23e5c8a1057a66548ab06199213e24e25cc91ae2bc50a66624bc88f9524e86488f94223e41cb95444e45f8a90d72e40b925d33324610528b90fa89a763d916a19372b628e9995e276598bf1372acef14749c07d21c55af2172a88a12b63242ad3341c1724f8bf0875449c8ab0ab28464a3e5885c93323e2766b82bca93124ea7a0bcb02564a92720a935c409512b25c87a8389064e42bcb92c4cf0692b20b88fa4f8bca8e5885e4b12ae49d390839061ea4f95209f21c9d84f99e2ac15727cb123e9c9552e4e30af09d30467813aac8b141c938c71ae47c6912d0af1ae33c8b0528d75e5410c11812bd332a42a433c6baf247d390a8a0e2a29b91f14a64822d6909eabe33c6113e08715ea389f11f30c67af20871f4b111f2ac33d3b15f0c3325512e4bb)
(br 131
(k 9 15 0x3d48f8688419521dc266c2a4eac88f95f4f450c93ad21565c813a3eb3a58450850a7a2c2998a6a3e648a991f0559ee899331721960ab1967b93d44c6d99227a44c33d331794dc5bc3ea9e0fa4cd2723e0cf44c6dab25dafe0f507a952afaf22d654c6d9ea56c758c32de49c3ad1f57d590db2a6b4844c7a96e1d61f4db07d27c1e42ed5930c1067a8c308d5655f0ac89f1e4348bb0f50d15645d9522b22ec9f89f5a48760c13ac29992d2a683ac47ca7b0249c898898eb186ac8acab629a9993a0d29e875aa264aaa1a62f25d87d05cae60e35bc6795e898899791722aca50d35dc2ecc30116898ab2bca90b529e2264f97230c07b97615657a263e8a517230cc96042c40c2205811a217627c47cab14a2c47d3243c8c0af217632c528ab0a747c4f95223e13e24d4d0c92acb93ac1d6bc8c30a91725d814e549761e45c90e16921c5c93e0a15a4344459525585c99e7aa8e1921922d45e4a11827b86043e99230c5a9992f229a9993a1eab48b90504a95e44e95114717e2bd692ec2a4204a533cd7)
(k 9 22 0x6d9ea1eab18638af88f8458a72bc833dc9d8cf0bb0af9767ba62286554eb2a41eab1b321762aa9f81cd633bc1a471a6e33d6911f1d63bc6797209e942304a70bb2663dc8f8bc99e5484f4a719e5c9ae26e07d274eb13d1331ccef0831424ec578d114a7b86b97e6488f85d8a91a210614f1f4619332ec2ed270b71165482ec36d63164d15642ac13b3dc8fa9e30cb71b630c5d8ab24e998619ae0fa564d1196c183dca78d11f449cef1ae3d83e88b1dc5f8604688bb2b256d9d504c92741f4b494217635cb902bcd729e4dcbb1420ab16e5d85a9428f85a8b911f2a4e301ea5d8cb22ca916a03b8c25494a564f70930b92944cc618712344a99e1331ae33ca09525649d09d0a114a4187197233c790e31591524e821d1f2ec274549ee13a6b9822722ecc09311720cf2e41764a8712a4164790678b24eab268af213a1ee47c624989ae29431cf50d75a4a904e9ea2dc678d10c72a47906ba3e1ae679722be152b993728202dd5f5e4a926e348619415a42a4d12ec2940af604831810c23d8732343c88117614230c690932e4c94f428439864a4e0e30e33dcaf16632c6d827caf3bc13e578731063dcb70731066786492710643b061de3dc4f84f8f249c4c4a90eb2e42bc564d11726485c99e3d85b8f727636c2e4cf0bca724f9a61922947a87d1794e54102a6579067b8afa4e0f68f89309c9ee9d8a08579ee5589388f96e2b229e38d791ea344f71a64384987195636cbf0d11924e42acb91a64f85c88733cbb2c513)))))
(br 128
(br 137
(br 156
(k 8 18 0x1ee16e698939561968f90d206282224c716a344ab18629a2d49316b0f64f88b14d29643a8e27e535530878d7534db0c70a10a13dc49c7b9ea35c81aa60d1179206595412acad8b3a9636d470d70d72dc51ce310331c698a39b6b5b4e18e2cc24ccb1862ec45834cab0c730c5a8bb18451c618c70af2ed2708b09534418e349422c4b705095e244458bb2340af2ec69a664fcdb0b51ee49c5b85098ea9b060d315561cb71ae1aea393f0d31331465b8bb0d72bc618599961762bc43b0e8f8584b713e16e45843ca334427c458d12ecf74ec2eca084f96a14a1dc34c0faa3a062ac5f85327c4a8b32c42c4368610a51565a895224254c308911f2545d8518878ab2bc910931225a9a218e146186698b347c1622ccd34ec2b22e6c08fa3444a8b32bc5cc2ad273d41471f4af156498599592d416ca5264cf)
(k 9 20 0x3449d09d2c4284c118ea2830c870a1534910a523eaf84899e0af534af8db10e33cf511f0a3ad628a61b7a13323e4f4ab0d340c6ba8e5cc51cab5ac5ac559861a631cdb116c08a3851a665286d87b8cf5c4f514519e8f89d1a6598af0cf30c7d0d20d340c6192220e498f60b99a68f8a115e1c64995607ba3e559ea22c5141853336c47c7b8c719e52c8394abc8529271273d45141f4488d72742757915e24e33cf502fc9d6646794a818a29990fa3d44586b97919e48926a082ce488c08cf1f51520628434834c3dd3b60455a3e23e3dc678a3ac652cf510321e2d4a594a1ea93b124c8528f530236c1f459c8f8518b5116a394b2aa53d811425046042ec55922304f50b523e52b12449310449a22c42444496a1122d4a794d3045d5410d224e4ec33d1f26449d5529616e1768388709f3dc3dcbf26e1969384489931c1263d49d9322c44a8891651ea3c99e0bb1a632d5f0cb17634ccf0f72ac57d3b13b61c27c5accf1672ac5ba6e8faba07d2662bd0709f49c49c27c938d359ccf15510d49cbf14f0cb19e9396e2a633ca5886a9e63867a6e0f62ec2ecc716e2b60f6af9a62ac21e61d5d2de4cd3b47d7314326647c33d6710757c41c518af13327cb38c716e8794b06595e1dc3d88b09d40c558838b399e4c83497630671a4e6186089b93f36c7b857c349165f89d9c633c3049d96a11658a62ac832ca395e0fa31c6082ac9d83da4e3e95e818b310718e5d86396e0d132cbf0c70c72824cc4f95618e5180f66893b28c4f8932dc2ac4e996021c5557cd11562bea09767b8156a0893264265793022062cc1cc9f4ccd713720e10e2bc3e82bd474cd0f1151826b85051531cdb0504f719616e2acd72b2938db22c41c6390f10f514a58a382fc9d182838b71ae28d331760cb274558a11769382f2a2a0649d1f30cc9))
(k 9 17 0x1b6a786249c8913dd3b036d3b624a28619ea2a64eca296122432c2ed3b20618953cdb04e99629cc332416e7a8db0f529aa78a29861ee1ee5785296230c59a769ca1e33207d1eea88f56250709eac2564a592b04c99e28e21a6799610f28cd70bb10d33cbf40c2a69c9032b271813a6586199e9d84acc31ae276659562ec0af276b395556459d4914222ce31992c2186438b129233c52427cbf35c22c9daaa2850341c54ca585850d4ac4345b9c67ba4e29e0c95c54520e3d409f17664a0e43c58503057a1e9c82bc65a0e27c56caaa062cd59061a0e2063dd3b525274cc15693a6209933c9f93728a4ec56433d430c31434f450ccb26e9d89d8cb53c50c50a8a1b633d3143c292514489990896243493940c40c28d33324d708789ea766193126e9584ca4e06dab251467a1e4c4939c61c61674ecd10cb1c6938d320631c4f4276ac90e2fcc30818c321c5f8c735c1ae61861a8a564db41c27c2bc95a9e13e04ca6ea495e1a26486bb129d86d8bb5141a2a4a4e14f4ed590b11591b648a627ba2a12631c4ec998c730c50c950cb2bc6583e9622d49f12609931cab16615f2a2ac97604aaa2ac8658f22e61dca330c186132afaa254cbf40c15e2a24c84c94a0f65a82fa4e1322e6a898681893a766782ac7a8619322bca492a18615e15eac94f1ea4a8bf1628193b34c1421ec5fa0604dca3142818f62cc55933196ba93b35c2c44ec32c699629c835c679462766192b0b134c990a332419132c699625e4790bc8f62ec950b3162438b888719e5f82be959a621c67ace15e19e40cc326634c07d33d0304fa8661867aa629a9997612213e16e33c9526e6982dcd314e5d85d9a20f534cb320e9d8938cf1a214a3c8c317e20651996aca1e08697627c10e5d8af34427ca704a8772ecd716e10e27c688af16e5184f9569d80af4e53b2ec5ba560b732d3304cc9f17e2ec54cc73d4d33dd1f))
(br 120
(k 9 18 0xc9933059b062fd391335645589c84cab2a89490578a32aa2fd390b1132a886584caa22c55902f95153c55a923e8295390eb087245490cf56451c931565a8b89890a316a9c843a925089e86798619b2ec5244ed595545245f9ae8f83324e8b127c5651f4cc23eaa899afe35d2d096b025444ca8e0bf4cc5d49e9511326251f4ac4f56941c262156156292a3ad68f85451f35ca186b8bb24e2e25888fa7a24ea3a767582446b9d634d370ef2c66d8524ef4cc2446db0a5c430e77b121b6c89750a152c518bf5244c8a4952262cc84e9451deb4a560d7189244890c3164348991816645484c8bf296b4835c77b029e8c49692c41864fab283a2a0993ac29c4c8b899e6b92711f3d44ac3451f6244f4c48c4b02294890c48a52647aaa21ae98835c7d09ea76302758c31a451d270a102fc99164538508d29e95107113d2a4bb1627a8c294a18629c548bb19e4553105f9ae1ae2ec51d271f429c5d9ea294895a423e5a852c2fd7535d631861a20892fc4ec6d9762660faa08bf14e679ae30d8113d0b3186c082d49135ceb06d9ae1222acbf1de7a89e85386ba2a47c40ccf245271151de24e35c778a736d315251b0c48f546c6652b22a2c21814f4a329e49c7a8454d719ec48c493d36ca9189189294a2aa20a312a6788a9b6988256b09ae49c35cf52242c45d94319e4c414e344f50694c41a4c34f436c538688c32ec58a561862bc6b931455690286c89865851512732c818528f512730d330a194b33d310bda0619e5d88186795e65a3e1332744ec99a2a13a9b8bb36d5916b27630aa79612aa15ea185d9ea1764ec8fa56256565334e50f)
(br 104
(br 156
(k 8 18 0x16330c9d85f4f73ad1525a1472bc5196212657857caf51ceb0eb32c3acc310e162538b718e0a35cccf0af15f3acf715f156778bf47c32c4cc19e9688b15eb385085595e8a8b7b0e778bf0579de2fd470ef31c12236c5ca2a9f855830c770e31933ad4713f33c1ec5596e31d7317e0f6c3a3e15e2822dc578beaa62766790607d33ca38b712b20c9db0e1225f8c08912b228617eb5af25952d0b70f52a54b3dd1305c96216921a36c892c22e6c285d84f9ee099224cf17347d91067ac26156544d2714707b88b29638ca9a261ea959462a64ac5c4e32ec5985b9962562e2718bb30c16e2aa2bca1857a265d8519967b8b31869d89d828491162898c31135649394536c1969d8c328a23e7a8e324e16611a5d851cc3a765185d87724450d6b29611211248996030976c18912544b432cf7096aa651d8728a23e4b4951ed1333d0f)
(br 152
(k 7 13 0x5d881274468bc9228993d08d871a268f871a4e0aa588bf0b533c2bc8f81f4af28c154b13bcb90718f71b62c8898b117156423e2c4b95e44a99e878454ef1c6a488d88a9ee2e45251f21a1168990f12427c6d88fa368987713e22641847d892b29d9ee1ee1cc579c60898af1dcf733c51c47d1b4ac2dd270eb12286833c33c489961ee8daf219e7184e9b62b20a11ec6d85096ec4a7a1ea58a1e1220ee328559061ec3ac9d454a9)
(br 164
(k 8 13 0x4cc27c30c718eb47d550a2abe49c999512ec5fc5da5a0f549c47d45172958998a113b2a68f893a56544c90eb51c4cc0c9604f71c69d8839860991f43dc4ed370772a68388f9de489d623e9384acef0eb47c8384c9c62fcb9059cbb0f2838838ef4ac38c5fa3e1713acf75151547d1f5c4aa833c9151cb91ee31c599061225d8618db19e93836c6192233d8b0b91ee31c36d27186b185c8578b91929d89d8b958c455271f430c3ac1ccc32643aca90af2ec3dc759922245c826e7b91f1c61b677a762245cac6c085f8db1ee3ad451331561564ecbb0db24c4f4ef0a18afaaa4993b3dc41cc33d51b)
(k 9 17 0x2bc759551762cea3a0e4f4a1883a6e22a5653321a083a8e50ceb24e7b8564c0a0e96886a5615f1de122192c095e5144f4ab3ac5b8cf0cf30cb18c4a4e8d8999ea0fa0af624990995146245a4993d4224911451225481264cac6154a38659762a445444805a6591258c57b0217e4c9221122a52d09914b176968cb11b2a40b265a8ea2852db50894ccf55e43dc33a9395d19e4ccbb13f2be49d635642ec27c8911a19d1022249f2c44c8a9083ace302a193a071107225671de2ccab0f711b2ec938c0a663e9928982245ca5620eac85e4991690659127aa561861b6508998a12bc1867a8fa2ccc90bb1ea30d590e32e50f0489473ac107624eb2d23e8c3064a563dd450ef2e5150618718af43d5928a2b2c48eb13b1863ac3ac87a8a13b20e6182bc9f38c75ab24ac991ea17613b624eb0f50eb4cd7922454c6589d9ea26628ceb0ac9d6618ef324146324eb1765548790719e38cb947c2243ac4ec578fa5a43ad4532416647c508489691f429c5b8bf0f2469927a8515691224c8324ef1762fc618e319e5c84888f9d6122578c08c30f71d633caf1f433d6328a0588fa6485b912112559ea1d62443d55519e5cb120839b615f36c6311f51c0e61f4c92dc324ab3d4678990649ea6182c4649d619d184324893d4265456043bc3bcab1862fc718cf2e57946d51))))
(br 100
(k 9 17 0xac8bf274509671ee1467593b041cf71864cc41d1f2741ee7791f2251b04ec9d46d3d21a09d264284a70db1322be619221ae99a2a0911de4e85f95947c6053d21a1ae47c47c9114e23e508af8993dd155c42662748f84492726681ab21764cc61a3611b36c41d59454236449ea4f4c10c323e23e7588a9ee3bc5e430c599d623e3bd451ea4ec2bc4ed0712b3dc2a67b9de1668fad60af36c5d87796699a36a8815ea992b0ab17e99a0e2864cc1653dd0d4ad2d10d1274cd030839623bc1f4555811127b857a7a13a6b89f9862fc15e6bac627a3dc4f4a549c3dc958ef5151b0a590310719d514bb1551553d52751c46c938939769e835caf05593e8393f0b72fc244609de998be8b711613320caf14b0732bc5d8578bf2ac7d1121652bc771672a62dcb88a9b061796d55f4b431c578bb17e1465b8c08bb24e4f9ea0fa22ccb3dd130bc889855a065f94f1d630844c8127a61844d9d51427e619275642fc17e499031841dcc324436c2bc5908317ea190d1664ca2aa0841c2e683a6626644a4e4f40f74cd070938f741d2b0bb40c2aa93820c2dc7d2753313324cad8af81c44493e13a45a4e18420ca90afa5a58c1f5272ecf71993129ea26a095121eb0847c58a2a08925627e5fa2a2b22fca8a3e14747cb111f2ed0311f16104894e8aa567b8b0a4e1611967b9470f72a2999791472f24cd0d12b50c15ea78539ae8a89d8cb14740c2445d9868fa1e14145424c9f8ef5e42828a8a12241f45051551c15e4990f1de24e5da6607d13b2645c4c324c5da3e2822344c822ca08c2448308fa16b2ac2acef11527c5843d54154c2253b2442a42ac99116509ee1ee1ee1de998a79d63e83e8c213b3dc5e56b28e45877979504b144d39)
(br 156
(k 8 15 0x2c45d8d30ab0589d633d915cc5f8e30778678bf21d431590ae8ab1b499644b117e0872ba588aeab2a8a3e0a147cd740c47c779514cc2ac61852cef0d757c758c8a3e4ed154ac2452702bc4f8ab3ac678d747c5f875a4e11213247c5daa22b2544930a793e4ec939622a2564cf0c32850343440c6b828cef1ae2a2618cf59c54495a9623e30c1e4cf5641868192b09133c18422d5119e4c97e09f19e51c9383e92729e8f92b40c38c698d219e9d85d89da3ea296287830ca10ef2dc4f85485096a2bc931332242fcbb0a51a6678618678a21de4c85a8679ae126778c31463ac58cbb4544ec5586b92615267887224911810b72a621e9d8870d333c19ec8aba2ba13ec08d30eea38fa027cab126778e32bc758d326451c8b2c513)
(k 9 16 0x22422acc8af2ca2c846d8917944c939225a4548bc8968ee1ee256838d724c24c31d131868aa8a11325a778f726e2266742bd5549c30c4dc1f5272865d893aaa83ab226620e40d2725aa4818627c449912642247bb122c45d899ab20bb4cca3af28982eca38638ab22513186819ea09597e49c879162365391509d85a9b687843ce30e349c244cf1d65b8ab27633c958f53dd1b13b0ee32c578cf45432c5a8e30e31d6bca3e116196578b503496a15e4596e1964f8cf44ca9049d3d0af38c67a2645438c12287a2a15d22c24c548912d5131a47a84a838cf71d65487d47d5906194e12b47c285153bc5d821e9591b34c5d9620a347c5551b04f962959d621e6785890f38c3ac2ec2c4d31c633d0f0811628da7a04995e7792721a47c6790f2fc3ac698459c608b5749317609134ccf0cf06124c244ab0ab4f44f53b2d42ec45445a7647c24ca31a661a265c849c4ad1f17e8a8778bf46c71a92115276878b981dc9d16e9d91f27a898f51130c32445389d8c31b6878bb0db49c6909d24e0c314e9e84f4db2ec49ce304595e1629da26434695a443c5f88a8bb44c27a28d4d2767189d9152be2aca72e42c4276598bb1d65385393b38c38c899b65045595209d8d32567b8c30c338d150f70f72ac3dd3b05f8d7454db0e330d1b0815454930531)))))))
(br 140
(k 9 18 0x46c50453a2a2561125a8b2a9e24253a8e22629ea398a18751c0b12bc2bc869769b89ba9e8d93325614e7596e14e16229caf28651c6592b0a90ab3044c8b12727185393e9380b52828998e29c95a2a14ea390126638c81a7e13e0b51d4538932bc2ed5f2560c522a22a50462aa28d8a0a024ad3f0a0a2a4f4eb04f45494e27a448608419525d8578c3a862ecc9a8e8d89318aa78112545774fca996725d1b12627c4785791b51c75a6614e4fc5d8af28e4cc4549f49c28c132a3862a6624ca095229e63851c7d12627cc11472be4fcc30932bc2a4b50b50f129423ca395211e2a4c10a92bcbb40cd71510a89928a8b58c316aa38a389f8c689e91559cbb14e19546c8193f51c20d631ae2fabe1761ae9f89e17618a8986294a103294bda8e1766ba9e0a89a251cbb28230cb18d723c51c29430d512ec544c50c149c49c28693a82514a8a2a18640ce327c1328d8d714e25c46ca518680a0e0b753c4dc4c51320e53d470518b32641161712a4324a31a6a794a29e43a8e30cc505a8518fa0fa4786995ea39621662a49884c8d74043045498a099314548b353c23c4c8af2c44c4578871665a9260b504b9462d4a50a52dc2c4af32c4f4578b729e599270b30610a90c22bc6716ea393d44c1922946185c4672cc579264041f4478c116e6285a8a916e449ae998988898af21a2d45993153c20e458875ac10e60d4f0449514f4b51826b82a2868a3ae25654f24e4c4544b528a3e85c4d722615ea38b724e99817cc918a2d44a84ac813c441c28cd71066098615e2542cc9710e26e479a25da1e28e344648152648b54cc2d48924c236b385396614e16a548751826b86b9129e8a38f109c95e25c458a392625653a6213944d670a7aa25050d11e0339a62bd4712e29c93a661ea544b32c427a4e49595e0872bc618b349c8d81a25056f4ac9738cef)
(br 156
(k 7 13 0x18729d7d3446484fade2bd0d28218a18e2bd0d2652b0ae94d2b2b9941095962be915484f708aa7e3bc458bb13317326231a99a8e61c2ecd72bc3bcd344c29e6b89984786ba8618e4f8d314f44d4715e38d2140c12127c6886ba8e38c578ef4352714714f3442e258a6235c324ef2261868084986897615e5886198a18a15e689ee958988958d130c5aa2a057a26a38579ae3dd3310d49d0f)
(br 172
(k 7 16 0xb9a6250c718a393d13d4cc6990127a9e95d55d3f2e2345474c4a290d43c4f49988930a5cd1511527e63887a6e898f720e09943453c4f463a264dc1a24e8a718a778489ee43531083a1a3dd4113d3c52d06489ea2a2c4689035048688a9e2938ab8344d12ba14a53a0232d371374c44dcf53dc4dce327e04ea8e898c531c4dceb1131131e22a5471133249b9de0d14dcb0a4e11531c7194f40d21)
(br 196
(k 9 18 0xa14050f24e0c941c80a820f7504a8949434182838b484c8895446493d048aa28086ba92958a4a828a87b9150549ae19259a7a2e23040ef3053d5042be648af4554914f292a886496220e1553dca48ef4f467460555504454a8a1a688608c915e4354f1824c9c628caf1826b88aace7b87b96e55c27a6ba8e57c27a2ed4f41c14a83a7e1711869e8324d75741329e8895450f40422a22aa48bb35c878ef3c51b13d0f746c868e31e25452d0a90c116221e27a7b87b90f15e244b10a72ec244e32a4a890146c2a47ba5608795e5043dceb1ae54a2a4341de4542c4d10d72ec345472a47190144c46c8a901029d1b404274d122a7ba9298865846c9e898a92508a49826b88aa5618e898899493bc404608989a23d4f70b11e45252711b0bb3dc2742ed0314f14e7b9ae4ac14135d3d16238d1313d2928a9522022369e89e9de27a6391505095e4f4538778af15d28453c7d35c1f52b06ba7a2029594a7b8a4a4e29e5850308a9ae3bd1332521)
(k 9 17 0x7b8ef0f72ae51d4d6044557d18513358446d3d5c42426885551b3dc9981ea8dae29692b2061ee35d1511541d511130c328a6051529a11b43d0d13d2ba35c55c95a9a9089988d93d22a7b93f115236878af95d2ae4fc53a56b8890835d134cd614042562be909ee3bc4ad0720613f2bc4f4ef18e898ce90127a8a89e8af8af3dc2bd5726e31c112779ae41c41d3f46c22a8388aa7a485275044546353d09b88390f4ad5124e2829e9a22362c2675413040779ea2cac0a364553d13d09e95143d45282959e222614e26e5b82bd3d35c14ab8a1e21e57d4546c44c879070c930c6ba2a808a393f15234427a6ba362de504a3a6e23608346d3d16b51cef25629e574404c31a21a346d3d43ca88688b1455310808d231ca0844c44cc317153c5398e1432bc5c54f46d470c540c9f82ec819862ba1868191629c8d82028d86394eb892b53c2a54135c2bc8d8bb94e29e46d6f0c954444ce33bc4f527485690c9165434788404d726e13a7a86b94f1814dca09ee3bc93a422fa9892b068a562865046b9ee4c4999712061ee1a2504538cb1664f883a7e2ca57a4e8a8991862ac40487121202538808ce6b82425390135c4f13f31c938a989e9527b835c35cc11662029f92713d6f05d93716631c4f20eaf88a860a027a8c71961ee50ca757c71863afe1eea38be9411669b92715f202838a18d714e0f74049728e2829b9275bc3d44053116631d4f17c2daa784c915050a029e9211927b93f18e1a2938b296d2fa9b87183e9ae122264808eea082ec1dd0119250c25c9b94e26e719ee20248453cc935d811010f71a42a57103b8d25c4a09ae9895e0993dc35d331c60912bcd114e14109d3c56d0e31ae9896a1ae6288693318129a6153d324ef46d49))))))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000050040004010000000000000000000000001, 0x4b0018400000000000000000000000000) :=
(br 122
(k 9 17 0x5f9e63ac32c75ade0854f4508d729255875875aaa33ca49721ce9b88b88b8eb1cc1ae39a6e07342c65a7e21e3ac45d2921647873839a2ea98a495608ba56758a721e30cb927c3cc758cca2e24ea4ae657c3351711759c958a8a9630a9f92f4a4574a889394b2a294afa25e216739171ae1514a4eb21e3984b9271513acab08d093851a564fc5d246798619d61d6588558aa9d64a4a8a5e2766586b93f42d1b09993f39c2b43595e1ce5d851857a2e8d8518bb42c618738af1174bc8d88da4e7588b8f326630d0f54cb3061a7616630c1864a4a1117234e74ac19c6189795e758758bb53c30c758c21260ea235172ba53d1b061a5ea084acc342c1172164688335ca731c2720971d41e4af2c45c83a9327584c99e06b10e1d6518c32643c8b91b415e17e8d8638af1462fcb93ac8505d97231d0f3440752bc8f19a2145184a4b31cc2bd370b8847a5e578bf46c4bc2fc57aa635c54d3f18e49c31c5da2e15e2ed370971460ba1ae49ca329c14eb298e2ec25c5d97e0ea0f25395e8d91a1171ac4795604baba388554973443c83c84f4af0af1e4d1174469622aa14648ca48638620f25785a2361469b92f1494fc46d430a731c26553149574a8939664594186264596641329bb0a5c40b2618b2a6645c53a562ca2163aa929495a2aa0ea2ad5d244db)
(br 155
(k 8 18 0x588bf21e6588d98e04694e818ab176478a6bb9431662646892f2a622ea089f36c22e8d90f32d3b0919664cc56c9585f97651d0339caf040ca731c8d8ab0c71368b8bb13514131d0b09b12e23c2647908791758c9a92215e4683d88706d23cad169117524a88a4a829d9b62162da6d86da2e31c1ccb694140c42c5da9e7399a29e46c166859174ec051a765389914f2924ea0642cc72e44d442cc716648442cd10538a4a36132aaaf22524d56b09b17ea0843d494cc292b69a26d828c990c536c998489332cce749c26a8189a9b626a63842a421ce1292d65dd4936c0a352565282818ba8db27c39d214cc2cc2342ccc742c4bcb28e711b2b4859b64844f8ca8a7a768194e0cd09f2346c8e61823382b4db1562845989f2bc26c5990a1814d414ec2859aeaa492213611a2b4db13e2acc745cd7)
(br 149
(k 9 16 0x36c36c79a7639c5252711b1467588d8af11b3ac6b93e2a6524af39ca38bba7e1568f82bc525293350f09921e5c8a489d49d330cb21e13e738599d6172818f305997e146758c70b90930ae63863a3681932a78244db1032bc39840c7995e31d4f0c71b64d840cc723e2fc8789490339ccd0f32e42e4398a18932cc948db0b927c5585188d31cd729c13e5f89d96e979d64fc24e1dd6f19521c9f3ad1f12f42c8783ad2939c27cd70ab1ce43c5f88797246c6ba061ce1663150f13f46c4bcbf1ae26a5252736c14740d3b1ce1b621e43a4e12621c42843a3643cd704e91f27c2752f11f46c1dcaf3acc730c18e39cc315619a5d8948619ae4f82b87306b95e638ab14f46c5c9661ae6582cd4f1ae15e939e61862ec0ee5d8b7274274b91532cc2cd2905d46b1360c31ad2f274c70c32ce4f45895e15e4bd1b3ac2ac4bd1b0c131c29cbb07343c4ec938eb27449c6397e16b0e6a481754957c999392ce4ec35d3d12350c5245249c8aaab95e6da2e039a2e43c658518af04295e4bc43a2e27ceb274818598418aa5583ad8146c4ec2644e8ad3ac5b4852166386383586d17e2bc4f87111708524c793ac418872e4d1)
(k 9 15 0x2b43ba42758d70758ee8b8798eb2ac598798599d627c55ada554af3ac618bf19e15e6ba2e5c830cb30f345d5323617ea49210c34d4a795d14b25e8b84c8ce7590f0a79d66b8264a49d68d98e27613a13217e4eb0223c26abc83ca922ca2749d879554b93acd116d0ee10e42c8d97e0af2e51f19e43c418970b923ceb27630c658ab15b3cd4f0973ac3acd70c31722bc13a5b8af3ad6f0f30af08f53ceb54c3acab1dc25d1b45c53c45c479d6244668a79e623e1d66b93f2ac13f53c6ba2e1ae85857a1e15e334cf2e44ec15e8b9ae13b172a791f14f35cf311f58c29e8b8a792f1566b85fae61868f9d68d9662c60e754ceb27622e6b839d53274276618a19d63346b88b8cd11721e6b8739173ac8f08b9ae1ae75956b78aa8349860af1a4d70693ac1d68b8ab8b9a5e6b93f19e2fc30c7593a488a08b393f1ae598a728666a366d846caf16d33436d3b0c121e47c574b68ab1b68b834a3653cd70919a229e4e868a3630c2745088715630d1f11b23e5782b44ea3e2cc8d83595e2362be579ae8b9d663a7a28236c2e25d49d5245f5350eb2861d6a09510eb4f459c6d93d15623c59d1b4ec2cea0a4eca86888fa6a27a47d330a1ac61634f5330c747cc31350d13ac31c7590f4f499a9e2aa43c798b3a063ad3b60414f48ca191f2665786894305c52f48c59a7a47ceb1531d69d831d5d13a9382ac68a4e24e08749caf45c8f8a198ea489789d94336c8f897a06a8ada1462143a87918210a5584f49a9336048d35c23654c8d02d11ea48ab18e0754f4ad1420db46c524c3544292468ab18e2b54133501))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000010044004010000000000000000000000001, 0x404b0018400000000000000000000000000) :=
(br 103
(k 8 19 0x24424e5892e14e1ca3456112f36ca30a522c27c1e4589b622c5999a22e1ca7990b0b13bc4297613e11e5d86d94612e0d64595739439475146478479511e44889a8fa5885d90a16e1ca5193208b11e32ce51131de5d94a1131964b95e2a215e2446d0a51642ed4912f4d4286ad9a23bc73027ccd1cc15e4cc7336c10e6d94656a6e0b114b08b2c4e53cc1624f8589ca0fa1acb315a73822e3896222e938b9a4627c5f52f10a16227c9795a6d82b4db16215a9a8b303e932214e50e52950b0589e608f2c4bb3bd290d11ca12f24e1b6368fa3451307d08b2c51704ba2e24e2c4899ca3448f04587342cb30db27642c519ae13542d1f15724e36c9794b2467795621611627cbb0790cd2144c89106b2bcb31133bc087214bb344b906da762822e49b943097a822ba50d3d26a52a1603a8c2a088b90a216504a544cc7)
(br 93
(k 9 17 0x13e2ac21d1f3ac9b89398e46c8b82b8c715346c8b87291f4cc45c85839a362363ea6a18e599ce43c3442aa9b847a3e46c2ac94a2e252429ca1a211e9987728245d531667988b91b3bc2ca8d845a6e116398b94ac09f47d2b31ce711f2cc2669a8f32ba172a48798b35045249aa5223663a2e17215e7991b18e8786384fa562cd0b047a2e7599a21e252182212949665bc47c57d2b31c45d370c30af45c5988b8da524b91170bf2ae63a3673873846c8b43c1dc8793323621e59a2e08f1668ba9215b43c46d1f26e2e245850956689e623e29e2cc2dd5d45c45cd115d0ce45cc7117304a89d608f95614e798631744281a4852e41562fc2b9221172451b1ce3a85b88d95e4e42bd2b16621e46ca712b14f46c6198715eab81751b256b191a2564a49b8b305d47c9a94a0d155c6096314f46c48951075236ae96277a7a0b31371ca5b87297e2a611668a1e1412c4a48ae97e1669a858aaa2ba46c59a7a8b9e612e23c5b87297e7584a446d3745c2cc2ccbf54c29e2b828c948ae5f8a4a36729ce21e21e9e8554bc8a711e9e89ea524ec58a3628e56ca78bf0b1175273bc14a5f8ef22e42c878eb31d830848639a21393449a90947c49d330a0a662669e93545ceb26e24e47c47ce511f2cc23c5f92323e4dc9ea2e798aa88f893a8e46c23e41a76a689ca5624ea084e55b236272a3a6a2361566194323e4e49a941544504618aaa3645d3d3bd130910bf46c948538c38999225f87395e9b84798e09126e9e83ea564a4ef0a6a362364dc3485991a9e93325231655a2e133245270a714f14e2f91712918e4789f11713d1ce8d88ba6e23c5595e1574a44793722e2a28d9de06d26a94a4e50853d1b0afa36266949ce12e3bd3712912915d2709a8fa5582fc7291b4dc8f1332523329e8a69694d44f55513d575172c4db)
(br 128
(k 9 18 0x1cc61854d1b18611b2bcb309b11b2825999a8b860a1610e519ae27e47c22c30c9708b13f12e6696e2fd171610cd27a4fc2ad351624595e22e35c6d0478ab25c22e29c478ba8d823c8da7e4589e85391e46caf2cc2cca33cc22e305331462166593e13308b21647aa625c3cc2cd2313e94885a6e14b12f1cc4cc5391e59937116519ce11f21e519a215e09905faa64a48b4fc3344bc734ac9f2362ac525272662bd2923e4bc3992b0994fcae8998afa5635c9789a95d49d530bf1275241cd3f25632d1b045a4e1166b91f2acb312715625c46d2f055a9a8f9a27588b8948978a722e8d9371172ac970588a717e2526b92e3c84785f9d611b25cad1564286b8bf12339c29d3722c39c53d232561ce978ab0ab46c9b94625e2668c844c23c39a668ba6e22e9583029b8ea29d231331174dd610a49ce53c39d2b25e3cc534aba4626a58a5222e2929795617e29c2e2468ae0b2a6e469ae0ae358a79262c42aa898934bc2c4ab46caf36c05d10a2c84f8ab1b49a85946d27a0c29a92606136c752843c88b8979862163ad2908b22e9a94f07110aa094a2be11f21e3581e52923cc30eb226294438ab12927c42c8d9b64594f0db0db1ac1ad4316626a8fa2e25e06b36d17085a564a4a09163a95a12f10b4a436d3528446c790612942852b29cc7)
(br 133
(k 9 23 0x2cc57439ce523c26a4a4e71864b84687d2dc2dcd10db1224d44d4972fc558458394b728c558669ae2fc19a6b8734bc35c4f27e49c8f8458ce7588f8ee1d61cc2acd72364b839a1e08d92e2b8459565f85882aa8d95d3acbf0eb25c8791e24e2dccb048d5d24e4cc8f12e2a6399ce5982aceb3444bc948e711e2fc2ba4d4e72c412e4795a6d89e9652aa27a594aaad611611e508bf5744ad3529210a17e4b88491a22d411a2638ea1161169489a8fa3449f05f8a183aa9217e35d3d2266382b4c736c55a5e4dc28c4b8af8a3116638b70599ce9f863a5e18e878b90d72ad2b0bf0879666b88b16e3946884dc8b31d1b0b31ae2ca5c89f09f4dc27c8f0d12ac1164dca5a7a156af89f2aa63a3e0bf46c26e999466589f8cd2961d6618619461867286bad615722ca598e27e2ce638979ca36c95a1215635d334a46b0e71ae28c3985b82dc7339c25cbf1ae23d2915343c16e32ce50bf2cc458db46c3ac4ace72e447cab047d3d1865244f1495b425c84a560e64588f9a211a1d452a82639260d73346d86085b19a36c33446cc122c1ae668e63e8668db0b32923e836c7d25e7292e0ae32c6d845a521165588f0e6498498e71b65186d843cd723e4998e08f32c6086592723e4bce513e25e638639b63386d8c72fca7)
(br 83
(k 9 15 0x4a407345cc331c45c55845d0f1560e6979668d843d1b1562369d9162664f857a36618f20da5087d13e2364c8b14a435c9788d8cd45c9b85794613706117428d4f46cc74f423611b4bc9727257826e57caf1568d99a26e51a66097a362c52949c25e9ea466d826e99a2e47c1cc4e48f48c9582e9231161cc2cc971ca28d2902e84795f28c4586b89e82eaa26684985d25caf36c28c948a5916116308a392925ce51550c14f5170db27a91826d3d26e5449a9491cd1b0959665c9ce13d31c9489e863a965987311b20c45c8b12f2364989e93612f0e68d8c72ac1264f4c708313d58c4994f46d2b02ea366d84fc1ccc14f49c8a393f4a5233bc4cc6b8f21b49c89596626e51a464ac1ccaf1564dcab9169e89e96213546c47ca32fc23c39cb352c0ba7782e9663449708d9de45c9b92711623649c5952925cdb15b1472668d84912b2c41e4588bf1460fa4b8b2a3e948aa94926e4e46d91e12e2ca48956728278ab0e62664b92709d9de27a958b2a6a142525171232cd1b304f3)
(k 9 18 0x1d62fc2fc6d8971d627d1707313e3ac3acab0db3ccd70f31962cc5ca1e14227c2bcb30cb23c32ce508f36c2fc65a367382fc851461cc6389e94217e1ce8d8d7022d234f4ef0bf4cc17e3bd1b36c23cc708b3021428da7a58d7130a2faa483994f2ee32d3517b0e6b4a2e14f39c6b8b30973bd2f60c3bc28c2cd3d48c31c4f52f3ac3bc739b61ce236a7873a667985f8db2b626c46cef1968b89e08b9b69993b11748c7792f5b427e7989f18631c658be84589f45c29e5998e35c579d611631c52d5f15e4cc52d4f13e7386393d3bc15c2b47314622e5583898e6da569487787988b14635c77a5213e45c19a598af146285293ac23c6b8ef0ec13e22ceb0429d64a4b30af146688579de5c87788b0eb344b29561ce23c579131563bc87aa616e0a35942dcc3394688b31de8d88482344793939c9d89f21e618978e72cc5582ad393bc1569c94d44c1d45284f8a54ec2148b09f3344e49789eaba1ca3454b071334a13acc747c1e6998b90f34dc47c95a5245caa827d1710f0e71e68b9161d61ce3a91721e3cc5c87d2cc1ce478bf36c39c5b8bf2662a24f44594f25e49cdb1511f44f51746c46c4589717277822c7112211e23e8b8972663a87d2ad5d02bc9b8bf39c898739962568791625215f2dc7383997e0f25c91f29e7590f2cc46c4bcaf12949c46c5a52945c4cc2bc45a2e558578930ab244bf36c0af44cdb129045a3e558388792e4eb27c53c27c27c8b1567589118277a6a23647c1f43983991f5341dea6a4e5781b63ac750e2478a112615e45a7a1de44c22e5c85515629e8d9d64b8899330973ac46875916a089e88d23e519a21e64cc27e758db13350447c99a6e4793501852f23c99aa224e1b69bafa06d95e4788b12411651c4bd5123d5304594716524661a9a1ce2fd3346c1745989b91e1a45095622e30c1c45351725c234294610ab11e36ca78ea2ca9391609f08f14cad9163c8998c328d29394b1))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 0 238 (0x200000000000000000000000010040044010000000000000000000000001, 0x404b4018400000000000000000000000000) :=
(br 117
(k 9 18 0x90857a3e15e25259a562565b91308f9211294bc899662f21d4a1113594a398e23e9988f84bd1f31c47caf11f18e8988f9462267791e2665589589092f12f4ccaf0358855bc53c68a4229448c7747c4cc429422525185798e246ab9067388f2ce9988c9294bc4cd27094a3244c9f28e22c5a4a89552921861ac9f1090751f5291168f83b9465f8898a12525584cc7d13f0584c3594998fa59c50a561194a54f07d3bcaa96e4e85085f8d620c2bd330af44c598c08a54a449c738a3a3625e94a8622e5589991723c2dc17ea194f4a44791b1567784a54f17e0da23cc314234434419cbf2745982fcc329e8da3e5884fc3451f31ca792f0c723c47d2712e16228ce71562dd0b0ef0751a444c8f91a1b449c919422143bd5311f2a23e8aa8a88a1a325552f06d97e9589796e2564bce7097ab64644ad4745c186a894f26a27c4bc5fa8e7785cd3b1094bc4ed271494cc8b89aaae22e9584f8f32fd1f2742341f4bea5e6148b82fd2b0c28fa2fd4f3bcbc84fa3e0594ac9d15f52427497a320a626c1f4bf23247a5212722e9480be95a4e17e778a383ea6a4cd13275610a515128e89858517284285492ac4ac8f84392f0672fc9d09b15427c5d12f1b41a47106d921274750b692147ca1021d474244e91744c13a3490a0d617ea18899424bc4a4b30a147ca531cbb)
(br 137
(k 9 16 0xab84ea2e998979625792713f16203ea6ea89762a213a5d9352724bd330c5162275270bb45cbf2166d8c70af13645c2364e8fa12f25c93855a6e23c8d92216615127ca69561ec9909995628c28cb313704b93aa797629663a1626636c535172c4cf1532aa1568b83ba4e1562664e8578578ab51d2732c1332acaf10e25cdb08b27c559534dc364872ae1394cd2715710e618998874bc4d517155236ad97e15646c9693917d54426a4e89aa862cc8dac225a1f4a6a1a67a0627e23209b1068b8c35bc3643651758449c5daa62728684c94712718a619565793705794f43453c9c91e46c9b8d147c27ea389a93947c8d8a31371373444d4a3a2e5d84688f986a897e069216a789709b2c4488858af264cf3cc15e2ec9b0ee1768c89792e22c2864ad5113e48c46490a9e2862de9d84da7e28e95a9a16230c2de3387b2ec5fa6a1862a6a789f5849d04b54f3648f8bb14f33d1b0a514d12d53caf19e2cc5ccc309fa5a4d8bf067a5ab0847c8b29e9086048d16d2c45b4a14e50d0534c50a11329c8cf1392c49aab613245c969b20af21c458bb0eea889093524611621539139434a6a8e1b22c4c11510ba4b95616621214a618ab2ec29e969352726c8cf31cef)
(br 147
(k 9 18 0x484b094926e43c42d1f23250c29c2fc50ca593a6788732c6191716d26e1624dc23d1f25229a554a191f2752114e9593315e314679792aa53ca4aea14f29c29e4396e21ea18a799ea58a78cf464f3059a1648ca198e13621aa788685996252453d4352c2ec4d85b8b31623ca6e4ac26e2c54f15b26c3152b21c1629b92b5d453c2daa79331868f89491f5cc4a49b0a79762c46290b15e4cd2b4842744f8cb0cb20c488af0bb22c2529189ba364ac9b1292cc1064e88f4cc47c18c94a1a6197e18646c5da5e0f630c11e33c8d92214114ab296d0755249d10a5f84785fa3617e2564bd412fa4e867aea43a32738504b311643410e97a9e2da464558ae94d282528aa9221b22c44e95e9185f87909133c4e8b105f99e2c448cd946c9b0ab28e9588694f1212c2274848a54ec48441a5614a97976053a96678236a7961232a591f2cc5d8af0bb23e33c948a74842bc67aea798a38a3a1a31c56c5393a21a08f56c5d2ec2728696224231cb394b47c2944e8b12121f52930cef1371561ce2bc5386791b59c4e8ef2862da9b96217921a5887d5d42c2594a497946c2753709d5d48686795626e2ad3319522e1566795b59c53c9b90d14913aad93360cbf0bf0a510e5d87795626659a5e8189b8a716509d1561228d8974dcc51372ec59c25d37166678b084b9368582ec67a6e14e8593318ea785393315e2fc6388c99ea182a8af2329484bc2f94e39c6384893e18a4a4bf10b1f46784b9172bc18a8c89d2c22525f89b13e61a1a1562ca538b115e2ec2bd334acdb)
(k 9 21 0x21d0359c878a30b752c274599434bc1ce2bc8193a1294bcb7a362ad2b0db1291ce9598e18e11e31c23d6f2564fce713e20657a1a173484464232b2a364344649d08f1dc2ccc739c39ccb2168f84e8a71622a68f8979761621628f92125e86897845a8e25e5d8b12ac4ac9198e778484ef0e745c638a302525f8908fa5d8a339c214c70b333d2326615545c4348b89193a4ccbf23e11651853a522443b8868fa2144fc9d2fc55c8b0bf21c4aca367c45c8f91e5d4f30a317e8789c9961e615487894a2e6d8778a19b64b8b390d12b1de5889997e25633d2f1b621a136a3aa60ce2a24ccbf08b28c97848cbf32c6da6e81a9e1660b116629d0d2c221a9b86148c9612cd1b33c1c446446445a5259894897921434bb3bc29c33cf321e6582c8ef196242b091927419e8c84b8cf14e9b8cb25626e8595625e23e7783065d9233bc9d21e32c47c48499a1a79879aa6133434db0ef21e9484acef24628c658db2069b890851a064ac978cb13736cab2bc3bc25e7793e48c43ccb0cb47c47c274ef17d4652911f46c3bca3858a2e0af3bc79a3e8689187794940c3bd2b08b2cc40d2f19642cab30c25230c52c59a3e1a447c870c32bc4a461a5e7783ba1636cc74ec25e16f16d4e413ac19212ec979ce9192b13345c1967394d46c33c33d2943d3712f04ea5287853a2e2acdb0c2a16216b68859962fc618908998c7176a7877133236978529460bb1dc8707730c2525d8c704ea528d8912fce747c2769089596d4bc31ca18911291329582991e13e4ac9d30c4a49b0bb2cc28229a949661742aa2e92f2ed1b12b0934bca58b318646cab3bd09))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 0 238 (0x200000000000000000000000010040004014000000000000000000000001, 0x404b4058400000000000000000000000000) :=
(br 81
(k 8 14 0x1ae8d9271865791f11b43c46cbf21632c24454c54d0f153264525410b74ac2bca73cc524cb2cc087156388831668990f19e4f8122264d744c35c6799619e2fc33d4f1492728f8368998ee6b9e68680ea458c344c2745291b33d210a70a753c978b926e43c5f867a2630c43c264a70af3cc2945389133c294bf49c13e0ee4c972172368a79531cc27d3723609143427c4c97243c3cc4fa6e459ae8180572441d52f21253a4e0b325684a1e21a2748493616f4aca196725e6188788d92221224499055214245270913cc4dd0335cdb)
(br 108
(k 7 10 0x10922c3bc1de8da7a4a43e94a2065f8252528fa17e2064e84ea7a27a256779032ea528a99de45ca512e2064ea26cc8b21649706922c2fc8522c4e8849de2cd291228b8ef08b2644e91e13e2cc30ce713b2261662ed093bc7304eaa68183493d0848e24c89d2ad710b2a5a15e15e968ea0914e4992525350d)
(br 93
(k 8 16 0x2564bc22c6d2bd2713a21447c3b9869086b10e09b8ee818a7a1a12e59859a4e979ce0a549c4389121265849d030cb45d1313d02ac8b44d1711752427457a1a40cf308d89d49c488f32265f82945d1411729789585d0a50d6b198613a12e97a1249ca781853d1262744888229e4ac9e897a122780da6194f155424a117205d2147d05707d24c4343994f1ec1f49f27439c6189f10620613a584a7a7627a8d8f652a4208692229e4295e14f19c9d13d13a245092fc51c53c6714f25c29a4e8852dc504618b7a8e29e5ba7a047ae6a3a4e0d620c338a792e23c4fa2e1412ac54c971714bc6185589727d2b14725e3cc55838a2e5fa267783bc9d14e1f4166438ef2140854dc938459272748b97e097544ef44c14e939421de49d3b0bf2563bc25d3d12284813a479de1de53877a1e10f3bc9f30cdb)
(k 9 18 0x11b08b1270c356c9596646c4d89592353ce715612613643422d1746cd709f12135ccb0ab0ab4ac0fa284ab27c8689c90d22e27c3988524d1311324e0ee8b835d2b12b44c30c5584f48517443a2e45861a1a29e30a434959162aa9388b8ee58853cb32fcf30850851562e89b8fa10a3a89b8a114e26d2f0c31ae3584292f2e40ba9087729e528619222760ee18653c8b29a0ea48a1a48429e869370c2ad295919185544908da58846cd711b49cbf09587b35c558cf0cf106a789391730c4d86197e89a0629e0b208b8c323c692140ae5988b18648a7a2560619565082ea063685acab08b40c8b894986428428ea0fa52a4227210d53cf31560aa908c30c324e27a7991b12e2a24ac90a063696210a1265288692230c848429565f82c4a98734f44243e8be9165c89d848a7a8d8528851421563981acb11560fa4f9722828d8c34ac54c484ab2fc53ca0a1a899de045a426781ac89a1a14e14e8693d035a7e9591679842ccf27c0bf49ca789394a458658ee27ce70cb0c344c2266595e2427381563e84f9068994933c27c1164fa265fa062060f66184ad0909e92b43c459862c2818d61560b28792f30c8d8ab29248473090a76918b092b49c4ac9f06d53c8709f11640c9191b1263cc55881a9e5f82bc40c9f53c2152b0934f429e3989f11b1ecb713d2ac4582dc4fa564f4c30968b20b2a893d15621a4597e899de13645c40ca712f0a733c3b90f1de1864fa4e0ce24e5390f0ab25c39a120908fa1a4428488ee93890a1211e1644847d44cbf36c9d))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 0 238 (0x200000000000000000000000010040084000000000000000000000000001, 0x4b0019490000000000000000000000000) :=
(br 96
(br 132
(br 90
(k 7 12 0x10f12e3ac8d9210cb166485331530ab2a68f91b52c0ea8f89f1cc31d4713328e12146d1f13d12e0ce25d1f52c15630c971d6b788f88f8ea5949e8e623e554a392149c9d1792e261498a521d612a1d421cd7099a464f8e6022d1732d4b1232cc47ceb13c242658499664b94e14e2fc2d6a4887ab2292b38ab94b5c421c49d4927a9f96626e2fc9e87331c5344e94927a4a89484ba7a6d825d3d4850b)
(br 122
(k 8 14 0x5689a8b8409664853314d0ba0fab2a3e09a2cc63a160a715a1f451891134e304d2ec21c2882e9222b44c8812ca1c845c6d1020a35f4b29170bb4dc5f52f5242caa492323eaa89501b555102ca899afa9093a638ef2cc8ba9626629aa592a594292a5aba10b48c8f93359c236a4aaa14b49d411170bb13e38d493340b3525334bc2ec558b318e24c3349f4c429250c9b9c65b438d1f0718a728e4eaaa2da99a423a8458c708b11724c6d05102ea1e35c870721261c65d8a70a2618b725431c438a704391629e5b84994e4a85d9563a8b91490e60d214e3a97608b1d49727424c8589094e2928b8539721d642cb713a12a21c38d952cc3bc45c8f906559020a99c68f88da5e42c45d332653d)
(k 9 16 0x14f5249093147c47c53a7a2ba48d47090a3e31c9893742c23e4c4a4a4e4f44853725a24e51d0b26648c52c9992325ab89c61c61c6a3851a1e10f4f4db22e1464f88789e9b62164f8d614945c50d3d29c29e5d8c70cc8b794346cdb12f5753d08747c53c1326ba7a8b89f93e3aaca1372341172ec38c6da4ea48538831c69093a14d46c2e89091a10e1744694d47c30c174a745d3d08da8e26e296484a6a4e4b423677a622e250c9394943c18e15e6da864dd2338c4847791729c5244c4ae94928c38c9b91b48410e484534ef38c38cb713729d4b47c45c9b860cae92138c75a3e10208114e39a422651b4f4755544b4a688103b8511c6228a4a9aaa80db2ed4d04f892aa8718bb18624c4e8a2bc8812621c8990870a24689986d9de1c69b94110b4c45354912324e524989370a6a6e46c9194125a71828ce312150c8d8eb51c1de7191f176adaaa10b21e3bce3039aaa51c99ae618e9883987715538c98a3e18e204ad6547507190b51c8b89984ba164dcd708b05d8a121c5385d90f18e45c931745b86b93214640b0a23625a28e90b0657c4c94d13f4dc1262647510212e092508ba23653a3e0752ec4e8a70811751755424c4c88312e2841e8e626e10b264538e62086d8c70c47519126e38c510aa0a31cc539021761212bc6d9c62045bcc711b29c38d37175950e30c8a36312534ac9c64dc8baaa24c8d4f495)))
(br 76
(br 122
(k 9 15 0x4fc4fd2324e85855a6e0ea0e658a5617246c9ba8e1233bc28d271994dc29695966718bc8558a9966588599c699852ce507525448cb311f45c930a1a464fc9b92b4054d0254b10b147c9990b644bc9191d442c50c9fa3e0ea99926095162959c62464fd0153497aba0af25ea18a98a6a2e998a58ef4dc1d6a990b14e2045c89d4fc48d155642665e5530b321645c9d28e07d4ac4acb31de55842d4f4542c451858a662748aa6e0458ab49c8a93708b48cef256554e35042b28b82c88da2e1b59914b5c41d41ae8d9591568baba16614b15e59aa64dc5c51b4fc38c52d232364587188b0e343c8b8398d71e62ac41a364dc14e3988da2a11b5e54b48cef07511517415e8a91b0e623ea59de0732cc8d9374fc8b92a12a57412eccb225052b4f42369990f1334bc1de979372367193d059a5e8089ba162020933344f47312e15627d0113a99a2e1661568b91b053a362a638cb318c77a2a1664044e84e9d61de8d81ac5c96685825cb30b32ac578599161164a9c69387180d68a96625c6ba7a22a4e8398974bc133274b312638c2ccb90b32ad4b0b325e1c6aa859a7a35ca709f15629ccd4ad49)
(br 117
(k 8 14 0x9d5944a840d3339440c7294e07524c24c6b1ca2d49f10624c4a85b89f1d457a6618e24e4ea8e17246c9494e958a18b306b0a8aa629c730e54a44ea5623cb121613f12b2d42d55d09d14e3295512b13aa493e2ca2c45747504796a9495545c46c5183ea527282d5292cc2563351b11b1f4ac92a0a48d23a92917213eac98e8f8538859b640c6382dab8aca24e2e6958cfa5e51cdb1224ac9f87d595490b692725631c8caeaae9951d453ab20fa4785708f08f5754f12923e29c65047a9ea98939564ac2561a47531ce502756f2a63a8c755423c23d5925627e13a9392b25ea492d0654a412232aba5a854c7d25501)
(br 147
(k 9 20 0x524395792d235d0b19aa4a6e50c8c8ea5542fc35c2365fa6e859195942164eab6216a386b8b293a948a68518b325646c798c35242752947c2cc23e5193a2b815e518b313e488ea614728b5186a483aa5a2544a55d075554aca0226e4ac2c85f8910579de4ac7d19a3a831d1b2568f8a4875405151851371d41ae328db141091172a497e3956504cd2b1941951f232102ba95506517e3a93a0c30bf54c5795f19a595492ba23eac89ba828a819435cbf4dca1885a3e4652904cd1502eab25a9662ea594ae84dc655641d51940c2069794b3942964dd494ac4aa0235823d371de0eaa1846cef47c2cc559370488ea479ca26e0ee8d92a2ba254bf0a6b329584887d252255192c41166b8bf18e17e09d2fc5c93e31d0301ac9f16e08b40c9997e9b84b88350c1acef143266959b60812741ac2c86d9029b82089107a10c278958db2161ac478ce4384dc911f414d42c8725c25c35848a5e0d6959725983343a8bf0caa487d0b9204ab3141d4564668328fa2925ca0618e4081950322c5052b09121e0d6959b60911663a8879b63bd9504a88cb2253c9b851c955e54103aaca2554904192a0ca9589109114728c755357505954929a328b1252c281d5495542045c82cc8719c22d590ea1723481b6598b715640c671f4668358bf1b625c91314244a79012b629eaa91f0912aa9b92b454e3)
(k 9 16 0x1031062164f842c48c8f853a2eb28ca314f321e1493155507190b12b10f42c7998a0e65390e0e3194bf0b521e51a9e0a32d423e3290b1c646c8703989e62ac60ef0ef2b238d0312925c4a47d15951c08f36c72a46b7828d5b1231ec4a4f3206256718779475651512b2e54f2bc2cc8712f564c52aa18a4e88d0da2bc2925c832902174b508f39423c7196f1d425671a2a4884a85d11b1ca5388a88aa56464455291f41565392940416f2aa4a9291f4b10a71622d4691150ab29c910db12a22a2546507322a3e84aaaa71814e518ca5541554ac7d16623c28d1f27a8a93a12b2d440ca72e416a3bc17446a2a50c54c954f41569ea3e0b34bc2024552f2de16622d0f4f4274589de27a3bd2914b0ab4cc63a3eb984989514e18e2e8538ca275190398af1164a89191f2668a9c6ac9860fa5bcba86dac61062fc5387723e21e45d6f53c3589f0958af38c654751231194cc8f83aa564989589f29c9504fab223e51c798752564582ac811b616e459470a712b2dd1b58c8786d91721e40ca38b613e4886d95922e4b88b90b20613e13e479b6a798a0538ab13e2bd2b26e26e4085593715e9fa925041791d4954f42566da5227aaca2a6686d899aae2164cc9725e2568f84b84a94e8d8aa8e518a8786d91b0a73bc85ade15347c9491b5742166d86d98a66847c951464f47989e2546694e0e529d292164042ba59879a3636c858ea14e1729590b40c1b63bc7313d3cc4dd033156309710f2cc40cbf08ca0617e859174041ac85a3e2062065183a8951cc6689e92e5383992911e2e44ac8f88125493029a361cc27a3991b0cd22cf30958e627c4b9b662aee0974cc4591711909f314498b91374cd0323e0ea314f3062a5247d2b12b2523cca706d92e4f49b85ca0647d0b53cd7))))
(br 140
(br 58
(k 8 16 0x1621463ac810af2da18a668f52543d4668bb206498958ab2cc7187711e1752c4811b6ae9030ab1b6a48819ca0db1021c92a48818aa495d2045d5950813d41334a49694120436d5d5942045b8af0812ac5d9ca0872cc38caf1562ea4e8920952cc594438f528c4e8ca95e2c8fa09205d8923e90e0a3204d711f3ac13a5f85f92a24e518b13d4314cd1220e61ea204b125212a4987a9c61c6668f2458938558971623e8af0b111e2fcbe8bb0815245bd4d3d46683988f0f54dc950951413d49d1411021f42ea3ea924b41f55d06522c9145c574728c512a2de4fca4872a364f4949d60872440e64392a2c4af071aea45c25503149314cd0910949464f4811335d43948189f0732053735c1ca45d332464ac156598e34bc575313d4a7)
(k 9 15 0x6d0f5274ae85a114244628931767282ec718931149e8c513a4a831c3d4e311b3349506192a2a84a8fa12a3282550109a24c9113a08a1f45649d07d53cc553424c4ac5d91631418a2fd170f24f84e8ad31c21c30ca318a24d0301acad4045d8c539565151075b5a18d6544d15d15d29c2b4bb4a4e513a0fa2e44898a1952e53d0871e60c529c49b2a18a654e30d74f44eaea27a274950254bb1eaa88a889538c244988ac92f2e4544d73142666197518a4e85c83145da2e2b25390e3ac6189d4a57d0870eb29c6b87d0558fa24e4898a14e31445d2f0654f45197206d2445d84a4a712e2ac4a4931f435cc53944cc5188b89347c719eab29020ab1ac718a7101194156538933942cc26e268ab10e538166a89ea7184c4e54a49e9021ca102594a70811ac718fa04ba4e4398a2de40c2cc4989f4044c41951b12e53825cc310149ce3043a4e6292a2e829a1144988711eae8fa0974fc24ea996612e49cef017d4111e99899aba25d172042443e98a27421c5f4cb1c62047594e2ea618aa08a2059507753426618c798e60e68d8818c320c19c8b0732045d0551371751708f063534438fa4a84a8da29a4fc0baa9966186778aea2e1c623c7d1e4b1))
(br 148
(br 90
(k 8 14 0x2f27590115e2f212e9e8812026b834a4e14f1ae186a68a69d61ae296758974f4535271a5a911f12b17939450aca242a68958c306354b4aceb053a9e14f25d2b35c61527524ae89595d09314b22d4f4047d12303cc5994318aa490e938799864f45249e8793ac1d62cc52c9313e3c8af13d30c5f86513a80ab22162fa628958ab13e538408db0eb2845f926095aba4096214e2ac691664b83ac8b27c5189e91e0e649834962126508811d41d649c619161962cc5392b13e2fc93059926578a48be9025745891523c794c411e1f49312b27c6284b82849318a638d21214ac5753108f9260931ad2b06515c53c52d2b15a53a922ca6289a8c50655953d20431c1449f274b9)
(k 9 19 0xd646838c559b628c811722664f83ac8b19a2e4a716d05b52b1e48b0db1f447ca493e3a8524750651023e8a109d56429cb945c6385ecc309e9422b4d70db052d491f52714e4f4404a491f11f4f4c307d35dbd09ea0256c5e51f0fa296959d612629e4e84187d2344ad330c711a6186395a0959268b89d27c27ca71492ba2b40b3574654f4812e41429589b8ad08d524174a122c0f21d48b4f422ea490229e1268b91f2f24f99a05ca96598509b61560a3204450810fa3a825666aba588a10cd2b41ec3a8419622b57906b15a3291612b27c4589721e408ad52c5f8ae9622c62cd3d045b3e6693729c32c47c65865a562286530d314d416616657895a42a78988989661313349f06d99a27d2b07d09310b1d49f08d126599ae9989892b071a9e4c4919de07d35c98966538a49270578faa78408a13345255945c1de11e408ac91aa48658ad0814ad3130d1508799a204334578fa1422bc4081424388149c284cd262a791613e19a2041b6a78da1d48b0fa6b813a4f8d212e1761cc4b94e4097208f36c10624ccd1b695895a420ea2ec1cc8112e5384b8a72563e89d13124e59a6616519a6154f2e212e2ec8088b5641f49e875162578ac90114f524b2a4e1020d2509ae8b98a1311a42663586181acab13e18656a4e22e1f44f13125d0107d0b31e45f83495a4984852b08b2fc5983e9062b4bb2345384583c89591a618a70bf14d4c46a429d3153c959d617e20c358a72bcb104d4574a73ac3e832d5d30d31204e5))
(br 92
(k 9 17 0x3c8e302d49f1349a85524c6286193a06193a2d48719427c4acc526a1262746287b10e4d43714915e2cc43821c9d4d4b50530872d4ab08f96a6192212621c28c5f93a18a3b84e88714623cef1f412d195911893d4aa9590a709982787312e538e3524f52aa268ac96a0cd24c1265581d6a58d65996a30c4d47a87a9565191b21e3acb520609e4b8134792b425c27903194a707a86512e538ab266718669552ed511170531862a8650559ea10e3289729c12e538932d53d07d03e99a2b2539560a493e6693d3cc0a492e29c7d53c8712b09e13e6692127a8b81ac9f08d8e62164b90e09e21c939565a98a40812124c4d2d45f4908359171492d5552742045344996a9e827cb504f96a4e86198e2045353d5d45f4909551421211dc38ca490e4e81cc5d9de13a638b50f29e85384d2041e54d3d42048b86693e23c1f45a90e0e61643694210e2ec9d31462418613aaab123125a840d895d4142ae9894c53d04e97b0f353c274b521c30c970fa2845583e926bc8638c31272f21f48f88f96a42c87156a4847c9d22e4cc9f4d469021cc32744cd0b13d12f2ec0e63184e9e645cc30faaa89e8484f329a6185da2e22e4e86184e8cabc87d4d48d)
(br 164
(br 44
(k 9 19 0x9b88f1c69983e90211e275170e3102458408a11a42044cca30eb2b4578a10a145c4e8ea0813bc4b93a29c3484548156448a9e1021221f44788129cd716f3ac1c653aba15e256859155041743a88a9026684e9ea12a2742747d1d62043946905d13a4887199a15e0e31a4a113a6284f4e324e1d446c5193a24e8084ea167a9160c524ed483e9ae13a4888f9d615e20475ab20ba1d44099a1762cc2ec9d3d51721c23e5d822a2a176808a5ade0f347c3146b1ea1372fc638568ea8585f9761223d4216a99d64e9161ae3344dc8f1d6274a70811373cc254478ea45c204205372ec25445c813144dca705fa2e4ea664f86b83991708f2bd53236262718c713a18a4c48108b1e629e8793325e0af4cc43c8b0e68d88592b50450c2549f15e0ba5984e95a16640a2e7a88b8278538e68d84f8a59661026baa614e45c8f18e7592613527429c568a15f43bc1cd710a745c4f487204204f30810a746c2cc4a9c61762bc53b0614e8b84ad1b053902594e33cc0d414e3192a508ba0af2545989a9422754d06513a2544ad550bb12638c4ea2a0b3204f5144c3)
(br 60
(k 8 16 0x9127c618568b51a416a4f9021ae1ae808c32344ac4dc3acb54c422cc72ba5b421cf508f28c5f9222d427c9a85aaea9885f859a9e758599ea858578b508d01d27c409223d53319a16626223cb545422a7a8cd45c7510f0cb1d68b8db2161864ac6b8478972cc5788197e11e35c5f8af1cd5308b99647c22a509861ea5a85197e12a57a3626242c25628895404216758ea45c2fc8b31c93075a2e30c14b3cc598e633443898a0628c57a6e2c630c21c3e9ea0ea07330c799ea1ea3356335c27a4988f93d21ceb08f8ea4553146ca70aca4e2f25748a9354c4122538f314210e5699a16621e21ca73d446c5c52b26a262564f305690e7a82888d254102568a7594c30c30af0ea468f34cce3)
(br 36
(k 9 18 0x3141dc17421c7518a3e92e2361ea5594e0ea0d65591e1b616a22e2d5271171165d83ea9e1065390e08f16a348594e3564c306908b90e5d8778778fa2ccab3d49d13108b1591031a4eb274578399ae3349f03b8ba0fa1c629c5d19a3d87506b15e3587194e1668087d1742bc8b14e30c3e8ba5d85388a0538808d62e9eaa885382e96a8a830cbb2741ea5987a95e1047519a4385a8988ba29c3a83988f3349f25414e5a93522a3942d4c504a90e087254c322e22c254558fa10e29cb502b8ee38c7b1744846d88712a0ba6693e0e50cd314690b4a109d04193a38c8711e16a6181174dccd2ec7593e18625c1d48711e13a4f8c52cc1067a83a8439067588b84a9e621cc329c186ac96d0599de10e4792f3d447c9e88f3ac21c758439ea3e88aa6222a2eccd09f314ab204116938578fa26e6b85788b4c42ac4f96526a6683e85583e95e9389f08d8fa6b82ecaf4c411e4f8af09f45ccd1d42bc508950af46cc31591762b29988b08a986988618ab334e30c32748d)
(k 9 20 0x7590e328a7845a2e22e5793308b29c24c43a0636d7522e3a83a9ca0aa1d5350ba98a1d4b5186508808538e311716a29c478ea558c30328e54041b6ba8e51d423e3a96a168328750db206358cd0ee8a84783294e10e5798a4883a842c7522a116628932d4478fa07d07d194751c60d61c63290b22c35c930752024f4a106b126618bb23429c778db18e3942bc488ca06532c9e9860c74543296a5682bc8d0404bf1d43ac9b94e04f2063a91e488ba8a716a2bcc515a4f81d65387d1d42e898a6a1261265088f8fa0ea15e9b94e5a89e86d84f90e24c479ae49cc514d0f509b8539565f91710e38d751d442cdb0938ea268728ba4d4910634f51d49a95a2ba045a623aaea26238d352342ac8b8438a129c7a8ac89094261825c752d44842d4db1f51566411e728bb14e2022a8195013d40baaa9352f25084594d0a114e438b59565042ad330a145cc50ae871aea0ca669223a83bca707aa028b8c314f13e2695a10b1226293312121628624c98873266628ea5a8358ab0cd1d45643a97638c2691abe82acf50a71ae2ec56a7a14e5a8116669172ac3e84396a35c25e4f4d729cc509f12e15a5d85d89729c4dc8b88f0cd1f45a93106b3d43d4a70cd30c174e32ad15204194ac84696d4549a8338958b50c338c5690e0b53bcdb0e31965f88b93e93826a6d98624e458bf14e2b25a92208f21c3e8e353c4ac0ea95aea2aa8f852d1f2d42d53d07d4d44f5593ac17d2d46b15526a3e80ac8b0671f4bf07329c2fc8f3d49d))))
(br 172
(k 9 16 0xc51949b830d6522a3d49d0eb1145944e8da0a61ec15e7198607b38c49916274950c522a1940ca618f52747d0950599861224585992e28c38ca721c1c6618f618e4dc9f12111754c45cc724c18a30c7310131c538da1c630c4386526e3e8ba0fa38c24c27d332444e8eb0b316e27cf50f519a4f47186522c1762747d27a4388a89e93a2465b84b89313a5998612a0ee5d88a895275170c30c338c9b94e04e8fa4384f99a45c5398a4088b90b0e523447d211de36c404262729622967a8cd4dc1225881ca58a6e26e8091e2628aafa1944dc3d44853722a5889312111e538e602c4f54dd3107594e24c592042621cc5f9621669b82ccb1404459621625a89e986162999152163189e91f5c420427c7324c16230c8f0fa4dc871010eb4f51754c1864987a86b42cc703e8f506330c48b06242162779e621c31d6504b86d95e6194f08129c3ea2a718f222a14149c728b54dc22a938e3186aa83e91f057a2a2c93753c15e2ca8616a0ba2ca7a1212742c8b11027a8154b10ca1332c45d9ca09a5a8538408ba2d515115061a2aae91a0ab12e778db1152bc728fa08d29a618408a73d45aa7a1370a73cc9129a2acc54c42aa1de4c4c50af133216559ca1b67192213e29c3bc5f8a723e4896a0da2bc438a712625c7d0c324224e8a822d2108fa424f9ea3143d46d2743bc30c4d0e313a3291abc817e728c515d194910911b41163291a1ea3947d0f52745553d40469)
(br 180
(k 9 15 0x40428c9a9620ea5f92b23e15e58a6226e6683a8399627a8578589ea7189883a99a1472165892b3d44c5015743d42029b898a1647c750c7102498b28f538d4f22c2564fc4d5373d4578399d63341cc47d1b4c41d4a78f523c1d44d49092b3d41d4cd38c46c9b9511d64094e13147c15a58a6a5444d5651512545350107190f05d1168d88f2c4f530c2842bce516227424c4e98a4d41b63a8e55743944e9ea0d74dc38d271631a95052b0bf11f15e38cb14c4164555791354c4509ea0ea14d26a7a88fa624acb1142ae89889b9ca2ba7a8aea9a809852aa484e328e4ac314988e542c4c42c52d56c1d4a693147c534509eaa79160508eaaa84b93a0ea554778814c42bcc50f50ea1561ccb108b4dc1cce31021ea4ea6a26a3ad2d29c5e46a4508aa4c443c4ac2dd1f22c2b4c73d42567a95d4045e42350105d2c4659ca618d225a2841eaa189527e35d0106baaa0a1534f513f5744fcae8f21562c44ea6a29a4d4cd47d17)
(k 9 15 0x58827cf54d42282fcb12d447d1505f8ee47c9312a24642c3cd1f09897e5a8988f523e998ea2060fa51c66a9e1160ea4847309f29cd704692a2d48a8e509117522c40caf4d5310b71462bc4386596293a6e1ca2d453c5a8ea4849e8ef0690b524c3348d10e4888b13333422d311ea1222627596a3aaa61161534cd3116a21c3e8cd4dc574a893d0b54c5832064cd5d57c9eaa60b33d41163a86196a72a9a1224c43e8af19a9b83a8b528e395212c41de3956f08740ca723c22c5b8870488ea1221a4d716d2bc3e829caf075245310db335371862661312d49f0752dc2dca718612129c8723c650b51d63d41ea45a1624e61830c75a3e53c5f8399164998e0d72dc2bc3d5430b54f431c3ea3e196459261222b47a821cbf394b107aa3e1ca588ad0954f48a98612a24c5a85a85f93710645875a7a3d50b0bf0bf2d4569621462d47789526631d1f1d426e668d71d61de989210799de7a8950988eb1d42e9ca53a3625a4d42c531098ae23cd331030fa6683349195e03aa9e9aa4e0b14d53122c53c2c4f316b1d41949e87d21c999ea11b2bc4a83a81d4ad4d44a99a2cc244ef15d26a21c599ea0873d52129c10f21c4d4ad3d4329710ef27a2cd150b313d3bc3bd1f3cc2349530ce3)))))))))
(br 88
(br 97
(br 148
(k 8 18 0x13d1b626c5f8a8898aba102b19654ac20c29a58d2b43c50d1717e2cc7785a8278b358d1f0b2a7a16a988bf1deab89e8578bf4aceb097146154a7025c8347c9890d49d3502dc8122c24c8684d8bf22cb508125c2dc6d10d2bc58c41a426282f897a2e25e6d84fd1747c3cc5691e2fa23e4ac8b1b61b62056d48427425e4ea4259847c959162bc2bcbf11f2044acb34d422c5d8a326a779ea0b34c422c988988f2274bf1de13625e3891e234778b30ab93a418813d42ec9395a15e5f891a62a189894e22e1de2fc4f13629d0d0f50a312e278919392b413cbf07929d1f0eb06915a26cbb0af0d2b187a8eb52c264970694e42355d0b54c44c45a87593a2f64b9391e52b394262256b686592f5cc5f9b62cc204989ea166ad82752b3bd15)
(br 140
(k 7 10 0x9f91625c408af1461de5d84b93a46c718b35744cc57a061767784acf3434102a988fa1a8b94a08108b2650d3142b44ccf315340423c9728e3887a8187192e21ea883587d24446c55a4e578534a890d0c23888f95a21a5b9760d211ea68f527495)
(k 9 17 0x1e62ac47c4b879a627288d88f9564acbb29a33438c808484bb27e45d1f045a3e668e628628e1cd2b2bc47c358bf11e4e82fd432aa12126aa19c63d421e719352ba5548a95b14d5f52b5ec43c8d89a9552424e9960ee26250c40c8f08f1cc630a6a4254c6d9c61de43ca68809ca40c870e516a24ea6a1a23e20412a578e523c1c48f90127453496a1a8b84b55b08b27e8f8554f527a4e9430458ba9888fa1a1de47c8793338cf309d09d0e32bc38cbb27a4549509515426c8f8cb2d42bc8698a23e22c9e9313d43bc5f9ca55ab2256394534b6843a6a7a89092d67422e9a94d644808a98732de9886d83bcf322ea992113a2627287a81cd311ea79902ac8564871333cc529c6087284644f327a0da1e6ac9354c48bb1220646c908908ef294b286d8879de7a86d04ccf5534ac92d0ad881aa646d4d1e6988ac93a728a68a6a369aaf23c831435a565748f84b4a0a1a5549e95d13d10f2d42bd271d622c955e447c21a50d2314149c4352d5e45ecc8a5672811f395690e54cd4d0e51475a54127a7a89fa7e1aca38b6aa225c8aa5609547c95a6612297881838d674cc8d8b18ae9ea9581c634ac61f50d50450ca68c522a938434b6a4e2d52d01c4f50ab1a43c96a25c5186d13a9eb3217e17ea98ab09547c50c48d3f2061ca4052f0a3a9a9389fa3e8682bc954f44e82d4951433944e9ea073254e35649908a8da4c4729210ab07745c6d8758a3156156578bb3956f17d4d42cc2ad6f1cc1cc4ad311312fc4c55b08f50c2ba5f9432562cd3d0a33bc56c779272560da98956a981c44911f1a43b89a8490d4554450492941149902e9162d4368a506911e264713941cc2d48b19a0da5798a868908a519a59453535079a1a15e90899314e34e422e2a82ad3510e368a50673bc1dcf508692e12e818b33ac0ce9a9220da3c859821c6d4d47784385518c2ccf52743bc52877a6a1de9090d28cb9)))
(br 101
(k 9 17 0x7521e434aa89488da1a2549596a2565d8afa6a12a27c1169589a9195049d1592d40ab19cb51754649c847cb522c564bb2440e30f2439292744a43c96a3e83c91928c2424545a8ac9764e469086ab63c85aa5212a2ed1908f28c9b49c21a3c9390bb0869769c8ac93a12b274791469389391708b275192942cc4f88124e4e90f15d46c46d352567185da6e458a091e4c427445ab226a0e2908814a46905d96636cae9174642824e92207557413d3524243ca309d0fa244458530a34647900f29ba2e36d5909091636c47a525a9ea0734fc458792360f314d4e4e326e46d2b093a7224e46d5f09ba728b8ab36c1a49f87191646d210879c622c8b8ac9391469b8458f22ac9f098ab24d4a08938f34e48ba1a0874ac9989fa2e1424f4b685aaf29089e87557422c9590f1b69a85188f4341029f9170f22ec9390f26628c5593e9488b827c3a93f22e7a88d94aae83a88b14a8683a8da8c99a22e12b46c4f88109d116478d24e456457d2723647c8b856d412ba95a1a11613f2728fa1a21a5748f08b46d19095902116ae89f0a312b53c27d1715b19a28ca74d42049aa661162cc4ad1726623213a3493e7a84fa2a29e4fc2be959164ccb54a4eb)
(br 95
(br 117
(k 8 14 0x8b28e56c9e89995b4645751f1594844c4e526a918792422424e93f0694d424e4791f3942746d8e609d27c908db131394ab5bc256af88b0af9162be5a8af23c23c959e62022662d47923210eac93a27e11922d2725e2ce9995612a1561f55d265531551332ba9583ca6a0e69083c9ca8d840422d5923e3485a89c91627279872ab216a318f21351a4ab0a590324e57407a104915449c8ea56422ca892a4c85047512a8ca1a2ba15d22c53a6a12722cf50b313e5d83ca2a272454af09192722c5d89d09f13a9981d4349161855d39427c48c3992727256c8b11f2564381d4389ca4796a9482ec4c93e244b9)
(k 9 16 0x45c9d2944881763e93a5541cd2336c23c6da0650c99845ab61171164989112a22e8697612a3bc819e610322e9b90d1720fa338992529595e08692a22c4345d9de0d24848c90d1722650310336caf2164d8799330af40c4883e9172ec5a94aa78092818248e62362323988c9565d92a4e4948b90f22325d46283c94a8681e43a9362ba9484795e21a488952d41692bc6916a15e40c7907d2e5350b511611b22c5a8d21e64889191b2661228187994a3c85a8579164cd293953109510136c2bc730af22ca5809e579de36c45a3612a488308730db46c1843cc7313e9091527424646c8f9161369f93315e728a1951045a424dc691295bc4c44f49b9354a5571170b54a51b1290922bd330b314336c8ba3213e1dcb92ecf501ad0d10323ca391f22c244ab096842c8b4a44383eabea7816c8188c91623c695044a481a6611640d171324e82552309193319cdb13a23c46c48c94a160922724c47940c40c9d22cb504592b2ac56c434a988b1ac20d331728185bc9b2aa56c4194748c12aa3881a568d82754f12227240c8f034a6aa088c9332541d49938caf022d532825645a4ac93a2d28d8d243450499846a52718718694e4594ae8aea8255450c4d84a95e295590ab0b526c52a722481d44a8a519c38a320671f4b92ed27))
(br 102
(k 9 18 0x5444cd654a4ac93e5040e34cc47a52504db0790d22648c93915e29e27e4a4812722bc4790f36c5f44c5150c55d43156509991513f314594b54a4a09024fb5a16d4e40ad2049b040a56358a711e9494d1594f48ca2e1c6132d68b92328188f91926e1322a28c82ed371c69c8ab04ca725ca5626e1165d8ab45c264a88795645c9794f4a19271512d2958aca9a08a8ca0618a38c5bc99847a6e26e398535394ac5449e9c6228544c50c54cc9ea326d8ac902c285388b2360b74ad7509e8ea4ac8faca1322529596a1654a41e65583ccab2d45293e40d3f093a862d4988ba8b54acdb1912ea2d4478a545c4ac1e42648b38c4ac8f95623c0e68c8691326251b11b4fc5c88111f27a2ed173d55d0e310329c4f84dc731272c613e7a95650c22c22d371e429ca09c6b488b9020f21c6538920f2c4838d1f22e50d3903a8ad29c578c388b87d2ac9f04f94e15e4c52b0758f2418ad0ad15e719161262624f96e28d2912b04f95a13e3c88d12228ca717913e3e8578569568b9729a851845c7112422c1c45389a8a78e245ad211f2864aca7ad2534ae9420e29e8d2071a7250b1224e13738c6913947c9eaf209f1163a88109f116204c50458bc93e3a94e0d241826abc8d23d47d1791ea4543520d2b69ea26abc8ba23c5184f881124a14a41f4408bc91514a348418bb1c5590408f50409ea4fa6629a3e89aa2e5ca4252da927e14ea899107d5e4545891911e4389752625049c8a8a320958fa2852910b1c63ac818a329c5589ca2e505350a882eab24c8544990ea8c82ca45a9649c9fa5223e49c2ad1714e9c84e48c9161163a95e6283c9170f322e9c88ba3252897856d8528e9c97d2ea2722728faba23e4d41168fa72a88a789b6241e627c47af2142a884f89b29c2652b4a423ca789b0fa15e388298ee2ed592d50d)
(k 8 14 0x1c653c8b1172b246438c232988ee0d23987525412338c8b4a44681a54f0be419ea1374648d8ef1412aa574690692bc4642bc694c41c64a453caf2b234857a32938fa0f5464569592442be16a4f92f22e3588b9192cc2cd4f3ac2ac1e69388f53c5aa9e9388193e24e17d3f0e543c8b1592723989726c4c44c9222945c84d8818ef0f34ac4ac23d1925426e4d9ca13614e79a1a9882565a87d1169884a9363bcab0a09334c4e3045cf32064d8ef1210ef504e30a68b95d4a08a0ad24e52b49c21a23c8b12910f22c9590312121a2554d0551d4e30830868a645886a5624e4ac999c67988c90d17223c39439881a1a23c5c9e61e6958e326d4f2bcc5)))))
(br 92
(br 98
(k 9 16 0x1dc1424087d093151204b50da2142049705a9022649108193263835cb50e61b44281b4812ed210558d25789e17615e5989713712e4f825c878bb2cc19c5da2e0652d4911992a29f90229e0e3565812726385389587b6641b4c312b6141865a90246c204ab3bc15eb78544672ec6385449925c8d82454f236a582cc6188124527272a4825c4791b2044e8af10a9090e159434564811595249c86394a274214a7102ac899079ab22acb54f409d4f503077ab25d90f30c2bc524b52669885d8c721c43445cc70b55244b8369492754b07716e21e598ab12e31c52c71939256439330339862ec819331c64e52f49c27409f274a5176ac8d716a908d61390fa4f85588f2ac4ac971265a8594ab1f440d4f22e26c1c42d44f8a62ca3e9172ec1f4b720416a29a488578fa4f8a20a712e228488971f440c1155127e2442d89727c4344090a4c82449f0fa10a5382047d1140c0aca4f8fa288da10d2924c84b8b510ab5871a9e07b11e5a90213640d1731ccd)
(br 99
(k 9 16 0x15a2342124faca0872d53d1654ac30c4d4451351ea3494f2122d445c8794a2924c84c92121407b49cc312e0f61ac8509921e5984c91920c52ca347c2d42d49f2128593a21224e0f25a8830b51864b84690a4244c93a9484389921e1444388310f1064c98653c284669d68f88f83589d43cb509e89943c5f92b42c23642c7587591b4bd1f13a8484aceb13a1d69c86693e29287a2e0bf56445d4f10219c7906b214256358bf1a4b513a23445c9c88d18617e4caca25616ac294f1542050909f949242959472122429c9ea18620c5a8ef1212cc5fa6a9492616347c58d2925a14a2c63889e92b15a1dc810508ce4296a0d227a5288129227a8b88d46c0ce4387b09ea5e2fc8fa2e4e8408a62b22529784e85f08346c21c7747c4a4a6897a56779860712925a8ad0812ca528978f52344ea125d85289c92b23607a84884a7a2b25289c93d2145649d2aa4c89e89910a46434a9a11a204ab8ae932948c38958579652aa428a52642654d53c15e4287a832aca84842a9a2984854d0508e648c9c90e056a5e4e48759425e1068f9ea948a6839b2a9a8a511b0672149930ce3)
(br 97
(k 8 14 0x1541dc46c670e65a88fa1e16a1028f83d8ee4b90311f1de5189790f24e1de1649583197e8188f8ef4341e647c47d0f2563c83384289796e9e8d65993a0ce24423e5a90211e8183ad2f06743cb312125c518879030b30be9588311e11e5f93a998a327e8190f10316c9c84f09d26a2943c8811cc434779030b32748509d2441325192e23e4f42cc818f20f24784349748447ca317e7594e13510a338598e625ce309586d0ee909170909512053d12b29230e9e827a1a0ee908871330be0b521d1713513d45c4f2052f1551568182129e95914640a1e08548409e978ee09e9e8670a71364f45447729219c6b1431511dca33bcbb)
(br 107
(k 8 15 0x40c4f8990479d640c4b8ab2d44f4b313d2428487583351f5e42fc6686688547d6505990314a99897932a8810a669030b322e57a669e8909324347794727a7994325e43c2650328c0af146669334d52902044fa6643ccd1324250b24c1265784f90311a6684b96a165194669322060f63ac730b52144bc97204434778ad87b0ef10e8d9022067594610e3ac1027590a5294e0d62fc5184f517066a2e28c930ab1f40f64694e9a85f8668bf2342fc779562a2aa90a08da6a3e89a94e424870cd14209310a668a317e81846a1ab2846d0315610e292b28485495442a295abe4cc812d42d41665a8690870d628c810b30d653a7a1f443565294bb)
(k 9 18 0x45cbb13a17638c4e8fa26a1764694e1514ac1064e8ca10a5193221624cb50b509328c23645ca59e614a5193a38c23645c55a1a5d84f419d4f1d649c9d035a662aca309908529c28c9d2568584996a10a15929d5114a2d4bb0a317671a063b83ac8c93a1ac4688f3ac41a062aca382747324e948399271568f8275032441512d44e875a4e3584e94e85845d0324c264e304849d26a1547125a0fa212468ce16a245510a51ecbb03e9313cc43438d031445589aa5216a4c9464f84285182d4a7a7a7989b2743cc5a8a325214aa894729c22e49895a8e2ba51c8d1794f41f5290a5544bb0a311b1492749910329c4ac4ac49a9e2724c95e14a07b234a72ec46d0938cef099a5627a27d032422ca8693509f09b40c518992d44fd0905a9e620c2d50d07312e3ac144a327c0be1ccab1d68b84cc5a899aca29e9a97e81827a4c5034ccaf24c43424d0310a25643c45c7723408f4a4559173ac1a50310b43c9f09c93d3d4106a8a0613ea489ca1a4c94e1462623d84689f0e22151708d08529c235170fa27c5aa0603daf29a881a363d4428d226a86847cb507709a8ee26c4558c46c999172144d41dcb515447d09204bb13516503da6a4ac14cab4cc539091324f8850a70a75945448d9325d42147d0ab4d50338ccd)))))
(br 80
(br 132
(k 9 17 0x5382d51b11b2dcd70b506d9212d4569ae8582424f90f2bce316627442c5589e90b46c1d49ea6e08f1569b93a047926b789e93a2b48d84593d4dd1f09e8b55952912322e08b8db2d53d5bc22e9ea3610e4e8b2a522aca70ab38ccb0ef13742c2bc3389538c0c2534e310b4f4b282cd0b1561851f0858b31d627255a3e38c930a384096a4990b4a44f13d13d38c1a435a522642cc4c89524d6d262a1a4e71885a6e4bc36d390ab51c32c2ad0b47c4c83b96a17514a8f8299c62d49305aac65949c95d4a47509387192e3496d11a1d49d10b0aa92138c4ea6e4c448d3925e59442c978e34f43bc9893d51c5b4b497d29a574b2a52ab98e031c9954c6391b1222754d16513a8b9262ac5245a95a8f93111b11716f43d330eb266266a991b07b27455a3e9e89e84a87746c544f50909464087a93a1225594e09d0da264106278ef07312e4e90211a9089094e7aa5224227a4cc43d43254b287792126621e8d863a3e7a85989e98e529c66180b23b8cd1292051713d22c08daba9ea2e4a88b95508fa2e5a92f5244f88788792353c204254930be4dca78755b41563d53d47c4f82556d4bc1664988d1462544bc5a8ea2c654c575432524dc978ae95346c8ba7a19a2548313cc70a191b2aa2d4a33bc53c156a488d92357431d4f2a2979ca05f53c2369e94e1dc2668791724e50c4f52f12922e4bd4f35c54c9496624e778a9894a8648c998a9a1e719b609350c9b8af14a4f41dc4b8831161f42945d15e5384f49508b13d2543d13d1a4aa8388812743e83e9cab682bc554a73d429ca50af14e7291a0d750c9b93d15e29c7512f12f25c2ac5f1373bc4f89e95e3d84589300f45d4f4950554951746109a1f412aaa91a11a7280bac292a32aae9492aa134811171332aca694a0559ae26e48cc71841e89b9c63a8a993308fa7a27aa6ade26eaa8a693d13d31d632d44f484bb)
(br 148
(br 122
(k 8 15 0x2c89f3342648b2bc8b8668db13e538204cd11645c5195a23e15e4f51712616329ca893e15e24c38c9f146a78909de0b753c4991736c2ac2bc29cdb27d332ec27c2bcd72cc2ec19a409b65a8958a18611761565989345c594b514b2862d424c3491616a40b2a1c63aca192f21646d7931c274a8846afa9591f27a9085a8f2151664909312da4f43913d11610640ae2534544b284e90248413a408ef48c48cb28724e4590b511a4c8b28b29210a48a89f857966256b289e9b63bc991212a21e4811b423423e4085451f2964ccab1cc45d7b2729a81b41e5391066392119f1366d8339162fa5b48108b176918b51a4c3)
(k 9 19 0x35cb8a6a1ae36ca4b0a242bc9690cb1831026b8c30c324ea5aca1761d448422cdb13e21c4d8af2d44e4c522a0871b65386d97625c57821caf31435d1553c3148a8a5a6a2f2a6a4e04e54f4d42ed49121534d71860d71849caca2f20eab298510a29a5942ecdb2d44dd1549c7d06d98552440951075594429153ada906908b0e64e88f9760b51544298e28c4c843cdb097ac622cbb05aa569985d92e28647ca335c4ac38c4e8750c32ed632bc0693154d22a2d49a880aba1b64356549c27a574434692d431c8512f454eb6540ea758574550579323a98e1d68a83bd1535c454b307d0992928a93d30c26e8a99613629c5793d09b0e321c538db53c4f41b4909766b80d2124d70aa242939762748113262ada04096a65859ca727a0a711b2ecdb2d4d710a15e4bd150408498f20933ad2f09336cb526a16a5798e14935c5788696a14eb498a2fa5341b6b498a0f2205350814541ac5191a61a6209f0af4345d02c91a4348b10d2644084f4db1160ab5b4a1a562868684c8fa7188b8b4a5638ca884695113ea78ba1a427c2f8f65d85d9862b438caf01845d15126e2a9762bca715d205350718ba13e22e4090a1a427c639321561ab2a1514ac2ec8b827e958a69985d94e2649f05d95115e4fa9215e6385a43c93e98a2a09092b4cc4cc8114c4841b4af30c4e41752145c0e621c4589353c50c8b8934ac9e94e23622c9931410211625cbb14e6d85388b04594e3488121c0aa4088f0f214e348539164986d8869264c840847843c531a4930c514f24c87132638958eb2161ae42d4f0eb1ac5d8868a88ba5388595a26c9f2d4cd))
(br 156
(k 9 19 0x3bd0f0b54cc2d4eb0659d67281d4db1ca5186d95e097a0261836d011162c69e897aa21ea4c4a795e5d877a2a12f12b22cbb13d2bc9085794a6283d4c316a18a49862a2a4789584f8d74cc4785da2a0f31cc6d88b314cd54c1466686696a29a18c4f48a8a545c3a83bcdb14a3d9762cc4cc6d96e22e3cc6b8a32062662bcdb05399a0ea5d8af31436cb30bb1b65b8e629e1ae8b99619a0db3345798a47a6e1263343aca70908db19ab184bd31394bb0af1de27c80a4e19a2563d41de7a83690a2487a95e5d84d92119a628ba266314658ea13723e4594a0cd1ea1d48a97622a488da19d6327e1212ec8b1d618a484af16324222a668669162bd3509320232c6286d916728d215e3946693255822ccd103294579310751ea3ac988c345423e6185b51f3ac16a8f99a0ea2aca393d116988c524c25e4ac991160eb1a452a9e0eab18b69860934ac53d1f16a7a92707513d29531404256484668db22ca78c396a1d422d1711f16a1d44283352b22c3351758c1d48b9ca5d98e18629a2e8618639030f5484690854bc174619b65d8458ae8592eca50559b648830c4ac9f18e3486394a2c69987d14e6685387d1d425e14a6698e2c618e939863d43393219a2dc6589909931ca302e93e2dc438638b30b30ef5352b03490e6d82e9566184f46905d3148b0668ab4d41748aa423e840c998b229c3e92f294314750ef0f536c9386d88b3346388194a1d4992bce30c718611f1843a97623e5386192f56c4c461898a5618628c30cdb58c4bd27045cdb2ec4bcb553d010eb29ea888f8bb33440c9792718636c908af12b16d47ccd11f24e8b98a12730c49caf0c553c3a85794a0bb15e62a620c3314cd38d0d)
(br 164
(br 102
(k 8 11 0xad0ba0c24688108126ea88aa176bc9322342657518507938d790ab2ea2ec610538920e640a7a0915e43083caa29a92a5941862b4810812ec0aa46cbb12422e6183497653840ca71e457a2a1561644585504194d2ac4cd7d04aa9a5d8d20e60c24584916309245cbb13709221ca70f322e21c591741372562e9160ba538972641241241752b1a4af3142044f8c722a29cbc98d47c9e8798cb3148a8409762b46908713e0d25d84798a176408921375443484d8c707724c6123e4543c86b264b5)
(k 9 18 0x26c7585786dac621ea593f26613a9392130c2d4d70248ba24e908a32ec2ed4f0658538409766b8eb0a712f2ec4e986196a78922064cc2651516a29e4cc31c6194f47c30d2f14f1762752b3ac4bcc514f12e29e578b518a6b890a1e23c9f8b513d47c38caf2662569089e8db2ecc3022d1b11b29cb5121045a3e9e976176484af35c236618a5a56484c758c22e30c9d16a18e8a85a84eaea404c192a14d4acc50c352c4ccdb10d0bb53d2f49c696a41cc6582e9ae26a2f24a91530c2d47905a9d649c7518a0731561164e9961b622c4e97613a314af04e976758aa8ba93a20214c3b8939c64a836d633141cc1ac9d2d48a9863492215a1325788b07515622cae91749c18e3a8911361a43e83495e5d81d42bc9931cb304aa9e21c1a49114e2644d98a0eb45c458a70eb1f42ac9b32c0ba578b304914d0ab484174629b6349761761cc658728b21e4751326b851c2f22ea5e5442552b5549993d02d09d5344acaf0491744c98a122b2810e958c71661335ad211222ea2a61ada26a2348a84548d32c6384545d30c32c4b88b15f25e3ccc19760cb18cb508b1d6638bc85598a4545a9861d62454d1a411631cc531a40831cab08d8ba20459c7730c30c55a9616a2ad2f0c70c32ec8d18318a2d41ae85abe21638c8084598aa69b624814e184d715e2c85d98a1261ccb509331c7509f07524c1d6498e331c534c30c30c32d45d0b50b5454811e531))
(k 9 18 0x9a8cd1660f34d44f4e30da4844d54d30c0a315e5b83988f2d5311223d4750a69353d4988cd31c244758af1ae3d4254b713130c6687216a13e538db1ae2bc35cb708b0b521c3a98e1ea0733cca692a23e5a986348398c30759034041d50b18663849a3619a32ca70cd38ca50a313532c28c1ea8d94e4044e8e330c3d4c705d33430c30c9890d2a2808668c329c31d0b0c318e7194a23623e6389a93132c7508aa5612b31c5d8af28e14e0af51ca796e11b51cbb0c71ae2d665a6e9085b8c715e9faaa15d51c9529633485a562363353f13745c1569586196e2ec6688ba6e8f8668e330643431471a969384ac7592729e4ea42a68b8853cbb0aaa56618c7484628cd4bc5e422c2ed7735c4acc715e23e38d270730cb49c9d053856af23099a0c22ba45c61af63421864e9791cc5e49f3d4615154d42bc22c38d2f3065d836c559762bc7d03cd0d2bc5d9860c630c0e6618cb2acc74c4695a429c49847ceb24e6382943d5010f538d3d14e6185a98a0758f51463351f1c60cd47c85a4ec893706198a42d6d5a43147aaaa1ea5a5150b78c74f44f4c30c75a46685a8cd3143d4a68c52d212466aca0eaaa8b890d1844f5156a415e4aca711524c294eb09794a6b8c50af2da314758206b194f4ac8a90b1034bc9b99ab4aa226e29e2867a8cd0618c74fd1f0b314336c8186b9ca99842d372861c6a38e52661868f8cc9851ca62a4ea68b8a5e03354d4fd1f0c748c1c6a6a4e4bd5d08188f98e294294b51462bd6312319aa78334db2066b86b820cdb30cf54f414a6188192f12f36ccd11f3ad515e499)))))
(br 76
(br 102
(br 113
(k 8 17 0x13e0ed712bc558a709f12712e6284b94a13e5785f89493e3aa1a17e09f2fd2b5741165584595e29c3150d524156868da04bca5434c321e28c4f8a708b1465f8ee1864ac811270af29229c50cad11f2ac85a5625e5189593e4a851c2b5634bc2bd1b1514cc15e2fc4fa9e958504af1492b5270af22aac85585593e62a061032365692725e43c5248b0f25687d1592541ea5688f4e44550f10a27c286a48ea0ea8695e23651893956314db04791f21a0e62c92b2943a85297e2144e4a302b8b21d4af11b45422cc503aa463149591527cc7)
(k 9 15 0x9c9294ac4782fc954f49b91f040cbf2364d8a31562b46384dc7d18d4ac638bf0b21b64795ea482d54908f4a43e8592042868684f87996e35c22cbf4dc4fd3d0bf47c504948ab2a22d52b12b20656825263a3e17e95895a8212a2fd371232560fa2fd2928286894a7a3aa1622e22c4fc75a1a12b2549fa3617e20cc711b08da3e31d2b0fa8a863831c8f47c86a460ab0ee8b8959b611f54c8f0b715e2fc5a85fa2e36d1b14f1ae81a660b74ac43cc710d46c18eaca46858568b512b3d40d69591f22c1361f4af0b52b5170b531c2fc428b51068686d8c74552924c2540ab4fceb26e4f861a9226e4f51b05587327c8d8a492a4dd2b07aa660af35cf518b2c695a9250d1b08f4f448c8d8a34dc25c23caf2369484b9566d84f51b2fa28e35c55857ac65653740c0a34a457aca079594578bca364288f9372465642fd2911447c81a9212b5449527227252a1a5384acab12b36c4a8a8826d370a55444310a16a35c5585594e39a060869389ca1e1560732e620d6310cc70c32164b847ca50a523c9b8c72520db17e9b90b25248c3cd1f1290452053d0bf14927d2b2d426e868859b63cc8f885a565b827d1f12b17e858db22e30c1dc9593d3cc51c95a06559164dc8692b322939812a22922a2558bf14a292a6ada1ae4ad4101cd495b53d0559270ab4ad496a44f4a4a522565449494127a525190978db04f0a743d2b1cc0e647a061792923098e0be22e1848f22d6346cc5))
(br 98
(k 9 16 0xe621e4582d9030671ca458778e610a558a71a41941949796a4884bd1b08743c459032740ce13d0f09d40c7d06725e4e44283ccb520648c8b08f94952c2742752f40c910598bf40d3311f25c4bc25e81ace56ca18ef11672ab22361564589709793a87ada2b212a36c9b25e27222c11643842986ac87d2cc19c5b93a29221c8697e05922c13a3383a8db4349d10e36c97afa11e7184ea1e13a4596648836c9110e4b826c4f87d2147789d1165584285f96611625c8713a10a36cac92f2dcc71370615244588714930c0d6bc92f08b2fc0caa48811166189593713a434db244535290914e430c1b63cc8b0f319c2fa869869c82b88f08b27440c6da1a16640897245592d52704589526e4ccb51561568d836c9c92b2062548b17910d332a089e9796044348db524a421c729a91561b686a7212a1cd492d46909baca3e845ada25e2d49702788d832a1a204db0959864381d48b0ca5f96a206539226b89793317e23225a2044644b4bf4349d08693aa693949c1ac6392e35ca5)
(br 97
(br 78
(k 9 18 0x29c49c429150e69789793324e43cb30af21e7789f91609125619cef08f22c12f3bc958ce5245396616547c9588f047a1e33895a4e22ce552c4ac9393d40c3bc23d1f05f4ac2b42bd2b08b3d48f93d2ccb505a9751294555b2564fca58974f4b315940c20cc70ad10621e4ac489662b2818115153bc2ccf55242ca3284b9ea2446d0568979eaa18a4a3221e20c50c8f075a324a4a7564564a49de06b29c41a5614912ea5a3e0b31954d39427a1ea8c92b122524b30ad29c4f4832047912b0590593bc5650329c49c959c61eaa18818ef1ca478399231168f840c8f2561167796a1ca418539231023e90e08f88b1954b27e2bc819190a74ad0d0670e64b494933039ace45ca195e0b325c8a8a70d69589589e92b29c59a7e11622a959de22a38d2708f08f2dc3bcad16a29c6909e9660d69588f13322a4ace343c4f50307a90d29c958a991527a24e9490d2cc27a7a895a2a55429c8524e718ef4bcdb11f0ef11f10a72877a1e21e8190d29ca3093a563bc49c2d48b1273bc3bc2c88b52c3bc8ba2aa488a83e8a51162c95516a214b30554591e6a991b40c10a45c8b08b4ac256a59de29646c959b61664ac8b8ef454202a99192364aca4a06b88528528fa1275548512710a45903434bf)
(k 8 16 0x12224c29694824e4891e808793943948d94e1262860f64991e0f21948192b29c2fc4ac8194e8d95e0f2254c7048c9531c488578359ea2448fa2a7182bd1b06143446c24d1911b4ac2bd3d0ab1ad330eb10d28c9c83098e1ca538758a31ac43c51a7a8f8488951161cc8b847a064ac22c8789e92b23e4e46131c1163095625e1849c92d24e5650d4044f45784f45792a3989c8c71e42543c8c20b30d63bc592ba2048512e0c28689138ca501d9d6254394a18d60d639423ca51396043ac458458e67a872ab2a98598d706b23c22d1f2ac0793944ac653d41e4614a4638358388652950d08b0c721e9491f19436c8790225410e948be598598ee3bc404bf1012524d81e439a522521668f92b1944a903094a9215a7a902358166338ef2063289491f3944a8a491f2b440c728c712a8091e2b220223c4aac64a50d24cb5))
(br 95
(k 9 18 0x2ca1152bd4f08515b454a09653d481832a121ea21ca79031152565782445d5151d427c45a8e0911d48b9095542448b15e27c6b2361f4a383290e425650e32165944f859a0251cf549d490a5895a2a22d4f03ea9655c9f89f82ca7a458458db46c29697a927a9035c40823a8a7851a3657a1a166093a8e7791b21a21a808d728c0e34052740c28c718950ef40c38c8692b2ccaf12713a2e61594346b2ba5982748695d49d030e31467792201ec754048589d49c4e50931ca50638359592825450d147255011232660d646d2d42c47c0d693a92127524db09790a4544a5494ac4ac27d4951c5245251f1474acc70b290a25aac895aaa5444a436c95a5a3087aa922924cc979474557113f28252427cb994f4cc979432568182ca20d2b2aa6da360bcaca5046b23629625a4292751cca8968428ea0d293893a06aa8a8880a5a504a54349d3ac122a48b288b1651d416447915166a7848aaa1665283c92a57857a120ca6b81ac478f229611608b524db166555270754549d1272ac1b61649d46cf508f1012bc266358830c62cc54c9f2064e88f9160612443a85993a559d614a21c14a809d622a0ea5793a0c28498e5681948d92216623c50c13e6da6615e598d624e458f308b28c4f5030914349d031d1f1474b49989d25275811e194915244e92914a4ad27147564524f512712736c49cb311f2867589989b9666b92b01d445a6e93a062065640a615c752442cca54346b0db18e252275274250b0eb0519331ac2924e835a1a254ae9d62bd591ae1274dc4e84f82b82d2cc45a1a488868869372cc6394a06513a4f8b33d50111b0b30d65788f0b329436c8188b122ac83a98e4342b50924cb5)
(k 8 14 0x10f25e4ac8d93314610b22c519d62bc4bc1169e89f0f32550b23e5a8a71260a538c9491508f1b64e83a8e316630a824e4aca0213922c3c9c647ca5010c8d94a7190e1b628c4188f9664e895856a2a1664e90109d51caf49c2464e88785553d26e3a84793a27a56a1609e92a5693908fa7a4e4a525271a120b32742747515a13a13a2183a8952b42554705993a2b82b48f8d2308b98ad14323c4d89529447c4ac4f15e20c479268084e84649d23d2909ca3e1662bd2b45423e5981d44e91b23c9491f50d0b3acc7)))))
(br 72
(br 132
(k 7 15 0x1c63d96a4f8690ba234bf04388d2fca708f97e2d4ab0752bc25e4e87197e598718a18ea204988bf149174950e511a56849836c1d4ab12a5a9766b82ec951ca2ca4e94a22e36c2ac9313e29e16a5f8ad47c15647c4e51729c5349d29413a6d8ab0ab2cc5f84095a1562cca542c45cbb1c6658a182fc9d09d46c544ab47c1b62bc778ad2caa191f38c2b5310b31ca1de4e917294c3)
(br 140
(k 8 18 0x55861822cbf12a558651968085990247c3d443c7588b1464094e09530c5d457afa5348696530c4087513e2cd270e60e5594348399411ea2829392d061594752fc31a3a97d0bf0eab285f9668193a12a1652fca68c3274ac97610d0c265865a2e266164504950bb4341cc5d90d45c1cc8694e0b249c59461274bf0ac9965d4579160b31ca2044593a12a8085d84093a8d84a8ef38c11e2bc9d434c32944c429c9305111b29cc30bf08f49c3289d27c1d49709390230c38c598a736c3a89397e12e29c4ea5e5d84bc5fa1a2744bc458ce23ca502544788b0d66187b25e34838c8f06d2748d90e27c2fc53c871d445c5388b08b0a24794a5798a04f9767a87181d5171b67a9030da5588fa1a1ea3284f985236428a085d8721440e638cbf11b2ec752544344355110d1d4a511703294e2fc7518614e0ea3492614e1d48710d144a688b895117434a5314cd)
(br 156
(k 8 18 0xab21a5a82fce30e615a5597626a2d42ec23ca71d417e459c627e8a99a11e38c5a95e26e38c1dd0d1165285d95916d2fa11e5399a5342ec9b17129421c5f95e6282e84f99a49d2b19a47c5f9311ea55836c7786d2ac3b85a0ab4d436ccd1462bc5702ed4933457a6e2a21d41f45f83a94e19c5996a2bc80a1a20230c334a723c2ac9a86926e0be468cd2b425636ccd38c53449c478cd1d4c50e432c4dcbb11e0874dcad0a74342b421c4f9762bce30af0a7334c513305fa6e30c2ed0d40420c579c60ae4343287331445c538e323ca516419627c4996a28c1d4b3011e4349f1d44996a26e5397e2a66184795a0512b4e304342d4b3266808a72fc7182cc7532c54cc329479)
(br 164
(k 9 18 0x618ca14632c568b310e19626a4397e4e84e9761ec4f81766589598611630c8b97e4e821cbf14e13a6584e9867191a26a4542ccf52b240827c28cbb2745f92a1861152fc8d010d152047a9766682cd270bb27c144c311b1c6578cd31438c328f517e2e8338718266a7a6a234bf14f35cad039861274458a70ad3ac564bb32c2bc15a4a84a8d623c47c4ac6b5d422c650731962549aa2a4e8569ca6188b8bf1167a855a4e3585f84a8bf42d31127262868858bf35c32d4705fa4e27432ceb0bf35c55a3e11617e26c9d30c0bf46c3905527429c4d0ea5d86583a9b621e61a2a5a85a827cd726230d7d17d17d30c4a95e0af21c12a5a986a6846c718f62fc978532ec0b527c538af5d44a8399763a98a081916538bb0f538c2564598a0c54353f07195326e21a2a26a2d4454bb08f9862d4a717e14e62871a1a08f1d423c8694e2ecab46ccd1a41ca454c30fa09a93a6182044e9965388d0c338cad09d0b293a618752bc26a2886191a21a6585d0ea5980d221cc32745380e68784f32c9311b1862e8d710b10e07321a19c7508f1949f09393e4e84e98611632c93040c9f23c40c499151cc2b8a707346c5d2fc21c3d49318611e3a8619ae454812d424c3a84397e25c29c9b08aa6e4344088f27c29ce308b88f29c719860bf38cad33479)
(k 9 16 0x1b627c29c2cca50a622c39457d0d1b621c4796a6584987514e2ccd715e4cd1f23640c4cd2707322c7a8cd11b0eb4b426696a9e26a938e3039a6a4583999ab2893a2a13ab685388f9d635c23e539ea26e14e71a9e19a8686691608d8ea8688d84e8798e68fa6a174b554453c9a8f524e16a52aba0ba1d406704f1943d8ea1749f07524cb50cd2344045394a9897e10123e4e85451f54c24d3111f46c13a779c613aa698613a13a9388089d30c718a726221a404a509d2bc0ba5a84055122e4c4a52fc24c538a517e66821cc508697618a4e9022ca22cbf0cb24e4684e8af11e17e4684e88a91a434e308d0e44093130c2e85f87994129a6189987290d30c65861a2e8085788b14d30c5398a528868a708b102629150bb4c4cd1641165f8af22a0e31364e8bf15e29c8a98603d8d61646591f2748a9760a71764cca191f5e42742551f17638915065a2a9896a1261762fc9f10e45c1c626cdb04596a4f8438e32fc57a4e08f4c4a709d1361c6578a730c2bc45cbb1172fc5394a62845862a9a434cd1a559)))))
(k 0 0 0x0)))))))

set_option maxHeartbeats 0 in
theorem closed6 : ClosedState 0 238 (0x200000000000000000000000010042004000000000000000000000000001, 0x4b0098490000000000000000000000000) :=
(br 119
(br 108
(br 137
(k 8 13 0x2549aaaaaa976469412dc38c8d92610e528b912e3e8a088d95e25d6b06b92717625c7d156ae88d90e2ac5b89b1272cc1cc9711b35cc10b71660d71eca33141564b4c12824d4af2642bc529ae17257b122cc6283e8c596129ec496e15d2e47b0b92c42ae198ab2ec2ec304b71661826b8958e33154122c2e42acc516e272458b302e8732ac9c8558b65d85ba9614b1cc9745c10e558265351461f44f4852dc2dc9b0e52c42545b8930fa26c2d97625cd1)
(k 9 18 0x14a26408b315235649c8bb09514a304bc94316614a57cbb4f43143151b28c4a48d96229606545c8b11747c4f4a718518529c6151711447ca1aba08b1642346294e116294b307b294b313e22e1648d96e22a578f235a22a555591f41f4a19552c42969590308129c52d1b28d4f13d2b25d49a9a25c82048729e27c1ec4dc9f28c28c46c4f50f4b49c91f0834acaf13752c08fab25c94a344b15b45d423eacaaa10253cc526a07348c5d91f26a4e4af0b926c29e9193725a4d453cbb2944dc9c93552d630af1592ec2bc4f4bb16e45829e2cca54f4a58b10a521c3149129c2bc2dc57a9e4c85daba34448c8f83e8aa94ea58d108d9570b353d8526a2be5d55d0afaaa68a7a30a0be23c3e94a344b12e446d414ec5d4ac85ca9616614a25c234c12dc698bb5744dc950578bb2944f42e4792dc15f4f4579723048d1560d647c9f09b93e5185d88d2548b0950b91592949f0d35dc2dc27cb91561ed4b14b2342941765295d5dc0af1e4b923426cb71569e8a329c15c2dc47aba294ba84a85c94a458ae8529725385b8a717614e579ca5882ac8d9762dc5781f49b13e2bcc10af315410750fa2745588511b2ec6080f29a91a5c84f92a68a620973045c8518a79662944f84b972a586895615657847ca307d0a09c64a4871025984c95e2ac5c8a509f05193e4384a94a15e55843902628d156418a2bc2bca5564bb038caf0a795e5d95509b2622ba489664a85d9a21662ec53825caa976689ca2ba2544a48d8ab2ec2ec814545289893929a564579850af554b92c52706293229434c5294f1662acb915a2bc60829c26a9b8ad14e398ab46c5796e15d2a68f89b827d5d11a95862a82ba8a784c9754dd1b15323628ea094f14113922d374f42ad2728c22c6081411f499304264ab28c23c5595e2b4264b3254d7))
(br 104
(k 9 16 0x60cac8c311915f4c49a85ba728989c9ea186a4844c5f91a24c5897225c5f9721ecbf2649d91a538ad0a7172608539561720852e47a9a62ac56926236274a096a2dc40c1a6538c143c458539466184d83c9ea2726183d51b4c456c7a97258845cb92624ec25d130f5164ac889a321eaa48a49865da7a0b929c5845c9862d43d4898c32fc34cab016a9e9722fc4d9a64988796e13a186698a991920428c8f1391ea9b86989d2e4b109d0c31273d49ba7215630d190c327aa488c89311a2f640861a924d84989a9562c4b92ed471391131024f4264469a62ea5885a9565c8588558bb44c9d96e17227c5589d0a723406d2353908d2e4bb055976a985c9627a88790e27a2624e428c87a6ac585c96221e13e524bb0bb1cd5304e8b627a5d89e91711e69850956b79868f88782acb109d26c282608ab11a51a4e2365b8bb0c11cc1564d8b71823e93b051cb728c4d89f15a27428cab0a32c41f424e8c8b625c9a85e49e92a2c5390e65da2613a1822744fa6a1945545d90a2725897203c9622b52709f2740a71cc9393a878bc88b21e6088f85b11f2ac8792727a524bb30ce3)
(br 96
(br 88
(k 8 16 0xaaab257426c5e47d5345554122a2ba9e8aa8a71593948a82e9863323e8acaba9890d05389396a1f5792b20ac9234857915503aaf2574f54f4e326e28e14f5a43e83e95508b3955938c1f53722a9889ba1a3c8bca46a893723e56448d131594ec52c4b9ea282ae8a8aaa4546444dc7a92a1ea255790da9e8c88254e35e48a91f49c9909b94349c53c9d95e0af22cae9154c44348a98607d2bcc54a40752ad5d12715d38c204b55d42298514726214126e40aa228e4dd1f0a708108a3e85398512e2e9c6274f50991b422e5643e9024a85793143519)
(br 98
(k 7 14 0x6917249c6b9461ae698b307d1725b828cd7504898a097e4c82e4a591324e4c85f846cb750434ca71a48711307717693813251a3649c9488b35cdb08714144cab0ab06b8ee2fc5b95927621c52d130a349c990690bf1ae4c8ab15e2b25b81dc9915621ca69720d7265291f55309495e132488ba9ae44c988ac808aa4932519132e49f)
(k 9 16 0x3d41f44a95d26a5043d54946c3d4811490f51a4ab26229e2a67a93156426439821c972e41cd132622ae6184c8c349c5e40e64c9ea1326193104c8b752d17146296618bf1cc1cc9716a5ca7a05952c30d0351c1a44ac9902c932484b913d26a4acc31550a3565270c34c51512712e0ea9ea324e85c84c84c93a2ba8ba2a22c22a439860989274d44593a358e54a49e93b2ae57c7321e484ac845a962be236a794b0af4ec4e8f60d21168d88f91525605746c348b94f42bd2909749c995dc1353d45e53d2c617e988d249cab026d0f1a649d150d324e9493e13a0674549f0a593e5c869a5211f22e698831172ac4d5291cc47d0d11f0734549e8ba6194e12e1152447b11a15e26244d3507d45422c4b9ea0fa24456a825588f91729e5044a85ca2a1169493e09527c5f93d0b91eca704aa3229c2b21a4f511944c7d0a74a4b705d12728c2c68f89aa7645c9387295623e7aa4243c102728ab07d3d42e53544c1cc8c92a6197611a11a5b89a84591a5585b88a0972ac5b8ea2320ab3944a8555591648a8fa5244685b8d2a0855c9b8af1765588d05d8972ac44c8d22d6b02dd772a61ec7d09392936c8713516ea0852d292354f0a78d22ec1ecab29c49c454b90ab13b25c53cbf13b2bc5389a96ecd893ab22aa2968a8a7ab23484389b13b2bc0e6578a353c2864f5152e428c2468a9722bc48d4f5640ae52497057454f55dc25c10e5189392e21e7a8938972ae89af212e2f693aba16ea78a789d92e57aa616624e25ca5af21362bd510a315e46d150b311328c2ad271152bc755049907724e15622c938622f620caf14b14b0af455271132ec5d03590e24e2eca594e87889a1a15e20c7330ce3)))
(br 92
(k 9 18 0x44c46cac851a262c42144893513a4993222a9884987b07b10e4995e27c4a48a93a2947d0af09313a4c90a1154d49107716e1764f84c8f651a9e4f4ac9395bc2bc2dd1b176ab8a8abe146a5895a0650ca383d8a513914f4d48d1621764fa1e07b2bc878afa3628d2329c256ab94b13d46c4d89a90f26e4e4bb1572524848a8aca7257a2e1321322ec692a61154d49f2d415e1992757721c0a51f44593e29c4e49492b07b49c9928c2cc5d8b70a7a1e578ab1469e89399b22e8985d821ca51f41f4af0a30e6214b715623627a4e93217627c27caf2d55315706d4ac24e1b43b91628e24c3b87b07d21ca353c5380f48b0f62ad1721a0fa4c816c6d244409626285d89d96209323e15c43aee1769b89d83bad6a391613b27a4689d8d228e4eca5090887234ab1552c62769c962538558349265a8234a70a72fc49849a7628c5893245c2ec2d49d1151162d4931772a628e2ac7b14a8b822c9326e47c3d845c949262b953199274990a5034a4645c8faee4eca715f14e14e2643ea2a14aba8be8918aaaa85391710262962ac9a616e2942944f49928c25c264d315627ca70a308f843a5645d3d34c9306994e27c528a309f2d4cda420ab146628498b625d1335c2ac09f16a3391949c0b6a3a062fc9d04fd032747311527a27acc89ea6a38c4d49897e09d21cc50398d626ca71628781b44c8bf1352348693a2c4911471474ac898949750d65549aa4e29613a9390f454272b990f2561ac93a3e21e2fca711f28e22a9c89ca1e434b128c44c4f8478a72ac2d853a1e0b143c2c52715c274b1a2e23e49c26a8f91324e558ee05b26a28d2709f61c8b8ce5d85dc50d870a758c50c9e93b23c9f8538ae8f86710e2566b84f4d70f523e2569d94b29d6f1550bf10e29d2b51c4ac5893b14e8188c91f1474c50f159286554b191f0aca529093d2564d51734cc3)
(br 88
(k 9 16 0x13d564555391412ba4f51913754449d1512122e4552909109b2ec4e872853a1a21a40c5d871a724a44a48da2aa795e09729c4c486a9e5288d87189d26e3c84b89d2645751913d4a4464949412ecf513d15e2624b8a09c621aa389e85aa724648b9768997e12211b44cb514a4a41169e84f51324e4acab089893a9e50495a727191b09ca6286853939156505690538a111e3a87106d1f48ba525789389128c2d45187d11324499314102948948f20fa8c92727440caf09d26443c57a5225224e2b8b722e458a312725250cbb15d332252b4850d2756428693af20fa50c3c8a31794a5210c42b6578bb2ba51d195ec0ab2bc49c729c6ac849ce52642bc791460e32bc3b97612a8c8ba12a7187195eaa8c504a82aa2a579561e41212bd5522c16c4ac4c95e2ec4ac988bb2ac3c9ca18a9488a9221ca51a7224e4f443d1913a1062f24ea421764a88b07d0871a44c893a325583889ea324096a2de45c518b991947c47d3f09ca7e81a1a618a192109c8ee8f92b0c318a21a5389491b232438971291292bd470b54dd3b1471293945053712e1564a4a70a3936aa89482e9864e5154c4d3)
(k 9 21 0x29411a4ea6244c5984e89a92a14e5298614e4546191f2d429429493986127204528be986628618ba22a2625f83887194a618459170bf22e5289894e394c51a40a66293d2864348f96a0b52fc38ca50a504e94a5384e9c6618f2ac85a89a9312fc166a78b536c5589f1ae1766183489f10e20429c75315490c5062a3e16a8a93e1ec38c930d31ae5585a986235391270bb14e38ca087193e5f8d70bb23e1473d4bf34c2744f471861294274bb0bb2d4c34642fc4885381eca71865794a25c38ca30bf2dc4f428c57895a2a2a652a9e27c4555908d8b24dc9a89f3d444d0d13d3d451a52454819192b213e8f8464a522a5d52712b24eaa8879292562ac730310e65d4aaa5a14b2264f87312b22649ca39469a88191f434c32740229354f4939861868a93a24cb5053853a7a4ac948b7853a529d84a49d454c312323609d29cc315617e25cad09d26e5a9ea69827a698b729cd709d05a8a521d270e60a549c7d1271b634c5192224e1cc21c3d85b93e5185b9168983282dc692d45383294a0d226e49ca32ac4882ac53a7a699ae12b52c8b91f14b4fc3990f04e9c64ac488959469388f8a324e5a893a061294f4aa95b2920ab4f51f13b4acd330cc526424c2522a21a41ed2922c49ca70af45cbb36c36cb513215e35c5293913210e3484fa261322d5533140812d423e51cbb29c4c9ea276578539ae31436d3134c4a423e0f552d2b29cd312b2d43149591f28c49c272524ab28624eb992d11715e69a425d84e44e45b1392acbb16a17651a260b62265582d8899565d841a5624215657a4e23e50c9592722c4894b21e7180731ea8f92b26249c898d2b4848452d2b1cc5190d4a49d30ca1))))))
(br 107
(br 108
(k 9 17 0x8f0c32548f88b14f15e2a68f966053d3327c9b9a54ac304294b91868188185ca365984b4988504ab4ac20d0331422c1ccab11f28c4c49730c46c9b9662da4dcc12557504c845a368f94126e2be99816d1f5bc3045c8b715630d3f04c8775ac9995e0951868f84a95e4fca7a6a2763222e422d5f0b74fd2b29e40826e4ad3f2be27eb18a9a9e4589f92e2bc1751b2cc1169f98122a4b42e245a72574bd8558af0e62dd6f0568b95b41dcaf4cc5b417d5f08b4fc3b8af34d1709b9160c34c53f0b913f30c8b9370a52b48f11b12654c9b85291aa785685f11b23c9940d3d08b0c116e2f84595e12a27e61a6a15628c5b8b920455c8d8a9a4e0b91564dc8b23654c32c974fc294af2cc2722e4af1272ac2bc6585593919645a7e4dc4e47345d130990b49730ad25d1f24e5853f2862664d5311354dc1161564f4994d453c4589a9325692a14a569162e4468af10215e5b89f8ae9165585588b50422c7d047cad22c5b83895e204990ab91f10b5749b94f22c26eba8af4cc4d440a822649f4ac5744a84b8af50423e5dca0a7e4ac4fd6311f46c5791659827c27ca31724585ca661f413e4192611527cb31371464ca060b915a4f89308b2365b84f95e1162bcb309911627a9f8b1a6625622d1b24e55849c4a95e15e9996320622c5b45ccd)
(br 98
(k 9 19 0xd3066aea19a9889897e998c29160559164dccd0b6938bc8c32828988f8a092a0a505b2d22649510e8f8a794727e0ab2644892a27aea09fa924e49513f13d3d08b0b29162d4a09565789f89fa722e44ca2609946c24cf11825f86688f94f13c30466839a362929e92a09950513204244578a89692821161f4b98935249892926e5a49c8e62bc45b3e6684dc458ab0b6669271ac05b2444caea53c1271acb792967d3728c4fcab90e1372de9f8558b28d693a261a6252518991825f93e9584f89911f27e2fc2e49c8a79025a8c10a12bd3d1191494f445aea0ce2ea4e48b1392bc95049c8b1374fc4a8284952bcb8a725041a64c8b919127c8d8af156a4827a459915244f57115e14236a52668578465412aa9382c97109f2bc2e46d13d2553944d1711906909f464529392fc0eeba8951164c85f869175264c10368a25c85a902146c889b9330a79324a86097e2058311b11f2361369ba924ec524b4a821515a52b2622ee2e46155307b2442657d2829c829e5cafa2945f499173595293340c11322e48dae6458af0930b92bd2b12b28c264bf44d0d0b504f97213e4c9460a127caf14f05b2542653727ec18608608a3264254910914c4bf15101ac9f4dc27c8112b24cc8a921729899a2ca132a985247510a9b85391e18223c7b1e22321164c92214a2bca10992044fcc309908f30cb91650812e4934f503046c671a4398a306b16e2ac5391608f28c349421191321948684f8e61024188197e46cb52440b51cc4594213e4fc8188b09ba3622cb7264264a3139244cd10d1334a429e86a061029385ba362365185b8359160d64f806b2649f1cc33a6624e28c27d032664d8818732fd37304db)
(br 128
(k 8 14 0x8698609114640cbf26416640cbf2bc2321e4b314a04921426e21a3197e818308853d49907904fc6b2149922c0ba898995d49109921c264710899492442b82065f9222946b1e45193e5a8db03d4b515e0f52d45196e4c83088f9466192a16a0db12a3a95e07512e6d996156598698a330ca106109f1262942725f89c9661c827ca48f25a922124116598af16e2c824486895116558b715e34830ad216a9499a03c96a2344aaa62061cc3493216e2cc524b50692923d4994dc27c4c8db4a4166948b71292666d82fc9997e399191eaa993e09493e28c5aaba4d4650b514225c2666d8952324f84f85b9b6254bf11716a59a6e2065244a84c96615d2924c88b22e4ccdb46c750819462064f89b8954f42069ea365382e64f89a9320ee4a89f936135264bf1ac5aa1a2523344a55d2064544349724cc1)
(br 83
(k 8 12 0x9ba062cc186578a32cca116a26e30c5244c92a6091907b1865caea1561035d5371a6438758d32364cd1f15e95895a362d42e4eb146236b1a3e256579660d313c3acaf26e1a6b787a9374cc26e478af46d1708f0eb11e5c842d4f26453c4c95e30d034f45193e6988b1661465b8af2845682dca10d327cb5034a3e204858458a52164788f9862bc40c4ac8f9162a29b93e5c81ea4b97347c2bc9326e21aaf88f88fa1a2524cd371ea4f98290853cb50a12dc284af11a15e4a84895a264db)
(k 9 20 0x15a252509490b51e40af0693c4db52436c27c814a4c104f4b517e30549244334528ab0b530c23e5f82fd1f13e27a4a9132d45a45a53513526e9499a11e6993213115f4ac9b86696a4f82d52147c22c7595109b93eaba2623e9e84853d23c40ca397e5c8af8bf0992cc256908b7a6e1d6898bf27c1354dc9f136234ad0128bf2643e84f91a4b84c88fa7a4a9820bf1663c85a8244eb2fc4b8819a626a21a4f95d25217eb48b4a5640ccd0818eb2fcb326432c5b94211f0be4c85997e1424b89089b932132205690bf5244c52927cc11d50b04b8991162bca3869abe14a45409f15645a52116578bf5ad3f12953d2b04b8a31dc598812562542e44ecab93f25c235290b29725585c8b325627a0e64ba7e14625d0d0a30b9334ab5ac1723487b15619a2550d26415a2ac62cb95744ad3d34c8b10d16630822ccd1462fd4f08b0af0af53ccd2262fc9089514f27c2ca25d5757c6984f97e13eaa9192e411a294b92327888ca522ca0851a4b90b9146469192ad5d069aee5944a9323ea3e10281941090857d5d3049ca3e1212868f9a6033a3e6994329e45894ac627a2c6558bf0ab4a44f432d1f34d3f2060b94a4b293d122264af08b09faca578789a627e2bd29282a384889585797e08a9e97219a13e6994217234cc10c11a694a2a8b82cc5b9d627a09957ccd24219aa797229e818bf08b09f40c55c8f92e6083e89912b22cd342c2946684f8ad0bf2949114212a272232568a513e4884a9426583c96e2bc0d27887908bafa465293042ac4b8a514615e2be45cbf40c5dc668a320443481a160f22fc1f4298bea2a668a51464f97212e0c11d4504cd27a4a4690691827a85794115c1772fd0306692e34c434a327a3b8568c136d6510342c994cc93)))))
(br 135
(br 152
(k 9 19 0x948b94d44a862a922169f85fa0625272859a2a1ca9686c8b95542c4334b317620638cb90b11725faba15e47c718cb0cb0cb2dc0f66592e2e55d0af29618a5187296216e9e82ecaf1366d847ca38bb2dc858db1dc32c2c4c50db2dc40c7294a16240d0b0f647a9e4586d832c6da6e0bf2b26d93a46c9510310315e4a8b70db4fc6d06592e0cb25d031152dc5c9020204e35dc469b62944aae227eae8454db52415a5f8a30ac9b25b8c5182252364af0bf2c4e54cc5f53f14a455590cb52caf89ba9a5c4565491162962fce51771335ac25c9b9c66d9350948d919642c45485a862ec7d1162528f8cc8e52c671aba24e4542e4bb17922a2e4d909f9725c46649393f1152dc72ac2998aa8aca669b86291617e8f89a84dd7922c999c60bf4fca68a51b62ba728a587d19a9aa52a793e1820f53049f11a17e17e296364b927c24ca30b74f432c4682793e59a6a2c42841591e4cb36427cc118a13a304bf09f2c4e50b317652c4dcbf1260bb27cb904f972468af0e50d32e4b110b27a17e4dd8f0cb51c5649d13327ca540ca709d09d09d1b24fc60a960e34d4cd11f5649f0668e32b24f95d2042dc47c7193e458718c117222c62a9211e25c47c4552930642d3f1432923387184a93a3644f4af17e9a819d4b29cb312914723e488574a692227cac9c616e13e2dc4d8a714b13a5288f1e44a9b214729a4a57b2c4e50a70a709eae65649d316658ab97e2e50330c14e5c85c95927a4e4c31593643a82e50b27c5a4ae96236ca485c87191f27c4e84dc5c93e274d909f1864b86187191b172a587329c2e44e9492fd3515918613a2326192a12a6c86ca6a2ba4d4b965436458427c9d23e6182cc4f8ad30c2755938c4dc71962728be85f82fd5b2c4574a71e4a49393d4d1)
(br 122
(k 9 17 0x3c94219a2365f8c326438d390911351592fcb911f26a4e8ab9c626a9b86689ab222aa4dd5954c9f09f8b91964f91920442c14e32c950a74f53522c09f5e4a188f2545ca9227a2e20af46d4d2b29e94f16e16e9d853c992ba3baa68f94923223e9c88a91f48c182a9a4e23e27aab8b711f1c693a6a14b4d49e8cb186539661162ec2e44c853a6e9e84f89a1323086b0a11323a85c89913d4d49305ca7a3125a5352742e49391913d4dcb105f8cb4f416e408952c412a9b9762cd5b04d9722ec5654324e5251505bd59292658c1047a7a316a497e23250caf14312a2fcc31431432ec2fc9b0b132c9f4cd1709114b4643042444e97e3c8a592a0bf244a3102296508618aaa960ea30d491a64c860860a66ac8618791322fcb13942642649704b9325f834c47cbf1664c84cd1730ca705255923e5393e08d29c4f8ea09b9352dc4785f94e4c8265535642649f09d14e5c829c9917e21c4fa928582e49f09f234a489c96e5d82749191b56cc49792c4d1)
(br 140
(k 8 15 0xb10932e4a682c4af1711729e98a22e2065faca0ea2ca499b61b672827c22cd957445c4f8a9a06578e529403496a4989f1625c9650a73940814dc9996545c3162ed3340c7294aac85cd472862dca18b114eac84b9c65fd331330e3166b1a7a05396632d170993952915d1531653453d47c4cc5f8729c62cc2cd290b347d6d272618264b30b32a65c829ea99665285390330c2a281859a965249f0b93442bc50cc339453cdb4ec5a4ae87187d1729c823c818b32c44b8a760c11611e96b064a830c8196245d4d29214a45cae88bb2a524206304b161432c50d5d292b28658e30a7091274c339423c26d53058aca61830d331327182c49b2a69b8b9345590d105b8a7564e5062986a4838ce55745994d52c2a65b8bb15e2c425c688c50972c4e336d27)
(br 143
(k 8 15 0x2bc29cc34f4196578579761c66185a92e6684c97e0a995eac8b917e30c3053517913f5949c814d354a4b68719295344fd5d2a6bc9864e5691354a432c34cbb18aa48ab83ba7e1954d2da27e30eab96d1a6aeb5a2522caa494d22aac99a4f85c8c313b13d53c5c9274d48b09499a56453c2dd5d4f4ab92712750c9b82ee3b8932bc5290e1825b85799aa785cac60cd57453c5bab29d84f55927661a7e0c10b53349f0e330c53cbf11a22a4c8618b91329e82fcc3315490af17228c6186195d09f53c5b99a0fa28c61a4e2fd352cc1c6a48a488512a654ae9862aa5c82e428cc360d350c329212a186aa8752ca2d5591492b2b194f4f42b2b285a8954f4a98468870b726427c9517e24e4ba6a26a59549334d10c313b15e2ba939622fce5)
(k 9 16 0x14930c2924e4871ca59872aba292594d149c4f868a4629e1ca938d14b414ea7a6a02d5290a6a2e2cca52aa5cab20b113e2ec4d4a32b22525f95514b17e36458a2e5ca9e36c5642c4b719605d96a59aa60e317660c5caa66882666590b564534b340c2cc3049f196a480c15257929e598b71963454b059a1636428ce31962ed3504c9c631409f4a4c50c54cc4b89d1c64d84cc4e93e2ca5d8e3244db49c5a438c2fcc55249f82c6b28b6a66a4a2e1b22cc5a50b12738d3509f2922922cd1756445c51cb69a69c827ed68d2a921829a93e0d35b45954945c1e4314c11622049a9b69499a9b85d82e29c95b54c6051b45c2553f0a52a6234364992cc2644988d9762c42ec2b9c66d851d5340c5e423c62cbf45c40d43129246599551231322c4d105d8c118a8b8479a22dcc511729c68935046a464dd0309311a21cc10932bcb315509d206478aa9a25fa9e0458a753c5a95d2cc162919a2b19720cb65c4395712951c25a2528b97e32c99ab21a256452cb338c34412ab0a2e54c9c93550c344564b31c6bb88b95326650cb19031a2b698626e4d4618cb1370a7a36a48a78cb9869a85daa617230d5d2cc16a5c9a21966da76126071a2a99838c995942dcc50af16e5a9b612e61871843a4616a8d8c325436c2d4b30db53d3513340c48c1664796e55c23d370b121c9a839846a9e3b83992e2165f9a22862b68d8b7049a36314bf1371e4698c11291962cc2e5432bc2bc9f85fa3618a1dcb709105887b46c6d8bb13c398b30b62bc8f53d173353d)))))
(br 139
(br 87
(br 137
(k 8 17 0x9918609554cf13c55511e142558b92c6a38aa88f19a2e451c61942b7890ab617249d4321a5885bd3d1824985649392d26a348b694f4e4284284594f42445988f1e205b254b146451c4853d1625c9762b25bcb19691554d430c4989e94d2c42c4990ab2e53f14714f2ec2ecbf14724c5bcc34e51f13f1324f48c92b26a095106868bf1472ad390ab0955bcb0a4e808505271230ab49c9eab21654652d0c3059186868619e20f148cc38bf51c55a7206922c4f97262822c25a459764784a89d32c30c83023c8f9764a8a088a0ea294591dc9a854d3925a2b6a093d26a2e4b308f0ab4b44e935394d9)
(br 143
(k 8 13 0xb721c4c8af85b90e659591764a832d3f48c55cb793f4f54f1166c97612a658a39062c6afa9e464b1015456aae1969fa9e4ccbf0bf4844ccad963099ab28c9861825bc4789e8ab2c44e50d0b13c42469ea522d61e2ada422425c8116589962e4608c3564eb0bf061a521e48c9622445a4a116e1225d83c8992326085d9727a8c289521a1962ac2ac9f1162c6868ac90d1163b8a4aa6af8b1890ada565870bb1491dc58cb69562da9588b3c448c24cf12cc1e2a190d10d4a44fd49185292434b7a561ea365355a4cd)
(k 9 15 0x2de9c91948c808d9047a7a55422d292924354714923243448cb587a9569ea6617e21aac8ac866a666192127e2b29e86689f2e426c32c2fc5760ca385f9262522e44a49b11e5d84e929172999ea18626c5dc948998975ec9f996196418a749c57d6350c2ee55c364bb20658c6185650149c30ca750cb312906696e30d590bb3ac12a668eb13f43430d1932c4f430d5926a48c90848d3d334b312d242404266ac99a3ac166aca323b8304eb0671612324b98648ca70cd16650c5398758c12a4d8770c32cc50c5999a2aa4f4a712932cf513d1332e450c46d5509d2cc948b93d41729e94318a668a18c9ab28c97ead84789e9b2166668c51960b16244f4cd1662b44f4599b21666d8b61b6538608b105898a1828d96e1625c84f4b33643649e89d09d252589964184553927a27a96896a7e14336c868b34a426494a365f85c4ac9474a42e54d13f4346c894a5a09940426462a1a3654116f14149c94a321550db5bc49a7e4544fd1b0b7a5a3645c859a36c088daea9e85389fa2a24cc088c97651c93a8691a9e2524a4b132c4e47709b2646c8b317e09d5bc4192317e1062fcf11471622ca6d8628d95d4b78cd46d4f04ca924e46c8ab8aba523148a8d9236a793d5dc0775b45999a2fcb90c51b26189e9291192723c4948b92c4172589261195d45c8589864e8609b67582c4c10c34f44a4cb1b62e424c5899a7a88d8588f15d45c86c99a106af85b0b10ba8ee6282f933284ab115236274db49d2b)))
(br 95
(k 9 18 0x14f16216213a2c4770bb53c5583c94a2484b8d3046d4f4f499a062f85d84dd33252ac93e2b225c6996e27e52c4f5030974cc47c47d331cc32c25d332ae52cb70a993d5cc8f94316e699862b21374f53318623455a924e46991b2528084c86992262834c4b92921aac903236498ab82549f53c34c910ab13e234b913761c8d97626e4f48f894a365d58115d206035a6e122869294043c49490d24c34c6098a14a21a2e48a93e5dab2bb82e49489946c2640ea488c527c689a6b699a1724d44e84f53f1694d451d2113f47c9713d4b49c85d89ba3e51d870919762aa5d44ea7a27a968a3a721b69faae2726282c45ac5b17232d47126a5a2605c8464b912aab890899aae5893a23246c91133047a66ba95713327446d4b2d4316ab83ea3627cc10aca6647c525554fc730a58b14a452c4d97247c1729ea6614b14b4055523e23e275334dc2524e84f972ab8478b3135554554a4a6e8d92e26a484c9826d3325c2663b9492d24a51b0949622d28d9ca266156a993714946cb498209a90e8db0e0b92322b2a993a1cab084e8ab3048d9490e54a5572ecf5)
(br 79
(k 9 17 0x304eb11f274504a49374cc49ca7893966808d905d85ca329389b09911f4645c9152527589491f24e53c2ecd90d912e5c94a133304f509fa4e53c999370b7a4e658d314a1194cceb5d4b10464948d60ab4545252929c6c82cc6b19732c524a725253d0114312e99a4e12753d63099a320cb1a6cf86b0f22549d5bc10e1ad29594504a693925258a562cc3054f061aea61c69a2a75845a6ea588091509398a4054f1294347a84584b845a465d89f9a6a18afa661732868c82451958440462d332de619550c15242de246538bb49d4f1292667a90d32c0aba92949161233ac4b8c29163d53f0b91d69c89f96e35299a3e1820872ecb916632d3756416622a659373d450d290c31a22b44e45653f2667589b93f26a4a4f547d21065a524cc2ec4a49999627e59a020bb4a43d4cb16634c5ca862da1962d894a9e0d350d6326a2522ecb34344fc4044fc8b1ac09b564b194b34d6f0b7ac65d83045b9361823d413d632ec5bc4b93f2ac12eb695f0a4aeeac99699a6e2923142c43b8c51331535bc9b126698d91291ea3c89498253c1e460a4e0d91ac52d2922d2b059a7e30c22ccb2c64cc57c688609871dc4dc609ea26e459760ee0eeb18629164ac5d8bb996698998a6a6a1a69c860a9e2e62ac91a7e75a3e668358498c31564589c8558599d632d3f47c25ab296923229e9c9372ec1ac47ccb09d3ac1968f9620b13ac5d95617652cc35bc4fc5d93527255c0ae33819c9a93a334478d613a4d4bb49c2ec2ed270cb52c9b8ab23e4fc8b40513)
(br 91
(k 9 16 0x17211a2c4a704d8cd1725884d8b12ec4dc5d94e176808498a73647d12904999a2e4b120229d0d04ac8b49c26d1b09b2ec898a73142c49b9961421429b84b8eb2cc3d47592732c4dc4049d16251c6ca2608322c2d98a09b90d2aa5889318a4d89b87744c1264da9e0ee306358a792656c9999627a7e14b20c52d1b06ca36918730b12467593632c5994b10e20c3989316c505371470a712e93880a3619675832c609d69e860a2a16646cd90a53155f10d4cc24e6593d0971d658425d0127a1cd1308992e4cd37075926a7a7e0659d6af95934c5f11514e1532269e8ad9634d49c92b09722d570b116f0ab58ccd18669812a4b95622c32d5b4fc2c62b22f8771594e4cd2320ab58cb94cd1f11b0732c62b61b83451b10d6f09b99a2d44f07327a4dc89a9609d1cd3f040458a4ea38af8d647c51c4041ac691953f10117226e4045c8d628e086a796228e6c89e0b949ca722c52c44d470cb24eb791f0c31733d40d2ac9361b21629e89ea4289880a4e9f87aa364b82ea6683446da6e465631863988f92e49d330f515615689889a4e19a2d9870f524e29e8991f48c46c484f51631213d56f2269b89391325cbb08a99a19a9e9191862661332c52312e659133ac8f)
(k 9 14 0x334b51d62b44f4809661266d8759a61725282ccc1172464b113712b26e598a3a262666595613d30c9b8d121a1ac4d89ba7aac8773343342844a44ea866185a9660692744093732cf509a9b2404588808b14dd130f52b21830933d5732cc8684f5210659ea9487a98617d565330db49d430f51662e5371591b636460cb30d930d1317d3f0588b33342c4558b32266d8d914311311b3d44883491926c54ceb15f49cb11565d812d3f0a19762f62ecad9624d89393f44c56cb330c4046c89d1662eccb23c468b11d62522a8793342b2868f5059aae759a213f44cc120cac8b32de27aa3aae4eae656ceb2a62b208b5ccab4fc4ad4330c2be75a66302186ac89f99a19ab689fa266582ac4a4b103bada5699a1d64345642c4eb17c5b4ac8e65c8ac8eb30cd308b0b13d4196608d311e6689aa2613a4cc729d611e619768f8659770469667a875aca0b3196758f526e588a50629565546d89a9392cd270759661d65c8c107a891a4e9489d26e6586d976a784aceb0f532c176a78a790d3ac4f0558eb17d275bc618ce5fcafa667a91b06758c30c4594a116176339720bb57c13c52d5f2fe999d616246cb18bb13d3ac5ca9e1d626e7a8758bb32c56cc35bc464464254f518650c670a522c758bb49c28e948ada6614b3acaca7a24ea182ed774dc9723c25c4f4d32661827a85d9732c62c6698b1a666185085552130c484d112130427a999a6242ba89e8c30f2ac827891aae4389e861956274ac92a24630c688909293044b89993934c3454f2c4eb47ca7)))))
(br 143
(br 79
(br 137
(k 7 14 0x344728f13acbd9530ab2e64b8cb1162d258c22d7b1965ba7e15355d431a70ae94d5bc5cd3f65d3b0759212ba2ec618619ca3455712358c55c9d8eb1632ad3f4e44fc25ca194f0bcadeafb2e69d3508b2ae172344bb08b1969f89a845a7e4c822d21272b5a6e0b4aa61161725aa6ea68a9aba2ba26ea6ab21e24dd551430b54dc3453948454c34537186988618d11992645584c81a49d30468ad24e41864e9720f6244bb4d527)
(br 144
(k 8 14 0x8b1a64cc5a83ad332fc4cc2babc96a668568eb15e4542aad206d2ed7317329c529861862e65da4e09730c4e4949767a89c8ae8fa22c3d52907183b976b494930c1a45cd292d4cd2842ec4e8d24ac5698614e564eb133186b685a933186578948ab24e2d4578539730ad274c326e2a89a8952666682dc7313326a4e85f9694dc4d4ab3d4c105899a4d44585ba4e116758458eb57434ca713f2c64ec9396a16a579e21c62ec538bf0ab4cc22a5f9351f44541b48a955114a686091a2aa38c7a8ad17e14e558538a361d3530c30c30c6929430c5d8bf2d4b91272b21564b83ad8b127524870eb4ec4d42683c93a618bc89bab24e4559533d412a2343a9374e42c8b12b2668608b12e4d1)
(br 200
(k 9 18 0xb90bb92712a9993f53431418a518f11f54914913224e4cc8a8a52e535030ca32ae5258b0d938d3113b29e658c11322d45c854d3b2cc554c315634c0f2a78771ea5ba7e2a60fa788aa972464718995245342d4a488c90ab28a9b0a24eaa8750c32544e4f53442ba5185c8f286ab21a22e49f8998bb53c0ea2324e4d11f43c8c11492e43c45cb267589a9550b94fca985ca5226a999ea2524d4a5046972294758c34c4bf0cb12e2ec4ac9d81ea52256435192941a61e53913255453cab8e54a453c6890d564eb032c7d2566c95e071294aa8c52e44fc9d8d13d41272048aa562549f8c58e32a6ae8a99ca15e4fc4ac7d4cc4a4a74c4b118727e1e2102869a61865783ac790559a230cc1099186578578c30c33ac3acbf1dc4d4bb0eb22d5718712358cab8eb16f1e455c459774fc1566195e43855d491754c45747593b4d44d4a48f52629f871a2a2ee9992e27e2d2a990d2564c49488aa6a5b820cb98972bea98958990af4e42bcd90a4ade9f9560ca454629352e4195290aba6a524f149ccd)
(k 9 21 0xa496327e2929d8988ab9511dc4c4535772a22627589495329a9d92eb984b8949a62ec4c5572dc5749a9392ca534a4a4e2ba5244a5351e238c25d0d1791462ac5f8eb0ad2bc2c4d3264314315292a6252808bb0aba566c84b963176718b1a1a6184c9271854e4a49a2b489584c52b55c868574873129f8a689faba256a896e9184593f1274d449d6505953555c32ac626aa885893518a6984c88b5b5371310994dca782bd4f07729e454aa93229e0caae865a6e5548b08b1a67a825c359323acbf091a9e1a67a86b091aba5f86683597e4b96a9f827e5f96a27ea785a91533457d5d1c629e45a922922625553f30c2eca716f1634dd330f51391432649993727e26ea4aca6541627a8b916a26ec28999374fc6154953426ea495324eaa9a231a654ae8caa7e13f48c4fd290974dca4aca32a9d829c3453f3ac2944b8cd4ec3353715ec28314a7b0a29cae8d11851d62bcb51869c85789c9d630d55435591571534cc4ecc32e53b2b22764b8cd43412e8693310d34cab9022b2c297b05fa563d5712a62669b85bc61cf10bf5a54f2fe2b2bc8f505b8d34ec75ae64dd3f06193725c9f93339551123091a7eac92b2ae2329992757434c19ab99374fc4fceb0b758c4fd5d0b30f52c69f94f1863ad570b72be25cbb9374cc2d25985ad374fcac8afaba26e72a4e1b25a48c9334ad4d1772b258c6a4508d11c69d94d0a9a7e38cf508d2e4ab8ae94d49c4ec5ca6eaa8172ae8ee5a45a5270c34fc4ad550d324e9d89f8b5aae24e9db0e24e1e238d8712727e558bf21c1069d94e1962e432c7199a9b8688a987717e464688ea2e44fc2d53b24c54d330938ea9b89995738c97524172959713320a7aae959c639438d491274dc2d65dd374fd3115f149316759631491b29d93112b0cd58c9d871a62b484e8b91531e2b4a4e0b33ac5f8b71a629a276a88434eb55ca992e27653828cc319a93ae62c619a32d272762fd374d575))))
(br 95
(k 9 20 0xa529e2ad3f2325242c4c303c94a9c8619574d454ca7875a565249c828e75a26564918b592e9f93212e28d371472b226aa793929c2e4528af1572ee758c34cc2dc7881d55916a58830caf4e43c85391b28c758af19a2ba334c0ad2454992021569c89d09929e788914d42444ca9213916a265131492aa51c1dd350ea7584b96e56426453d351354e4cd43425c1cc9114a21c0a4aee43849aae51c53a9e2be998b52bc6181ccb110628c4684193230ceb4ac9511302e90d2364c86696a4b8a30b11132d4bb09911a5dcaf07d0912c44ac2aaa8a7e1629c885a6a4c9d612610e10e498770b12947d03ad1b15eab8872645ba9e10d3ac55c57a3613a4b84e9626196604e85512412e21d931f4988ab3acac82493944c1e4124991567a83e8499ea2ac4c8a490e1562744e49911e2de4b8873ac750a713a13a30c490f52c4558932e41721e48d132172ac84c9592622c47d042972a784ba261724383989730cb70a4956214234b916a172518468b925c0ea4fc6991b24c99334d10b709312a608691132345284cd6d2aa594ae89ca6211b29d692a225615e1065296a4c5292c42bc5a87710a28c5387192e1c63c85896e544c30eb2262a6232aea624d425c79244e5)
(br 87
(k 9 17 0xbb06524e27aabad61d455455d6b2c4af85896a29c61c2c466cbb95f33455d2353c2ae4b8c2a462ac659275ac1621627192e61a561232dc4accb09ea4261a7e19a29c32c264c10bb36436455d6938c8d0669c62ec6caa613a09d5a4970e32acc39862628c8c12662d4a48995d415cd90d94f44cc22d4f16a29c5a4b731425c5245ad691495557527a2d4c308d0ab30c5a553236272364f13352b0ab0ab2ec5a49d16e2943a84f4c33044e53304ad5530c9e82acc34e4b109d29c1a42c5392d41d45a8a73c521254234498939860a554c1ec3655321c469060a7a4ea98f113214e49abe08d8619c62e8b52644689a8ea0b515c3a8cd24c970cd27e919662a616ea793318616e9f85d46712e0ce5ba5628e2ae71855d4f2364649596e30c5d85d92b1c64b91626626622cb70b730c1c66191925c6d0c312b162264ac8a61948c94e126264619661d63342c54f0cd0bb44c5553b2b25b8a70cd13325c9912b27661c9993f0912aa588aaac6618ee8689c88b0618d95bc364975d42da4c44909511e54cd913a2d24e4690d326438ca78b4b22949620d20d34e4b125290830d3914f3644e47d16a21a38c9944ce5)
(br 83
(k 9 14 0x908758a49392acd10b110a204b90953c434d370d31a2908d11ea4389094a244344eb08126a234588692e48b058a5214946d212de14a3d465a6e7285b85292a216588eb17512a6185590e2ae1827589515730d3d0d30ba1726185ca721a6658ab0c325d214ac25c438a511b19c618ab8972362924e4ab0b914a789d6116b18bb0eb2c65196627a1e4344a310d2c43042e4d30c13ad2108692e5ccc302dcf51d66890d10d30c950bb2421762725888d3443ac2c53706758cd30d332c8b0608d11869083b9461a6589ca0cb57d751724f49709510b2c4ab2461a2216589a621c4640ea6998249c4a9460f525c5dcd31733ac2ad274852b0f1159162939230911724b8ac93d08b2c42c49719c1ea4c8b91272c4a31760c12c44389c956156618973acb317c14a6589097614a6989396e0833ac5748d88d25c9b8a791b49c30c430f112e1a29391615646d631462ecb323c3043045d8399a690819846a3625c25cab11b1725d858a6e688484c33942c44ecc317686865865aee5941d6558bb42c0ae1a4859a64986991a0eb484628b921a242294d31ca5891621a1562c4cb09530c2c4d30ab16f156434c30eb21a34cb1344344589161862c4e50524a39d6558939961021e45894a1560e65c90d30d2163c25c27a7589491b25c4a57330c9186595627a0ab4f4f50f50eb57c175470b94ed21094a76859a69585884b858906344eb0589d6558344eb26e438948689627a8858b116a2ac3c9352e42362e84b9322acc30b118652846c9b9a22e48d2cc4f)
(br 71
(k 7 13 0x1330e616cb192709746c0b6344b525c39aa606d1024ba7e27e8689f8ee23616c46d272cc39116166394345210cb1a20d1364cd08b30d3f0ab58c3345b0cd4cc266264d11cc30c364cd46c6515905d8b288d24ccd3447287aa4227e4f46185c8689ea21a52ab20b91329f9533346b34c17230d212a625515)
(k 9 18 0xa11235748d8ab15d2762ba9390624e298ae8aea521828d8d632c2be3b89f9272ae41a9e459334ac15d0d645a564081a69f96a4ac3b8b909c9621265c8cb22c4dd334845d42c4c30b110e25527065986988619ea72830cab91b22c336aba9e25c519662724fc55c458aca7e3985d55949c2b49b8952de12a5591b3344d40e69aa269884691b30c7a856824c73116558409270f2518971625c9a20d112e43449c8346c58cab13724e236484830a6035a3646aae328689962c669851828c6522c45438d572ec2ae9392e106699335ec46c3451314a2e40ca6885da4224245a4e0ca7289c8ba9ca1c64dcd117b485571574344ecd31dc12e45822ccd097344619331ac49c5d8b634c12e4dc699331aca3051862916938d308b25c831632ac0d625cb529e20c8708d9a224226e68a4e53c6990d1dd5305a90e1160d616c419721724b96f1751461464b92138c22c908b52752716516a1864189aa4e4c411641a9e2ad1b0e51163443b9a612757c57c51aee30d334ac28c2268d8b919c618bd93b25cb189c84591b0b119c8306894612b5ccab9162d85c89daa6af89d89d9964ba4e5985e1693043052115330c2f61cc26e5096a9094f26640819c5192a12a6184aa6619aa7a560cd254254c30a3264770b908da264c8b50b914a9d86995930c998398a31572ed4f4340c12c46703ea9e12949c85aba1064dd1b28c4344c8cb25c1594349730cb31830c13d4618465271861324b8d315d28d75061af24cd2139446c4389313f0b921a958408952ac19a86a3632c9709592e13b25d5f24611a558e624625c8c855a6e10a5ca660b9202a984caca30c4dd0b0ab07d3049b83c92a132a98b3234464b128c2c4568931422ac4b9760b92724687916a204588ad0cd2145089889fa7654c2c55925cd33445f))))))
(br 147
(br 91
(br 79
(k 8 14 0xeb29c575292ca1b69a94e4041069889aa968584dade1362ec53a3212326c478834cd4f0d925229c4a51513a3d4275012326584d44053f296d584589729e85a2613328c458588991b24e8a594e14b3656113513931452cd90d929c2bc51a2a2aa8597216f274a986c85996242cb925d2b0cb1b225c19a59a162526d8b193616c2563949aaca165314a70c140455c54c9b1694ac478a742c8b15909d32c9a84d9b633490ade03292b26c5c94b19c65a66166216688db2421b2958a0ade518729412260ee6d93514e133305212ed37)
(k 9 16 0x2163baca1a221695a9e30651c17258aca0ce22d0b1b28984e8b511665816a358ce2822d49b0ee25642c8b4dc4dc4dccb0cb44c5a92e21618a0fa42c15cc50575bc5aa6e4d84d9012de3648582d4970b522d7f1ac4dcb3045a6e6588588b147334608339b23b8344a720238c6c8598e531422c658539462cd5f0589661666c84d96a26a26a6d859a561b22ca959a2518594c520230617229957256859169b84dc8d8e334422d3f1d618a4ccdb146918628cb10e136668a31b22cc718459471dc5b53c4f04acaa93232ceb0758ee20c7d16a4dc2164d86da561825985a99621651d1319c19c808339b22d4589a201f4d13648090b4ac2d5131662823446c9964b815613a5ca561b69b86c8c544c6703b92a2044285294e5d84189513729c255131665185a9131b21135e4aa8e55945992e0d925c4849d09d4645d996af8438758ee26c505532ec958439b618c59a6e14119633a961a21ca5d8db0b12cd230e50bb21c668668c52546d8b316c1ca36442cb319c4ccb51b6334830d10b12a631519119216454948a72cc26e38cdb0d14ac38c8596660826a4c9823c40e4d109928434479254a353c5f085a2638c9b84fccd1b21b24b8bb34448489af61a240438d1911b53c3653f0e344d5d04b48d9760ca45897344344e3226a985888c8871ea4dcd11372641e4589b272829c2b90122c3ac4ea164544045b1b238c32c972cc8f0608c50832c44e8b91b295890858a56364788ab32c32c8f1350ac9ca3e84647d1626d86d93212b394c32427182d5350db58cab89aa9e156a988b27e14f16aa3a561862d52144caf))
(k 9 19 0x2ba484a48608cb4ac5d8db0b32162ed370c11622d4264719a22666d8594db3142066d94b1626585c8688c5172b28574832064ac1e4db0f12525a96220616a52a1610b1b2599321a24689e10e5da9e149272364b318a2ec25ccb13718a6d95630c4dc524619660ea1864088711a26426446a922923ac6c8bb1165589ba4268830c790c318a4a8bb11621c4c49b96226e909ca2b25fc19658a9e196a38a39868191e08ca964549118a2c448442c62ab28192912b2066c8d1119137079244408694dc4d8ce60929048a562ca819e2079564819b20f240c9d32c2442044c89d16513a8198a344db0b284889d36cc520242c8b119133304418b91a219648523156758818809293ac3ad4b0952fe4acab0bfa964184ea426184886891a284524ab09b922344db2ec9f0588c194722c5d8e51660fa6d89f53c1c66d871916365410bb0a538d330569c6364991131472661dccb13b0ce7198608b14e2d52b0274953145398622608b26629ce310e30d2b2c412a61a6a08b2c45382c49d12b38c5398672858a061865984ac65ade4f90617622a29cb313309f1b62c49d2de14e7899616627c53cbb13236d13256af86584c8db29c1b6538b926695865a021324ac9d09598629c5c88f2c41414fc9a996166959b225229c5c89b11e2ccbb09f04a8e530cd911b16a23c6c8b92c45da2609a95936c991161624846d94e0b126d410a714a658a1913166484a992b26a22cc338c970e30989c62dea19b60db5044ca261c6484b304c9363d4265191964c48992911e728a1a7e1962ec6d89f166a784c4998b0a02a7a069181623b9863140c54ac50a66282266958fa18a5a99616a4783b8db0a396210e27c4a98a2929984fa522666c996bf84e836cbf85727e51c531312563e9962649b099159132729211b61414ac988fa0ce6188b38c15c5a89592138c4d49f9210574ac719862ed132acaf))
(br 95
(br 159
(k 9 15 0xa196f48ca393309f4ac2cc4c93a2c45852312b5cd0d058a46aa93d2dc2425b929292858919552b628248d772a62469485d5334dc5fcb993746c2ee949371294d468a167a85551b2ee4cc27a8d813e958872064eaee2aa16ebba16758c530c1722e4b746c46d3710e2947311b19c3342364ac5755c27c5c8b11692953709d12b19a4990e8188d8b71650e6339ea0869622b8b313327c1f43c87310a5b84d88313e0f22645c96e4e856d0110116e998ee10d4a50b3ac32e0aec189355c48c1724995b4ac2c51b21c5dd332bd4f1332862025754f16e8685bade51cb0a461729b81629b9434cd210b712e0d62e5374a4434909550970b54854329e4f4a393326e0d35fc56ceb4b50b56419aba8b91624f4ae881a5a5c972ae8c5115274588b12444e89b9822e50b0c14a4a38ba8aba6e1629695d4cc7d1590c10915247d5044cc574910588d2a08c2086962ac9490b14e4948588b71e413a4f9726189e8ab0b92c45b8668b924c4cc4eab6266a38558b926e27c2c4b742cd14c42561a28d9322e45e42cc6185a9a29e8a391b574b48aa9375bc3456515d07514a8691b0b5484294e5544b106d85b0d11cc544af2c49305a8992dc9083c9591722d44c92e21a1629892b1a2a393742c244588af086891aba758ab09f5bc9910d3449b89709b9328d9314040e52bc690b11229c821c9513e3989931513)
(k 9 17 0x29655c2c45a85458529299a06162464d10bb25238c14a4fa662c5210a323640c4349b10d0a33448194e2c47184f477162524aa93517327cbb53c524b484e8558e32445c84a9623e87294917709f292858db11a1ca589392445544f972538a38a589b42cd10950c52c45641d45898a21aba9222da5646089c9592c4b0860aea7285b89f162688b94cc0e5565332ae2c45c881899a722ae52cacada2b2a79694341ca869392c253d530b94d4a54c42924893e2e43c84f91a294484b74cc3045c8ee0e30f23143485d9724f8950c12dc7d0911725a8149314a32528693512e14634c9f14f216818959c64c8434858ea4c45d9a21223043c91b2cccd09f12e504628a0a025ac38ce5068a322b44b9311c65ad530972a29092b0959322165a8519a2a588694321651c42d4b09f0e526a5d84f92e21c2449e8c536c25cb12d42ed4f12b12e4cade1a22d4a084d8959462cc9a932256505190589a25ca36898908991570c108d2e5331a64f82e5212d24e44c84c8ab5244cd531754c4d11290b14844e4d126a52434458aa6292489ca26225c2ae588a19314ccc39511225d82453334c46458a3613a2d49936cf5))
(k 9 15 0x19aac86891b1392163448b10b2023654144c4e4508d13d427268a620b3085966255830cd4ac8b16a10b22cd153c1754c4730cd2943ba6608b3343981cd0b3d43d480845931314564d90731161167a85a93125cb126c2167a90e0b118a99ac618219a3445a8668b542c8b0d12166c88592e8988984accd2623c50b21a668e5066916958db0a719a3647346c22c22d2b11b4fc4ac68889a1a39a960c51cc6c8b54cc334b1434438869163446d95326a5d8629a244c7d26218a528b312b12b4cccd059a56344869720b94ac9894e0852e4a98e508d97244cc9a562ec2e56f2c64d946a789e07311325d4109492e5a8404ac9311724b8d9344344d311307746c2ec811b2344ab1cc6985d8672de5188996a1ea2e446d2b29c27e2328da262025992eaf84844fcb95644fc86a629989a885aae52c14714e8689e36c55d2b46c36c46c39a56b7846c89a1a21652cd126a146958ce2a62e42e455ccd4344e45ca569986881cc68a364d94b09b36c59a7ea78be0b11cc4b8a794658c9085293527e14a4fd334c416a5d8d30b952d3b0958d612b1cc2185b17628c770972cccd095a164c45d866814ccd131304730ce9993611634c5450b0cd55c518689767a84fc2d4a098a28c404971ac2fea9895aae344a7845a9628d0b0d138c1f45a8d12325da264f8398d317652c4a42d48d96229c335334845985bd211314cc2e51b3442367a9330f534c4b894a427284ed1b04f53c25d1314f226a58bb097175334b2a662364ec34d5909f2956f43453c6889481362b916918d32366688d8b12167a852d0b2520d3565334c44f433432cb160c335011b242d134fc8f))))))))

set_option maxHeartbeats 0 in
theorem closed7 : ClosedState 0 238 (0x200000000000000000000000010040806000000000000000000000000001, 0x4b2098490000000000000000000000000) :=
(br 113
(k 9 19 0x8f2cc554ba92d048d2713127c6714e4e81663393a3984e9166184c92e2365b822cb104596218622c910b153c1d43ca924e843a1212224e4ac26a9392e48c9788b0868ce22d1b274992fc30c116619492b4d106722654c9d8aa927056a4ea1a4655c55d0f033aae5bc93a5612312754c9593926424e48c56939264690c30ea48849a8212725646c992342529589587511b60c98aaa2aa9c9625f89193b2dc13e2647507525430d3d13d0ea5689a93903ca720eac3aaa24e0ea9c92a588878951272c49a93a10f30c9c931454d12bc2c4264c509390f31454cb7424a30f50f51863482747709d4dc2bd2714e25c318ab2444e44e4692525683a8af2260ea7a85389c9ea34827cf54a44a47d13913b1a44bd2921e6189588d8b74ec25d1314f43c1ec538af0ee93a12508aa93d2622423a8a093d3d4254619371271ea4dc7d1161d5190954e41f5350af14f3d5292c41276543987d07d464950ea23627a9592f24e21e4ac9d93725e2c47d55427535139454d12ec0a48eaaa85889590f2649514f4d443d5922a5784d8bf1150ab2fc948fa28226c245791dc29a3e85893222c94826422d555e4688ea57aa668ac64d50f264489432ba106a08a1afe0d2568bb94d14329aa993b55443d291154ac2aa45a4643a4e1222aa31450d3522c8a88aaba26c22a4d9a29885f84c5572824b9271410991d4af0b7a566888d92722c254aa935116116349768989793513549c9592312743c2629ab4a29224643c5e5271541e49510f265550af116ba893857a1e4bc91a2a61827a8d8a7a4e4a811a3aaea9590f15718546c9092b11b1574ec8789da56c69270a7a1e10e4ed1b25649c9d11b0a1a9a93af2aa92908711b2dc28c5ba8212e5588d9271ecc5424c1)
(br 138
(k 9 14 0xa485c45648730c11ea4a2e11a2863a97e4e85da721264f92f18624c24c811e45d8564bb2921d4692d4478b30f52ec204a717e2c8408488b25685d96a0fa29c578b18c32d45b8d278845cbf0d215e1f45787d1c45a8aea62349760eb4ac6995526e4c4791174e44ac9c87a9434a41a53d1394c4c32c4244a4848ab22929392912721c6b98a2820ea9885244b9225642749b0988ea5796a14109f2d54935c94850c2b4d752449cb195e565171531492620d2248592743c8ac84ea62948989626198211e4dc7a8589374c41f44e93a2049897630c4c53907a9764a8619821d65889213ab484c47a96a2dc538ad1821315c45f8aa98616a3a8ad2745544e55f12f26e8b8752c4790c32623049c8b2688a99431230c513a958958c5524a1ade087aa62a6aa8d615a58caaa8613e2aa35a569385552714315e49d232725384e45dc734ac8b92614b4d4949390a748c978a48a48fa16ea588d89793aaa894a720a71ac4e8a8b2aa1a5675820c9d16e2ac568b304f941344b11432d42bc618d614e5544f57127494a4645c9793712f1ac498aa8971228d97e2724f49485389d48c275370b54acd33d499)
(br 148
(k 8 18 0xea1a431425d0f1ae21e27c24e5189712635cc55bc27493935274bf1d622c698618bf2bc4ac629263582569a93a5385f81e98a3a81669db0235cad26435c5b89598606b976176208d220445c61a566289914f0c54ac4d8ad15e18a5b8ea508988a58730a34ac2049724e1272644593e628ad0a7917314459091d44242853515a204bb30450c9593b18649c12e45c53a56758578a72ba30d3110f314b105d8c525626ca115a2744c834c519326190a0a722e48cc316e1325f82865681cca11329598615a4d4bf2742b420c569865889b93d12b12727ca99171865083a90a0e25685352707d53c48450d3545cb12ecf5)
(k 9 17 0x591552560ba9c89ca5e4dc0baa78c3212a494202a942aa89112a408aa8f511b2564bd0926a4e80ba488714e426e40a3213928497a125a81d55526a608538c316a0f11f41ac9aaf2608ea0fa6181363a9225a85a92629c4a93212b4e44917530aac8a19372724ac2bc75a6a4ec27275a5e26a618f217e2265d8c284887d44c9d96a2bc2ec5743e93b2d47515d30c1864ed2b5d5190aa97e2ec0fa8ca56564f52c435c24889844c9308746c91ade54d1b22624c8793f27629a9692f35c2d434cc32263586b94e4c8a78a992f12f2851b0ab024cb51464c8e61531cc910992752b11b485090a798544c9bab222630a848c31222c53931423225e84a362ac25e688b71ae30c5690215a788488bf292292608488619ea1222aa60ab22c8aa9a22b224830c7308b17e0e661aaa2aa1d4d11ea2560751cc830c10d28783a83a8e64896a8493a1563c40bf244959ea2465389a8ca06b3d48515313530c2b52f149114b527416e11a5787b25e11a48844cbf14e3d46906b4249d1d46b93204a8e223c6926a29c2c857423d6f2a68494d54c8d93711a2362348b254254c326a6081a45d0e25a84a8408692924e4b511a2b22863493a7884d5491391642d5191825684a9490aaab22c81026088d5544ec9589714e2de8b92a4bc4bc399532d5090a9a628c9a25d846d090510b415c2cc7b1d40b42c90223612612f2cd1b16e28c1ccab4241228d9ae25e538a316e2ad2b0ab2129688da7616e8b85aa2648c53ade10f1a65a88112317e4bc5bcb72744784e94e61851a6e4c846d3f14655c4b9370d316e43c1dc9709928d6f04a83493a8489952c13a8488b2ecc13142de988aaa464dc6287594d156314123554af1a68b9374e42f24888995e4ec2d4c30bf155344959ea21eac8c50c34e49911327618523c244812541d6ca8ea0ab2d53111b5d5192c53d))))

set_option maxHeartbeats 0 in
theorem closed8 : ClosedState 0 238 (0x200000000000000000000000018040006000000000000000000000000001, 0x4b2898490000000000000000000000000) :=
(br 152
(k 9 19 0x459962fc5d88589b976164e52bd59159454535494cc308524bf22c0951dcbb4249d07291519c5352712e35cc30c333429a0a2be93e17e2122127193e3a85d90262827a5f93a2562fd0b09313d2ec25cc513a0f624cbf15e8d84e8bf1ae19634a2a216454204750752164f899a9a9b96a4888484f4584b56546349eaaa38c81071909234e518a13a125350c30bb22c2353316a13b0b4c505a8c61ae9aa1615526a3193b4f4718d232a14d3145c4b495d654314550fa4089f0c31ae9aa5217608b4d44085a9861024a89eaaa4b84089b18662849862b2a18aaa85181f9764a85aa6a6b84dc598e30fc9f09527a578ba10915e1025a84e8e33941f53532c2d4c506b926212968849222123e8af2ec1765bd2b1c626c6b8af202638ea5088c939062a3222a4d52909b2ba5b8bf1f453c8a95e17e1e45654f15929ebc94d27a4e48c84da52122ae9160cd4dc5349489713a4d8b712b2bc26a5799614f4a44a8e526a5f96a1964ac5f852ca68c64ec9d05753f2d28a85aafa12e7285fa7a31425615c5b8d29a94d4a412e2bcaba6a2527294d38cc32c44044055521629e1625785e54f16b40c27c4da968084f88f0ad35c4da164593d1350a59364d4729169491514f0795e4126638814546548aab24f48c842c7b07926c4e87d1152bc5884b9029496a0fa6548c89bab212952c59d594542442b229a2aa484f8c6a9649ce51492b229a5f4b88814a44e96a998659150a6a5635d1b14d0d24e84f52b31c534328a69ca11e8a9c61624545c4b517b22aa494d04ed6d45438d952042c4e54a4c305db2a0be8ea4798a14f314c713d18a6549d0bb554554b89c617120529424c109d1762fa42cca8caa7a5a8e30af11b1c65653d13d42c13649c4fa162ec5788584bade2165da122129e93a27258aaa09d09f9363a9491c64dc790a5ae2c183cabe0ae5253b1374e51507903d95e4e8bb16216e8593d4d4d1)
(br 140
(k 8 14 0x8d89f1172666694f09f2bc61857aa25d86883353d2a2ca9c61a21864fc9589ba76ca94f404654619624a81f53313b4f449cbb0bc98510258a522f249849c6b59c2042bc9909319a948408ea598534489026b96a0931011a4ad1821ae15e244931d45e4b5042a9e29e1224b4b535c939760c30871d4c138c17e618910fa53c38c7515e23cb159411e1ae4098209715e564c109315e9d860859932276359868082bcc338c4a44096a7287292d028cc32645aac60a325e54c7d3042ca938bf14d25c910c32c42c427c9153c2522ccc308132c9b94f4ec20421c2d4810d248860843832a661cca30619225a8a48d224c9935c1a44f85b93211e6984a982122c28b1334c5)
(br 128
(k 9 15 0x9b9a22f68b9290a14ac22c22cb12c4488819822b89d07d24d2325a4a4959651034d4bb1231032ec5549345c40c27cbb09d1ecb28439c6272589a2a7838c6884797ea78958d6246ac9322722c2a782dd4f4a4718aca6e9995e22a27a455332aa55ca588aa9213a1325f8b39c631c8ba5e162254488c74e43952905bb2e17c07365c9d2cc2dd7f06292e16e9499618a47a760d627a256359612aa27a4d96e59c32caf09d2cc1425682646722a579c612a3948a8c50e35544eccb23d6330c0c12721848d0249424284a9a2c29290ea27216e29e588ea06b1d4ad12215a2445790a285650b88b6a564ec15eb1a6ea482bc9b8b71e5391628a8618c106924458939314cd1491761465b8a488d8a4a2e4a5bd09129e9d84d4948d2265a90771364f59504a4bb10a2e8755b4a108d9661f49999a29e09353c790752d29b935081aaa26eb78d4a9e4c93d08ba6e27a1329793b46c1162b88f29ea98b698ea48b696507d12e5089a97633529304d7)
(br 149
(br 132
(k 8 17 0x5251b1ae1aea985a80e6b096a3123444aaaa9e8e50970a14cc1cc5853d59caaaca4e865850a66a883a85953d0a1614b519d3952907d12a117594ca8aea52508608a113aaa85085449d2ca408aa8d204b9429e87510e27c71038a7a489292d4bb05455320454ca894f2742aa594810bf12e4ea922be16ea9a7a0a11321423aa922924e824ca10bb57d3d31c15d284750a12d47285a98294a161763044c84b96613a5f8a893927a5785bd4914931aaa848a7213aa88b2a7a43850a527183884f85f8d2338751461266b83992e2a22e22ca964fca78a88e2b2835d515b45c539099ada968718a8ae242d551512da4a84a9552ca9e819c46c732d42fc9d10b28c718be8e30e646cb3524991290b51326384c92e1764f8498ea0da1d44a96e07525c728b721ca10a10a312617e4e8e30770ea638718858fa4383b93ea482fd6555496835c931991362549909721d3d304c5)
(k 9 16 0x1628b8c31875746883c44ec791ae8a86197142d350a10c32c5510d121653cb295d13b2da2daa7aa22a27184f9912ca54458ce34d4990cd03eaaa5b4629322ec718c8acaa6ad2062ada4c8938719335345b55118aa782654d0a681acb74f4639322ba9f84f45087d2648ba6ab19860f107306b4dc1d4c742c594a894d02668d98651ada629324545d9aecc8938d71860b51712bcc31aeb182ecaf2ec788a11322662ec6193aae94d13227cafa169386098a2a22c65dca9a661828a8c535c7d0990c306289d30c0d27895e8a8d71f458d3d4ec22a578999572ec628454c10692ca4f8b3264c50c121c454af49c5dc718af0c519cb184ecb29635fc8713e618ae9172e230cbf08a8c55dca796f2165449788d9172ba4cc4ca7a6b9222a22d25453b18a2165946885198a2a65d8a78d138c0bb3054d4cd2704e92e45c5548a90e09f264c50b2942638bf30c4f44f44f4bb4cc85860a2a13613230ca33141175bd654bcd75b434c35d1b13d2bc1421326ba662cc930c309f182265330d314625c608304972c68daca31cc50264a1594304c530a718b182647710e28c810c1146265370732bc314e309135c63a2a66a9213d3c453c78a660d74f435d334dc4ecb6a2a1322d64cc7318662845c5a94f314c705095e53c5352738d390b2b5216f4f44f5671262cd952c21626284c83e8e328458a9e0fa24ca78c50af18a58b0218230c59cc55b42842ca5a87926aa78b68932644d4c114f0b712e6098a26a5885885b9322842dcaf1261628b8264c516f59cc758ccd09713524c16a5d8cd20430cc509329e56853ccd1852923e982195322b18498c5334990498c527a4c8b56042845d8618813142fc28cc5264305155b4d716d162574142668d70b1314b516f09a9ae499320314cd5bc349423041c4990d7097314598a124c2dcc893d2c4c34ed29))
(br 155
(k 9 16 0x2c42c42c5294cc15a25d532065d89489726660c2651b38c54c5e4b728c598a9a068585aa2a29e7184c9a20c112e9481eca15249c85a8c127c2dc99058a525fa661290792744ca6609d2c299a2a29a0bf0fab284baee2b49938c4cca98e32c4af0bf054ce307d42cc112d0fa50a9e13a2cc5d8a49c64e4d110b0a68fa5654927217e10b1acc14a45d96a1422ccc50ad0fa10b2d640cbf1ac3085198a4c90e2660fa609390a4a664e44397622c26c2ecb31965a88a8e31364c84f939087097265493142928595929660c264e315754cb589ca665f9229383445d95e2c4b7840d4f5442cc524358992522ecaf1228a8c54ec4d48b845d3d1c6ac82c446c995342a6b194d16a1c6a78bb4d430aa6ab2bc88d93316f45c0bb595172768a825cc11222d43489f0b5264c509909f534e352454c22a5788bb0a3144a89f4cd390bb0a1204608999150e32654909931458d170b32d42641f4e34d4204b14a4cd09d96a2d6998305331492525a8568b717e4c8609330c12d42cc910a495a4cc2fcb312d4f40fd4f2647542c4e453d490690874e4b516945c15e9c8814cc1f4458509022a25aa525d850850902292488b707316e2664d85aa061534cca31032fc99314d7)
(k 9 18 0xaf59c15726a3389a98e4c8338c74a4e316e16e6584984e89759c0d2a48592649d2520d213a4c9e2344bf17617e4a44c9620c70b159d232667189488ba462ca99996ac83c4659295cd3b30c16a17e244609261822848b8a99a25d85d91b13a998ab89912e1328d933087344e308f236284b12bd4f0b12921174cc3c5592cc59459a522b22bc47ace29e9c89c92926c12e34825d174a41a4770b531c5b8af2726585948f26446c578990af246438438af0eeab86889925c1868d98e7199a26a4bc2048aa661423056d0a11174cc978568629429d8d20c521645d3316145454c7891b4bc3c48da6a48853d532669c8314690c33043a8609021421426290b2d52907517e254429550a9a529a846ca32a62361cd3308b1ac4a4933140e65744b9812da8d8cd09b31c2365fa9e859326b853d1b0a10a109123c718509821765785d95d2dd650c10b732c5993a25e688ea14b15e608ca15d5945f8a59c6ca86086561429e9d81ecbb2de2365bd954cc46cca86ba5e85846cbb5546549d15338c950afa5e23653c2dc4b95312685a661331cc59859a5e4e81d44884cd17204d717e5d82dca10a135c4ca525a83a8870b512a274c10e2176348a991b11e25c6b92f2841a41a4a11651424398609d3044a8512dc31c2555313b1ae2fd1b16d2ca97833a5238c9931509))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro c c0 c1 hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [c0, c1, hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, false), (136, true), (100, true), (138, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, false), (136, true), (100, true), (138, false), (122, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, false), (136, true), (100, true), (138, false), (122, false), (114, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, false), (136, true), (100, true), (138, false), (122, false), (114, false), (98, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, true), (108, false)]) closed5 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, false), (121, true)]) closed6 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, false), (121, false), (109, true), (119, true)]) closed7 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, false), (121, false), (109, true), (119, false), (135, true)]) closed8 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4.result
