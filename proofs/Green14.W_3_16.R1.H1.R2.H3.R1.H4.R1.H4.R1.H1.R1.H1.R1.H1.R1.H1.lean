import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (2, 1, false)
on 2 partial colourings.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1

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
theorem closed0 : ClosedState 0 238 (0x200000000000000000000000010040004010000000000000000000000001, 0x404b4058404000000000000000000000000) :=
(br 82
(br 154
(br 119
(k 7 14 0x8993a1132b4d92522265d8a712b2c66189e895a5275840c930b352c8195e35c638cf14e9d85991618e44d2b09d19e2cc4f4af1534a4f30b10b14a4eb0a10a122c1c4b30710f620cbf14e2262743b9292420ce274bf1f4bb53c2ecb794705d8cf44c770bb58433c9397e47c2c52943415128e818ab9d61768989153c3ac5da56504176588eb1223644ea2e2565385d89d30c9f)
(k 9 16 0x14f21a15a2bd1721e11353ccf0ad0a74dcd70ab14b434404858bb4dc435432fc1ae5f8af10d17e9390f4ac44c32d1719e42c7590f08199e176798579d6196738908b919a6ba9e1ae22e9488ba3610b35c738cf20c42c35ccb29c3ac6b9721761e6578d72853d1370eb186398b90832ac7395a15e15a8b8659ce27a8f865a1e15a6b8558d726432c419469591621639c22e33d0308314e32ce753c40cc308304e996958388d61765c9d60fa21a958b935c3ac20644c7593a658cd0672ec3887b12928cbf0eb0792525c95a4f9464dc3acb90e619e8684599a1065d89495e26e6c8868808cb10b4dca790d105612363343089ba9e6b867a1e1372ecaf0bb1963343094e21e398a99ce9e84dcaf0af45c3ac870933cc3345783a8a3364d70cb176538388af39d2b0264cf1cc5183995e2acad103035946868731d60d65784b4338c224e3e8af2ec8d8489565f9661261662762fc2cd4f18433c8f9031d620289a2e0672648590109345cd70b330c710e714f40c2cd2b0b344c2868197e1322343884390b1d4d717c1e435c7b29c22e6b8b1a061ae85843cd722e40d3b10b0ad45c19c8b11f30c30d013ac24c5048b0b195a4f4b097545c61a263598e1172aca782ad6110b35d2b08b95635d1307d0eb45d6f05f9d63cc558d754c4ac22e3ca7a5c87589e9792e4a984848b22e33c5789d14e55a3e29e25e9e83885993228c4bcc34ac5949787311a33d1312b09942c5cc599d630c89a3e2065398e21e21e8b88189942c1764e85395622e399e627649ca791f21e11a8998e0fa2423348b22e29ce74dc31c33c798b0a164e91f08b0a3274bb12727e6684e87997e334a709d0334d74cc8f8b4a16bb86694e44c7509109317633c558a718406733d0319629679873a4e4eaca2ce17ea582c9460c28984e8af0aa624bca5e08218844d712761e6b08f2808738cb22e42cb143477))
(br 194
(br 134
(k 6 13 0x8b2b6c185f9762444b858ace15e9d8c70cf11f2169d94618e2569494f14f2c521040ca318459d0125225228d2135c0f20af1e54d4045d8b107797631c6116148418467a72898b08738cf4e4cd)
(br 144
(k 8 15 0x8d846c8b14e2c839cbb14e42c738d728417e39d511651b1842a25388fa1633c8f0bb1473bc23c9315133c85ac226647c5450b2564dcab13911e5880fa164bb0f2a88a32e463875829e8f9d645c930eb0bba3648c7b0bb2342ec9f3bc27ccf1770c717627c9f9de538184a12c44ec9593f42d2904791733c22c930831665d88b8e7184334a708f0eb45cae8a710b35cc70af0ee1767783c90b22e6382ed1b2520d21e55d035ca731c610e74dc5591620834a121d61ce5d85d98e0ab22cf308b35c1ae45a160f3174a7284216574c709319e8b833c8b2ec9985d94e28c56d092e53d)
(br 44
(k 8 14 0x2261d666839c6ba362ec4f86b8eb1ce2b8458e61ce5ca560e62564f8ee33c7994d3346c95d17217e9484990b3ac44c35ceb06143c28c1ccd939c39cbb06b08b2ecf354c0ae39d370e72e43cd1b0b39ae94a56598b482cce71cc478b90cf4a40a735cb346c6591309495e22c6b9130bb334f3059a7a75a2e167226a8860cbb0cd176a8896a160459ae2b8bb4046ca6e312ae889839a02a985f9374641769ba9a19a19e9d91314d53c958bf46d0310113233c5d8d910109347c678d95343651715d2162ba5e5870933024c8738eb53c26475a3224635c55d1945c5d5714f41843ac55ccf4f46c88fae28482366ba7a5386b86ba1615e2fceb4a4c7)
(k 9 16 0xd708b3bc598a693d0d71de5587385a14e19cb346c3bc5986b86b9663bc1de2cc9922e9ea362b83882ec712cc7313d13d23e27a38a7227a80853a5a6380822cc790991c53d0a70d714e9e97e1de3641c4cf59d2912911724c55c4899e29c8f0959ae08f45c770d740c4f42888b8e259838838a2e8f89593e2a20a75452b1620bb2e41d68f98e9c810f35cc71e41163c90a25618e918d623c41a364cc848771a4116348c70492141047945c31c8b8e29e842c4f4d731c7589e9769483a06ba7a9585d92b53c53d1b09493d5ec18a3e0933ac6ca467786686685d90a458588e24cc4c86394e8caba15326e2265d96231c2c4a30a3226308bc99a1626c88587385c9ae95847c95aa64dc8d9662764dc216b3a56246a986ba36818818999ae33d130bf26e44cef5444ac45c5392b2c42cc759172fc42c7598e2ba1d65b4b39092fcef4a414e404af0c229e5d85da122763acb10c735c15e4ecb11b2b3823cd722e33c6c86c8cf4dc364c70ef22e5da260d740c59d2b1530ae21e958c72cc479469688f87591e35c06b45c6ba5223c45c45caf46c35d370cf2e48b06ba0217e8f86b8eb06342c6b1b206b45cbb085aae67842cd729cc706b23e2fc6c8b119e1e653ca707305d47cbb3bc063a723c83a04430824899179044999172140d7574668f21744104114e45c185712f24681ec490a21051909b90956c19d1b25246455d1710931c22e94ae238824cc717628c31c7109d8d731c792e4b34f445))))
(br 186
(k 9 17 0x5f92b46c638638b7b329e93704d8bf07114b5c53d46c364244cd2ac0f29e98e4dcb30a32e44044047111b22eae8389de47818e678a707d365190d722e236778859d69e87789e8ef0bf13a8b8b31aea984e88baa647845d3d10346445c97a561b27789994722e2749697e8d83bcaea7a2749698eb88539724dc44c35c6c8cf216a788984ea6e13a8097e24e28c53d135344fc206b296f1171d680a821d69788ba6629d190cea8229c6c96508722e53499a3295881a063cc679132bc274eb0cf31c1324ea1619e14f2bca718e2650108095e4646788998e45863845a024cc679462de1135bcef18e6ca5a14125e33d1929e3bd5d0f318644c44c618a35bc31d5d0c72ba28cd715d42c45c4e9d608da5e45cc70ef4dc42c95a7e4cc974f59916442ca094f26e56c5048999e0d74ac9ba6622631c45c9d14e3bc44ccf09d1de9bac213a28c184c71371041cd611722843bc29cc707327451ade14624663aba22e11e6382e4e759c778538c735c974f521)
(br 178
(k 9 16 0x39c8993d0658999d635d2b0999ae33d1327c43c4250b14e4ac5d8859ae1ae1329798608b35c4ca2623625e9685da4e27a4ad3f3acc712f26610146d411414ac4046c8a09764cc53a6e26e274275411371cc63a3214e33c18e5397e1325049994619e8992f4b459c5d8c35350303ac27a8d9ce35c8b08b1ae948859562e52b052d4d14f24658d295e450c58c092bc98947d0b0af9d6948e733c878eb1ae2aca0a360eb47ca78a748d3d06189314646cd704d92675a5663858cc71ae3cc126639d68c826633d192e4558b198e16749d1b11b2c6bc88ca9e81aba2363ac798a593d1ae8f91321e0bf11e47c2ed290a8a564649d3ac8793e0d713909b58c84a8652ca7a1e18653c848a748c14eb190946c2648f93d12b30ca788fa1275847cc329e42467a266385786b94d25e4b51b09914e1ae9c98e2ac4cc31d2b0eb2269693a81ae210b53c116669ce3cc29ab1986282103504cf44c1cea08b191340c40d4f31c31c73a4e2c633293a321132563c831d03216a08cd35c216a0ac223235c93aba0579e649c8b1ae9482bd4f0a789b33c40ca710330d2712b14753c538a793630ce70cf3cc2fc638cf1373cd13028cbf40c979130a731cd74b50d)
(br 210
(k 9 17 0x11f030d1b4054d0c433497a5229a2a68c81deb1b06a7a7ebc95f4f453553063af23bc95a526244f44f53324eb68a3ae225644d696645901842ed3314b4a46ca32228308311763652b0ef266898b081898e1e639d2b19940d010c70bf4a4176af893897a9e27aa983ad4759c89adacc94d16458489859077ac2bc94d29e4f5ad4b40ab17227263a8e4cc8da320ea28e6ca5642c1b23ac3a8b94e45591b2a68f827d3f14f45c2fcc704588353d6d04bd9d53c52c5faf27786b9365843bc9f85e45988b184679321de52c8313f4cd190bf2963bc0eb2659d2329785188b19a6ba56948cc85591729e3ac3ad9922c39d6308b42453c45ceb46c19a45a7e12b23e6191b12b36445c8f90f2ec1cc6ba161323ac4790b48c5384d8a729e6798e0eb4646788da5e172116479ce2163ac424a78eb39c3ad1931c3acab08798e28c244eb0a346cd72cc4ac8794f0f315645858cc348c48d1b12225c0d62c48b2127584584bd431cc8d94f2ecef4f55d09596d1d41aeb68858979d62ba77a56948b10998ea18725e534ef1d642c1deb69ae29e5845da5a948b150c2c2a6a2608d9ce4582e48b33c216b098e29e29e738cb23645c898478b13ad8711b1d60d257891869286639de16642c42ccf0af284ab0cf17729c8b94f0c329e1d68b8a9a66b68c38eb236ae9ae9e85a4af30e1a1272ae8759420f25c9814f4b88b69290b12e54d13d6a51f48435c0b12bc40c791792456d1131ce28c614e42c40f258a425e433c42cd70971767989d9de9489485897628c128cd1228caba116123296779170ab42c1e4859ae1c5290cd4048cac223e23e19e5d8b16844c93316912729e30d1f11333c998992741e44ad690c2808c19214a54d0b10610f294830a020a7b023bc410594a43c93a14e30c4593314759ca7af212945c938cf1ae29677ac225e1293bd3b1ae44d710610f34a5394b50d)
(br 134
(k 8 14 0x67ac228d473424fc9985089990b584b48ea19e3bc9d1620c740c8b89b9ce58446c1652135c2265d9de1ae39d2b5041aeb092b2ba2c25b42c45daba798678d742d290668ea14b3cc668ef4a4176ae9628c8ad94316749c5ad130bc9ae55c778bb276a082fd031ae9591917e578899471572fd2710b22640cc7091a8e40ca315718356cbb0c713aa5ada0e75046bb0228e1de2968b8bf30c738819aeb8a5a1de2c473890976162484cf060cbb39c518999e631c6789390140d630ef2c24644ad034ec2ce3a9ae1862ec3bc8b9e623e6385e4b133c1d4d744d4d)
(br 144
(k 8 12 0x2ba1d60ba778d74ac27d1326e2262829b89b9175bc35c35d1311327d3312742c0bf3bd431d642d2915117e13e99a3e04ea665bc850d71ce85863a3e26e17e999e615623e758f31ae94845885a3e09f47cc328d2b5b433c6b86790b2be638a10ab3ac2c44295e11f46c558b09de4dc638b32ec3ac4eade3ad6f23cef16612e35c8b1092ac35d37075a3e1de7990b4a57b0a118e3bc478778758c32be8b8668eb39d7126e142558e6498cf1761d68b8759ce1ce8588b8ef5043bc2751718445d330ef0c3a9a7385789b45cc30ef0ef4eca748d3d)
(k 9 17 0x3bc819512024ac8c8ad85fa8e2564dd5105f9de4ad295b45a4a8a260bb19e8988991928d4d12b11953431d1350448c8d91712358c6055b0c753429a8b96654451c5351726e5bcaf828cd743d2b0c32c631c1cd0f1230e68d8a89d61e63ac9717912b22ea19767786190b2a211b5e56f17925d3f4f4584669132962362368b8799131d6252274c33bc15c1ccc31ce5989f94b1131deb189dabe6389587b0a5a564cc52d1b1741ec61a521434ac9d0f312b3bc5cc30d4b45c296759ce0f639c63abe398b58a70c714e61852cef2a21e4b32661d69f8a18b31e639d2b05d9d639d1748c45045ceb10f35d770a74fc35c759ce10a3ac5d8a727644cef1171ce35c5448794b3bc664c084eace6398618a7a4a44e8779d69e8c713d2cc5d90314627c4ec2cd2913d31cb7863a06b38758398c70c73ac30c6b8eb4a53d0a70c71e45f90313e4e88192b28c450c323631c1de9ea76059274eb52c1ec6186198e33c8b8b793e898958778778b322e618e708535c4fc779d69e88497e21e40ca30d718e27d130c52d5c42fc45d3d0214bb4f450cc71e628c4f9612362ac3bc798a30a31d64fa529582a2c596f10b4a44f9695ec22c8b8ef13e1884f859d2b09f2fd296751f1270b958c544335291624f8679561b227c7598e2c69e91b4644fc4f51713f08b9d69e90b09f18e87a5222e9d88ca861294ecef04a4eb45c2e44f4c739c2c67393b43c52c9e9de958e60e71d633d3d2a240c2ac73a563bc39c77877a761267598e2ce47c958778519d69e8bf059232668ea18e1662c9610fa47cd90419273bc47c5f8ef3ad2948d5d))))))))
(br 154
(br 42
(br 102
(k 8 17 0x19e07d1ec2e50309f36d33055a4e458c322e216364c70b115a31d410db085916b588598553c56d172821b650433c8b14131c36ca708b27d794dc45c5446d94ea481c54726642c4fac20712c26baa20e25881d4d74a4ad0711f41ae3cc518c75842c91a1631295846391a1c5a90469ae13324c53aa22ec39ca19625c829c6baa227c24cc2ad24e435d292845f45f4a713314ea88a897615a3aa929582ac2ad51236c28c298e29e14e3ac3e93ebca3e0721e60a3184a10a11f5291b21d50d)
(br 92
(k 8 14 0x13e31c3cc9342c1d649a660ab0f32fc898fa1e6469761031de318519e62aca70c3051a2608b3ad1f24c2268188b1de5789d881946538a797e44c7d14223444c8b14d27c27ca32ed511510a893e14f5e4af1f423ea88f2678758c70c72b429d4b0930da22ca31769481ac3e8d111322ceb1861d65d844cbb33c33c9585faf24dd0308b0eb14f40caf14f0ab22c1c4932ec4bc22cab0bb40c22ceb0bb24c9f1510bb53c973bc29c7394658846814caf07b0a65d83698e0a65b84183e8a6678cc9611051313b14b3ac22e53a062ec3ac778c318e8988ba5e358898f30f33ac19d0307986919cbb0670d2938339225f83bd1312f11744cbb0ef2fc8588b9ce2266187799e0ef19e4dd511431ed032c422c29c9128c9d)
(br 192
(k 8 15 0x26e59c5d4b3a560ef4856110f1de688a196714e36c9991f2b445c47c4b94e34417e4e90329c948b24688f84e86a5884e91f0d2418710db03d93a8184e9960e240cb10bf10e4a4f31f440c9986d9674ac8f95aa783e92b22e3bc3bd0d12147c45c8f88f9ce14e47d0f11f21a77ac66187783e84dd79274af0c346c47c4ccbf43417e47cc32ac910819472824e8c7040d4110322cbf05d8489625f8679563e84596e0cf2026d95e15a63a6e2062c68084e8db4cc678d913715658a2e15e46c5583d93a21a4889f18e8f8578a88cf2745bca8962122274d917928e4689c89f47c3648f95a77a260bf15c0e620ca315e21a5385f8ae1248d0a72ac1b6538bf0ee638116578899463984595614e2166c88731c1848d2b436c15c911f4d7)
(br 202
(k 8 18 0xc750c28c588bf4ac2bc678bf45c9d15e31c5f8cf2752716225c57ca144c44d1f04185a4aaa4e45d1323e4ac9d12e22650ade23e55852d2b15a50d29040d3b2bc2845190b19e898d710b25d370d71032763bc3bc5f9d61b65d4d74ac1d661877a762fc2b4d750c17625c5195e27435c874dc1b69b88b16e13a2c4cf18e35c2024b89316228236c6793a8b88b9423bd131cc17e9b9430ab4ac910a10772c41561568996225c488489d63e855893a523643acb11130c730c758f256816483075af25680cc0cc298922f2588ce0ee3447b07b1447d04b95a1ec45847cc329c6916123e4893a4f87789392b36c30ca30c32fc1866d8a328436c7386d9de2c2578b097e4885f9ae0998f63443cc5f88199e36d410d22c21cd0b11f17e36c779864e87944d0d)
(k 9 17 0x808499013044f8a71561375445082850d4045852919e5782e2808ef2a2508a7893a526d88717e4bcbb09d8c2a3e44cab2025546751b1694a4b11891495d42fd610b117136c54493aea1b6978baa7623e9095e1a225e8f85892f1b64ed2b10d2fc5c5552c261840c40575674cc8b09555c46d56944c5245d501095a02c491f2d2226b088b94916e27cb4aaa7593a09f27426e36c2fd0d53c53d7514f1b69795e25655847d4f061ab64ccb0a2e33d7717509d524b0a7610b14e6d8bf0cf25e43c5588189f4cc8f9461566c9ae1ae1569b8a48afaf286829d752848fa4e1760fa958b0aaa35ca1897a3e46ceb0c31b229e07d2bc6b8a794e3ac6189f5446c8ae05714e3aa1a25e2925d82fc77ac2898c4a9617e17ea48c24e8b10ef11709f3bc8fa562fc33c5fac2146364d711f3acab6f49108720210e0a723e43829a26508298cb1ac14243850a263ac7727410e938359d644cbf0bf14e08b2bc274c3284b10752f2418508e21b210e29c758539032bc9d0a12ec21c275135843ac21a4e8bb49cbf0bf14224e40ca70af35d3711317e2dc3b98e46853893a3e13a858d92020e621cb12b419627c8694e274274cf1b213a1ae5f81d4bf4341068689b94e33caf12b17e55a0617e2ac2ac24e5397e868c222629c5f42fd0d30c284869563ad4b08d94e42c678ab06114e3a92e0ee21a46c558868a1275ad25e13a6b4bf2ec13a9b84ea3614e559624884dcdb25256c958878db32c1ccf319b31223658a7613725213a58a9e4bcbb12b21a3bc2bc80897976256868ef58c8f9860af4dc77a424bc6d86197e4e89b8752342069b91b2c44dc94a424bc6d95e2845b84f97e4b85892f0db2741d4bf244484308a112236c589561692fc6d9892c25da4e14213336c5f9226b89594f07325658839a365843bc8d11b244eb1f5a9)))))
(br 58
(br 102
(k 8 13 0x45cab16546c5d5370e716636d290ad13233c8f98e1372cc1168f95a18e3ac8197e11f31c39a8624e1392cd1f1dc36cb792918ea78234b31b626ea78558911dc264c744d7908b95636c2acb30db4dc2cc388ad0d7264c705385395a5044c98e0ad4a4db0a712565595654a463b52b89752de54c2cd37063b4abc8518ad6254f0d70a731ccf18e2fc2b5172925e46b0b2099126569b612215e2987591629cb31cd3d0930bf28c22cb71222ac2bc4dd4f08b31c558488e659893881a9e1cca704595640c1ccdb0a71166395ab084c8af048ae6298598a715e1f477053c8328c4888b87725cb106b93214e598b70a72bc58a561aeb085985595e15e518b72fd0d)
(br 62
(k 8 14 0x16248832c8714f3bc9d09d1226089746c8085fa1a47c434ef0db4ec2984e879a4e3bc558ee4ac32c6d9a21ce2866d84b99612e4cc25d031e69f84593f0db4349153caf04e97e17e558609660ab2fccb0bf21c3cc1ccc12dc47c4e4bb054cbf2754f0e67785b8b106312625cab132244cf0a79b60db33d611a21965f847cf31b61b63cd6107733ca78d14fc2fc6893f23e7795e898588ef03397622c4c97e2cc46caf0b11cc25c9088717e27e578b14a44a446d132025b8bc85fa3e2dc2fcaf1de5242bd012aceb048893284484a711b02c8e66092e09144c3994f1131dc21a9987325233cdb0732fc9095e13225c3ac912acd7)
(k 9 15 0x6788b4dc8b8ef08b0cb2065394115629e2644ac8b11f29ca09461622644e8a092e234594a38cf40d132bc25c558b717e13a2b447c9931c5188f9ce5f87712e51c8b8b722c18e1cd3d23e7784e8a32062acaf3ac344518c70a31a21462acb10a3274af08b28e3bc28d1f22e7590e0d91564583986124c2ac0c46c98e25614e63857206555650a31b644c73057a7a248638730af36c42c4953c9905709214e5785fa36469ae093a16598a112729c1664983b94e578bb12714233c264af04bd272bc30846a7653829e3386110d49c0745b1d63b86b2fc9d0a72065789d1760a242c8b966a791b06b8f31b657a1a0c23cc6787990b19e4c8868bb45c6d88b44c4346b845c85aaa144b306d9663885389d285271d62b86b8bf042cd719e4c84c9d60a6998299161d68b9661765084dcc129c730898eb23e2f833cb31c41d61b2399666b8678bf1ac2fccb1171ae42ca10b125e539564882442b453c8fa7e57a2e0e64b9035049d17612e5888d1228ba2610e24461038a262bc1c4cb0cb1ac2ac8322c24425c7315a15e23e6583088b2fc9d11f31c4ccab3ac1968b92701cd176551311310e3094213a2ec32c49cdb1ce3ccaf29c2fc29caf1b21424b8638d915e568498973042bc5392212e29c8b35c69)))
(br 34
(br 102
(k 8 17 0x1ae1e66785f02996620c4f88b1e439c2cc4d29c2c8538d212628c458e25c8c1086aca10d2062644faca0e4b909714e0db264934a410b35c2cc45a261764f8a72e426445a6e47d510b73047d07388b8e72dc9305b8fa5385e4868f24f8598db0791163692e5885d85daf20d74cc8b9262066c8b10b917931c27d2947c4a5490858c0abe2ed512925cb0a2a2b08611b21613651b0e72c43ccb08a716135c35cb34a45842656525263a561651813cd610d914329d7d0992523cd790f32760d75ac6d932166a797916945d854dc1265784997222e588638af0e65984a4b30b331ca30d926422c6394e15e45c5388b9ce31c6d85989335d4f4f48d0970930184d714e499323989f0730e2071264971ec184830930d60f61ac4991f1c4588a722c2e414e5c91623e418899260e614e4989f5841ec4188b11b22635c930ec1ae43c45ccf1cc5ca5214e25c4198e36831c971a4ad)
(br 92
(k 9 15 0x57af212e2355127a0d65384f8d22c413d1625d91a3884f845c49abe17e27d3309316e3e92e26629858a2e498770298778e2498fa116678234939e640ca72bc42c5392f206638f20cf2bc6388b2645682bd030992cc4845987798615e8194e12e116638cf42c45c27d1327a4845397617611617640d1718633c9708b92e578a72c46d04b84b94e0a740c8b1763684593224ca307791628c3125b9d631c67979077a9e2b69d867a2639c2dc5f9d6116484690eb226978e60bca2649895890a3e13e31d1312f2fc4f489899a565b9d611f3acc31992425445453b3cc970ef2160e625c519e61de33c186778d28983bc7322e47c27a958bf2260d28f92e75b0217e13e13d0ee7796229e4cc4597e3383393344c9084bc348d63d8a32ec52419ecc87944c554b125e2c21e4bf1461475552149c2ae7790d2864ac12f53d512164cc20d270994acbf04caf2554b0a260594ac869460d6226418a89de3d83c8338992fc9093b07928ca740c9d)
(k 9 15 0x4689711f28c4e82dc9d14f31c274bf04998e2751f13d3bceb14f17e3bc126878d916227a4e8bf30c43c75a763986389d0b722e3bc730ef30d1305686b19e0e6588a71b44c84684187b14e3693a5781c47b12924c1845940c251a520c2859162bc8091a0c70e21ccad264d702bc6b0bf16e12e2fceb0cb1b6578ee15e3d8499860bf1ac2fc7714e4593a20c25c638e213a29c791a425c1666092629c24c40446c5b9266089f19e29c990b714e3ac4f9620ae1cc202358bf2640ee6792e0792643d81dd2f0b61e44929c2ca8d85f8b14a453c898d72768692620217e53c9330424c24d290868f28f90105729c4ac49234af0b713e15c44c498b71cc4a48d1822263049714e5d839c5f0a719c338c12fc53a1a2fccb26e1968f8658f34ad270939212ce578cf0af2c53b18307b36c40ccf14739c79a9e18615e7996e10d094b025c54f2bc40c2fc958d130c9f3bc15e978cb10b1325f81c8c31760c665a062820725d9e605d8b16543933c2bc49cdb1790c6678f62d214f1ed793bc116a086788b42c7796e8985d85fa2609f2fd1f04fa3e25e45cb0a262fc5452b16140caf09f0bf13e5d9de13e19cb108993e22c2ecef2dceb2747d)))
(br 102
(k 8 14 0x1ecab0ee0771e4b107927c14cb906d8f25383089c8e25084dc2e5290ab13e48ac20f3545490f629972598a62dc5391636c2dc5787927c15ea79420f328477182bc8208a78b714c5e49b8ee4acb11f4053aea5f4b14341564885398211353c43573081a9e15629a6e19e8f962bc85c8b14ac33c539370615e494ac21562c453a7a0e60d71cc948a70733049314f1ec9c8a79620f62c49f2846d05ca262a25d8638498a11cd3d0a7a7a8f89e97942c0c724cb3142948598d618e6c8949792c426e3d94e1293049f2341645c88f93d2c41b6438b08c327c9e86d89f186bc8588a713e4b8f224c1cc61073284ad)
(br 92
(k 8 18 0x5e414e678d125c4faa219cbb0e414e4faca22c488252522c47d0b207d2c41f4930491625d8c7134244588622b41131e6bc91a13419ea88a71623e89591306312b22e4696213e2c51f15a42ceb1e42ec4cc9719e29c638818588898b12ec949de31c6b8f30b10a67590b17507d0a6bc94933d4f029a26485610b11041955545b96242c53a560972c4ad1b410e2dd4f09706b1deada560e60fa3397e1032c4b093314e30c7b09f0e6568958ef0512fd2f10f1de18e2fc899160c62069987793e3e824cef16e1167590b1e60c65fa9e0f2538a60588f6a78819860799dea784f8c3266898c70bb4dc4cc4897e2981ec6d0a20a22fc910b24582fd0314b3cc40c79a4e5386195abc8a395b07d0c71e45f9d642c1f4cf0a719e2fcf33449d)
(k 9 19 0x2c43acb714f21c3bc5f9861de5393a11a2ac7109d1625782885884989f162368570d72ac28a660578d66585896620c274a11272fc3c91615e38821cbf1661de33c5889717e21cbb0eb0a1274ab18427c184771420a63687113422c4f8398284af27421cbc96235c25d0b0830ef4f4bb1b4c303393e13d2760a64f85730ca78d71650872752710d13d2acb11b419c6104f8f20792746d1ae2694e14e2fc3684f84e98629c3f08d82693a6190e09d30c5989386d29cf311b0ae1ce27c5393a4584e8820572bc30cbb1c40c31b45f93a2c42ec5391b13a9ea2e19612729c8193a14e8684f8e63c91a4881cc930209260aea79422ac29c5596224419629c5f8678bf2ac5b8ef49c3bc7310f0ef40c798db19e9d8618bf16217e4885127c32c798db1dea786589318625c678678678e632c1ccbf10d3bcab0679622fc6593e13e1964591b24e4ccb744c9d0618ef36c30d21045d2b30d2f1031225f8468558b12fc3bc9705597e3bc9f0ef12e27d170ab1e65b853c6893a0775e49133d132ec44c798ef1492269b8588ab30c4844dcdb0af98726e6782dc9d45d1358421a9d9376a436c9d44c7793723e26e3bc798db29c4bd0105333c4dc55962938808124db33c1564f89d0e6779a209124c679ae0b72745883bd1316e24e6586d90330c738899e616236d3b0ec24cd74ac1e64e937087a6e658e71ae1b617627457126434274cf25c2c451c2c46d9764e84ea6e7783bc9d1cd4f0b10b143440c9d0e60e2244ab0ab13a938d72fcaf0931622bc2724595615660844cab162488958cb0e68d853cef05127c738c10b132c27c46ccb2065783449f1de558a78cb0910a22523c93e22cbf0b0a263bcbc9012dc9d3ac7d0398c20ef274678a71ae2bc398c71b4ad))))))
(br 58
(br 178
(br 104
(k 7 12 0x6385053710d5349ea262268589b8af0af47d4f21e08b2263ac610cf2bc24e5785fa3e24e6786784bcbf13f33d412c24651321e4e8fa22633c87849c410fa89903216678a70bb43c9d10331c6344e4c68c687d49c99a060db4e49793d43caf14b09d18e97822c7d49c4789795e75ada09e99e42c9d18e176274eb0db23509)
(br 134
(k 8 12 0x3994625e28c5fa061e69f8c089112e6d8a094918e5388197e1e65b8b111b11b6c54153c33c23ce708193253ac614939c9133440c4889b25e2dc7d040c9b1f4bf1327384e8539226d8678db08b1327395e21609b33c5da922c4cd49c0399326d815cdb244af1561b21b25597e0a724481946057a922ac4986da524c99a09942cc735c0ee67893a6647c5b8579ae31ccf22caf08b1f46396d0cf6042c4cd122122234d750431ca08db1aeaa85a467a6e19e9f8578cf4bc33d270f32dc264c70910912bcd74b513)
(k 9 16 0x13a75a3642c2748f9e61ce3ad2909b2263ac8489214e6b8939491ae9b8538a591353c15e1f4e74fc39c7597e29e4250f1cc3ccab10b0af04da360a32fd0b176669ce13d42c1428f9ce8484f4558a11412b4504574a73342b4bf42cd70a09ae21684a2629209d1a4504ad1395241055d0ad23e669162844ac6690104144c991130594f4ae89b16d27a27a21d5d2844a4bcae2849d6638ae88088089b8a316489b322b84587d080a3635d5d1cc44c3488990e3ac3e93a06919a2c91331c5588c86b94f46c3ac9d226584558c75c42bc758d7049574558ae99a36839c39caf0a335d370730bf24415e2b8bf17666a36048a4e1f4e70bf3ac49ccf27427453853a56264c716308b49cab5250310f19e11a578478d70d71ac8b0c713f2bc4fd2729c4c89c894a5609d2bc558a713f33d3d42429e24ea1ada266348539294248c8c113a8488b1092645384e99e06953d374f4a884588495e3048ca9a2c8608544972747d1330d713323657a9e2de4cc4cca784ea86938d75b449c3488b3ac20649ca70519ae1ae1ae5395e9986ba9e132274eb1272364592223624423cc114e274558bb12909b4cc55a4e09d4a49985da56758fa2564042b83999e2ec6384894e25214e9992f23c1ae9987d1322365395666a9219a50c8c887a562869784f4d72924657710f60422cc087753c35c9113927a4cc2fc6ba5629e9f86b94f4bc284c73ac284538bb13d2aca1a121564a52757453c3044acaf10127a2ba362362fceb0a79232bc4f4eb13325e15e9190f4648f0a792b2bd61035ca71a4c714933423699a2612f44c9f956122272959612aa8484cc959d619e4bd1312b4249d04c9ae0d74aca194f21e668c08cd3ac2747d09d425295c4db)))
(br 170
(br 134
(k 7 13 0x2ecef06925e2fce7206166589ce32c5d8a722e2f25850b244244db0bb1173bc73826d6d143604819ce28c8d8819e6a38959b247d4f14336caf0ef15e3cc6da7627e28e2924894e3022650109942c2642cc91364d7063a822824586d95e11636c8585da824884583ea8220247d8114f2824891a2840ee5f856d4116f53cef1962026d9620fa0b33bcd923e1668582496e4c81e657a023bc49d470f347c638d745d13)
(br 99
(k 7 15 0x45cc094f14f0d745d1f13b12d44cbb11f26426c36cd729c29d6d11f42426c6b88d8eb1468f84248d25e5daba2ba35c89844d71424d908514e2844c829d2d5b4a0a022d61ae539090958e628249d235750b109226171424eb17111314f3ac9d1ae9e849ce71ae45d1f12712f35c8491f29c29c4590913f1ae39a16908a3881897849ae64fc4f50b3ac411032162a847d872e242d0934414e47c47c9d0d742c22e938979d6809395b549)
(k 9 16 0x12f1621d68b8ef05f9de4bc739761de6c8809ae1ae85857857a4e4242ec6d85d858a260e653a9e49c39d091ae47d210d720242c5d93b5253704bcbb3ac524cb17e3cc3ac958af26e2a689a0614917e9f91f22c4bc53829c592fc8482653d45ca492736c48c9788995e2de4f4a99d62a69d8898db23e8488fa921b4ef0eb15745c17e89a8228e48c26d0b23e938a70db08bade7586da1640c1d644da93bc1f56153c44c4ac3bceb2ec539230ef24e6d893a1647d0948417632c6da4e20649c4f4db2bc3bd090db11723e40caf1272fc2563bd6f2ec4f45d9090bb4ad533acd1274574574ef0a722e1b623e8b8b09deae86d89eaba1768b9611de36922075922598db10123e8ba9223e42c35c8b48415d2c429e9093a4582bcf30bf44c1dc8f9d613a4045d9b635d1708b09b13a2c5173bc36c7786d9ae538d22023bc859a21de57457553045a3e44d2104d9de47d490db22635c49d494dc21690ac21621d62c49d3447d042d214f49b8858d914724e4dcbb44c4dc77868aa68fa12478106578a72126885f9221422446d0859224248f02bcd10e736c8b9d61a29390948c16675875a46246c09631ae44d211b6909795c52136c5c5036a46ba4242c6c9662e2364ef12123e368778af3443ac47d2104eae2778a390b40c47c779033445c4d76041716d53d5743ac364ef10b35c35c7788fa56b88b89a28485985c4a71622ec859b62a28182fcae8ae6b815d713bc9153c49c2448f52435c2fd030d72062c5171012924242453d36c3ac84aba29242436c912cc1f41f4eb13d424d132c4f46b859a5e27a7381153d45c4f46b8eb0d74055d0b320636c9d8aea1244c5913b04e8b22ed3d059364544352c0a7a2285daba778758e71de14e6b85892244c848da176a4822cb71092bc1de28673a121b68997635c4244246baee4bca713d56c07d3ada92265890b4842b68493b1d642cd11cd1b)))
(br 134
(k 8 17 0x4acad89b9b63cc77862446d4964cc084ccdb53446c95896a8e56c9f94d12f4cc264cf40c2926d8e71233cc6252d5bc1f4998cf4854f2bc0fad48519495244c8ef2bc36ca11471472bcb10670492bc458971f56d05fa9236c2bc7d5a413aa48af5842855d04ea9213ab0a42179292858ef0af4cc9116f0af51c4886da66a6a4e0be9375253307d33c808d918e14e5195d09153414ea48d9234909ae2660fa29653ca9ada2852d12f2a642c9111a19e3644b49d5a4132678912662354d44c45c5383e853a2e2fc49932404cd)
(br 104
(k 7 12 0xa10732742822a85090331c2cc5089d3ac1646588f142264af0ab0552bc1425044127447962b6842cc71361667589e8b12bc2ab021160732fc44ccf1de0ef534b12745b8a9880a024dd031dea08504412c44ac26e81a82b4961242524af1f423509)
(br 144
(k 7 11 0x36c4b857a3623c558998ab24c1a4c70b0b52216a493d085a7ac0829d3d1de8491a53ca108b3ac9389b0a144c22c538d60a710b1cc6924e47933246938eb29e216898899163bc7d27415e2c99e14d2a2b684aca7aa2d48284694f4b1)
(k 9 17 0x32c266274db2bc458478ef13a6082bc5593a758478ab04795e2754f0ab2169d8859d614e3bc95a4e488c71012160a131c608af1743bc9d0ef3ac1825189986da4e13a8195e11e4dcb353c2ac2bc9d32d6d0488ba132a799a0cf24412223d1954496845867889a160e66b86b99a4ca7a048a3631d3d11b544a700a5a94f48d0398824e8538538a308b0b79ae49ca715c2325390b23c14e8b956488358a727409e9665386699e27a8589d104995248486b85b89914e1b651a3609b0412647313b29c84966166122608cd14609135c8b06b2c4ab13d13d22c4f51708b0911626da321d677877a1247aba188a79a92325346053d040ccb2bc75a922e22162bc36ca73345249d11909d5247d2124c827466a920695c466a7a4684f469057adaa490928405398e2a9421b2a6834a7a5044589e8a14244f42bd6d0b7a7a305092641412646c95e304304a71f419636c8594d292505270991cc5044589944c40c8b88b3ac29c36c7795e3ac818fa4eb3214223c5383bc732cc28c5982dc993351b12b20213228d3d14263aba2c8bc91320225e48c33d1b1534dc42c8d9231d6638b9a26978c4a4657448c738b9a5e8d88da6e6d8cc8978e7162625a90a70cb12252c75ae2508284d7575170a713a0b32c44ea3677a7a2664045c458d990a716614e6b8eb4bc46ccc9894fc50429d712bc44c9d1de9ea560588a76653d13314e0ab2cc53962ae89e9322824ea320a121633c8b8c71de9e8578a723480844d3d2748cac208f36c35c1429d858a9e5794e1842263ac9d22c31d0910926435c2cc2bd6f0a149d9904e9994f5190cf3bc22c42cb31b63bd612452d12f1ce13d2453f0a716240453d1327611935c73a7a6d88ca064dc35c5385996e2025787393a958ef54421c1667584b95e13a9392209d2bc21c2cc9109d2bd2713d19e42cd7045c910a4990f322e13a818ef1d650ada0a745c808cf103234cd5246d))))))
(br 66
(br 178
(k 9 17 0x2ec23c3cc932bc31c3ccaf05905911e4586d82c8be6186188b1acbf0c726c9d09d0eb27c6396e1365586d86d0a48db4f42750b30c4046c8cf40c4f8a4a9e09336c2bc7586d9864e83587940d332b42ec36caf02ed3d2166d9861862bc9f05f89f206999561560bb30c5f9b63080e8db264911a219e2ec558c309d3cc6b88f93f04e93e5f8ab16e7582ec632fc4193e26c3b8af274eb1ae2ad2b0d109d156958af1ae0eb2751322c1329b844caf1764dc9d04e9768d89593722655a0625223605306316468a664e95e11b1ad0109942c274cf04bd2b2748989493e5d8959372262746b9421ae33c3ad4913a559b63e86381649922647c47d491ae1d623e6b91623e31d5d24c4b430c45a9239c7993a1864acbb0bb09f92f24e4e8798931461e65fa3e0af98e3cd3d42c2bc97976759a210b3448999e1a25242fc4bce72ec2667392631c44cd70938d74dca8a161762746155133d032e427eb885d95e19e17e35c4dcb5b0a2165c8ab4ac8b1010499162e45d845a0295aba0858d74ac8b17623623c9319e3684043ccd91762e52b1dc27d490a7af2404b0848c8f86ba56b5875a9e5358509f92953c95ae2132a4835d3d29e52422c808933ad5d0bb1b242cc31792c219e38949504c70638ab5c42ce738cf13750c4ccd7156a88a8aba11b5e4b0a822664dc50445a02a4a06226156141184ad33c9586792b1ac19e35a5215e11656a0211630d0b05791e22c3e822d3722613e30d2b284bb36ccd)
(br 170
(k 8 15 0x9f16e08f2ecaf1b213629e9082288f2422c857a924e82743bd712753d30c2751f1b245cad03094945c13e3bc8f0e66191f08ba36498d92440c348448549274808d9122b68991a218e0872fc6193a1a218e142505132744844ecc723661a161ae0ae8596e0c329e4e95e13a5d8d92020689425d9011745510115e16e34436c978b71ce80889a424e82462a64f95e1de5b93a13a9b84ea368f8129211830399de47c9b94f48445c7793724e484db050a428993a4bc242344a1121122398ba5d8229b23e82bceb1e61d6908688ef30c344c70c339c4f4a482bd3d2a21864e84ea920d122e498d64685455d6545254d08baf627a9ca428f8498a8932274484c31492424bc9e9a224227a68a9e858574251a222e1a27785f877a2642c8b1861deae8e74f44e549057a7a2921de618d12745352d0798d256c8590322c53d5110321d212ecb9)
(k 9 18 0x5c99a172598599462ac1ce668a315643c7312b40c6d85b9a227618c3489e9a26382b46930218e2ad6d06918431c11b5248d5748b89986d91b15631c614f422c8b861534cd4043bc45cdb1ce8b8d71ce1f4778bf1cc15e3e8ae2ac15e2028b8d247894843c8b96622d3d22613348489afa0b353c758973bc1ae958d1226859720fa4a40459de94a423441669988b4f48997227d4d02cc164994a43ad17147344b920247cc711f15e2e45f93d13e48818e2299a22617e35c8b1de5c8459011a41729e83acb94a480a2e0bf334610b92446891a49853c29e909171743588727a2fc0534f54f244af11b07d3cc256738bf23e23c8b073a6e6d88f98e1b64f41169e9e627a73a2e66857873a6645c339d6133334a8845ccd4f431c551172443ea260eb1f4d104f4ef13d13d2cc451ce4a51710322e3bd4f11717e29a898fa27a6383bd3d13d53c9491627a44c4f4bf13d3bcd12e4bb13b1611515f44dc9e92222ccd04d87345c488d10fa5788085449f2724f423d0b4cc6894d0fa898398559173348d826c8d95e3e92911f31c9915108a2162647789d91331c9989d9a216644d174f41e61ec85a7a27e8995153c4848bafa2fa4ec85a5211b3343cc8788da2e9e92316744d4d2e4cf04f44ac8b18e45ccd0d24e49488a1331171669e8beaba534cd0638b34f51316446c990fa244d9)))
(k 9 18 0x15e31c6094e0870e43097621a8081cc8d942588868d112238812146c8b1361dc4b9624343451f2163c81349105c82e50b5f42e922a8846d5128409722c5d8a712b30cb90a146c1424591314e45c730779420e64b9a258805d434639172843c8d15b5011b44342845da9a364344a696214e0af0bb46cd12c44b8c112252424480a1a2e822cb10b124c544a697629cb90498bb13e588971823644d88a3e828c9b8bc98e858be8858b12e55119547c212389b2568484b9051a429b84bcdb5446884dc77af236c9792726e31d7921245d130bf21a1de2fc8da8e28e978c22ba3448d96226ea89760a895ea389597612715c35c29e8195ea3a6e176242a897206156d0d18e53824cef14627c688868a71341d653479af25d829ca310d2ec35cc71843cc46c93176a88574b9236146689628f89b85d9721763983990928c17630a1a0631848498e85846d7114d434a090936422e868a48a0981435bd4048d1370ef5244acb88d142c1f4b1068ada5250112f20626d211b20f6242458830fa8f8228688c22e44886d03ea264ec5ca1a14e1de898a310b36c434bf10e0bf4354123e2084f8732c4226a3873a1621639903040c9f21aa3a4e1862bc7587593e49d1f4859508f9762bc0ee23e56cef20689a1a24e1d6a7a42242a4873921206518508ef2c42bcdb53445ca4893a6e2929585886134425e39d0b4857d1750915c417642c8f8bf24e48a9222e47c16420ae2c08a49723448482e49386151c8f88fb0223e3bc75a120f32fc5b8c725e47c57c9f42d212349d)))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000000040004000000000000000000000000001, 0x100104b0018410010000000000000000000000) :=
(br 154
(br 82
(br 116
(br 115
(k 9 18 0x71126548791722564e43c9421022bc7b8b485593b2ec5a9276842ac8d8af2be5d8549eeb283589345d41054879126b28f723e17650ae216329e3488711b5c5212621c853c53d41594cf032c8b0f72165a8c319e29c7924216a24c6189d94e20e6792209512609541c8d99e6184896a3882ac9305d29c578659ee03b8aa4a8712eca1544236518204cf11b57cbb1561461243c8a94842bca10bf0bf19649c9095224466a2e06ba165b89b94d0328a20a2398814ec1cc3f13b2acbb049d4124246cbb33c659160732ec1cc66a7619aa881cca12bc2ac912b2204a7042c8b33446c434772ec1dccb03ba364dcd70d72ac10e2dcbb0af1c5530cd10d4ec0ca8f9ae1ae9094611b40c504a349cb522440c8b84ccb19aea094f0bb56430c248398ab0972d429caf1532e22acbb1791ae9b85a97290816a908492ec711310492ec812b21561242ad7114f2b25c5175046905a8812a215628d41224b882ac5c440a7633453a362426185d996236678225411962b4538144bb4853703b9ae33c448ad54c8b0d723611b22d31071544505531512e4930c43121a48b057ad2818b310211b29c8fae219a8b86682ac8b2ec2ecaf4844845c96a50a7a10b23e5d88390b0515732ec67a3e399170ac8aca9e0faa097629c23e6b96a45d370970971ee9988ba0e1868190b26e0d29888ba5e4ac29c998bf1961466186196a8f9561161766b83da2e23e23e9593f0bb27c49c7717e658578a116a13b1dc9117e1a4c30bb1123125499e86a0204a9765385d85d8b929d030a747c15a137284b889ba625d94119e8d91623e15640c9d94d1669592330c16e8f8919861869592740427c598568d70832ec20c5999e4593342c2cc8d846d7114b4049c86b91b504c30cd4dc204b945cd9)
(br 109
(k 9 18 0xbb284285332161131134cd7311b26e8190b4842fc40c5a8b0942858859e22bc3c43c4b5216538348a08e21265082fd0b3c45849c9230973c48594e12841a6646c9292321a42ca10a14dc35cf11232165f89ca0e244bb59428245c8990d07d5843caca67850853861aae8593b2062bc2bc8597e0bf42ccb0a71de9988d91321623642d0724c25418c7b11624c1dc3e81ca0e2e8710b20961c4a99225d8b285da7609944c4dc86aca494af09ba36484a793124a0828999667aa21322d48985a9471331a65785096e5382bc8b90329c899960d22ac0d2819e204928446c86aa22ac21a188691440f424a82077a768d9e23e8838a12261211a53b0ef24c41c6ba065a84ecef1ae4597610e2ca5d840c8722e264bf14d55c1ae5a9960bb142ab8cb2dd0b01dc9922eb988b17324c2653b0bb1132bc3eaca0fa2828991732c2443c92129ccf22429c17690a6e24e20690a0e0d71a6bb9591d6342564909414dc4dc7345c26e5daa605fa062853742c2fc2acb89761325385f88b15e24c9d8579862ae40c3bd3b2ec691611ae4eca0aca2e6122b2865a7649c9899e24e4ec1565d8892bca146d3d083a424cc2ec29cd720e1ae618cb40c1e2918cb26e85855d0b4ac17e4aceb21686828253cbb0f20bb2bca91f4598505651326785b8d727e4589999615e61a2604994333c163594cf44caf20625c15e5644b8b294144cab32c598498d72fc25c4e4788bf2bcc345d01)
(br 133
(k 9 15 0x5a9b2698b3206126758334d93dc35c899761a6838224a713d0b914e2656916a6b86ba0e8f89991b0bb22c25c47d0712f276539a62cc5f0a71ee1d6668b34fc45c29d1f11f17ccb35d3b29c599571131ee45cd90d71dc09e508b30a135c34c6b8bb3652f0bb0d34dc5192347c45c0ae27a4089e4cd4f32c364659014fc1762284b8bb1f4538a30810d22241f4a1117364d31321332ecd717c5045382853b5445d81f4cb14e22c890d740434c658d724a6c93e5b814616c3b9521373ad03099244599565f81969fa2e15a4bcb712f08393d2869f8912028b94e16a2ec6c9ae25627a5d8d90bb48c5684b8ee41c2ec2ad2329d1f1172763c44c4a8898a763c52b0c62761b28b8d315735d611012b418c9d91741c9f0770770f145d0309727c40c538c62acbf30c23e4f88fa022028b8810bf11f404a911723e72828299a2e26e30d1b24610648c61a3e176898ee23613e518a28d72264b90107d2665d99609113222d3d11f544544a0aca1764480c32ed5955c2a43c4bb0bb2fca7ac635c30ce50928bb20c9ea760bb4ed131dc0ee5481f4ab28c39844976658244bb14632c54a0218823692937262a08f102ed1f3c5851ca0890ee788aca62d4861844a3e49cc28c2a2e808919270a0a2656cab859a868b834d174dd610670e634c6589714622c3c4449762e54f080932504ad364cf)
(k 9 15 0xada062fc27c3ac5d8ee17634c8694e8f8b70a70a747cef0a720215657cbb2768384f88f94e6c8ac96509746c7885845986ba429e89e90728458ca39e253822cd70a727a3c50340416127a9f9ae4bc46c7709740c2e51f0771014f4a710327c579b227a2265586b88f93d15e6986b8f732c32ceb2242ac65844cab1667b8c34040e69e8890d31d627cb511f22c8094e01148132d611860735841cd412726989d8d71a608b34c7b8a144c35d011de558508d72e435c699e26c96e8b84e5230919762bce50409ca30c4c8579528982a5132468692513b15e41cd30a946c13b41d2315e32c899ee0d732c4591b27e4cd1313b15e7b8971161ee91849a360892bc7b88b58cab0459ca3344b89c95e618b08912823c4d345c23e30c9388f976838778a746c3bc1f412a61a720bb30d0141d2309789f47c204450b71464c8448992bc1068f9861ae41c7b926898cb0ab0579569e86185ca26498b18c346c4f44f53b34c30ccb0810e40ae244ab05732c44c9f22424c618cb405170c412e2bc30c599a62ec0b6282204ab1864c8cb176918a0a66156132978c3495130ef0af14e9785991350461a3627a4dc1ae46c8994f2057113d28249c2054f26e44c204c35849c82ac469650459ae6189f5849c9221332cc494c33c412e8993740517364cf))))
(br 120
(br 121
(br 108
(k 7 13 0x494871465c825454ca322c9288593229ccf0d32b257a6e35c4f83ba3e10f52cb312745c5388b91f5642845994f1ae2a692846a3e4396e17228c29c87917254bb1170a349cac90f30c145145404a722e49426e53a625d8358a1286618d71590a747ca192509f14698972978879170bb47c20cc3044a3e5b85b9ae0ba184508812cc12a308a14c4cd)
(br 156
(k 7 11 0x29d1714f1c68788d45ca892f0775941129083b97e0cf1dd2f40c711422e47183aa9e24a2a2a79124f8309668f82fd1f2b629ea89271c695838c6ba8e56c38d511514cc4bcbb1690ea08b514890bf5451f12d12f47ccf4342fc518cf2ec288cf16e11f29ca7b121165a9121426188fab20c32bc488bb08b9222bcbf1a42ca8b85fa3e286618cf26501)
(k 9 16 0x21638c4c4bb23e1c66689d1ae2bc5f8b29011c613a404bf56445c5f85f96505f8fa4e83a99aac81dc4f8911d4808bb13a618e20751c6b489d2dc17e5d85d87b29c17e25e5d94e15e24a5d84f94547d171a415e668d711f2dc8b11f0670932d4cf033a3e5d85381dc67146a79451ae5f8ad890a3e11629d0d2dd8908f93e08b26e668a7242284b713335c2dccf16a409120af090b125d8cd16a4485792d58498847c896a4388225690bb6a4719422caac89229e28e4fc678c321e2c69788790b53d51163143404a78e319eb892710b0bf16e254668b347c644334891428689d89790b53cad897a5648c93a0212f23e2cc33d0311f6455114292b1219a38c618cf08f97e33c43ce36a413a5f88587133c61a1a23e09547cbf057a3e49ce308facaa7b2215147c6185f95e2dc53ccf24649d015644dc8b885a5619e0ee0eec897e13a22cb71668f89d85f8b747c598a14942fc578224bf3aca28cf11f19e6b88187130c50a1ab49321061dc5d8890989765786b96a2025982dc8ba0228a4c50b1122c653c98a4a24a4c4bb0bb2164ccb2a1e09d4c4e32fc2fc6b8b305f93aa186b91f0fa4484ea1a4c422c22c3eb1223e4ca026795214b0baa6224cbf10e28c9d0a90ee22c21e5f8b711610f2fc45a3e13e538b30bf22e4cc7708738c9d56428c549251160ca1dc23e418932fc518872756909313a3224345948b03baca28d035a4b0921166308868aca3e1ae2ae1061f51f09924cbf15928c2ca35c6521c9d0ab93b2b24eac21ae21c27c2ec8b9255a45a8a92fc51892a5e4484e92523e9082649292b0994356908b1251ae3b9611a42c234a422cc6112325619e9291f0d723e5f84486111a8683b88f92b2fd2f11f27d516a4b9)))
(br 109
(k 9 18 0x1ae49d6113b404404e31513bc7a88685da4620287a9e21e38c2fd0b20250449ca74ac3bc5388d90f2ca5d88d90f2a271a4a0a7216286c88539173d4869650e44585388b19a286578b713a11b50c85885a565d8e31a419c5447d16562434a4a2162365d845d0d16549451d2b11759c4846792b35da950429c7190b07b09590b174929763488b8a7262494b7125544a10928b288593a1763aa2e1c659427c9d30c691c56905d90f0712fc638b74042fc30c30d010fa2165a8e23a8718939170fa5f85f8ee19c5b8a7275590a114721e2caa79c633d1726e4bc959232a62a68793f4045c4a7925286998b2a162561ae8094f286202274bea1a112275255041c643d0d04ea1a8084e8912162ca404679a943d37063a02a1ab21d62366b94f10f5644ad0b0d72b221e5f8aca6e0c3664ef10f3326782485d6a50d54428e8d90f0678b19c686ace1c61c6a8a5609da5687a02256256808f542c40c929270b310125686a461c654480a1ea7b1221622e28e86a8649c45c3a82bccf35d3710d43c14eb282fd6520c594b19c69288589d15e216a88d490d51d2b5a49908193a3d44985f84e8a79eaa3844a4a28e989762c243c2750b262b788d8bb24e17e8783e912718ac895b52225330b510622e274718a1a16224bf59422c35c2bd372741ae44aca2829899e0cf16e8b898a1e0d2176418b309da2e256638348c753c7d05b8af45d410d716e45838ccf265a906b90f53d890578f545c999212625fa02548818595032669292b20221a0ce5452b0a3a4e92863901176a7a1e28e405210a194e21a448598a794e35c4ecb71032fc206bf97315e63a0218e29c30d2b0b32565dade1a61a65fa66099224cf0b09ae0bb404c2a862fd6545d39)
(br 103
(k 9 21 0x36456c8087aa1e71933055d0f0a94c4e324e48477a960c341c779562664848f899a1e5d838d5b2621c69b8d946c12a31d0710d3bc8d9a62e6057a725445c8cd28a8f9560a73645ca620a91b229d3120ea594f06b14b43ca3a8629e48453c5aa3e1122e5250d94c4bb2368182650108b0c74049d8ea8f8994049510227241818e9c9322055912228a564bb17215e548224bb1522e49f41cb891b2c616353c55c31c439761764bc771168f88fab62b60ce8f94e29e2022e51f4c4514a78b990129ec590d41d0309f1721b25c4913bc584126548c750c9886c8f52cc538ab91b38c1dc57ace04e90e5d89504aa7651a3e20e20c364b31c629c54c9522d0f48c08094e0a0a86b0830a0247c953646704b86b0ced084ea5e48421e38ab25c88105c495106564185613645d06708d24c9191b1392ac4bcd309993e34c818ab1748914323e35c5f8ab10d46c4bc6b84ea422fcbb0d92cca90d708308d224bb0812cc2e4d32dc48c404a09662ca3341ad590572822ccbf14125503047d032ad2f1250ef4bc3bc839671dc7a85987712e5f85399a61892991112699328b853c5491f2625d82ec35887236389722642a49104dd172cc2ed1f3644345a4544acb0a2e51f10d2a23128f845d1f5a42a28fab2b3820cb4a3e14686ab61c6b09310871321dc5454f08345cd90339062ec6c88f9eaa1ac609938c6c81325ad9130aac8a89724c4264d910312a2d64c94513f5756947c4dc4dcf5584644365592620b9262b49ea2b2b0a868781162d8cc8ee11f1dc22c5b56499031c89624389590c27a831051499282d48a0b122829895228610e1dc4584aa2e264b311747c20c8fa9e30cd94050b)
(k 9 15 0xc72644e88084ad031dc4e4e32845c88190729c27c41c8309929c5999a13a1071c50148409f2e50728c564719de0b9184978cd13a0f519a4845fa8e53897866a8e2fd6517117e2e4669212b24e53306ba563d4819b20d943cb18d914220cef14e47cbb147266364c31470d347d070619632ec2766c9a61768f88fa6626e15ea386c92f2ec2c65dab64cd1b35c14e9983593a1a66b8b33acb70c313b13b30ca19ae17e81a028b841c4c52b0be1534044c4aea8e8f98e2e45988088f8c751c548912565f8504bf20e71858cbf0bf3ac4ac75a3e5d828c75a0e20c3d4bf04c8a751c2fc4c8a729e8089f38c87847cc72ecb70bb0f52848fa3e285691413d4892b21426c8419325b863899063ad22652f4ac598bf172698a392f07a94e4f829a63a5e206a395714649d2b28609198e979c60ac98e2eca19472569785f1611512e49f41c1c42b68193220620c45c9f2e45997e0389c64ed310ab9514bc5fa5650d0f30d0b))))
(br 128
(br 108
(k 9 16 0x15738c33889a4e2d640c8998e09f38c53a5e18e29d1f0538879666388f9564dc31c40d231760952ac5990f30d2f041a46938f70b31761374bc1ae979560eea985998e4c8658910ea07731c791066184ca9e8999e04c99e9190f2dc0ab47cbb02ad1f27a5d87b16e539410ac97648c8b06b8a71231dd7304aa3e958e327a618598aca3e938458e313131c4ac2cc6b89da56a984a8ca0f24e83d9c66185b94e879ce1752b21531cd6f05496e2cc0caaf9762744acc35142ed370951662b229cbb19655a3e13d32c29cbb15930d270cb1321162bc59986196a7a26798898d721e3d43b8970cabc87301957944cc733c2ac4bcb70558732cc4b89713221d130612ccc733c4fa8232c15cbb0bb53c33c87848c6b99e43cb70cf53c19e4190f08956443976458264d74cc18e52d1307749c2dd2b0bca5a8f831d592c28789784c89725e878cb16e7198685815e1ae2a43cc971665b99639c1ae9384f9660ce4194b2066193a2ec52ccf06199639c3dc798831865b8cf1761031611dcc306711f22c4bca70671166797612f2ce5d9ae0ee25c35c8b23e5ba8a3285b852cb311f19e5b8e717d11357cbb5141ac29695a8a6187987998639c3dccf0f31ce5dade16e3dc13e2bd433cc67ac21762bd371cc3cc8f820c449521132bcd71165b8e7058cd74bc79819ce71e6579760612dcb306ba5e25e5388b12e2068f88f95e618898b390b2963582446b15265829c3988b244584752cc9b89d85da2652cd712326e8f99e5582ad1f11f30c2268590326e3585d91350c1ac61a5603a8611cc950611ac27a2b45b8e60e6b09271e41d41ac670f24985b8939ce4389e9271ecb303c86b33ca7089a166581ecc3116224d731d17)
(br 84
(br 196
(k 8 15 0x10e6385d93b1ae6d836c9d1c665889851a4636c6599e21a1ae4ea1621607b2ac690d71b61c64345b99e968578691ce42c32c7185594b196898898cf10e274db1ce27e18e938d719e85a5a3ea821b621a6b86d9967986d854cdb44c0ab19eb0a5a8580732dc4b88736c6b85799e19e638faa788a10b2ac38c4ac38d1323e7992308793a38cdb0e31ecbf0d716636c3e98e2260ee4b46b93b24e5580ee968b344c9398e0fa21e49caf0ee7181f565434cf26436c8991f15e0ce15e679ae47c8390d1ce21a859570e7504879ae19e3986d93a5b88f8799ae42c878bb2cc5047986d9c633c5050d32c8b10312643c5f81f8505132763b8919266782245588b0e6434cf32c35c42c3d9967985f89095641c1f41dd272767182cc8731c1950d39cb5)
(br 156
(k 8 13 0x13312122c5a85f93216e18e6da2e17e798a28a298e2b6558a296638ccf0458d216e35c63a2e2d42fc9908b92f264cf0b38b745d410b286958496863a5621e89854d132864ad41117484db1ac2427987996e3499616e5a8bb07196e5f8c702b9531654bc991a12d42ac4ca2e67865889883ac25e4a2893afa67a8222e25e47da11172825f85f92f1a42ac534c7484e71614bca9830a46bc96b29e22c4eca7a1e484998595132768b9b6b986585a9ce26639cbf0899273cc879c60cb0af1ee5596e2fd170e731c22e638e31061325f88b94108b44c909966d8558e317924ea08b0a2e1325050d33d47)
(br 212
(k 9 15 0x57a260d65d9ae31c32cf70b3196958594cb1669d883913484898ab32c4bce31d625e2dc879ae16e988bb0eb15625aa093310345cbf42c42d230990661ee2dd331132424cc8b9ae10b2dcb309938c5783e83e9ee2e235c1dc6922c5f9961965a82fd172665d9e608b2665d86ba2e0f531cb313111235cb50b50d753c9996e25648c8ba822e21c6434799451563e8a289d21a459411452e68b99628245c45c38d335cc5ccb528e4c4bf39c0651ac8b10e27444c8910622645c55c99a1e2663595745ca0b3e21e4854f1330fa17128a3ea9e505731130fa20c6ba625d88b8d70b7504b30599211ae3089988b9ea359312fc38c514718fa2aca083e89d0ab35c274b3043d452762bca0ac24f458445a2635a2e658274418ab1c65f87d0f51ae5993213221e48c7d2421ae41d1711309ba8a4ac89a2e3598e6d8b083e8d728a4c425a818b544d4111310d1ae28a26eb182fa2614532c5796eb2a82484c08c0a768b82768ba8a48429ea2a3e166638e3045061595135c45044354f06b44c85838d4529e14f2bc718fa17e89aca4ec48c0b63587742d81264cf)
(k 9 18 0x2fd2b42c919320cf48d4f0db1329988797314f28a4ca2e4c453c5ad230cf29e8985148996e48c79a6621e5a8b982dd3309d43cd71472e6b185583596e1565f8cf1435153f0a19134fc50d4f28a0fa6b98e8bae215609344c22643503286b299e32c24e678b9aca4c5230af10724e4cc13a8994f32c5996e19e498b1a060bb44c8b45c06b6451316542cb0a5a19d2ca2a633d2d11632d13093206858578a2996116818a2a6633a40d6345cdb045a160fa22c9e8bf1662e66ba2e0fa838b28bf434e75042dd2d25e4cc9513221cc710718e6b86b9062ccdb0839b62d4cb1410439b64c8b52fc32c1947a8bf36c3066da9e116b88b548416e5146b89f4b50d032c5f0992fcab49c2ad1f01f50715e3dc9b8c72620d25f8b99326d86d996918818ab07e05ba3e55a6611620e5596a50448c1ae3896a38c3e88b21ce701dc7d0d620cb71c62cc5a84c92311f13a1323096e2d44cce32fc0329ae3596e2d4418b322c2341946903e93aa79331331dc5f8459c62d4cb3cc49c22691863a3e2d490ae212653c3912222606b44c818e34bc40d0b0b2a268682d85fa062bd2717322641d2326427eb2898a462caa28918b2a16246738af20e9381f45846b09538c43a2642c24c53c95116868458871c6939474b54133d79))))
(br 76
(br 103
(k 8 17 0xb512e1231868387b9b61f4a893f2bc59a261468589e8b32f28183953d09e9ca7aa4e13f54d1f2ac15ea08570e627e49c4591f2ac36d5116623ec09794dc15672a8a18628c1b68990321e1414e459a465787292e3025a9c615e12f2bcdb11628d0d0db2262cc5c44e4b88f228c30a1a1272de3951329ecc89187321a6655328a2a20db2bd794dd2d0af0499b64b481861896a26838fa50c56489a1625a878919130794b50d17315a59887b020a72bcc08599268b88190715942ca7859a268f89691f49cc7)
(k 9 19 0x772bc308e51171e64e8799460ab0c48ee24c9d2062444ba1621a0c251825d0d27426e518358631460d633897275031472542747a96613a434274274a28eb40c328ee25c9103ba1a2744b95e7985586348c3f15e8183711319c8793a0f627886a721561e8bc8c203ba72579031e42744b44ea1a48c2b2868f210d1dc8995e06127443aa67586b88689d4bc44ca2a561992751712b38c9736cbf045cd71c65b8435031427996a04b8ad11f1e5792b214224c54d2d6642fc9590f6050b27214e2bc5089c8a294250c50d590fa22e6b81168b9ae25e508b28450f63eb321e845d812741d41d51310327449891897206538f213940cb2853d1716f4ad4510d3ac44c819ae113434508d76246136cc7103087a5644cc71032fc43cd712b41c52c1849e95713a38d4121e9388697928a31cc095947c29c3b854d1f16f2ae40c6049ca3eac887a160f622d2702da4e8998e21a5f81dcbf14e2dc47cc724e7589c8af15749c2bca707912a8381dcaf1065b84e97e71a46256434818246579034bc4b95f0972fc5b8819ae89814686ae617e2bd2b27a0be6384b83d98e71a1e22648c272564c743c4bc9d12328a5fa0e6d8a392f12735c4b495a1a31616a2450d07354ca285993a8f9e614729a52cb1a061654e48398e13931d6f08f98e398af8a0ab64e841cc713aa288f86dade13aa288393d31d591392ca5650d45cc3))
(br 68
(k 9 16 0x4585584e88998e4ccb717e8b88b840d0b25e6796a0c5a062be8994345c33c8ba8215e2dd3336c26e459e616a24643ca9a3e2ac22d070b538c2bc5b94e0a1a0e38c539766d88f90b1272d42d4e3085ad63e891a8214341c9194f24e52c9ba2e19e0f66d94e6384351729e24eb388ba3e24ea085aa6616745c9089ba3e5397ecf845c658758ad996af94d16f4ece70a79210ce5d832a90a86538cb22e10f1569192f22e29e6381ea5d96e898898cb22e31caf1f45f9b61962fc49d173cc22c0fab595e29c0faa791f12729cc7081a464354111315e49c818cb45c0ce1e88694322c8f9760e6226a58bb20623e4352709d9cec096a67ae619e7189d13e1cc518cf10d4bcdb0db16e27c679ae0e633ccb09d07a5782acbf19609d54440c6136c48c9390d39c2ce4352d33d410cf071976a786d84f93a24ea09ae0cf48c44cdb21663833cbb0cf31c2565593b0a30ce679ce1ae798db5ac39c638f31c6659161962ac5f86b96e0ab59c3e8d71c6678544c099e868558878e72265b8738ce15e19ccf12707d29e918f663822cd721a7996a0af48c21c558e30cf434e718e2462428196113b434959b61514ac2ed610a14f44353b13d35c13a86a3e1c64ec2d4cf53d0b09d0af47c71836d2328e47c9592f434f329d890ab0ab32c5142d4a08899611168b91f2accf08199e868918b196a718868ab0869162bcb711f19e4bcbb0bb4cc1a45397e0fa2ed170a99165a9e611f16b1652d427d1744c2268394348c458a70a5a5e7199e63822e6b91f2ac14e67851976868cb1c622e1768689f2fc2d4af8af30e16aa794112745cc739c2c2a7835c458cf31c2cea294329e2b4bb2b22bd170bb0bb1a5330af072a2e184c711715e8692129c58c918898cf0b745c2fd0d1854136d39)
(k 9 15 0xb51862bc9b8b8844d0723e10724d2330c60d0b16a22c2426d94e63845cc307998631c390c30bb0b531c391ee738bc9b608b31c1c85216a29a16e798e738c1ee7992f4340c26195610e6382a86108b30cdb62412661843cc31e6458ad1962dc39c39cc71ee45c6b82e9b604a39ce50619c61165e4db15438cf32ec31c7982aafa2acaf061434694e42fc2fc2fcdb1a4274c319e16a288578f30398ba28a6594e14e22e5f9b614526e274f3166458658f32d41ac3ba1ab988697e12722e5f93a15e9e818c8ba8a83827d3b54cc309397e25c1dc2ac670672bc2e94e12e29c799761ce4585147309319613e338af14e4e84a88b1ca5585f8af434c31a41c4186a98b51cc1749b8ca6785785a8cb33c738679b624e0a747cf319e1ce3cd17086a2e6d97e0ee2fc6d966097aa648c7329649c28a1d47314e15d6f2c20a740c5991f03127c2063a9171e65f8538d24e9863cab216a246619130bf18619617e348ca14345c958b1a266d857d1f22679a8a0a31592bc45cf70b329c45c3b976798619ae25e3b8a330c22cbb14e15f1dccb13e0ae599ce18643c7b8d71461ee39c9792b2ec29ccb0af45cdb43443c898b523e45ccf0cf06199e18679857a2e4a85783dcbb19e309b60f32ec658cf02e9766d94e2d42d4b30bb22cab4e491)))))
(br 108
(br 115
(k 9 14 0x10229ccd18e8b8618822e5590c31845657912527ab48a11250b1a3e50c9294256456579044a4a6748103c8410c292ad2d084ac8f8cd284bc8bcab2b887792b26e1450d6bc833ca31860a94f48b35c2ac61a5617612a61a868d82251b4944949594f12516667a1627a4dc20d431433bc0934bcbb1863340ee618bb15e929ae12b26e2c93d2cd175042cc0812ccb91562bc1acbb56421e798cf1852b281a9e35d6333481a7a53c48d3711b4944aca7866a4a8589d94f43c43c43cbb0bb46d1f22c1724bcf31790bb2051b0a148c17440a060cd2b25d8b3244a704ed0f16346c6b88da3e9e84ed3d4ac5652530d5109f0cf184458a0a5617642c31c5d89f22c2eca710320c40d2515e91831cb191627e41a3e12a24c2e2342a099a23e4dcb39761266391608a2e422cb70ab4dc6794e1762b4418f74951b05392311f4ad1b1c66184585b8c30f62b4b598e53c92848cc32e42765c8499433cca70f314e0ea6197107b534e343d31)
(br 121
(k 9 15 0x959612442dc6b83999e2bd1308f8ab2458109291f2ac186264ab44c3dc4f8b70992bce317250850c30c35a1e44c24e5391712730cb30afa1e4cd2558412350c92ac24dc30ca1af2206204558b090f2a642c652cc910c347c1025145ca3e2962969b840a3e858a18b313d30c8f8b945c0c345c928409664dd6123e224154b943d8156414e274329661162bc5990b15627ccb0ef1665d8ac90b21e46c8988fa566184e85989d20c4f88f87796e35c5993233a44c54d3d065a0613d3d4d749413e8f90b53c23647c878bb54cb30b323eae821d0b0b9a3644d5310b27d7922c5108191629c2c99a29d031462ecb910b22cb3266161226879861253bc618f76742668d90b35c0ce538c307925c564a309794e33427cc325a2c8af85db0a2e41729e88319c96881ab245865492abe4cc8947c4c90223e29c9786b8cd2768d86693230c2767b91f42c47c47d0b53c30c40d3d25e8785c8cb1764945b8c344ca15444bc3bc5492e20c4bc3485d8938bb19c49a3616632c7b2065383c88792f1ee47ca727c20c5387189293a2e50f53c15e25d131de5644f90354c47c91853a3627a3dc2ed1312a2ac8182ec6946c3bc6b88da3e236418af66c8d07ba3653c898af19e5655307b9c64f9162b21524b8611751062848b42c12e2ac25ce3172ac85b9591cc47c8793e0b344c9794515646c3989f19c1c6878d714744d4330d31)
(br 133
(k 8 16 0x898a385984c52b1ae22e7a98e1ae5d8e35045084caa297822d3109924a6b91747c22c49487ac22645c93335c7186395a10e5988b8b31ae20d4f11726e9f845c511ae4dc9f0b314f35c8b0d31c6256598d7265411250d72462ec8b4c4508264398a313a1ae4096639443c7b8bb22c1664ca66a896e1ae2de8f843c674941561c64a8b34bc13a8b93ea0871871a82bc828c9f21e33489ac21612043951323e245590b70a331c19c659ae18e4ac284750ee1427193e2ad3130c26e65845840986b0812287ac2394b30b912243ca2a3e26e4943d4928ae94b27e8994f5fc3dc7a82a4255172ec63a260a9494cb14b106a1ac6a081dc282598bb2444b87911a308832b22b213e3394114612e3d43b9966188f92311f20c334bb22d3108daf20458a2bca3e58447cf52264cc14f22c6b9661164f8994944953107aa6244cc3544cf)
(k 9 17 0x27e898394f71de4084f88d2842c20c28991f4e49eae213d2045981accb12b13e598b189e966419ee1672ec2ed133bc4dc2ec55a2652c2cd331a627a4dd1b08b0f621c9d0a91162ec278698bb0bb44c8719a409aea08176ac853a5e23e4fa061ca5b8af27e23e20c538719322b24c4c70a732c32c6716e87838d3149c1dc43c9798e2dd1311328207728444d6105912f3d44fd6111b4f45da826b889ab209156427a2ca8281a2e61844d79236062d592a68fa060d62ac564b7a4a2ec61a2627a56c9ba36a88818c30ad1ee8d8b9a2612212289a4a53d3102b49c8bc8c23582ccab26e6b8559862fa31d5b0d727a8d8bc94f126494619768989e9ee0bb1731ea44a2653c9b88da7a4c4929dea080b2a096127aa09662651329e226a1861a620c2264236a09de1de988494b30ab083564b095144c989eeb185e5512866049894139414f54430d3d2cc564ab9714c42cc3bd3d0b318ea7893996a0a0607334c5d85c8cb28a54c63a068f8244b08b30830b3106558bb5051319629c6051f2869c84bcb32262ce44c2cd814942e51f1612e2a18654a711618646d714c50f48c4942ee594619135843dc449962641753d26e11a779135844c8619960ae4492209f12530d6168462d1f0b313e2345845b8cb1324084116130c5cb02ac844cb8ac2308778f50cd0bb44c618cb50c44c32c56a869e89785591b26e9e84aac226e66820c57ac22ad1335c2ac2ac578d620c459230d7030ac2899761162c27b9961ae32cc359c4f415620d6125427cf707a92a2367bac612a1ee898b08d6bf8cd0cd2c6209392cd4145ccf))))
(br 144
(br 92
(k 9 16 0xb51461cc3e8490639463286218416a5e44e844a9a11229d3b39c1ca738d74f4274b70999ae23e07b35d3d45c06147cd742c45c39c7790b4ed0360420c738b725e7a85d93d13a0f522ead90313155cbf15b1ea116819a615d3d4939314bc4f4184890ca1523b8309266b9e61085b8bb09d1c42ec778d72725584f4c32b4274176b083949d15a1de5da7a2064e4a730c27435c5fa7a8587590b1a644a2e0fa1765d91731c5f8f61ae538449060f64984988b93b1ecc307b106394ab0a72dce70d7027c7b35c1ccb72742ac8908b24c1864e94e12e2b4448a716e6981dc9713e5d8a184e8b70f69e91f10342c3ac890d31d653817c611ca2741ed252ecbf3cc6904f5172ec3ac35c2d53d0b5544309767384f869a3e3526b9e61e61865683988b2dca708702a8ee31c890891522f86b93e10e2b85a8d615a53820c92873b0e8f94f4f42b4c08b0a5a5a46142c8113d15222446c2cc409060bb206d093e09d30c21cb51794ccf30870bf274449ae108b1a721ae12e408832dc1a631c408498c2d095a0e4cf0e709717624cf30188fa5182fcbb2162165b84948394342ce72243cc698738a19e620685af21a65ba660538f22165a897176394bf0a70772ecc30799867aaa21520c7176448e267844d632162061ea6190b2ec30c8311f09f30c5d933051a1610355c858e25f9e618639c859ca0c31632d4710713cccf27559)
(br 84
(k 9 15 0x1e65d8fa21616a5049991b35c9c86b9ee0b51c445896a6617e8b9412ec1767a9030bb20e7391f11323e35cf306b90e23e226a39563cd0b0bb18e49af21ae2822828daf2322116bc94f1025852d33c6105595e4dc2fc8f8219ae1763ccaf1f449431c558799ae3e9ee0b719e798518b735c42cc710709ba826b94f2ec6110b13b3dcb505a9332826b86396141cac8a397953c45c2044fa163cd134b419e42d071ee102a794310b17954d1f0bb15e47c7ba6e0ab2826b91311f26e65a5a458798c70c717632c459b61ee47ce73d4890f30798ab2fc7d0bb1ae6384b99e1561ae498971e6308328a08798ca6b89f0f348c17ca09071ae47cbb0d71e623e85aae5b836c3b86da0e5d8831ec1ae6d839d3b10b2dcb892309f17e6d8fa33c5a41f5b514f11f16635d252263d5a945c1f41f4624858ca929e61ee0591dccf13747c8b32c9d0eb0bf42c1165d84c4bb2fce704197e6d89b891a761169899e1b642c8b1ac4a84cc818d6448359460d64b84492621c16e7385f9b61968590629e39ca9885a820174b322c40a166782e94145c7735c2ac22c831261062fcdb13a2165d85da460e21b642c42c5b9aed4a2e0ee20c16445c712620e257976738d20cb0e26d85b97616955ce73d53d)
(k 8 12 0x6d84bcdb46c2ec398669027982bccd19673836cbb15e55829d3d11f42cc707510e2be34a362b58906932cc70ad1ccdb08f8e72ec0ba6d8d232cab0610d30309b65d8c71a41cd0b2dc1ea8d82dd1b44c9b85b8cb2acf30b198610342c7b9b619630c6383aa16348349ce0d21868d9e61ee23653ae23caf210231c0ea40a1624c31c39c35cdb2ec4f5170bb42c1b65d88115e3345b94e448658c75c430c5b8a71ce42c2162b642cb72ec7391211636c618e70db0733cca70f342c29c8990b07715a8f85d95e55af21ae14e798db1ce0c729caf0e722e46c124af2ec30c558bb42d3d1a5690ab0558e67b84bcad8f70890ea579565d8699171965bd1f1171ce14e44cdb31d39)))
(k 8 15 0x1e60693cc99a263088782d55728e798a711325e5d833d130cf40c53a46051a3e4bc699e6226458bb35c38c184cf2dc1dc33c611a628c5d95930d510799762266789591324d1709310e1469182886110d2fcbb39c0f31851f0d318e538799c608984a39c692ec30d512844ec5387190b1c63bc6ba7611643c3f15c16e9d92317e418630bb57cc31232ac42d03046aa214e1f45648327429d3d1161032fd8110313e56819c89ab2604569266780c2a6af229c30d5114b2b29d8ab05aaa2678498ab0b533cbf0a907d28c830499862344b86793b15657c28c812d430c834f4e713d0cf1dc1f46b9261ca2a49e9ce17650825c3b8a31252fc9d07d1867187294e0a747c4e9a61ae49849c9d33c830ca2fc9594f2744985f8aca3e35c7386b926a888f94e2362ed5b0a5a1e44d4705392622cc085d9ce2b4cf061a269eabe0cf24c0771a48b57c5f81a55f0936247d10222643497069284613cd31))))))
(br 70
(br 121
(br 108
(br 152
(k 8 14 0x33c5682a4f52dc24c3c86b2e42e4488af12a28cbb29c2366b860a2634c5386b35c518f70779ae898419825b8cf09114144cbb11b09fa369e8a321e2828995e21646c8f88d8d609596e2886944cb922c0f744c5b92b11342c33c54a362ba8f91628257845a9e6685b8ad05699e27c7b88d89fa265ba8210f11b2ec911ea0ab44ca287aa365b820cf721e66ae208789313e2ad5d5e4b93441748785589715e8982842853f17457871a1ecd85385395e4a81dc5387612a559962be19c6785ba1e4bc7310f10f19c8f93e08b35c1ca254a743c35d131cea1840c93a5e45415e9792a24e4ac53a9612a9e913404c3)
(br 107
(k 8 17 0x9f5d47b8a7a5e958558953345c8c35244fc779161413bc6194556c30d550b74dc30cf50cf282548978a71862bd2b46c15e4c85684a93227e458c1504504c32a28982dc608c344c4589f40413f46cc30cd4ad030771022e440c6189f5442ac4ac3b9862dc7a8a919a2e4a10ae9162646198219a2dcf102e8b727c5486092a12a22c61a263dd010619562dc668b91e29ca3e0d613e6189514653c308a58a325e2bca72260a73bc5c83492a9e8185413351508107893a13e4496e24422c950b71ea244a1141292514c10d329c4dc899520f52dcad08996e57849c9fa7a26e4f89fb0613e4a8a2aea1168982e855a2657996139292789612e42bc2dc57a7215e7894133517)
(k 9 17 0x44ca88345131134f58926e11313aa893d5c4454a8a92152275010809762e4668c31a444c22caf1ea30d4106190325625e7a937544a488da824041ee3bc6191689887885a5e1ea918688b7186334a0a3612630c548a09de8986aaa89b86596127a1729b85bcef27a4dc9149c4f426458d174dccd06997219a3bcaf96e9582de95a2e43cc30a5a2e4f430d2f0ef4ac2dd1b3d433c504ef22e1de978f715143d1312725e24e3d477a3610f22c4c8c344d55087887a6e4f5270cd1de24e5c85b9ea8d84c89f85d99e3bc33d2f21e3dcd10f722c28c5b9868984c8c314e12a9e9011520ef49c9f455791ac22a4f4b911530c7a88599a1061ea334cb0bb3bc0be6194e1723c4af45c3349d92f1ea8785c87895e3d49da4618215a5d8b909d2bd1350c19693a2a4bc8d90f30c30d7912f12f30cbc9ea20225e7a880a4e1ce3dd2b1493bd330cd172ae86113b256458918c327627a405270cd27a8d88b9ea2921ac7b92f1ea87b120af4f477857a760a758c7198653c1568b90f1de7aae21ce29c5b88b90f30c938b90cd524810af1512e2688579161172bcc30bb2051307a95e29c184b7264a107b92212227a58c4ec9f5bc4bd4512f50c29c55a2e6194f0d0a5e4ecb924e1424cc8b8611320a6488618b91466899a4eca79a24bca2833c5b9a227cf50d127a4380ce5397230d031451864f5750f52062bca31570ab14f2ed851222bcb799a3dc244614cf16e89aa21132acb882645c913684b89425441728990f2de1ccd10cd22616e7ba8a9c829cb91464f49d89ea4e0d10d122eb4b0a2a2c4939117524cd3c449c32cf70b73d49784e52727e16e8b8f70a9176678af0d132d130514ab13a58d2f15344cc34051f)))
(br 120
(br 156
(k 6 10 0x116484b934c172688c32ec47c990c31ae5094233c978ab17647c5c9220b349c6b8c328c10e5c92114636c4a8992bc494224a495d05ba2e22c11585594d095147ccd)
(br 164
(k 7 12 0x519861864385993e13e2bcd72841f447d0106d95e8a99e21e87952579b621c4953d0af0af2a4950871ae6199622a21e4bc9e95e21c6197620215235c988891f46183e84c48a9b64f4af1a447c404449aea298224e224d10b30693121666789747c236679ae13e2bd0f0449768b99a1a635c7183399e19e9e84549f15e2966790e28a28ab294f2a24f52f13d334b9)
(k 9 17 0x8b15e0db2dc5da8a0af33c9149c6d8cf2cd4b25e1b6579214040db2bd012643ac6b89115e4c5a112703135c29e4ed711225793114f26515035d3114125e578824e82ba5d48f9811ae9e84c93ad096509e8d634c4b8af0971d62bc6ba5e21666aa25c88106b89f86d9ae5b8a74844392f2bc2dc95172548909a625e43c8f97608b4f4cd12b30c4c8d206b194368d709219e35c514b75043acbb19a19a35c8f90d1a44091215e2841f45098207d5d4454db25e3ac3045d8d219e488978baa9e2c628ea79b657865822480ac23e89149ca914f0a7a06978b1ac21ae9388f94f60427a34a425c8144b90505152a47d0e206b2a49d12229c4085c86d9961724e89096e4f4690a930414e3494220661a62cc84ea9e3ac618d7102c094519528a6086892212458426425e449ae47c9d12a3482bc6b8c11f44c8910991274846928423e448e33342ec6588b86da9e47c53d2f0cb484af0bb19e15e9d9220b324ab0865a5647d2711f51445433cdb0b1a3e4ec9f9174044954b0c14bcd72a423e3348a90f5444ad4b2e41ae8a829d152bc29c9112f12f454669720d15d51f20254531624284344176c2a4a24d1f16650c47d1713724a19a3369ea3e14e8a92f11f22a8b9ae22a2369e9211434bc43d2510d45cc30c10b30af35c494a1040d6b4f49285590e8f9721962e435c579421968f88b98224a618d20959128f8cf08f93285917335270bb12111f08b24c818d625e4c97223e32c2bc8f8b925e27d8b1a42ae8a94727a50c9b91f05ba425cb0223e35c5b99a7589595d0b93442dc6b8af0b95ad3d0a116650c9598609f47c2cd0f13d46c8a9320b947c9e8bb0af38cada4a9d8595170b94549388ba5615d12b45c688eb4bc45ccd47d4508aa822e440814e454d72a429caf08b2841ae4e9a625e5d8c108b13a4948a9212e4691150b919c75857a86618d14c569)))
(br 128
(br 156
(k 7 11 0xe716e28a398514b72fc3dcd74fd1f2dc5986b8f52fc458bb2ac2fccf05cd1333c4887b8af32c2bcbb0b715e5fa1a1ae44c28c3dd130248fa154af43469a263e8a71aeb98891274acab0cb1662ec3b90d24434c6b8c33d4a114113e32c598bf2445b95622627e504ab2a451429c5f9524c82ac5fa26a985b9170991228f8c3434d1)
(br 164
(k 7 12 0x569664548f99e15e4c8579ae284698488a121a47c15636cc195e52ca932c4c445ca91ea5f85088695e17e698a30f21ea5149930c1ae45d4510d53c21a6ba761863dc8b8a2a3e35c71a4e10d1f48f9272bc0d6b88bc8d25ac624b8a9e9898224e1563d51713747cd1)
(br 188
(k 8 15 0x29e16e39c8b0d21d649d330e330cc117114512249d1f1ea6885f8a72743ac514b316e2fc6b0ea608d31466045149d0b30ea4884884e8d213ac095e15e304a111f17e4cc9785f91f24e33d1309d23e919ea4c853ccb1212c63e8978bf07d454d7055a3e58527022d1f2dc5d8359962851306912f35c5852703e8cf17e35d7344d95057a2658c194659161965092223e1a413217e348e357513242c0833c194b71ae2fc65a264cc16e6b8eb4542e68fa4ea285ccc119626e22ca79d6196488cf17e23e514a711314e1dcd716327e53caf093a8a2e68aa8298873923055996938a293f44c6b8718d14bc274558af1762fd1f3d4a9)
(k 9 15 0x1d64544897e33d8114f30416e758fa1c613ac0ac613740d450bf2c64bc8b85589d21a818b9a8a6184b84ea066b88b84e917604959233d43d4a124e0cf24433d1309123e24e4387d3442ec4fcb33ac2ec36cb73d448444d0d16647c29c7197657845c2bc4c94144c5196e11627e5ba1a6b80fa908d727c5786b91736c8f8a792b19e47c719ee19e35ca791f08b2bd1332c1a44554512258ca7865a2616126e359ea17129c2bd814c43d51f13f14622a759ae5f80fab0898abad09451613d445c5b86b99ec08678cb24e2c64549395e2aa40c5f8d74c54118104eb027587592f5142744587d4c41f49895e28a4bc5153f3d42bce35c5992a44348f93a38c9096106b93a8694e5044a85395a17634c2747a9962fcb086ba1a2b5170154db2ecd104e8e315434449d171f4c10bf29e3d46b87a96f45c9391f1232063d49592716f27e49c7aa3e5586b89d23ea988b8b722a16e898a9a3e16e678e607d44cc08f538c1823ea1a4c83dd131ae4548f81285f8578d76049388224245c24e90ac27a8bea624e88bab65bc9795344c4fc6bac2057ac2898b349c27c49caf17e95849ca5a2e7a8b595b0a15bca9a3e4c4ab12f15b4842bd230504af1425551349c2c65ad134c44c493a2a3d4e31411611f4255811414c50d2a589))))
(br 104
(br 160
(k 7 11 0x488cd0a919a4487b9d62aa2645a50d1524c42a475926ab849855a269c88b9270c346c988935242dc2dccd0ef4e4678910cf274a488584ea2e216678b7264f507a93a3349c90b09f1ee868938cd0cf2dc5d88b1f433cf719a19e48a263aca90a9524cb)
(k 9 20 0x22430c89a8a1252aa38c50932668f50791320452655517616e44c678bf14b43413a4ca1ed4972089a8a3c843545132758cd5c40e62264b8b714233453a3e0c089e0ab44c7592e3351f1dc2be3ad1f19d08f92267479142898cd5c47aaf20c313f3acbf19e3dc27a1725ccbf19a5551f11f51c3ad2f19e3dd1b05ca1a91832c9d8a2a3e7b8bea9e1eec382acbf51c3dc5fa7e23e9784c8b933c3dcb744c30c47cb90913d43d427cb915c2e43d48f8a1196c5882172304830bb36c23e8989d91f1223b8899424ca1ec485d82254547c5947aa664f4938b29ee0892e45985c8e60771265f8a719eb188b9861de29d3b0ef1123dc67a4e17e29c448973d51b0618fa14e488679722fc4bc8b8cf3d4244f742c24e5c94f0b925e47d4504493e1ee4c84b9c6204cd09909938c408b930c0d64f45994e146678bb3d50f5244bc938a1a8a28a8b87ba561765585949f9562d2286b2a8a1ee87a3e0a32ac4986d8ef1172fcbb0a31766782ed453dd13054a261132a5450a92e42e45518615b3dc2cca70f7226bc8752450d4e422621e8996e33c7bae249c5c4eb1713345388d9222e22e23527b8e64e9690cd52428ab987323623e918a2a1e142524e307b9d64e83ea1ac495220419a6740b744ccb11b16e6751f5c411b6957124ea48f55e440830ce30499ee8d84e91b47c1cc71a264358917103989a3ac815a41dc3e81cd1332c538cd2923d44e9523c83341e41553d19a5256920417e54af227413a8f887aae49c23e4eaea21e23e898ae0baa2661c878bf19a8faf210f15cbaa7a23e33c87a7627a33c8310f525892e531046cf50cd22e5493908d99a49c46cf52241debc8bca3e33c7b8668bb1823dd3d2a289b122e521))
(br 96
(k 8 14 0x2e43aa160ea2e4e31760b944c6d8a32740af4544b9c61135e4bb05c9760b71a46b0f29e8a18508ce3a827c69274c31370690f23125c4baa928a8a91f440c38c8aaf20cb17e2bc5d8988b715e9e8ad1a5690aa8a199a4c836c86af23e844d9519a32c81b1219545d6906b99655d452240af1f48aac222a32c335655e40d43293a0ca448bca625488b885a4e454579631661dec58d746c3bca18b31ae8a99a22e42c86a9e22a53c66922236455315254103c8a49720bb30c2e48b0619c647c4354f1eea4b129889907d2255116126210313a22c69102454b902b4692e47911f0fa22e4f58922423e0af4f5271d69981a4b922c2e45487d4c40fa335735042e47385ca3e61af231205b9862bc5f9172e43117924e30c1964e8891262ed130c32f2858284755741728f88fa7a8b8d206b1a5415a521)
(br 92
(k 9 20 0xd72bc47ccf08b34c47c8a99a20613e899170bf19a8aac22a444c5f8a899a5d8a70d315e21c22a3499a10e539511325081ae2fc9307d33c5389a0a75e4334288fa14ec485d9868a8678f5264910bf19e19e2a48f89f5e41442ec698a919a1ca1619a13ea89c611f33cbf19e27ce716e2bc47c9328e1ce8588790b53c2fc0ce5f93e13e244cf0cf2dd5115119a718fa0af2fc2fccf0511149d27a08593e3588992634c718bb0f20f22a44e99e14227ac49492f26691612f33c2dcbf19a8a8274390d30a92f240cbf1a440c4ea7a0ab1261b44189d2fc14c0e4bf27a2b46b2444bca109e8d610d1acd320424433c810692fc7929c3ac1dc5390d13e4889782ec652444f0912fc0d217e5b8d64e81a64094e0d24e8f224e12e4e84fa3e899869883d5552861762665489982140c2a55d16627ca71a91f45748b13b1ea47c5782fc4f8728187d16622d250a712e22c5d827d3b1ea17e8193a6182ec678da09e33c5b9a60b707325c9317633c4f84f912454cd0b70d325c458f22a48102bc9f494998a711f30c23653893a661ea619de2a445af224a15e89a7215e0d65b85387195e0e65497e0a627a5f97613e2fc5d8a722445c5b9a60a62dc40d2511616e8b93a1de49c8991f22e8a825c4590327422c4b8e634c21c4f9764e4c31a521)
(k 8 16 0x5788f8f55c422a1cc5514e578610da22cc30af3343bc1ccb714e1151ccaf11522e4dc9f2ec0c32dc898e64e82ecb713e2f2579960455135e4ab4e4690af09385d94e579131a41a42ecd33d40a657989334334812241ea5f84c4bf28217e5387b0bf2cc9d0f51132fc8904e8eb2fc1128fa262bcb70af0a73d42bc1a41a51f6a444c85a6214745cf52743d47d32c14e57844c5393a2258124e67847d1b0f50c2d088b33407b44cbf0bf3d43d4988cd2265786691f0bf3d4b708fa261ce7a97607189d1ee9294144c9b88b14e65889866b0267af20cd47c47d792c20cf17e53a6215d1f513454a9)))))))
(br 115
(br 128
(k 9 18 0xa74c4ad1ae2dc24e5f85fa066185695e0938c332c24e658c30bf19c591b248849c49c8b01f8b217e34986488f51c55906182c97e24e24e14996156568390bf0288ca569b248a920359222ccab4e4091274274a71165f8cf16e13a364c31e422e14e6b8539b65d85394f22e5f83b96e1565687d2242bc2bcd925432c5188b1b22bc272659660a72bc36531055ace22e5152f1b61129b86d93a6b84e4db3d4bb16313a21c6d89795e0d29e83e9450d224425e5d845a8a398579569c82c9460af254a58a30488ee4ac81a5e22e9e9b2619420912b46b886986142579d228a27457d7905d8b33d47586d95e0e52ec4e9ae2dc57cbf4cc1ae5387d57438c38c7d22c19c57c8f956458a722e574bf1b20e52ec4985f8ce1f4539ae1561567a849d0b1d636cd72dc1f41b66b96e5785f95a10d17e4587194e1ae5587aa2e1c62ac7d32c69038c7d116ae8af33c32c5790d15335c1ea2acbf14d32cae8d722c116558a7a1a38ccf06b8869969d89dade654718cf29c1ae678558d70ab5bcbb21a1ea5fa2ec4822c8b9962e65d82cc65a3e4ec9785f8eb2964cd0b2060b735c65a1e15a8ba8a28a22e7a83989d4cc2dc7d15e16e75ade12f1d6998af11f22c35c65a2e0cb45cf52ac2bc3d4bf16e242658cf38d712a4152758958eb2ac3a4ac95e22a6b8548288692b29b86b8eb15e398938eb1072bcab0bc9892bc49d590db4c4e31f42749895911f24e55883875a424ac4c5234dc49d4512121e718514525311a424498b125c42fca987d56424e989c6a783c8d91d221c1e4e311f35c75aba4585f8d706cae2565450d74dc244598af2ad1709e9313641f4244719b2c484bc5f545524274db11f5e4908d215e0ab1a4bb0d624c4e8390e3365590e30e32cc518ad0e3514790930d92ace930cc1)
(br 116
(k 8 14 0xbf19e17e989221311427b8a719e5782dca30cf0b317e4888d8a74c4a935c28c5398616e0ab08b4c4912fc6380775a5951714ac5530cd909106185589126e6baa249d9505597e31c53cd71869895a1ee3641b2caa4e12231c22a8195e5c55908b9261acc30d91121b24889335c3642ac4986b30c7b90b0859b2ae885a9e49430c7d4c4c1050a2e4848d91f19e2cc1666093316545d0b08b98261854857a06538508a894e206434c3061a06608ac94945c27d31364b910b0731466090317e2bc21624c29cd940c8b97232c33cc309f4cc819072fad48d71a94ac42c9589f12b40c27d171aeb888ba7223e45c8a9225589882249f564909514dc45c455031150cb45d2b31c3bc544910c11026c422c6250354415229c6c8ef20c524915c5630cf49c18440c5d08b5440c2a48e6224659ae0a720c489710cb35d3111f14e4c52146ccd)
(br 108
(k 9 16 0x18633451447ca29861166b97e2ec1164e87730c910a3335711722e222c510618cd0a4bc8a28b18af33463838d0d05d4ac8f88199a618b9285a109798951414261861922b882297260812a2299a29c5085198631c334b9182408458b9087a3e50c8698615e0ca5c84fa3e3023348121a8b8a705cb0243c710518e22bc8691f14e17e204c30a195e60ae222e172298334bb1dc26e8b90d1165f85194e21a61922ac82eccd0ab18147c868c3172488514669230c347d712840cd30ca115e2e4604914ac30c818578c314e8a86188b435a14e446c6691f0cd4ad0b21e4343351b08d99a8f83888112a28419a509763047311f0a13348712321a2b49592213d46caf22c42cb90b91422bc6694e0a14f481858d0f4ac514254668bb2969584a90227a81a3623e28c8d8bf2565e50d30d5109190d1561568f839a365f8cf16b17146c2e2b5a5618e46d1f10b53ccd11f1710512fc2ac6946c46d0f35c2ec46d2b11b48c5195929e578574cd2f20590f26690d1c6b88718a12bc2a5590af1a41769d8e31565c85d8549032fc668b9244a70a317e10648c45a1e39423e48c6786946c95072a362e846c9592a8a8a48958e68181ac519422550d30d31)
(k 9 17 0x4345799e42c718359762fc6693d0cd12253a620af4c58102bd2503891b2fc9e976298cd06d1221034c55929c2ecc35441223589299a122619022741d4618af15a049916ce8f222a1e47d11514642c5e438cb88691568a9861710d23a90b22d4915110f4f4b90bf03a8b497638c695e4ac855972292a8a4a6081d4544b9494a782463a8d22e4c311619a539391125080c42286785f94e1e5790508650d29e8f712660871a2a185312a44542ec204f50bb334890af1151152bccd0af1166385d96e22a1cc4e9963485ec2ae5d8e6454659391a44e98615611629c57d551c64188b1567a91710e2bcbf11510353c20c8aa2e638bc91514e9c85799e049931454678a71124f89f90315e4188b0c4a7a8d99a26e0fa7588f91646c4dc348a71471f4af08b14e98822e5f99628cf52eca91790a94f42bc54aaa20630c9d0af13a2fc618c729ea38224af0af4f45641b4815445e4a895546c23e1ac7b274bb053aa24f44e8b20bb15244a720bf14c3e91727c46c6184fa164e4b72e433455428473112b4844b121e430a8b88b8ac952aa9310fa30c1d4aa8a91a445c928c30fa5c88a85ca2ebf89287d0a922c61a8e418988348cd20c2a5590f2b8824a449310ea8589313a2168f85c8499128b8858a122c45d1527c5444e83289ba2a5c45e4751f42242bc6909f09e2fcb91852f2494cd0650ea26e8a8fa2983e8cd22c2740ca449721d48a8b89694f5171590972e4c32ec5a43c8578929793ac890eb544e530521))))
(br 109
(br 104
(k 9 16 0x2dc2dd0f0b73dc13a5993f1c621e4fd0725c3dc9387ba0e16641cbb0b34cc9f13f13e41ca70912266782990716e7783d89910f2164f82eca713221e439ee292594a889d0cd1865389941c4e44c9de13944c4c93109930cb72844044887327c678a894e59438cb70732b430c75a021664e8f20ba5089c8651c6274b485384893a19c5bab22c8304c313a2023045f9d6186226809390b32453b03a92230d490b73341cca126433419a439761cc2851308993e2fc559d6448ee1c60b345c2eccd20e4b89590727c334a7059112112668a71567781768b9072364899e0bb2ca8989d2fc45c3c89712127c44cef09d2fcc324c19a3051711b41c57c8d9ee0ce1cc4588711320e1528092e3dd3f0e30e344c53933019d4d49d0b0a314d49d3727c42c808b705993a4b8e30cd0cd25cf743c0e64e84e8a749c21c971132a4bf03ca6226e4f4989012a49c80ce4b87b0f22742451b09743c2d88791b17c2b49c84ea1e12e808e654a2613a4399e658978ab09397e4bc7b89899e16e33cf11274ac33c7314709d4c53742c7793a30c548cf16e24a484938cf2ec5948095108097e33c6193ac385b8bb1cc404a892a17e4dc518b74bca285092525648c939568382743e9432fc618b31012dc13a8385497e5d85985f9762dd2709d266778274670f21cc4899e8986184e97e067274bb16e0932a42ec9d14e1ee598ca13a12e2fcb31452dc508e613a19e5d8b33c42742749907d19cab45c0bf1e5892e216627a5b8bf1760ce4e952312448a488914e3dc9946cf5)
(br 120
(k 9 17 0x18e18e264e32bc49c9109e95e6986393916e7a832d1b18e6b85785788d8af21634a9216445d390692444e4f507a87235c174578d2449760a7176348e321e45c858d21ae50c71acab482a8488d22c81d4af21615e7193221e46c858995440d2a4824899625011032ca4047a9514e415e4043595126624c858aa7498615e28c2bc6705d9252845382bccb52415e6598610b1ccb71a415e3d475a4a0d22dc1a58929c625170f50bb33c6122432c1c4b30d219e32ca756419e5988b9ea0f51125b9ae0f620c3880ea2c95e3d4a730c9927422a0ca4489887d25419ca7073236598a78f65784188914e22e5096e3d443c5b88722e09e43c4bc4594146c27a3995e6b86b85794f45c4394e21e4f8488808fa224988818d66797609992524e22ccf13e6b833c8b43c35cf512519e38c0fa7186ba06a088b067a4646ca72bccb071a2a43c2252511529c19c4ca161064ac29c5d9ae8b98e5483bc59a2e10145d591c649445c4ac8ba02a781ad0b1122bc998ac93a1252bce349c116809154c4455450830778e32bc5b8d20b484f5694c4751a41011d469624a11661011f45093222a42c808ef3a4c30bb13e176958932022bceb1251495441d22247d4549884493a04e8d2989491329e874a6622a1f44c83e8991125251740445440549514d730433c5d8e310f2ca5454f26220616545d4325e49c9e93113d22e9292b14112f1a44f8992568581a48b9820931a4af13287ad20cf1c6122858a71640b2879272648bab21825942ecaf19e176176b28b29c629c1d48919e8d84dd6514e8b95152445c594a74e4cd)
(br 116
(k 8 18 0x6781f45949b8a6b9a2645c4a8989662025399e5789b85584495e6b8c72dc29c8d97e23617e4484894e18e5790140c46c4c4c724c1224847d14e0fa27613f1f51345cab067a262169bab2202988c706b8fa22e4c49146ccb0af24e15e618538af35c30c809a614629cb705794e2dc890d724c32c61a1611735cc72840912bccf14254444c9d903142435010a129c990308d229c122759560ab0931ccbf0578e65b81cd1b30c1841cc9133d950a714263846c9198e35c29cbf19e10318457a820c661a625683e90b0632769889110b4cc30d15092a6e31c999155644ccab0778af4cc4f81a501115624a0880880a26ac8fa4482bc146999ae20245448a2e8684b8bf46c2fc45c972ac4ecc724cc1)
(br 128
(k 9 17 0x1c60610bf244f50733ac458698bf2640bf25e329221e4c31ac1a80f51ccd315e4c8e32cc1e53105787925e0b25f82ca1ea4814cbf0af0a74c4cb1760592fc21c9f15e0f297986ac8454af21e14e6183983b8ce5f8711763488788191310d22a5797e2dc1644bcb316e7a89d88985fa2e7a834a1e0bf29d030b310329caf30c44c5b9ae4c84f90f12e2bc3d435c578a629cbb05794e6587589922635cbf2249d0309862245e4d31962ec0f52244921a1123686113a1549889162415e538610c3264690c316e1224343dd451a6398af1133d41762bc69a2655a7205d95e30d0f0af1668b86251715630cd7039a2e65a925084ccd70d222e5088b8fa2251314e1c6a781ccb735c29d312bc11715e5b9ae45817944c7d28a67a8215e5685b85695e5986b86b8ce3dc13c3e90e19e5049796e1ae0ae2794e2663dc21ca727c50444c53a622b435d3322e5786b8af07b2750f0af0af4844f8cf21e1ea21e71a46459760a09563e889881a6642cd71ee2761c63e89d43c2ac6b8a7a2620643d4533c19e558d71ea16725caf18128a3d49d45c38c8988ba8a459961033ac13aaa8b344ca2829d030ab20645a621172bca293155c21e98a921332628188b22e2bcd712114f48c998418ad1568b8918ce22648c44ceb2dcf50f519e28a8b8ab32cbf2a410d6647d050b32ca89d0bf1a4a28a2af2089996262579655e4790cc845d895847d065ae2a288a8508cb44c758af132bc82b889891b1245a6254848c5851710d264a7b125148909906b9452ae99a2a071a2a8786b92f1c6869860c326253c4ca1e9584358918609d2649116309135ca28c31a51752424243c4c95e2464593309745c1172642649f6746588907d16e4bc1f51721e0572ac8a95e2fc6944c41c22d213ac25c8388393e20e38cb722e08995e719074bcc3564c1)
(k 9 18 0xbb2bc31c27c2ad132ec29c9395e0e26681d49f30c334cb5e416e5d93a34841c9e88391753c2bccb07d44c31ccd225891472669c805d31c7d14e2dc2dca127c1ea5b8f720c5984f99e0f520c07d2248a98e2745593e33ccb09f04e9ea1f438c8332c5797e0f55e40a75e4858a1184c71812629e8891174542bc2bc4d11215e8a9962626795a17e20c1b4f50e61ea106a18d21ea358499660af4543085b9ea3e85986795950d3b12f17e33c57a622620d42bcf513e509765483a827d0b2f24e84e86951c274f71130af38c2e23284e8819763490f4f429a549590755250b22c32ca48fa0d28a843c63863454454e30e322a22a1c6ac89210f38c292bc92331c8d8d23a82cc750d24e85b8ad15e9e9860d61f4b09551795a45e42909e956275310e52b24547113d2ca5686b803b21caf25c35c1948728c7d13e2b42263e9564485d9152ac85871ae23dcaf99627407d2bd1b2165656508d95eab849c6b8aca7ab089d13d4c4565150ab2250305fa060fa578f71128b84a8ad2f2224989265483dc57866a06454890419127187baf24c81ac59a4e3948a81152563495e24e35c8a9521256504397635c559123e841c778e3564349860ef0af49d1b1b14dc2ece315666830c578d20818d611634a4eac8cd2442be8a8ab4c5495041031124c9792d21caaca8204e98635ca7a762ad4954424c658818bc915157274bb11520c22c298c327c5e4e556450822c4e830c459c63a87192613a5e49e97645c32d0b1791f4695a450c6682bc6928419422a578838311de518a11d40d2a39560ea2582bd593947d1890772ec72a2e4482244e865af292841a2e0834f48b034a2a20caa8fa2b4a9484c1)))))
(br 103
(br 133
(br 108
(k 8 15 0xb924615a2ec830b91863585c84e87730cb915646c93a6213a13a939171432e44c4ab3d43d4a790f11b21c93a6e041a4e488550ab30c4387a8ae8085ca1a5f83d5170bb1ea1ee565270e66884e90e21a2ac4a8b1946619961523d458c418bf15a5c9270f521c2acf13d42ec48a6e1ea9188715949c2ac919726883c45d916544cd05f8731227a8cd2644c42e47715924e2ecd109f15646c918912fc5254320261856499171344618b8ace15a4a8cd43d1f05d8c20ad5c5170551722e2569a2146618a893205f956b88a91512ec9127e9894b22e106b49610f7106a894f0569a22ec41841a2e31d4117d156998698831464cac61d21762b5610bb544e508b8e61562a4910ad0ad2541cca950447c5b8732642ac4b98680a2621e1222922ed712028b826644cab16e20c66a2e15225c2ecad185410548cd2ac3983996e4c85d85f90345c40c5da3610253c8b97210f1dc298832dc8b04e97e13a5c8bb30cd7)
(k 9 16 0x15a2ec66827d630409562fc919762b52f15a53c144bf054b421f51f11f2041ec2fcad0715a5031694ed312d29894b08340c244bf93e2d21211c491ac65d865cbf98b32a81a1e3d42f687a92ac97219aa080faae87288b91644d7112226244c2923e996a09525650108195223e40cd722611f34cf50d330c9902e49f1ae6685195213e2e4ad09117225c1012625588096522cd72265484884faca668ee05c9524c4568eea4817e2e48b22648ca914634c6189b927172568cd47c1563e8d726207d2ac9132ce90912c6166808548bb4c42cc449ea10e2645198605d8ee4bc4c51f1ea40c9f16e23e4c84e8539222a46384c8e927c47cbb58c13aac899a7a26e50c9943cb904f9321722c65d89f12211f27c990595c42650f56444820d1f0a727c47c5d8a72822ca8bafe5c487ad22ca7499a7888785990730c13a5c85c90f564176b4a262b6488ac8989221e24c8899522e44c47d1134345b4ec15a172988b307930c7719149d4904c873176618488a91e218639ab253c30c9ba7621c1225d8908ad176264c744c5e4b48718b343c61a4e1e224e4f8ad0bf2ec879728f84f9012622543989d1271521312a5790a09525c5131275241cc792442744890e10f49c204398f2619962e218621c2ec6391213a3c8f15641e5790bb13a49d491220791ac4e84e98613a7893204eab22047109d264b93d4d1))
(br 139
(k 9 19 0xc08cd22a2b5210834f44e89eb225940f690b021c428822a9ca422c64e4bb21eac82ec5796145491115524b91320f72cc5d8166ac9ea1ee54889ad252541043cb35252702cc9d176a498618613a44879152908b194921e5c84887307d31c1e4489862ca5ca726884c8aca2619612e898598d740ca918634c2b4524a94dc1ae5493715c34c5d857862d3f1668981dd1317622c398932962ccd72a4ac80faa0952448d12ac35c2a46042ab12565131a630d0d4040cb35c898fa055ae26b9130919135849b95a4e491127226ac85054911b122b2855a7218e4dc9f3342368a845849ab6226558579aeb0871083484b906581f4ab44ca926e565013a403995e55ac60bb23e49a7620ca5854a8611b2ad3306690141c87a461630bb22451d652e446caf34c2242c65652f2e41ac9912a35c26435cb90930af2ec89335030b295906baca4c9722ec3bc6b9012ac29ccd0a72bcc309086b9d2255151a23d4669660ea4e9e226e2763582fc538274f532d0f50c29c46cbf196868e90ad1726991f0ab0558ad34c2b51b2e42e52719a778788938cd4f4a1820cf123e0e252478ae2286b08a1a8232cf50f11862ac8fa028182649eab20e2b885b9391562d25d8c3344564a1ac21721c42e4913a44f4b39370c58d62bcb3ac23a54104895a0732ac990772dc548af405131330998e614946d6315b12f07112289ac6578399161412c289a7e15e938a4901116a593b2ac226b184e5132bc156b1a663944585f93d10f4cd1b2ec22c668bb17e46d030359221c4504b0881202548f513a6584a81c44c95629c9113a2ecc335cd9)
(br 145
(k 9 20 0x226688898f21ee3c4a90ad2269085451315a4c4e908a8ad3a43dca908d9ee68922098a064349f15e10e8988f8c315e46c899222262a2569ee23e5d9b20c71d236436416cd11d27b8558e934c156939512e4344bb19689821d1f1b2585030489520938fabc94323e1567a9a2187344489212ca15e40c9daa25ca0e0af0c299a3e8b397217229c5da86838e91660af165159574cd41d1f3c5390ad8b92fd4f1de32c5452f4c428a54d5713128a2e4a70bb0cd2acc747c2725c8a92cc1226c94115224a98a2615618e2dca33441165c8d113d2a5210598b60d3264ab3a41de1a68f89ea065593b1032ec65a2a0bf40c17e819721d289a1a0409ea688d906c9564ece93dc1b24886c8ad172778939760af1dc779ee8dac61313a4504a88af41c1e49c8b304f28ca88ac9763a43a49c9528984e8f54841132fc9115e3d4619b21223d5033942444dc7889b9760bb1f4ab41c3dcd911f40c166488cb15e53c0fa83a4e24e8188987d4c4a90ab898a4e4fca9093952458d338c1321667b93144c2ad270993d42ec870d338c4dcaf055a0e38cc32b50109d8268f20f24e8cd1032fd3110211646d611031392265789d54411698838aa25d88982625c8c322c5da3e1222622ecb91dc49c25559112122549960bb47c9d8cb4e42b2989ea68847cd104aa1aa88ac8cb4f41728f9130a89a286af20bb34465a8618647c4ed0d1ea2b2898cd5c41a28991f4e41062b2658a750c50d135841a632ca71061cc5d85c8d127c49c1c4c714e6185789d0bf2e48b4c4d90d90bb34444c989521a286a0216659c47ca182d9669d8bb0bb2bc21c5c8b70c716e598438b941c538598a71525187a92a458988d92768d85493d13a254cb3c50f)
(k 9 21 0x47cd30ef30c24c31ca315a1865c8d3166898f712713144ce30344e30934c49ba1e4847b90752c3bc2e4e32025248385c8b353c3bcc340c10f2e4c70639b238c519862cc2e443cd934c1f43385c95a14e6c8990b910e5489ea4e1e217e6c9868195b0639722a431c5c8c336430c4b8b340438c49828cf543cd144c1ea1b261a1e49c7b85f8b91863d4a492540c40c61a4212140c7b92534c34d0752c6b0d320e1a68f8f70b343c2626c8d12023c42b56550c50caf43c56cd324e47c34cef0d9202a59860a92bc1a24994617e43c619b221a2745c9a62cc2c6518a912e2ce99a3e898b9898a262264854320e15a44c5ca3e14613151c7292e44ca185c9a62268785c9134356b10f272404909662021de2cd3152d0305ca1e34c618cd2b6718f62c634c568618a2a661a67aa0e13a6b92711f1c6778f7054a62166808489310a7266788af0b9264122538a89326c8988b930c2b454a028f838c99a1a9383c4b9152928bf84fa4a90a0619a1a65c8a8891262578a096523e5c4989522628182f24e44c95e5491f0a940d011013d418640861a822f2308a08cd1ea564729511224c85c8ad4c449c818af404d91330c331c3d52712e68a2655843c274f10d13bc3bd2111521e6ca661713229c89291f4c44c4a90a950450461a021635ccb291f34513077972172578569b2698494cd15230c41c7d0f14c4494989491514e44944951f3c4b90b90ee2cc5f89d15a2a49108f9866c83e8c3405032ec4c45a48686190d4c4c8856aa25c86185c91324ca4878a3e68898a82127524172ae87b9a240c6ba62226b8889a825482e5311315e52108f95a2d25c8cd2a221a4f498aae172b29493a41864f4f10a292aa88938cd52443c5c4c34c45149b93d19a3a4a4830c7315a98a820bb43cd13651b))))
(br 133
(br 97
(br 79
(k 9 18 0x10d13a41c08393aacb2a194750d712f2fc9f90f5c4a288194510d35c990bb2e441cf10a29672ae8f86996e50c4cca58d309d25cd716716e9f881a1e1ae838e618213a304508d95142748b90228a668a48d92ec14e8788fa8a35c8b86b90f23eaba062864ac978b4a3e23e879071cc0972fc959b228425ce912b1d25244c98217668a1a08b9b2265031553ac5d9721a64ac9f9072424bc32d0f3c58b0bf09d04e92e4085f90f19c47ca30bf09d25d0d32c3047311f1ae1dc3a91317e22e2fc6b926274d310f3c4304b91132ec25e21c3a49724e8f85f96e45ca19d6b7847c6b9720d74ac8f8ad304908f106b34436468a861ae8987892112e48d0707893219ca731c3043c4a122a2049889d0a13045fad218280880af213a19660ab23482ce4ea0219a508359824c8338a4a0e6882446b2e41823346b092134e90d707a9ae8b83b9172462de6ba3e0ce28cbf12714c4184e8bf0bf19c519966c95627e20e36455d1f25c41c9d8bf12147ceb09720212e6c84b8cd3c4274a743c344988978f12e42e5210278792e4d931ce3)
(k 9 19 0x14e15a39459943226638898e30b91d253a8e19643829d470ad21caaa0e071a8e3a9071060f2568e52dc40c4f51718e0ad31d310a750c1a65b91744c5542cce525c344568e941c3f0aa8b941c20e488e51a625ca713c2842e4f520640414e53941262524c712e69a5614e25cb38be0b79a6498ac9ea1ea63899927525070a4a0e25c1561566c98e958ee18ea18284d31ea8984b90314e5987589d0f51b252405e5b8ee14b284a69261725998e41c1326394e2ace30d91512025086c9723a42eca584b92660824ce9095aee52d491494c47a9a66ba5e142544a485b8a720e14e34d4934420c50a4221a80835ca890710e2dcc10bb5641ae6086c942a488389716e29d210b71a618e4c83c94e2acd10c11060e25d84196e2626b8992e41a66b8ab0ab25c35c9596e29c729d2b485b8b91792b241cd10a32b22b2639433642dce907716e5bd0148d1f0e322e0a3304276a49a2638718a70ce78878818e5c9e27190e09d40d0107197223e6090125c0be508639726c8538539e2364cb1311e24046c8658a6256418a71665b8524c11312e4514b093d404d743c3642cc659490d122c8b9032743644ca1a13a0ea68a620d72066c9562b20d224e2c281ab24e84e9b221a2446ca8a0ce2c6818a311655a021b2719210d90d92ac669d20992446c855a62484264d12e4bf))
(br 85
(k 9 17 0x50a0e16e7b8b314e20e19a93868a26658e31070b72cceb131087394c70c11a62cc19cb702dd1310e838cd32c26e5b812e89ac265832cd32ae4ec66a0e8b8538a396e758568e50cb3643398e2f8808f71570a74ec819d638c4f0d714cbb1722cc1ea43835a0e6986b8264d944c668f531c688698f718e334a70538f71632dcd30d341ca91b22dc4c4b3176404d71330d734d130d10f544c5983394e1666684c94935cc70bc55c7a87b96640ceb0a70cd31c334728a711319c5d9a6099364525411724c42265da02282ab8f535c1ca404b31ae7589e28e20e15a5b8e51666982dce92a24c4a488b9721725984ea026b8be1a22cc2dcc1172334539c69786986592e12e5d85c94e0672dc959c60a72eceb08b9b22625c9ae0569a6226808bb2dc29ccb20e918538749ae1ae5d865a4605f34d0705f1ae75b0e0754ac908909072ec524d715a638ac86694e3ac17c29ceb0cd10e65b0e25629cc70bb2dc19a638b70d32ec19c639d66887a8eb45cf108b28e45c4887594e16e808a498e26226274869a022ccd70298d713ca48a72ed3747c35c668b318234483903089a3e0be6083b8a733447c7496619a2cd1710135cd31070c147c6886085a4c147c898be1dc538549761765c8d70992cceb0d919a71825c938a70939a244c9147c1a68993b45c1528b9ea1312a4748d933425c89851a4e838698e935ccb07d1a21d63d45f05f44c1ea8b8788fa1462741f4a9344cb0f519a1964851341c334a711735cc727c32c68832c9144c81848827c913643b90323e068a8248996938348a0952176988991d212732c911f42c26c9312421b2688418369961b24886c9ee5487b9d22eccd0cb13336449d310914045047b9327a85697209fa3eb885a51f51c15148d1f0d280828c97a02819d61d21d2a48b0845aa24c45248d88b26e4ac26451c8b44d4108da828b846d411ee999b2133116938eb0a92ed0135cbf)
(br 95
(k 7 11 0x60901264404d714510e1c6ca9b21325e4992a45c84c9a27a8931b24c88919a48419a8f8e33043d4d11d465835cd90d717223e349320719526c90e132087404a91a22e4f50d132d8309d09d0a9364d70d746c7b8eb14532c44c6c8c10993ace30c11323ad0d5c434c7b834d411d26b889a1a2828d8749592e517)
(br 79
(k 8 13 0x4ac35c8b11f5649287d15911f364d10f13a4364791ccd90893d4d10d1112788449822845a478878ab21166c8d23a8b934c7a8d91e23dc638254f538c3a4b90d7078a3e14e689a66687a9d64c84587899647c4045c8fa13335c5c8e33642b21966c863ae2204cd1711cc5c9a20b2364344a91422e4808f10d11f4f5080a3e364748f11422b2404f52654d0a71723345daa2688c10a88e313744cd15640d33351f3c444d010f719a35c999b20eb0c727e89ad22fe59cb0ab22e4a7a421ee29c22cd729e32c4dc8f84c9ae698b4889494e94ec0fa334e91692e4454a0ab20893a4ac98227447c9b9412c26c81668f9a62e47a9073c43345ca421ae09944cd340517)
(k 9 17 0x13707d0f133420c5697219a6b9a612a35c899760ac9a63598e26230430468a422642b24c9b23c4e31271261ea518b30ad2563944a8b334c44c959762264b8498a30ee2262e4504f538c5d8b331d2f0f53dc284668439a26582e4d30f73641ea688a132c364d70d71a6808f143c16641cc72021a49d8399ea2b51334c4047a9c60b3404609d612e202344f526222e3999620e20c51ccb1661322a474aaa6684c8699065c832d270cb1062eccd1ea2e43d45d8f108314e1d45d99a13744c5c8d91011e4908b79d20ee2cccd1ccd305ca42172788939a271a3e2023a4d70688d914f1b27b9ea1b2404d70cb1a635c6099a19a788689728787e0c13ac3d45c9a60534ecf71071a234c5c8e324c2ec3a47a8b934ca10f70b938cd90811421164c8730d354c34d331666b8698cd0d31b2808f71013ac304670f53953f1171132845c8d70d71dc44c3585c9c61326b9b21d635c668d91262e5570d9262504789011727aa5e1a216634d010979a66c8c71ee8789e1172263d445ca134c668419b21ea28e75a0e18226e698d938c36527071a4e0ee919631234cc3c4d332c484688e913a262514d91512823ad0d3dc544989210a70f720e498cb51c1963aac60a71ac3ac5b1262cc5907b952182718aa9a64185c8d11d21726c95a1c63047a88989734c75a021a21ea34c871d6484749ca9f8d708088b9d2498f11a21c63ad570d71dc2e4689ea0d138c7b8699ae6ca5e09b9a226e5c9c609931c5c9171264b85c9061d222645c568d11cc4b84b9723c4d30d31066683988719a658698598e646cd747c5f)))))
(br 139
(br 91
(k 9 20 0x46d1511f4ac5d92315921e25628a47d0730ca793b13322a2ec4999a1060cd41c772bcd3030d0105793f404f51a224266a0e3a46c9960a940431c9d176047c9991268a7213a182284bb484748132285454e413a35a82167504b0b0215a20cb9055a722bc4b89d0ea2ed593643640e66ca8a28a608a10398af47c998bb2ac514514c14343644c93a809a6898c09610690898aa44c9d2056126ea298112b3d4669b206113e6c91233a9c86c932a085d8978c31669985997e32c59cd313b26e9e8624868b193f584a9182264282604a94e410e559b21812c26c93906c952a0a8a1522bd370329522ecc093a89a021b25c8508a91ca1425788b08b0d26c824d0d26e60822c9318229cb9040ae2669d211630415e52ca113a1421dcd913b2e49989999a698809661152bc6692f2ec13a5793b1ea3651b3c4d70af0ab47c5f85789da66514cb1a62cc344504e913a0af564d90509b2112514b28a287321a6c9a22ad3907d27e4e4364a0a8a0e65586908fa8a5f4870831965784c9411b24ea021d218ec49392b290a2618e1a2a089e9b218e7499a0a9274a295911b24690899142242689410b399628447d59364f53dc1e2668c12760669ee4985c95e22d1314146c4f44ecaf0a09b28d89592e04f52c4b93d23e898899ee558285210895642d2449e22b2282899a21429c858d130f13349e8f50cd564d92ec5a42755905093a4f5211724e424ce930cef0892420694847289091527c1ac5397635ca90c1282ac8a09592e20d2568b899a15a2252104cd6524cc13a44c844861115485390a71825644f48aa424e4b908a8930af56cd70d30e92ce9983a4a730d4727214e35cbb3c4eb)
(k 9 17 0x13a1a24851f06b2ec172b08d12423c4a7095a3e17c4e81765589d44caf1452263645d86b21c1b247c35a262b4c71010ee4f8688f127226650cbdab246ca734c46ca483da3e364bf03a51b4fc4fc1ec4cd2f2cd73097166bf84e956979612fe56c2cd450d946cbf1390a113a8082b255a024f8d912f31c5fa2615f62c57c4ccab1595cd2f0c756c145176afb1631655aae2b615e558f68f844d21132564a48ac93b3a43054115b3c42ac608a493a316305592c2182284f14050740c22c4e414e2fd5936427c538bf21a809a62e659a1e13a4e49090102b2808ea608d90d92fd03047cd91428188192e484a7080a062424e95e1567483649d43ccb05384353912e999a22566695b10e538af09793a5d8b33c413227eb29a28f878a2a4f45049e9820793446093d09d13e5c85c93d455210ad11f15a578488b924220e47cad29ce93ac1d21d65c8f11828a8788c21e22fc2e52114915e2fd150734f49d0ab09f2e43449d47c304a48d11721a29e83593a5d83a5612b20872748a8cd1d278878a721e2908204e94f424419c9d06b2ecb929cef14917e304568245392646043645152f27aa486cac210e8d89d28427410e65a921cc9c84e93214e868508d90d3264274508ce5585d89d305010979b221c2563d52f12f1ec21c9906c9014bc5d284524c13c42ec3c53323e14b524b0a2a04a6c8b0a7a5c85693d1030a4a2a4cc9d9a631c9e88b24c29c4f4c147c078b2a4e455284244990711222846244f9e25c941364244244d90f1305013a4d7))
(k 9 18 0x9588728a4c49d9591265385f08718e2ed4343c2ce879331262ce5393f2fc1b26385194e8f847cc71dc0bf2aca717616b13b28cbb8ab10f55ca713d1d25946c95f2ae63a5627a9f85fa4e0a743c939961312fc538c756c1dc1dd8709d0ab2e4a294e11621cbf0ab09f0bf5147710eab86095e132304564e927263a3e8180ee284c71760ee93a5e079304508978959e222a49c45a024c95e0d15e4555591e29f89f92f2e4264bf0a11e2202ac931099304688a69728782dd5147c10e579330af1133952713e2366395713114d14d2550113e28295893956394284454af23615e46cbb266b8a5e14e27c5f8aa95e19c554751ca9f859c4f90e15e3c44c98e10e264bf0af49c264a743cd938c22aab84049893e4f45f85fa0617eab94e13e2fc9596e0e34fc9598e2bc27a4c4e31034aca1a5e2723447488685449d0ee5fa020912ac6890d1023a42ecb929c304af13926263a3e7586086093210f27aac9e2103544909722ac29ce907725e9c82bcca9ea32a93840d951c615640c9d5650112115143c47ca8a720d35644e45555940c89881a4e80abe0f53c44e4ac8518f26884c889a025085650148410e7197212674a9a1e209f3c42ce788e3404baab220214e68a720f25c88f9d29da0e13b41c0f140c638aca1e9e8ab2f25387890d27a3a81d521143304564f11d21392563ad5f24d1505c8f15648a8d126613e58c72a424e84c8ac9e24c4305211a22e42e4a10872267a883a76718b89311313042e53915f2724ccd147cef)))))))
(br 76
(br 121
(br 120
(br 172
(k 8 15 0x85826e85a5e9e901155085aaa364678878d92cd370b315538d3d49c15e30c93a7a8a85392321627a43c5ca2aa186c9010af2fcb9896861a02aa880a9e17ea1a2e17e1d6968b2861a5a678578c34042fc67a2a25e71a1a07717e17e5a88a1c63e84385a97e14e344698d64e82fc51a1a8a85b8cea1629cc154428cd311604b97e1a635b3a4e915067a069e8ca13d33c3446c96e1721244b9661723ea4e14619e818a985a86d12eb2a7e27a0eab2982206a888b0b717e25c1d51734c6c99a06533c5f8750cf1a6669221661466084a9a614e0ee1c4970a71ec1a47510e5f84f8bf10e669d60cd364364b32bd1f)
(br 180
(k 8 13 0x13a30c4b8eb0c334c29ca90c312a5785784e9d65f8c1061a062244f8a193d49c4396327a8f93b11f22e6baca25650c8f830d034f433cd711f2169d8bf1b40da9ea2a1ae24c4389e8eb47c5789586b16635d3b09f15e35ca316311f27cbf274b911f2a249c2e8a185f8d71728f8ca0ca9589522a3654510d0d3068aca2285b92a1a6678b195e8f8879c62b64dca192b0bf4f42dc9542c45c4a9b22c634417eb1a1e35c9b85793749c9582dc57aaa8b88fa860af22eb182bd6322d0d1d4cd)
(k 9 23 0xaf04194f2745a8c88da5f88190e1ae2baa7a5e2ba9e840d2523e6b435c115034f56316316623e4ed0325c5189f11f22c40c499ae146598ca13e1951504b8d30cf22c594651dc21a368b624c4515e1ae23e1ad3b10f28c35c8f9d61ae9784488f90658cbf0a39ae2fd4f2742cc4f8a12d5a92e404540c6d33430c1ec97a9e1ae6d827d1f21a454eb0619d62064bc9d829e8197e0bf0c51f09335ca30eb23e35c51d4f14b4ec9d08fa0633cd32e44344f92f18657b5210311447d0b3347d07d15e4ac8f94f01dccaa3e5f9453ac1423e9ae23e1ae5f895a5e2d487817e32a3e2d54f12f21eaa82d4bf4342bc8690f0d719e818a1494b906889f10355c50a3e38c1d50d33589045cc31aecc8678c11863e830c6b8fa23e9d825e608faa792762425447c6b97e12a548d2515011810d2244669b213a17e24c979ae34422e2fc979ae8089799e4544941b41dc1dcbf1f4308114808ee349d64ec64440c8f92f404d712522a4885a942c483b93d13d58c13aa78fa33c27c518c125e0b71952fda91a4eb06796a48856ca1ac62c6c092d30d9905994519430c5d12a0d25b9b217e0e32fc7712a11553d3d0d725e1464bcc10a31c65f8519863e88a922364af0d9335710d70d72ea3e83e83e85f8eecc9d617e35c3ea9e33224a3e83eaaa9382bd171d64dc46cd76041ae33c4f4c31012bc93875664910bf1ae4ac2aa80a9e0c31ae34a1a495891272564349ba8a24e35c2cd45364434224d93354105a8b90d7172518af47c47d2719a0d74042fd1f11f514224515653342aab1a66296334d945c2d43e8b185ba3e23ea899a2fa488229725150d057a9e3349d92743d39)))
(br 128
(br 134
(k 7 14 0x608db13a4e9464e86929cbf15217315147cbf2aceb14507d22e608912cc1e4548910f6071a8e25c7d304af02bceb2fcb507d12b3ac5f83e95e5b84885984889d1462a44b97e1660ee5fa3e7583dcc11f45b9a22b209d95e3e8b544ca299e35215e2dc15e5b9523e83b9662921265ba8a16e2bccf0bc8692745497e0ea488b535c2bc53825caf22e29d1f0910f620c3b97e2665b8819ae33cc3)
(k 9 21 0x2b2aba3e09f44c679ee0c36047a9ae21645c81a5e959862b2759271b6538f701a6618ee8f91724e4f8609ae11f2165399e1131aea88ad2fc1cc459520bf45c12e938ad9734fc75a2617e1cd2b09517e24e898f710e1cd1f2dc59a8a2bc30c3dc5384f9ae22a579221274bc899ea0b317e8b9270b7166898958858ee24e8b93e1032fc69a2a09f2fc49cb31a624e5b90b47c49c5f88f92b27cc35140b713e7a824e488be6c96610625cd709f34c2dc44c6b92f22e4f98622635c31230a3e5f8598bf1465782bd1736d6f12f12b49c6b86b84f96e2fd1306b9510872a25bb326241aeb988b10ebc835c7b1a6aa827d7317eaca3ea993a1a606096e9384f9ae11667a161ea5f85ad794b497885a5624e9186b85652710b4fc4b4eb13e5b8ad16a25e2f2968a12765987a9792fd13113292226c08d71a633c568c09132dc5a8274a89d635c21cf50eb524bf04f98249c2ba609273445f84e8c13ac2dccf068a4e3acb316aac8488d70a32dc5f8194688bf42cb5a260773444a8a91162cc5a9d6bca3e9b82f86092705994e61a2e3dc5b830d2704acaca4eb993745c9f15e26e3acbf0db0af49cad9371174bc5f9ae12f0d91429f9822bc2bcc30af27c7b8278c315e2d4979ae1ee5fa262ca54c4f83acc13dcac860a5e2b235c899860ee40ca997e1ae2ca514a996e226618a2a5e28e35c15cb728c1d6a88af2062dcbf5cc51c4bcd71d61ee938b1aa62de54d131031163dc4a854a5ea28a29712a67aa5a1d63d5230910732dc6987b9d616e6b8544912fc28aac9ea9ba3e5583044acaf0a742c68a4e097a4e8a9860b349cf5057a5e2dc938f70b724e688939860a91f4cf44ce3))
(br 108
(k 9 20 0x1742cd270e329d451a633c0b31952f0a713e19e49c4ad45194910ea254c3060a365788791719e06b29c49cd712f22e13e8596623657893859a2e2bd830ef08335ca31170d71665c51b4f4c13d42564099a15a5088d88d90f3d422e618cf1eea288799a688678cd1a62362b4d70a30611464a8cd0d722e2ea4f51f17429d0f30c0ea618cf19a57b0214e14e21e13e7a8c324e358af0e350c22427cf51a649c2acaf0ab1462dce31490b71c63989f0775e4c347cc10951c40c315e3294e48827c913bcb98e310b1c68f95529e4f426e2ac4eaf289838ca990e27cf508b840a1ea484f8e35e4c315e6084899e1c6274712cc04e96629cc31524085992213e5588f9a6122578b7081335810f50b744c6685b98115216e899270ab33448a3e16eaa82aca295347c47ce32aa6194309106544c4bc938ba2745144e9ea28a21e2e89d30cb334559044cd119414227c45c489ae29cc31a205f344b70d1186599561423022dd1321e0e668aa611330c1425799a71a7208719e1d44dc3dc879225146513a5987314221e568599560ca082194a29822ac569ae28a06554c39859a1628a958d744c4f96e1662a613b1cd1b0732751f05d0a7564e325611b13a27c9135c25c47cb719e8989591b09744d4530c1cc186c0a265641cc4ba1e578114730ea1a21d41cc892dc1ae1d4731c65699aa88899271860ef1a66083d52b1de19e2f29f88d8bca7e77a265b88b9863594311711311caf0608af25458cef1520f5224578c30893342bd4945c8185b8544ad33460a1615e19a26e55c8b96e5147318628a60a366b84dc3444e8af24467a26021cf73045b8ef19e2bd5949c33c5b8a493d45cc307ba26c08a49ae0cf44c2de8b9032ac49d531c67a91b0a7a261aece8899ea4ad452cd41)
(br 104
(k 9 17 0x145032a8a30c1e4bf5943a88b8a72ac16e8987519a718b90669591d50d0329722fc2dc678e64485c90b0c13d4668668eb2fc47c2e41dc8f99a0f71dc599d630c508779ea8d87a853a3638c6691f0392e414e7a9862850f5e43ac668b945c126998758c317e8f8cf1ee14271833cb90cf54c7193742d650c598615a2de564c347c46cf50cd2fc5081d4c30a719e7a8ad2cc5ca7aa489d13721a1125f8b70a32ae6789193b3dc26e33c5ba3e3dcaba1608719e34c304a31371ee5985c96e2165fa3e8782fc114cd47c6696e23e5f8f742c678ef25e48c1147583a99a8d81ed1f0b34bc778599ee2dc5a50b44c9302e50f26e8f84bd1f0b942c935242fc21c52c930933dd1310d13a61889a72968302574eb0eb4e408a858488ea6683350d30d1f09ca3e9689ba5e172918604eb060a765c861ac617e1d44b8ef1ee6685f8f719aa2a3621623e52c5f8a4a5e328ad0972750f23e5f8e51722cc4582e4653045683e8ea1724e87b99a0fa33c568650b326e46c4e8ea48848a5a898ee1ca04ba263a8fa334a154445c25c1467ba2619a5f85b99e17e438b30b3244932921ee17e969d62863bcc30ef49c30c8b858cc328a8d89b9d61c63dc55d0b3343ac3acbf07533467a1a12642c678594bf3dd131dc25c44c8b8972fc998ef051a264dc5f99e21619e4496510b51c54c55a7a45cb73d541)
(k 8 16 0x2fccf0c229c328328bf21e3bc4f8ca488e5034cef184a310314e2446b8cf1ca3686b8cf22c0da8990d3343948a867867a2a3686514e578718578439de2fc931ae5aaa209d1f422a898aca864ac9bb3a0af1f5550b515e9e89b96e4fa2e2465f93a21645c7513d24c42d471552569985f8af1de719ea07d67444ca1ab22fa2b2859ea13a22671aaa28a8689e8f521a1c63d5556242b29e89e9eab491215e28a5641569e8b29127aa1612742c2fc6ba7a4e8ac9ee12729642cf51ee594ab9c612b0bf4f50b19d1273d4e31eec4b220af22e2c650d153346187b9ae3ac454668e349c3bc93ab22b22fd0b055a2e7aa9219a51440c57a4e10d42d2d0f514b0ef49ce32164b5130f51262749ba4629211325c938ac966578c397e5145ba2a15e2b2a49eebc9820da3345a8610cd38ca110d1c644c5788a89d2261275cce326ebc83e8cd524a9)))))
(br 109
(br 120
(k 9 19 0x22e14345ccf256166918539de38c2a6a3a1e09156449443d3714f26e48a0605f93a818fa28427442d594b440c538a799e2b2594565032822065647d38c5a4aca2a57a4e1c62b24aca18ef0508d27184f96657868827cb32bc9106789f15338c33d012bc2bcc71f53b08913b4554511525a40c494691034f49c83e89191b38c43d0116650d3b09ea4e488b490160417e8b838cb98fa2450d1553bc21e4bd01181454431f46910b4b41f4931064e88089d16a488578919dea8a5625615e8b91b50c4cc46c1f50f38d250b5122143594b985792224e81b3254446c87ad29eac62a22568a9015142bc21e71859c4bd5543cbf1669e9171030bf2068591513b38d0d16710d554ef11550d5930c29c45c435330a8a6e85a5a10d4b50127618621a5fa0623645c4bd012bc2e69b9010ce8690c3166c08b8922579454ac4054345412e2bc30cef18e958958c7434933ac27a5a42bd1b2a22a28193a16e5388d93728640c2752533c8084e840c5799e2e2998fa24480a1a19ea283b857a8e0c2274931810a11f41f47728a24430a021520931f49d33d1735c27a3b8595590c250448d3d11b544e31512245649e9261652b28691729c29c49d3d26e50c95a160ea0eaa392b1c64f445c0ea81a1a4dc4dd6527a93833caf256878878e34956910d125246679331c62ca879514e4cd0b38718aa9692fd2718650c59a164ac186b48595691692fca70aeaca4bc598b7186719331690b349c5c4b725e8585f85fa162aa71b128d82560c35a4d74f4a393346c67a4a0d318691a020915941a4b88b4986a3820ca3a4aa095916716e4dca18539864ac59a164cc0be598af1160ee5f8b70c233d0145cf5)
(br 128
(br 122
(k 6 12 0x13709f9a641d5340c9d2fc578b310730c2bccf1670fa2ccab1c691825c30a6e4bc2dcc309b8a928a0ee328b22cc5597e16625a5799e89848c9d1a22ac2ccaf0a917e5b85b8af35c2bccf04ba5e27a578bf30d17)
(k 9 19 0xc11171174dc71aca0e68789d16543443438c9ba2a4ac9f0cf0cf0c745ca71172fc1dcf7137256878919c6a788796f2b240c16f20d2b0a195945ca731c28663a0e12e40c6390754c4ac2cc5fae62b22cd0f21640d0d04ccaf43cab9631574ac31c4589742ca390738c2fa8788ba1a38d3b085a5625e50c13a53a920ee5fa2e22e8184f89716e1425989597e87a8a6184dd0325e4cc8589d8a99454bc292604692069b93d0b7aa6a782bcc72842cc5b89797e99a1e28a4b50710f10315663873116067ac6c096f27257829c690af31c31c9306795e3e849a8a548a298209d2fc608752451735c31c5f87ba6617e9b881a464bc8384ec9f0c340c5f89b92b20e3b92f12626e28c4ac771ee09d1dcc72bd1505fa0625e96a167588684e84a95226e6996e2e65c4a095d3122e62bab289fa821421528188a8a92bd476a424d2d31c54c7195510d5c44489d304274435a92fc2b433c650679563a82ccab54c304731791152fc9d0598c31d50d244312a888792d2c64b5712ea574b2b321c6434579822ac4f8b316eccaa2332488ee2a42bce91031932de2de9684f8ab40c545151dd790e312d31c618b315272816f1257909baf21eca7952578969ca2ca4b8911a62cc6399e3e8594af1662fc638b29ae25a858c304a95230c2acd3013ca11d4284611260c25498e2fc69061b320b235d792744dc7189718e3942dc6193a13aa986395220643c4b84398e34c5b99e3e8a98650b32742bcc3245810508bf59424c2ac678a913e638bf1862dd731391869d819e698c72a6398679520772dc598c717e4e89305697e308309869683a4ad1562447280ee4f8875e49d0c72a42a4d71a6286678c340d451330b992f1863b8c0a7a33caf0af0e313a3489f26e33ca9a760c72ac6186089b9c630c6395e33d030194912bd6556513))
(br 116
(k 6 12 0x4b86195e35c45cbf04198e1862bc30aa24f44894e16a1425391213e1d65f8891261cd412a2284489ae2366186b8bf4350b08915a1d60ca61ae234c63a2a0a91aea09490e55642b432922544cf)
(br 104
(k 9 21 0x1814dcf728a1de4dc7ba561375943983dc7a96633c619270af2fc9d45c1eaa99271274dd0b12f11549c668eb2ac4ac93853a16718938bf21629caa896a8e19a7b8cf0ad18271a0e0b30ee30c9d093aa657893a6e19e3984487738c1accd0e32850f0ab0b30bf1eceb0cf51433d3b0cf49c49d0b0f728e42cf509397e51c2fcaf21e618598eb1861ea93899a8a3352f46c24c24cad0ad166898858cf4b42a63344505b90d44c9f4ec304669420e620e7189d1133bc274bf21a13a4547192d43cc30a715614e3b84e92d21a5f8334592b41dc4b4f72cceb03a89222a4e84dd1b24a43d4903dc678e68791b11b3aca78b483ab226746057922a89825e95a2a22a8794f0c0af28993a3e8c083a86790f275135643dcac9470972b287a1a04e8eb0b344c752368a90d2443dc27ce311b3bc9187192f44ccd2bd510a70a71268a8f702cc4494f3dc454751cc3dc838bf24d5314533c13322a33caf0e63dc458a10a71792bccd1d4244bc8891950d0758ea15e2445199e17e33c9307529cab054a261152bd8108992321e578ab33422a434879592bcc30f7514e34e419a3b8938f7055a4e13e3acb31dc42d131864e8779c613a44827a8b889a2a4b825cad3bc2acbf1ee4982752733c2744cccf27ca98ad2728993d1ee10e1ee3ea564944e471a4649c1c60fac0a562b51b0e326e13e898ad2728a83e8ad33427419a4f83ea564e4451121950d07193344c7b93956427417c4e8ca4895e2ca24c2266782cd6f26e858c31272bc9d07326e2ac4aa7a09b95e2489d0af2ac893d541)
(k 7 12 0x1cc3489ea0e5f9229e933565491cd0b644435792929693a17e434564590ee116329221f49d40c17e3b82fc9d40d1515e2b21593ac4f4d719aa488d90d2bcf71910e55645e47288365420ccd28a7188d82fd3344c44c488cd4f49582745945c4f4a1a2a1d622eac8cd1aea492624e22622a5787790eb195520c3eab21271f4eb1ae04f43d2aa5e4692d59504f92a66835d5751489)))))
(br 103
(br 133
(br 108
(k 8 15 0x5f94617e559864dc2743c8870d126e72966202a785f88d9ae17e35d1f08b4dc4dd4f0ac93715a358a31cc0ba2086b8ca2b4876042a2b186994b4040c73948712a1d41dcc301dcb71cc21c4a96624e52cc34055914135d130a79661012cc25cbf0b31944e9862b418680a4e0b70d34051326e53c16e56966398a48458974045684baa20ca4e8bca826ba8a15653c65156226bf868ae243c544d70c30650e6898ee24a4e8a48d72265682ac75404b3143080a4e35cab0a32260ca6ba6e0b3156328ae06535c93a360ee22649cb32b42b2939e224e1e23a93a5f92215608e1acbf05597e8f84b9ae0571562442889d0f21e2244712fc30c9527c07722c870d11cc504d72dc2443995a1a222ca985d0a210f344650f2184504175712445041cc489a243c810ab1451741cd6f12d07348c93aa6808bf8952b6122a194f3c4b33d42fc5c45f89156420c6b89f16ea885fc9f286244b890f3c4a085e5412b4cd)
(k 9 18 0x24e1562a22baac92730d1f0c723e89816cc34ec31c2926387330c7707296f13e29c9d16e30c17e4e956127122558a087354c9b9467a89b82fc910c75152d0c31f430d0d0ab1375646045b0c3514548638fa21c21c61a4e09730c9b8a293749c9147c5145149114518e6190d2861f5031451531561f9ae23e4b4698c741c2d52f23e434c329e18e1a639a8a0c730c5f11f059a3e8990e1864883025a8e62acd70598e32a4618fa3b82dc598e61664887911625cf54042b41ae9b827d5112a66a3e23ea485f8b309130c3351f1131862826695a15aa48ee748638a88e622c22c911633a46b9721071511728fafe4dc47cb89ea49c2d4bf8b953c22a1d49eab217e664f50c49eaa092208727a2d229e4f99a2451f0c30f527ca789159c4f447d653a41068fa8617219a4f8c34356303351f16c718b30e30cd47d0305acb940d430cd4dc514668ee2e24dc5a53d08bad2a184f4cd14622c59c9d1a94dc2e543564f543c5640ca47cbf1664893b1ea07e30cb5404f1))
(br 139
(k 9 16 0x2e22064f8e239415661830c652cd490c30ab15ea4822cab2365f835877524751ea11b04730d49194b315a171194712442ac434434ab122b8a721222b42fc5682ac63a26448cd4940892ad670ab40ca19ea126224818c335c2c63351b14340d490f50489ae49c618999eaa49392cd4116f28a2b66390d04990d0e69ca2621a13a61a8246c23626e9da1e1b28988794b24e2bcf506ca269c9661de15e898f50f51de435411671dea4956688274d12e419a44c1f4d70953654114112a20c72ab210244c598c315e104364710d929246c911151f5711727486987b886926282514d344c364868af1a661814352cd91cc5f83995a818514839861868187d24e15e8998e24e5943b8933dc5043656523e6985f1811395649395e1072a47d0f73d497a260b7a725788f96734c9396329661830d8b1ea166b9852d8b5242b297a3e8185787327e30cd72ad010494d71cc2bc46ce917e3d4b30bf50c41866916236498b386c8d11ea2bc3644e9aea1857a0e28699835d2546c35ca1845a022368395956cc30cd16620e61a4620e2c65c8af202698a38a18bf404598a18b32027a82fc669ae0d73345faca17eb893925e92850c8b16620d4f05719a0d33349f09f09f3346b09f2542ad2f12f1ed1f40cf1)
(br 145
(k 9 17 0x2d4594122b8af215eb18458448458eac08a328cef2ba8988a9863e8914e40e507d28c48956515393d45c83a8b28fa27aa082ae504af41c3c90f07928c4e9eac487283aa724f44e90d564d10bf2a61720578b6a9a2627ac49a21720689568994f2bd6505595e5142f29c97297823e8791b15e21e2bd0711f24aab9a261883858cab44d4109f3355107a8cd276778519ee30c54429cc30d30c32ad1347c46d4309da3e46d0f0af0a31561222ac879394bd1308da4a21e9e91330c15343cd13d42b62c65593944c8d893a06a09660c35c440d5119a869b222627c7b87783655144d7102accd1cc61877922568a58a918649ce504f86995a89907504e90ac943145614928578c31a67a8698c715e22d1f1511f53921a46c15e8f8a79662ae8693d40c15128d3b1594f456430e4598651430c45a76a182e4619162b293ace46d0f059848a7a81859a1e0cd3bd0d26e0a343c81840c9f2ad1f09146d633c41c69d828c9b8e35647b89527ca092f0af20e40c71a4e0af4ec7d08b29615e9d90e045ace50d0f20e38c12283a4e14e2864f4b317e0bf22d1f2b62ac0f25a9c61e213b59d8123e83ab26189b82e8578578ea1b5590af15234c598fa2b45b1221595942a52d23e24c254d90548fa2bc5989f23e30d810f715e4895689821e599b22063dcab15720e618b395e0c341c40cb33c42fd37069956568e33d501)
(k 9 20 0x15313707a95e34c6baa687857a3e14634c3d4af16638c30d4510f2e5430a99b23c47a83d4f12c65c85ca8a81886a4e151364365412720b743c2d50d26e21e71a0212d544b90af24e1722bc71a1e25cd144c4cc838d31de1a63bc202838f723e3bca78d754c930689863bc6b91f28c34cb30619b23c4578b19392e466a0623e1e21e28f9721466890138c0a3345651531a25652d23e2022bd390c31272cc698813642cce90d309d3447497215343c2e5031de2cc9344c0968f129261a864dd0f0a1a1e9991f17328634d0710d14547c2cd4f0f123e404a70869e283a061cca28af4043e8cd1012442028f965206a884f8a9166748a09020b335cc39262e615a6ca722065c82e45997343cd144d7b1ec49c77812657abe31c24c3d8f51864b8bf05198e25c5f8b689844cef2cc7b82a25ca263c4d3016cd144c939c6ad8718ab8719ea28c52492a061e2668d743c6985ca2a1252862fc2fca19ea878e31de6188790149d4b0a09d23d478861aa652c3342023e9863d4e30e349c38cef1ee0d91511b21b2ac9861513c4cd1392a25ca3e10147d49080a0e2cd270c31693c4a09711ca92a0615e0cd10215a489b21f5510489b2ac8f50a8af29c9910cd0ad3d43e85792d35c489395041ae5c4728913a49c9521862b2394504f52bc6c89393a05b1ca3e95226649c910af31c4b9a21461ea365270b316a4f5030b9a06152514ada5a63814d27ebc9523e95910313e7a95e808a88d10913a4b944cab1131270a8a262f22a4d724e6c9221411668991f5145e48699a12e5c8a88a29a2a4859856a2609fa82544779562ccd71453945142cd51244e90cd0519de4dcd70d74f440d273c51b))))
(br 97
(br 133
(k 9 16 0x1071c625627c954bc4183e9ae06b9ea4ad2f24e59883a7e13e29c2ac47d1b2fc2fc1caa8a3e41d6f11b17e23e5385391f2ac0d69790f17e5c9a623e24d0d12f04593e8f90f16e7181dc7507924c4e8b930233425e72ab223e4f90f31cd112b1ea23e23e25e7a9ae4ad491a223e18ea09c61c62ce7aa1e1565c424e8d855ade51422ce3504688712fc1667a8419a22de5f90d2860832dc3941cc4ba1e27cb31412fce35642364341c4e32fc1cc8188712e38c46d0f47c2fcb712f17e244d7544d909311709111727d7f256364a12a24f42fd2b1222b51f40c5b88b91f0912fca709797e27c2fd3f0b496e29c46cbf47cd30a8aaa282698a10d329d070a1116151142a29b214b544911512d428a6c87d16aa09ae7485385fd032fc11708346cbf3d49389f92722ead8e955427aaa89e9692b2879c60e325a5f84b4bf14eb385392f56d0d081ac634c22c29cb1a0617228c9f1632fd0f0b194e2c6878a319a6393b28e2d243d2713b45d2b0b306ca1e1c69798e21e5f91750c1d22d286a8e244334518e90971a697893a82236a88b515924e45cbf5545a54327a17e95a0e7884ad172ae50c6b9071460c759c41cd71414acb7a4e24e292a285049735c1dd4b13d20e398a30c73ac58d034bc35c9582ad6f13a156a28f149c3c455a0e1a62fe81a2e5f89388398e2a258d0d034d6f2ac5150310331c86834d6725e28c7316f18e274514ab49d2d05656f16f2d6a698e18e559031634352347c18e2b6a58ab17e9783b92f27655c5b85f94e9386393e25e839c62fe31c256638bf34c25e958d3514a1859c6728e2fc438274670e6538a29492566385f92e49ce30a293a31cd743d01)
(br 145
(k 9 17 0x49c2ae49d015644b5811014f40fa809e250407d44c8f8932b2808a74e415e938d123e4e863907078a0e13941cc714e46caf07715620e54caf1160ee41cc747c4f83ba7e15941d1710717246c8097e14e1673448391f13d3655115912b29d0108a93a2e5130b92365fa1e6984f4a715e1b217e12f58ca74f48695622c05998e9795724c2024f52f27253a5614e2fd5b04acf129c4e89e8aaa4e4ec2fd5b4050716316b09e956c58bb95754d6314e61c9693f435591722b2748518c721ab886ca8a0a751458cab0519b22ac4fab22b2608b91072a62b286a02a88ac8b19590c717e6cb1615124cb90489b2a2a728fa0623e20c19a8f878a723a4a72862a24e829c4bcc098e25e4e8538a318e5585190e18e15628d392bd1f16e10d2aa55d1f2fc2fd274044ac1469c8438c70ee28d0109d2e51f454eb0aaa0e1e250c498959d25e424c50a2612686a2a0e924c256499e29e82a2b19713a46387508a9721d53947c23e27a788bca2a17247d3924c61043a7a4cc5e4998bca3e49c3c5593449d08a88a9723a40e67495614686aa22865c45653d13d4acf111f179454558f14e4a73bc0fa564668f52563954114220e47c87aa215e08b07531d134e4594cd09fa72335150795649e89d1131131f4a284e4af564434eb10713e2bc439162a64f4cd544d10e51551ca46c95a5e1575651f0c727e9c85649e8615c4408c10f52842bd811135450f15927a9383951b504d910f0b8a8615143c8dace4388799a28656c92a722ae27a87a56788638d914e21e938879422dc49caf08a90f226b786ca9609f3653307b49c75a5e4ecab83055924e2ac2bd3b41c2fc55caf14e2dcf5404e3)
(k 9 16 0x1a23162cd492725641d668a1a3043c425e4e4f11d47483a461524ac8a08669d25645c85fa924e43acd15941d695895a0e23630468a920f13a431d4956c2bc878b317e17356cef4351524c3a45c8779a29e85081d62d5392445097230458c3bc7595927a499a28f85984f4d309f3ac9387585fa0ea08ef3445c88685c893b32999e24e87484a89e9072728a8751ea5095912b22a9ca3eab90d0ce2742ae8fab246ceb0731335948d9151330ce9ca0e27277887a7a6883a9435a4818613345a4b290e2fc8a8839d22b6ac8ac8f525699850d252669c9e25384f8a707aae65989eab616e2bd13048956206a290d2365f89ca5616650c5252b43c3d41451844092a11b304f50f51d42fc9d077245491d2256284a186a5694942fc389ea0ca749e23022562564592a0713c4651229c9ae6c831d072b658ca592727614d2ba4e41dd4518e6994b24e898f508b1ea34c3d50f17b07b52d1324e24e52cab09d2960ab274488ce30469a6623e0ce7a94517e31c93ab613e9d9ae28622647c5f90734c86ab20afa5e898bf1ae1564ed0713b0ab18e89afe15ead8ac8c72aa8f85fd1f5144bc2fc8f9632ac2ccad91f1aea286ba4e16641cc752424eac85594b62d3d40d01)))
(br 133
(br 85
(k 9 16 0x9e9a626e3dd1310114e2029b9d61d625a69a0e16e25ce30cd02fa024ed131b2638698f70599d25052b34c2f8599ee05e8396e1d63b80fa80a261667598e19a3d47b94e1b226e545010e95a42743d4d30f54045a86c93d1526684acd931d410c716a405490932e4d70f50ee49c5c8eb19a41ce34bc2cc3345c87593d304a70eb41c51c978ad07711217c6c8809a22b5130f1334c70669a60ad4fd1317249cb71510b511331d012d23349e85b9d21165c9ae1b271a3e16a0f534cb3040453a4e8f9073041667586c9d27b8244b31d24ac364cd35c334838a71492026b849c96a022851331c112688f12e41e28f8d31b27193e07d0d9334a312722c5c814c5b9b215293963099a02339ae045a82544d946c25a116a091f0d9524499ae1f47898e0604d928a6b92719a1ae7aa820939ea6c86d0e9282598365492b25492215d35c1b4cd0faa88a481ac9f3d4c13dc19c4f8ad1634ac808911728183b87b9220a09ea688869e247d47029d1f08faba3a9224342468f8d223ea3a02206404e909116656896880a922e4d73acbf)
(k 9 16 0x24c899270a59274b4d719a55c1c61c6bc8ea12b2cc9d1272a69e93706bad21aecc95909f5e4719127a89b94123644c4ec96849a827b89398e1793dcf508f89344ce3344113344759264b4a90d32844541943b91f116698ad8c11ccb909b9a62de1121d44135c35ccd0830e62261042fc95a8a6b92704493a112a2869a6e28abc9ea0c75e4cd504113514f51423357114104489f304308811426bad216647c7b91321a31c938cd56444c1ca43ab21271caa089f3d41cd5138cd90bf22e1ee3ac6ba762822826baae06134c4ba3e0735042826b8ca6c84ad410cd1ae86ae21411ae254cd2b2282698b92042e46b89716a3647b9427481065f89f0772e42e47308f906439c633458c5a4ac88bac620ccd12319aa7866a8a15b3345987a9069d851cf521c2ccb934c59c2fd0d04fa0e29c3d4bf166aa845d5553c0bf12a0d6acaaa3aa6e0b33d5713ac879e209f90e43c9591f34c43ca325e26e60caea6e9f89f1c61c6b18a32668987a87a8e61824b8a91f438c22c4b8a33d4bf0439a21b25fa4e04597e9192d0bf2469780e35e4f52fd2704fa46699d628a23eae9332ae26e20d6f1d627a17e9b92f43c28243c6513a9382cd271d6869ae09325e0e68f84f0be0d24fa2625e2cceb31d01))
(k 8 18 0x1420b19ae55a023c435d1b08f9e20d74ec89a0269851cf13ac15e6b8309ee05f106638bf1014fca593324e2e4748a113a899ae5591b0669a22e46085c8d73c46c8515132b28086895e1010a11dd1319a5a45c83b90729e404f10f1202ac8789132b2748d269824c335333c48a8f70f13a4eb5941e23a4ac9a63dc8986089d1d27586983ba268093e0579562ccd71de3dc2262269c9ae998b48d91451729c8a59e26991b0f127275a5e20216615e999ae3bc3d42cc9ea267b8a2a360998e94ac9e9010808d92bd130d946cd71132fc3d451d133bc2567a85f99a2bcf72ac1b2c0880a8a21c3e93d04ea963dd4f0a29b28989994b564669a6126274448274893c40894cc59926749153ad41))))))
(br 64
(br 115
(br 116
(k 9 19 0x4f45d8459461f4508b711f156284a38538ab05593b5a4909422b22853d2ec04547d18ca11262540978ceb494255976958598551421761a49536423eac9226186c84547d3045b83e99e32ca90618d2244ad05687d4544ec55828c454a715a608952465d8cf30c454a94c41452928a9212842423e94627c0a72eca1282448154a122c0892dc7d05f2aca49411121564584490e282678fa5d867855a3629c8aa625481f46795230c5d92e05a545284bb1124a82365d8a31868a829d154c40fa2b4bb186b2922142254d90a718622c45461a921214f46c9156542928a8fa036a7a909491a430c3e9252ca4885393d11546d31061a368b9826b83685d93d5a46082163e91729e30565524176115915640fab18284bb4ec4f4c1073093146b1835ca34ec4fa4227a93860ab2d0833c48ca721653c614c4524d92e40ad2ac4ac2ec8da3e0952ec5f1de079254cf30c24c5da9e29e19e2554924299a2a2e2504d90b495a9e846c5d879254254a318445858cbb1861714546c93d20e558b70ab077976519820c317622e9ead215629e51ae227a909422a861867a360b8a2a364952ac5b88b0b927c1268a89f30423e4189f08b17c24ccb0fa548a095d0c20b62a4308a4916b288fad227a9895a22816e4a8a61843e88b224cd)
(br 108
(k 8 14 0x928608a330c2aa2a99a1460a3155812e424a604c28ca48828c6692ab8822e2442aa92986ac8598a7514342438c32e4c119a1171144599a5d8a71221461463297219a28c5089d30c4ac6b8b90b953c21c5c94208d9462a99a92b0218205527430545142618558c32562a4cd0cd2457152408a5d80f614c9f1429285985189749428ca723614eb388d85188a8f8ca5c8608c08534f40aa115333342745194e18246c9535c274668c122c35c959030d70a74ac5c84e9c62844ad4946c21eca92347c2b287a4a12a3350d30d51097a924ac2c6a49ae53c22e30d4949c4ad450a29662dc12b2ccd752446c8b92b30c9d04f4c135c891492a40bb28645d49254618b733541)
(br 144
(k 9 15 0x8b0a30a32dc2ba45d692ecd71ea1766687905d89d196349860e2224d71664542244e96e286638fa27a938ae82ec8b4f48aa621d6ac8389153344f414e6b96e2cc27cc73d4a90871ae3523343341ae438cd225a108d86935c66a7a454a933219aac8c32d42743d429c8ba3e5cc3d4aea7a53c0551a4d70aea3e51ceb5a4c29255a4a795d2aa2aa53d991473d47d08fb12669121e40d74f4f52d2454989520d203493a758839863341ee4e9ea2c838aaa1e62867292711f1f4aa8c299a0ab3dc3ad1f3d4891034c41c66685a98641d15564c10ae94f20e0aa29d1f6a4155170538aa92858d593d42ec1ae518ba9e6d496a26647c71879a162ec5aaaa2aa29e4950b28e1ae999ca13746c8f88f90b554266aa861d6347ca3b4228e47d7510b0448a728c3da3e51d691841945548396a2aa2ec554b546c759032d2087674d68cea4a654c2ab233441c2245d8759462d4d704f97653c3c89733c53cb391f0f549447cac96a66b5214e2166b8c3395510baac657c42c45d1b5541b4bb0b71522ac4985a8e330c538ae875aea59c23654ac624cd76a40d72d4971520f65399e0b71462a830c450d7186728cf1b5694f4b9)
(k 8 14 0x22e13d35c7ab2a3348905486b8f56548928a645991174f4cd21630c1e69e9ea1868387785ad0b4dd270e321655525107455590938cd4f485ad22663dc3352727a0f54f453c7a93d3dc27c2549e93a99a2e15949c7584b8a324e7aa1619a0cd21cef13e26e6b86b9868aa9209722a1d40ee5392a46c79aa21a41d47924c24c5d51528c2a6959250d709129c5d8cd4549f0f71ea13e29d152ad490618619e629c4f8914541c90b1953d55904b88b0f529c690ad1ea3c8b54f424c7a8ab22a27ca94c424c5a88d8e51ac4b88f90b1c6518564bb10f23697851a3e42c30ce311b21e47c858d615a2eccf5442b424456aa23c833c5a84f95a24a7192b544cd0931562d46782ac6796a4b85a94220643d4f0a30b524cc34f4b9))))
(br 121
(br 108
(br 164
(k 8 14 0x114519ae13e28cf50878d73046b9821ea4a8a31224f89384f91b23e24e879226883443449127c5188b916254cd2cc5480cd49d5914624e9793e29c30427ccd15229c872ec56414e688c12441164f8f733425e1664fa2e7a822e7a9822ecef0cb35cab1170870ab25c4bc5188729c6510f22a4f828c5d93e1466b8a10d72ac538aa5c811454972286538228548ba14e22c518911943a89790b3d4b30cd254cf03584394e10e2ed4309f21e599a235c27c558b312e14547c7a94e35c950aca2e43c5649f09511724e95a8a28a47cd709f11714e9784ba1e28cf530419e5997214b27c5c8d724e13e43ccd284c3)
(k 9 18 0x1861ae448910d722e2ac2248b96e7a8598b345c77a263dc30c910c32542dc45cef2ac5187b93eb083b84f9660972dd131ee1864a85999e19e51827cc31ee33c35c938cf2cc28c7b9132dc2cc2cd4525d610531164493a1ea25449861a862245b99a2862ac5b88b88b93e1227b89d06513a678cd2cc2dd5534432c598890cd33c32c448b349c3286588935ca90b70bb156668aa843c9d22e9298610f30c42c8b96e7a8608bb1562dc1aca944c0cd27cbb08bac253a860ef50c29ca18c31562dc518ca1540aa5baaa5c8a0808a50513584870973d42dc878a713e618928494f50f544c49c3b922b093a1225489287110f2548b99a07919443d250556044949f0c3304b902de8992e2f90b09116e334f714e22649c5d99e12542ca18f527c27c30c7ab1633420cb91612deaf8938f52750f344b30519862241ea44c8909f30cc11221866685b8aab0230cb907a8cd19ec58598cd14eba8658658a193ec5892aea6185556f28a66c97abe10e30cb709714e146334ab13e5c8b89812a6999a28fab228413e6186197607530cf515f122564126598c31562dd1329e16612261a7651430c28cb713e25c33c913d4d11ae11f16627c44c9191f21c489a221e2268f91625e538ce93d09f43c8985996e6187aaaa0ca1869e9ae6083bcab19e21625cb70689de1de5b94619e0a31ed1b059a5e8794e1666197212616e12613e2dc6b91613e688aa15611f42c9f12625c452e4618269221d4cd0cf0f512f43c2dc658c344c970a72446b86091309f2dc47cc312f16e878e61663044f4c32b28193aa883588704ea1e1592452734428c619ae1c44486b92a0cf16625c9509e92a5599a2a410e1866b8cd15433527284f1))
(br 120
(k 8 14 0x5b99aa88a711f21a454d72421821d6604b728a2ec30cd710e14e6193a13a27a61996448651c64c49e9821821c6619760b735c951a4284284890ea1a24a99ab485a8d733c16e6089e89e986348d10349512d41a46792a6686786924429c38c9f0eb2544f4870e20eb27c27c8711724e5b81ac9f30c67849c9f19e30ca31649d56445c3ac8b9273048916a4f8499ae0d70c13ac892ac25e8798624e334a899e059a4e6784895619a8785398619e1268f9ae9e85a8ab1662ec35c4f90f1170b343cc330424ccf4554909d0cf21c1f44bc4393a4ccd70d70d733d15149244a9)
(br 104
(k 9 16 0xc119e4f45b86584919d4b48909d09f1ee12a5b912125564cf09eab277b0214322496ad20a30916747a93a2dc13e33c27c43ca709733cc32741666785684e94e3d4509861425ba7a3ca6214e1546789309315a2297216a16a668898aa51424c8f9d610e186226a28f22ea2624f9d633569025ca314e4bcc119633c6688f9567a88f86189d1ea87825c9d09b9225183dc6792259a262dc25a3d51f1132dc8798213a30d0d19a12e14e43cc119e166618cd0cb0972cc9d16e3c87582451323e1cc1ee898b24988990b32c47ccd2d41462ac4f8a096e23e4ea266742d50d0ab21a7585a99a44ab21860bb43c770a72dc3296e2ec4385b9de5d87b10e4bc27c8925c5684f94e14e09e4f8bb21a1ccc30911121222684394e2b444cef10b2dc999568f8568b533c46c29c7b08fa264f88fa1613e6792614e27c47d0b21e33cf52e55109f0859271724f9761c62ec3bcab28c42cb505c92742c4f8f529c2e4cf0b7a5e33ca589785199e19e8fa360bea6e97a1e1d67b87b99aa8833c9311b19e19e7ab16166558758cd0b50aa5c8cf47c29c5c8ef19e618a14f549)
(br 144
(k 9 17 0x13e2ac47c4f9ae14e7a93a5b8659662d45d86b8659ea4484588722667827cac88f96a4499a19a4c48fa2a04fcb727a16e8fb1219a2ec9f224a10b709f13135ca91760d26983988733c4543a89511266ad222a1de3c84e8aa334c305589f13d29c690a711f3d46245a8d21de47c7d19a4484c58913e2624e9520899371730f71c68993a2cb3a05b93a5551f0b738c539ea45413eb986188b38c38cb9a2a26e538a99ea9888f9371c6c288a95f14e22a7787a91527c9b8755843acc288ba6e56cb088b96144ca187a913554614b08eb1ea1eace96e44ab26087a89986451f29c47c975442065390b35c2248596e09745c6b88f94e186778934f41945cd511ea1d62250327c24c818f533c11347c2b53127aa89853020faba8b9ac228515047cc329c2aa9795b1ea498e3216152678978cf13e42c4bc858ab93f29a4fa3e44847c859ae11f35ca70c351c27d3f09f4dc35d2f08f9ea186899de2165b84bc9333d510c314e1867790b19e9eb521ae2242a24f8b75ac27c5489333c2dc6789f57419435d2f13e2166794e0b715447c6508916e308a1a2a2169ea2e14628428c5094e33c4b88a93e61ad20859125b88f86a47aa3ea885da2e4f88b90b1865388993311f11727c89186778a88c31343d43d4a18a7224cf1a509794e30d310ef61515564b9)
(k 9 14 0x27a14e458d211512722a61ac222aa993708f9ea1eaa9aa211612e618a738c38c7a94f0d20d25393aac843caf94707749c5651f30c35c930a71de3e84fa9e0ab5ac29c4f90f1ae6183b8a353c22c3d4a71ae49aa2a482dc4fa2a22ca90d70f508913e35d1762455c49d2d1ea5b845cb713149c6bad208932cf70558f5224ef0ef24e09d42c55459a7a16e5d89f1de8b85b8819de8a88a9172267bab209f1593dc939121126b86b9172369e84f9de1ae3bc22e778f724e5649893e8aa92a08928cd1460e640c328bd9ca6188592657429c2b46b8858d722c9317606b29cab09714e678678a710342c40d0f0a706556475a3e284c34f44f842cbb0fa4fa3e4bc87827c5b91677824d1f35c1223e99e0b73346ba4a20643c35c7b11f16e12687a161824f8cf29c1c63e8898899c67285b83b83129c47c9f10f38c6504f8ca67847ceb2b4c35441ac0fa358cf25c9786093e2161e49119442c3c95a0bb1ad3d29c21eae9461220f233c5192e1220f2608a31c64f8a10671b427cad30c24c4f8d70b71e467a9e292604cd454b9)))))
(br 103
(br 120
(k 8 16 0x1a20c30339ea35cb314907a90f3d55914e3e986518b7029ca330c6bad24e84a99a2c821c979864f46682749108319619612281a4e24e3ea921545253108329212a5253d3345910309989d4bc771966b80fc49a920c4658725a8558bb1173343d4668d72dc12635d8105199aa496a44810f0f528cb3176689220a3274c31ae292668334b31175241ea558bb344950d107a9464e8e213a449b20599b2166a7907254449d225e0a7244244b349c388890979ae11b1dd150d72449d8fa1aea281dc538d713a9e9154c4a9)
(br 116
(k 8 15 0x504870b08fa6b8ad0ad186524ac885a622e23ea2a0b62cc618d718645442d491174b561115216988c24885b82b50b2ec1762ac518fa2b40c2b092289848986b282a42cca71164888713b26261848ab21553d0b08cb24412235d61174d90489a642c3bc8397612229c6989889f1767784984995a27d2158c2a4498549161b24b825c8b2ecd709712134c584c31764c5472e40659ca54a261a91f405d9ca85952b09ae448a4830d154c4950d712e12e0ad5c46448b8fa14c584488a30b32a456a661612b4a39860aa2a2243225c41dd490775cc4c4a4a768a82987b885ac2308c33644851f25412a22a4f92628c8f813e2992a6c828cd71262cca90950184952ecab16e2cc498ee26652427c548a35941ee498c34f4ad114cd)
(br 108
(k 8 14 0x2448981435851324e3d49142c1a222e6b8892ac28c45c898e622e9389e8a340cb30b32dc9d089945194a905184aa16b08a933449c0d525059a2e40c879ea2160ab166858244b3196879ea1222cc43d6723e939a20275173dc5d9a2a28a28652a405312222c7b2cc3dc4590323e5588915228ccd52445c25c3392f194b91130ca3d45993e24442c47c819ea618a19ca186898619135c41e44389543c9d0518792545d88311222c22c9133409f494b310f59ca182a8488cac097214e2cc32c5d9221660732cc9d42c1cc43c58cbb2446389716e17655a2621621e4e91f0a344c8698624e4bc50d230859768f82ce55a1647c53a2e13b23e539371ea44d0f25421e3c90b2e4d156422616621689946488a716e16642cbb0b308f9228598614e18621e5392a16629ca310b1467a8871132dc9d08192a28cd709509530ccd0a713e09312e2ec40c911952f09f12225d0b2e551)
(k 9 19 0x11b2162a21764893d1862ac27cad14e8f842d1f25c48c8b10f246ab82b25a8c324a53d0b10b1e53b0335512864f93d07919c5583595212f524ad0712161e49740c1e45cc2dd3d0acae65250f29e21e7185a99a978ad24c08a22d3d06ba7a9891513a09f1161b454ac62c6568a885aa064b59916915a5d917334558a70da19a4b8b515a2a4d706b25ea3835d0b10b29c4b8930934bc4fb525c8668b18b52a25cab21721724f84bcb951c728f20b506b89e27c5486b194368ad2e48912f0cd27cf54842d47a88785193a4342741ecb29121462cc9144c44c790c882c93a89a5a13a2ccf55640d60d64f97621e4388b0f225c7a9721121e45cad214530c38d0f09713317646ca589730c30d0f1ee8b82685b196938878cb065a1e619ea0ab0792cc24e659864e83e9762d45685a9721721728797d0b34dc558bb2450b5242e447d5910f5247a843c4e8f55652305c8f218610f26e48ade2eca187d12f2e54904e996122a495156454449d493d50b4c4d10489961652c612ac0ab224425456ad28982dc893d428c728bb30c186248599eaa48568d72a424430d494c541))))
(br 133
(br 97
(br 79
(k 8 17 0xea24e0ea3c9a22963451f22a41cc124ea48a49422b29083a955087524f11310e5242348f10cb344ab1152a25c897821d5947c878ab24e1ea6b9b223e41ce903a8f21a238c21cf52c223ea492b3641ae21cd95041a23ca622d290863895a1e7888f8978a35246b95623e0d947cab22a74ae20ac9a2107164f12744c43caa221a0d347cd12c221e718b08699a2334509ea6c81e44d2e447ce953443c454d1126107454f124223e1d6839273a41aca485ca3e43d510d320e43cbb08321e23e6988a98e538908b938c524525312423c42d43c4c1564750554f10a34c438d215645bc24e3c9a23c54927420c298b3093a56658959ae1467a8b9041996688e3364095296a48a334441cf111f1c66c8839d20fa6b9569d878860859d693c4690f13443c82c8d10961dc345271422ce41cf152424456959115334e90e904b9d28a9212e42545095912212a4e8cd17204b2cc508950ee2e4f5043ccb564d136517)
(k 9 19 0x44cac94309eab2938539172e429ce90a394e2d5070749566c831cab0832cc31c7494e18e5c8729170b9554b71471822845ca0e22e2828395a2f85085c86c8ea0ea5996e1423b8a70c61d620e44c4aca734d1709720e558564c115a284564f10a112ea48899073a441cb90d329c6c90e1b20a134ce90bb3041b2a48509d24b8284bb09724c439726b8b285ca5a3d435caaa920f11a4a4ae21ae7484a8d7364172364c70d935c8386ba92a68ac94912b3c45c9211d22926b86b9b28b85e12e24c41c438930ea2e25b9420d944cc19462922b2689211e23a45c43a9422a2524989725383c4b51722923a4a88d928441c63946a682ec48a0e1a695869a261dc284d745c12b304a71ae1ae7486b9b218e898e32ac4f4bc6b9550a31ccb91562b4668951552d44e95909d94d2e44e860ad29885c9222420d22e44e9510ea4ad69284305490c729229229cb90bb0ab524870b9075564b7344146284b7149176638a49ae6c84ac970a135c142b2a0e22e538988cd2460aa50a7a2b4e947c1ea9591f1c62a2658818454c1524292608ea29219668a762922dca10d72e44f4ac949535310d70718cb56497172284564b736428425cb30cd32c518b71450d213d1a2b8ab245ca73c50f))
(br 85
(k 9 17 0x488668989227b89720e22619a8b92e3dccb2622e4538d30a738d470cd0e622c51c688ce2e43a96e14e1a25b8699d23dcad07515a638688b91b238c74874a6e1823449093d3ac41c658659ee24263a26728958278770e30ad34d131662629584b46ca265d96e0e5117304958b91764387596e15925a2567a94917cd341c1a6ac83c4d33d498927176538608f519a364f71450ad3d45a4691315643d4988eb5242eca906b36422695966638126a0aca3642cc69a922925c951262484d74bc13132c13cb91765382b5710d351ceb07594e638d91310b4a62608890e9564244244e9152224f12a217664429ce915a61d211b2ae82ec8916e1766c86c9491ea3349898e688988ae8539d23656916a6b825cb714e32c19ab48909722d26c9ae2d2484c717148d2509718e19a818908f13ac34d4916932c27a3a45c9451b2b494935d1747c38c0f5225411726083d498a4a4cc49d1712235d491312a450835c890cb0fa35c509252a4182448a947c2a5310539d61ac5d8e32e521028cc11967a8638eb176ac85d90e1f41d63e892244668a48e31132ec35972172989a2071907524eb19a1523ad271ea07d32c8a87594e38c690f51460a732c75a4e449e21152ec8b8a70eb224224d73a438c35c668a61ae3351711f122334399a222c1466585311633447cd13d435cb93649f)
(k 9 18 0x4849f96910729e3d4a91721270d32e54f34453c549371275a4f11653a432c3453f1ae17cd9065aa235c35d2147c35d0f1410d11127a8cb5048791f5641593d4731ae334d912d4844846b8f51b25083d4758cb56450a620cb334758d93c420c5d8968638d747c3c4cb48432c60a8219a3d45c9a21165845c8a10a1344d90d91ae8787b8b29a63ac659d243b060cb1cc3c87d1593341827a8cd1426c84e9ae2623d4ac8f11a2146274549b21ae3343e8a312a748a20a9484508d1141364344f50d71b2748719e24385049093124c968f51e275ae2191182225590c15a43ac6b8cd04ea42ac8f52a41271f42a4b5484a28f528416a608f14c43ac6b9330d71f42254f2e455c34c8907d32c4cd3d3a413a458cd1726c8564d90fa44c5c860466912095946449ea5a43d4d90e32e55126268a9a3122ca748aaab22b23dcd912b22a988f12422c22a256474aaa434a78ad074a8e555130d10d11721fa621e20f141d4713c72a7e2ba24a6c8988ac89badea89a20b19ae28c254d35a4e9065a4a29c6ba421a22d4f147c2c24dd59092a625c8194b92242e46b94212509d4c447c89484a90448f52d2a88b93443dcac8cd1726c8b09150b929c4592511224a6c9d21ea2d4759e24f83046c9a60833dcd10669a26584c48335c998254cd3c50f4ec14e348448fa24a4f4499411694b48f8449ea6080b66b8eb22620d211ea242ac9521ea13a3d427559584448b0865ab2548cd1426c804f29cd312e31d211d65c8508549ae3ac4a959159304568448953341426b8972b21aeb089d91f34c6c9727484484aab22e4d10eb16620c334d33c517)))
(br 97
(k 9 17 0x13ea489389eab24e89e8bb05927aa492619a56515069292b48274454c70a74ac9551c9d0cd4544bcbb3ac2ca7597214e2e53d5248785245f21e0f24f849ab26980f64e89f22aa48b93bcd105d8970bb24c2a96a2dc55a7a27a15a4394e27cb91690b94f51513a0ea455590690694f4668b92852109d0a19074cc645155645083387b06890719c6087aa8e4384e83b8a74cd2f19aa49e20979ae47cad16627c5088f9594f43ac3ac9f13b09127cd70b09a6b1897107565150b914222c6693d3bc5848f87791f1492b48689da868a85c8a495ab283053b12e485070ac82f9266086097231c4b8cb12f24431c9d9421968f8ef4f4a73a41dc8f89f13d29c9587493d2c2274a284e92a27a1dd4909d2827a8958a0a7a04fa92399ea6085389584aa924e89f0ca1dc911726b82cccb0b335c53850a5e0e6161142539962926ba1e1961967a9251ae4f83987a97327d1f40cd91170ab1511d53111f20e1465d83c94e688608ab38c8a8a096a0518a092a3a91716428c790418a73448727443c43ca313e24466850c932625a8538870a74f434931274f102aa83a6620e7193a5448aa4223e10f47d3b0a32ec28ca71560ef1c61465d83294ea89a22761c641c5583290ea89155645445d853a7a455212e447c13e4ccb315929c43c9399656c172aca3e8185089d44c44c44cc724e10e1765387543c5644e8b747ce3364053a5e4fcafa0624c2b4aaa2e41d3d0b712f13d3bca720e14e5da661634f440d3147c2ec50c9f16313e7787791f28656877a568a847c584a740cd93a523)
(k 8 14 0x1ee2cc6591317634c3045c8d90c11544546c99a0d927cb285c9caac899869a2a17c7b08927c7d07b3642e4551651d6ac8608d91122844a8ad1a56108fa262c6958ac9d64cd2f3a42e4699a21423ac6c91f11f1d227d3b01846935c68ae22d2668668d9564365270eb3d4f1089a3e4cc7b8448778779761764e8899ee3485cc898d28fb123128a8d74cc8f853a2a22a4984e9761ea7b875075a4e35c890892e49f08f9a646c75a5e1d22263bc3354f23e23ec0b120f6548f51729ea42060a663dc68a5a49c668d70ac8b219a35c890cd3c4224a924c0f73448932c3dc548ad0d71ee669d20d13dcf5017c731823bc5da2611222c4f49313e6b8598d71ee7a8515611d2548cd36541))))))
(br 108
(br 115
(k 8 16 0x4894105e4c12452709d15a4ac80969654285811491821828087baa29d828210b23655916608cf2444a86395a98822cb30af13a5684589795a5b8a112f1311224a8979465d88584fa6e1269889293a16e8d98209f4dc22c8b93a13a8d84595613e4482ac309224a84e9172362a25595a11b22d312fcd70c712e58c9389d2852f0509c6438a308b07140c9397e0e3284791731c64acc10711a412331c5591b21a5044352b4c4718bf0d24a86b86ba5609d19443c57a561714bd0d2cc1163397e21a3b9226184583993e1463b8558c7051a624ac71986116544bb13e0714c42995e4a828c610731564888350422ea091228238c5049b91f5e44554908d90b0a247c8b4c4a89172b4cd)
(br 121
(k 9 17 0x5b84f9ea35c578a30e324c44c34445a3e49cab06b8f71de5582ac972ec6785d9171a622c6b917186608f51ae3dc49c5999a5586685d99635c619e21cc9f0ab186518224ab2bc9108b08b2ac2ac6109f45c2ac5791723661839838c8791f2bc8b8d714627c4c51b30c46c9330409127c878cf11634c8d97622e22e4f90f25c4dcc1344950e31ea10f38c1ea4f87747c8991b30c30c30c7349446d170912627886183b89f1173d445cef15e186989561172ad370ab46c2ec578618ee7887a9332627187216e34447c6b913202a982545789f30c0ce3ba4a166308779a25583981e49f166619170ab34418c59a36168254ab13f23661855a2e53c30c9f15c21c518953c42bc405951ea71b1250825c4f8a317619a2dcd715e1421a24f8a321c12e308d133c4ac9891324c7306693e22c578459267182553113124c650d707b99a98860a4e18233487066a5e22c8f89f1de39845c7312e28c9288f9167a95656827c25c489a2598459462261166b86b9665686595e0d7196568af21c09723e8b88b95e15e7b9961225987a87335cab0ad1a224412a299132bc12a81916678394cb0872b228c7714b11323e1dccb0d72b48b0d72cc5096e12e0af25d271464bc8f82f8b320622cd706584a9664ba1e15e43843ccb16635c5191f33c45c564af14639832c5592b1ae42c49d172542ac6b0d11e45193e0d62ccb730c9d)
(br 103
(k 9 17 0x22635922339172449b8ef1cc0be488979de5d883059a164589308b0e644c892ac4b8b70bf1662ac12222c7b8c742d310f74ec43859819c8f8b3244ab106938398bb1161e42450f30c12a5d9124f88d89319625e6242889192f5650f0f1156254892bc28230cb30ee27c2bc3d81844314146c579464a88f8b193948c8b0911e42fc489121e25045249145ccd0951062fc0ce598b70e26b85f90e1e240c43a462262bc494d71149985f8b726222c144b31031e22bc710f229822c5f92216e2c8578e217e78a2e0859132fc8b8b30a32267aa8217e08e18c9524428cf1091a6212e12e5f82fd6321e8188594644d5905f91340d710bf3c4710b3065a4612285a6252412e98a8617e8f8858973d47930c24e1ccf70911063c8c30af4bc43847ccb25430c49ccb0672cc4b97e0254cb16648a160ce5f9566893a1ea07168421c51494495610cd5c48084a89284b8c281889a3635c60448ccd1ea77a8213144c439a20c2624b887a8cd1ae27c4e89710e2254109740421cd142c08225c44a821713d471095184688cd45cad)
(k 9 16 0x2fc24e5f91f0ee23e438a10b32b612a0eeaca3e63a060a131c4ea260d12bc49c9d0952cc274ab0950bb1ea504af1566084e97e2dc3d49c9810c74c4a138c244898c10772844ac7a87718222c22c9f0a4942598bf35c182286304d70e2cf8598ce4e84e8a132c2cc46c7708d966226508d73d456c564950a144d61022c9d2444a88f9965fa060cb3d4698c318213a272274d32b289844ca12827780b24047aa821860ee699e22849d03493a27d6108b304d711f1421566b91209d504938b08a113e7a8639010c2349392b46696e8b88b87a8f134410e3c4d16243c52726207718e4388b9ea4cc4593a14222cd70c71420e6458d12246683995118150445c20c2cc41504a89ea1ea9d81067aa829388f8f54c425c4999a0c20e646c8b35c335332b418e9b8b316e44c24a7a887122698952b4184971222244c4a113a6b8899a213a71845d131ea3344888b9ae16344c6691611319a274c73451f02b4f51146b89123e31c568a13d46b93314c24419d2734445c6899a1c64593e1ee32c9b86399a1823355908b4c434432c9f2453f0a895a14135c68a6209127468a4e0ad12aae89d44c40c2548b176122518585412b4cd027ccb24422d133042542448b09112622cc10f12061e28b93a24e46cd13d4bf2ac1564881225597e11651812e559963c4458791c64f83898e2dccd021e5998e4a81ac9f2ac5b8639ae2b27198203ba02438439e21e4544950c728c35c78a5e09f21e488a325ea4838c4f91f12a1ae48931146b3838cf50e33c4a4891262978a18639c6a5ae223e4c42ad5127e899421c61cc5bca59ae43c28244cb325c2cc27ccb1754ac6ba0612e52c5096e04b16e4b8a32fc1a2978970bf43c8b9e212b0fc4f8831a210e7185195947c292338a0a6620cbf49c9d30d0b))))
(br 120
(br 156
(k 8 15 0x1ea1ea156668e2678689e615e348544cd36c19c30cf30d219a2fc3e8773445d9860bf344cf27c5188b8cf2bc34420e6899e1a42fc5792714e79956061a02879230d145cdb2440cf2ec5f9222dc256489b612322e6785d8a315e7989391715e43cdb3348906d9962ec45c2024890e122518b3a4e2029083b9b66a4244638bb1230ef45d630c749c908d261843c8388730cf5030cf524e2bc692dca10eb24e1e622e434999b634841c9597649c808499c633cc30a799e1e62fd270bb2026188688ba6633cdb24415e5945903e93e3884f98623e34829d0123e33c9156459449847c8b24422e22e6d94e1b6518f322448d51334b5)
(br 164
(k 9 21 0xaf3440ce13a6081dc838f610e339423483e89261a2e0af3446b8f50a0a2e46ccd2242244883e88914216a3449104e9d6304690304eb1a5592625584c43e9822fc1766899e1763044e93e7a84f8bf050a5e304304c70cb1824bc9f06d0ee45c4597e3484b89261a161d625e6b8c305aa2e16a2bd0f56443d3119a0d722e6187b13e42ca108b9271ec6981ec9d30c6381f46b8989424e8af0a12acc124e2ac4fa2a51c9984fa1618617e7588a9ae4e8695674f40ee4e8c10934f4a108a8fa3396a254668d20618bb16a3d8d21c825c57ab22545d8ab1242d42d4578a2304d107d0c71a44542bc8a9530fa9d829c7b1a435c46c7b216b188ba9e19614e2bc7b146938859d65a8289a20578f63499a3d4144624cd2540578fa2d49714227c69304890579962fc28806729c9997e2bc8b93a3485088a9a25d8878670f66183499a0ce1ec0ee3d8858448f65f8a710d13d46c43d3322a658d25a9226d821d590fa30c12629d590c127cb519a19612f1222bcc31a61966d8bb2842b24bcb527a36cc113d2fc244cd0a12546911f1562bc4f8a7124688488538539423485a8d124c34453c9385f95e43cdb21c47c32d27045a4e2fc690c11a2759560cb284348c127c1a445c3e95e12e28cb53342442d4cd1a26785a89115e2885a86794627c334c10d72ad41224f3)
(br 172
(k 9 19 0x2dc2dceb3cc3e9170a7a1e4548b89f36c42cf513d3342541c4bf15e0aa1f41dc344cb2bc538388f52fcdb04b9172bc3acbf3cc13e3883897e0bf1c424e389b65782994e61841cc30831ea67877116518b70a722e49c40c43ccb30c498938779866d8938c32dc42c8f9173d4c127407715647cbf07597e798af0bf34c033a4e18c5327a2062386b29cc309f0a72ac2fcc30ab17e6d99617e24e1f49991736c32c24cbf099a4e1f46593e6187991709f30cab1c45b8758f30b721c3bcc30a190e8b85f9b618649c7d3049d0f30ab10b2fc9115e1b6538b7182668d208742c718609e609f304db13d2ac6789213e13e5787596e1c62748a9b619a27c33427caf36c25c49ce327a6184b88b28c25c25c419b622c9d1c438c759261e625e6784e8cb10627c27c4e8ee6d88b8eb24cd109712217e4f9151c62ec8192121a25e1dd0b25c24e3e8770e320c9f0cb22a2ec8592229cdb123065a1e6d8ef24c8f86d90b45c49c4f5232161c68f9172ac42c6d96e2aa50c49ca726e1568f8b71172fc47c9f091434f31a4b5)
(k 9 17 0x1769d8504bb35c35cd30d348c938539d61761425b8519821ea344344a149c488b505aa0217e56c8f956554eb0f523e254cd42c49c3d45b8939820c116e2ed672aa75a1616142ca099a4f8434b503e96a47d27083ac216a15ea0a1a6685786892a47c909513d445c819ae678808284cb4ec538518a9a9e33c7d2028b91b22a2a286854cb54acd70509150b522a3eac2938959d614e2165d8c73d421a4acb503d3d4d110125410b5852b10b2026892229e1aeca9820b0ac68699a6d813e579422ec5f8950cf08b35c86895921151434db0a1344b511f11f35c9388091f29e3e9820d723e868e3334f30a11ea0a13445047a8a145cb7075a821f42dd171424f81c86b9421aea09e61ea0638fa508f522e1c8d110d334db08f99a22ea099e089334254eb09f12a1125388f9310fa55a1618222e5b93a21661832c8b8c327430c274bb27a2248a95e2dc2249e84e9c642cc108b29cdb0d70cb045a626093a13a578c308f917224cd3cc42c2068583b8d60e69098612a30cd708598643830c87053a3e7a88f9ae5584a9032bc42c256859864f832c9515e21c50cc30b718649d173cc1ae186578b746c8685da1e1768b830d3d0b73d50b0c321e49ce336ca11a569))))
(br 128
(br 156
(k 8 18 0xe727c8687384f98633c8395606715e6185599e318758c095e07734c594c08af146aca2649c2269192f1f44399e0c7604e70873ac22c28caf3ccb50e70ab23e539ea1b645c950cf24489059aa616e244564cf15a31c890d2254790db09f1b6658e716e3d41e4718578b50aa122868579c615e7a8399461c9860fa0671f43d428cc31967387236cc7045d1331c22e638db2bc0ce6386d0c709627c7907949c0f45f5272bc2bc5530c30c36c799a67a85592215e2441e52732c6928408f892224ab1167a87a98e0ab30c798458af2dc7d0f20f22bd5902266d95e3cc49ceb2ac3ac6da1a0579a63acab159434c3244244798eb15609344cb71590914bc25e67a2e5796a2b4d1)
(br 164
(k 9 16 0x69834942069284c704e9ea13aac98220617e3492216a1a6638cb5bc19c47cc11a21ae5095643447c5f8f50491f49384e8494c45f47930c2742fc9313e34838d0f23e16130d2713e4dd5930418143c9886ba5e6194f0c327c30c1a47d26227d272842b4558f5073224d110d0695843287312725e45c32cd709d1d65f896a3e559228581ae44a0638c6886192a03e9ae5a8c32620892d49142c2827a95a67835d150a149c2846795a0f74544547b8d715e53c9ba4e608939a2156182568659421565a8cf09ba4e6883498618617e6baa68f830458c5f986564304f51ae55a2e1d62bc508951861962d491434f30b309513d1c654c55871a1a5098633c30cc70338d25f813e758c32623c9810fa31c2496a1561371566b99e2fc7585a95e1422bcc71ea4481d644b023d422c490871863c9312b417949c69332045c9d5d4ce955332de8fa15654c6394f0a5a2e1121a43ea1e22e939ea5e42ac21c558af124b562422c124349860d2538b54c415642cf50fa1e47184e87d165710a1312142bc8bf0692243c922609ce22a22a4489994f30468834460986838a125e4b422c0f2618af2745688909d13115ca10c126231c5f8ad53c09d564c31ae2fd330c33450f030c690694542665fa5e488894341a215e658bf0f64e8890c31960fa579421ea568ac87d09130cc145cdb)
(br 172
(k 9 16 0x19c1b65783689f29c458798ee658298458db0ce0e2558299e6818a98819172ad272fc19649d0b0979567587b95e22622647d2f03da2681889a4618e8581ecaf4ec38c658c720647d2733c22c22ccf3cc8903f07b116188a72542cc0a66d97e0448932bccf1d621c33c9f2d431c5796e2540672fc11c36c5329c0c46511720e47c9511f2465993a618f212332c798799260a632c579b60ca27475867867a1a274af2d430c49cc348c4b879a2e1868593a25e0e61ea4b8598964e95336c6784886d95e27c638f52542bc4f89d15d24cb50af2dc791561562fc29c34c7196e0979c65799e5a8156658932d4f305f92231c950bf15632c5b9b6449a211f3ac879070b708b27d532c22ac40c838b331c14e49c5b92a0b72764a8f2274e307d09d29c6906998e0d20ca5598617e47c30c7d0ee1640ee348924e93745c44c3d41a4ab23e75875a062261560892dd233d42dd3b2066985f89196e718ae99627e53c54d1f29627c8792624e584878e318e52cc342c4dc48ce311733a12625c558b75cc2bc6387d15681a2610740ceb0eb55c22643c8b4c43dc8390f0af45d3b07922e24443c5b93a6187583ba2e45461aca6d849c65889aa630c5bcf52743ac274f511336d3715e0db0d33d45ba6e3c8658f512f2bc938579867184a8970b72746d85793e2481164e94e2dc2dc7d15e348988a723e11f1dc458fa5585b89713729c578930971131ac9395614649c47cab27c893ccc1)
(k 9 16 0x919861427984e8919b613a799273d423ead9ce0b53ac7a8a7244678358399663d44a89d15a154688a20e313a31c65b4211330cdb12233d310e705315a1b64e8919c6618eb0a142c226618db15467ae218e2743d427ce312220c31ca717e618538af16e4a821c6998e568799331071731ea2b55312e10e25c499c629c329862440b48b304690459261a29389715e2266894d2dc4f8a143428c0fa29ec096a49d0d15a6785a835cb528c5389f15e254508ad39c434609b60678579268696a2b561067a2e0952dc508a314e8588b8cf0fa4f842cf504ba162d51308fa26918af19e498226ca98229c21a3e8a7284db0b51ea1f43d4af14149ce731c1f41465a8a10519e633c7d13e0fa6da261b60db1f54f11316a79867a7629e284609ce16e0fa67a4e5785a9d615a304f538c16c29c25c7d1a44886b12709f2451f07d02b95e4584f04f11635c819225a895075b02568658b718e0e63e92714e508304af1d61a623e759270db2bc913442ceae94b2b64f4a6885889a5e21695840cae9828faa219630456a2e1a2216a88d7504f52ac89))))
(br 104
(br 172
(k 9 16 0xc0a6e19ea08af13e3e855cdb3d48fa263d4438933cc22ea084995355c29cf330c36c33c7a8af14d370cf22621c30c48c498f733d6f13136ccb2741e636d6906793ac084e8970f33ac13a6d95e20e61aa28681068999e25c7990d06d8f31762985d8971c49d10d2dce308faa266812e498438f527c27c538870db10e3d4bb30c9d041d1322e15344cf3274274799c63984ea6e6082fc9f09311f12a2cc9f3cc254cf18621a33c27c8b92a0e66195e06792227c2ccf34dc638c30489e66094e18e5b833c4394e2dc47c1ccf31d636c9f0cf10d54c639265a8578a7166304858f30b52dc2bcc338c4f48f9071c652c9389387342c4b819633a4e0b0a2e658e611732caf0b31ec1ccf50cb25ccf043caf25c2cc7b1ea14ca59270af09522e4b84aa4e659b613e14e45cc30972cc1ccb50cb49cf32747906d886aa631c7193e19e2448695e1c65388f8c315136c679562553911f1ee4f41c64f875848834d1f17e60976394ab0434ab29c5f90f2d50b13723e04897655a2631c398126899225784b9c63d42ac538b710f2bc1cc911c64a825d13434cf0b50950a71822d43d4b719419a4f87a96e2ba6e21618227a44c9124e8f88f9173d4ab07d10e304669c617e2ac33cb5434f30a88b515c2d4579c615e6081947d2442bca98b71cc15c54c4f92f44c305072ac15e13e918ab5450d36c89)
(br 196
(k 9 17 0x1d6236654669e62dc9083355136c6784f879986236858859b60af544cf3d41512a624d151c66d8a10a70cd38cf312347c47c508c742c186858859b67a8244af15a274cf4c42743d4db1e64841422750b1e63ac6d86d9ea988cd5a41224389f41c5b8bf2ac2ad1b19a0910ab1f5130898fa9d8eb024a367a8b099a6d88d92f0b716e559768987a8e653c9d8559d60b713e2fd131d6a988d99a7981227a8af2ac8d99e0db2d46685595e33c75a1a13e12e2263e8b18f3334b72161e617e44d0b2ac44c5788d8af604cf0cb22e04895633c9f42c2acf33d54113b23e05536caf036ca11f51307d3ac0fa6d90b60436cf50db33442c6d93e0f52843d4bb14e2fc5a8cd0f51425b9e607195eb387aaf247ccf484890c108711f2550b0a715a334608b53cc29c578439822b421c5795615a1824e92e22e4a9b622a19a23e859173049f04a9862b47a99e060a165581f42ac9142ceb05da167a8cd0799561567a8c719a8b83d49d92746c24e5d875a2a558cd1c66d845cf508d9229399e44829c27c49c2968d97d244a709331d0b0aa6182750b3d446ccd09d9630953d4938cd30c63a2e1221ea21630ccb0532fc9d1312d45bcad1172bccf08da622a675842c87a621869d85fa4e126758872742444c48793a5788d8aa10b2748b861a367a88b99a24e42c8a8cd0aa719b63ca92056a2a1427b891915254db09533c5b845c910899221227a99e22e508489b60f52ec41c8b15e1b66686696a24807d48c45a0e24e8b99e0a13d4db1d6448c591719e8f9560af22667823e508fa6188b99a2e67a98e05ccab2ec7ba2643c22c44a3e79866824831ca11f46698622615ec09b61162543e99e7188b87d113604604a143539)
(k 9 18 0x42c2745584e8952bcdb09510f3025799e0ee0fac093e14e15e44c524cf11f2c68b91f19e23652d0b524899864349108ba92434cd0bf1443356924229215e8a8a486390f17e6188f96e8592308791b5249191321667823e6194942c42ccf1730a5a2ace8d2a926daf224e2e28a88a85ba1612a79af215a25436d491ea678a2988f20ab0ab2554919a4486687a99e1793347a9b611624c24d172d40ad30d171221de3acab1c619a12233cab1ea142604e348c1e4b70e30a144c21e45c2bc599ee2fc9119d2d50d3023d4db5c438c8685d8b52acf34e40774349110d30c30cab0559226782bc912d45684a84a84a8ab2bccf1e621615a67a921e642c5691615a6084586795e5a88b92e19e30c4f88b95e4e8921ea0c112227c5f860a4e558b542c22613e7a9760d628646c912bc0fa244af2d4cf06597e1de2264f8f717e21cbb1261766783d57912a5b82ac932d4f32243cc3cc44ccf4e4988799822b44e8c316541)))
(br 96
(br 144
(br 172
(k 8 14 0x41d3309d38c44d15049cc31eeb796122a2c230cc745c274ab17f2aa4487b8b097f2623347593e16eb885585f93a5d8b19862c272a162ae13e9d9030ca93a5fa065cc9daa62bc13a819572762bce304e89997e819571614ec2aa719152bc690931e42f22f26747d2ec0face979394206bc93e18e2bc71a8626620eb9aaa44844c7793a1c69ba5a6d830c1f4690a75841a47597e4e85791f26216a49c2d4b71ee899c611f16e45c9d09d58425ce33d42741dc1dc5aa3e3e95613a1172751f0b738c538f74dc1732268f8bc9ea55881845cf56753707ba6eaa88f824cb523e22d131ea674e308b9561164cc539c64dd61224f3)
(k 9 15 0x1172c21512c2838fa14f14f2bace8e71f51f0858f32c22847d44c654a78b9a2647c6903e9c66688588d8b38d71425b8938af1163acab0ab0d742c5398e1ae6d8d29e84f51b053a3e798b394f5742ba5b91f45cf504991513724ea08a09d6335951411d61cc67c23ea893d6251b1167a87588395631c1cc5d87a93315e58cab46c2ac2ac9340c2ac7a9c63487386389f13d2265b87395640c8fb2a8587a87a8eb22c2c63488d9553d4a70a71d69389396a0e31568f893a6e23e7a8fa09ba822d4b70ef0f522cab13e899e632a0a615644c4996a3ac27d2519a21615671916349b60d24c48388fa1622a226578638ca97e8192d36c186b194f24e21c759ce1861422a8988c31162b4693cc38c918719260a71868d9ce18e4f9ea3caf208b9ea618b7117236654e71b61c68588f8bb03ac7d1c6ca9ce14e53a3e8d88fa2e504719ce7a845cf53121c6a09e6089a825859542c6d9121e6126509714c41cc7199a12e2c21c51702993e458c308b08b27ca706514e39847d950bb0c742c7183993a6189e885a3e1b64ea4a1561dc6389f29ca10638ab42c13c2ec9d36c38cc309d09713abd90b39c7d0c313e38c3344f8438f32ad1712536cad11f0bb23e3cd171c614e584a19250b71f466a161373cc9f07d216276719b612538c29d0726e55451cf50a724a2c6aaa3e18e2ad3d39c891a569))
(br 160
(k 9 15 0x1c47993a1763e84e9861262860e26b89e8b24e85f8fa8b8bc88b97e2164f88b95a4c4e7041a621062fcf31231f43cc6389f24c2741f4ab45c274858aaa2e5b8584650fa11625ce326216a3886393a6188389d04eaa638d0b0c345c9b8a990b0e344c2cd170f54dcf31655909f0f519a7384fa1622a2b44e8598e33d44f90b09d15e3347a87a95a5590e22a25471855a1610e4e9861562fc568619430c31f46b89393e8b8498c31161568b8ac96a1263e9e60d613a5589d3d44997e20c6b84e8930bf2ac7a8fa35a568859154c427ccd39c6911b0f51862745fa1645c13a7a91b22a22a9883e89521ce711b0f50f530c8d91521622eac93127439ce31e6498b2a487b9171ae0fa22c8587192b31c25c1f4c745cb710b09585d9de22cf321618c2268598e3e8638f51de35956085a6e2ac8b12745c9f0458d20d26b82dca30d724c3acab1f41cc21d3709287d49cab24424c4dcb713e66827c7795609f42d3718e38cf539c89)
(k 9 16 0x738f311b0c331c931b61860a739c8f8e631d0b0b514e24c30c5391f0c331ca10972b46903496a32a4dce71e623653a2a14e31c46c499ce14231cb708191546cdb5c428c4989706d863926619420d224cf338c11f1cca111627c24cbf11b0a138c790c719630c0d69393e1863c812640cc730c30c9f15639c6b8638fa50a160819263484a94330c1e48b3cc1f444c8d93a49415a2842747d116349c60d240d0b36d690c307788b13e798a59861c640cb197509343c859151151561e685a967388d8e315651c928af86b96a8a90f36d79027d0b21e454db27431c8d8e30c322a42c2750f36c558a8855a2a7388a849a3613e248bc9c62acf312f24e29646c87871a166d8ab11f29a454e70bc8ef13e538c30fa798d2c486b8c7030c9d43c38c618bf46cdb09d08daf26d9261b638c36d1b0db31d15061a1631c8f93e2ac5e44f88d8ca0d26388dafa2ace75c5490f721e54c27cc703493a244ab1c60349564fa6e0d2274a98e310b1ee55843d0b2dd230e30c327412e718c343c9e881a163dc9d0b545442c3293d22a4a87b90b4dc59025cc30ee4e8721c61c6a48f21ee4884b8859062fc2fc9d0e32bc0899c6bc92e1de1de8993a42c7b8fa13a4f82750b07132c911a4db0559861222aca71c614e116348348b730c9d03d49d1862c8ab0ef1a47d3cd59)))
(k 8 15 0xf539c22a77a2645c6d8bc88190b1ce3bc31d131231b657a623c8278b7014c6d2ec35cb513a6d86d8ab1e66994339c898ef23e27c24d0715a13e7a92730c2d40fa6d883a165b8e70e26384bc579760a70f613c45caf2ec569561a60db1f52508929c4bc44a2e1ccb709f8e67983f11f1ec3892a1dc0e64e9b622e42cc730c1a65d86198e36c8588a8e60bb30ce327d690f31331c66d85787a8e31ccc30db0db2dc8a87a9ce63a723487989e8e713a6b8579b627c1ec568538af20e2b47310b27cc311731c18e0e68ba7a1b642c56d172744f96e0e71f4578a716a14e2d47a9b60db31cd70f32160fa6d818e348ab4f5172dc16e8b87386929c0b631c3d0e62bc7d05b9ae5a97644859879883a1645cc30b324c0ba6393e09d30c44caf1666d898834a5a13e4992522e29cb713110b1c6618932d4186499a63c845cd30db31c4945e47d1793d4c34e589))))))))))
(br 160
(br 82
(br 115
(br 116
(br 64
(k 8 14 0x24a2be4cc459092ec2242eccb0979766b8658d72569985b8ad12b2eccd186b28658449767b81cc4589995228c8919630c5999e11733c33c66a6e58c818ef1564589ba125d88c9172122256f12126e7b86788599a1de5d817cbb22e7baa61092ec2ec9099e1ee33ccb05d99e61a369e857c4ad3f19e51c42c9f11665833c859666b83e84393b27c1f46da5e077114418b326607711499aa61463e99e0be166679165d827d3b1ae264b727424a4644ccd72cc81833a5646c4ac399232366186199a11b4dca98b32564cd3b24e0671164ac7d5151918623622d251191de849766c8548938a18ef22e548549161666c90611928e365270e63dc9f08d9066685482cca94bc278ef0f727c0ce598339562dcd90a93352b03288311654849c838b24e8551864b860490a321524847d08715685839a0e30c494ef2ecc5)
(br 56
(k 8 16 0x5d986124448c50c328c6685d895895a624f440c9f89d28a91a162468381329ea562ec8193f1ae8d85d89313f33d190a38b29672ec93a7a2745953f1121b680a120af314678f70bf4cc9595e49c7b9035cc206b9aa63bc2027b8671332bc819562024cc9592e46d172a44949782ed5310936c778518ef23c81881a8a9184e8a8aa65152b10113a2562753309d54c23c4e98a24632cf727a8b827a9584192b275331ae0a99525f8af8ee27a2a52f0bf07d2a503022a8a778952ec2549e91733c2fc8b9ee8dae22163dc2d50912633c236a19192565d4c324a2162d417c5f8fa1ae5985a99633c9d08f0bb19a5a88322e2ea8482bc8317661a7a1562ec778a922e20c4f855a12448a781f53b2744b820d1749c46cc3117334c54840892acf713a2cc35cb503d8892d42252504f93a3e97630c45c5792304f93a5d84e9662ca6184e8774944499e176246618619454ac48ccb4050d)
(br 128
(k 7 12 0x26616639aa62ecbea461769b8a98bb4ac1169ba4e24ea292b16693893a062569989f9090bb40c42a624bc838425532764fc9590348c2fc36c55ae635c6782757332c10a599b224e4ba2e54848c4f53345c818848bb2663dc81aa64aca2ae2109186918a7a562464ad650995150d)
(br 40
(k 8 15 0x2ba21419aae83b92521422c2d45791e1cc45c859032565583b9b61dc45a7a0fabc92546c312241ee2244851b0b542c628328732edb51641562ec8b1324a94509c96a33c66832cf70bf42c6785699a9e890889109085485952ec484478922e2629451a419a8192b17617145c5d86193f16e176a785d95e9591615e2dc628575452ecef0c512b2ec9f145085132ae9666c82ca4585d99a448a30bb1328585f8993dc6541ae448930d68585d9ee5a8668d286832c5f9ee19a6c8459763141322784c9462ec1764489312b3dcb509916c3647b8cf10b24e1948d90d29e33cbb22c770931ee112418d918a33c112458a290a25e5a9762ca5153914527c7309919e06522c2fc6596a448434892dc2244584592622e6789d85a88b46cbb16e9e83bca792b19e4dc8b1192dcd913b12b45cc519ca9)
(k 9 16 0x16a10b2ecc5067b82236b89b22160ab2764585d8b542c918ca4242162162e98a3e82490a54885848d534f44f51b24a2c8654459760f42ec274d72d46693d2ec3e88b022cb52ec8908b3dc2ec658bf274498458971ee275170cb33c6909d31408f4ec4cca39ae2f29393a24a67817c8511e20c20c8b4f42bc1f4bf0a68fa0fc8497626666828c2c8ee12645842a565a8458af33c8908f3143101245f0b62747d08a0c52245d0891cc6549e8c5077274592a5211320db49432a22a7a103274a284e89e9168d8624e41362fc8508b0cb24c7709d1ec22c7d08b20d210f703b88b2acb557419e3ba1a0cd22c4e84e92662817c8b117116464ef0fa23628c15c8b0bb2ac0d7214692d416c4593a9088d90b22e4642d46b84ecab2ed2113a3b81f5210af45c2363b88b1265a8b205d99e9d846ccf16a0cf2ed0b35c2ec4199a869122161568c84ba2e6c86685a8cd4f436c778b32061068bae2093119275331b242cd708d92535c7b84e96919ea389f8f74ad0d15a4c89c85d8ca17e11628c35c970f63285d84497e116628ba3e82ec7784e97e1762fd4527a3288920c22e2648310e17e4285d1122f822c658ae2dc5182b84589605f22c7b07e3282d9120b64285d8ba1162648307d10d0cf42c7b91611616c4b93a16e3144f46c91633c651647710d0869ae49db51954dc4e87b84e99e42ca3aea0bb19e4ad3b1170cf46c8c9aeb286585999e13a46cbb4f424c5d8cf5143bc958cf1172cc5b9b21161668b83da6613122c93314672a441)))))
(br 108
(br 139
(k 8 16 0x2ca838ef0d71762a695a7a4e46749ea6e10331c4f4c525659ca793b4f44f52f2ec1161ae9da7a25641d2f30c4cc61965674858ab89ea8627a978f713d59c4f49792356c9b82ec8da7a3dc61a562864ac9bb3ae08b227a4ac27635c958cd1169e90713d4dcbb21613d33c66a0644828693893a7a2567b959665250c527a2b45792b19a15b41c3b86ba7a4acc30b198651503059c99a0e20ead92b0814954504590a2b53d2ec1534f4d70a2a5e959562162e24ac9c895a4a5988f31d9109992718e4e46b8ad9334ac6796627a2549193312f12a1ed6712f2a650c9e90e0e64dccd2ec2ac4cc9e94325613a728d608123c9513d1746698617621c638b199a27a4aa068c841d451ae2cc2bc7307b1864e84acab0971164e49398648c8582ad3b2ec6707311e27455a060d740c478ab1662bd3707309525ea2897956186478f733c20650cb3216166ad859a6e53c17d2b31d01)
(br 141
(k 8 13 0x15a35d3f0cd2620933345d94b17c7b93d0b71312ec7184a9869786188b1ae49c9895e95824c24c8f0fa6184992f2ec33d430cd0d74f4989528182ec9505daf20a92ec5ba623985d9532ec958e631c628b218a50c458614f4185192a420c2a4d72569885b81853d0e65d822d3d28c5969c4642dc8c8e6408286a69762ea958668b71766b89b8c71764082ed3d3149291210946438d312860cd2ec33d311cd711631792b5233bc1865182b661a6241cbca960d730d2f13125e464bb08f0610ef22cbb1869e846420c91a6277830af24fc4649888f4bcb70c73dce5)
(k 9 17 0x2ec6185da0613115a929312564f49b966818cd15e2dc6284cd2f13e20c4bc9da0e166678af2ec19e59881a0e5bc5793f30c1362bc67a6e30c5983389b8b35d4c70b327471a029189e89190127a28a5d96629e202286a7a462ce28c718cd1ee98891a7613159ca78ef4bc4053d1011769b98e24e9f849d3719150c4054f1434f407731c28c9b1069193d2669890739509051903166808e32ba5b45d52b20e50c1eea298b06719a3dd2b12b2ec459094c43162ed2b20e50d2d0a309b31c27cc51320b34c4a790733c2029b90710353c87131256668a7a7e9182ed030e331c40c63b321ee95a4a85851c4bd2b20413b1669189314d10e4ece331c1ee49ce32664ec4ec9589b0f69198a0ce8187288712a28c28c978409cab18af2ec2662bca30a32ec19d0311e678fa12b29e4fcf70aea62176a285499a28a67a461de4dd3b13f41c2b4718ab16623c5185199e8191624e48c48c5d9662469f84bcbb3bc1467296e0bb1025998e1462ea639c63350903dc39a6619e9d96640c9588199a2460e619d2b3143149f9c60a2872aea4e4b327627262a4628a4fc71a5625693849c9c93b48ca30cd0a327a3385540c33c978959de5598e08b40c41d3b266574718778a2a9eb387796328c28ccf1232664243bcab15d38d2f0ef126254cd2ec610b327a27648c9e9ca4ac31ca306b8a3166afa063342bc808a311e49c8385192619e3942bcc750c9530d19)))
(br 128
(br 84
(k 9 18 0x4c53f2765152b27a4dc4ad4712e8585589897655cf717d4cc17628c4c49597e86a0625628a81a5e1ee12b266759452761f831c3f19e2fd0312b1ee4b84fc9c9d64cd2f28e8c89c85f8cf40c9f92b09517e28c9da664bc96a0e0eb0bf4ccb293b3dc4652f13f2a68393142411625d03067a06b9881a8e1c69f8998e3286848519091ee28e5faa62a617ea7871a7e5fc40c71a7a4dd0b0951ee1665f93d4ad271272064fc639531371032fc958cb3ac17e4e8a994f23c5d4b30c74dd0904c97e54c54ccf09d32c654e312729e424c7085435890eb2862864c8a19962fc32ca199e18e2647d04ca1212aa696619633c9ba7625e3dc6d8bf31432c5f85faae33c9fa1ab9831c8f0c75c42fc424c754c9582bcc740c33d3714d38c9d8ab97d0cf5b4a6a1a988518478771d649c5184999e638718eb09928c33c75ae25f87598a32d4748c3145f8cb16635c53cb3899a56a2881a6e0be638559030559ee658629b612717cc70d71674249397eb984cc6295649c434b515e0be638cf25d17)
(k 9 18 0x16629a4b4a29760c25f8c50a9a126186d90919e2fc628af1a4654ba8baa32424465455640af59431438ccb22c38ccf1172d4594a29862c845c678b249c21c2749ba2e33d671172cc16467aa62b29fa12cc89788497625c2fc1c69d8c517eac8628d2918a18cb4e44252d0bb28a95a1a21615623d17067a2e83840cab07b99612326647891aea274bf1840f68189391e25c3b98615645a3225e27691a1a04f13a17e30865a1a9185588f1375f44596549c49c9890d25d093941763086390922eb386386b19e4583083098ea18d708b0bb0d710b22e6396a18e1d42ed1711933c6591619e3e8b2cc84ed2f19e27c578b71ae2ca19e9192b31c42432a84ace5f8b68b3afa246ac96a869122124ac11e38cca98e54c31d7d0c74ac598819b64f52307aafa0eeb293d45c32a5150312342431c4ea3216a2bc458a316652d0948c45d3325a1572664fc6108513aa8a3213b4652b063a46464a2a062cae218e15ea8863a12314a282323398e4b418e39a1218e458c24a85588f14316f48c8b89b09d24e9598609e87723cc326e4ac5589b2d422e6190b10b49cd712709d30c8596e14f13950ca588548c214b30b34dc968848c349c42493a162324e4cca560be8b98e728a193f1d62064fc10aa289f9d6cc93918953d2b12f19e9d8958c59d64ecab8a312e85812e84a5e286cc93945c36c5152b1469b813cbf147184428c5061212678b7839ac640c56c96a5e61850c71986116848c752d2343499))
(br 132
(br 84
(k 8 16 0x11b1b6394164419321743ea3212812a1a16e1961462665999e48859cc719e435390cf17e7282453142c31a5f93928e7185f887095654435452ca2ca1465fa3210e1362fd651c4bb18422c31c7b97e20e6792259d630fa13e868b18b219e27c858ce2ba6d4968719b559c50d651191f433d0d2ec32c830bf0e359539041ccf10686867a3257ca1a8e44831c46ce52fa5151905151948d4f2421452fc6da0e06148c9092f4343dc5fa6e4e8a18c0817c779074ecd488b0bf38c20e8c91759c46d3165426cb3aca5d8448908779c65f8cb08b2ce4849897645c830bb19e25eb38b311b26649d313953d)
(k 9 16 0xf50f521a599452ca0731c5171ca4e8434bb544438ae9450872543dd0d09d3946110d2e221ce32fc4582ec23c9d1662c9312d42d43946113716741c8c93a0e54cc9321a1b64344e5173dc36c5f89f38c43445cbf2eccb0e51170b2b284786b0cb2ce42ce527e7a8ef04e9ea3bcad9370e2598598ba9ca988a7830a324c59133c3943bc4c4b317e679072862864e90d0db11b2fc5789538c12f4350722e2ce779312865d9861225741649e9b622e4086d9de29e57411ea7902236ad89f8c74dd9d12a27a9088b95d08131c6d8a993f08345c4dd5d1ac2a651d3d23242c4789f29e908638ae8812ec908918a31c64f8fac584bd1912141c51d0b08c99e91841a2e2463dc33d3327e2326d86d4bb45c63ac62326d4465654e5670db12f0719b62f841cdb27c77976095334af15f13745c32a5da4224e45c9f2fc27c25a3bc8dabe1b6b29761c6568574594e4c750c27c38c20ccf2be2ac30a8e1de28e38cad827ca333d0716511633caf0cf20cbb2728691222e46c2743953d11b50c9b86189d1ca8c8894cc36c7790d0af48c8d9c608315a7190d33445c868db3dc2fc9e8b342c2b44e4919c62468689d2320e51664e859a162b53d1390185654e51927a7b98e1ca1230a3394b317e17e998a39c68c8999de2462cc85a6e1ca838a38559ca1c68c872a2e9e82bd2317e272598e34344f44dd0d10d3951b33c99))
(br 144
(k 8 13 0x35c1128d88b33c999470d716d46d790959127b86455d046db52561ee86abac089593310745c16620916b68a792b286a698a19e2da6251b034887102224d758c4ecf738a9e86b86129a5c4b4883ab29685f85fa6623227cc510742c9e8998869ee42c6688c98a9588199e236b394322420d0d2f211b4ecc513b21a4e82fc9d0c27588c91b18a11275845a4e9e88393d12b22caf2ec25a4348d8812ec46c85846c96976a39121021c4cf08b16e4ac9b90d27420c23c33c5bcb546c7726e1261dc5b93a11240a7a1021f45e471314d76540c55c51904f53b46485ac627a3dd2b1711672258916d564a38a389f09f22c30af211627a23232d3316622c22cb72744982d49baf21964cd1927a1464599e15e46c4cc7d12622cc535d75)
(br 76
(k 9 16 0x1ca6188197e31c28c23caf1ca2ac6b8b31520d62cc1ac5996e2a4156549031665f93a08a2545499a9986189989e8a330c434bf274668ea2663348908b0b349c21a3989d46c184438434b3244978bf091151434cd08717e4e9d61d645c1845951b36c9709995613349cb32461334fceb1332fc2666b86b9362ad1b2a448c93833a5651cc73142fc2fca912e09d244b316e28c49caf09d272618244c31032fc9c8af33440c5752731c2365f85b9522ca638af1513bc97a5671849cc50628b895d4e42fd2b2cceb03d97e20c2725992b0c526d271272aca912e0358c2458bf10d25c5496e1665185495e39416624ca98ad92b17e91895a3638d45072a6e25e4dcb306726c5f8b28bf4aceb31c3145f875145434488c70912a4cd3dc1169d86b156488cd1233d57110326648c6704893b5c47504087ba464cc9124e418778c71272d681943266a38314b3146206574c715e051a069dae21c640d0d4e451c2b4cd27649d1b0af1034ec54855a661022a51b103434d7103047a46544818309272749e96612a25c4e86b0ef28c9e9860a330d1b394cf)
(k 9 18 0x49c810ce4088f15609f31ce316651c998a30e32fc430c715e08219cc522422419cc53dc1dc2d81041642f90eb28e509421cc509f03d224812ec17c4488f09d9763385998a678678bf0b617e33c7190e1ee4085f8ab1c49d0818baa4e4ac9f9c64f433831c9346c46cb8865a8e4e4cf0439ae51c9d0659222e2959ee26657ca692713d5742fd4512728a4f58706da8a3dca695d1836d46053d58c21c9d2ec4cc7b9230670db1967b89724412291ae211e8d84ec670ada9e65a560ce23c4da8e0974cc479ae1c617c7b93b10d10736c958bf19c659766284d89309351c32c21cbb0872cccf0bf3427b8a285f90e4e84a88d8f760449a7a7282462198a24e4ec6ba3610308919cbf2ce28c0f65f9b612758c8da5e5d85f88da065d4cf04397624ce516721a1762fd032564e83b88f17b1b69392b29e24cf759461018435c77a7a594db2ec5c4958959762bcf71c61c6224cd07b8ce40c5191b20e2bc28ccb33c1a43286703993b19c6115f13b53c7b05f0d72bc9f8ba27c1663091e15627e9d8cf10e4098a4583344ea6615b3949983395b58c5786d9162662049d2ec4ac1025d95b50c56c5f8af07b17e5da461ae9e84fc40ab6598116958ce23c930478ab19c20c3e95e26e9f89d4ccc513b24612a99903127276978cd33c49c958db29e19a658ad92b12b32ceb3dd17)))))))
(br 109
(br 116
(br 133
(k 7 17 0x30d1720e27c6b8a30f1274698cf06307133cbb16e8681c4bb1267285f89f17617e6b8cf16e548619020979763b89f04f9212ec478c541c13e3b89797623cd70ad08335c53c4dc92a8a3b85d8d71a4cf0d722e49aae05b8bf09d33d270bf2146713d39449cb50cf1ae8d86b88494f10640495a2e1021cc8725c5199612712735c49c6b8ce10e4f88da020a935d172fc568d318617e4dc9789f2ed03)
(br 139
(k 8 13 0x16510d5c4d71ca1aea1884a5611b32c478830389ca5f8218831666b88108195e34d474f412e2fc9e8d713d1527289d4cc4592608327451ca913b4ac459393142746b95e32d4727211255d2515a286434e509d1ca11257ade0ce54885093274d710626e9283b84086932c5f87115e7285795a9e827454a8e4e4c50409ca46c699470d320c424971ae28e44c46c9e9ae4e44495e2b56533c12635c2fc898d65788b12e15e4e8b3045aea4342bc1a48193a7285d5332de46ca7857a760934ccd72a4cb0899372861668d95e1263c44789b8e617e32d1b2a444c9733c0af394931166189b91b2661092a49731501)
(k 9 18 0x2bccb0485372245b853c579ae26e8189b91b41c5ba7a0e24f9760619ae23c57a364ac5ba0210146c9398a13d10a1f44088da4a51462976176b7846ca894524e4944ad6f2ec5a91203b8d74f4bb24cef0d70ef1dc818196558ef35d1b0ef49d3316506ba2650c1dc3986b91655c4fc871a6a786b8ad1ca40450c8b4dd1b13f4cc4cc2ed1b1162a4ef06ba369085d86baca44d2505ccbb14617649a3644d0708520e46d2733c5f46b9071de1471451764297e0c633cd703e9761862dc7744c404499d610a19e86a0eb2825c19e5990a8d8c32663ac404144af8ab2ec62a262263bc9355c2662be8d89baa210144c44d0d262abb2a2e29e88d854a267584044acbb19e4dc18cd746c0e2678f117110a8083e86b11e54a26b2889a4e22633d252bc232a88f12724dcaf18a1562666797618a9f86793334c3c4a2aa28993d1013ac93819ea79661763145aa6e1762bd130bb3bc0ee5d85595e30c479ae2ae49a3621a49d074ec13a224a89251255949e97622699844caf17e80a069789d80514bc93aae5da2632c10e8d90308493a808ab83ea065d97e0cb2dcc509d13b314514186a68a8a7640c9393e2dcb792f17e5da0e21a20e39417e2cd1b2ec54aae17627a435072862ae49c831372cd3b07d0d34ed13051a3624e3e88b32ccf0c53bd23)))
(br 120
(k 9 18 0x272618b51132162422fcb29765c427c6ba1a4e83913127242c610abaea65496945195272869892e2808d21392ca38892226979452ca31a8b88ba4a22d0d10d2044a8a390b4842ec1768ba6e46c46c515174341f52b40428e38ca2a1a3d4898869212a29290b17512f435016244344346385d916899250ab9030bb20655d01266a296545c434b51334853922449428a448214892ca898499de868b2a360ab28a2544dd03225230cf42d79040d7511616959445d0b1c633ca2a1a352ae8d21242fd2103920559048a2627233d231652461124ace30d754433c930cf2750d11b1791ae0ad1ae9784b9de3ba264dc9392b2469984984e841a4a1de20c6b91267a2e05f8891c653d470bf2450d12d4ac56a1611b12e2145789d2fc434b70951866b8b28ba8ab8c245c95061214c715903d254cf08184ea269792b06792a919175c5012642fc5d88199e1762fc4947199e19e8b8959132c24c53327450c2fc9d09d44c9b92b42c1c64ed2512133c9990b224050cd745ccf1062ed252161c644aca19e0a79324dccf14f2fd1b0978fa8981c63e98e2fc4c4cf42c33c2ca8d9ae4586388d9762065f853d2326e678a793b1762cc5f8316d488b33ab2881aea9b89da56b48a19612ea44c2bd4f66517404a9)
(br 128
(br 84
(br 139
(k 8 14 0x2862de9793f08b0bf40c44caf4dc998418cf26e9d89999655c5fa6640ca19570cf15e9d92f25627617e99863a962da53d231061f85f8899435945793b4dd9f12f0bf13d2c2514cb4cc314559261454cd0312f31c2ce81a6e4b8658ccaea2122468994f5949e94514b4ac2bcb0a660be2ca579334dc26e63a0655d470af25e40c25c818b34dc2744989b87b126578ca0bf1669b8cd1963984ec6b1670fa678cd18a2fc59832c6312622ca59ae5582bd43025c5f44c7d03ea26428c51ae19a4ac9331d7314519618a27a514cb26e9d8a78cb1666b8a78d7166578b694f1ae8189b865a9e1ae50c4188f1669d8bf081a6ea28a2a56b4822c4789732c25c47a762fc4f45f95e2c21669d99e8486386b96e19e2dc6b9961ae17e358b72c65786592629e35d030cb10335c8b6651b)
(k 9 17 0x4c44fccf20e4dc41d192663ac4dc2ed1940c2dc5782ccd720e40ccf0a7aca2cc5785bda90a7aca515711955b4c48b7ad26ba7e4dd1b0b71532ec578c53dc9584f467a064b44b50907d274abb160b733ce309721218e8189310aa28aba6e28a19e81834a7618e498c21ae2fc2bc23cc71454fccf2651309995e38c429ee2ce176206b393b18b4fd1316742495a0e27e1764ec638bf214215571131c64985f93d4b49587b88913f05d93f44c7d5949b86ba9e07d5952b2bc38c478cd0672ec184bf40d1b4bc0bf40d1b0cf05fa068da5e4c44c4cb0c7161176c491b26251d2d10709905fa5a24c8731c65a568581f4af1071332364fc388a38fa55caf6542fca790740c2fa5784d90717e8193d1a415e33c33d6d1f433c8b2144ec13e5d88f08f33c4189b0cf2cc44c41c9d2dd951092fcb0a5a0b753c8399616d23655cbc8d219e6589d91b1eebe867b2a6288182fd0321255cc71663341563498a18e07d53c89a5a678678439c62744488b2bc0f630844d470a353c7d0e322c4250732d7509b96e1562ae7190333c15e849ee1d628e8986117308951d0914732cc70cb1c623c819370c54fd1b09922610e23c8da12314bf59523))
(k 9 18 0x8d8c706118e498a30a30731c60ab1163dd67514bb4ec17622d4540c28c5b95e1751695f46115e7a822cbb11b0bb1172464590ab28bf19622e19e3988511b2ec16521467a464595e13a17645a0615e4ab322ca28a6785595718425e30817e17c854bd450b4aca8b9760ab5452305f8c2274ab8b2a768484ed1b10348c8b1690311f42ecab85fa064ec6119a0cd1763b8309262bd096550d025c1959533d656646195e1d66287a1990c28d93728c24c5941dccc87a24696a1240c45d3931c5f4a28af0b295e30c62b32128b218a35c4249c81cd572063098e0498c2639162a21ccba95e4a82065797133c5f819ecc945164c715642830ca58a292e0514bf2152f5442fd0301f842214611649d09792b08d8c2ab8a288540c1856525a6384786397e22ceb0c318a33ca304499e5782e297917514448830932764b42f0aca8a4787b8c71ae40c184bf654114af2750d02dc6135c21423c9331c598af06395e7182acd70c32bc6b09710635c63845cd72148193a1662764b848ce32bc11e8498e22e1669191b214cf394990bf18e0743084502e92e32a4ea1a33a4a83152f18e33ca315e0d708f25cc3146206578b30af166679ca21a081a1a308f52ec4c8af0aa274428b2862448e20c52644245797e2be6583d9761232ec8b05fa5e35c5798617608d97e578be15e4584593a8b83146916133c4ec5d9190d23085dab217645822e7a8af2ec8909797627c578bf42425e57851a0e35c5f9864a84c939065897976a29ee1ee4f857d451565f84ed4505fa8a65a2e25a1323acbf12e27c12e84a2e2f26bb2a1862125d8992bc0af2fd2f1ae3dc4dccca2e2244bc25d1717e84aca86845d090ab48c2fcac9860d650c1ac8f1c68c8719322322fcd70af1ee5984c9090ab45c40c4288b46ccf06122e22c558308c31163488b8ab27e2fc83a1222e48c8691b40ccb39491))
(br 132
(br 84
(k 8 17 0x11e0d20d24f93931c5a84199a22e5984789111320e24644c8391e31c5b12e2263bc838e327c1a48309f4acc50ef22627c45ca78b627a8384f9c616e418b32ec13123c23c3399e6286797613a23c4193d2dc2ec3397e262204b293d31c08f22d3d16413e2acc509e98ab284f976274710638979768589ea2e41c31c5d9c622e11e898e314741ccf0c720e49ca3867a2e628b6968a19131c613e9d8be20ca79070730ce3998e27643a564e44ec6793e0ca488679166289594711b25e6290b4c45a84196533450c4184f98a5d85d85d99e59926033a7a5d85d91218e7b84499e19e4f4e307108f5947293a5788d848cc738c49c98898a362465951927a6789da0e24e4acf7059a564e4a289d0b34f425c4798a1454e48393d33c4cc50c9d395170972ae12e2fd2716e31c7b84ad4f2864f51742ccb)
(br 76
(k 8 15 0x48c898e31de29e83851d2f0c749d3d0f70a290d16431c71051ae25a5a9314164cf19128e858a388112a9ea5a09164441c95859d2d256868ee29ece8691071c62fc23c408ab4b53d232b284e507514b28830ef244434cf464314488e344c1de62a8609d2447b90d53c1eeb78c72a60d28da7a0b399e8394313d274e506293f3dc43459ade1eea887ba7a24e718719de95a762324f431c4f4b512e3345fa5612e4193910718e72819cc308f3945f8b31840b2628679663943150d0d32fc9124c54c244a98164b3274cf04e8b333cab0ab02c9664e96a2165f84e4cf2467185f90b27a38cc33d433c1643ea562545450d1173949c8598bf13a4882552b1ea4e43890d224af)
(k 9 15 0x6b1741ed0d0e6204314658bb16a1168c8d21764a89e8e214633c6988f0c532c938bb0e30e30e438c810e317e9e83daa643449c6584c46733c5d8af274b516445c1dc4b90b23c4e92707715124c8584ba2e38cbf12f21624642cc524e4f84989ea76126a88e33bc12e718bb2bcc306b13a08722e3b839899a5a6797e05b4b4b30952ec45c6798a1760478e625c438b66283b9669d84f44e8e22ccf50c31762746795e0728f75946b03933c41c42c5927aa884b98a1270ac4ac73274cb0a438c10e32cf707b9964b98a12677832c8f0ee5983bc7191b22623d71196574464e533c32c32cf719e558254970b321c7785199e5d84388d9ca1171649318a22e8688697642c2ec950bb38cbf18420c4f886a8e4e43150727a1431465a85f8c245ca68712ec154b543419a3088b5742ec950bb4849317508f11b2fa5349e8a22c8245654342ed212bc1ee42c558c54ac33d2324225641828d0b27c0b2b2a721224e54532c49c998e316514d2544cc978c6a368688d92f5141f4a190d57415ea1a425d8a32444f86299e34c6689198e2325b8484832865a8b0943173286778909434f441d670ef38cbb58c18a4355106109f59c25e30a1a1752049090d1f45d4b53dc20e5d9270b7315650b7a8654c3bcc54f52b19d089aba6287b85da8a33c5ba1a594578b54e53b0e3097a7a4e42ec7d08b98e22e5d8e34ad8b04bcc7254a98cc8b22741a69589393e40ace12a1c65795d0c72d543057a862ed2112109d2dc8f3d489)))
(br 144
(k 8 15 0x11725a22c4f495a7619e236459260d0a3242c9f2562569e89e919644315470ab13e33d790b50c20a99166787d1ee8c8c508b9894f4890e227ab4821d0b08933d7935d7507bada2da44c5b50727422c4e84782c9ae25a59b529e89e98a0af8af35c479161853d2dac495906b0fa1c5a92241f44f48b0819ae1ae9e937185790af0af4f44eccf0bb184224930af3dc24cc54659509d05da36a78cf26e3dcd70cf62c959534f432cc509d306be85a53d2fa54d8d17d12732c224af2a61968991b51cbc813ac5a0609d2157d0c732c32c81a362265e435c97b165652d42d25)
(k 9 16 0x4cd032363dd8110a19e22caf12332c25e8d84a4284495e448d715e1a422ccb33c2ec44a6608933c930af25e7184283e95e32c23cd73dd650679160bf094bb214718af19e2456508932c49af226632c2ca978b29470ce81823691903594b8996678e31311ae7b8c220612f59492a3622c7288b88b33c45caf08b0bb594f712726e22c48d6f2363dccb05799671817d2f19a38c459269e89e8cf11604b88f106338f70f68b91b13e12326ea38cf1c63dc8d9166598a2de4cc06133d6f0bb0d717644a66d086392f0449ae4dc4dd4311b44c6583391e678b888b97699aca1de45c57893a6e083394e30bb31c41d5315315335c819651ca25e08133d4f5c51b4f427a58c2cd6f26644c6706733a9f89e89f19e458a9a3662a7617e35c4351702a5654bc2546688692211b594a94ec35c549026284bc46d3324c7a90351c1241360863888131c25cbf122b28668ef17ea889d92f314e3165594773141dc71aa23bd3b28e18a35c5f8ef4cc818f511717e1862fcd720e31c931843146b8e515e18a358998999651c69792621481a7a16a17e7183090d31417d4bc9320643471aba204890912ea236b293921a3941a6779ea28a44c7a94327a8b844d372a6434998e316546caf14518e8185785c4af2b49c8579ca15a0c2728b2a72244f548c1ac4a883a8a10e6b86b93d12abf85490212a5689e93714541c25ce30871f4a18b28c2206a88b3394544b2a1a28610246d3d272286a884098a2a21a57d21ab8a7667835d2f1231510e42cd3d122224af0d70d724c6986b99eb282bc8f15638c9b85baca7a8c53dc99))))))
(br 133
(br 103
(br 128
(k 9 17 0x1170cb46c45c2244ca3638d030d925a9f89e87aab611297844a061c44c98e0f50994b42468392711b4dc44d3f364c70308339ea226478991362b4d91d25985d96130c568339762cc4188b3642ec770b4a4e7a8b4a7a10625d5745c2245186b8b308353cd90d92b42242c8e214624e639328192a13106ca0e4dd1331c11221c4298e0b359c339b232d270559b21ac988358358ce2cc71a4e2623985949da264bc9712322d3f09395754c38d652764b425ccb46c176a78a7a7648c29e8da5e4b422c988658e353d2740c1032ad1b0cb25c46c358ad93d2ac4b89b4bc4f440d4f0b316544d6149d172a42ae9b8ab27e1762ac59ca34bc718425231234dcc72064ec3d52d08190e2ac9e830c848a923c74ac22462cd370f519640c459c616663a4e0d730c748a31662b653d5319629e11e6ba062c253c8d0a338c40d4346ce5089081a5e4c49190a23648d571032ae2c8c4a7628a2262fc519329684c85da5a11242897a063082d4890b52647112310a1ae9686ba0612e8989f92d4c41c68d92d4eca911732c0e34bc8998e3344b44d95719622c919523485d846cbb4ec46d572461a44eccb3a50d)
(k 9 18 0x814f48d9761432ec2ca4a08b1dc42859a0627a2144e88932c24ad48e21163dc50d1b4b4d711308f19625c558b1a5a6b91b176bc80ee8ba2613e9b854a62176599211ca0c759c59cc893d45c9f86393f4c44f5214b449c2764f51345c7195b27e394a7aca13712d2b53d29eab858d672424f449ce50bb0a3395372626582b45d8891028b82ec912cc4dc9e98e1220d68b8a7a46729ea8489884a9176645849192718d4c55d2061375fc1071dc7711650d251075fd6712f2ccc704b51359c44d2519a8b8b3937262ae859a065d8c6863a625fc20441cc714f40c8ba4a22e5693e16708144c4785da868b95d0bb2a49882b48f0ee15a4d95b1671525e466440a4a574a9a0e63846ccb40d631031910a996654846d1710e3dd990ad10e81a4a089a2e5488b92a969ae12f4dc644b0a0e50ce5364063a0eb188b976b395b0bb12358c36454a4e989210c51121121129693b2065d84493b2b23a822c8905fa8a548ab8bb4ec8193e2464ca1a7882ec459234342ec6b9861514349f10216346d5d15a4fc72872a7a1ae4943946b96616624ac5a6e0bb48d4f0d724e5149196310d20c49ce51452c65589092530c484ad2155709d0e210730c4f4b32141252050d059a36729212ec1dc27a429ca4c86b8909764485d8d711e1ac13a314b30b32ec772a44dc898549ae25e4844f97626e146839ca2d86687293d22c20cd30b727408350d212ec694ec0a358c6b90225c2749389394325c519ca0fa4844a84947d434349760e51ae8b872a122125d872858c5d8828693f18a3e952176449960bb1ae598548d745c1f4e5364e9))
(br 97
(k 9 17 0xc7069a2e4fc63a1220605940c9909912a1263d517425991431ae27e20235c4ba5e2ae71a0240c2069e9ae3d4a191e4c9ca09e9c64c9171ea1172651305f92295aba08d8b3a06978d72648ba1a08f2dc1dcc713e40880a6203b97e31c4bc6393b25a40c990c5ab2265174340d28688b8c71c4989027881763384c84d86b19c41c8531c38c4d96e0c735c35d2b12b24a81863a2e38c18e4a95d27e8384d8b322e394b713c1ca6b90725d2f11320e0a1a664b92527e8b8b70810991464a95d101394c710716e1ca6ba5e2f84a852c4052724a63ace45c35d030c722e12e6b9032044c55d11724e7291e24e097a0e4089531c5844a8d712f14638c5919a9586ba0624a50c7a9072c219623c9545c1c6979171ae50c83aba2867293e6c84ac5d8e29084984345f88f10239445aca2564f4970cb40517065a2e6289d8cb2dc2149d95741c40c27a7288116a698971166b82ca9788daae6b927041a765b9032ec4bc4acaea2e2566b835c7716435c950b0a2e72907364e9)
(br 91
(k 9 18 0xab8959121166b8898c74b432c6ba760cb08935cab5e432cbb0610d30ee1ca7a8c517e2c89b93d08f0ee31c34cf5196ae89504798e1ea1ac951472563b8c225622e4f93e4dc4bd2b196c594f27a06934c6593f09f2564bcc759c1848f2044f44f4cb4848926218e2c62ec4f4e51174ac394ab32c2ac639c61965f95284831c851321327a8cb0731763342d87589921465a1a1324a81649922e848718c221a45c254c71a435c21a6b8e34b48b8438d71c6ab82d4d726e38d3b08987325c419230c724e334ab08f4f412e8b97e659520830f52ccd71c62ec659ca80821a4489697e484eb0868d2264d308b10a2424b469080a5a4349909f15a9d84dc893d49898e0bf3ac968639c6549e208b16a24e4e9ae3145d93722e08322c1ae4599a2cc518eb045912274d31071ae5d89589f31416649c4188b35c5d8ee9d84084093a2a42d427cbb0a91cc5112b1ee2fcab013cbb13a4087316643844c9708f17e25d3309d2cc3984e9a68b9967484ad071ca45c5d89b1661132ecd708398e35c599a61a631ce30a7a5627e65854a0212e728bb0e50e54fc1ccb334c2a4e318e1ee1dc4d8959660d62ccd312b1ca1cce34bc256978811ca6b89e2121c62c29f8598e353c969ca0e93949f8a398e35c810b30a79a6408699ca35c63a2e2562562564b8854fc28ce557409710665855a629f891a564dc8384eccb22ea78e32a45f04d8b331c4044051732c1c6639ca22c2a4458c71667b8638e534c6b91e0e51d40e626e4ac811ca3a8fa2461d48b0959021c69890125a2a472a7604098e9d840a569286980ba959a6598998d332c83869a9e35d1727cd9)
(k 9 22 0x4d813342443a561d2729967b8a39d638c265011023949089e9522566c90931c2a4c50364c735c8712e044a26638872561dc4ba2e18e1ae6c85998a7b8639011ca7587286396635cd30899ae45c1dd2b1ee5d8758a30eb1ee6682cc870d935c839a620e25641d0110112b202339b2166404ad1ca2ba1b28095727a2a4d710d152908598c52024c50931c31c4ecf70e91124844acd9133126549ae5d85e38d2f059828c439b2404cb0cb2562029ba061468398e2563341ca1528092b21a48474a2e28e639962ec971011a62cc112808e91132568488988749c2a50732c71a7e12e97819d2525e3d4644812ba3949b87289991b45c63a0204a9b24bc61116988968cb4844bcb789312525eab8729b232c22cb33a4d717c31424224ca908b364d71c61d224e22e8d8d335c8482764ba2e8088b90d1ca28e28e6b8e52a4489093dccb1664786752b0cb59418e49c8b996264594934042a4f10890852644fc46c92aca2ca9595245c599d210690820ccb0d72a4638f126222e84b021e23a415f4f527404574938e90cb57d2b08da022a498a6e10e9f91740c109644a9043489035b22548c2808638c89524c82242250d6249885daf2564549e2968809093d4bf))))
(br 103
(br 151
(br 108
(k 8 19 0x4e4c309e93b2ec1766b94312e52cc345c2ecd304e49b59d2327e15b0d663834c4d98e2c634cab2541ea1646158c9898e18e4a87a9560d331d375742ac2b49c98e515710d318651cbd9710d35746b9021761268b89b156574a90ab03598e26cd34fc13931cd322e59a2627641c998d316748c599ca099a2e0ee618a316653cd70bb11e53ce518e8d88389f9a61ca4cc515172cc0c227a8b9664dc5189b46cf70514bb1f463818e46d3d17531698a46236a79172cc41c8b8d620e49c18e2cd4f46c8f0971a62029d8698b346c5e43589c8639011ccb3262224ab1311631666391b1565da2609745c9291350d030a323617910e4dd1b2b451440c4b0d626c1329e872a3235c4d84295a8d96607346c5189724e4949d9171a612e899032ac45c8c83987744c92899af23c44649e94f22e8d8a29661a650d372ec0c2568a3a12246728b8a3611b4243e9762c62b52531cef)
(br 116
(k 7 10 0xaf0d71268988d85d95e34c919ee0af45d0703e976778839230af22e7291b0bb1ca7b846d0d044a1a57a2615e3dd3f5944cc35d1b0cd30d2123249c5cd1b20e2f6899761de202275172cc8726e3bc8c9212362268b88b9ee69a762663dc8b81ca7b9661cc3bc931768d8c313f48d57)
(br 120
(k 8 13 0x4c82d47111b264e34349c9210c7031c994b44b5334343d55d0714850710d0c71de4c8810c32ce55a0e50ca791b09d2365a91e1452ec5d44c95e4a89892121a5fa060e22642649ca1a3d40955a4690c32650110121a50d5945c45c0d64aa0620e38c46c8199a22e6b8bea76868a295724a28e8193b11b21a968699ea7789b90720650c91aba0c21764e4b50bb35d212244ec27648cbb43421a839c62468084fd0146c0e6928bf2364051707d12711b176a7af2434a189191b4c42752540ca9)
(k 9 16 0x1a4610e309326638c6955c1c6498b60eeb287289d17513a3483498a16a9e871aca9d82ac388871c62cc7d2bc2264985b14b53c9386baae13a2da9c8e52a29d86b82b4cd1ae18e8992609d2a4af09d2362ea898d30e538d3b0c71ca9c8d215d24c38ca90f71c635c770b3a0e46c478d739486aca072966489171de2de4dc394e31841c659a727a9320bb2366b8af11b1764653b10740c2366baea16692a4225a39428d235952d2ec618d34344355d0f54840b34648393148c9090d3dca5834d0745c21a4b5332ae7783144489912249a360d31222a45d85da66176619de0a30d64dd0d0a330d071669d8998d316515d139176b2856a7a4497128e6387a92d15d1ea449de13b1ea4b4ef12d2cc910cd4fc2665d89f28e868a2841d7324c5789e95b4ecb295289a121631ee24d0d1c616525a86871ace45cc711727c43444c8da2e4a8868c715e15e8b8cc8712d50311318e0c71dce30e31ee5982bd1316631c61a2e2361ea464b30a338c619ca03d2bc38c4b90d2365a8a317121a6385984498e21a7290a818818af1452720731a46131c26e38caf23631ce52549910903a95691881a360e546c2327289938c40c9f164394598cca068b8514729864645648193945c9524421a5788683595e9f92d44c9d8a338c938bb0b30e368c4ecaba7e0c2638514e35c472a3611b2767285d89b2862cd0d3dc2bc9d96513d2e68995745c62411359cc71c6b993b167395070839260332bc1acc70199568d84792e16d132862264f4b3167167107514ab2fc44c44cab11e43424c478c715e8d9c61c641c338a597e18e96887166518358b31131dca78b397941c8d94311b10a19cbf2ed032a501))))
(br 139
(br 129
(k 8 14 0x65a7a1c44cc9f8c20c72546706715e4485d8bf274594c5aca334a7ae22966b863a7a17ead8e514b18e56c55a8e4c82a45f854a269c93b08f02b95689a4e4f42fd1b1232366685f4aca464f42a57528a5a431c5591b49c51539255011650e54f48d8515010bb18e8c88c9964f432cab09eaea8d92a15b31a408ad27a92893859a721068388f06713a6585d89d4cd130b32ae50c8d923156669b21750b69768392a2865f848d012867a85485d97e9289294f286669e21672e254d3d2722668c84f4a951c22435ca956d21)
(br 107
(k 8 14 0xa7a42809665586ca6e8d8c391b0909862793732c9c996908b3126a5878906a1874865a7a1568da4e27646c3a4c34fc8b2260cb1d2a5822c202364ab1acb30c610a61a3644c12a3a4cb22646c2963589ea7646c4a95615628665916938ce22646c46ce94cc0869d24194332c1962d83585496319a4e47724e1964e4952ad131334dc0e2116549562446c8b346caf199143057a6e2ac49a4226e898bf2a44089c9220892722a52119a2fc339e215227689849a668c88093d0b627a5582ac771062c6408af44c61c46cab3341ad37364bb)
(k 9 18 0x13b05595e10d2252d42409520d670d627a599b21b25954309989f4ec4b86b0b32ac4d9d219624a698419764dc55a662662a62c95e52c136b198e0af58ca5a0210269a260e22a4113236448d631447a12908638f12662445d8919331765491b05d9523d5210af27655c8d8f54041671f4898ad20c44ccb091933236a19261326186191e6c87886ca326992a2ba10951c50cbb1ca358a59572664a8358a1952908a38bb2ce23cd913b2ae80a7a2861e20e684a6652c2ed1b09534cbf057a6617e2bd1b057a6646cc316511b3642acaf34ce941c1ca348930b355c7a80892ed3d4ec1269989727a4ec93a260be25ab38b72fc4ec23c9333509086ab224ab48a93c434c46c47a1225cac847a322140ab4ecbb25a54a420d31ca9d89711b166ab84b98a7482541ad3d06b44c2096613319c9b9430b712a9e89eab20599632a64090634c4b8ab44cbb09f15a74846cb311624a5d99a6c9de2324ec2bc54d2144c4644651332c1564989b093122598d326434c18ab9864d9156c28ac889d59c20457489166b08478cb2a5130f51261224e4ad9662ec5785989c98a65a3213e51c204bb19618a2a53943451d3d42449c2bc25527055a4e5493d44c2bd1b0cb4ec31c3d4b30b32ac2ac8f19946d2340410689855933286156358205611f4cb1a646c19cb182c222ac641849cab4044051b19623240492a7227cb304193332c2ad1b28620246c405132cc8f3643645789311610113e4e4d91262bc2bd332cc22655a761393649d9a624e4e4b081f5613944ed6f21a404cb05fa02202658429663951b3a4f7)))
(br 129
(k 8 13 0x2d4c72ad473bc5f8728a39de1765f952a98c72361322fc8f09928e3ea0e11e6589e8395670bf55c9c93227a939660ee2ce1dc7d07d32c4183e9de2322b29387293d53c7a858cef494b336451c548cd17e8682ce5188f2f21764aa0e24a778b30951123350d3c41574cc9e95251c19c778c712755c3b94712732cd94c42b65482a56741c9e855d95435211571960a311b21cb514b32c11e93967157434bf0a313263a9e0a332cb3877106a388d8b3895152152bc8fa2fc2fc164c318e21c8f41c2324f5272cd01)
(br 123
(k 8 15 0x13f1ca27e0b72acef15e0ea63877a36394d90898b32b249c9e9b21d29d95223608b2444f84d9ca6ca6208318e6c8a90e92ce72a0e1564dc12a296b88a39521566ca265649898e4a8a90f552c4189314612d31d5b0a92ec45aa6041a7649c309532ac639ca2ae27a23c5f9072c6a98c72768da0208f26c2cc49ce52bc5d4395450af136122a28d2ab8a287293628a498cd15ec0844d5d59451c15e4c8913949f89f0808c2274404912ccf50670ef2dc4f8599ca1de394ab0ba9665484d90710744cc70a32bcd94644ec7aa420c52ac44cb98aba6e514202b986ca321769b8b8ace1764ccf554c4dcb7ab65984dd010b344c2cc62ab615298847a0e16622c8386c94613e4d93b083a765dace638ad8ba991232b38e948509)
(k 9 18 0x242242a3831d71176a7874a1a1534049c8808254af2762144ec4b55b2024e4d959ca309552c12a80a7a2b6594a98b39654e42642ceb9952594176b39b280a2613d59c22684ac616528c314951b29caba09f0894e4f52b22863485d9522ea4647a8c542430ce948424e8c89108f2a462d0913b28c8498e2a42149d1012ac1b24e89521d671672fc2542d48491928c2acaf17ea98a9855a76749213945640af1c42ec6110284854909264a3147176788278af1861865d8e54841965497e10910a0771f53b09322cbb17e176619d286a0e11e9f8465470a32362a443a5a0d3039a325592a33489a76119112156bc9324f4f5078912908428d31ca2a4498839467486385187296e31c9b063a269d844cb316e558598c722c28c63a0e14609505921cb31467284c99a13724e599228d9b27784a8c71395c4a38a39de434264658a393f4e42749f2a41dc5483b8831524a8710a92042bc9117e72841c8c8598c54dc870c0a6e334a790731c14f594a398e32c93827d3f2bd1321a0e65fa120cd2a45fa620591dc388578fa23c4f89f857a365989f846ca955c22caf0a94b4c703b92a2a45788d9222fce508995e46c6385799a86a0221a224244990912a49c8873c4e3)))))
(br 139
(br 91
(k 9 18 0x28e1833acad86b93a31c9912e2bc908758813c427420caf12e74834c39519069a326b8348a94849d09593a8484ac62a124846986b9d244a7a19a4244c8898548e511e4bc4f9d630c3ac0ee8c8672a432c409d22bcd709734c9d04f93a58474874a1a4dcf14cc0c24f420427a5799627c1849e98e838ae81ad0920418a8495b484eb13d1e27789c93335c89053d0932c44cd70d74bc778969e212d35c4dcaf196909525d820cab1d617e548d31661362a4578a213a23c449963d427422c8691221a4c86591e1326284c966848658f504a91223c598659523d5091842462a4c71a611e6588c8f526462902167176548c51661962a48148422c20caf09f334598bf1a615221a958a390210672996749ee05d92a4ccd721a12a668bf13f27a46c28e16635a261568d85991332c15e35897a365d9ae1965f952266276659d230c2549e98e08513d2bc8d9ae2cc618f517e4c85949d90a10a54829a8689d2a48d8b332c4cc8d8b52bc2bc152999962cce91233d4f740406b13c25c5f2042564089f91627e4e46b266a584053f26689857a7a658164729672bc4f92f2ed0708b0d31161dc558a944ce9113314478215332cc2041ac419a661835862cd322656c56cc307d2ed070bb3145988f31c2bc698bb12f46c3944f8a7916a584ea660c3274418d306b11a2644188b13f1a6439562664bcae9e229e25e2c96112f40443a3633810665855a265784e9a624a459d21a622c5793f2361ca998698bb44c46cb34dc32c2789281ac74a4a2cd4b10e45897a3613d2cc4187d11228e459a612f4f4bb11b3348135c0b335d3d19a09e91659a964cc578970f52364cc4cd4d2c62c69789ea6e236204cd2ecef09f08344c20cab0973bc4782c8832724ac1023988f13a4f8669525984e53f0b31522f8810898bea384587495257857a562022048f0e9394cb3dcd9)
(k 8 15 0x83a122325f92109716312b4f44ec8d9ca7486109f274434911021ae34c7289710717e81881274778d310335d1901dc931c4748813c4990930ef3ac4b8b28e53a44084e85fa0e34c4a8ef245094cc1323ad1909c93d2363895e12a1226989d035922758488d315e778e94243027490210246d21159086ab24892116512b2bc4b9213a43a4813c4c50af12d3bc13a3895d0b28e29c9e221240976332272276938c71766b86b9d20a2ab24a9992d213a2c857895264255390af16a25ce90ac97e35c749ca81a0208141c0fa12a2f8404951ac40a0e6387716627e2bccb12f27c2048f04083591322c5f11313c1ac8f13e1020d64ea5e0ee5d89f88d8c70812ec498d34bc4cc8988da5e478ce1022024592a12b22c4f51b08b34ce935c49425c1dd074bc494d70974fc12535d4b11313a12a6592e4788c88c9ae41c9f40cd9))
(k 8 18 0x1366c98e03b93b1472bc990d908f44c365194fc434a39273c427c789026381cc9917627c2bc72a0215e6c92704e9322bc2bc399b221a2bcf131d2f09124e5f9c60e538c938404912421224f8992fc1327193d31ceb09d0434bf18e97865a8e808bb0b313e6ca060809b26384f90209f3652b109434908b3a8a95a5e25e819b2484484f10b198e8084049f3a44049090d5bc3c47490123d4d1011d2558405031b24ac63a762023a431c4a95d4bc9584bd0140c9905da1a132404950693c42564a9b2484af0e92fd0711908c9324584c9272442650707484ca8e4986109d94724cf1038d19264908ea9989d8af314ef))))))
(br 76
(br 121
(br 120
(k 9 18 0x9b8518d91268989f8404d144c8a90d5144f49b8d210b4dccd026e8da7e4942a444cd12b221a49a5eb2828e3ac7711336c49a5e21a99aae236494216758a344d2d10b2368197e1c612e4988da560498fa608b51863350d0db2a436c8aa4e256a981dc334db2fcc14346c8b51863351310d2a4bda5e54c4b52b51c21a5fa0612e27628e92a5e25e8d9270aca5e18624a5fa2649d152563641dc69a029f95e29e20642c59a7a4dca184fd371c64f4a1a4e10319a8d866a7e54d2505fa4a24a2fd3f0db50c9ea2a19514f594cd0cd5b419a5b93619a618978cd4ec30d450b31864dc4d8cd5650d33c4b413a2e2bc86db325746ca362cc40d274f42065a8b724e2262fc9395227a46cb311b19e13a5f9b68084e8d94ac36c1b6204594a933c4ad4746c6ca4a16e16a24a2dc5f99a678998b525e16e96a0219e4ea1a6b8868d4aca4dc30cab8b31590eb2dd2d12d2fd0b0d13645784b8428b749c2fcd71a616e0ee5f95e1ae5a8818b515e364c3404186868bf4542fc16e668b31ae2bcd949517)
(br 128
(br 95
(k 8 16 0x18615e2d44b8a910ab688b8af1034cc9b9230d2ac83a854a2a1865a88511b314911030a793a2cc958e32bcac90e1a62b25a8a926c25c2d44e90a09b214f711b28c28c7b85aaca4984e48da1a2469f91710d4acaf07bada2452d44c25a8982dcc32754516d0999528d93704b9529790b2262a51b1a62bc9f896a064dc2bc86a66b588d89d28e8c91711b15e103124a936c434a29261a628cb735c5b440c39d0d48c18a3b83b9a22a54709d514266ac92f12f51c8d92b10d2063dd2305d28ea2b262361dc274d70be326629b604690aa281754509d36cac9231142a41841aca9194152358d72145aaca16a246ac8ea25e8a848c54a1a36cc56a424436caf0b339c2452d0435652450304693aa2aa21ce1ce34873a8a12327454aae0d29696e7584dc75a7e2463389b847a46699170e32bc0da8a84dc591a29188189326636c5b92315e8b91927444ca9a5a1554548c9134e4f5)
(k 9 16 0x45c27c7a89f28d0d44c9e91704a8d2214db1ea6b96e1ae6c84795a1ae13f44c274db1c64349596e5784e84e93e5987589692722645d452aa12e7a853c4789b49c25c25c5f11b03eaf22cc45a7e6c8518b29b2a784b93e89819c51a4e7a96e166569a20428b54dc44c9d1b229e518ac84f88b25a1a51312a9396e4bc22e5b845a1a1d65585b9b611e548479660429d65989d0eb2a46989394653c7709b2264f9ee10d2562a4eb09d1529384d93e0a926cab39c2d41a6a3a2e24c6d84f91928c44c22cdb1465b80f723cab146198a388f25a4fc8b0d927c214db1261b69d9526b98a13e04a9a64f86ca8e2751706ca8644c6b86ba8e4785649716a2746b8a34bc40c1222d45d2cc4a88b91627451895a1a7389590311b45c868598965782751711e1ce9587a9a22bc44d0d2dcc304ba265249689784bcaf27654851d2f2d50d12f40c4bd0b26e15e12c26e5996e08f455490b308f2dcd120693854849ce326e3dcb31b62a6818d315e8c828c2bc4b1474fc2269f96e54825d0d1164985b826cb7514569a210a2bcb30d70af51c47a0615218a10a9b89735c12e5792d18a2cc9ba266da361571134fce308b4dc2bd1b047aca68889a1a0b346d0348ccf))
(br 104
(k 9 15 0x2323b9c630c2cc4d88da265488311628c2a49b49c40cad093966146899ea67821cb30c319e42cad23c464868c31664b86086c96623d17093966635592468b86c93a594a8861a6638c12744cb315a6793e0514d90d949427aac89b9caa496616651a4e11723624c4bc9b91b55c495492cc1dca93ac09d0853654505f13621d252cc25a5993e38d1319a7b81cd132168ba7a4dd270e31564dd130b34648685e486a2639ab212722638c8712509290a22c9b36424c678d910e39a8a25610d4dc95a163dc46cd913f21a8986c86b3bc24c8f33422e23cd910b4fc778609c66184b871a4e28a38d4f1134ac4ad1b2164dc1dc33c930519267ba3255433c514f71862163dccd4347d1370a99de33d1309b9b219e5189749c91824a4b86726e6ca2e7a96e075a8e869231ea46445c2147aa8e2369b89bad62dd0b13710318621c8986190a25c9d11b3353d0eb0a39d6858cd22446c8690b28a3d4899261262364349b8f528c5499e1d61d614626c48ceb2362b83e89128a3287593a42844d6509149427ccd28a226918ee226514933dcbf)
(br 108
(k 9 17 0xa911228a598ef44c2cc5b8af1121129594329e8b8ce85b9ea9683bc548b344d550a99de2aa818e51531128d86184496e23c35c448c511e558b345d3d0aa9ca3341ae548c313e6284ac9f8cd0a945c8588244cb716619a40a4a03dd3f2cc4b4549de16e2a52b0a29663bd5d0959ee40a260ab9273bc54cb344c4a8e54f4152959030a93bc53c93aa6395250958f524a56d4515a11608154d2b2b60e69e96e2bc35c7792b06b99a7a8618b792b3d49295b1ee599561862bc2acc516e05d30c6b8cd1521165b90247a2e2de548ef2e6518cd1eea7a4a5b44ec595271863346ba7a38c53c4f4d756c2cc57872a7aaa82cc93aa64fd1304bcd715e598c119a95a361c62b2a78b5a561171ca4ad2527e56cb70f72561ee25d1727e89a16c881462dc8118a77840a2e40c15e778679521529f9030f52cc2dc77aba20a2a057a2a3d44b491a26778918898899de8a92d0ef46d3f11b246818a993f01c6609de2ea2a40c2cc81a3611b11b4fcc113e40c628cf48c9509fa4a16613f194b709511b314969de8982bd1348c85839cc515e1de4fccf454335032a416646c9ba0625a859cabc8598618af23c49c958d72ac9b8928c30c11861ae9d92724431461b0225627a7793719e2cd6d46c08311e619562b456cb33d430c9e8c140c4ac39c6ba4a33c2ea67867a5a2d6564c32cc2acc142c2b44951718624a5790333449c0ef564668a315e93ade1822bd530339de4fc26caf38c334304629c630c23ccf1569987392719e2cd1b45549)
(br 96
(k 9 17 0x4ac4ac8994531417e8995b0f5524a1a1614f1de2fd2b2f22bc89a3624e122564668f50931ee314ab45c54d030b311735c20693a9e0b342d2f1de2065fa6e22e4dd2312738c1570f549cef18a7191715754c3d4aba6e8981de5b8c317e0e3554af1a45983144e87796e348b88ef6544a9ae0a33143bcb51ca17e8189315e488bc83aa9266a369e8a48a194f2060af244b34f44f86697e05ba4e2bcb329225e8184e8ab45cf502bc59a5e1ea93a7e0af12e27d2f36d1312f1630f52248da662925586698a2362bc3d4579569387a9490af1861462bcf516e99839ca312e1a419caf06715e7aa4e719de8a827453d6511232ac48b218ab4844ada3125a54519a13a1222caa2b323159105faca13b15529eab9c62767ba2a16519422a5792d174668952240eb1ae32aca5545a91527405b2bc591ae49835c5f9261d69693b315a90b283ba2a57827e7195e9188a92e1c6314ef13f2dc9684b4c515e40cd70bf096aca6b8b1aae9985cd1b3dc3dd375e459422e9993b13b4bcc508ba668a872a5aa4a1a0ba0e67389d22a0b339cf711217e4982cc4391504090e2fcc518635ce711240c35c729262b25785a0ea53cab4bc773144486b92f05f1ae7b92640c2dc558c31ae7383a89518a5f8818c528a1d49d1de12a394af11325e3dc524aea4e1862bce717e8a8fa17e4bc0ee6b8e73142bd4727a1663bc2047521a8a855cb305f24c3ac559ce2fc579ee0599cea99172064e92215629203e9de2cc979563a8599268a93713a7a8958a49ee0448fa45477087186739de2fca282924558b06b574454b30755e4ef14b24e959ea08a8ea779471494bc2cc3a8a49124ad270a909b49d53089434af38d19)
(k 9 16 0x34c61881812657a36488d30db1cc50c9733c2446797e11e0b35c4869ae1531533dcb30b32dc2cd0307b95e8699e1c645c27d2b0d740c35c5b8af19e45cb30d725e2ca51a1a618a297109f22a6b8c22bc48a1a3b8868da21a8baca3d415e35d651223a88189ba2e4ac4550d6b4bf27410d26c0e74552705b2bc4e96627640d4504e966595130b3125274d70af13a568898d712613a44caf2dccf0611332743dca490315e8a8094d713a678579c65f9521864cc4f4d70d33dc0c2274f710a3d49e97e21a4483bd331ee434930bf1ee1a67783a98649d150af0978732bc7a98624ce310306949c10d2066d9471a45b88135c898388952265783282d09390e2fc6b8b313a818818ea1c65792202d654454450972064ec8f11659434c45a6e2ca4e9ea1c62667a91324ccf2d42fc36c869ae0a926d2713e30c23c5f8d72ac0d25b85ba4e4bc35c22c30cb98b69399e9d85185985f0812ca5ba9e15220435c87166978a48558a9594bf0a3122165574f71024f90a24e33c17c9392f1864ec4ec9f2142a49d89eaba2768689d93a6b85b90d19e28a6b87597e24ea984e8eb45d570ab18615f13e489661d65f8cf0a39226ba923b8898548479566b86997e49822c9da363dc61819e4d87b89b2cca91862ac5ba4e04d99e166488c309b2dc55a4e7282dc20d5f17c558a90b723c30c12648966978548912fceb39cc5))))))
(br 115
(br 128
(br 98
(k 7 16 0x6184ccc345c4ed2321603a98e0e4958958ba274b30b32fc2ccc308a9192164dc5d2ac3948c859a462566196e9382fd2708b45c36d1935c2fcb71b64e43e86d86389d395451452fc23c4e8bf25e598910db1164ac4e89792629e7b952565191394b41669b9074542fcb3a160b753c97814d0d06931cbf0c70b5152ae8c323d2304d9662fc174514a946430d232562562fcb749ceb)
(k 9 19 0x49c5588f12a156ac89345c23d1508b2de9196a28c2acaf0915142bce31030a33942bcb312b2dc9d02bd2f1d21d2478952d451a1a20610b2cc6193f2069390d12745cd7048c8a93a06148c8aade1172754512b43423c579c608e519862a4db0b3117394958b72162928a9233641ca6d88a9c64ac518a194f2062065792b08f166858578a5a4642ce349c0ba43a8a2561f41b2918e3232ac86c9395b445d450b311e38d2730c25653d230348c22a47b8565232751906d8ee8690b12b25e939d60eb4bc26c1ee3a83092a1b2729660af2cc8b26e53c1847b96516a12a3b84a90e7189b94f3ac2a4db15d09f2a4a348c50c48d3706da7e21ce325a28c9ea162162cc30c5990b48c116bd90b27a28ce315693a12638ac8424938ca2b242aca1ae2bc61875ab21681692218e3a8f5061a2a42c40c9390b2d41b2859151c640ca910b4ac38d1906b08b365171474345d10d057a66618e32164ac930f70719529390709f1524ad0b0b34543ad0d2dc15281848a2a4ac8691710922e6388513325e4ac9d1031c6579b60952a42544d98e2d45181d54f2bc2123290d10a1d4910b31031669b8859c61c645a4e12b21a5a9860614349790315a065184a93ac36c719ea10a06121a7590924eaa9151173d4424a9275232fc454938a1a322068b8be8f54ec2d50b03aa1224e2bc5f88496615e5693615a18e938bf42c22a59a760b61464d98615e2cc3689522c30c23c599161168596a11e4dc2d4e33d5230c7063a468b891a1a45441d2d12340c48d1924ccf))
(br 132
(k 9 19 0x999392cc254c73dc9d8c314541c12a514f736c274eb0b79661553bc9b84e9531ae4dc5194b5244f49b9561b233ce54cc4dc2aaa99661821666b8bf28ea485b9ca1462ccc742c2a63944e986a1850caaaca52ca1a8e28eaa84784daaa50c5d3bc2ac678c320414351cef574554569392cc5b85258b286554186408cf2cc5baa60f52ccaaa7e1391644ecad07d2763a826d4750c8598e7184f53329e2924f50b18e1432aaa39390b524413a50caa95d2fc5b9ea71871859a9e7b9b693897a1a0b31d633c6c85250b166b1885aaa4e430ce55641de41c33c568b34cc2ccd909793aa19862b67b89b0f73ac3346083a8e92cc1669b94331d0b2040e5272434af18e26c4598618e7590b24c2de9e83045991e27a4e8bf28617ea2a661227b9b68b8b289798e18e4f5551464fc16e6686698208138cad1567790d0718c1112418d715a18e18e718ea0ea2b49308128e6c92a09d1b69989515a24c858cf1b2a284e8d90bf18eba8c10609562bc13a5f8524bf33ca90cf43420cc759431cad1941222b4e32ca56ca89470ef1521b64ea6629238d3d056a662449308b8ef35ca38a3a1a24ccf2d409993a42cd72dc4984f4c72d44cc6c98610e1ac5199e72a360a198230cf50b30aea162baa398e36537060a16a784f8599823346186da8e8c86ca0e13a1168b859a6e22e8d84e86136c28a254b28c21dc5151931c254a32fc8681b666aa630c1eea99660a936c5997e0615c41d4a99435541851931c54d0d0db13927e638418912725f89f1dc2cc51c2555536c286aa8a7a8e63a4e718364c73941d2a29070548455950d10d1462ccad94f20e5a87184e96645cf50a312f2cc6390d10d2d4750a31ea1464bd1920e434e533d23)
(br 116
(k 7 14 0x36c0c5465230a31165f8af26c33cad46c51c8d9b613d31d030ac8bf4942b53728a1f50b49c27a4acc712b2bc5b85998a09f2bc7d4ec2fc1528d8a34648b85f8b515e8184f84f9028588192b09510a2d50b4343646790b2b4cd08d8cd3142568191710641cd914733c514668b52b4c305f810cdb11649c9d1272dc4b89342c51424d1725a22e9592720e1b68d90b4cc4344e91218628a5f8a4a4a2dc859b21252cc2bd4733cd7)
(br 108
(k 8 15 0xc491511b102051902255152364ad5522430c5986188941c35cef25620861a063942b4cd46c2b42bc89454224aca2e9e86b82bc9692a2a4416744f45984f4b318612648c97a5650d1706ba0638c95a0e0a941c1cab684a8d73353d0b69ca41cc50e5246a18778cd102aaa3629626cac85fa4e85b220409ae1f4e50328c32041c85d2441acaf12b3342dc618619462b45788219a44a4a24e5146691b11b093a9e919de394a1903093a461ae19a19a93a0609799a77ae254c72a369e87b93d2b29282dd371ae4950b0c115283af206192724435c93ada1029d89299a8d846cd717d49d030408ea186628cd06b90216695a4a13eaca2e12502e97e38d5949c9da1610258c30c99ab253c5649d8e32362b248a4e2362365193f0e62bccd45549)
(br 96
(k 9 18 0x13a22e838c524e1ae40c638a58a317e7a875a0e50d0b0518d74dc5f8e349c4dd3307533438c959ea8592f10b4b430c2fc93a1620e578cd48c2cc57859aee1ea6187a9ae53c3147aa4e1062bd5919a8ba7a07510639438d5549c5241a41a49d4f436c4b98a6b81d44e8d21f4c312b3ac32a4a94918a668a49225151b1567b9b624e5998a1ee358524f71d4a887ba8e0c546c890eb1171174acf72742b24e88d9ee9e8628ac9ee918618c50733ac51a0e24e41c959c627a81841c9f1ea12e10e10e7a92b27cb308709f36cd70b31f42be21ca78f7081564b30c51c6224db1562f853ceb0e53d4a38728d635c3acdb23c4accd0a39492063346d25635c5bd712fd0b494246a7824e92afe2fe7a93e0fa07a488488c517436c9f04f8ba448778518f640c4cc91ab61868d94f1494ec75554292488a30913343bc2cd3d20c46ca493d30c2cc5182d8ea24645c910911067790b3d446ca48912bc1667a89986da462cc81a6e41c9f58c4dc224ef20e206a79450b19de618559eaa3a2a0eb3dc15649c1d4e33345796d0db53ca284a91513a61a8e09520c13a4f90e0c71662dc518ab49c7d054a8e28e4a95e1492ca1c68aa4e18a6692218aa28418558ea22a1de3a9c6274c358c25415b3ac7d0bf244c504b9862bce30baa4e17549d6d1252bca29ee0a92ba6289528a494cd4ac274752ba2dc4b88f17e2bc4acab3dc4aca983bd2b49ce30599564ed1503a9de518a483dd2b5757f04acb31467b859a2a4f822cef51cf504e8f509351533036d452a41f4b7314d7055aca2446b87583d15240d330c554418a6b8f551c50c48cb31430ab2cc6b14325649818e759662acc53dc3153d39519)
(k 9 19 0x598eb1b64ac49c2444e89521a3bd151462a62441ca978a3275331c66188a81d50d10a22c2152b0959d648cb31230c28b8435232b2818256a3a929393a5f84b91b15e10338c5c4b30f535c41c8715a146618a290314749c8a97e4e99e12728a9194722a17e3946182bd8121ca287b8e517e75895a4e4e80d221c5f93a758c208733d3931c22a2dcbf28e25645436c911362dc49caf38c13a5f8308e53acf709e95e498274b735c38c15e4585793691859a762046b853caf24ccf2a446c4d8910e525c638a902fc9b2561362fc4fa460c720c958439c626e54c638979c64d9b65485482fa4095d24463ac61522448713313736ce5145266959662566183288111e10a6389d12e5b8548339c630c6389713a55a4e1160ce5b84992e11607d4bcab05fa3625c51c8b126236399b65483584997e4e9ae25635c4cc9786d93335c418f72ac4887b8729562442acc726c6189c85951b2a4958912fc2ac6b93a27e53c4798d10245c45c729b614336c40a4e29e958bf09b9229782087b922ac9662a2041544e512b60439411672a8a1ca7b92f1023087b8ae9814ad710e512e3a8458599ee0f7214e50e54bd3909d35c08a4597e5b9d66281dc8507320c4f82895225c4585492215a2dc2068a8b72ac7507328c1a43aa7a21a0ba1d41cc1b6418d72a51b0a39561ac8b08b18e5b98a3084189f1462bc56912086a3640d470a30912a430cad15e9199e2a615b45c8d92f33c54ca8a5618a35d3d08195635c5d4ef16f23c57a6619e7a88d8eb0ef4cc2b50307511e57a2a4981d5532564f5712924341d4952bc638959863145482364a98e1525f8c320c22a549222064acab09397e0ea5794671836c9f04f9c6558b715209f2fc254a920c3d48a87518a9c86385b93e0c527c9f92f2ac18a3095221a27caf4ac3148d8559c636c913dccd))))))
(br 109
(br 133
(k 9 18 0x4f95a0f527c499660d625e7a8a312b10a668e32dc09d2ccf533c2ce41c9595327428e4ea6e25a8d89311b40c3ad0d2fc27435d4b1132a435d6f09d49c1ca434548d22ca9398a0998629526b8e522a30c1ac494bf09d3147188949c35c6384193e13d594bf0c5174b51a5490bf22e25e898b2a5615235c63a5a27a8a92624a0d21129e9ae1ae8686b9261ae069224bf1ca9b835c9ba4e358e340cc11250fa51413aa2a0609d40c568b716c49428aab93a3b8818d213749446c4950335d8102d51b214058d1b494bf35d032de5156505a9ae56446d25186a483ac9d16e30d0d0bf24ce913d25e4dc1a67a95a05c52f554a19ea40cb3a4e4dca7842a2624e2d4999ea9e97e2ae13a224719ea4f84f8ad31c3d4a1a2e1270bf2453d26e6782dc4f90a31c678bf12640d0d2560bf13e51d67113434958c719e19ea1a5a7882dca29ca2548388b9073142b4428d313a2ae5489305498e34c33d3f4b51312d29244c595455b448c2dcb2a26ac8aba9e25e13746c919032fc9689b9230ad1268992d2866389694925e839d611b13d31ca90b74b4618524a90eb2142a49112e25a4e90318e5f8969572ccd703089197e569171ae16e6785698627c17e4b96628c2fc4f82c96e11a8b8d7274f54045bc4a86398a12b28663862a7a17e16a638a911ea48d227a256a4aa61914acb6895a02a289e8bf08b2d51b067a4e718478d713d44ca78b31c6ab8a289e96a27a629010b544c25c12746cb52fc718cf12f31c618a30e50cf22e62966a48b38b713d2cc4f50112755444d4f0e3236a4aae3b84aca792e12e9f88f15328a7b82cc66a5e23cd705aa5e31c9697e4985a862d2f07196a938eb11623cbf0b516e6b8d314604b93a514bf04093a678d327a5984b86b9175bc7198609f54ccd3d509)
(br 139
(br 103
(k 8 18 0xb68a920e2ca1ae4e889514594b50b552459c25d4f1de21aa48499ae25a24d133142d415e6b98b1331268daca9e89d8839262bc6b9ca15659c15e559ae2fa2acb311e514f51750baa66316a5a92394a28a697d21a4dca29334ec19abea0624a5783345a9127a83eace35cab0ad5f44dc2acb55bc2448490223c23c3e93731c2066ba8a0d726e5a9ea3165bc6394526e6284ba1ab2a3216616612e8993a2dc13d44c7a94319c26e4e91b1564888a95a579a216e13a16eb280e62149baca4e95e2ccba9ae2542124e81f49d2bce50848b73948998a156418b695a7489c8514d743420650c599ae0b53d4a289b20d25091454f115916618e40c314d309faca57a261132bc459492ae4d85b853c932a48988998e2fc598af4240e62cc226b295e15e4995240cd70b309fa6e5788b3d501)
(k 9 16 0x11318615e6884498e2365f8638498b335c35c8497e7483d4d111b18e8489323c0ee0632fcb5106b28b311e554565251266089e8568619664b84493d2fc46c46cad2bc1dc254c135c3a43d4b511e35c548cd1842d4e504f52f1d26b93f12b25c28a818d71a625c9397e17e26e6890d2bc15e6b85fa8a2442fcaaa5617e7a83b9ca8493a9985b8c10c1126418608bf15e4e84e85249d344911452b4304418912a49c8779371ea1de17e7a90613a568b495524c24c913c51515927a0692a52d1261dc35d990c70c726c7581a4a935c2accd5244cc558598ee4f425e24c5faca0c75945493f156a3872a6642835c7d3020d7184690309ae6684790d2454909ca5e49ca294f0d74cc9fa768c8998998ee13a2ac63a5626630c63866a569e85bc770974cd5713f12b5bc4f46b2669d817e8d83b8c349c2fd335254718b165434a2848d275bc99a5a1664cc778b60972d41ae4798e1165f8e508b12e35c464e52ac4f4b324d090558a1a36728a792f5f49b875872a1249d6f0690549cab2aaa3020974bc4bca91092fc5baca9585489b8c717c9f8559de2744782ac832fc1dcb751c46c95a667498a0af12612e7a88f3441164f4932fc34d0d12a454af0912cc4b8e530c2bc6996e08517e07d2dcaf1666b8898af344a90d30bf10a579120349525f88492e454428e51a63d4394c318414540c6115e21426c479266385b84795e0733d4b305ba3610a3d5332066b8454af28a30cd30c3091966579a21262bc4289b9ae20cc70450f13d43d5150f5514bf2742ac1165484198e2dc690a28c2274850ab0852dce50b716634c770639ca23c4885593a2fc5992662a0214f15e1025b8ab23c52c42486a864d88a8434912866293d24a27a7a87aa0213a5796625e25e6289796a049a5e4d98e236578978f515e5b82f8c515e514b34ac5f48c862a1a2de2acc10c546c46cd13bcf7))
(br 151
(br 103
(k 9 17 0x1de1460ee9e886a9e1494f4b31491265f8a79493bd1b2462468382757d091152a282bd651ea328b290d2d44b4a3849854b22b298a5445753d44c4e42d54719a2b441ce50c535c4dc718bd9c635d732fa4dd1301f5655c51b165434af11b0d72cc2ea8da9aa4857a6631c93afa2cc38cef26e5bc868b883486515e6b8c50d73951b4ec38c12738d8b5e4559370b5454be86baca226569ea8c825d1314614627c4ba4e26c2262fa9d9222148685593711322a86844d1538d651591151f49524a1222749b9ea579a21651f4578898a905495e8d854907514d712a22662831454a264f84a9452b42ca5258b26e51486a4a0d746c919ca7488680e68a96a7784885c4b98a34f4d70d74dd1b3c43c41ea689223340f519c594912bc56a2681813d2cc5fa3641c8a923031d1b4b5130e50ca8486b9265484a8b29ee1652a49ca2627246c6b8f72864349190a12a46425a4a89744c86b2a05959544c7d122565151ca5788d8ba92a15e8a8e528a15e9d95a29e08565423c2f238d951f4a92b2514488ad44c5fa0613744c15689a063dc519ea1ee434918a4a3644c4b48490731c24ca331501)
(br 113
(k 8 16 0x19a24ea48c30cd24c2e65a8c544c2d4618c514949d650c518e33457a762265243dc5988f17e488488bf24c10d454912bc31c578cd226958618af394c10599ee2dc44c1f4952364342264f8ad15113d55c914544555524a5785183395e499a2044d1524472982334838c727227d030ef18704789f13663aae112489392563b84891a2ce938b8a7a5781cc3e95e49a26055c48a2a4e4af266898ef146868668c316e8d86393912226e4fa060ee32a5643e95e23661855a4e5f9e22262065f85f95a1132fcb5091464518464af334f508a91b2bc18eab846836891159274772aa57831caf40d1308198ea287b86195e9d88a93911340c398e51ee246488a33d501)
(br 123
(k 8 15 0x9115e9e89ba2a182a18b88d14941dc349ae4ac15e8aa460fa5b43148a92226ca28d10579829d86099a8686089e9152bca91271ae3d5071154e435c236a493720e629ae3acab1663d468822a4e98e35caf14f2763d4b7404314594b51662de2de2de42aca1663153714916e2cd1b3ac394b28b524c18aa4a4e2ea314cd04dcd7166564a7a9219a49ae62721ac50d2b0e535c2250d0e524caf06b96a7aa3213b16a2757d0b316a20e2929598a0c525aba9aeb78968aea56868be90d16a0ee4346383b90d2acbe98ab284e9ea0ab4ac5994f51509)
(k 9 20 0x69194c10618b317ea4a128d925246186818489031ea2e25f9e215235c35d470ad17e3057121221249a262262fc2bd033443346988d97e17e2b497143226578869092322bc518eb35cb69712ce848851e2212748f52aa50c3a468872a1217e78a7a11e2fc30455cbf44c688424bf1a2578898af2125ba1a16744ceb24e48c1e25f85fa1a8193a9980b71f49f1ea6882fcd134c638b519a17e3d430c7a9a217e4942dc6383b97e899031664f85f81acc497e6892217e1a25795a1568393a28a2fd3905f9a25486681695a8c81cc1a48919a4f8913045148c8cd1223085f88385f92e4888f03c4912fc6695a1a234c668eb0f13d4ef0a30a3a3655d3d2bc4e4c724d1510d03b8a39466ba363ac1a63594741c3ac9313b12689844d370eb17d21a8392611b5946b92719a3b89b8eb1675bc5f5132369d83528d9d64cca386ba4ea4a322ca2669d93d13311b4649e88da562667792320e3b82363bd491dd470ae90d41c25677a36063a369ea26498b2851a1a5252d4240c7215652760ee09d1dc428a951c6707598e41ce5063a362fc4ad0724c44c9f3a4c50c30af03b8428e65b85992e28c2fcaf35c0e6558930b728c598bf122628a79a20932bcc70bf25624cc346c13a7a8c345429e29e8195e9188a845447a6e53ca18d71664e9330bf1ac498c509d4ac48c99a320bf166bf859a562769b94f1268d9d604693a254af06550d1792e24693a224544932fc214a904b96e1660d646c9b8ab1dc1dc9d2bc0ee5f926688a282349d2fc4a8c335c214c503baae184448930af2b46298e8984e8358eb2fc30c5492e17e688ab1461464fcb70a331424cc741d01))))
(br 157
(k 9 18 0xc71030f12bcd720e49d4920e4dc9196f22643444ca786b91e0d624c47a0e1ae9f81a435a0e4fa3221a7788d841d51464938b2a267485955f27e2f88f06b27d0714349c554ef2de848838478ef0ef2923589346d3d3142264e4c709398209f304304b71563593904f9820d612e4898a8c86291e182063ae69ca3249a0e18a2dc49cb18d4aaac196f1192b53745431435862854862956358ad1a20d661a0e24646c35c7590315e35a6e0b70b74dc61a364ad6f095956344314d724d01024c6ba3649cef11b11b35cb392755c4b47786b88092e2bc4fa269fa6607d2bc7a84653f18f1395fc13a9face46c5fd5744c8198e13723663a9e28646c358ab27e2724fd0313f25c4dc9293d2565fcb749c30c1829fa4a48c0d25b8c746c5185551b11e27c92a9e16e93a0e18225c25d0908712e9384a88921a49424d3d2bc2c6418ad46cef38c4349b8af2660bea0ea4959494809230578b513a6b8911493948089e9010e524aa49528d858ce320e2929b901454455390a306b2dc46ccd1151224048d92b2bcd10b7a8620e38d2726603b98ab78a19c654d2b0cd3d43152d28a0b293e2bd2b26686a127b862844c91b22b390d10d25aa7841ce52ce4b441c71a4e9e87290721aa486ba36a6a1a2044a96a16ab883e915115254a90a196a488454b515e0fa5493e0e31ae4dcb50872543e9ca1ae44c5788daa249c5c5152cc4fc99853cd70e54fd1b10727e91872a6e20e46d2731406146ccd11359c93849a8619a59c9f92718e438a79372bc594a193320624cd708d922514b31152de594f52b5191131272dc50c89889a6e09146cb3139434af1ea6882a51b24e3bc46cd709d15a5785697109f95e6ba26748a792316524a2dc5aa36454f11371ee40c8a82b4af16644c7aa460a912e898b714621a578ad1572cc1525589112e28c598af35d1b404cf)
(k 9 18 0x1521a62dc3acc71ee30d011de22a1ee6688a982143226898cd067345474549c92b2bc2146097e0f520c2b2165151eaa392b2d42bc7a8f72569e8304671ee1824fa661ea56844c839a215e5f8f718e8091220226e4043ac4dd1b51c4348dade2369e97e1861012fc4792b3ac15ea3a263a48498e2364544551349c51c404bf10327d0710912713e688c13dc0ee18c9397e3dc59a664e8ac883a9a1015bc9390728e3dc778ee147404968aba0e3bc7b90a11913e8985f91340451c5751b1dc18642a0e27e424f70839471073dd0923644d2d594c512713e15715720284a8e0b2554b70b717e6188a95a43417e5487722a1cc788d127434449d150788b249c8a8730ee4a92503b8b25a90d224af09d24e2dc7b85c4af334f507a97e3088498a7186392720208098e89884a0e11b3a484810eb78d159ca2a0e93a5a20e25a898ee0ee11b5e52755c465031033342365988681ccd12dc59c3ea322cca1a261ca435091132022b49b157044d792da3e85bacea383eae62cc51d0d12750c454ad07346ce32bc15a19a5b8a34645f8699660b22a6bc9651665a859a121ca5b49d0779432028a9e20f7146598ab17e40c8382bd012dcd13d4cf)))))
(br 103
(br 133
(br 91
(k 7 16 0x2b4424d71cc334d31dc478970899a64184191626d170f51250ad5e4d91253a47896619a2ccc7041a263d4d121a10e28c1667a8ae91724e9ea121f410a7a94f1464249b0f535c21c6b9520d21dce9092849d2514541d672b67a8d729e322849b27288984daae236848a296524e24e4d9090848fa26ce536449c425372269d8899271674f52d08b0b326e8d9ae24e25c5993f12a12728cd10b30e64fd173d501)
(k 9 17 0x5f89ba4e3a4a7886a8a2066686c9273d426e6c90d35c454939e20c346c146a793749d010348c70bf18e3ba364b47aa122122b629274ac61d44885484dd49244d916d0a95e4f102449f49427cf53442ac3d4939662d438ca90c33a4849ca17510a1ca6ca4e3d41371d5751ea515174042c6434bf18a18a548bf40c6888518e2cc868c5202ca88482c9e25a818a4f9522c65a83592740421a4bd6326e25e80840d0149c58d2d2fd6507896a25e808c71a224e598ea21230c2cc9398e5142ccc50e326e5488096a1d2869ca25ab221218ab190310935c568e521a2a43943e90919a364429d221a27cf1109072a0e4dc9394608988359ca31666c853ca31aea58244a34f42cc2d5091ae344f707a8ea344950d91e2668898ad16530c598853a58f07a9032b47b8951d233430ca318a11524a4f87a95a20c938849ae28a424e92cc2268492d2922a4b55ac3948485184f8ab41c3451312738c7294330c38ca916531449c44c194f5424b50f714659ab2408a99030a30f754c5587a9e23a46c94521227e2ce7b8ad44c1a27a9571b210e6687aa12a7ae205f9a2968899b241c2ce898ad31c4b50d10d55c2ac2fc8990727cf50b397e81ac61a24f4a18688c31562b49b8b53d4748a90d11c653c74a4e1ea849ca0d91861562fc5aab253d6512763c49d2d12d0ca9b25943a98e3145a8b290a26e11e9f9a6898ad8b3a6e53d0913729e58c49d590c712d2cc21cb542557023d4f49d0308b0c339422c5f9a211e81828d272ccf540523))
(br 151
(br 145
(k 8 13 0x20e21a2de3d5670a34355b41c5b056cb316cf716321a89834cf514b1522d8ab9a20f516c9fa027188089f86c9a68989f9ee0f54542bd1334415a96a0e4345cc1d4838f521a968f70f134cef26c3d4bca0615a3a443477a9e0a340d270e330ca290946c59c7a8ae9ee1ca59836493ace8993f09f95e7188987a8e310749c1f51359c599a227e2668395743434cd597310d4b44b49b0d91ea9383c52d14634cc33bc5747a85f88387a966618af24e3353d0f50bf58c578cd4944050d40cab)
(br 91
(k 7 14 0x24e38c214639093bc668e62bc998578c726c4ece304ba12498a346c26c598ef2767b87b9a613b59c7790d22e83824c808ad26c598d32b61a64042cc498e32b46b9374ec51c4050d1662b4778d746c33451d090691265682ccad3649682bd3919c31c9fa0216715b2ba8ba6649c4b41dc5495e9f8968732cc518ef35c3bcf52ad13)
(br 163
(k 7 14 0xaf434c311934cad95e5589b14634c26cc75cc24c9f8d30ab136638639a2b28f544c0d931d130b9a2631ca30c730ca5852d191467186989b296999de22638c55a4e0af4fcab8d30d331c6ba360c7152a59432662bcf7044d3d20e4057929208f15e8da9e29e16a345134340d68986680e47a9a2365132ac3bd7b59c1c631d6b50d03)
(br 172
(k 8 13 0xa32061ea71830c77103224478b60b66988a8e514b2062263bd3b16c0b6818f7404b3059a2611e5148698616a44c818f538c2d4729a63584e4d30d33948093a514638af1e23350313914940472986232524e31ec3443443686891a4f846877a1211a7a9ca11a11a8188532a808448e5394f54046c8ca1d23c4850894e4394428dabe8428818fa48859868a261ca3c4d313d1e22924f4baa02435030d11ea718ea5587a96511758c86878a2a4642ac59863a265249f90d0af292718f7404206838e30c31ea8c9093949306ca063941e238d4b11550c38d3b1194cc819de0b317e8ba020ab2b6598c728a4dc869ee1032bc40c61857956688819ca1ca628718c331c2028197e838961a6594838f71c622a0d12cd250519a2364638a927c628b558c1c64648a93ec68618b539481)
(k 9 14 0x30d1922657434c669130e52c62ccc31220d3594ad45c3dc838e35243dc30ce510a8681dcc311910a09b45d491868d9131462327a8929b26b90d3bc7b8bda262cc1dd1b113236ae84e49da1a574c716521aa488c87790d46c2ccf720e728514ad1a64e4729011662666b89ea368b926152364a488127212678a061b220638c89a4a4341dc7a82d8f530d1906389d4645484b9a2b68e928a1d2668599451ca16546c898ee2926c841cc322634cf542444c1ae559de43427e899c634c30c8993309718e778d346443425c25d1353ca4a061667b88985995e20253d0311310140cc71ee25c3a4d345c3bc84884a2a3bc569654646292215ab190d08694938d0115b1c672a3649afa14f40c156819c621a2bd071ae424435191ee0c740c5c49710341c434d744c3442448a9633bc4f456a061c6808f70c3212638619ca8d8ef4648a8e30e31de8d90d0ad18e8386888d87495a7790d44c30c464d312d44c30d070f538c9f0a31e22c66c89f40c30c8191b20e38ce511913f1663651b20e30c4351335c8113f46c639c62ac5189f9a60e34648483e8ad1223351b0c730cef1192cc30c28d1b35c30d27021a59a32998c72764dc3bc404c746c34d433dc3d4286488f538c5f8b3a0e5140bf244d11e2928156b3a0e494a79431669386c99a4350312d6b)))))
(br 145
(br 129
(k 7 15 0x10e9e9661460b28fa518b995b21a514950a34f50715b2e61161e243ace5998616522c58ca98939566186189d5645954f21a24a465452fc244a28254f12d44e89f09385a9de789072a65189c95328cb189f41c9f9471de6184e95a1672cc839561a21b2559192025f9ea0beace56cb315b29e8d8ab0b322caf05f8fa0ad3bc28e8ca9e59c8f119434cd)
(k 9 18 0x19945c28a8b81f4b32ad710ab166ae82bd171364a88b89fa6e4f8ae85983995a2bc9b1394ec59c569470ce4fc8b9566383655d29658c575011560931b2ae92528c404e9101136202b393912d314a292a0ad24a6c8b38e955c57aa60c32261467a8af62c3d57911317e3d457a861254e4a392d0ab56c2ad4b0f11569d8558bf12c2fc55916b39a20ab26c12a5790934c29a4aa7a03e9eaa989c95e21226c212638fab389d98a5183145ba12749ca0b1ab22fcd11361468c8b78a915e8486192a13674a1a136156136b18af44c254d30729563143149b3a42bc2555927a30e899861a65fa2e8389d8ad13b24e1265a8a30b50b718e4999a8c824d132a42a48513b11b334f111507d276899a217526c86868a261953443a9863c52d023c9ba322fc464b320e2acd30f149c4588c9460b70ce518e5116689ea16620e5b8a989c89ca5a6393f44c45889a760ab28c33a4e10e26d1b11b334d93bc30c4d89515719a1863348717e4984da2649c232638870ab0b716d270a92122b4cd09f9074e46890d20289a760b22b62ac4d9271f41ca688f122a1168092a20251c938e54f459c9289522a2cc464e5236438a388a8954050d054aca2d472a1221a1e24f99a5785c51928e19a8489fa022762cc95066a3277893895394f538c2bd370ee204478d328a4d93b0bf12c2bc5b04f89b95e2025b9451224d88b1cc17331cb720c344638b8a2620c5f8459de1435742bc54ace3bc729365185a8a30579363a4a193b44c930912023945193b0af3351b0d90404c726d131132bc4650908993a7a8b99375142ae2bc6c8f54243d4a2a2e1251ea2d93928a89ab61533d4a28628f528a4dd0922c36457a36598335190fa19a478729671665488c98a0fa5cc84889a5a2264dd3b07d49c314969091264d85a9220fa578f540444c4241cd13083244b31134dcd904d8b8a12226669062324249f13b12a0fa84a02394e92acf7))
(k 9 17 0x13e24a24a66a061a69c9330ab39424e81a0220e1670ea8197e3bc9998607896a8189d95e15e27a89933091202ad96613a3bc5f8a596661844d390f758c44cd320e4cc8188988520e3d441d3740440ce52ac3909d08498646c7896a1222d4d30cd1ea4d85698e31418a4d95207346c4ec969a609f0ee7482da32345130c31ae7a8850d710623c7793736444d032ac2c68191313312d44c8c92524e46cf727a1b227c8c92a0d65688d90312a44cd702d3a4b320444c4e4f71ae2726184d8bf20e6989ca0619a4253d0ad94b41c898f70af34c3dcb31ae113345034b444c13a898cd40c558bf089945136599ee1de4b8a189b2bc3bcd31430e53a47b8cd46d3324c0bf16a2bcf712631c2ac2ac8f49c9ba26136a182bc7a973232434a493720e5586291b26d33035c8496a8d9132663bcc313729650c30c30cab41c3651323622646caf34c13959d1312d22635889a8616a2bcd71274f466a06a387b835c668e61094f45f8f72cc2cc9346c418638cd26c1193349b0974ec3dca3a722b45cd634cc5151910925a59c4e4f753458d5b0d915e928398ad2742746c84ea12344a6a7a24e58d010d74dc3dcf52ac31c27a559ee26cb344c25a358af1d20e94ec2bc4dc57ace3a44a956898bf1132cc4ec8c9091f444ccd34cb7))))
(br 133
(br 97
(k 9 17 0x838972ac2ac2049718e6b88394615735cb307196e0969a6898e941c44c958b30d11b25650731d3f10716635c4acb713c2261a28396e05a9c64993f10141c4252715a13a348839b2638898eb45c31d0306ca4a4cc2b52708b2dc2363388d88da9645a2e2de14745d1b5242b4c71011d28685aa0624cd723c34c34cb711331ca190312b182202438a59b20e64a86c9273a4d71c612a24649c95860a1a4cca30c72023449f933146898e91c68393e0b60b32dceb14625c958899a611514649c2dcd33444b81ac9f16e8b8952564350720630e215590fa11e608478d20da668ea1c61c69e94322641c3352b24c10e608a32740ee4b4348e31250103ba921a4a28c225641c4789b0c2404718ad3c41460531f49f14940447a0e24a718718e52cc5152b3648498e13a11b5acd908d8ba204b514b2b40a4a024b8f510a5aa8e0f520412e3b8f52566c9560ad0d92ad4710269831cb324c1cc8d96e6ba5e0e94fc202a2a562028b8749011663649fa3613a46c524274f525a759a209d344919172565588b92f0d122e968b312d49c9e896a567883c46893f2146b893292868b584341b2c5a4697897a2e246b5855a4eb389313f56c49cd740c24e4fcb308b24e9590d38cbf)
(br 91
(k 9 16 0x12d1823641b2458808c11b24d84f94611e49a260e69d8688808788d29683b8851f41cc404688fa11e4fc4398e15a4ac690732ce53c92a2e6c89b94f22e2fc0ea394d94bc2fc95a5a8483649796613e0ee53d1718e16697a2623c21c418730ee9fa7617e27e27d2b25e2564a813d071374fc3c4bf08f4bcd108725e4acb308f25e11e9b8b313f25e958a2a4a729ea0fa07327c9f8ee1ea5f88313f1accd34c2fc84a2e9697e31c7a88b90d18eaa8ea12d4348494f27c4fc8488498e5685f95206b1124f87a8b31d42cd3b12660841cad93725e24ca798225e41ca339431449872a76434e90c512641c3148510718e968aba9e34c4b4bf14f4ec25a48c93a7e394f5404eb093a02424405131130e66886982d98e13e5484382d8be23cc120225e44cd14ec1469591b25e2021469b92b17e9385493f054aca454399a289854c870c744d2536448c0c73ad2317e8991b12f4ec4bd2b24c1a659880a5627e6084f527394f538c10d344838b289344d470c13944fc54d471ca1caa29ea24a3443d496863a4a8993e24e3d43d4d14ac10e334d12a4574b78a29ea1673d55312b31c51d3d42412551489a7629ea990d3a449c494729ea3344944b4f54ac4951303a9714aca7881424d93dc22c2fca9054a8a22c7290a24c1d624c399521528687293a348458eb3d445cd304f5273d486892aae0d22567a8bca8a46c1a50d4b421aa58d32364dd3b3044944cc9312f08149495a76276939d21ea4bc7593308b49c53d571450734ac2ad3d4b48d93742426634c64480a368b853d1711744d7113325eae84954b1d24bc9989788b34ce50409a61d2a78b78854bd2b12f0b32fd27364d7)
(k 9 21 0x1a68983947710a3e85f8d12443dcf5049cf72fccd0d11d224e4957f0c7404eb1070bf49ce30358d92fc32a495890d61a66c87a91358c7193e1b224e6391720e808314eb1c6728ba1ee0fa38d271a60ee6387a8e318e55c6ca260bf38c5f0cd0d11ea21a9697e1071dcc507710a334e93ac4042ca5f8c552431d570b519a2a41f4e92141a680a5a17e7a9ae18a0d2458b512e1164046c8ee214214d33147a9ae21a34ccd03b8d7314669d63443acc104cc49d53524eb0eb4b446cd90a2a121b2968548d73a4524c13dc45cf52fc1dc3acbf0d91a611b2fd530851b2899ae2264d8668d74344ad0331c27e5f893a9240c7a9c62ea8e1d212b22e22e8993e23c8387a8d935cd30479823a4688cd20e3146b9d61821f42061dc7513a688d909b12b364c52120fa59826d090ee0ce9e9ae638e320413f3ac968f525615a8197e25e3dc8f12b2cc4ac9f9a61133dd2720e127364e3075a0226c2129792720e9688990755c1a44297e19a424d908d99a3ad0331d230d3089a0e19a4d8959071f45998e09e7b85f0c11a62cc8f1c62664ac12b424c521a1b21474ad0931c4ecb30be9788f35c4bc35d070c1113364868e93dc719032fc93)))
(br 139
(br 91
(k 9 18 0x7486ca7a2464ad010ab23657815e55a022742184fd0125e3583a9374f5130578578d689844cab4249d88d986335330af4544649393323630419d732aa998af0d34f44592615e3155b0c508134c8d91251c4244cc52c9313d2ac730ab49c4f4428931ea4581cd1312646caf03b8d2514399a64e89991b0899092ac2ad3312634caf11b1862cc69a761264ed451ea8080e6598339568d89305152f2ea23c52c9f1cc4f51b1ca998ad88d9864ac23c9fa2614556cb31264582a4ab1ca578514515011140735155d2149e92508b13a7288134cd935c1b213b4bc5553d1d26189588b44c5586291526c2024d95e838b331c29e8d8c30cd0751152bcc32262cd33059a124cc7498a16615615651d132564dc8b1132bc9982bcab46cd93bc226ac84bc89aca2aa4ac9b8d68495b12b09325644c91aca8c86192326e51c13a49a564b4e90549ae44c3a4ac86b9450fa8c82bcd74249d07d1263a4d30595192464e8b512e4e412e4ea12628275133041268c8c13344dc25ecc8812743a466a1a44a661128a9d615e514978629de0fa7a80c26389315e4d845aa61ac18c4183a8fa1b2b383ea5618a808e90751ac3395611a1564ea1a8984d89283bc5fae689857a565585791317e9e8578394af26c418bf56d2306092621a304ef08998a358304e523c3346084298a4349b3ac314868eb46c20c898bf34c09f0754ac9e9827a9390628f542468a5a10a808898959ea3ac9312b2120be1ccf515b21cd92ccf7)
(k 9 16 0x1592fc898a59ae41c1668191b20e49caf11330431c4b92715e8484789717e1de478973ac5f8d32d41533bc728ea5787593a0bf11944c9d0932aa83a062462a640c932369e821227a424931ac5f93a34ca39ae9985590717e27a5982fd0309341c7795e0ea266779431a60951d507304344a18b31472fc9d05fa4a43441c932869c81acb188741c4bcef17e78a2a11941c4f834d471192d42d4811266b85a88b3bc23624c8b12e34cbf0959d61de3acab3a44ac779666283c47712b17e31c9185f8c724c9da0e3d42d44ccf5063a92a389335c15e35843a8e16c598579ea17e4bc16aac8d31ac4b0c713e514af92f1560f12d4bf1742bc44d2f24c35d1b08d97e17e24caf13e9185f85f92f24c21c83a4635c2d513275034040f5404404752725987a8771250ab0ab4f54907d3a48109598e498458f551c1029793a6b85246b9664aca193e2e659c9291b2b635c236a391648cbf11313d35cd306b2bc0ce3a4af41cd9))
(k 9 16 0xab4cd6717355cad8af28e11e2365f9a628e2bc2b6a3a061b29f98e0c5055ace9797e4ac404c73ac46481a4e09e95e728d109d86696f24c8f1b22ce55caf0458ee4ac4a844c8f24c44caf13b52c2bccd0b33653f31cb391321a688e52560e69f94b02bce5464eb23615e9385989309d1661785b9b212b1d63b95e27c24c5794b15726c8d91e63a5e15e0ce4594724e2543ad2b21a5f9c612f0af0e31d438cd913ab3824c8f54c2bd2b3442b64bc4bc9340428c4d92b364256b789315512a6c95e08491e5a8ad127236579c663831ce32664f8254e343446cbf028d5b1d2565010931560d14049d2fc4cd2f12f1632b25789f51c2745ad014f427c5f9b281a0e1461467a86716e31c938518bf2d60a316ca387b56c7595e0d10f626c75a2a0b53c50721a2a64cc4bd0d464394a39d24982d4728914ec4648b13b3344ecd10752326083453927a1e28683353f24e8c8558eb454af1130398af2d4458754644f48a9827a9c6314ef)))))))
(br 64
(br 121
(br 108
(k 9 15 0x459ea8b81227ba563bd272462568d88ba9e50c1de49cb70ab3dc2dccf15211262a2604796633c558c30b335d1b091a069382cccd0d731435cc11861272cc9706b8be4e8599768b8aa8cd12d256628e52b20c545d270b313a7a853d1748cb711b22e644c50973d4459562c2ae8b09860b73bd5312f4ac6785b859b1650cd144d3d0d716630c10a5587327c3bcc51ee39c7787b99e599229793724e25c4f8ab1ee51849c6b0c516135cab1ce1ae27c689ee28c1ae20ca333c9d0ef0a313e2ac4b8e709f45c912ec6441eea78cf13e0b344c3d5174fc9d0f5224518d12dc5240fc206b08d16541566896117431a2ea924888916e6680fa33d131171cc62ac219633c91055b2246c899362060ab24467a926b822640d952922286513f13e22ea48ba6683145d224a94942ac6188b84f8ab49c27cc30c146c5196634c1f4a499e0cf1333bca922e5d85489ea2e1529f8929331ea7796e0ce0bb4951727e09f49c5b9de1663bc44ca946c2a4731a66285183bc4f8e62365196e24e15403088e679468d96616615349c16ccf07d39c2251758cbb12e09292e086549662dd3f335150659130b330c910b328c5b84f852c9f32c2cc35c9f30c2cd2f0c328c0671ae819466783e84fa8a13e7a8e52dc9d117195254a297607d0ca678ab033c7344c44c998a335cb7092a5e22e899765485145f059a5e7394f1ee0c3126599ae12b17c17d452dc28c28cd70d74bc4a86b9ee4f84f84f9461751f48a9452dc1acab3bcc113b09f49c7b91305f5812a44f51735c1f4b70f725e24e8b92b27644c29a958b735d950871272542dc559ee0be898598e523d4531519)
(br 120
(k 8 14 0x6988998613a5993e18227d150972241dc4f84fa9253cbb09f22a438858d115a4546288923c2ec6295224a11b4948a92121a4c432c4ed274fd69086ad24949ba2e27a24e2553109d2aa1869893d113314591a2ac8988988e6224a92dc0a9434ab524a916e8d91333228eb498a1524e951062949434890c52929e84e8a916916a449991751b64f4908b329ea4a2a6b84492522aa48d102792e254590cd1ae4496a26c36c9d04496a26c6194608b434c509b11216a6b8cd2dc45411685a921468d8a4a06598484d70c51aea48518b98e31ac454db4c421c8912712f3149b2a4cf)
(br 104
(k 8 14 0xc325c8b96a19e3dcb313e2dc4f44d0ef22e27cc10c12a23a82f87ba2645cb316a4f89290d2264b88b88591727d270b330c5f4cf2744f42ed1721627a3aa920f55444e8be92215aa487204fa2e33c5b8b2b4836c4789324e126524f70933bcb513e06b2545150d09d49424cb5125524bb0ef21a55832c4999a19a8692d1173d4b72241243dc5d87292a1de5583e96e2b45a8ea18d1ca254608558c31c633d751d43904284f8ee7b8870f725c26c5a9131862864399e4e84ec32c81a4e2862ccc333c33c970cf1864784b88f45c25428c7b9ca9884c4bb3bc0854c4951593045a96e9e8b995719e4dc9d8898b52dc6192f1130bb674ef54519)
(br 96
(k 9 17 0x11718a0c52dc8b13125c314d71ee13135c898ab1668a83dd131553d46b9492d44ec619491ea24c1563b8c312b25c4f48a8e321c1f9ce14524c7385992e0c325426cdb0a911266825cb321c3d4739ae17a2e1660ab09b28a4d8eb2ad571dc9d887043a321668b9ce178d70ab1665a9ee9789b89b12d0ee8b89b9c618a1567186194f2ec5b9ce0b5314519ae1ce4b8a785a9561262ac9b09b2dcf715107b8e32dc890892ac21c5a4b7314568628629ee54a7e2786191707d2aa45c869692241f45a9ee26e1ea49c7ba262422dd152060974cc50d0b22a3144f4f745c42c5982cd3d45c1ea59a2a73ab209d09d2dc8935c2cc22a619ce26c5d8ad059a2a1d4628892ac29e8b871a5e4384982c9666b84a8454249664b89b3dd4905998a35c35c4b862a7a4e86597624e24e40cd745424c5d8b73dc2ec498a98aba2e5b8db53c1c64ace703e9ce7b8c309735c45c7b96a97a322f849c978691122a4629ae22a7387aa2e0cb39c95943086a921b61865bc6b25e28d191192d4d70a4a1a10d524cd1ea4acac835c9312a3d51945d330b4aae4c453c35d31226938524d74dc97849d2b29e1169893739c50ca48a19ea4ac5253745d0b0898b32565246b9262925a84ad172263b821d191d64c4e71132569d9ee4f85582ac97136312564cd073912be846c892dd1503d473a2a44aa202cab21ea39c819494648da2a1ce2dc4f9123a8629190ab2253d061a323144d8970b52245b84494918aac835d152a53309093e22c2664fa2e0ee3e855c772ac2543b93b2dc1dc4549f49c2262d8d305253327d3712e4d827ca299a73834c738ab1dc09546496a665449f2d20754549ea92619760b725a4ec7a88d91939c7d08996e5a88b07d036c971f527176226459561555243387308722cc338cef)
(k 8 16 0x3e88707d32c2ec2752726c45439959136678494cb3ac1a43e8b735c1c6228598ad454454b506122c1c622cb522a4485a85a9128d99a0f723c4bc2b638c2790e25e4788b39c19cdb0458aca920d26b9312261d635c49d494bcab08713723cdb3dc22c36c22c939ae4c4899ee1371167b9ce4f98a093115274d72dc35c4844884da26126758314f735c5148923c136998d727c4e9961767785f44598a1368a84d88b36c7b996196ab8a986289e28ce70519ce5342d8fa40d270911b61ce7ba9e11536d450a19ce16c8190e22a10e122598c511b4552713a9d836d7344c1f499844a36314314f71032d43dc8b0c5274d733d19)))))
(br 115
(br 116
(k 8 17 0x17d634bb0669461752ca4f4c733c22d0b0b290a48c8488ca8a254bb2b42ecf719536444833c4f421cad31c21c679962cc5ba4e23648c6d8b8a1a04f9762b4450f72464f4c75541ee48cc70bb27c434cf6544345daca8493346c868558be32ca793f1460be5989f12719646c46c909766785995a0be0fcb735c9d01b645d0913e2126b8858bb334655944e85188f1662244e824e4e965424569171155508702a9664e88f0d71763dc8594628a4c49f09f3342ecab0a330d250d7045c518e613a4388a1f42ea1233461889254c104d884a6633a6c84e99e2290b09b06586393617641a125149b92b19446446c33c7d21242c6522e6b842c8184fa2e19e86855885a7a958ca66aca13aaa89e90a5481526785989b0a94ac42c9f12316650c95895a324bcbb21c5ba4e2864fc10655a361562dc418a187d27d2b09f45ccd026c3349f42d2b24a216918558669061365da36988958cd1761764d8b730cc5)
(br 108
(k 9 15 0x24a939821821d50906087d25612b3049149c174358839466189282752516d4f4c135d91030cb3112112519824a81668bb2221c488598c3077b225d8619569389e88922a1122ed1735cc50c319e2122ec6183e82987d35c1f4910952ca84847986519820a78fa4389291535c1868a92a13d30449d554244545f44ea4a2fa8492259821c7b93d25630cb3314590c516e49418a2ac5ba7a12292b22668328d707d454a912b16549c2452512756418292a9e10e30c1c661a369d824e3a9822542ecc51526b8548bb3342a4334c71221371f42451b12a0ba6297609149c6b96620e61838d5911b35c51cab0b330cc145430430d55236182b289d425490cf1365194633cc30e5424a293a13c1765486b2442e83e8d70939526382e96619e6190e13a5b484a7a0b32449e82ec7190e3e883851a864ac23cb330c2cc236778a189340ca316d4f4d70a312f1d50928a6086090912b2cc549ee0c12cc5d8638c11769384e84ad632ccc32544ac5984d84f90e4ad2707ba4e4894f0ab0872cc548b709123c4fa760999569791b1954f4d731519)
(br 132
(k 9 18 0xfa6b8b296e7a8bb0c719a13a594a187786da0e4b976067a42524bb1b607d2ec46ccf3bca30cb14f2ec28c8f13aaa80ea5d90b2fa908999de24233d0d0ab0872ed1735cb50779170b414c28cb510b22c2d4bb1d43bc63867a2e7a95a01499a274308b52ec950859ca1563942b4872746d8951ee0cf051a46b8867ac613a6b9ea0db2755512a59819e728952b47198615521a45c6d9452742a8652ec25e3a8bb0978ea678392ca15a33c9d17d19e2ec3a98d2ea20e46c7184e8e317693acaa496a48821c890fa0d4568450b34c44f45d85d1c41f43905d1940db1ee0e3564bb46432c6ba1a2d46687194331c6506390650c678bb0b52de6ba7a11b4f55559436c2ed655144e846ccf16a1ae5b8988a30e209a3e92f0d721c6d9760714f4a1a16274e52a452c9782fa4e46c274114951b64e8e60e69e82cc730ba254750ab224548cd14619613a8b8659071ae8d8ef25c30c358a194636d274cc22413a99b2a2ba09f4cc4ccef5547509556c46c45c8daaa4bd3d09f5941174cc9191b554550ca1195644aa8a5d893835c8f18e2fe8da7a0b33d54f08f1524fc8b8d703aaea599454dc36a3d47527a98a1618e53c4c49e82ad3d112112439de1566d85d4ef2aa18eb2a920ef21c6da9e9385544ea4e5953f0ab17607541c93aaa146156779062925553f1472aa2aaa488923d2102acf549ca38bb0a9595190ef04ea7e31a77aaa18eb2a36718988ab0a293a4f420d6511229220c638b71463aac624e4ec91859a2e1066daaa0db49c9194f15650c9ba8e2be5145152f2ec4dc28c5591e26e464465672cc9f3dcc1)
(br 96
(br 140
(k 8 14 0x12a4f8db0db2ac2cce522a9889328c3153b165156718931768a8c51f44e84a8f718a36d170a322c16e156a39c62cc3dd2b049cb32ac9589f4cc0ea59a2e1ee6588b3d45fc718b18b1a2a594728e31f49582cd2b0ab38c729ea0db20624d650b31562ecf727a8b87191643845d3308da6636c46c818db1f51506da4e45c9591b3142daa984e86da364ac8ba5e0fa278be84f53c25cef0db514bb35c1162acc50c52cc36cad13d10e4e89f1460fa4cc9e8a78a313c4389b8b290e2ad2f12527cbb0870a93945581ad2f2a65142745f1565d82293e7b9d62a22742cd15025c9d4cc31d150d746d2f05f2567188d85f1c62acbb05989e93a1ae8a84e8752ca5d8beaf8978e313c1465d8e33bc24c4b8e323cc3)
(k 9 16 0x9584aa0e3d4aa87aa2a16a3d4668530f516a45a7a12b1ae24a938fa254216315251a431545044a4266821617662895225215b45d47292522e334b2a7a1451a41f52527a2c89e8c54c5691310819254c41f4bb2ac4549f11713e6283593a1150c6518315632aa9d88704f9ea3acab09d93e2ac459761072ac2ec8b45c18a5d8fa2d48905d82e8c6af8af9d622a13a38c6330c1d6af8910fc13d455632425fcaaa760fa24e1f4bb0bb30c454b321c1225984e9863d43dc628bb27c3d49e96a8b8b202ca66498479173dc5d8c53955909d16a09a2d48a93d08a5684f8b53145f462899a4e08a3149d16a13e7a8939071de6351509d0ba2b435a7a5584e8cd07799a22c3347d12122a6b946115334ad0479ae28cb507d2ac31c494bb03ba0e5588f0752b445c9f3ac45c2ad0b13e2b4518e30ab454f522449411e318fa31a9886289da4a7588582fa2a1d68d92625e1de41c9383a91e8a82f88f1de9988384ea36718779766183e8d715905f1f4bb1161766186188b12256892848a2a3d4454c52cc87049cc52ca85859491454494eb115256484f517d2a68393e25cac9663d44882ccf524c24c9f15327a5d8ac87527424c5d89f59412a7a8bb1b64f43495a07b93a929652663157d45c590b31150ea85821cb33dc2cce309722418e4385a9ae0be21cc32741ae30c2f9152744a9760d221618e8a9ea22a988cd2b4242b68454bb5649888a99a4f8418ad25608f3d421cb32b21a52709f28e2eceb07aa4e2ec478fa1764cc719864c427c3588f334ab125490e32162ec8b827ccd05d09f33483865a36458958bb20e4c47d0558ee1164388f3acc5019c59a562624f8bb31448595114335550859073144ea8a11b4c4439ca14907d20ccd45422c2768d89ea16629150cd45c6454513d22a24c3150b4c40ba628a79074547d35ca9))
(k 8 16 0xef0c721c22a9b93e4ad270b50830449164f93d2926285249f454cd01f48713a087314f7116939760ab20c5d89f0f71068a9d6016b526297d022e3e97527aa484993d5b44f5693145d0a48a78e26288a13d3146510a2c619aa4a2a22a1a49d35c1761ee3081968d9b625e5c457c910b333cf7314122979032368a833ce54f531055943156628f736c9b1462cc26caf9b6484c5112274244f732c5b8518f733c28c6d97611531c2565582149b36c4acb3176628479c633c8749c23c24c9b25620c638a312218a598ad13e27a28ccb0e52dc36c5185b88708329e2f89f3dcbb3ac4fc678b304589e0e50e62f9b61161f4872ec24c349450fa5b816e5d8fa448a288527425c2784990e23624c49c49ade126a39330328ce224a79766d8d482eb2a23698a7a484c535d19)))))
(br 109
(br 116
(k 9 19 0xd70b742c28c5b8ab08f16e27a55a0e2ca4f84953d3bcbb08d92323c678870bb34c6390a10a85aca176aa93110722e2ca858858758932ec4f8d227a24d310d733ce50cf12d12622cbb216a295a0bb09d90928a5d8ca609120bb19e3088da6242c4ccc125419e35c35c1ae5d8fa3290b0d7126216196678979ae32a12b295510319e20e5b89384f5072066b9092ec4250b3942ca226a7919136224cf08928a8593d4944295210e04d899956176599ae27c5148693d2dc394c70ab51d2f0bc42443a162669f86b88385949d976266559ae0d71129e98e17659a5e21c12e4cccb25a5b84a884a164949f0fc0b71dc9d869123236a2822e559ca6588d96684834a4e1961768390e08509716665a3619685845d272dc2ac1dd3b21620cbb12741cd709989725432c96a8a494a386586447d10627e9289b114428ad5951333c9d02ec184a90638c234aca26c17f25a3089359424ccf1963e90b0b719e46d3344c21c5b8394b726c26c5b92e28e42c9f08713e5d8b349c44c85a6215609d41c4785b936728839521de418638b74ac598838a913a2dc4b8ef2eceb0b330cc5)
(br 120
(k 8 13 0xbb1ea3043051508d194434950f50aaa1aa696a2b41c44f4c10951a21764f4859824482ecb719e0aa08a9769788a8ab33c6935c2dc7590b27c9d15ab4822642cb516e9e860a2a0f533c2dc4f8bb6a49d0ab13a19e4a8638cf27a5aa6222e19e4e8b71172542dc5449f13d31c3d4be99e45c4848a91324e45c9d13d594b5093246274b290b22a45cc1165591211471762ac2eccd46c638eb033d154c4758639ea19e2be568b349d0b19e53d3d1869794746c33d270bb19e81890a6619e4f446d27454d715515527a8d9153bc2de678cf2d46b8c11862b44945a976a38224b54cc2ac5aaca0ab33c25cb3176182478638912b43045a9de8aa2ea4807d22626a8e0fa71a4a0d70d722c31d49594aa8595492d45246ba4a9e84bc329232169e945113495310ac889a629d85696a2923e8929490e34c423d3d07d26c690912151513d0fa2b21f498a2a1964293a24a0fa5a945224a9)
(br 104
(k 8 12 0xf512622e4b85a93e214468a28852ca194594b524422e3b88b87e27612521a5da0e4f81ccf50f52cccf2744f42d4f51310672fa7a93a262aa892aca0bb3348b82ccf710a478c0a0e33c2d4f51de8aa9212f2ac478ef19e1461de24e67906146aa845d4725c2924ba565a8668ab12a4f85188a9ea13e6592b2dc15413e4e8653ac0ee7593b24e5a8950950aa2d4870771de21c8b84a96e6697644824cca8b52ec1dc4392628667a764947baa22d50710a16a998e30bb1824f838d3b10a5b8488b53dc67aca1de262262499ee28e2dc5999e1de5685a89509396a594910b51544ed310b5494bb4f4122499490bb3aca293120609f1468389726e17633d270c32dd3b45519)
(br 96
(br 139
(k 8 15 0x15525c394c71331266b8ad097216598929ee1ae5b84d8c71763dc2a44acb31764b82d92d2ecbb4cc629151dc40c3989341c4d83ac931761269d9ae1361266b98e166166959432767b85e97862844825c9b08b35c6398a5482d4970ee7b820cc52ac5b8ad0a79ae2acbb13c35c8a89592e59444a6621c4f51509741c9311531c1524b851c972ac2266598e2aa59827e4595224cd7314091424cb0930971dcb30b326cf70892dc5f0b30e50e51b41569e8ce0ce8a9260d2226558e5126292568950568d28a9ae44cac9452121f4228499ca28a8a95224a4f48a9665d8454a90ce0eb226558a91265d8ad22428a1f4d715624466854a262264b89b0772dc2a4b33148f0b50559ee3b8928244ad1563b8952ec12ea498a13d2a44dcaa8c52665d8558bb0a92dcf74ec4f4534c54b4ef)
(br 157
(k 8 15 0x959d61372eca7a2625693841a7e27e27e71871a5e25e4e89e8e35bc2b51531c4fc728b70bb44c8192e12f09b9768996e2445691e26e18a24cc727c0894bc9fa2a24c53c9ba7a8d93322a236979762369382a54f11957c57d1527e13e4e93340c28627e41a3616eb490d2322329398a1122a48c85498a1452a5331194551335c15528a4789b9091595454f1514bc30c9f2ec24eac8559235944f4a2886aca8c847952628495590bb1ae8c83e9521264fc5da928a824a9f94f25eaa8ad0c711eb18e538d0709524a28a564b49493142a42c29e93718a25a8d976c682acc51ac4cc4a89998a2d48905652528a156628d2c188d89998ab78449195442d4314a90972cc25cab0872b4e33bc2d44a82d53d21a0914c425c4e8a335d1b07d2628a88a91b3354913d0bb18a3951b11b0fa8a95213138c9e9071072aa39466a4aac825c5d8a3156939332624bc4ad2128a25641d23424f7)
(k 9 14 0x9689f49c27c2124391e0eeab8969568382b262a5a13e4e915112638629de08f31c3153f13e65863a0622622622655ab20fa4490909e89d18ab8871a0e236afa9211b524719651494254d062862ad2274691132a446d4913d28e84a5a2126b9aeb98ababe2d496a2621a45507084a0e558899c61ca8d92618e13d31c4d93327431ce30ab2ec2ec4489b25d034bc56443428c5a925048a36af8ee262b8a920b55244ad6528a8485590902fa1255cb5155524454728b559493059a123ad231967b8989691f54f494959452625484ac9f931524494a931c18ea49694bc262a49ee0958cab2a122ca5b85487ba9242431d270b509359423c49aae27a4c50335c5ba9a0870c723c6ba9220e21c968971ca2dd3f09718e29e6b9960cb0cb4944dc65aae43843a5a5349f14f14f4dc27d2727e81b060694ac4b418a968d222449549061a923ac44895926b2a0e40c27c8983998e65848907146126418870932cc2cc9f3dc454928909332624ac4792616a4943f0930934ac92aca12717c17d4911e6589282752527a9391540cd757d0b)))
(br 84
(k 9 15 0x1a92aa2143349ea4a27a6b9270d744c4993b10a22696b526291503155532a495a96442b21ae6588d99a0fa33aaca764b4c510a0cd314b507d18a1a4ac93d13a92915034a7a05a628850fa18aca89d2ea455691c409d31c6288a99e14333c274c718a2cc8749c0ad21456976928d25d45a83998a13b3147d22a6b83e83e98a1aeba9153ac4f48b91533549035cc521424423c2991e524ab1a4bb0718d2638cf0c50eb1ae5d8c716a44c44ce324c44c26a4618e41d030184c726c26ccf32c1ae0ce9389316526675824c6727e6384889991332c9731411624a818999ca47872a5e3bcbb04d94732c17519d3327e22c4dd4335c40c9f89344ccf09324e214658c73dd1709708722a638b316e4cc10721d272ec718cb0bb0598ce3946592267833d4511627a2ea8aa362fe2e28aa7e22e59c9fa6689861d654f4a28b1a2a16a25eb2a362ca7288da9e5d8890e524c4794545c8990715346c23d4f17117d21d3f1131164f98a2fa22c40c3146946c40ce51531652062ca34a369e81a51b22eb788da2a4fccf35d3b46407a6588325625e35c2ea7a0fa38c5250b194c750c9587d0b531c2d4cd3dc5b86383289344c7189b33c18e499ae31c7b96e498be5aa5635c20c8f0b533c1ae5a9220ab44c9f32d650b365411331c5ba162ca4b49d976059c6bacab088944c8389da324c4cf13aa280e34f4cb11224cb513aaa81f46797623c5a8d71310cf20e71867a7a22e49d3316142ccb39509)
(k 8 15 0x8306707a99e2caa203a2ca38c3932c0e4bb0f70cf45c53c6792e22e2ad070cf2166b824cb30ee9782e8b33bd3d0d707a8b2514672cc3b85990626c49ca3073166514cb0671065599e30c1ec3dc6552f10e4a9764e80fa679ea13a2ca33c4684f49d35cf528a5b86505593a4a827c554a31542541dd55274b284b8ca5d8ca88586590b35c35c558e33d449a9a2eaa3865a562765d817c6ba9a4fd5513b0ee28c658519ea1464986b8552ac1ae7a8cb27435c4eaaabe817c35ca18934bc2ed1725c32c638d74fc1769793a23613ca30972ce32c274d71492ac5189333d652d489))))))
(br 103
(br 133
(k 9 17 0x40cd729222a348349152b426c524692ec3d41ea3595a33459c478cb0ad11e7a96a0b5484669ae0592d4b28524b53d427a569ca28c28c9d244394898938bb0b535c56828c8f3941c4b34f444d452a5090b50b52a531027ccb18e16a5bac612a26cbb05a8c693d2ca51820ca31221465d88727428ce5564568b212a49c254c3026c954c4ad16a16a7a8915244bc2eca31662ac454951cab49a209b2a43e96e2a4a18c3394598274b31862dcd7016d491f428c652ec5947a8550ea35c890f52340652eca9089952598c3244644488a9059b5a9299a12222624e5d89d28c0bb44c9121c4542752526c0ab2263592225e44ca309111e20c4fa0e234c308f02fa8a922b896630c5b9ea6885185d98627459840ca33349536421a5649f29e1369894524e2921862cc5a84aa624f9ea0b2244274ab0950c327a49d591593d4518892d46389896e1861125589116e6281964893d49c4c49b2a56305a94625441c871365d83885a912364cd3c433435c568729452142425d8b310a4eaae24aa48594428ee0ee928e51252caa49520ee16527c8531435c56820cd72861334344aa265d823c3b8e51ae5d88515a5487296530c494a296615a4945489533430c548b33153b05da1249c4cc773944849529213644d0d18a1ca35cb709f4fc49c41a2e21a394a31092cc9d048d652ec26ce50e609b8971f4651433944284cd0d514989ae549960b749449ce50e529254895364e9)
(br 139
(k 9 18 0xb31191b2898ab1191b22ac91136226166364912a413a5a87a9560f52748c93d2cc1f45a8b32a486a122d21813d54904494935c7a9e21ea3455909d0fa155190bb16a2cc2c9221ae1ec6188511e1664f89708f07d1864e99631c5d9b22b49507b84487319cb50ad39424c8b18e1222b4bb031d3b1654b51328624e4249b89ba7650ccb06ba7a4dd1b0d727e8185a834a4a49c8491511b26d212a41ae8c98a2921769d9270a496a61892a063d4699e20bb49c49422d1927a6b8898659ae3e9b21b22ec46c598bb226558c70670e62324896a12a5b8515192b4d11ac35c2ac4bcf113e2b49084b8ad224b512a292628d907d13649c28a59509126136315191b28984350924e13e899960e61dc2acbb0cb22c4f8659366b9522260c71acab13e26c1ac59c7d11350cbb06b17650c4f98612a5b8248912b4869a2278a4830c911761ea479372445d85992aa489707708f3d49f1252a45b9b21c43648915a15208f292499652d42b4f542429286851d49494255692b2364f13340ab275130c74242dcd70628b712e32c6ca2635c9518612535c4a9661661a66299a0c30c309d44cc71a46684ea125682ca898cb27c0fa929ae2b44281f4d7394395092a4e9)
(br 145
(k 9 18 0x21228e18e8495a2ec488d90f549c619430b531c5497610916a5d8950e930d0d2a618a21224e548e92ed210619462ac910671212ec30ca388b55c938c727c50c848e90d128e0d2639091eab39532b40c74256718a242424a912118a748d9095242ae859cf554c32a3d45aace54cd10d115216a84a1ab1855cb292d1674ece9109244464d11ea1672dc748a9364e541c24c2a5132421227888c9a206298e5487a9664381cd191ea4a884845952669c608b30c548e919a1d2232439130ab2543a4cd4ec1cc8d8d31dc1522b4e92143144d8c30a92442ac9515a2d468a5a0b09222a4b316e6c8688599b27a9de09159c5987d1e21663c53111511921ca90ab1666c84e88c8a3a0e23ca31661465a8988b32b4c304e99613a5984496a2b4f50ef051ac2598a9335030b71590892d4d10bb50c22668a32068ac62ed132cc66855d194c449c2cc98a26334a918a4840b34944845992a8984b4909764d82cc9f28e6285d99a24e729d21ea2d4364b32621664885a99a113594a9424f7)
(k 9 18 0x525311863342ca2369d8d935c4ec6c8f54646885698e8985149342409d4348492d2323d5132423c46c9a60d21ae89a4e21a0e92ac4f94312121a619132ec27d2704f98624e5d94634c49c998339272de61cbb0998c32ec8995624e718868e534d6710916721250cbb0b530c7a92117f52458c7193e394c741c2acb988527a21a4f5331c630c2324f43350d22ab99430c738c69834d730bb1224ba364984cc8daea21492a922264244888d95a2665a884a4218a7888d9a2968998b515a12e5a97616a558999a64483c5331d43a4c515b23221a84b1a3444644f8e515a7187885aa369e82cd095453b115113344335093d422611b1f5192a44488d16334433495364ef11921a0a49666b8599221ae6c86b96a12268a361ae236464b352c4b4909491a25d943084874a865d8778d724d3b0cd091424d33dc11251d130f13d420ea488393a618b30bb1661a4910a328e0b324a23c779225588393a6c827cf1334364668b3262548ad0cd1863d4334ad48503))))
(br 133
(br 97
(k 9 16 0x1310d941c8b8ab06390928c0ea2dcc141c08e8387725c6b835cab31418a788719825a8558970e905d92e6088d9b26b8838d72dc818559c61b220e38c5989b1ae608cd04f549304b515a09716a6ba126385e9782ce4ad17226558ad07495a0d2314314e92ad071660b732c16e8985ba566384acaa92e16e4ea0e0b298ea48e92b44acaa9669f8568b31b2484848ab05d95a749ae09596e3646893a45c4b8304d72565986b95612e0873044a8d11b24e89b41c1a64986b90e2dcad4bc5f00d92ac9e996608b725c3d43c4b72d45685695a34ce91224245b87495625c6288496a364d704b8b22b40ce49852547364454ad07aa926b8693042b45aa12638a48639b245cd105d982147304ab10d3145b811d211e23449195a22a4f45b5212d50723c3444d92b1c619693818a929b217f524b48e524e608214ad3a42752135c13a3452b12b364a1860a2642415a49cc135cc709d09193a688689762ac5a8ad0d924490828c9d1b21b26889598a2b4f111504794621cd908a8cb28c938d91645656909d22a3646930474a0e0b2838591151a47aa9244c25ea492b3c46682c96129212a4ead21762744ec304cb4acaa9432923d466a1224a16a305074845248a9a2085134e90f131419a3a52b12b494b089292b1dc31d431a241cd945c9f)
(br 85
(br 79
(k 8 15 0x109266218d332c31434ccb44c364731161968184b4c1166334eb0898ee5d8908b50d22256717623c358a9304748c541c30459c890a31071ac3c4751a211e44996334334c513336444cbb49c1f4698cd0cd364394a916a08b364c535c224628629d208f4dc9590710626c5998229234cd93dc32ce30f52ce5241a4c50694c43143e8518cd32c26d312a41128983aa5620e62862a627887a86b26226c224cb34444c2247d0cb4c5090429132a4d706b127314494d7364c7)
(k 9 16 0x1274aca389132c6691b16624a1ca45d0918a1b2668848894840c2698929762ae4b9d21cab29765244b8c51ea1766c8cb51cd706692135ceb0548c115a344eb1762426b88992732d070bb13d2426b9670e51ae838548d919a4c52b0ad2ccac881a8e638658e51523a420c568749ca5b8e31a61ca4ac1d275a0e3b88392e18a16e598439090731dc7590610e488749ca7b88984495a2ca848e519a63832c59d070cb4ac989372dc1ca5b9a6069ac28990726e2c275a2e1d61a68389384ba0e6590e0892b49b8514cb2ca95907109394c717c45c1b2136548911ca658729827b8899a60ee2dceb0eb38c4f4fc16a256668a49761b2629ae1ee2426ba0e1d62264acd71a20c54ac689a640c34cb321c35c16a6b86b9ea848358d751c364d113d0c22248495a14935c959070d9314bb0d7394c70f70629ee3b85693618e8383b97615a898639660e92a4525091332dc638d918a6b835d5b05498e35d130d74dc688568d71223a49b08b91321c518d141ceb0bc0d64acb70728d6638958c51dc18a959ee2923a46c86c98a6b84ccd726c4f0d305da264ac5996e26626655c9d9d23d44acd92921b2629ae10e2dc394d3256176484d741c5f0ac96e2a46c87738d2f09b9a608d9d272a0e2cc6c89b872a0e5d8839c6083982759091b2938728e91762b5170728751224b9961ea1212365d93114942425ccb0852d4a90b716a568c50b0a4a254728f5364d709890a18a2ec4d8988989966b9521526c8951224242a4838f52625a8435472422a43ace503e9963ac831172ec39507166609ee1072246c8eb3448f))
(br 71
(k 7 13 0xa293115916a2b44c43e9823447503647544d090d72a4608c7424908f11d205f0fa6b8692a43a46098a3446ca9a09f3044241524fa26226418fa16a304f50bb106314690692b4242549ae9d84d8898833dc3042b4891b27a844cc116a3d46393742416c548419166b835c432262cc4b9d68b82eca90a931c4285d8a9304598951a22125684496a34c87)
(k 9 16 0xe90e931425645d092625a87289d8f544c1ca7aa0e60855cbb0c51e26593625645cd912b24e26c4a9a21c632c3b9522361661d25684b8f5274d312b2122a4bb12b38c484424ab8d91eaa698322e9383949098a3046694716619a569d610710660865872926748749362565985d8cb2a4688928a91a23948d9b27b8be25622632c10e958a64b85a9ca2124d83395210e0cb19c34c5990e26d2b3045489392e1969d8289c612e6990610921c608d1152728564688b2182848609123a83a8872b420d551d62b469a263d45550d127242a786ca6e8b8be164a3ab22b49dab2394959822564c4b28e55a4224d109b10e6c8759522424c4cd07299655c6c9653a433416ac598e4dc2a4eb09d09d4cc418cd16a2a4cb0754c5090fd3f0731366b87586b8ee10e4c53f0d72cc17628a56131424448ea1ca1ca5490d1a21ae598b2a56a68214ad0c10873a46c90927435ca90b325d3b0eb1ae1d69b85692d1b21b2599a620e3ac971368b87a8f712626c45c548899762b4eb12b1d65984dceb1766b8304d90e556421ca938c2f0958ce09da56608959b23344acd128c1ea519093943ac4a9760d32262385325c41c718e52a42a4d70730e9212304bb1b23449b13d2f13f1ae26e1ea4b55330424e8498e434729210d9136116449e2112364d112d02ccf71aeb09550f54c5092d21a45481dccd0fa4c46c9d2b88a28cd0a7926849310a921241c98a5a0e512a848d132c1661ae44a127a83d472a126ca9a12d1ae3648b0c12b20d274a4a1ae24a74a620f53644949899a3e8b513f18e3dc8d13a1ee60a5610632d2715a2d472a121120d21f4e90e953c84a421163ac5a9e21ea0fa4493124e3346c9a20e61f432ccd0e33ac6b9529d825d131260f541c25d1326e638459ae12e5982d8a784b56744c83a9625ceb09520c1ac4d8b30b7a564b9ee0f15a4ac859877424688729d2364d345c9f))))
(br 139
(br 91
(k 9 18 0x27c9d04fc4ea0e26c66a666583591305f0a2a26609a649c7a8cd364629151091a60d61a665a264bc479761b20bb1b28484e8d91632ed1304e9b27aa0e454c7049a662ec13a839b21a68a8c513f32cc304cce910e9d89e8e932cad9470424214849523a5331cc2324f466a66424d324c27a44c5152f2a4908b48893c484822647952659760a91a69da2a12662889a3221c23d1325e5488911a30449c46d252742a4e90c5181274464a94f44bc728754244ac74889334d908b3d4d7054abe152978126848be154599d20d711939432ca289e9ca4e95216a174c119a04e9ca2a46692674a661094cc7518f0cb27459c274d71d223d3d22426615223d3d424494f10a948466853c8f22611e83847a1a11e3e8d71231235947293726cc12ec136274ca9ca4ac0ee60874a761a5190e560421d4519a1824643a4e5166ac8ac9e26285a8a91ea585153ac3ac1d44f0bb1ca10e0ea898eb1ea3353f0bb1f4399961824d84d8a94ac1eaaa96609b06b5d4364b318a95a5e15251cb397f0cb53c2aa2a48309319653c304eb51d1307a90632cb304a9660c10da4b849cc120c25cb553c4d86c8590da1d49993a21254a560cb3ac2749b3945f0668f509d3acb31061664d86084d8933a47a8628d122425426c7a9822d5090832a51327c44c394cb1362cc394591130851824d93b1163ac2d93e15248cbb034a261b2a785da32344344f508732c8323cf705d9d644c8d8a911210612144c20c789ae15a618cd13d152225091ee5d8608f13153b05d9522d43c4848e9334424f71a231493133454464850449590c14245a8a92ec0eaac98a3447ba5a0893dc225190c1424f507d0849823d46b95633446c9313e1ae5984ccd70bb1ca3e86b8d2334a9364ef)
(k 8 15 0x12e8486923224e40c2cc9710331d2f13f5944e93e34425c51d030ba4f9828c88391e09d3ac69a1213a27c478398932126084e9e26b8849de0d62aa8990712616677ab215a214668973a5330c11660872d41d4751de49c873042b46b08713e3049d07525466a9213ab4823c778ea2b4d14544ac6b86b8559de5a8b307795627ce931411e2cd030cb24a4f8438ab0238d62ac62895095304498be1162788d91e1564f9ae41cd90608ad050d593052f1a450c25d2f060a5e6b860a42a489e89714535d190d312f35d0909703ba32839a21820b23043048aab28394325622a68840cc14648493e304a48cd12a4556906692f5244a8a49563b823cc14841e23b8b5564688558b527a23d190610ea2aa4b53d4241d4848728753043451518a4f9de13e0ba254d7364bb))
(k 7 12 0x464232364e32367190d212a6a5e2cc27d1319611e6985d89f93a2062ccd91d6394c113a27ca384f9b22329f844d3f0e54bd5903a91e849c663823cbb09f424304569d22ce3a4d90c50c727c26c63a7a74aaa51c8f0a393e439764ad9f12b1635342123a8d931c5350306ca062747190e9783149f1d223c464848959d25d9560d91d43a54d10eb7a0e12d3047a8ad1a20b1a327a8d1454146688ad24c628558ad3a4ef)))))))
(br 121
(br 108
(k 8 15 0xb707b99630c5d8958f72dd3119e0bb24c52cc314f1ea30d3d0bb1862bccd02bccd0cd254a2a023bc0ba558ad4dd7d1012561169b8344f54f44acf72dd1709e96e15ea78aaa7616e618514b88479522e29596e30c57847956668558c31822a445c9e96e6b8778779467799a54a9e1cc549a2394b70d730c4985b8a319a678499ee15257a628d845c4a95625657445ca91160af45cc319e26277a8e0cb45c2b4ef12b30432c679524989f8548ad33c24cef0ab1747b9a226218222e4ea560c122d5d0938a228a3e8c11454c42c9a21ae594af88d93133c1f48f0bca3625c439de2563bd7508310aaa86695e5496e8984c49b05b97910ea79de4fc14b22cb71463dc3bcaf17613a3bc9f99e89903143078a8657a2e9188b8ab14613e45caf16e057956668cf0cf1f41ac988871de28c4fccd2dc3bc65a2e1de45c899765483085ba2e5683b87793e1ae8189530515)
(br 84
(k 9 15 0xdb17e2627b95e0bf454d70b745c32c8b91310e4ed450b715e1ca268891270e34bc8b819671a265f8579de2266b844d171de434af17eab9652dd151f41c62623bc3bce31f51512645ccd04ecb71ae858939c64585d8cf0f708aa1a34843515071a2a938fa5785f89299e0d64345f85f9255e42c8d206936c1a4b724e2a68b88b2bc1c63dccb0893045e4308892dc2dc659250e32bcbf1f5130bf0c097e0d265a4a5d4ca87d0578fa8a9d61a92f2554950779c62f25551345416b2fce315e33c2dc89494cd4842260ae6d89d1252ec495172bc1c64bcaf30422c92859a2e15e6596e0b2a4a5245987d1828a89335c07d36c908950772ccaf0b335c10e2996e13a594a289522ccf3c44c40b71f44586133445cbb17e19eb793f24e45caf13107735c9389f8930672bd1355c35c9393140c0fa6789b8db2ec5849199a06933d694ed9525432822ccb1130b722e6b89191332c7d0899c64883e91b22e49cbb0b72361131f48d95e45c9b99a2062bc5b8692fc2b41ac912156512b06593b44ccf11b04296e89a4e19644c6da2e16e11698859889a7e9392f0771668d9ae22e4ac8d95711740cbf51411e6b86b94f3dc9789183996e678919492fc15e4bccd1c62ec2066b8cd1222bcbf24e998598668e32bc58c7b2bc2bc5b0e348ca49030772065999e1b65d8918d7149226938f732c7d0af16e53c32d2714f15e3dcb18b994946ccd45d1540446c246c689a28a594594a288b9b6398598679763dc77832d252fc910679964ec7d44c42c808bb12627c32c499ee758202a28b321c0ee214bb1664884f9d6938598ef1ee2065f99a2021664342153106717e1cc678771f5130cb13b1968088b9263dccd2dcd1)
(k 9 19 0x45c458951862ac2dc4d8cb0932fc4c4bb1314f47185f8cd09a4f42ec09a6d8fa7b8669c60bf1f47504b8fa7b8bb1de38d1527a21ab288590d2ca728558af1d46907d136115434d719a49a9221a45cb29450e4c111506694936c2fd0318433425c6145c868cc90d2745248b835d490e3335150aba2ea286d0cd254c10b724e45d2111505150d2ac22a076154a4aaa59413c6543422638c551131952136c28c63086893a928a9de608fa08190d494a299e10d494b71ae2928b89510d19a3086b9170c256838c8ba423e81f5150af22a2545147d434c13c4891170a29e280a7205faba8081b50145c7a92522a06d86b95a8a84f88b42c92835cc145c4550d1a422a4f99a0d72b4f15249102447b9764f8244bb2ac5b8e504f922698489012065181765f8b744c4cc5da2e2ca554929ee6686783d43d43e92e1ea4799a4346096e20624c7a94603b97e33cbb2743c40ba48cbb16e668a313a434434c127c1f4304ef0eb4342ec6096e23cab2242ec21cf50f126e2265f8c31012cc518a2a1a9c8b715a2c85149288b92b24a6686692523c0e33349f50c5145914543427c4e84b96e28c1acab3d4895a4d1)))
(br 109
(br 139
(br 104
(k 7 15 0x10d033206478b705d21a1f48088f2ac1ea32cb7334891222cc23c40423c42872478aa5d9130b33ac438599864eab24e45b8b22b413aac8ac9e24dc2ec479d613a266398eb5142ad27073101194910809963e82dd01334a912715213a7a8c310133549)
(k 9 20 0xcb244618bb1662dc3d48f0c30892ec3d8b310d2dd0902bcf51ca848e248433c23c928929591c4bb1662dcf10f112206b24431cf152428a78a72484ad05510a06e39432c429091a45986101dc8b196404690868e2309562aa0dc3948b1251848096e4e8929121011a4953a41a45242541f5012bc908809e2448809562445999a3bc8394325612b5945d92612aaa84aa922bd09057857aaa5d5092ca9e8839492144ec579ca15e1764e8cf2163dc56a4a1762763e88345413749466a4217eb28849129c85f92211e12a2fd950bf19e32d450652062064a8fa55417629e658fa5785951324439427481832c734cc6915e12a4589d96508b2451b0670af206478579332dc4cccb1f44ec19d0310624c598cb514d70cf0d221c4b8d70bb24c33caf0e512b514b717e8488a84786b88f594af0818ca659550af2542dd451452cccd4041032025f9ae1125785796603d95e2088920213b594928fa6589307d1161ae2ccaf24e24a89889ab20652bd0933c3025653d10951cc73a416624a2668096e6b92b15a2244544546525653c5688a91222a20c1a5255941ae80a8a5d88a8cf112639e25481544a8e54cc11e2fc691475648489110b0694354527413323c4883297e4e834a4a0bf2750b1cab281a435c9319aa484f4932a5151550549ae4ac2066ba163e9121522ac598598a920c5785792231a729ee22a1374546b855a4a3488a99a24a2768a9030b0a4a2c28a8d2514a90d71524e84ead21491a45491318615d22a20c691526b9432aa2cd3d044c8f2a45988a93d11559458d25524554928e2ac85581a5252bc434555491545489d9031152bc6522427611e57907594224a484792aaa89d889515092ecc1))
(br 133
(k 9 15 0x304d704792f35c4f9521822a4659ee2120ca5498e3d4182b88890912e235c9299621579292549590c71521caa48f542432c394929827486886b95235c6b1764f8a30a91d25684f9ee1ee59835cad1dc24a549090478c24498ea48d11492a4304e90ee1ae4998109132c848f52fd5f14425e186479ae1012a4524c115a15259c5252f0a935d711713a460cd12fc2a4608b89962ecf7183171242424a91e2638638bb09728c1529791e0d74bc47966a682cc498be31c152424c70c341c30ca31664782f8c73dc28c5989e042952a486192740c424bb1262064e8cb1ea2ccbf57c6303d4b716624a6ba9e15a638848d10cb304f72be6b88da6e24a758f50a9454849131370c341d230ad15741d2123c20e608e909298e549091212127b8494a91223a48a937112424d727c1a22a4b720632c6186598e1ea5988095a9f8808819d209d494908819494044ad092a424e0ca34a06608819a220626e688ee2261d2939963d4bf21c0f5224d122635c3d468a62484808ad056a4e3443e89120228a44d3111b2626b952165524166489ea8482366b8e52745984295a748598a9334cf)
(br 145
(k 9 19 0x26ce933c8a8e31ee1d2808af2f2202ac8bb27225419e15640c5b8cb18e4e83992a748af176348369010c20c278884a4215e568329253a41647492a4482bc30c67966038c673d457a125f88a99613632c69274789392441a428c4249095e25489122668929151150bf0ab2bcbb1f44a84387295e10e4481f4891ca4c4ab08a9765544a9211ca9dab2055aca4ace304fa764e8a297610e13a38d3b15eaa88692a848999d26082cc41c8f2ec0bf28a4397620e7b84fa722b45909d38c244103274f515a2c99e17e17e13a3b8f509d0f540c8f08f28cbb14524a3d4ab16e2543dccd224d10bb2ca454808910eb3dc678718cf10922a4fcc709f49c4f48088541c20cf705d9ee2b44dc958e313744cb710110933d0710931c6911b3bd3b019c45a2646c7d10133444d0732c404454a184ed154dc958ef1f44048b1154944053108a92546c7788b3c41de50d1507d5552104fce34944bc9b93f07d51c778ad1128a89ba021c64589d09b8fa67a26047a02b28b30bf5544483392a8495e08f2ec116494bb2fc31d150ab15e32c6688740459c32d3111e6790740ca9)
(br 151
(br 103
(k 7 15 0x164868848849ca749250bb18498874a422126685251b24a15e4e9e20611664e913202488a4844c693a49095a20259471913594849371654f498a362ca9385cc81a262ce4dd3b24ea283e844c690e32bc49841d6340d0145446c819ca21490890a4a5482ec42a260655947a92226cd1)
(k 9 16 0x109113212548f722a1792a5210a9304808a49a22664349293d3a43dc9e8a49ae3dc5f077334a89262924cc7b90a1733dc3dca491546caf10d059a8a2748693744c2025b9152a28d8809091a27baae09d266789090d1404f509f0bf24c1d64789f2ec2ecaf0a297e998c740d5f05f8af101334598578c717e5d9521525683e8693c42b43dca92442bc31ce307d1a44989d09d4247b9822aa2e62fc9309311b4cc46cbb2bc45486857a3644c35cf75943c4359010c724c59d3340c244449eaaf82cc2ecbf16457cf71072a4d118c1092bc42a365d8c72a4908710bb0af2a4638f52242a4f114909320240ca91222267892133431ce902ed092bc49884a8a2924a871a06292729820cd3dc5496529241c8185490a2dc7a9a2a685cc3087d2ec5246b8449492b4619e21392b4910ad4841492bd011222cc9099a0b2976448cd16e2cd0908095a2cc639d215e10135cb71131e21dea290717346c15e8990723649537115484bb11b28a8481ac6b8bb1ee928485152ca3e90931ca90aa91242421a7baca15292828c548fa244899c65449e82ec1525db122262cc83ab2262b88911f5151251134cc1a4e30d7274a891530cc102ed0727c27ca30b723c4049713d3bc46c8390d16e7b9a29d82ca4f49d09d404e907aa124847886b8bb14c484ad1d21ae4a91210915a5f9220d2244cd0668da2625786908492a206a29210614542fd251663982264ad014ec448f70bb38c2fc1cc3388991e5d8339c657841cbb17e31d031f42cc23d25214a90a90e5176057a2a5d8e52a44982bca93dc595491f4748318650922922a84b2241667b93327a849822ca2a4ca8405072624348da8a112928f5344ab))
(k 9 17 0x4e86585793a1ae808b711521a40431c951843e9120d719e8a91321a1ae41c56a024e49105b88a95a448cf48431c19e3dc9389f224bb1662bd090928578b346ccf11327e49c77a6620e2b501101254e9139109035caf46d01080a3612a8492522a1ea27a84a425d912067a269c9492364899a0d7454678ef0bb05333c33c8b06ba2a3ea362269988aa4e4ac2261de9e89e99e49c4f5031ee92832cf72262b51548448492835ccf4f49386ba06749070d71134dc8186b93f35c7b844cab33c5b9961ae0fa6595e0fa5989ba9e1f48194510a6b89108b2925797626e3dc5248a95e66a361ae46d332568081de9e857a4e5d88d98e4043dc678cd16531c598ca2264cd4511b395092a433c40c93ab221a46cf71de1128389092724a9c84950710722422513236b4883a9211333c7b92720240c3dc244cf16e8d9526889f854a6e49c13723cbb41c1491f51b07d41c495132241432922a4aca4a2124a854847a12aa861a2a5d8839269e88d8a315611e15a63a7e27e5b8af25622a0fa63a6e26e15e8190749c2bc50d3d1092545243453d5542ac548af15a449de7182a5070ee2244dc6b91e26e41c35d1524e5d8839c64e82548a8d7225510a924e46c1129e82dd1b4248692124e7788aa7e998aa93111541c3444c4839525252512543424eaa84492a4cc9894542422a5d8e548453c688334286b195e5d89287d35c72a922451b3dcc1)))))
(br 103
(br 145
(k 9 18 0x16472884922565670e25e4478b305918e206728728592453110922486824e818b328c6c9e21e290850c4c5131ea2bc4885922e6c82cc910d9515091012249095a2120d24c4e516544c1ca4295a0c71a49505909b254d90e5494e904289f2ca7483a4ab10128c578bb13e6c82ec9b04198e5b89f15e4489133410321d0115a103245652ea20207d49c9107d21d1510a10e1f4598e9394929450911ca21531021d4f1164ecac93138c6584a90141c2068aa423347b95e2422764fd0107d2768a8cb08a8ad365751011014348baca214a2865a4a89842c770932022ec568e5194514515074ec10e7295e849521461462fc23c28cbf20624a4c42fa2a9ea226619764e8b7040c89ac63949d2cc1e27aa722b45909128a10a2764394544c196809131f43dcb28e6122395312a41312446190739489848aca5141034c4913d42b44e8b209128c28cbf16e3e8a28b2a2621ca93642269280b250cbb2c64e8b73d4a290d0fa0fa254a9224d1)
(br 133
(k 7 15 0x3446c9091ea13754490a4a22ac687a892976224848d91252a42a4cd0bb0f1454915fc274424bf0a1aba5d82a5313642ac548d9344244908f11d2364c30ab17666ac60f5122688d91527283d4d128a808638849121b2548e521a1091b28b9652a4458e512a93854854a8a2551b0b33342ca548f521a44a0213b4044298113f365310ad212908549e20d22b43943b83baca548729b2152659d20875642547d0d94c47a89b344b7)
(br 151
(k 9 18 0x17615e424a91e21ca749010598fa38c9110922e40c598e32422a4cd0d930c13a618ab1662a441c8990e1372fc599221467a9a22625242b48da120d92b486a023c4424890bf0f524a4493a1b2394929d205930c44c911ea6888d9430d944c2ac524bb40c928668af38ca90bf1092bc2368495a11b2266c97648428c619e22362bc4d89d3a42bc8d9130a340c484e32a444c8194b23638c3649b1ea6884ea388b8c31a62867788ba4222e3bd091c614f3d445d012921c69e93140c1768b874a4222e548d141c454345171c68685494913120271884a7a16625c69a9e56c38c2a4b340c38cbf0bf1662625245999a276569de8d8c23448d8c70e21a44485993a33427468922206988669524344fc5150323638c3450d404276a28d92ca4347aa12266152b291b3a51324c2749da7e45c5ccbb1462cc7b9070931ca84889a6613f44ce32a4424f507aa1238d2106b95246c2a4e33c42764dd071331171cc4d8a346c698308591315740c27787d22e5489d44cd913312512a899d215222638c8726226c28cf5344b7)
(k 8 14 0xf70af196748bf274274d90d91d26687a8449d24842445791b3646895a15e0ce2146588f2ac4b85591614544d032a444c4f5250bb2bc2bce527a44ca92862cc929223d43d4748d925458c58cf716344c32cbf31a24a434e51d24e8478e91662a4cd06c97640c698cb15e1a23a44495622624a748bf0912125d93a091424809390c33a4449251a25682ed131131ec32d4323628a2ec66a0615e35c5d91b20655952a387244c56a66266748f10b34041132b53336444c7887b8e94249d0f11d21ea4ea422422a48d9a20f54248085da426688d8bb195404ac9211431d2a38d74f45843c5431d24048694f4e4931250d33944a88999a2120da484cd0cd0da7489d224176449e20bb35c578f51d21ca4e8ae99a6c89984ccab0d9202484848e68d86b96626607d3a4d732c28a999210d74dc484952ea15692a265484347313649c598f5344b7))))
(br 133
(br 97
(k 8 18 0x2cc5f84f9073642aa20e5f9270a341c6384197640cd1564590871a42fd0911311e21c358a488192322e22c59155344bf01d4bf27c41c8b18e5b9b2051a0eac89f0d22dc45cd93c49d12a2b2093a624f89716e31cd92126688495a15a3945585692a17e388d93a445c31d0707296e45c2ac6c98e21a4e87495a16e59a7e18e24c838b71313648f08f16e6b87486916531c524848e94ec1ae988953644ad034bc17450c4189b06b32c32d491ae2b4691310d74ad090730d71ace90d722e41c9386b943454d927cc1)
(br 91
(k 8 19 0x849ae22ca915a25e4049d17638c6885498e12f44c31c608d742444d210cd4042566093d2261d686854a02b286089b226334f1086aca2ca35d170cd5543ace53a444c44d653449305684e9ae7483a4d34241d2404893341a4f120222c5d91b2621669b9ae4fc8488498e20e7b89b9c65486b8728418e316c449521664c4a2a122ba4c49e872aca494e90c71172424790d09709e4347d1ca24a7483e9163498211211b38ca93453b00f71cd1334475952116345010eb3c46690a20224a22626c6b9312744a9d22b468817c2ac674fc3494f13e2fc4043dc830972fc4f99a17627cd72a4cb0309090611b4808d1224254693d40c713e334568d2188638c212b1121128b99a08a608c757412b4249d0f545c424c71640d719c458f74ac5153f0c74541d26581cd1b0ce22cd71ee8b9520f52aa288c10b219a549a21ea15a849270fa35c21ca9394d9)
(k 9 22 0x225211d64f8e513a3342fc1a48198232c1ac7199a19c7295224431c489073c45849e8e317e39438d491ea8485250936426e4949893e24a5d8d91ca688244d14040d6226839310fc13f31ccb20638c32d0717c344196639521968387aa1218e6c8e90c735c9f1170bb35c8f0891520c2668549d2344488772121d2428a48e912b4c44a8899521ae8a8d1364344f52fc35d1320e2026b931212548ad0cb364818e31d61ae698659a205f45ccd0479967b8898cd1d64246c9821a240c4bc770be10e1f41d4cd27e658d731c31c7b82f848a4e21ccb04546732d1305d9b231cd70530c2428eb0d13d4bf0e5470978671ca2ecf706727e6385d91718e278608c712f25c5f0a91b2424448c735c0a6344cb21238c304e90eb434988b31ae4f86b8f720e38c598eb2123448f1210e24c4848e91061525d8910a9364728a288ba2a4845d8e530409f1ac729523d46c9313443450156424e0ce898d70bf3dc848848d938c2445f931344818bb02fa2635c8498e1762fceb2a40cb2a5012622ec488f12120ca2a4d90da4842a4d1334194a48d91132628a8e53054717412b26c599131c697827cf755c19659c40c7731c71a8e18e0ee40c5d8eb1c697a6e19618e97a4e2ae4dc898be1573dc44d0d1c64049b92b4fc196334759521012a444a0610d594e913118e6c9090a2a627b8599ea5f8608cb0893448f0cb1ea3a493a0e9184c4c720e16625c668e31a241c15c4b8668ee17841c2f0d7166548839a263a5e069a5625c599134bc7189e2620cb25c9e92b45c9786ba0e2f834d071c622e6b8d116632c8f0c10d21172548186b98e6c8890d73a431cd12fc93)))
(br 139
(k 9 19 0x424c11393446c9152021433c40489568089512e1c93d166688244d136406940ca188a8691f4bb1d215e6c8b330417620e808b230426c5f9011a48488093d3649d5641092746c95e344608848d92422548a8cd10313a808d12ac1acad0579031ae0ba27c86a9221a595093049c84e4ad182334f110304793a4e4593442bcd92ed4709f202334274689e212211e13e5d9a2455390713041f441d433643ad091013a477a4612213e0b29c9a2424748348b33040d659881a264e83b9b20d91092449f1d213e6697e18220e3e8b30e23644a8ef17e1de668912bc16446c47a120ef244690c1202214309d256926242121274309ee24c24c999ca127394b2a020c24a88095a0b21e24a87313a1b43d48486d1842752104f93a254e90d313a80890895069a4a7886b9d215e1cd01334890d31de23c748f50d33943946993a27a13d1ea2c8458c2b8884aba0c2729ae13e394f706b8890c47799a6c8224224ef2ec7b834c89044a727b99a19a1f44b9b2164d104dc9e8adae6558848579760cd2acd94cc1b2558af4ac15695855a5e4985da762cc1266c89993b40439880a8a12a5d9966b85798e15e2124989f9964ed330932bca38939162029e841885126202a29b213a4244244dd652bc929766b89e98e89832c1cc411b21a43647d44c31c658890691764785d8fa57812512ce94ac1664a915404cd0c7424f70d71561566c8558f70d21b24f4d70951b25784aa125d8b33bc3942bc2cc6b909274494893a435c6686ba124989ea422125d84e9e20d6485153aca90759762243a49d0a904ea663dcb2a124f43a46922a05544c6b8eb224930bb1ae15b2ed8d1335940d25da7a11e3a49d0d345423c958449de7ba761762c25947d0551150bb4847d19a448758e50e535c3a90d08924c224f71a44cc7ba121133dc9e9d25783a84527a454d9304b7)
(k 7 13 0x2767882fc4393a20e4f93b34424256848a0e5d88992611e31c808b2689154e46088a8909762aa718e519a1824e84ea022029c8d209396e2bc4f8bf38c12a7183a98e8385f9d6848518bf24e17e7187193e09d44c7289f2dc09517e4f9a28380b2639c63944a9072bcd90c10e538c68868a72778838d915a404e9)))))))))
(br 82
(br 166
(br 121
(br 120
(k 9 14 0xd90b90d92cccf0b311933c9798a49c4cc464c51666b8af09f0c524e36caf1a618a6b86b97225e2cc81851ab21122ecdb1591024bc8590e67a9e1031666785d933434908b718443c50c36d0d0e34bc2cd271194e428659a424dccf19a08511923681857a864dccf35cb5096a7e1dc4788691913f2069192133c5792b057d1940c18aae93f46c4fd1335c4644c4629461c66d8a98bb44d0f096a16232b28e349c6691325636d4717649c5950f09395e7190b12311949c1126da3642c36d0d19a67a9e4586290304ba262cd0f089a1e4ac9f10d1c62cccf1132dc46c4ad1925e2722144650343455c9fa266b890840a2638ca18a149cc30b09520a95845c96511286971061a16b48ae90d06149f315132569c8ac9392566c822430c69434b8886ab236454a0216d13f5cc96a264cc859612b6908594c525a116404599260c535c69ade15ead8899211b614b314d71a6a38b295b26e13e599761ae04552c2dca90d75c46b12f21c4bc8112f5d4d946517)
(br 128
(k 9 17 0x659ce2ec5f1ae2dc3dc32c959572dc44c869ae4f87b8e70f746caf0af2a64ac54cab27e2a69089fa6e2b218a4fa1a1ae65a3e0e646c9b848ca94342bce333c12a8189d865a565489ca7e1892a4ac9b61ae1762dccf2b2868434bb13f21a678e710d35c39caf0cd33c5d8d236ca989f256232b898a22640ccb0a91592268682a51b226434db0cd4acb722d4f0f716e36439c8f9961ce5d81ae484a92dc276908db10d3dccb1a93142bc5b8c54e440c5493f3647d0d9565331130690b89ae272349524645096e1372ecd909b5642ecb31810348ab2a5391425644acd906b8d211e6c8ab95e8c98a12b52ca295916f14f2a44ad0d4e448d3f0f54cc36422a7a08f44c284ab484cb16903989515e2ac690ab28a4dc1948b0e654a7208a255590479b2b8823d391955a4aca4266a2e08b4ac4ac858a9a3e46c95047d2b5c49f14523228a9591b40c4bc46d3d2b25149989e89ea7209f11e399b246c9545c15e9c8718775650d0668af1a44e4bb484c3)
(br 108
(k 9 18 0x10b4c45c47285ba568d898a0620426e40ca32164ac938b70b71cc3bce30512e487a6228425ec8902095a325992321e4fd6157440d590ef11b4c495a5a07b97146450aba9c8978a340d752566351b11b5c440d5921e9888da5a1462f25d4b8a5e3dd190a2ae22e47195964428c7bb022322629593f5842044a942a78fa26e25a8f8a9a624ac1de989370f74ac96a361de1ae3bc7b9611a4296778f727c5989b898a3ea987787ba3e95a32262204aca160ab47c4c50f08194621e48d4b0ef4ac51454d313dd190aca3e85aba21e25619e4ac5d89ea06488b89ee8c8a13021ee2a627471ae213d5c45c4f746c4f50f10342c46cba89ea062a67b90b1a440ca999a9888c92d23643d6103952d43c8589ea46aca9e45827a8195925a4e51f05cab24e4b084bce32fa5853125a878408b892b0af4f4b311f1664a89592723e2963ea0613e2cc4a893a06aea3212a40c38d5716e1194ac9eaca8d98627a2e424e9e94f26eb082ec6192a0425483dd5b28e5bc8106290235c9e840a9eb8a324e418654c978979915f44bd6f17d17f5bda915b51420461b328c9370b8b329e854c8f12b5145c4ab26e9c8645391ead084ad456040f732c6b8af09f2cd1917623261861a7ab092223e2a69e93728517)
(k 9 16 0x54c4583484494745cbb2bab487d16a4cc24c2acbb0894353908b3128586589d19a1ee42c8f89586596e45c9d0cb1f56b11f18b2b64aca190d5ac890a199e32d5d07d08f8fa4c486b520cb1f5390679762dc614cc16e35c4b4cf03196e428a191f21c892d4a908d834a725d87930c176b883dccb16e34216ab888133c611210af5848907ba624e81a53114f584c50f71121ee4e8e306d8c2224bb14723e2041cea986b902b887bac21021a41a465244c50910615c44ec315772a69884489d48454c8102d9024844e93e67862830ac2b291623e1611845d8893dc47c9d1612ca12234887ae22bcc50cb13a9088f96516e6ba2e8c8684c50898a20d250a7a2a2308309991132a6548408692562a630aba11b3148f91329e8d8a321e34cef0c54ac7d0ef4cc21e5d8a3256274c31130c343ce514f07718a4586ba5625699839d2b30c3dc1853326d0d4c443444c3e90d11310f3948f90d30d3122eac85b8cf04299e0c2ae91609e90a27a8f84491e6796a23e1027b8fa1020850e4408a12d44985a93a16a4f4692ba6b88f862d1f34c5da2e27a1ce22e9e8ef13e5d8778d75441a43949711e27c9d09b0ee50ccf073936ac98690813e95aa23bc0f55448b2caae8574429169886995d4844844084ec711a42b2a890a59433cf51210cf3d5612d41844844090d13e5d85652127427c4e9c621a204c530c5744f53116564477a9e0c2274b28d7097a42698909ee31517464b9))))
(br 115
(br 128
(br 139
(k 8 17 0x12e5cc13ab796613a25655afa2768685c5335141b25985493b48c2a50333c21e659ae1211ad850d6395392e22422451906912f2ac86ad212221a35ab212108935c9d0955143f06513a5bca99520d2484848978d65089706b95626e848ac884a5ea29b25d824435d370d72b2868ab12e26e6c97623caf09ba1613921a4d8b48a9a8a35a56212514cb0a909b2ec2a4cb50c12b2a4f51b2264ac90b21259826d731b2918a2a06638c08558a90d90b2a289da1a15226e5d8af35c40d4f09d95eaca721032642a4910d25644a8c89b28c813a8ca7635c999455c42ac276b895231c8c9591429098a0795642c68cae22c612a9e9b213625eb8a122e24ad450d90d9274849ca23e9c8ac85d8ee26c122348994ad0d0af272748748c7484c3)
(br 97
(k 8 12 0x12d23e4ac1d28fa1a4cc4345089598e2743ca4227a36c1b687a562568f89ea0639426447d390bb3a41dd0926240d0d0a10a1434b7a429d83650f0bb4ac23eb88465714acc709925438c590f221250a1e6d8122b18af43c4e83ba12868b98868c38ee1324aa5641d0307a89d43c3b92b08f434e50af18e4e4748509561422bc84a1a275214bc0e66d874a564b51f16f2cc4d98e0ee26d030a30af23d813654b17627ab798e16626d0325426c27a4c83ba3e638913942cc9e8db1ca4e84a88c9b6109254c738c212274991091a4a58912f21ca545590bb3a50d0c7116146748af48523)
(k 9 19 0x4fceb20625e9690b20e0b742c59a3e2861dc1dcc523e3d5230b9a5621e8c93710f40c4650721a09f4ac87a1620e19e85a421ea4c421a20cbb19628d3b1d68f85d83498a176a984c50d2a6678658e91b24e8e30a11b263a4626e28e9690f13f2168f859871a763ad2311f21643c9698e18a47c878af4ac995ac28e449b628c7592b0ee26c15e879c6638819b21b66b83d4a912331c4b4639b2274a297611e38ca28a298e242b89961520a92326388caa6515710a9484c50831360919d68c89ca1a1b68791f31c518a985196e6b8718c733c99047d3b25648c3989d28a5d85791f15348ccf1c613938c5d98e2764348c8a9a3e36c4c50b063a7e4b486a461429098a1c631ccb22d4f0bc9522f26c881838d2336c95a625649c84e462ade54c2bc2bcc5176749594840d25e4c511213f1b64ac1a5212a4cb032ca91a5390ab12f2ec518b7364610c513927a879232653309189191f23c9b945099434b315638c12341c48d2f14550cdb09b1c68681c6879b6484868548913a450966142224e52ec246c28bb1ca4fcd9091a0e4649093723e434b701dc1cc8947c4d896a8624259d3127a4dd0b11f4bc50cdb02bd0f4b49b9c6075854936ab89094250d75316166578ab9b60d215e36d5922426eab8b395b4e48693205f26c4645da6e26e4494f23e2ea27eca8cf38c26ca360c03d0ce4d8718e62bc4f84c9461c6499522245d8ca30a2644d89886dade0fa36d890d22e2272b3989264a91672547284ca1a13622459a423da466388c88f9194fc30a638db48c0479b663891a7e2328791f2a57113113b18eb789d1562668f907484274284c715672848c3ba760ee9889b0ab4850d16f1211521a4ad98e38c47d4513f2ad0b32d09)))
(br 144
(br 116
(k 7 16 0x41d432564e82ec7d07d2749991f1ee5a8c31c44344e9031e5710a26241e42ec8b90916a2e42c93a1c81c5533120c40e25aae21e53d021a6b9090bb33c6685599610b024489e842cb5224a105d93a11632d090b915e8b93309d09d93a5d8fa09d1165d8869965a84ec9197642c65866a069e85c88b11e1765598634827c711162ec0e28b85789e97112e8b8a9916108c3604c5)
(k 9 18 0x2ed1f2ac9785d92f15623e639b514431c18ea18cf6850d0c28a18bb2d5a10e40d66582d53d1768f865ae6332b384e8c753c2ed070639762bd4321a3485a84f4b51072564f50b22448d090bb47c434c305da9e2d48487b095a36658ab11e49865824d091862d49c863863a1254c19684a365da7a0c32dc57842c49a7a6383091e3a81ccb711b15607e6397619a57912348c513d18a2ec40c36a8fa2e4cd395c4a110d10d47d590cd1960cb1a43087d2ec2ec9f46413c2c68f9072324f472a2e2765a8394852323084f4c74242143dc2567b90a2748497612e418274c33940e52ec851d625cd702797612630cd7166176638f613d35c778c728c0fa4489593a4f8420a32d48b8c311f21a4c52f0b6a5e8383bc839765591956423e4b83b97608f8f65d8931366386191e2dc5588b93e22e2d42143949d30c45c931126b88f85d9de12e30c5a89d1c41ac8f0c2678d25c88686384591646d472ec678459eeae88690b19e3dca196a1461cc684ac96a1272ec8b47c25a47cbb16a42c2325d8833dc19e86916a788391f2328b8959394cc47c8c9a921a8483dd4f21635299947065ad61ae206639330d72e47d6144cd9503d88b0fa8c99545c0d28f9194249d17502e28493ab7b0a4c58d05d8d72564e5530cf46cca826c6906935c4ac6b86b8d21ae2ec6511ec48d09722069c96a175684b48a99734e42d57145c1ae8b85da369986584ed732be5da129e8449592a65c44b54f0212e2ae933096b424644b57145c2898a0ee424388f71961094c48693d1de0f6254b8a3ec08778cf25e17c5b8872742869d9312e28d853d3b0c54c52d0950c71f45c8d218e1c41dc4588699646cbb13d2d41cc3b8b32dc2ed334ac1764ac62ae20e42ec658c54b459184a9))
(br 152
(k 9 18 0x1a46055309e8d220c728bb07d27d790c71c4c4832d3d08b2ec510e50879c66d83e88f15d19c86b421c886953624c719a2be0e4cf10d03d31c6918446c0ea1846db125d9330c742c32c18459c7a92a5d90b21a3486d9c633239446ca98d29e94224646c5d8cf0a224619c7284cd231b65d84bcbb46c7b84ecc71b6878c2b885751f0ef46c46c1848d8852ece52561de2a28492b48c424ac85d87ba5625663b320b51c64cd3d19e54835c930a330ce543c35c14643c4f9526389ea568584d8678f75e48595129e1ee95a1a0c208f2a47d314b909d862a9e574848510515e4a90bc95f1b64acba85e4db2eab893d069034a764598a548c218a61a3203dc719666d8b51514342cc43ce330c72851855877394cf424629222a610314543d7115d1031f4464af1a415e87a6662854d031720b92a50b2d44ac87903232a88a2840c778d28c98627a849d22362cc54d0b0bb40c3bc1de21e63a461c685aba1663145d8e323681816e28442c5131c5caba38c5791b4ac464246818d23dc9391f0c70a31d281ae20e31a50b10356418e7ba1ea78fa2761de0e6818e31710d263a461c6878718ef1714ed1b05596b11f5152b10f38caca1626e18e55d2307340c2cd0f11e17640ce353c8b12712312f47d2b0b7a4621e9792723e6382552b46c25e48d1b10f26c48c7739423c67826d2b4bd0330c1c64bc5193d31c46c54cb398e4a87790f07346c4ec9f0879362ed235c41c66389190b27d5d04bc8fae25d83c8a31764f8b892243cb312303b9764ed4f2360bb1a53d07b26ce5424d9)
(br 168
(k 8 16 0x2061867792b12a36c598b709d19e6b89795d314574cd264186b289b89ba764586d9032569e84c84ed534f50f0db42c6144ec4c8c34644aa3e12b22c1ae9596a116918679868685e50d0b31864cc99514e9051d792645c4c31769682e44f4c311636d0f08b4644cc9ba061b530a5751912341c8791f1664c8e50e91728681865d9d250a722461332769e89e99a4c9451910e52652d15d0915c4d0a320514f44ac4f503232b8881881a32ae89690328a4649509ea1e729866c86156530a3dca5a1a21a2dd53061a1a72a760b74ed3f16f2a69e86145950d11f2864f8950cd4fc598db4ed1909fae69985ccdb23e176779372661b69e93f46c27a598e526685836c8c9664fc2ec8d9de1b22847a9ca9783a57109f2e22ca6da321b61b68c8a289ca329fb0a2322cc9514526e7286585197636c50ce306155927e389671594dccf0e52550d48d09)
(k 9 20 0x6389d19e2a47a8eb15e2cc6b8cd0af19a2cd4f26430d7909d14f2a4274bb1f423e638c319a2762a46690333c274bb0994f5171b52ca0c747d8511953c464ef0728bb47c1b68c86591f18438c8faf2b288f92f0b31e49d09d3bca90cd0308b34641846d976334a950c18431d653d41d430d654350918a0f70f228a615092749c93d5644f429e9eaa627247cab0678bb4f5190658bb4649193a13a8488182ec9d42545048ccf274958cb16a30d0d3a427649ccb18628a38c729713642a4c889590322e20e246718a2a3ec89b20ee38c958959d23d57121a9c84e8e306105998a33c991b25499904c98a3645d8e35742642ec4c9521762c95922c0b20ce6caba36cc312d1b24a82749918a8684347198a18a4c8cb0e32361662a49929e67822cc5574314658c225a5d81849d0c50c52cc668bb54c2a44a9564351706291f54c45c819b225a7191b13a18a86986b886189698a18a678b88c511245ca96c5191850b317609545ccb1868f8e908f8e32ca6189191f32d0d0a19964354f11f3d40a333c4e96623636cbb0ba9666c8af0ab2a64fc6d90d30d194249110d03e87536423e5d84c858d2f23e3a5a12e26caba1b25c82664f495ae26c8691322c847c2e26c9768b9ca17286a721ca18e47c4e44a863869395174f486826e56ce549c4dd1b04a98e8f8729de30227a4cce545c5cc49d5b26eae8448448db2ec36ce3435a1424a1)))))
(br 133
(br 144
(k 9 16 0x11f2b6ae9424051f16a07747c59a1232cc711f18e8385992d3dc3a49892f07b0cb13c3a52f2d42d28f8e927a8b93335c34c45ccb23e31c83a7e0ea41c274638ae95222cd70c70d732c35c63a0e1ae6983a5011ca4ba2e0cb23e63a122f87581dcb5097314d716612d3dc8f84ccb522e6b996478838d722e6986b13e6b9061ae34c8f0f71ae898b30d716644c774ec1125a4d71722847b8c7214172839311670d327d130d318e9595b0b522e6b92f4b41166b8bb0a12d22e4849a68f82d4ad9ae31c31d2b23e4f4a7aae0b5574276b08b553c2a4748830e934d1704c57d1d25489f332564c88aca5a9988089393e2d2a793f23e849965b87b89e9ae206206424cb0998fa45cd717cab835d8116a55c99863a064249f10719631d3f0cb0c740c7490923c55c246aba9e4c495a5e21256489854a564c52d36c1020e231a26ca112b40418e50a7ab48d218e4ac314811e41a65b84e8bb12f394c709b20e4784e93e069274a893d35cb911717231c3b89f1964044da1216e47c838791074044048f09598a4b87287935ca885c9610b947d3d3a4c304f91e35c2a6a793d2962e51f0a9a3eab85c90730c47c898d71864c52d13d0812a4cc85cad227ac484bcbb152ac85c85ca2e184891e215945d012140c25491f0a92e47885d9529db4266447c2a48142460447c81116748808c09523a58908f23e48c2d52f0b930c4053f266ac82e50d1d229e83835ca91d29e83953d4244f44255b3125650155c2368f85ca0e112898f110915280a5a3b8428e90f222e408c316a1842a48ba022122125a901224cb08b9760ee16a6b82d4d755c2249f1173128095220278a061ae2d414330cd725a5c8892123c4274e909d02090a5c88d912112848ab9694f441cf1109186749761763a88b88b9723c410a458cb08b2dc8920c4f4176848b5224e508484b9065b8cb13110946cbb06395632c5d8e945c25c23cf130d011a4cf)
(br 152
(k 8 16 0x3645c8e906593e23d1f06c8954ac6ba1e028aba256819b22044f46c94221e34d092022ba7898e18e86897895aba2d48484352f15222cd70c72121aeaea3e23cab1091094b4c0825497a126386385d9d229e1969393e8185a8a135cdb08796631c5c8e91b27b84a83a45111f2552b12b12b3a4658f52b228478909204145156658e34ac6b9520a29b2284408e34ad5d0591861f4308574611b24f4a12b226e7a8e34248793d256548c50618b25c9011e263812a5492f4242d4a11e23a4db0b91424050d2dc3d42e4d71b25fc808136bfa5a47c878f511f57430c84834d0f574d90bb54c2a50131c25a8483e9d23d4db091a9e12221e639ea38c40849c8795278a0620614f2a501434cf)
(br 134
(k 8 13 0x16925645c45c2753b5842dc33c6bb02302b49124085d89d18648829eb49a622c1a65b8b5224658c328413e4fd2b0d716e8f8cf13220e2865151f06b4fc9d98625657d3354416e6d91f27e4bcc71ae5449911f25e0972369b9321329199e16e13e9b8cf1aeb586b8cb4cc32c7489914b2263a4c895215947c35d371964ac196558d2b4a2e19e45c5a4a11173a444c95a3e61a020db186b28b28b4a4e4bcc70b489f17610a80aca5b88099e1d29584dc9798e25e514db09f20267867aa2ab8748cf1275642ec62a5e9d86194726e33c4ad2740cf1)
(k 9 17 0xc313308bad29b92b13754419a4caa6c081029d98615226618665927205175841762654f14f19e2652325e4ac5653313b2b23a46389bb0229e8d8558bb09d394b346ccb0d22ec4ac8998e35ca91d25656945c11b394990ab3a4b49868084c9012a22d4b08809865088b92b3021c4ab891aa222e8f8a12e420e8b89123e0e52562ed6b5444ac4dd594cc54445c95b2222e4fd6130c0cf2a451c514818d71ea8d9321b63953306913233ca3a7e0f51ca4c986bc852c394c35147aacebc8bcaf62f29f95325607299e4caa26c8618d9034986728a95a440c9f95305498e46c61ace4ac25561625014b445cb38bc86c95f2464cd610e55441caa8aae9b89dab60cf4dd4f06156727ea88638bb5e4a7a3e18643d4311b18e18e4fc6ca6e2b2585171961769981763bb0a30a638891861526594f47d010404c71012a53f063a3ea9833c33d0f27e2ce97a36236999130bb15133c638a89868f9ca2366d86d8658e510f5ecb293f1424ed6149c194b286da1e2669d8bf9870cb5ec3165fca10a1395696844ed590b313746c43d33072ad28fb0219613b584c3244276548bb0ab99e668c313731c5a4cb405174f413e33c80887986b08202678bb58469aa654c978692a5671122ec4c89540427ca1937204c70bb13e3d487a2e22e1014fc2051733c9110f087ac259c4ca022c244c9136c2f24a98906958431c5d8891b24094228645c2968ba3e36d814b50906793208099eb58c70cf4cc33c6da2e54859d59204f1))))
(br 109
(br 139
(k 9 18 0x2a449c99899a5a285091211769c85d93d46411e8c98a0b793a4dd3d2667484e4b49192ecf11132862e253d3d28a2329c8a2a6e13635c59932808449692121612743a484933405211014e44843a45c5090911d2aca022b2448448e91814249d6b412b5c484a02202ac850901484171196d6b0219e409d29e91a14333c628b8a1219e2ec4f4c54842ccf11390cf3a45c53d1734853305cd3d2a4f70999d22d2908b8a12242ac80a5594e5010a91014e424478ab206b95e32ccf3a433c33d011ee16699a12468b086048113a314e91590d72052109d3c456501132228314999d23dc4f5390f725a4cd0912d4647885653326e265011ed770488184509568485fd3351496ac2109285392d213731c9b91b2264e53d2a4a290d2128082ec74833c959d2558d7584c8884ad2408869393c40f61963146b8890612ec498cf12254ac20452ecf105492b1150146435c6688491931c0d718e15262a7243501095a32c89991013a4b48c0a1222811e678809ae24c4e88a4ccf12640cf176848991425a50d0e93c461539067a12968998934f45a42352b246425010a5a5a1e29ca32b8aca1ee4f40714347499e3dc628b7a7a10d18e678bb16521a314f72de4f5195c44e4a10f74842729b85da8653c645333c4132548d48b293d2de4dc594594c516643573684285910b29523158d0a919e18e728bb5b5391a14842542150d2423d55902dc7d2ec6685d8cd284ac84b8a911b2ec1d2898d71665799e2de2864dc1ad130b99266bb422864850331d6908d9522642cc5b9d23d4ac94514f48453c435134245bc594479523c4694851ea8cae280a5e04f5094cc4c92646423c869d21327884f509274564748ac9031d2578c710d3c45c4a11092b218e9c919165434994041428489e9025648c887a02165464f12ecc3)
(br 151
(k 9 20 0x1212863c44c45490d0851ea8c88c854af2544f107892d51c62846d711e28c862a423dd4f0cf06796e5495911b0a938c3b8d712e5d82a4cf0a2152465712b2638c54044049094310124286a663e89e81dc9698a2f20e22bc5baca4f42bce30878ee62ae22ba4b5514645088782f28691931c879c619e1c68694f13a5b9e21513a486a6622646c25c29e718d70e944caf12212a5188695611e548a2896a265999e20e2321525e52d24c3b8a121a6288c8eb28a434578e31ec5956d14544c38d57054a5a4354f5e4ac827a89a9e39539087a8a3ad8731c46c4b4a798a99a024c87489e90203b90224c7aa32a886644090d4649c9221032ed310428931128c9312a42a5211212840d733c38cf515e2ca5da324e4112678bb266869e25a84090d11931404895e718639268c89d264434a105d9d29882485742bd0d1512051910d1429c9c609944d330bb3a44ac9d3c45447493348428417931d7120e5649c8f21e248ce9031c790c718495089a72729322722ca4c84c94246c265034344844b47a92a8ca02618b894329e13a9e8b71123346387784b8ef18e4cca114f23241c5453d4ec5e4a88bc90d41cb8aca09e89d30c3e8a944c4494f2865792d2ec4ecbc8598af12653c9d93d4c42cc4c53b54407713689ae241d650ef4b4226b893d2627a92133c2f2244684812a28c893a62484f704d8a99ee6394308691b2bc2543d4890652ae478771421ea2849b31d131670cf2dc90a0e2761521f4448a144ca186b2ec3dc1228c93d1ea678b72cc12654854aca284cd16721a2de2e68691b26615e5d88c93d43c284c744c26689a862de484a289d41cc340509)
(br 145
(br 97
(k 7 12 0x3bc9387498a464c518e3bc610e31d29e8909095bc1a67489121e38c788ae08392a4c44c9c624e8c88ca7a3a84250f04094210274a0e31cbb071a1e2ed3310927426c40c8c91e1dc43c31c9512b55c8c95e21e40c9f0952323a42eca12dc0ee4a85098e27c8c90341d01)
(k 9 19 0x4049e8808c727aa789d41c4f4e3021254a8e6391e29e9389395e20e29e2650127a109514e343c41c719ee0b74dc3146591e49c32c478a79c66383b9ee20617632d1916657853d010cb4c4274658b8a02176508af4249e8659d287b3618a7783e88087d2a41f4f10a91e22848b0890e32bc19e989ea5142447714284845867a127487b8488f5061285091e23a49e857866a1221267a02c491a1192a4151464cf0cf21e22cbb3c4748818449e218a8c82847d19e74a9e27e2329092d4042a42d4f14cc2bc15ed595224443c7bb1e19628a98aae2c2464b790d4ec244448ee0915152d0f711e7a86048913a3d4969021c650a1220e44ca885a8f133c464e31ee18e4650110d232ae8244cf08f3dc274a92022a21d4a14258927c584549390a1544244e914f2062ac8ca020cf0e32441c4bb1433dd090b3a1250cbc8c511b4f50114229e4245b9d2b885a919171434f11094cc5c45c50d15d2128c84654f176839431c623c23d2d0878ee5b8f51423344cccb4256114513b464998c5544464f11190b21f45093d2d4810cf0cf08f1847896e1ec66840c3ac7b15680854a321c6b88a11e26384647b2a23a4c5265650808489ea8482ec6794f21e55c911191e480ae211216a9c9e21ee1c68486388c8aba12678879763142d438d093dd7105aa329e88490f404a91033a4484484a90bb4642d4e91ee18e2ed01067af25945d9510a920e4fd0110110f38ca108f12a2a4f7425891030e329eb8a660a91ee3c498b120cf40d192663a40f74c4a1b1a1435848caca29e9995142481063a3242438d512662326285b8e34044242bd912a2404f717911320e3d486a12122405191392c6404879e23a4cf26553))
(k 9 16 0x2f68cac24ac9c8409e221262501109035caf33c8c92b404464869e22721528c98a4c88089c90126e3c5130f1464e91311224b43bd2125629e46d692a24b49e871a6248493a123c48106290240c8392b3a453c14284850a429e89588493aa384251b242a88909ee11b4f49c93121a4ace3084a1e48495a02c484249986ba024dd13045a024249ba1e11643cc394b435092d23c51b0d719e748808b52729582850927293aca2b85081f54f103116909520891f4f10879523c453d394cc32c4cccf3a422631c779434845c50f051d7344d3120e20e4fc224ef08920233d0d584a78b8a624f50f14727a63a362c24f490a4e8491a21a2620bb2a5191014854f131242464e912d0cf08f4042a4c546444ca7a421e23a52722c242508e31650e9545191525a84848793110119e96a26151465070cf49c49cf742422653d0924e40490a664f8989212d20812a5191191e20bb6250122c40539139242ae84855119e4049e9d231218a9c9692a22e2574809390cc464e92644f45bc33d65464594f11213a453d3910d10732a8c85d92b3a490aa213f0b73bd1920e718f72d44853308994f0a8a36779764fc9385d9ee236226879191ee66850a0e1de1732cd872ae38cb3887a263dc46d0724e67833d131c6262478b3912284c74255315113d057a36142939c614241c41d0f1453bcbb42423671821e5d9028c84ca6678884849d0938c9e93a1ae6288190927a35c8ca420ef2ec49c7798a74855d1323610d1941e5612322ae95a1e25643c8d88d91e838508992dc43450886a562ccaf404c3))))
(br 139
(br 103
(br 144
(k 8 13 0x18b10150c4055b1572b68c897ada4f44e440509232a982769e9721e4c30478f127c27cb69522e4404789612342d480a5e0852e4c35640e44cc698a911232d810f27483028092d18a4f4429520e619a1cc711a625c35c8b1860e63c9d2b88898748698628f854d4b276c097630c59847a3e2dc8d8ee16611647a5a1724289e91f20e48d571a92b225a8ca0608193e5499640884878884a0eb09391522d25643a939112b6852ca924630d3d2750362cb38cb15250c3c4d70a947c48c818cb1869ea3214323e1acbb1062dc4789f0c31766b97223644c8f85daae1561ae5d8830bb22d030a932c35cc340422c4b8af0cd30c698cb3a469)
(k 9 17 0x5d8548879a11072ec6108416a448698c21eed093d4241a6848a91864f5591d21d213b26e46c9989ba1e848d71335653d14b4b44f42a47a8cb0599ee6ca32186564cc83590d13c19635a7a0b3364d30cb44d0906723232c950a90a92cc618549271ee658349a625c49c43d3313d48cd90b7394e9584812720409a62729991f1692ca8689c93d48c4f5613a43084fc26489a724c96527a2753b1650c32724ca46113166548d34bc7106b9320f22a5230d34bc810549592262ec814b434c8f83149f48c9c9d210311e32c5d8979ae30c81365190978f709193a74a1a3d4b087ba9e19623e4eca59a648d1904cce92743a86107134d134257113b11635c35cc310f26e1524692f56441c8fa5a12d44c20c8398b1132cc4785988f1967bac247c30ce942432c20e3149f2a618ab28184692a56125e12a25a1b2c8902619590d7264226968a3896ade4f8a9a7a30c54c5650347c44c6997d2de97ae28c84dc83b026446053d1652de5149b8ab46423d090ab29e112a98b8a7a3149b9d29c92209f8c711eb784fd2362c48d5314b27eb0a7a47c2ec89a6e41d4b31c47b1618e18e9794f40c9d840c51cb1a0e20eb3b16918b39235f411339441d232ac41cc729eb78206b9a2653c48d3d54c52cb394f16523e53d1330aa280e6578c716626c9fa269ba7209502348b5a4a90d73525b41a5610695a4d90ab96623d094f51b06906918e4a88f15613e2ae1135142ad654e448d611a44fc27d235c44ec1750311e25d531134bca90b68a992355c732c2186a29370c317540cc7044952559b222640c24c8198e18e5992f09530c30c5595e4c81a45588f254549228c86586ba361169196713756446cf705b5392bc7b89fad231c4ba2686a0220634c8d9432024dc615390838ef1372865da7652c4d8ada6620e5591b1a628681a5e1a6464b88464890e26455d1026684e44350f48c4b89ca662bc464d33a4f1))
(br 91
(k 9 20 0x9d04b5652a4849ee3141a4891192e45846192f27a34c9f21e2ca958d728e1d44e86c9761ee6288981aca932c264899a613a47cd711327a5d86b8eb3157114706b9b247d7130d190891a63344cd710891a65d82ecef3642262cc4dae21735c51f29e4349e9ee1961534b4919ee13e9983dccb0bb3bcd918611220e6c9a6b0a12409390cb0950691869e92f2ec60452d613642964bcd92261b29e89e8d92ed390812e4364c52840cb12b23e48c618ef3644f4f726625e4cd0d0eb3157104ecd91ee8c933112c885a53d1b227a47d0918ac090227a9c81969e8f709d34c618598f719634cd92043ac9398ab09d22264f432c224a90c32e51f1530cb1a64e94706906935d3d3a43a87484690627c20c4f9a62e4f704f9d26289c8409125085084248941c8c8a91de1524bcd718a2d21a6848a947cbb4845942049092d25e4cc59d3921a4484cc8921a548a11611a62324cc749ae4e8c896102bd474e50d1231863ad190d72041a5590eb3a4c505d874986838b313b12f1711a62cd3b4645851b2666b85d9de6c9e213d25e5d8ada260c68d84e52325646c4fd132666589912f5647489b854cbb4ec2a65d90607b58c58c8b44c44ccb07b2cc2a42bce913e999ae2562324f448d0911b5147a96618e3151311b0e92ac8f1061ea4d8b285952b5cc3d8b31594cccb0afa26112a99232ecf70c71ae4cc8792b30d01)
(k 9 17 0x488a109558478959050a128f842475484434789d214215f2e423e5c850a7234a422442425c9d29e84f4e928a31c5ca320d72068f83bd714242bd612422c227624242a7a4b44f5811614241cd1f2e4484f127423e35c1563b9de27d211690cd15e2ae286908cd25a19d47464f111910213a5cab21ae2e53909e902585090419074249109e96113944c684ef424b8884835d1f4f5210b93c4a12ec16d5646908f3c4359e2a3902102ad91f27a1e423c6b8b28a38cd23c2bd5b3c44a9228c96124212b3c43c9612841a49092d27a11e8c9390f1069434434a119c0f2909025c83348f15e0af09f595193c45c43c8814844f49092e7498a25627a4b44f5390669228c8638813c5071071d22729e89108f464b087489ca5e7884f4a38b8a3e2ed1909e9d2b0895204d71071594f454ce92b6191166254479228c89c9e2819b22364cc395390914341a5211214642542889c9090c7464692b218131c990ce838484d72661cc2750f12e2bccb0d73a4564b484f4e92d29093313d4ec8c94504f4c72542acaf1193c447d454e435c9c91f08f46ce540d01)))
(br 103
(br 151
(k 9 18 0xb91e23645448d90713121e6c881ae20f543cf11570d3364b28789ea8c8e90570a91767890743415e7187192323663854a06202434f11015c4176789014642263c51920440c918f71032028d8809c698a9e1e22e286a663e85993934a6baae47cb293b25a1227aa320d2a8e8c891272acae20d92cc9c8e5206a881dcaf1ae10d4e4c70c743c35cef3c43c49c9721193bc598e50ab434e908d91354c3dc8da7e53c2e68994f13b13b2bce343431ce50434ab1ea38ca7886a36bc93b40d0126435c5c82ec810d7040922544b318e4c8b28912a48685ca428c8549511729c853cb285d8399c6348af1233d519071a764cc91a7210d4e5030ef206909e20691844e438c6915278810a5da761c646c87aae27655d3d1130bb46d1f2e41a454a062447aa625a8728b321a2e211921aad93d2cc2cd310ad9a6b384c8af4dc16612686ae24c49b43c2a62a653d712cc9f8a9a6e266868a9aa27b85d85cc48d6731c59d3f07711226c59a1a878434b33950108f0e52ce8090d41c4b483a422624ec47c7a97325a89872a364cc4c48c8be9191335cc968f544c4651b5c42a44988ca3e4b5213bd0910d575193c44a87890254480a0e46c6b831c990c723615e4f9e22445c9c618e4353f05c9c646cb31011b246c849ca0d72cc28659d710e33c4c726223240426cf11312e50d06c966166809ca8782466cace27a44d7310d1b21b27a93d47c40455a0e21a78a0611f50c8191913635d2110d2621760e21a43d48113a78852c6726428cd74644ec4651f2064b5210a89320ee40a120e619ce93bcc3)
(br 97
(k 7 16 0x28e08b404488f12122e4e308c8c7262719092028f90d59c8f93109e8ce6c833a0223eab9270d916d0ca8098e2625c8f143c908338c724e55c04592a3b8b355c264a347c2cd5b10123e4784086c92249c90996818334f12422e4729de1032123c48106ca3223631ca9a024a85651957456480939172908909193bc2649095912a86a0e1ca23e24cef1072ece9)
(br 79
(k 7 13 0x8c8811192ec988719e21b20ce28cf105d972365315743a478936176808cb0d928c658831c65789088399a3dcbb0a92b2196408668f12623498a13632ce908f2e48b07126216678a661512ca1a438a325e498939152484544b92d413b3a451d2141c2ed1f0d92ca43ca316634c23c659450c7242839190af5c513063c968f559cb31362d648513161202485073dc31c26c65a2652c224cd38d09)
(br 169
(k 8 16 0x47c968f542442454a62364788848d923e7491911f2ba116788878ef3641168ca9e16e3dd331133a45993159cc59731c60e943d1f27e53c5bc9693f44c55d21424166848909092a4b55c44344f4a91311e25c8b2a322b66c85c8f15e42ec41c911caa78e912d206808ad91f08f44c0813d4968af2cc2cc773dc83a12c489c8f12023a4272878f71012324e4bca0e0ba3b94f11e1e2404e322c2ec628b908b2dc2e48f1844c49ca661ee41c4b52108b17634c4d87919a484c713112257822cc738d0904492142443cb92723c4b51a41229c84e585059a72a88911ea8488693d3a42062cc911060915c48d8e22051913912243cf113925a1664b44e4c74244e56309c9ca7a8849b253c8191b40499)
(k 9 16 0x4d98e8992728a3a45c90d0408e922c488f113d1529085b8b91840af22ce3176176265034054f0f12324855d1312324847896a1ca20c4784e9021843945488998e80889907485091190a918e849391d227e21e8689f9ee3a5010e93bc788fa12221214543d61204545391e2212808bc93917239441cd91d254454443501424990e91674344355714f31c9f871a3e2127b8404a793227e43463a12575130f140d710a91670af38c8d855a7e18e819324341d21c4e511940d5110d58440c264c721a78884838a323a44050d11f40c328e30e34f5010e24e440d1910f3a4a910129e6c8719e2b883a50d10622643cc70a91d23c4bb0f140c72902228b089c98e40c2e22ecc746440c1566393225aa790914f1132a431d392069fa023a4424809ca10f584808b91d2868669e234aca172206a78519e243474886a021ca818ef101394d9102879031c63bc839522e420698aba2ba788779d21d20d2788b943440c86881a6220278a9e4588191f1de23c598778fa14686a660a91d24e44c5010549072ec808e953c8b0a791672a422ba08b1a440a6218eb885855d2a45147a9662624dc4c4c759c5c4b09011c69f826c3387711e898e920e21e126838b315e51a1a20e4ed214248d)))))
(k 9 20 0x12a40c43c908808810ea091314f12024847522c28c9313a43d0341c598809ca11620e628e50989ca7189d1d6ab87190d24239440c24c6c8818ea1965189e43c718bb41c38c83ace1212a68391304738c75aae2561a63d4658ab9d68f8749012724850715720e3942846ca3e2e4e315c9f07890927a4784348193e83a4e20226610336480a0e49c5d93e338404eb10316a28d0702ba0e5d8394bb38c1468190110120e38c9f23c38c6ca4e3b8818eb1c60e316643490a5e40c770628979c63b8674fc51c728a3a0687823e3945988f92a2b84a8e51dce3242ab85984c5091b23c4e349c0994649c9091b24a878878a5e86850a428395e12a2568990123613f256394e313646c59a5e15e65874869a5617690a0e10141d0f12b1967596e1b223c3649b0a192d2721e44ca025e43c5651014f428480a3e2024e8b08b0a1e4e4c088c8813c49584da026ca0e12b28e09923d5b40441c4f5472b66c89889c9421b22650147c1dc1b27890141c3651f2ed030af04c92623c5c880a328f89d17650ceb09e8ba1014bcd91021421092850106108b2bc4244bd011cc992544fc4050d25a78822c0fab890d3c4990f12044044ca122565ca260b336447895132202364a1102669c663874890a0e4f45e4ac85ca420774ac4f9d22bcc507489318e1d53147c31d1909892d2e4565210b94644088c9324e821e7889927aac82dd2b13e8c8a138cef)))))))
(br 178
(br 121
(br 120
(br 134
(k 8 15 0xb49594fd1f1161a68c93b51428a4ed1922646c2d24646a5595145d8a145c5644654b17e44d5d4dc57436d45099335230ae9722bc40c338629a62e42a4bb27ea28a2986978292b230da909d6442647109917e488a10920a7584890bf04e97e3b86186193a244651121c414e578891257909908b35c5f9172a42fc0992fcd709d30c49a661472fcac8d325e22d1f1c613e28c308a59162a4c515733c1ec498891165da32968c4919013a3ba5a5f88b0a397e6b8c395e3344b4999864c85b94226e23e99972a8836c8988966454c50d4f29644899172284578bb4bc22450a7eb482252f0d751d8913b60425e4caf23124ed610998bc89d51ca19324ec50ae22c2176458992a525)
(k 9 17 0x6905d40c40cd907711623ebc85fa0216a2968b92f1032fd1910319e38c80aa60cf40c80a7e2321168995b29e50c4e5033642744e48b05c9ae3148ca261321c4cd11f2fc2644e4b90e22fd5908b132968ac845c8d9aea58cd1332fc28c0c64e8a71765f8cd0e29282bc994b503614450d90365251a41c5392322722268b881a4a5c88cae22293e22617e54416e2bc994e5850464bf19e228bb4b41c46449d2e22ec50889494db0eb19a27c6b92f17e8ba6e23ebc95b11750c47c9ba1e0774dc758458774fc6da2605dad219a2fd3945c44c5a47713e43cd92760995a4184b918a2a26c8c1a7281840c991426da4a22e2f281a8a0992fc51947035a9627c5f8359a68b83b9594bc264db043a9628c5f8308a726412e226458d221c5f8991a68b88b8691b24f8498771c41264c9b622a32ae844cbf22e09f9ae458bf1121128b96e2262268b98a2265d835c8b91f2dc45c45d612e41c6584392fc17e3498a20645cbb04fd132664dd5328e4bc8faf22262260851143293a3148b97e0c547cd709d33d7149440c16e969250c55648b10112617e819322d4ae82ac4f98a2bc6d84796e2fc2fd011630b74b53304b97e8f86289b0bf47c899432ed17464a9))
(br 128
(k 9 16 0xd6458a71a466445c628af19e9c959264a88758d92062065aa5a22e40c45c9916a8c885885a562721cc4e48f0bb5151709e862a0617e47a6e54427ce348c264b4a360bf11b625030b6b124f840ca99324bc919b69686249f093aa651c9ba060fa8b8449b68c8cc89382ed3745d6916b1b626e8ba3223e13e45d3727e38d591035443152b1191532064791f19e5648b15945c5a85b85198a33c990db23d370db38d390629322064588f1c610346c35c8caa61229d9230af44cdb05393717e8196a0d229c5a93e96b0a2c80cf17e8d846d3d54d0322e25a17e309b64c96916911610346d2d1e41b68c93f11b40d5109788ba569e87193e0d746d0325a6c87589592d2066ca8ab88818db04ba2e95889a4e4ec0d28c9272dc679232264c91f1532d69f85b881ad63e82651924619e8996a11f5ad2b08b15615636c7b96e16e44c730c516e478bf08b28a2863988f26e66a2e12b27eb588996a71a7225645c4ad5353c2b6818314db22c4dcb71370ab49ca285ba262568dad619e7188d9374ec1329f8a9b12196958628cf1762fd0353c1ae898c4a062064c881ae24acb54b4a9159097ad25d8ac897a2e488628cf0eb2fc9905b8c544c6788b99a2645f8bca5e22e5d9521892a40c52a579312a78448a715253d6902bccf06b2fc66cc55e4c493296822c4b932244ac98614f40c51d89097514b49595450d)
(br 108
(k 8 17 0x1169c88792b11e11345d3f2a44b4a193d17123ce5055b2238c89ab24ad5d046d0313945d812a4a28e50619030e545d594f427a8b871a464ad711712564f44ad450c52b292ac2067a7e2ed611175c427d2b08f3952d028b021868b86911713eb8830c8b07311e27430c349168b84ac8b5c427a618a32e2818b206132c3148b17633ca906191e27a4e8e30c32ac30caf395192441135c53f095aba16517113394a110f08997111435c4bd1914f14f27d7108b48c5914f27e8d89b8459714655d12511685a5609ba166b92f13725ea79431454ac918628c343c53c29e2886199e43d4b2ea8ca0625a33a918910ae88f2661372dc678fa289714645090b12d26e50d0f39551)
(k 9 20 0x13f16139435c4bc7bb420eeb08499528b845c8b1ca8f8184619ca2dc678d70c527d5105f91f4dca192b40c51c4dc5f9ca12e1cc5188510e95818430c7d3949289b8e55740fa7289f13a22c6ba5617e30d0d1441c417e3dc7d28630ce5137435590d317e24c2743b99e38c16a1286136c868574591ca2b411e6796a0e519ea98770e322c9591730c25e618629ae8682bc5699e31436d5d13b30c30d2b0618b28b85a8718a730ce509d435710770819175c4590a28ee5650d2fc3141dcbf18618a02197e4e8a719e30c62a060e623c7189d22c614db16433c14e38d3d30ce5604910bf0cf1233dc16461861a1a288678af18a818818af0c34349110d11f1ce95891926ae91620623ea98611d65f8b719e1d6ac8af14f2462dca30bf18a33cf714b30d0d0266cea968684cd0d54c13a628cf17e81ae226e12353c898c317e95851a064bd5d1dc26e2c90d0bf0f71ae628f61c41c421cc51141652f36c274434cf28625643c1ace322661830d2f47c33c5796a23e34cb93955126450c2288b89327650c615843d4495130f735c7186b96a4ec4eccf06132c0bf4cc3e8c516aa991728a03d9b64ac610878c228e92a2eb88128274bf0db2ec678458cf0f623cc521a308d205fa5623c611ca0c28b8315172561943888a2886dab2b083085f83084ec6154ca194f5852d061514ac95d6442e213b5c4d729e574a29251c44ec6b822c6789d12e23c43c93185611a41143dc611325745110d5658105a9c616a67849458cf72fc610db1030ab45cbf21a5d8ac8435591c61948b047aa630822c3d2b2494195171a42fc3b88f0d619499314912a519))))
(br 133
(br 150
(k 9 19 0x18e1b65da7a032ca90659526d92b2443087108a6146b64445c23cdb0a194725652cd4ace54c43c8f887a569e8ad91f45c142349b640b021591ca489b21021025d90f063a7a62cb395b1c68789e9065491328622e1425b85f95614261a560db19e5489598a21e4acc32442a450c8b90f0db284812ed090bb054a561432049f424b908108130c839ca43561044c619761864cca33943948b5441325844dd172a41a90915e5471a958c45ab22b25da1a21a117435a92041472650d067932408d9544f10664890d208b614d9181256212113115796149931c1896645927c17e1855e4c719e4c8892d28182fc3c9d64243321324298e1e4488a317630a848b26d89585d8d216ec48d08c4a765a824e7384d90333c40cd711336d7912716b514a193d25644d99179226c493217e2a64fccf19625e6d8bca8e2640bf33c6911f4bc4acab625092a418ec48b49162a42a579013f1dcc561446ca38632fc55ccf14719e4fc31d5726d7909f952c49328684c85f9226182a59909962416a4f589132538d913f26e51418e67a9613f264db14613289af213233c538638cf2d46584196e19e71ad621e47c4ac4acd9544b0847c995e41c8bc8d214b5e4818f25a4c339501)
(br 146
(k 8 17 0x1766384797218e4f8bfa0643c1128b92230a2040d72e48130a818678aca6eae8669132b2a9aa222e52c8789110f15940c40c9f545a11431031562ec910e32a6a889d98e12254b2219ebc833c6391721eac92b5a422e22e9d93320420551584264559420bb5742842655d43ca98a785ba1e4bc5fa5604791f2bec095325e1876053b28611e28e8f92f12f43c95942639020a1574a981ee9d96e4bd2b27c28431c43ca10d2408544e71421a49915d4bcdb0c716723e5b8cf0cf58458433ccb36c2ad9112254a1213e4ac5d8458621432c640ca797645c2ae9bafe22e2ad47564878d70f74ad810d708189eac630ca19ae1ae4f851a6ec088191f25e10336d4f2a6434bb10318a878a990d6442764f58125e43c4bca1b2295ad240826e8188b0c327c45ca92a611286ab24ac9108793725626e35c9595633c978ee2064ac8b1370c340c9593e132274db544e9)
(br 158
(k 9 20 0xd331c2650f1062ec1a4e547c38c8fa5621e998cc80b2c498e31297aba1a68b8c49b601e4b7156ae98e2d438c2dc9925c2acbb39403d1123498e0d2458790c208f1a48786136c1b6249170db12f45c3d06710f5a417cbb31c810a716a2565b8af99625e5d85b8d347ce56842042dc939ca1cab1845c8115f394bb6c421e4ac156b490f47cc7095b0e256348ab26653c54c6392b47d171872366d8a991b15647ce5604a115d0e527e1ca27e879c623ea9872a5628a8bb2248836d0f1434ac4ecc70db23c67831d270cb4ad5f08b8939b68786d8bb46ca385b8bf4aca914b12716e8785d8c716e9591b3956108bb02236b4831d27256848c49420890c319e45c2d4c7564591092840b518728a4ba122c846ca28b2c0932cc884884a36afa122d23488199635861312c584788325e2361c6848611a5670c70c725e23d1750c1ac8d9ae14305b8d634a2eb586b88d9764584fd0922e22e6ba9e08f25e49c8db1235cb5053c8b9092fc91b0212f424a199e26e6b9325489188f21e0c746d3713745c2a52b08b952b0832cab0a1256718c493f24e6391b25e8486393709bace93859d2727e91ab21562dc14e5098e30d693950112b1ca5a45a423ce536cb08512b22a446c9b82ec7293b29c61861a562a43dd0909d98a3065b8959868bac20a95845850962443c5dab218616e40c4dd170ab1b6206628c346d691175842367288fa2e43d0911b4cc43c7290348c4249b89dac295b024083946d91756443c8f92f2364ad891095e41866d89595219630d1711b3956124446c5a4ab18148c20648c959171659904ba5662432c67a364bc3ad232a426e8b89790f26e8d855a5648ce5404e914711f15f31c584c339447c978a12ec1425ba5612b1030618d33951725e4fc45d2b19eb490227e4ac0f2728679528bac274840917564b9)
(k 8 21 0x27e3525e448ac622e224bb14f0a914b0c344c1dd1f1272fc8d932bc8225171ca1e48d8b712e6392714ec5867a9e30c4588b976b485e51f2d61122fd17116316618ab93749c224bb5650104cca91869392b0c348d611892b2a885d80d25594f0c308931c5da2eb4a021e2a89892c25088992f17e2ecb90d70ab4ac6793b15125e8d84c9590c32445085d9473c44ac30c9914e53d0147c19e35c5da264ad3315117620eb084599e2b2b18ac8c339495a467488988b9520db2a491a560c52a447d17067a266d8b0a561862ec812443224ec97aba07b93236c4bda15752b2c25095112f12f06da5633d612a50115127e43ca197912b59cad8e30b753c4bc45cbb12f31d130b719e2ec25c38cc30812ed513425e51f11f14f4bc31c618ab4ad0139509))))
(br 115
(br 128
(k 9 19 0x81a1a21e424eb18638c6d90309909940c54909435790db5a43ac8690f212b8a5a23eac87b94b1034349f9095442b6938b393f47d3906d863a0638d0f26e9e85c4eb0c32d653d4524e4f52b0a996731c43cdb0db24e5c4e312714f31c9b86d98a8186da568c851430c8f0bb28a95a1e24e8489394f2a240c9b92b43430c9ca3e29e2d65c50316b132549530db4ac28ce50db42440c959868ca76232132b888c95215218653d194ac1521865aa1e152a78879455c450c75a121d62a52709ca5625675a3e63883861a7a20e96a061792a4848c312d36c2ed5909592d2641e559112424c743418e2fc5d92628c1321c4488db23cc320629e9b8849072ac424aca1a72a5e1320991127289da06ac8a1831c9b9ca565811d216f1b640d0f2c64fd991034653d08c93254818e72ab284840c9f99e2d63acaca6e1270cb23e2b2b9a123658314323e6198e11e0c733c5938c26426471af23ac7a81364c99e848364c710923ec490e5488c8ad9c69da7214f2c6186a58a9a7e9e89e9c61ca84ae21861226d86d9532a453d0312b206398a392714308951d0915a1ca6184d9b26382a5891095c4e34b4624bc8bc9090bf30d7115256c49c5c4c4a1297a1a91831d4326e132424b48728619328c8959b213213633c972a436c9dae224e36caca06a28a283984591ecc87283997640d53095903394ab0b51769b88186793232c5d95211250c478a112726e4ac5f9326384ac81881952a28a1a9648c35d6f27eb8a7a0c7264ac86393728a81835d8515e2066c8bb11426c5f8c71370c75ccdb084a96558819b21b25d8a199654848ca19452b2658db1532ac2644794340c17681a6e72847c1f4c715e4c87105f1e41072455908f9162bc99164c34e517)
(br 116
(k 8 16 0x43410292840a2e434a2ad208ba4a4ac86830c810815644ec959521328695d465912449c89194721a26621e8b8a9a062c686a7628e9b8a790910f22eac84086b8db27c244868db2ec5a52b4ec2366d90951d2528640c9993b1b651c95a4a09d2050d1c42569d90321a19e9189991f5644dc8691f25621a91922a281b684a4a5082764950310346c8f86d95921e33d2310f45c959029e82a4914e58109588ca369d86d8a9a2ea78274db4242fc5d94f5144242ed3b12f0bf1868fa8a13a17ea2a8617695919434276b394324a2864ac4ac8c8e249484aa622e509454e418648c8116f2a646d171450bb2052b09593223653d172a42329d9160ee22ca109d0d720454c2051b4eca282ec71284db4f57109d08c91f1192753b09d4fc53d371234950d05fa32494618918289764dc6689d98a45a061714ec4ed0313b4349c82ed0d10d30c99a8a958514930af29c284449761c42ecc536d51)
(br 132
(k 9 16 0x41c25e6393b13b36d3d12f4341b62ec8121a92850d2723e4953915b2321225d82ba6394223258cdb047d63244564bb4353b048a8a36c969190638915152343c30c6d8c70c71b6244bb4bc4f451523395910a28bf06ca0e47c868895649127a25a17230c5d9631390cb47ce521a509196844b47113d2051705d9ca434514156072618996450d1ca2a49109f49407a9e9020ea9cb620c747c8b9250c750c9984346da7643c47c86a5a4cc8b88f93328653d172ec2869da1e2361b69291f51c72a7a25a10f4955b48c50c13d31d4747c30d2508d90f31c3956711b36c565170db4353b0a18cb36c4e86795299855cb193356523464810e515b1ca4ca72c089d832c5d8e2c2854b225e446445ca9a3e488489430bb1c69d85da8e8689794f0c717ea1845c868e524463831c711910bf1c4cf2a42ec8147d4510d0a34ec978a391909d0c22fc9f8db19a3889126525038cdb1568c88c8ab14354c32c5d92319e2468f98e5142321328f98e27c464db38c1d49124a38a72b888f866a861dc928514a9a3e43c8684bd3b12f0bf50d2308f1729c82fcbb08f28d33464e50e522c47c50c9993946429e9da1a4f843d25067a4a3ac6593e23e7291b25e9f8a1810e8ca869193f11920e9c8185470a997151c810ab28486a4a29e232a19254bc2868c8b9a0e53d3b36d51)
(k 9 21 0xe513e2ba8f8af8cf10e102289910658bb18ac0a7609da0648c176c08cb4cc8118413d12d4ed331849c845abab8831445ab2067604458890c531c27a338db2ec19c9d19e1e44f4f72041c42ec9694313d32c4f4c72049cae28b86d819c479b66282eccf28c7b97109cae22fc711f457413a61ab21033152d28a19e548ab15a2bc4bc8b8ae9525f836c5498a57436cbf1863942766384389d89b933256549b66286399e2a44589112e274438f731467a2e13a36c5198640847840a3e2bc204cf0a92fd236042445f8c71c40c22a53d0c335c22e51c9198a2664f4a1986408274a70ab20646c28c3898611e638e34f53b0a313311b206a3861a866b9220c758d5d061a2e27645830d17206408408c536c4ec3dd4f1c663a4a0e638c30c3988f24438d6f07b8e25584993b31d395c436c40c246aca1a25e25cdb3147286795e1b63ac4bce513a28cc30eb0e336cbf5449909d1670f74343dc3dc43932728c2564224434184e51dc5113e081a7a2065187a14e72851aa210e10e5d88f946544678c222e13b45cc514633ca925e063a8e1068b83098ac09ee1e4812e5190e50b5264684c728428e5189d9030a7a0651c878e56043952300ce43b02819231868ba7a28a7b86b88ba769784b4bb040a5e394c328a488478ab12322e4aca789e89ea7661ae210f0c553d3d08128c7bb02091a7a3dc95b02a28b8b4230892891822cbb21e51d2511751496902ac8549172e21763352b4e443c25e9589d9168c91b13723281843c91a064ad255441ca1862ac638e326e9582ca4a1ca91843a1e9c91b284d9))))
(br 109
(br 139
(br 120
(k 7 15 0x4ca5a86848ca716b4b458d430bb225190a91021523a5712c2928614b08aea320990c57129c1aeb19452264ec894e44b45d92621a494b093a2320bf4b5592c251429c5da722fe1a69ca8612d1768c8e943533040ca90538d2285694dc9f8898994e4435592e28086b8e2272448522049cae21125486b9d2928a19394dc5c49da1a0454e56114356480886a8a1ae50c4dc9189b8d74eca1916266978d315e8c8ac8b8a3235c9c8a94b4cf)
(br 116
(k 7 14 0x28e6289799e26e0ab2bc4ac9b952808276809592a5610ab2c2b8857872a66404a14e41dc2288b33ccb0b729c568c30491526294e32c5788d8d72fc2fc274a795e6789d961314395090c530c91057a76424618b898a388538cb11b30ca106b839a122a4bf11b26e48ccf12b2466588d98680a7a4344f4204c50970715c45799e28525)
(br 128
(k 9 17 0x29650c919ca1763953b0c729e50c1ca95ac20692fc2a50f0d090a176818e54dd190c88619ca8c93226eac84ac9bb425659913f13b2657114b22650c44843d0909303498e2dca112eb4a56564069284a1ad29b8aca7686a8a09951c51c5788a11eab96102ecd70af59ca1a320c726c40c8f15e9b89b91226e206a297e2261231a4cf0cf15e9b88d5842bca1a5610931c9b8678af44c51d3b1374fc2bd430d71061cc9b913585732a410a1dc51ccf2864cb3222611417e5784518eccab215222c4ecf708f08f56450d372bc156349592ae50cbb061123226508508af10a4c895986132ac98e72a7213718e0a2a06cc94318eac8b22842361262298e272678b70b717e9786398613735c4b88d97e0d21ae24c4531d852642ac425a1045a869192f26e40c8f19e2dc2151b0b72ac99055ab22649106191e388a104e49ba8a638a2ab2091514571375a48d824545256558d272828a979321a40c28c8b25a5710cb083196358388830871395cc419232fd6708b22450c9b0450ab46c9784da6e6b8a184ec8d8d620cd72462248f2a53d)
(k 9 14 0xab0830852fcbb07108b11e4bc4d90208b1940fab08c227a388d201ea7a6583497e4899e0af584489120c71c432c7a8c2196489ee08110696822d3b1a41a49104ac452042047b08f244cb06508a1ecd097140c4998a17e3144ccc31ee33c0ca1cc6916a2ac164bf0ab1ae2dc4487b98e18e1ec5b94e27643c6b99e40848986c08244cf1c42143886b8a5ace4aca7ade19e2269e86398ac58a5a1ab89321ea2868c98e5d8c223c4655912b176a2867a5a11e08a564712869e830891a3210624d2b315610f712d3149913907d0bf2a424d0d18489224cb3dcc083953d33c5d9691615648684ec65ab24f51908c9520cb2a45da7a96850d455c48104795625a8689e8f719e315450811ad3d11e3142ac8c9ca43415299854a5617e3dc5da1a2564cce55142563588f09398a86a5ab08b985f8c8a9ea28f518a6445f8bb5152b30a50c5fa1a33d454b4a385152b52c9f94f286b08a39614657117115616444cb891e9c9222c212f14ed0855b021876050f18139421e4092b5853d16118a4cd0d10d1275849e85b8a713d3dc814b44f468425eae9434f4c7072b424789ea8a5853928509))))
(br 145
(br 120
(k 7 14 0x2a26388b2a27188913a25e38d2544c23ccf1132728089c92540c2727194f2028789ca8a17613b4dc4296e20238c29c71a8e6382144796e31d2f14349c57a320e32025b843c9924e6189698e1c651467ab20b75148909798633d190c491215e8c9592ed0d)
(br 116
(k 7 10 0x8990213a4dcbf2062741c4bb2fc2aca14bc849335142ed0d0bb266928a7a7a8785b8c30bb2fd0110d11b2022369f93721a5f94e0a74342ec628b09028c8284bb4e45849da7a1392ec728c3405070cb042a3621a65a8a1969d8b39614244e8a307353d3b10a8384e4d310a28a494bb44ccf)
(k 9 19 0x2768d99e38c7b84892b1452ec51d395840c72054f25ec885d8c50a7a7644ccf0f53dd710c310718e38c2045499e19e2bce51eec08a2a5619e9c85387718618a8186997e2144dcaf0af4bc7baa218b2de46ccf14e25e4cc8d9512767187a9ee4357126423c2f22264ad2d04793a92ae2061495911c42ed252563e89b11e24a38871a8624a6284fd2525651c610c54e5610815140bf11e30ac256440a322320c2514692a2161232107494694ec7a83baa219e464cb161514812244948c82745a8e51dc394af0c30ee40aa210222638830a1a28644d3900ee628861d43089d93a38866902928a392f1ee8cae24c8478a2a1a18a54817cf74e40e323c62a264ac515430c50f738c5852b4b443d0d0579ee8cae212f1735c459171434558a9077186266658cf5143dc97a32c888682ed451dc6584f8cb464434af5449102ad8925e14e34a1a2e61763dd25614312c898157428ecc855aba5853914517672829c7ba4a1564bc7528a40942848b88e5050d71147434544a193f66425ea79096a4990d25845c48688994f19e30c9909142579044ccf0c098ea797910d30c2bcbf2642122c922c489d961113236bc85b8a993b43c33cf718e2ac26ca7a5e2f2a3a122f22f26293254a5a30651c44ccf1c619e5f88398a2f25845ccab8abaa6c28b9b3220e09931c71ae67284ed61132a38b998513225654999625091030b9a12c294e1ca61a720b230c14e9b92f464a784ed1911266441c9d90f27e53d8542486ab21221220f52649dace618890c32845485389b95216e14e57846cc723c23cbf264664a153c18e30c99272565434f501)))
(br 157
(br 116
(k 8 16 0x43c46c4dcbb11b41d0d1090d721e9984e8872666790726e8982e68097630c62a5614eb499e2bc9782d51b43c585370bb21e32c5a4c326e8088da664ac16e5152b11e53c998cf25e8488da0630221eb088da024bcaca0e9e82ec43cb898a30d2b19d2da404838a74bca1a7220e4bc35c46d071374f4979512ec46c97849a26998438a8a6e176998cb43c5c4236578bb2444250f05da7a40846c8141c7899e2a62a416e5d8d315240897ae2544c546446c16935d1b5c47882d2678c55c4274d744c5084f4d740d25)
(k 9 19 0x16e698c70479ae18e23c978af29cc308108143c1148f30a12286843c87544c50c311e31ce3048887a6e9e88390321c205710811c4868a78e52e24355133c1966792b0cb24404519419e34922c089f25621cc50348c246c438e358453c11e678b71969984ac61495710408fa13e4bc891220fa3884089120cbb2a430a8391b11b4bc15e2ed194b49585a5851030cf41c2ed2f464958264af19a8984658543c46c0ca34a3213d35c6793254ad6081b5223640d1b1c6d4a5a4bc959132a46141a52d5a40fa3024c95223d1916f5c45c5512b2a781c672932618c4a1a8088683152b26423d4310d53c0cb4ac4e4959ee21e898cf09ea1e479520d286ac224e4ac8d90f0694641522366792f0a93dd250a943c25e8990f2c225650c8998a9cae222646486aa20995443491238853d1b21e2564f487ac223220ec08c0a5692854a8a12720eb090f6bc0bb31d13063a4a8d8f721eb88a292567430c4187b93e43c8f0a2ac25c50d0bb09797633d195448112506910f4bc92aba3021ee2ed252044f5612a2071a564bd5d2c249d3912b23643ca89ca302644b090f4b4394205135143140c234a5a20e43d6325e08f585451635450d284226979331074ac2a428c87126274698b502ca5661862a7a0e2106518872ed0f14521e4f51b062a5a4e49e886a1e9387194327225a584ac95143453c3152b43c5789396a21e698cb3dc43c514274c525a8988988999641c8f16749c8d99e488658978af27e10e19a47a1e8989f9c63ac7b8228e541c0c55142b90d10e879471d64fc54c122968af19a5450d3dc83a562ce087515612862ce9ea3680a120979c69c92d1594cc2a5010d7125624b495146c0e331c6788f0bb35c810892a51911949c28a6b8a129e4050f08c9862ec464879375442ed45112186ac925434f1))
(k 9 20 0x728eb4f4a199d2f2048aba898aea1e19e72b2221e969250509ca308a284aca3b1250a1a15d5647112b20e50c5390212d10d08f395532640e310a9e9324355d464314958a70ab19e5f8a985bd134b444d4500e8b2204494714341131093dc910e296a3204ba2653c6b92225a40a7a4c8a15c43945c4930ab0910e319e7291b26e0e2ae9322124486b871986314811768c8a110909594320e3d509142a98e326e92aa21135c4bc93d0e52120c21941322c922b8a3225644ca14e41763151325a05fa4a3dc8d8e23d4a292d5c44b48109918a20411e5b89e8931c66387197e2ec24cc55c5192a44ac8c90d1452d24e4a109905a8e2ae81c51939450aa2322408424bb1132569c85daa209d46c87a7a206464a704249943c9e9193144e444d25071232a888133d713a45c45d8e323253ca185482ed3314738d1928a29e51c5482a571232998549c69284c85a9262ed3944c1d28780c299932898a2ad21474b559232868b19272b251421e92a1a464cf12d21a232b884c8a3ae2bca367885093d0bf0914e49e90f0b387a8488994f048850a269ea125458904c82bc991228487d44c2dd455641329684c8a74f5711645449e9990e21e444a3212625c538cf10a3a44508c94e2d622640ccf11953c8785c4c746c9902726395e27a5f8bb44c8785f8bb46d090af2063ac5194b2861ae23c5398e11e8788c94546c264e330ce51431394ac11e9e89e9564e5130cf46c2f234a8a08f12638c428d731c44c43d031c61c63d97e11e5b833c47a7215624d2d11b40cc52640c71768989b1c62f253d1b10943d2d1f4a90514c31a4a782968d9321032642fc2647946c46cc314f44d2d5e4748bca121791794b4515132564c9691d228a264c32861d22645da9e28a84ae2142c4842461a262ad5943501))))
(br 139
(br 103
(br 120
(k 7 9 0x5da761766b89d8bb43c43c4b57152c4645652d4cc3345f92d20224ab0a361d21d28795928a4b48ca462722442290d10220c5d9a623e17e5b5392020bb4bc574bf014932b8a4a25a296296388d625a2fca92b28c8448d933503)
(br 128
(k 8 16 0x65ad20a955d190a9232364bb13721a40ccc844d2f26e48c819caac89193b236849710395195149f93758423c6642ed0331c9b822c6c84ca963344dc796141a4e911444c9915e226428bb1163a4ab23e50c4656108f5142ed3709b1132ec6198e728358558a28d2658514b08d2898990898d2918478898bf132558c7286819529c84d8bb19630c36422c8d8b28182648b5c43645c46c9671ae228818bb26e46c591dc0819169c8a296149c22d2326e478bb09791225e30c9926e10a40c450f51a4ab0e90e91c4b48d726e8d9ca28616422c23ce522450d710a188a214818458b24c98e0ae2860e28d847a463489d88f1aeb8849da115e89863823d711ae2b8af40c35c5f89b26435d372a53d)
(k 9 16 0x9e90d0d34944ec22654847a769e89e9d20a944d3921a8c9451134242ec395090f710f424126114cb0d744c91a325488391310d089394b892d4244e4a91131132a4b91134944cc91818a349529c93b24650d7132c0bb2a44544c2a50d0a9394698b89868c8c23a56113714b0c343c5d89d82da5a818a29a68c8cd12d2763350909193632ca19ee2260d752c59d2d27a226929b20d344c6b9720d60d6b390d14525a89a120bb44ca785da1250c43c5d9961472acd91a67bac222613d43c6b84f079132898a3899a7a7b89785489713a2ed134951919ab8846487a4a4242a5610e50e520c15630d1b35c334ad0b713721265a1e9e9d24082ca8a4dc4782e9565489d1ca2049789b93e0b61744e8bf153226b89860e623c1754515209e22c549560e24fb2258432c7a89c9671ac59d13065ace8384e8a92366286591e0d328ac8a3e84816c8108f272449250409a623c23c3dcab32c2bc6b9869e91b13958c2c2698cb4dc1cc9293a748848bb1ca2a49286585752527a11eb08e530c50cbb56430c19119ca18339d223cc317640840a5e1a5190694e40d2174479592c24dd3d04e95e5645585dac20e9204c34942a423cab4e58109d9564bca984ed3d286b090911913d584a1a725157136491)))
(br 91
(k 9 17 0x2e4f71a46c83953d063a7a2ec72829ce52e43dc3dce536539684869910849a647c684d91090d25dad227a5157104e9390479962fcf72a43143aca90f52127297205b4247294210f05d8d29c88c91328a4f57135c142729a60cb1ca308d313e196549ee564d95841dc188349ca494869d20698f75852b15941c8f88789b96921e302698619ae7486b8eb08f21eacac22c22c2728bb0f743c43d590eb5a50911f04ea76b0ae29e90d0c08508894f5090595c4c883649ea1221c365130899b27bac20ca548605092e52d0bb08b1ee3ace92c29283ac659ee1062e474874a7a698549ae14b35c34c87a7a0e626cb19ee13e758d614f256698cb08335c7590e18a2564ccf71b27b9070d935c1acd3514438968969b22ed130f743c35c878eb1473dc5da4a152ac8275333a56111309689f44c26d093dc21c4e92d3ac2ba8989e9d64ed2513329627a879aeb8a3240811b30c4ed534f44349f92744cd7017346d3b35d3d2466586b830c899ae9e8cb46432d590cb0c716472897847c8b0ab2bc514bb44cd74e45c4515190638bf1968991f0549569585093628a54cbb4e48691b08f2564ec8d92315359c31c990b218e508919d29e9ee80859cd91d24345088908947c4e88c84648b15d4e4d325a0d6232698cd1d24948121a838bf08105da266990d30c878968830b8a5a46457a26176998458bb30c8d827d2d102698618ab0cd2365d86c8af1193145da2617627c2e51f34d2510f0af2eca59331a62262323a57111357458c439134ec8b4e4d70671ae2322249c8a92ec1d2a38409a65380bb205194b44650d2c23a45485dab24e5333acf1)
(k 9 19 0x181040c6450724559364b09711911b229643c564409b2c0843c23ceb425610c0ad256414e4098f584e92e29e90d0b08b08764fc20e4890d23eac81c487a565845fae284a8a0811328488384085fa1a41c9ea12394910b09025086c9729681d64ece906ba5a2744ca263d5710d90d9575691712d28694510d096a1a83943564f105c443d2f24e6b8c72b212f5c446d690e524eaca069e90d4042b22bc6392b1032564ca02142848b9125066a4a4bc5f9433c44bd2b23e08b3c45391f18a748206929e2488458c74f55d2c20b69e24f4a105f9e27485908a14527a6c8929e2c78364450d33a5610e91e2b18710eb4257105d8af0f213663a021c45c838ae272a721721b211e2c2af90f10f4f429c478c747c6b072a963c92f16118a749021c414e408a99b2079204c721a10f35c40ac24241c4e95c40b64f88f1d228a11e2c88f21e27cd914e1ae9e8bb23e4085155d56423ca28ab1024cb2214528e47c9e94e32206a409b2274e50bf25e3a50d08f1ae27cac86c93d3a43645d0992fc86b021ae2fc29cab11e17e4949d2c24357124451423c23c8188998e2ecd72b2728a5ae2808899252722c6978d310f09f11e898a187712e2746989f4bc3888a09f34c4581a4c509c8d26c871574e9035cd944c5d85d92f25a12f5c54b1ac50d5909f25e74897a1e4089686b8d34bd0d09995d40cbf3c519)))
(br 103
(br 151
(k 9 15 0x3957324a3d45fa1e29e7b843c43c813a4549035a46c872a7a21a968206539b21b27289e93f4243957124425a8991b08143c718a983a9562044e82649138d91096902d082650f1521367b8409c66390d46444c879451c631c81a722761a62329c95e4c8bb0bb18674a263dc232899231372ec2ec4c9d283871861a963650f14f0bb59d090e32869f86982e455a4a44ca19b281aa221e09d8ceae94524a4b5071253d4ac93b23653ca1892aa25155d40c25a81939232b88878d72869f8b484f8c3132ac8b48bb28e928a3896a0e5c5191ae0674944e93f2364ec5c54543d0d10f21a4b42d5192a4f10d913d1dc849034b4514791c636429c4ca7a27a4b43c8626389693e464264ac85d8c34e47191b07d11e2d4538994b41329e93940c4e49f93e2c8cc88190f0d746d3d0a7186b48265592d2718b585653d30c25d6929ea284c9375441568992317618e28d6b05596a5ad0318618e8fa7218e2d623c3e8a72ac44cc315309e15e31d3908f49ce30992a68da321462ec618ab424e504caf229e0e32641e4975e4448e90a75a45da8a14eac8a28e930c25a87a12868c485e5132644fc818c58cc9872651323e9c90d0c70b54e51917920618e71a8a199434a99671895a48c97153c5ac194b54f422696887a724f444d3b11346d092a501)
(k 9 17 0x43c23c65a2609f44ce329e2e2514122719528fa1213e5c82acf70d311b32d0f3a47885c4424ab3dc4e42f254a12718a7a7a808928a909f15a5744482ae71a72152b0855a7e515091472725c8e22862a4d9059d3b27e51509322226b88898e32a4584464f72e42c2b38b0a865c4d92044e4b393d1792125641a4ad8bb4e42724c9594645914f2122261762aea9a122d53927a5489e8e35c430e9c85e4a7936898ab2b22869ea7e8084e4cd10238c3145395943cf131c09d584811072b25c4879e22e49688792d0225072ec4cc565450a90a32052d1d287ac264413a74ae284884855ca1a1eb885d95621e3a4f15442b2a38619d22fc564e32e28c8898ada1e28d014345146c8618b8861a2649d3d0c3514514a79d228c5a95913216a48a0e15271b028c92d0c74e424443c7189151438d3942459c27c698449c6132488f74644b42751928a2ce9b9433642244585da122443889918674aa23325ac59d4f15950c564c31073a4132838cc88f1991c66393756c212718d227e2122b674a0e558b59ee9c8718cca9e2c6b7871aa630c5e51b4b431c57829663932838559ee46c52c1e52704794338c915645ac244c34f51921a809ca1270fa3225c44ed5110728c5f9328c8a98d91192ac63a7213b24e8c95215615318647a7a08f4f4c72a22a696841d3d2f28d846d3d2965442ad392768c90d4044948f8d91024f45449ca325c8224a31060b941c4e449d1928c8f0bb11628d1f14e159434cd3c503))
(k 8 15 0xd91d24649f4ac25e43c9b12b29c8c887a7a47cc709e84ed613649c85150928414250cd93c42650131d070a717e4bc4f93f10731c2e2849511328790143444c26cd93942564f99621a2fc1194351f05da5629c5fa124049f08694547c9e88f95e2fc939ca176404a189d1010a14f44094e639d611613f494ae88ca1a1b29693d15611627a464c72a24cb2a08f2ac23c639327289f863aba3948089ea564353b095a264f44352f10f2327281e24fa1e9f84897e10927c52c97a1a21272a3e0a14e44e4d927a0e23c5190cd4242650131d7138c1e28c85c8729d21b2488f12ac66ab297a0e4ac4651f21e1e2638af17e4c878a722a24342ace54041221ca4ca323643a539047a7a1ca9ca022324089c9e2af84044fa0e4ac49caf18e20e87a760c723e5448c8bf264489390bf08694547c9317629ce910f3644bcf15c503)))))))
(br 121
(br 120
(k 9 20 0x8195298823e819134c55d08b4348b97d08faba152ce90d46418629d0d07126228e8c90217e22647c7d2a446453c43a3e44c8b4b42ba8c9271330a711655d1f574998c34c50311936c27462a7e133575172022620c3a628f88fa4644c116cea2e4fd5d2029c857a4208b09545cd927e13f14e9898a09c92a2a4c52bc8c84085f93127e5493a4040af1a50119e29c45a42b684c45c48ba32232629021021889bb320539223a8578924a88989923e2dc47c8b14f33c4653311345ca91171172668f9b20ea90a5ad2813a5f853a6e38d0d0e344c6a42fc9947c47cd90819160fa9f8ae9861162064b4c343447c27461a1e998bd94b2ba0bf40cb91b236ca74c42629b89f85ca8e86885a260ea8f84dc42cbf0e48991f0ea1c5794842424eca38915b48689940444c4084dc91a062cc7187110298aa2096ae22443487228e8681322450d0bb48433c954b47519d57424ea98ae94745c51d0d152628b6a028cb2a17947c36c19e47c858bf53ca908f90b17e81aba093a9e30d0b2ae9fa620b3152968db13f575130b50652746785c8c316a5846915290817e899614b4a1a2e262809510912a60cf2cc8108136c3155d045c7d314a90a9a3e33c80847c81186a8a0619e2a45ca428caea1134fc19b405392a68f88f88094719e90a6e29e47c4e54311f19e365370cf4352313723e9985c93918a3652711f54456ca1854cbf19e9b8af23e18a47d27465851032a65e45e52d0a721625e678e30a912245c459768688b93f06948c29d2f1860915dc45c9f127116a98c346425445c97a1a9c8245191330bf45ca94b4c5117048a722651f24e1228ca0213745c968b98e347c2dd1336545)
(br 128
(k 8 14 0x45c8c823c9ba065a8db1451f415e2ac8b11f11eca85f8cd0cb19a45a2e14e99819ea99165f4b51610772ac5d8fa9086783ba8a19e5148b29e0d2515171212d50d0af14e0cf22c6696e15e5f92a26630c2c82ca460a88b28184dcbf45c6797d40c2152f0f222c4f5175c42145f8af0f26da321032fc48cdb22e31445cc34e445c5144ba3e48d0d0b707921a5788190d28c952644bc2325991f186a986d92a26209f2743153748c0a74dc2553316ac2a321335151f40c2269ea7e26e5144a84f85f91f54c4a8479cec285d85f8a29962ec618b28ca2e13914557c1ce9cae64fc22e62a6e8f93106312e97923434910a99661234c42551f40ca28618951161864dc5799a2dd170af22e0a28d227c9f953614454e4d9)
(br 108
(k 9 17 0x40d3d47c9784c87d48c1728794b15e172574878cf40c574ef49444c4f5233942c28b9710954fc818149520a764471aba10f54c1ec8992f3bc25e9195324e2e66190f40c25454c6909d30c3352f45c49c265130c345c919ca9e8ae83b83b91e53c2084595232226e598a919444a0658425e50ca2b2205d2258127a8b82a4519133146688199e2ac5785497677a4a4880fa449ca16618621e9f92a14f4fca90bb18a7786183d89f12530ccb45c24e478619c6729229685b88f06545ca788788b90f14f3dc5d8cf44c1768b91321e9b8629deb081f51711744c8906193328a49d9147c544116a99231ca4bd910b925e13f2465ca3e8184c91249cb083d8a99160cf394c344c2cce716e1ec5c82288f5dc2cc4387711ea9b221ee1a62e51f0b948c4cd37604d48878ef0a724ea18a99661debb88f5845c52f181225174f420cc885d90f5841864dd0f15f5140d65ca9619652c8795312ec892718118a5d8668b96844f452c93a1618aa98c312d2ed6145c45c44c58d372ec998c3a1e7785d85d87398a448a29662e661829c0f29192f39c1ad0f08533d510a89064397281a4a408618b32c24dc5c897a7e5742a65982452f24e579ca172678b730c1c6a995215e30c8b44c12e3e90f3bc28ea9889aba9282e50f071a1e4dc558a73bd230ae9de25438d711374fd1f0a598b54c5da1626e2665d89191f314122538e72ac47cc311f186a988785189190647c4943e88b1455d07d2a4b940d31)
(br 92
(k 9 16 0xc50a9a4a08949462a0627e40cf51caa88898719521ca8688984bca739430cb31331ca81a7a152ba82ea18b6223e40d5d4943bc7288f8c31168990b08324681834c17e5da6681a4a17686872913216baaa210f21a9d84cd0f40c30d2719949424672913186ab8a793317e494a909f97e8f93a1022a440cbb31531030c4c88b39432879544869174bc7290d544c31ee16a71857d511511a62a5332ec2ec5a8a933c1a640c3d1ca449020b71ce19d5107d1e49d0f710e34c9888190d544c50821031de9e98521a2a4575a913a38831481585190d30c31462ec771570f739c85829cb747c2150303110a9297e3d423c0fa8c9431034348f8b70a3494bf14e10a2a48b0929ee3945393b26622cbb0398bb47c22c4bcef4ec2d84791740c47cf534c890cf11f2ec2d5570cf17e14e9285f9ca4284290b24c2a68f93b14e30d7308687290a5f842986738428d30852ec5384298617667a0616a33c33c8b0d317661840c8529cf554425c25d0302d503216b685aaea1d640c9789729cbf13723e50d1708719e0872fc5994e9283488522c0854cc8b842865494bf0f622e3897614e24c25c5391740c2ec77a3e2067a9a611e2cc459571de47c5d85aa0625c8688c8e623240c9f0ab93e25e818ef2fcc327521)
(k 9 18 0x21eb8834953034aae388fa1064085147133c574ba81e4e70490671f4f719e4098a12d3dc2e24093a928478692441027b87b99e040b025751f0913dc4ed470a19ee47d710f75843dc8fa626291613333c1c4bf0bf45c3dc27d17315a103286b11e27c34916274998710cf1f57916a1524f45989e90d30c4f45499e04288a1945383d0f2618cf08b13a62839cc52a427429c6984e8a93dcc50ea18a5b81ad3d073274628a330c1869e89d18a67b024082cc5f98a204c517e2bcf706296636ccf0a297e4986287386933c33cc31ac18ac894e0c3164214e50593148687225a25a574c527a39455c4b4db2063bc174e512f435715e40329de08719503165710c898a868e524e4e8d2862a5a43443472aba3a814e4e9860b2274bf09d08130ccf0c313a13a678bf1d4152574bf1de39c678ae9861ca3aaf203993a2c8750e32a4144813158124411f30c5fa06246ae89d9661661d69b88fa66a989988fa76778739231027285f8818bf39c3bc86986186728578c523e21a4e88f9eea9b3a2e215330d9528a19e72872a1a968739530a730c728d306994e39c7b90242828c5a8d33bc428428cf3944ec968e536c47d5d4bd512640592fc2bccf1443884589d3142440ca628f717633c3153706787a4091617633c7d0812d42d4712a4890f507d07d2fd250f72d423c5b847cb742c5789f0b52fc47c4599a1ea3dc1f52d0558fa5783b916434bb224334224cb24c08b10a194b508b4b48933c1ea5d89987aa2e4348963444c22c4dca3a4a1ce8b90b32c11f16e7aa2e2a69297e11e2cccf27521)))))
(br 133
(br 144
(k 9 17 0x226c28bb11f51c4b5612860ab51c4f8275472ec1ce4f8bb31d250eb16a28c458970c72dc2756333c7b9471d61ce5185b92e34c830ab91651c51c9f07740cc3131097131214cf25a266558558c70ab2fc97a8e20e1dc33c9b0ab28cc32ecb91250eb1a628c5a8458c28b92d48920c2c21165c9122743dcc527c2d25f52518a19e53c5c8ab23ec29764081128491731c988db0b933c13a8b96e11e5a83d8892fc33c40cdb13b32c9798a1561961565f91217e4e89693b0e72acc520c0f75747d0f70f72244c42ac5fa8e4ea4a0979ee449312d447c4eca199e45834a122f228eca8a3a4a969765484d91321253c2e5430d341ce50ab12732c738b708f2fc1164244eaea1ce5a814eb690931c5ab2a2a81f4ab16a35850c5a93b6542ae9f85aa76c28bb0fa868668978a731c50c9796a2ed7d40413e2fc13a618bf40471061a024181364e9851c4bb09d11622e6295225a2742746793e146274bb038a5a194c52e4f1)
(br 152
(k 8 14 0x14717e19e34d031661ee39ca90e712f2ac50c9787133cbb04098e08533d030b727a54a1e07108b2a4cf10227e47d5f0c54ec33c7392d4349f0ab0ab40c11e6198e116a98b7186878e31562061c65986210327c38cb317f21e638a215631cbb0bb0e330c915742ac43cae93f22c9985d88f9ce57c5d42099e3e85d8a2176489526c87383656311f51c878ba9a53142a53d4fc32c6789336c43c558e70e74ed033a412a8188f8628a19b21c45ca066785d90f2cc21e254d9172638a788193638c7a9020d2574db0db0459b240ca799e4b4998b52a428e9389b93f0c751d2d02acc519e8194f276e2a1a788388538f231c29e458c3364348cc829e81afad28f513f2063d471aea31c590a99229e840d9543501)
(br 146
(k 8 13 0xc71644f44dd5d286449020d22a65155136c31ca912d27632c2ecdb027c87aa66386783d36ca95842fe739221660cf18648aba31c176c88e31965486585d916b085d99e58d091165d8a196345c18e55a8e16e87b024f8c71c621e4883294f2ec33c818e318eb182ed170ea54c81912c89a906188799eb38c516614b2c64cc8799ea9ac2409b218117643c106b1861a1e51c5da2e18ea9867aa20a32ec4fa06409721031b69b84589d09d33c5fcc52ec1067b91758c2ed3d075a2ea386c90343c2248188188921ac888195321aa786289d2fc45d3d24420621eae8c5b0a36c2ed0d605a10db1852ba818679634342a636d870bb51497861a064f8558e70cb36d471032ba36d0f544e9)
(k 9 17 0x30258433c17693ace196b094316b22645d3709911255c5f92f2868fa0212214e4ea462464dc8089b9012649daa22a4544b9058c97af2314245011168f89788fa024dd17031d010e41a4c549c244a88c318a918978629525d9e21ee22651cada464ec87817672a469b90115f2c250c0c7365014dc44d3b45c1b2809374bc45ca8901080a7e12e63b0a2a440a3e8489382cc43d332ae8b812a489962ceab8599ca93ac24bc1ca89aa22a28f861c59887a2e394b090221e99b020c393732cc09330cb2069192f204204478659574dc49ca2a1e2c29992f1031b654c9fa464885591747c5741c52310324648861a3ea89d21d20c745c1a4ab9221464c92a0d21e431c8b8b32552718914725461a4620639c48d5314536c514618e745c36c738678e72cc81a6e24e4bce305391710349c40d23224c716425c25c5999e18640c7393749c1865152715648ccb0c32d44bc938852dc052449760e749c2252f246639ca8088b96127e40c615510d3394b94f413d36ca906c9ea22611727c939b2b18d288b8b336462976176226b197218607d44d1739416726e62cadb4a848b943c8121a16612a1372556145c2ec6595254c514b197f2f227e1c62a53f5850f16149c34ab08bb28e8ba7a27aad8a28a92a68f85da6e848b09ca43491043cd2a7a06950f2a53d584816042442451f11317e22e8391f2ec20431440854976458950814cc538c327c4dc2a45ba3ea3893883a8e2ec2ed1366433c122348a911662833c5f9320e4548b184fd632766185fa8e4eb2a1525da1a7885d9531322d6458c31e240c6d90d5452d))))
(br 115
(br 139
(k 9 18 0x6745fc87a7a58c7281127ba1e29c2ae43c19c7b9729e97620630c91943394b187293a8c84e9d21761334644653b21ab198a0713a49992d0cb4f4494c510f06593a24c2750f2a43bcbb06593a13a5f8c33a430c604c518e33c0c3394994f45d86389d98a18a5d82753b33c2765d8c54f4a9205195c4166212394879769e9372660b31d23953d5c420622d0f0672ed250b34b4d902bcc51263dce94e42a64341cc6193ab8854c3dc8f1769990d1752758109d9636045d90f1ca44874937171275251815145c44e8bb112968c28c54e44e44ec55953139515910a797630c9ba5a6c8a28a2a1a1b250ca793921ac886145d93a8ca124883ac21430ac6a761ecbb083176b187b9ca4e899810a5ca6650cbb0cf212b784e98a13b2c65d85da662fe65a3e44832c9f0409ee0f5275332ec47c4b44f8bb464c527254a420cb47c47cc2a6620ea1899a6e59c6dad632ca98c31672d6819572864ec4e8d912e254c30c33945a8998c32fc36cc70448d6164599769789f96f48c17e4e88f10331c45a4e9e8658c7057a6e132638b2156196b99ca17630a639b20b224472a8a1ca1ca5153d30d390c298e09d40c3984897623c40cc72e22c84e8448912ac224c73942ac6284498e1225d92a0c740c658bb25c28a5f49504ea8618e3c9ca3029e9868c830c5fa8a137514bb09132c91a1a23e17e32d732ce15ea188f48501)
(br 145
(br 103
(k 8 15 0x4b44954528e2ec4e8914658127208c9252049c93d604e909127a1ca838a2a12166819b2084a4a4f455c448914649cb02388a28a282ed254249d18a4b454d3d27208b0cb2a45d84ca064e840a7a1322a4c54645149c94308b1d29e9b2b884949928a394448a38e54641467794505927443d0d08b2ec2753f3a42d45d9720991728c90209ea06514849663bc424e5365511031522fc18e40cb31366c89123e2a286854a323a5310c30c351c9986288696a5484dc894244e4a7484139664464952626388493f5c41c69e9372724248c96609931c47a0618e4649e8b6957122479ca16a4dca1a4214748440d8543501)
(k 9 16 0x2053d0c32746c9455e440a120fa18e81a621c49c8a9030c91424a893d4641665d88f0bb51440cc51023dc424a29b224a869d213d365011066c9123a48136481544a2a1e4345c8434a2aa28485ca7209d19aa88419473a4710c51b21de43d2525a18a9c8e52442ba2455110227a0af6555151c126a89ca8c818e4a86189bb2a81a7a4643149c85909398e36d3d12ac289e90916f30c9c9ca43501040a7a51453c879d209d494968d942447c538e94349c840c33a8e0eb54c6684e97e4887b94628e9e8619ca8c84f4c713d36c4f5030c33941cd090af36486a02b89322129088c859a1239427a879091811ca8c90214e51496881891494d90d94e417658c449023883bce90db28a4fd091ca2065c840972818e515e424668c5365510bb4845b4255190639329e865a42365011451224645c84ea121761b64fd090bb335510a19769082ed210b54f5010bb20262824a5c90212a0672e48154472901365950848e52746c8e313d13d28a7492d21227a39519272c089e8e22064e42ed0f14542458d1910910272aa2143465210c28e54645bc31c72b3e9e89e9b24850160c2742444ea1219a9e8c50cd18e3148493227a28a749522126c88c92f1b250c84a024857121c28a54840d3d3a46284949e9d21528c8c5044a3224a4649d0c317674b0227a5c90210321e9e9a916f6443bc81a4a4b4d9099186145081494c53a4494d92720db1ca2ec9d1b2849221761864e8a3264728489768c92d27a1664fc8192d3642069e90d2e43953917127a3bc2e58505d8c314ea2a1a21a53d0327e74aa213d574545190b91b21b29b93d40c7190d4c427c5788494e13a998f718a9086d853d7d1ca4e8c289538c9e86c8c54dc3150d4053b))
(br 151
(k 9 20 0x25c599322dc5d8c727462a322e212a4350928a2a44349382fc594cc678e6849030a32ec9d1092241533ac99314911724e443c8f8275092442ec274914341713149146447d390bb23e9e9d2059cc36450f10f0bb109575250c347c913644644342ed3d0548e92751908c93a48ae24e45c825a5144cc7ba4a1222ed1f0b343d712749ea1238836ca28a796639417687a7a84824a5750f1de5993f12a41c14e4ec61a1e8189e9ca6c93910947c1eeb895d1761ee6d9470518971c64887185ca665d9de1b68785c8993951954443c1c627e394b943c488e91de40cc30f70cf43ca708197229c7196a4948691f4c44cc3dc5792d19519527633c9d1ca3dc2d461a5a314b92ec286206ca9762a5470928a72662741a5190691254cd790e2544bb4242253948443447c4247717e26c71a8a41ca89310e54f412219e4c8c339418e9392a8c830cc71662648c8818c71645c4db09115310931c364e34f49892a11e2064e9ca0c31ca9ea8a0c35150d43c17640ca71032d436c7d48501)
(br 157
(k 9 18 0x4941229291229e87887a7a25a9b9510bb107122929b224a9c8e9040a4a24a83a660773149ea62404204868c513d4f451ac651c4f4e521e27a998910e32a64ccc56044cc6784dc951336146150d1ca83aa20be9534cc8693ab889b859851cc519ea78a7186409250869322a5710879525447284c9531c6b8a6615b3143a4629454cc314e3059a664dd510c52249140c047a5a54a062a69ea6228a4fca98719b619672937405190bb10d404628ef0678c30cf29d03103314b90a7a0654853d0320299a4202ec894252104897633c424894344ccb909d3a44844849993a8c88c98a04355b27e65a720e532d1911950c9b92140440c166848809254349138c494d90364b33953d49c2325d88ca1e21e6c830d191b2488244c30c33a45c8748bb172a88176a88b309d30d3d42430c5c49d4944cc2c65c53d2ec929b277843cef4c454417232c5493a2e2514c54646c9392629f813a1329e9454246c90221e9898e116112092abe449332325da121865ca4216d464989211454fd0109d2c61522122d4894841769098a1d2424910e9232485710678b51663143a4cb05d9d2265396145c9215445145d8a2922225014351f)
(k 8 14 0x1961274cc49d092866d88f9333ac4845a927266819123ac61916604484b52a4a893113320674814347d794244948f9d2b8830d432663028197218638c819b228824275890a8624e46461a661193dc839b618681abe808404849d636c2628f91927e7188f8e34dc0fa49d192129988f88c93927e4dca5a4221296899a4a8382e461a324fc9c93d26216a2a52d0ef49d032ac05f31c9b0e90b52a4cb087986519330cb2ac43427a8495249c49d010ef2445c9c62120519513bc659434cd1921a266909762662e441d2120223238c45a4e2868785d9011212a50d40ccf09287ba660e2245034649c91f10f1528488f9b20c725a878408ef1d236443c8f98e9290310721e47c4dd0304ea0699a32c08868718db43c36d3710f4cc818718998a297f5eca793740c25a8187b94f286999b626692a32286146434e347d5124e0a1899a06618c726e38c6da3220624e8ca1e4e453ca1a1a10d3ad1f40499)))))
(br 109
(br 139
(k 8 15 0x48a7a8080b248a7a224389d230a86854a4220278925062ae21124f50f0913944cd210c54e43dc9c8869192449e8b98c566567584a2a7a3d44f4a2a869985da4284840829d3919e2746289ea32489d209d232999e216128a4dd3d21a48c1ec264c70918d20d2998f52542ac9b88f3944dc9988a8c89b86b13d5cc2aca28c299a99a722fa5cd21405770a919128a13d156435914b44f423d714649108c89da7ab890219e2de9e9d213a2252112d2324e44e9e213d2545d499b3e10a4f44ecbb17e4e4e509e95627a639371e22de4cd7d14b5d5730b69ca86850c892fa9089e94319f40d4511929e1ca4c93d1d21ca4890d25d014bc244a28728b3a8a808e925a4940bb2049109ca4624481a0211e74a7a13d29c48897a020bb51c8098a8c92110108082bd0150c7148425e808bb464f113927a1ca314e923227a17684a8a2124e83aa4213a12250d451e2485014ccc3)
(br 145
(k 9 19 0x1031d4122c0903276a88811522ec5cc9d8a90578f60912bd530a730d814f42a25c4993140912d43e8f52a44bd5122449c6385495133c7b8bb1c41162d54718a1ea4ec5a9ee4cd211710978e2a88a18c55142e238a5a15e8c8a78ba88117d545190bb2325449daba0d246497a1a19e196a8a4a0ee32d450a1aae2ea1c53b0cf04f93a43d3b31a4089d94328a54d7314532d612243d438844a4225a32c9da4a50c7aae20d21ea50c815843d5211615149d069314a912d0e328a8986599d2768c857a8628e28ea2a1a2322bd512450908928619e18a50ce30cb18a83922089395510714943152127a9c8998629164945aa620a2a1e53c9b90d1dc8389890933c41ca718a4cc29c53cc0971262a382cccf0712ec62aa24cc2353d0c51de61a7609d27a53c5a85726687887912314539960539312fd3d10717e29c27d472ec4dc8788f4cc1228384e97e62a067482bc63a8e2445d849d030bca8e20cbb1d430c9993a2322f223d0321e6785484ea5a5149c84ea1e15e8c9c613b46481857a1a43c9c92d2ea176a2aa2788b681e467b4a4a84c81862c95e13f53c654c340d9904c8b27aa7a0c326434ae25d413229c99a7ac2863881a7a2243e93313f266a79ca10a10a61429c3e94f2258107a92a3c8619332a27286782c88f29ca784a91639441cc3244254489e28c840ca194e10331c5d8fa3c4bc9331869084bce52ea2fab88b9b0a2ea90a122420d2748a78c30a72547292298830aa7909224988c313224240d9543501)
(br 157
(k 9 19 0x9390f0b09714f5250bb1ca90939262242808459e219e40c22c244c54641122451309733c5ba2699899a1e848939252627485d889a6678896a0e10d3c4849c6086a42448913dc4cc3c53125a2668492154414e8c87ba4222699a0226626629e6288b16a8c84351910d2321228994f4b444d2142421e5d8b309d2a25a9e20c546451d273a45ac8990d2664850106589991221a908c509d11238a123a5256fc9f09e8911e24352d1d22269883a8694642a474a4a40422480903485890e325a4f47b90721e49c5bc16a879074f4a88c546499899a42242808b782cd0f4f48c8f72a2404909330ef2869390742422641d091d24849ca4aa982045d5510b899e31c539ca4c8b893d119544e92722ce1675c4a7a6628653c489ee28a54d3d11329ea8a1223229c8692521e98811277a129083e8a7a1a0fa878434cf09f99e898b3264908a740423c43d330ef28a33c5a8c71f4809e29782ed2d21e25a8684889ea1e99843d3d21a939251511511c624e6293213231c718719ca5c53d46458462a724c443c38c86847a1e51c5ba2641d0115104b9c62ec2ec9caa28990324e232878978bb434809e20ef1314cc809e29088988c9de41c86897a4a161315273a4c3)
(k 9 17 0x9ea023c41d2b885d9394047893d44c3c443ce91ee9883149127a1ca5c50126220278a3216a2a4778f148443c4044053d05da028c8f10c34c51314e3dc2668c9132623c4e317d2ea266232898899534253d1e24c42fa2e29ea269c889995434464849ee11290ae62624cca88b9a429295e10d3c430d0109ea1e848a882bc87ae284a4a30d011764944053913927a498a909320213a5b9d2202988ba8a2a1a1322d5393c44049c8e92623c4af0c31e24f44cd01215131091ee90aae18a12a8490d0c510f424a9099063a7a898388a9062a32488b7a2684ae221a49c0ee9994f44cf11711e2494878654f144d5113d171314a8a721ee3ac83a429682a413e71a267893127a49490827c9c9ee4f4545134241ca4e49ea128381ca2fc5b89d2644e4c318e89907242809ea21a27414f29c89a5a4c9392a218627a30d1314e09e8cf44c9914e9c81f4894850124a06921a788a7242495310e32621254cd2127a314a90a89862d4544bf13151c53893a7a21e808c53a503))))
(br 103
(br 145
(br 97
(k 8 18 0x338c71311272a62045c8f12cc50c4bcb309e9661324da2663a1e27a27632d134fc43c26287901102638b347c212879312324045ca1a09139411672a3212228a9f95d119395091014342028c90931c2648108112d434f10c72e4e30928408398815845ca7a879192123a4808f145c9084a8668d3204808f106c94328ab09192721b2808f131c204464911e2ae8514f12322a274a1a09d1c42ecb927215e80a4283813a604912a2b88498a30d34ece90930e94ec7a9e21193c531045a8e5c87489125a4c4e5069172909de0c72a69e89d18e598638fa0954c4a70ab32c839b20a75454525a1229289e902434664728639b2515390245712ba5147290d2644095146446459c8ca0e4c43bd5b1671dc59c6694e0ca599e207943ca38aea722ecb91672b60bb2e465a621728c90148503)
(br 151
(k 8 15 0x59c1643b859902a98b793911eb88599522723c4809192624947d1192724b509125434909a6729ea4e4a28aea622ae5a9210e54b453cb68aea6229e5aa0628e43d250b34254b09920221e266265711e221a80ae618e18e202869c6ab878877aa24852d26c44c395731b21e22e6a9878a1a8791f12d21a4844351f41c53c8f8b98b91b24047d24a819760d352c4d886826d5731ce304f936778a7a065380a33c55d0f5464749091f49090115d21a40c3707310a1722046704f4d91e2818ef244a70424549664888121a25a4f4868e9054ae28ca8e096a3e8190d3c42550109ea022ae4b481aa223c489ca4c8424b315e18e3bd472622265da4a2324044787a9de2028188094e2724051f0f544c1dce32d4ab)
(br 79
(k 8 16 0x6c8bb3dc8f8d306c9667782d8c5a3e2ed0310f32c434928b308115236561081161232494911b2b8886848a8a28a38aa22fa80a121722623c9666c8e91521527891357c9886c95e4cc43c599e20e22e6788d941cbb0b30772ec4185d8e6408638a31ca8390d23e45c7b976314364b30ec364818e932c465010851b22fc6286c95210a364c70d91e42eccb26c7d04e9192e42450909d3c43a88c9095448096a0960a7a06598c716c21e2585b34c12ce3136137364cb29c29c26e849c63a43392122e23c7b88783d28c3a4519de0811225d8e91e2404165210e928d071211c6658788789523645ca061d232c518a3a063d40d283a020b93d4f70b93bc21ce34648b)
(k 9 17 0x988e921212a26281824ebe93d4649f93926272a022628689888917227a6c9092041b2408ef0ef21a4a88491927a9f86c952b08b084a8ea21a8089d3c442429d011e2908988aea7a404868819390af1669890121a538394d95149084350753c4c4a285753140c5750d1f426227653a06998748ef2069283654512216640901242848ae82e478a62204d91d24048685da7a395391522e4405211e227a6c90d45c3a4a8a4a0fa20234a1212254440d311173c42a5211170e94f50121230a8689ea4a4587889e9d22061966ca620af4f5012122129290d1031023bd2129dad1392121229284050310125477880a1a2029094e1b25449290d2723a42e53109d3c43c52112121a80916c491a0c728c3647a92d44c43c8c96618e55ce30b312623e2cc7310e166419030b31dc15e8392d38c244638819ca20c8091ead828cf508098eb987a9251b2878879a60d943c848f12423952d10910f2022028c93124a719172661cd5726c5a83e83949313623c690e61e24853904c8d21321f45a90a28d010bf11e48851869212264831072122025a823c912643e84c50120c25444cb324240c5f5011529c8489011d24c4909ca2b95609d1b23c499892aa24f480a1e0b31ca4188495e7b84cd5711f28d032ec21c1dc2dc8315b2a24d8488d91023a4b31e227a80a1e53c49c8f26e1275cc404f523e55c23c57a068383d45995b43c18a81a0e1a68fa2e1d228c286b382fa7a4c48c96623c39490a0e2624648395b1dc2cc6c8988ee23d373dc26e31c9924e21c10d15c99202ab84f5190f54045d0e510131d0705723ce322d53))))
(br 151
(k 9 18 0x9e9091091733a4928b943c494245173bc495510136a9a1e3bd2d4642e52123e23e09d4b51924239459896a2e25a87856c998e61ac25d4307d24c8784cd0f10f424b303995b1dcf70559de26e8b90d41d3b2ec2045cc18c9b0f52e635a8627a9d89e9432020734ecb3aa64ccc588ca965987894b2fc1e22ed3318e232a18a1a42435070731464ec638788912665d8399ea7798608b922849211723c421a4c50f1e24843c49690d3bc9315314b286494a78bb45c9884c49b24a879b22322963952d242838b99072421e28b95e04f9de395192722e2928a38e541c20459ca1aa24c45ca1e7a87892118e43430ca98a5a8e1e24f8bb286176999de8f831c5393743c4fc778e5544928a2a3e13743d311713c4425210bb21e868479ee1213bc8f8a71250e94f48c9215c478a2e9d9a609315e848a9a3e33296854a3216630cd90b982cc731532452d1ea4c847c8c8a2a5a488275192050927218a1a64cc87a4a4649c9d228a3d4a793d061a8a489393657109d89e9ea728b91393a44e484a7e27a494ef08146411e30cd915310f364b305d9b277a5aa885757315e0c713a9d89115e618b989b18621e9e9b22765a877a3e988a99170931ea21e4e4d923e6393f1454343d4b54051310d1220f52762e6b193f44c43527086ad687a022049882757127a2e296952262464b911921e4fc28e2a5191224c4939de21e4b480a1a789c609d28e2ec9c90f4c42d4a921a0b506b0b65c93e1862d4bb14e908911321223225448f9561229d90f1762962cc328810b3b162baa999954454a4a2e29c8394c329e4942e4be92724a394a711f5d53136443c32254881272322aea3e2f2909430ce28c4b891574408a929e1565392118649cbe8a3a1e9888f83aa8e2ed0d3c42620f2ba92a5c44e4e50224e54e56d0b591724e559531c69e843d3d0c344c8f89ea2ea289c84ca8a8681e4b522e30d2140503)
(k 9 16 0xe9032ce94f4910953c4245090a91e29082ed371e21564dc78a7280880a1a1724f525083a6e47c4d892933039a6683899a1e658b892123e1564fd010a2a3e9c862a5a11956c6ca4a8183653920640486880a4249426665a7a4689c92111f26e21252d2d1e2133615390714846910f4f4d30819a656c5589b12552c20e4f4bb2069984e50314324436533202598a18408b34cc819962baee10612e2bd030b71cc2065d9162762428393324c23e1ca2bd0740c7785da76558a794317e47c4cc8191f41cd310124220c4048b23c34c9b0d92021a62669b8bb4f447d0321a494585212344e44689ea6e26e8c874a4a08f2452d09d4851307792150c3c480880a422022fcbb40c2ac8388f0c51722ec83242898ab9362764e45d9012cc3bc2e4bf10f4dc40d4323e3c4839a62baa62861211e2629de23e5f8879961a64d88792715e50c808f72cc3bc8784ed0934c789072ec2ec4650925a1764d92109c9b23c45c96621265a661ea28a8092d0548e23a4808fa2025a85a90119648880a428984089985d97251d2112228a31d0109c85ca5a2751f2660e2809e229612a9c9b28193e21227a8c8e913d07292d20e47d9124a12a3d48992520eb09b20ea1329e8bb13a8c834d193a48162d3359c44d4511e0b343c4f5134243644793341ca1884a3e11e47c4b5074e443c52cae93d286c8a4a30213a4b4c0aa6302a297d2c23151909eaa623c558d93a491086a4e15d4cd1910d4b4f104a91928a39486a4e808b082ecb90f24646593a31484901484c3)))
(br 139
(k 9 21 0x2024947493d13936434c809e212109d404cb133226778919ee2661b27b966054a664e8f73ac1e24e8d934c9f0bb26643c7590923227a47c44cbb1b263863a421021525d8779d610243cb33dc2242325988fa0e4848134c1766c8eb0bb27420cd33c40d92cc5d9ee80aa62322741765484e9729089098a1d29e85d8d336423234cbb133272759e21ee80a5e0912e29e8758d3314122478b712e2fd5318e205710a73948693a27a5c96102064ea3e3ac9f1ca03593a3d8852ed212720ef25e5d88c92225a03590262a324e4654a2a1a0af4849c92d2ed47018a274812da8c9615c4838f52ba50c4645b44093a25a6284e84e9765ca42102a29394ccf1047d71274538c512d086a5ac89190a710f2cc8f8bb4f427ab08b8a324e82552d034a1a164673149124284810a7294e13b29c40c8f0b32049109c9612762bc4ba66206ad840a4a1222053d3142a65bc2453d272628b921a8f9d21256047485144789d41c8792229632243c48a7a27a32248a8a14e9ca060812464b50714343d610b99674e4a19611ea204f136448426495083ace1ca0e557d4510754c62ce918e9e8a2ab647c2549e97528a167244e51e28c8be96d48503404c3)
(k 9 19 0x72863a0607d31c59a266c86390221e2fc912420bb2dc63a3213f0bf38c9121e31d090d913d43c8fa0213a244ef07716e18a778d90c52fce902e4eb3941c4364809223c5030819b23c4c7151202908388911e27785e4808204bb48486a0e2b611e4590711f2ed0308f8e922cef19627a106808bb0e93bc3bcc53ac5157c40c4650d1470ef18e388a3a1a7887910218e41cd913104650d3c4910b221a388a3a420e521a488819b28086c838cd91de31d312423c8488969c684878902ca84b431d31364758638f140c3648104f90d25e8490321e364911193bd711d443ca38458b893323eb89de13a5150346423ce524428e1de1c6ae922255191cac0829c9d27a314810714e45c83bc913a413d38c8120e18e819b228a2cc47cef1710a751d031032e447c434a70ef314e91033645150f1034e42065788c9de72aa214e38c464ba94521a4e5510bca8e232998ea2746c9e217d1030d90d9654c74f599052cc74644bd035c44e49e90f2067290d4049908f8e538c12a7584e9ca5f84a98e24e2fc63a2614e51c4793f03ba5e5f8538751224041dcbf11e13257a3e14e4fc578bf49d0307492a4e42552109d20429c5da1a31d070a718a04e8ea29d190e33949917214e749de5582ec72857a7e13a639c611f15e869211ca13a639d614e8188991f16632cb9a1e0af40c9e8a393323e4f56710d2a24f55d10f23e6390141c2265c8988e527a7489e8e50ea8c8245191e24e9213bd3b)))))))))
(br 166
(br 76
(br 115
(br 128
(k 9 19 0x1064e83c8f709d4641f5392a40fa6d8a31d627a7189ea2e5789592f5144e475ab2859529693d2724648b88ba6e4bc1464d8254a93ac57a46054a467590b50c54ca189694348cdb09ca325149f93d26e71a1214538c518579566785783a81464649525a2752331c23448cc73950912b3acb31ea0b70db4bd0f09996e8f91910b45cd70e50b30531c616695a1a2e82564b45d22c3c92a21a5189789585198e4a8639ca38d2302ccc711e728518ea5b828d4908ba124a82c9554e403b89e8f9461c64b83992a22d0d28a3d4a107a93d2cc8c88ba0e1ca2ad2b1c65789e8849173948f8a4a5a4645c5450919b628d0d274c30a315238c49849a5e25e6d89594929e2e2848518a92068784ac5c4f52cc5587a946212638639ca2a51f4b4564166b79031c627448cc70c74ad0f21615e2ac6184acf52cc24cd745d3d17925623e22e9d93715322e9792d4242168f92b43d450625092542dd652062121123287d13a12a3a9462de12a5747312e7a87a8952a431c3287a9c623c40c9f06d92b574b70618ea2ba7a9560ba5489d1dc5b445d094f424c3e95313a0e64a8a9515193040959161cc394912cc2dc9d10d25c464ab30ca786185b8c313687896a16232819ae086ab251d1f12b4bc8390b16e16e4e5230ab4b428a9589198e0771229195213b1dcb312f2ad193acc5)
(br 96
(k 9 15 0x15929e159254348c524e35d3d1515142cc11e5787a96628cf70a39eec2840c1f52b2bc398b707328c2447ab0a718a3945274256c28b309f2e4c50f50e35941647d1472542c63dc8f8b74bc28d230f51eea38ea13e2dc9592312751c51d692b2629515741d60fa6b8cd314594e30c54f421c6b93a3d4a94645645b46683a8b959438c950b3054a8e719ea28e05599a9d8d7172b595929e62a3204998a1268f849d2b3dd190939ee6d88c8eb1b6aca2e42c3ac9590326642c6da5aa48c78db16acc8654f42282d26ba7a4a8ccab230a8c843d3d2325488782ca878ba2166bad613a3dc858e336c2de8797556438c49aaaa487a8254919c612a7b8ea27427c6b88c8b50db275a509f3d413aa391723eaa838d7d28e2666d89d635490455145bc938b506b9471d451cb50f543d4911f22eaa98515226623e61863a162169b84489346c15ea391921e3dc8f87338c954f5c107b8939c61c646451cef18e54d3d1b21b61b68c9124a8d49192a435c46c9b9851854f4b503a9c619451c1744998e8f83a9aeb28498e3216152a39eaa4859497937524524f5575a10524e34ec978d484ea92292a38b747c9184e9494b424cd95c509)
(k 9 18 0x254335235d4b28184cd3d435c729450c53348ca7210f4f48c8514d918a8682293d4e55911b09d30c434b500cab2952638554d92cc2cc5198611e274868752d5230af0c32cc274cf091a1a6c926075464cd42410938c5d43093d3351916a3144e9b628a1864249516a16a9e86198a2ca8c9d20e518a86821a6c8a915e428751ea2d4434918d93153910d2b24e44e4931b6a48564c53a419a718f719e2747a8751230b324c548428b309f3dc8d9b662a320db2a675a3238cc516a33413a1d462a3236c4655930ca285246d86c923564c343430c2cc0fa5488f21a8c8b5315390e30b32748c85a8a493a53c8c99e0c31d4d9424274e95c452430cc511718a9c8a49b2c092215e0ea6184d8428a2a1a618918e52bd391393149e85799a145434b704f4c345c4dcc709328e23624cc747c9183d21a2167287d13d254c71ae18e578b30c71232ccd90eb1b63a854d3d2720b51d4468e312aa4828e4a90f3649c8e30a32d50d30da10e32464bc9390d1b247cb74240c52dc21c628a348d391261472d5490fa5c8a284a981424e92841ae2149d17130c4a842aba12e1724e842922628869650b96146288c9d621a729594e448c2148f87198616e15640c4f8910e64298a1865183a8852bc5ca326680a34353b04aa1aac92d0564b343c8da7a61861a8a14730c958b327a21a629ae28a564b70d7272669b20b218a2288592321e5a89d9594b44a88c8b951425430cb5434e912f2160a1a4686887a7a6182d50d2366789190d2365c8216729722541223bccf21a5a8868b59470a348d7310d38c4353927a6188596e8f81d4cf1868c88f848c95464cd42551)))
(br 109
(br 133
(k 7 14 0x19e344a7b1230c2aec49ea809792d21eaac8488c70c7334284b712733c4bc244cf24e7a9e218221e6192752430c152d48758999aea494518109144c2dc44ca928641d4508996e7aaf2808a4ab225e26e8b92707531c679e2968619d22ae33c2ccb29a212616e59485137565010d128416eab8a13a42d50306ba02a4a1a29e5547a819e898d74b50112d50c1665a52f25a54c7184bcc118e8da923025242d2b288daae978f54f438c4f4c149d09)
(br 139
(k 9 14 0xcf3447b9492124644e48c9e22326086098a18a33c33caf1a23042a46992b0c531c688c12ac4649c90d18a5ba020b73444344250108090a9e93a18416e6884cd01524869391d4212608cd18e4484244495929260846d4934443480a727b8809090af2447889c8a9344cf234679012a46b8d319a3441331dc499663dcc102a5195c4c09390933048098a12e5083149119a19a679092663dcb511b0d127448c9b8aba264e4214b31ae808a18ef16631cf7139143464748b8a122326890133caf1ec4f45c4b2a320d715e9e8d11e24e859c35cd72bd134249caca2329eae21034e4d10b2a327899e13d4e452433d0d2864f44f44e9828489e9d2272788c54cc5142124b8498a1a66579820f52bc6096e15e1d25b8609666b86b98a145212d598e0732bc15657a2640c44cc716e15e598f533d0114314321a8494f1de4ac202a585790d4ac31d43464315391012e256443519272689ee978a4896869a724f4a484e9432263bc6ba1213a688e94cc464c504993a3d42923a8933041dc508698c23144e96e21a0ee4ac5990d1d44f49310d274af404c3)
(br 151
(k 9 18 0x344cd0688899793347a9e2b88748878d1245510d11133d474ab20f51226890f182a48634ba818eb9a36b6a9244ca8834485564624ac9ea8086893318a3dca48c11133c4624b888d83ba260c125468889952a28214d124419e899eabc853c7a89146c83a9280a5a07885799a2d4549c63142f26384a9860f52bc599a28083d4d118e34ccf44c2a45b8619a22d493a0e18a2024894519a87a72057af22d410aac93a594f109d4cc608f718a52433ce9057aca44c428508c54e46a45e4852ca40c50a8a3a458cab96d6244cc61857a9ea4889ab280a1a11b0772d4c115e22643430c514c12745253d10f28426c9eaa2149304a89129982caa4a7a3d48394f14518e254304b5434a89ee15111b524811511c49688995e166488f533c25c728c48e512a6386390f524126639520fa1262bc6533c394a492d27412ac490d2e221ea4854a8a60a028487b93d10a18d3dc448a9a7aa48a38758ac9eea48a4a0262838cb54ec53d2d04896a2a27188918a4045cc42467835c913143124c4044ecc52141821ee6892a38c429012bc2d52d65419a35cf71c6404912de5e4448344755442453d07d404244cf109194af0f71265e45c5510af4f46796a15127c6b8b896a16a2a24f92b38d3b075926628718cf153322236b89ee34446ca7909405490cf0754044047b98a96aea0e31013047b8ca21424cb51071ee0ea146329ae10a4f88f3141dc06b1d4d10ee5799e12224c304304af1863a89d87b9a27185b99e202548488c10c124cc50689c6244851f4304618b519134452d710cf16a35d510d121461c619510c3345395b416a67863a02102a88a18a4943404c1425650334f70f71d4184cf0cd5e5710e3152789013d519)
(br 145
(k 9 18 0x284ab8f52dc638ef1392127b84648495e18e1ee51caf166808938f74cc7b0d1152152808e9212678ab87b1012bc7a9c60873bc4798a20e31c224a287aa327b87ba6618e2d45444699a7189391919a6289386895e25a849032742cc3b8869092bc344a28869e24285a9ea13f5cc6288f20e1dd192066793e2721ec4e8678f51193dd3d0b315543c838cf18e8083d88498234480880a7a4649c9c623205e3dc7a907404274430c72124e4669c625a4e48390d2326785b8c719a464609124fb121a230420e8c9711275e4464e92726286288098e30880909232448808e92324e53d13a26e9981cc114af2dc4249c8f1232639070c72321dc7a8af26e4f82bcc12722a45a8cd18a879c614342421457a320af464d13dc2da578851f41d4ab13a244a29a20fa23ca911916e84844caf3d44f4cd04047d2a4408f119a6389c9193140b2789092d4cf59423262909063ade16e83a0213931c608869a21828484e4c74042bd191193d4e30eb15e0af594d1212404ab88c8809a27a92d3dc2722bcd111911944ca790d5c4335511191673347a9433c43d5011d20ee2bc7aa1267aa61e23142324e4c551c28c2850f2862bc21e2751325641c7aa8e21e51c611073150109f0a131c28e49c9598e27cb710f41c274ef1ea2364fc9395709d5443c4c11014e44e4d1101286848a3927464af38c49c3a4ef4ccc3)
(k 9 17 0x639190cd1ae434f118a236465011a220238c424c71ee6088d88da120f12023b8d144c51459d0946438c808d14ac4ac68a4e1a27a96e212292608f11a2579c63dc83889a0225a8794927a15133c718f742444c578e31ee9589c90943443c9c9494cc34478a4e1de43c638d714f5943c42d4d71a2404cf1094f462a3221224e628629ae29e9989995e2de6382869395e4ac478c738c4246ba0221a46cf7087a321a2938a18b99ae1aea78ef46c4dd1333c3354c44c49d392022029585ba0e15549d0909ea5613a93a1e21a33c2ac2923a95e1664e85799e202508f54241ea55589292688f146c8d0cf0a7a06628849c61ae758ef15310133c638678b5594a888093931454caf16a122548d133c40c12a57ade4fd011012251910338d131191de41d2b1ee1193144054712d0f14dccf0c54ac7ba1e1c640c778f721e44c465374342124e46ba26525330f104dd0325641d191d262887ade3dc84877a669393e1e21de464898b793f46c959c621238d5111309693a878e323649d3304b92227c6b848a0e3a4778a131446c8384984e88f2568991b25a35c315190a141d0f404c3)))))
(br 133
(br 103
(k 8 16 0xabab22dc30c8f868a2635c66aa226e5ac9195226e405490650c3314e90d72e42063d50f0c30b31a27aa461ea43d273c431d011ea49ca2af22a26c8812921ea2cc2cc30c7aaf2808b50d72a56b1512263447a96e09b9ca688689ea44c5e5511372455909d2e42ce405070b8a46a19373c52d0c313f26e4cc91aa25243a491ae2055a3e638a326e26c48cc31ae8084bcc309f2e4519e28687284eae22b29e8a89594ec3949e8a7ae2ab8729373647a92d02052d3d44b51f2d2a482924cd1707746c21ea486b9ca3d51f1854b481246c08598a4ab20ba6188f89b9525b92340509)
(k 9 18 0x26ec289b9ea2e2a78565374042364044fc8da464244252710947c3452b38c7489d85c9d244c4bc87a2e408b31ca255090874041ca849ea0d14fc639e26982e4e92127b80d345c204e5152c0847d17305092e21caa8859917404959ae9e85c8638bca027587aa121821ca43d0135c958404d72124acac9b2344564a89ee142364728b91a21b2a886889f8d15e428d812128084fc68a262268b8b93c4959a6968236ab9133ac3ad7117218eb48809375646893b1375448f8e908da026b88d93b1c63dcac878a4e6ca1a1d22767b8c71ae30438c4fcc740435d1f11f25e31c479a220216e2567a88f06ca3e4f89134c5c83146391f292808499a27585b8a98e5404d71373dd2d0910c726c13f44cc70c118e788e93ac5c8f7036449a02628a896e2e4d743407745c1668b93e3942263b98e6986151f12d30a2dd1304da8e405370c12927a9d625e0c747d3d05248b8a14f46c89d684811370c74f45ca8e18e51c5ca5a26e22e8f96e6b85b9c6849560e343c63871ab213b246638878c74ac43cac95b24e819e22565c9510d30cd1726391734441c638b95243c4839d216a2ac638c12366b89590712b04293a49c7aa92688878b71368d88191e2ace518e2069590717920e2dcd10b58ba5bc4bc93525011512e45441a241cd33655908992b3443451715931c44c979175c4f14b425e9d8899715945c41c6979b2ac8759072664ad5129212325663a0220e74825e7898e5444d88f1593450314b1d21d2488b91820b74bd0135d0d1490a4a666b92724644c22e8f8e50a5a2e46c9388ba3e6ba7a08f9ae18263a7a3288086ba921ae1ae408ab2362e51727e7a8a493d24e4d80c74fd3d10f5251f043cc15252714348ce3424c3))
(br 103
(br 139
(k 9 18 0x52435c594e42d61ae49a3248c48c5ca5a28aac82d4b90d725e464c528a2ac548750753653964429239491a7a749091092b23d43a454a9218a5c8599b2514564728d70e9524394878d723621e3d455a6684a7a0e54f431448d6525a46c315450d3236a486ba7ac88599b2424912043d41d4598af2a648c7313a20635cab2d47a82cc9d31519059a7a3d4d90c51ca7487aa8a46c30c0c52451309d30c40cd712f5b4184f54646689e859a926c90d0465651d47a9451ca2465242cc592d5092043a47a86ca3e44c8d9450d918644c4da1a16a2ea618819ae2ca8985a92a0ea11e35cb53340c25a9ea8c88f869a5e23e34d3324621a8d848c9d0ab1d513424715c427a818c31031866c9450af08995e5585798615e15e638579528189e9669c87ba1a11327459451503194c693d1132062cc274c31d44aa326884dccd29e4b456c08b15ea38ea668d30d35bc40d654644652f0b928a868e93c444c2bc7aa0611b40cc3057a0644c8d89528a39441cc71ea5586986195640c2441d5750d15147a9666c85589b16646c6996e27226c25cc308b35c488b331427a2ccd707ba46515090599ae81848c4995e0f67b8c709195e4d8b311940d132a501)
(br 145
(k 9 18 0xe50818cc9ea335710bcae240d0f3c43958902ccf51a2614f10c3395590af2a451c8797227618643c81ab23d42067a859a1e789b21ca74859859b121ea0c32cd813644ec89aa2103345591d2808c2827663a26b88f5424604688344c31722a6898a98619ca74aa211354571212236226558d110f18944d530af40c53c2a51311330cc740420256440cf559c59840d0153c77883a8618e749e2968518544c324e1ca364af5648985185a851986ac9e22e45445c9713a41511662a5732da2a2ada1e2a271a121521793150f0548e543d0918627681a028689f8d907797230a599035444a8e510f1deb88a90548f70e31562ac7523eb295e28d131133d447d3d0559862dc5c9de1c69b87a81d4b744c488a9855a5e0ab59c9f1165781d4af30c5ca0e1ea28a8f84da26599a216715d30a638d141ca2903059c519a25b434cef2f2839ea12f0f50f50fa519a2838cd56c5987a90305a985165074f4f10b51130c2b885c9228481ca34cab44c314c31662bc1668191f3d415e7a95322623c8f883a0615e6382450730c4ec7a96609518e899c66882cabc8b392a2f2728b3ad654caea2654909405391672ae18a2d45e54524e40d3923e1de1ee2a4770b50d1254af13919a2bd1f13940c9f31221253c8985aa729785a89c8b51221898603896a3141d462922b88d21035c41864884e4af1d4d121ab2838cf11de0612d448ae27a85443d4f14e4488d1634594314a28b90c75947a90215d30c28661ae20955c49f1ea0b531c81aca388669070e32d47a84788340c22ca893f18e2a44e8a31a6779e216a614ae8629651eab88819e24886189525e1d42bc2bc819220eab68b928ab29a2a3815e30cd11941a495113314848f540519)
(k 9 17 0x84896884ae23d425a5a8a93bd191d21de789031192122e27aa9221230c3e8b94342cc728b922689a72598e5206488a89d24342d44f4e542423689854a0628c40cc310d09544caf1c680828cc328a44c7a8a911b22640caf10125c5c9a21c621a40d0f23678810d43c48a92b88898b310946c71889a0680884889a027486c8e95442043bd510a940486a3221e46c4eca2a1a40cf1684930344915d4524c50ef3d451428a688b944c8c9274e4186152a7913404749191e21e2ca8d1172868314548d1244a28f520421e869131ea464a888da0284afa0d947c788b32024348c840cad9668782ac80a0628687850d0f20e9e92d2120c541d2710d20e3d51904f9a2434788e53bcc31391e22e243c7aa322328690138c16640cd92122e224487a323c4d309c89c9ca688e9171424574b88f51228c82ac85405135640d721e8d8e920421e424314e95c49ca2623641cd110f3c413f2a4688c712e89828c54a264250f40446c869191e2236202579a2394e303d4b3204789a65b83956727e10f34c8f82bd0923247c7aa262263d4e35c444c72872a922a49115140c4e427a3d4ab1368992725a27286849ce3464d10b6a922266386ba1240c464d12a28d82dc31c9b44c1528995b2bc44cc3086a265594b2861562268d94b40c15e21e54a265147a82a51331c619c68088c9070e343c28687a0614f40d1b3c547)))
(br 139
(k 9 19 0x698d602451f46440ae223260896856491a3e1dea3a32688f10af4049d03c8a9a7a8c8c10814247883ca460ee0b348c4fa0613e2e89c91331c878918b29568389e9ae808ea2b25c40b947c9e95b28e48a322b2c0835cb94e42ac69a020872e4a13142cc40d0f0ab07310128e47c959560ee598ba1ea1ea4253d1e2292869026b8af20e6c835c6289718e3287d0d121434c758c21133447893a04aa123d4a113a608a289e90108547c4f53327213a819ae27a4b8ad91e12e23c629d65985c93318a274ef11909724426623e508ea2449e89d42447c489d2212608869e25a87289113921a4f447d193444f4c11e236427281a0257926133109365070a2a0e80845a3e2024652b084a3e41834c4f53b2364cc4e52b41cc303595e334ab0c526c424b304249e93947cd30ab2347713e41c598468d622c4989b11f18e618f540462a26035a9627a34cd91812e299a12274424e909d08913d274c14644344e899926788c509b93d4e44e51f0b7b024251b1394cc46d2f0d33a50135c126578564931e21263c5391669985589ea366c8788559824e87498a7788c8868b893a3143a5592560c5285394cc5943a49d2b24e462a8e7582ca5152b27a2ca938558b31a697a32232868d904da123a4212a9a3221230ae2212c084f4b2a322ccd10498d62264189b0d92cd391231454ac9d85792b0931ac4589b09f315130b346c47c8986b34d013dcb7)
(k 9 15 0x3a8ae8d1404284808c24f42149d10104f8af13a80863a3e8982749c9a21a2574c741c47c25625eae98e2b268a0e499a60af2561453444e49531c28d5d41c869b2256628a38af0932ccad8478870aca024e45651919a638958acae64f8a99ea15613e6ca8a8f8938f510f23e27c8708098a5588f16a15913a688564930954047521a57a0e8184342bc308e51262d45c98e0ee4f83c8a32751f16e314eb15923224e1263447492d41c3a50d4cc16a25649a323a44f53905c8a124c868e918413a8c93918e3aa3e0a14e49690d314ef15907aa1e9c9450e52e411628e9e8b2a4e8995515541c44d45139564d11673d43d4872b29e86099a0d14e423c9c9de08f4f4c713d4ad132361a23bd07187514f113f24e25697889aa212a6ca1a11327c8389395e2dc2842556d31c4389f99a55509059a1e27a43c9c90931c4ac3953921a5789ea0e8080852cd2f0772548695e15e3acb70af49c2bc93a0e13f23e9c8a39064ac4e53d0872744f84aa02638b692b12a0eaba8579ea274ef464e3))))))
(br 121
(br 134
(k 8 19 0x15d2a44a85b85b982a2955095285011e248429e4e5452e43042dc32ca91268f93135c6785492a808810c119e788910ef2842023c8bc8f111f13e80952262a488f8cf09f3ad210909529cad62262a27b9212e40f20d254a02152788b2a924e43dcb953c8b0679523082dc578b9112bc9491514e42e5211653c4085484b91e24049d0405392bc9882a97226e7594215e15e3e89899e0c116e809ae2442ac40972184a94cc304808908f10a11825783c53f2dc6913105baaa909721429c9861e21861127894216931265952202145405692e2608a7a92155404554a94e45ca2e1722a4408514b92dc3dc9725e0a91722893e1028b8cf1390b32722dcf722e0f2b48cf5c4272a286083e9527b89b19e30c27419e15f514f7134b289d214b91130cf2ca5c8c34bc4e517624d1)
(br 144
(k 8 13 0x22cc11422dc6789e8a93124f59533422e5b95266a020fa6092a06930a549992925d53317219e0af27478996139404cd06791645ca19132e4850b72920811a4ba92a619011d4691491e458c8908145cc11174e43049d0578a497609661847a7215e11e9c96e348449025082ecc31263dc1cc9d0811a622c2dc8b8d34f44ccc104b9c66188b8c10b730c9d154b90c10e32dc5d8850e30af4cccb17254aaa112214989550c48fa2929892a080952c499a2e4d11491495ac9c8891494cc8b83493a344e5)
(br 152
(k 9 17 0xa9054a3e808d90a90b7364cd0d96541d4254d95d411b5c4d9202aa8a28652925c86d85b9492725e4c499a7a838c1528099a23e6c8db1eea28608f11c646c5caea1b243ce507195218946c8f92b4042a45d4c152443cf1020d1b11b48c8787b8e738c4eae20af3dc69364152429452e54f0858f228447c47d012a4514b944c08795e6c8790a32a5a10513c460847c33d012a4a493914f14f48c55d1f0b742cd911351c3946ca1eb88289492e44ac52d031133949e9491a4352524a917240ad645842c7aa920b742c2be859562e457a563bc918524c116e152bc8cf1b22aa5c84e9490d92a4508b89462aa608db3bc3bc8104acaf3645c4c12551b1ca1ce47c678bb0d918291a06073ae2514ef1522aa8185792a5247a8608af3950f4cc1ca1e5890a907295254d891450e51ee54ae228a5caf21ee33c72a721561b248c2ad1f0b9083335713654f2dc47c8f0ef1029b8a7a5e1b248d270b725c57c23c8f96e12616e8f92e26c2dca31765241dcdb3dc171245791365246c8b933d1b05499e8189591324e4bc8f8498810f512a5b97127c67a166882cd0f1ae3bc1f480a3e16685840479073a562068d90f1ca6c86c8d21a29c8ba0399b28d90b21e5b89c8e528e1a25ca262162ec38c5d8d75246789d204c3)
(k 8 16 0x7a8618f5156a48a48688c30d12ec578c296e23648d713643656933416e6c8e711735c524af2843bc47ca48ad84799e45cb35245252f214559553443d4a4af25a4b914907aa2e2dcd1584524c108195e53c5b8a49b62cc40c9598610a688b93c4236b8850a2e0c325445c8b11754c9f88ba0622e919b222e3dc679a212a1a2255892241423351b0cf3449992b525010ae8d148c3bc9b857a069992b1451a215e558bb85590362cb7895a8a1ea1ea3acab28a4dcd1404514b947c43c7888f9a2938514a90af27e1263dcb922ca7856cb30b35142b65c88f927296a296e2ec24e4fd1f11f3bcab11f4dcd11861ae78a260cd344a28b90b91852ca394a107d1221492accd2a62e4615453458906b8b99523451312a55953624aa93728a808595893c43c42dc2dd131962263c4af0cb16e6b85b98619a11ec2a8a808d21650ab15e6c99a19a508689523c57145d39))))
(br 115
(br 132
(k 9 20 0x3d4c68950ea4f46c9012a22a2669810a90cd255211820c74340bb284544b9435451821c61b6bc95252414250d0d13d36c06536cc1202a4aca1822f28093125416e2025d8c70c7184a90639523c8989222e4509ea02cccf1312eca90c2364a88910e44a863942728079515315747a89d21a0f5194514912a4a889520229227a4a8809c6608989ca28860860aea2e5216844c4758ae8a392a0e951caa90143472a761c6c789f9262621b654498a1a28e9e8c113d4fd1b04351f27ad08910e34c52713b23636c29e4a9312844c4e5050a7611f5cc988b946d0d13d3042a48fa029784f50113d30517027a3aa8eba8bb2023952115531c5d89d1b23a43c8b91015544bd4543419e809520bb2a4f50bb0a1364549ca03d9765083098e334950e548447c5d521305236241525b8728950e2364908912ec2743d53131c26cc3035cbb13c0aa2e83389e09e5498e18657857aae04f2ec4e8a793709538c59d0b23e6396e244749420ea1424a99a0c348424c27c31047cc331c5d8ef13e22d211d4a28a9304691510e517680872a422543d4cd08089b89d14938c4a8aaaa865095514114514952aabc82246c9012548b9494f4c15641868084e8518af33c4bc195312aa5d836c6531ca92420c3434711d21862cc1ca5499e48848c48d754c490965152668176308e32a4389510e340448cd92545f42463a89f93311b1b298aaa3b86513359413112ab9af209fae68fa02a285151f085a8a9891708faea918126a48b747d652422de55c90aaaa784a91b0a912a594aaa3e0baa9e3dc7507548c5484510151531155484e330424618459c7b92f236639010bb35d310f7334488713d571)
(br 139
(k 7 12 0x1595c44bcbb35c2846c986142578579520cf2a46c89d2b29ea020a940425480942748508c30d2579525d8cb06930d012b228a668e94e4244152428a136474972202564194e930428431c65855a023488f93d093912ca98206198280ab229e3ac4289ea4e5485d85d9826686089513a2aa809d22b20d227c47c2ed3d215552e521)
(br 97
(k 8 16 0xc4971364989421423ad0112b2e50d13910d272508578e54c436c0752850d12a394394d94bd01149262514c143c6c9510d25086ca725641b25093a1e4488869512e41ea808e54c4404729822ca12a869d28f8a8897a1a0e53044a8910b8955364a10792e46da628d81a4499422ec3a8850f22745d4c117214913a434690a124e525471035649c8809d22e555101395211392620a28e638d2b0e313126c3b91f31c9c8518770752550d1ca6c84e8872e45c4868953a44044e8155392845c8e548523)
(k 9 15 0x4c42169884c4bb40cd91d21312a50111f52436417654a024e4404c15146244893112a15e31c7494228a5ca1a0aa3049c8651451828089c9751823a8608a12024aaba0668c2284950a9182aa84aa02908d08254a919a988548918cb1a5010cb49c759010a9334694841e4524728d24f4c10a9122334808c11443343355506919a4c4953a4bcaf280a62434b484aca90a933498a42202a4850a7210b4ac2bc4c4cd48c14c9ea7627a2ea98a3e6c8869553a571098a1e2468590d09d49c43471a42ac85b835ca9246808514b72726685484049592ac29750f29084c48692a74842c46ce54c447d0128a60aba10b1035149b8c74c48385089120286871871a7a30438d0113a43463a4211f404608d943c42c4f44ea423a527065952196908cd142304bc8658cf18e564668ac8e30ea60a62175574ab93f28a4044c50d3642024a9d291a9e458404bb1660e51a4b719e3345147a8e51b2334b89423a42ccb906d8aa9c65150f0ef1b65251b2561828186d8a2a5640ca48548b95543a46c92a3d50b4c42e2608668c15645c9512922469c8e91231ea4ad014f4254bb11e2dc89095065202214a92bc12a669d20aa8d26694215e938548c1272758aa9723952102dccb48459823ccd3a42cccf17616e6c8c221e2cc959030cd1762e45643bcd93041b28d8ab2547aa622727486085d9ea1824a9454040eaaa901101255211f533))))
(br 109
(br 133
(k 8 15 0x4f4988a9131242659810439522546ba9218e35d0309e8c13a4908790869d24848907a9e2404909452a452440c4a8f52a474a6213d4bcab8304e3286a4872942152246988911427aa12d08548a29e2302244988f51aea483e93d1224c4e90e509d1ca254a12ca51412a9e9812924849892604596e6b8c719e12a6884f4b7152508c33d460a124080f73d5311a9404a92d21862aa988549eaa4898898a92868b4a421d619e898959ae4c4e914911724c8d8899ea48c9081ae8d9ea52caa90f4c5095c42148497610a678678bb34421e4998631c9d09d1e2484b712133448499b022924c4c10d10519a2598f11d25144c4c132c4dc33ca316730d0303c53d334849ea12719e43d3122645c4f445cf53c474845c93424215212a559)
(br 139
(k 9 17 0x5548f1de2bc7a8b2a86165425491714e4434f10ef20e395210d10891550f52ed494242ec9caca0424c12ed651a2868728b08a12923aa420810a1aca52472ae28483a9091ca9082bc77a42ac89da8a4ea661222ca548e9242152484cd1130e949c3c4af0af1ca848789ae2441a286a8a4e99e02bc75112908b28894349598224254939139242434d13dc0266aa98647a4209d4852f1563c49bab21a2284548f11569c8275591828687296511e3c4a78b796509d1552ca60a7651c9ca1a3024e52b139524395211eac482aca193326eac8a1152a28869592921e41493055510d25509084a1ab28f5050ca7a5e4cd09514424a285b9ea4aca95c50107a9023344e85b8bb0955542ac2eca9166a49a20812ec689421564249b8c74e416123c6b8ca5489d0a92458907a95250866846cf52a450a925641ea2a4ab34419a3d5890af284618d12b24a8256176329613d40e67a99a554a92b2b8a020a9214ba8baa129082045a555312595090aaa12ac8ac91221254982155404424b8959274244cf3a53d)
(br 157
(k 9 18 0xa49591d21d25d4aa88d9ea98871a420cf13d242359522421523598228421e6092618253c32cb72742921ea3c56946c919270ef4845aca7a725d88d9211227b91610f4c421a21a80887a628da9210a395210af25e49c4bc9393135c7785499e748778595135cc98886aaa53d39098a1e4bc938ef13927a4c4aaa26aca66182202868f12424e421a789310489074055907a9e29c8baa422c830447a023c86b877a667498609f38c4984f1de7a9450831de43c652ec0fa91965194439452ec8f14533c578638c48729021ea9387295e5d9420cf2a4b30f50ea514c30e31760fa2eca92444340e2245651943a8548b316e0ca5d9ca09114d550a130c9d0338398ca5d8639421766984046130c9517110f4044cd611121ee50c2463290138d6517121a2a854a7a2465157516527a44c5c5311d42e29888da1a49c5488da92aa887891ac253c718a48ea49c49c878c715546d3d1233dc4492a608255010254314f4a48a4aca608ba895144484590c2165304711491e42542ec5b912182b290216515e329552a45d420444aaa594a108da02102509312467a99a84855c97a262562729181769193e86a0e1014bc23684a0e4b883a4e13941c4a88498220e548771071394348483ba9e5d8cb3dc2927b85d8b729e4fc9ca460a2a125d93941c4252f2424785088d8ab24647885152066a7a4cd1b2261527196e212112514bb142609de0bb0a92751316e21c50d271454242a44296621249cf533cd1)
(k 9 16 0x1010a91012f249d4f1d29882ea3354f1d52110d242242508ca9452e2112ac8f540443c8993d334272514bb3c4404485493053309d0e31012ec2c8249e22744889383aa6250a9214214278a72075304790c11264f4e930c3dc2eca48ca6690d149286624c12a220421aa7943226b8aca3422eca10930c115221e50850a1aca9492543dc53c1662f85489b0a944d0f5cc15289aca50c931572854506b8910775246193a24e2628995e15e102998c7202509ca1220125892850118e8d81128d99a5487ba4e7aa121312122aaa48489ea19e5150146c21230d1b4344f486a5640c4350706193e2ac6784c4773045985d88512e34cb744c21aaaa42688434892b203bc75225213045648b08b07d087a62808a29e24854f2a49c821e989031ea5484dc7b95280843c80a623d478ab243414f40559484405394cc266aa8e50cb182808890cb33ce903d4f1182ac8244bb4e4749860f12425494521a1130ef3d4a9206988554cb28a20e818f55643d49091213e19a4785098626e08b3d50724e4ccb711333c778ab85b9ea7b88393740d39344404624728608c713f2dc8392738ca10a14cc13e23d890951ca409762020ea5083a976b28304b33dc20e4e99e1ee5c45cc3a8890b33dc952ea2aa1711d4c10c1254e30639422ec549ca20250cb88e3594af0bb28a1572dd2f24e0814c455955286514f71734cc3dce30cd33cf542523))))
(br 133
(br 103
(k 8 14 0x12122e22e3c4a9122122848548fa10a10a8b8f52e40ea488951ea2e4d10910e52cc6383d4912ec558262809ae5644f4911212028985d945424a91453345d0fa548e9054a125988499a1523948798e1b22423490904d9b2669763443a4254349b26183490d2425cb0a5499a2e46c8ab986262ba9450d13d4434e5212ac84249d0ab3a41a2559b213a5d8748d933448498952b8a462421ca748728349d2308309b22e42ec8b90f3c41710caa284390a394a908688b22e548f5254448869b280844ca91726896e2065248b878a620e94f4a29522e41522e48bb0a20c72a423644c47a9a21521526c8a297213a68a1a1ea47c275310f52b29e9210f55242a4e542481)
(br 97
(k 9 17 0x12b12b206166478b743c13e958b712b38c2ec52cb724e6884fa068f87489592a182599ae0f22aaa48f11452e42465d4a28f54bc304950f211e518cd04f1a6ac9b263878878840942524988d22ca60879057c7931cd10989656645654922e344b91611562e4e94f423e5b8b8a3eb39230812e29897b0a2a3eae98e1a24f471a9213a48ce509e8c738ca4a7e18e395271010bb1a69e860a928b8af8e31ca2cd0f099a2e4f41d5491ea22e4a863966394d742450c8f92b09f2ac7188b84a96e2e57506892a2e50717531c428638839092925081a4a10d35649d09d2047482ec8513e5caaa1822dc639090aba124e8349d272a4212a35c3383b850a3e19cb70b90b91b29795f12a4b84ba7e1720ba48c2e54731c9784ba0e06b2e4d70989b22024851f0c13a4ac8749725b8be1421426c8e90c730426c8b8ce1422cc7712f09b594b70349423a5070c716e5c8979ae2789085b8a320e6c86c9e2262a4835cc13a4689590d92e45643285b9a648c9d23c31c2566c9a622c428404544d9514989821824884daf2142a4811e5192f1066c93a1714bcd10e320e2aa394d109d3c5590e53a4154b927d0d)
(k 9 16 0x1130c727e15272a6e23eb388fa9e2c22a4f50a11812ba6384d9b2044ce3424c747c0a954d091b27a827c45866aba6c86ca6628460a560ac8ea47d7511f5543658112711b2464acf70d91064acd33d4d14c412a959d213754c21245d1319a0d73948ba5e5643652b51468a0222e16145da92b214235c45ccd3a4544b9182266988599e21550a93d44a96627e4c46098e0d22c2409692b28ba121ee1125d898a8e4ac565551594045647509b1ea8487a9091424a9a29e8688f70e912a2a4cb1591d432c32cd12147289e8668ac9a21a49509732c428e529e9d89d89d9a6152658658c755ca10d10cd41c38d5517620c654aa871a262e42554b1ca698668aaa2665a3e9081526b85a1d27589b0651ca3482a9726c86518e1a4594809522845c95512a3e86087287d0ca2a44a89d172298a21821060d65c85c9364f8608d9172279161423a8788658d73a4508808b89d260878ab22e41d26b9b28b8ac87d17268a1a09118222ce911f0fa284514c14c44c4f108fa6222c4dc989ae8083a4cd1011962eca910a5d52113f12f20e32cb70b90b73ac6591e27e11e9092f3dc4847b93e28e4c452cd925e4f44ace935d3305b9520a944c7588f4345c81d51f27c3952104a98e23e7a8b71729883952141cd113d142242548b9161304689490c11a2525591e236444c9d86b8b71a69ea025142a46c87897230468825ccb16e13a6b8c11727486984d96e2ec2a4d7404a4a1a8b82ccd3034d752ca5147a93e8f84f8a39231128f889875176394770e556c51c6b1362ccc70688e534c404b308b9a649c97a264fc26c8f8b331cb713726252451d5b3dc4bc4bcc70bb39447c2848f18e5486399a0d624cb31452e422ea98e52dcd70b189f47ce3424ab)))
(br 103
(br 139
(k 8 15 0xb3244424729492c2748c09094842247313d244bb186212598b72726883c92a1d2788598ac9768082447a8d72ac5d87295e6c8b09131a4748f1194ac84a9ae44d012b23453d27211e104788d10d124485034834a1a809ca0d2564baa42202a28808578b2976328488af39459a12548ac812a9b8b30d9152244ab10a12a2a545405391395c4408429453c412a44891091524408a91493a42a474ae22023d5094f425420e748a91e280a426680d9514814243d41763d42a902848e94f427aaca7213a2044e42cca49ee4289eab21941569e9ea688225393c42ac274bb484b9)
(k 9 15 0xc21e23e9211134c42626c9331333c440d01242668789590af4849d10d0988f12a2a2878a1a3e9212e41ea878435332ca43c4c5452ec41c7795652c5148789eaca0892a4e546c5cc1124991f2a42a472a7608116e54aca334102a29723d51310d1ca484489a68486c8652a23888128e12646cf12425c84fcb92447490112a20641c3bcf1272206809091d2484cd30c434515891ea18e41c4ec40d4b47c908488619ca20480a36498a28c320244c9c90d5c42265d91b0b938c2ec55a0614b0cc2046c95625cc351c0fa8989b2123d451cb9054a2626c7aae25b8274e50e5244394751131864a8b909115221a5c90a20e40cf5564d10a328a16e262619b24f40b71e4d918610289a1a27a2cc869e21e29081841850924e729d201dcb339438c7291e595090a28af2cc8b0bca26051a12244655949c8fa0578e528a59916429522722c2b28574c7102a289ca7e10210e32a1228e514ef0790795150d1393d422c5da425c832d31057976908a7a0244c950838aca7a78817681a7a6c8a90b340431c4a9d228a22c998a2a061de7a863986989090950e913d2e48b186425213344c48483dd450a9122728951eaac8262ac93944cef04e5451ea395590a343490a0e167186244395311eaaca0624242456c65a06206a78ac9651722553d1033d42be818f51724251f21a3bc27626c5598e2ec518cb44c21aa28558b90e52a53912a4850762430c8d8f71651ea2c87b8c316e3c8395312a42a4898ef4e4868898f54257134523))
(br 139
(br 91
(k 9 16 0x584bb0d959434c97a023dc585331711ea8f834441ccd172c28c6b220a2ae2509b22ca364f7185069b0a6c9e22661373451f5541ca2a43dc951e2c492f28a0cd14254d8935c5146985592a2a42a44a8e535c11e549ee348514aa99aaca029c83d56102e9423047b92a12a142408cd17226654b021ea6c8564a39ee4acb89611751b2779a22363286b9964243127a9093dca930a08993335cbb16630c591a611e34c508c32d216f4ec9b93335cac92a14f46c479a280835c69a0224e1d4d10a12546c9714e430c698611822845c432827555584813a53d133089a7a2b244d3334c34c41cc71728f84ecbb08f9864e844d6127646c5ca7a23e449de11b2c254c658c30d31d2aaa0e21272a0227607544d330a91721769ca7a7585544a91211242501032ce5274e91093445d431c4291b55432952112274b93dd2110903a4a14cc3a4c12b23c49d0a11e23a8938788d34bc4bc68a12196ac879109142749b22c21814251f2723c4688a29b2448898b29821a6688d909c959514f112a5d860426d711a2849393dc2764fc998af2ca8982ed2f0af44c998899d234cd70e932c44d591090c126c57834952344f7069982364508951d2564c34050d)
(k 8 15 0x55821d070c125c4f8259392bd0302595e1564b89f34c2ac6b1ae21248426649c8fa1219627d2151c4f5231e22b248c84835a8a8083c8f10d64093a0f51391aea29720d74f43b8f50814acab0d31074349e95e6c8a48d90b91b23c48127a1ae156478a4936292514334f55f5091011a2335390e51492424e881a023642264ea1a2aa2aa408b94f44f4f55645945151f5943bd272668497b13d1075ec5ca4223e4cc2e5212564f8f11674e444c95a1aa384790310923e27d0710326c8788f88f11327a364772bd232ec4246c921055027c554043a98227a3d4d92843049b12e1092264f49097228a3c93a13616f23d071d634c2264790613e3b90f06711e6b87893d1420ce4e9de25cbb0d109f484788638971ae8486b9d20e940d012cc0f2668951b211f40cc12bc93))
(k 8 14 0x51a0e1de41cb71662bcab85c8304a11462ccc715e21e5b8518c715e2e50747c1e49e89e9212e48f90927421a8f8958b391f40c44cb743c10e2bc8689d47ceb068a722723450313a2b290a0e8088f90d0508b21a50706890e5c88f87725e11e4842545098e14231c7aace8389b4241a69783ba3e89883a1e10141c688788d156495834936819760ea74ac23c4c70814f4a99392560c7584a890110e4a85c89ca8a13e869a28382ac771364fc8792705d98e8389e90e8182bc28d0d41c5b9966c8a88394c11729884ea1a1822e483a4224e226304af0952dc2bd210a10612549098e0a125507083a42438839313350912121e41d0109392f2b286820241d0d4bc9f27a3342364a898a5e2126698e18e3948689f0af4049591f2dc31c87364e3))))))))
(br 121
(br 120
(k 9 19 0x19e0c340c6da4e19e868979510b70b915e2d44aa5e4fc4dc51d4340c16e6da4e10349cb34f50f09f92317e10f1462bc4a97e97a7a89866821d6514f266cc816a668b307b2bd036142cd7105c86540c3aaba10b40c97866aa64aa7a055cb73342cc91034d0328a2169f90a5c84392a9e9a210d05fa1a34cb91d6206434cd5145aaa216e80a3e191202b2a2e17e0ca3ad1f2264f41863688190a2a4898bc848a3e4f4d10bf555651170d144c364a95142dc5f8af22645c951131b61824dd170bf186818608b717e4a8ea17e0eb2fd0b14e2bc274cf11728e61a1a968aa83447538cc28aa94e16a67842aa211610a5aa0212a2ccd9049cb33643645d51443c898538d945c22e8991f27aae8879170bf47c9ba0617e574db0429172e45588998633428c5d047cab244668ea10a19a3a96e16e202618b9194d15953909e94e24e3a81d4d14040ca45cb90428db50c1b50d04dd0d0ca5ca3e47cb921a164348428da2286da7a1863047529c1a23a88f97e21457a02b285c8a90bf15e3a8c290a434e30a708789f5946b1261a612e5c8499820da3050107312e718809162a4450670d117e358d32021a64990aa28345651524b43a99e0bf1d4818a91661868689388a2fa5d5170688ead28650bf0a30a5a5e5fa1a614548868b91a22dc6503a97e2bc194b910d30c2fccf11f2dd5308f8bf25e5c8c30c317e99a2eb293a202186718b90718d647c2bc9d2fc2e4618af33c33c932d44043047506d96a3492a8c8aa897a2656ca191f27a17e12721eab93b1b25992f266a984bc8f97e2dc6795211325e2268fa7e4657109f13f2cd5d044d2f2bc9d82ba2d52f1662dd1343c99833d4313b4f489a4e6d8554b91d615e80a2e04e97e29e578b54bc9185798618647d3b43515)
(br 128
(k 9 15 0x4dc5792f40c4dc30d4349c4dcc516a30c59aba5bca28af27e0ee8ba3e0b71862ccd115e15e8b86899e24e3ac5186c9eea98db44c2aa40d27059a4e2bc6da2628a5545589997e2dcb98578bf48c3d434cbf4dd174f4226978275132721863444e4bf16a28ceb15e8f92343449cb784b89e9ee3646089d16ea99230a2a7638c38ca2897a4e274b31560d3555534fc2cc2ad270b329c56c9991f24e6189396e2fc6985f88f2bd170bf04e9869d851a721d69189792333d0d04ea5e26650d5321a2a28f88695e17347c9f93d2ad0309991317348cbf19e3dc8b9b68a816a978c338c1ee25cc11161ee718cf54c25c8f0f725e4e8938c31271ea14e7384f98647cc10972fc6984e8ab2bd171231824bc9d8af36c24654ce717d45c6791f1472ac182738b313a2d447cd309d2fd3728a8184e83aca711324e598ea22649cb70ab14e2dc650c12540e65b8e321447c4797e0cf194538ab03b90354c751c6274c334519)
(br 104
(br 140
(k 8 17 0xa309991f514678bf274166678b726672813a679669282dd3b24e45c99867a3e3589504b9662fc5b8ea1021663591f16e28a5c9ee15614625d3b38c17d274b31860d65f85c96e1722dce30e31d41a61a6979722463d8e311f17b50c8685d1c66188b96e36c47c43cc312f49c759660ea4f94e4284b8514651562cc2e41d642a8a087514558ca2543aa3e1d68694e0758ea2a6329662ca3990d11e2fc47c4f95306b4bcb919e7b8594b713e29c558a90ef23e43c539821d427a5c9272cc22c3989730ce312f23e7b88f12727c2e4972cc27647cb31de518a9047d452ccc10b910a698ab0b933c1d64288f8ea5f93a3b85454510f17e29d651531ac4a8938ea28629c938b311724e6181149d47c54c754f434c61861a3ea382b6a294e2e42464e97e9984e90d14e2cc548bf17267a06246146978594274854bc0f6594854f451410a2292f5947285b8ca9997223e33c598b74ec2768f8b33ac93)
(k 9 19 0xc305d22416614e478b916547d0f0a29662ac38cc313742c214b949d3d1652be24eb993725a47d170f712e47c698a310b23e558bf19a10a11f43d812e42fc47cab1c61225caca2ca2fc8949413b1865144bc61b2a8790b4f44bc4bd3744c44c4fc9193b09d3ac1ec57cc32a69e8274c3195450ea8f829d0311f1ee8993d26e26e21a618c8a3eb2886855a26304434b73952d0bf1860bf3ad0b0f744c21ea18a1a2609d19a5f8b943429cb32143023025c94613a4b9330b93dc42cd30a29376042e56f3ac34ccd47c2e424421ca709d16634c359728f847c85b2a878ef08733c42ccd0ef25e61a0692aa207d08f1949b8a28f51145247a8ba598ab0228a33d493889867553216228bcaca26e47d271943d45951323e2e96e14b44c43d1f24e6184087a93a22e0452cd0f30c2267287310a1167a8ba1c6274c107a9662a66194616623c3d4ef2ac6682150f08b90a47cf505d44c6696e9e9532cc4b84591e12e3988f9a62741667b8ef19e16687a2627c4dc3d4b328c12c2746b29c1cc1cd132a42dc8993616e44cab048821d0b4dc42d532cc2dce30972ac2cc9b49c24e11e8796e24e67822cb325c4e8a190b22e4f8a994623e55847c71a1e2b647d1729cc30ab08f09e5b8e33352536419e819331ee2069282a25ca0614e758c347c93833d650b75442dc49433ce55443a9ee1469e8224b29463dc26e22cb72a51f44c226918a996e15644cc336447c54c3353d20692892b4a28a23e479371c6113194bf5944a8668ea1c61728faaa16e27a53853aca11654c7519e7a82264dcb71cc47832966186719b28782244dd650b90b934c59a7a5382acd31d68f85c88996e17e8f8b33dc1561ccb70ab30cd945d39))
(br 108
(k 9 18 0x22e16e62827a8f89ea4a38cc30929667a92705598666a921171666184f4cd18a27e15e514a1a2e618554cd45414533d1312d30cb35c4710cd08f8ba6184e51331444c5991723e5993324e618a314e2ac628628729869282292533421e929270d31668ba924085b8b30e21393d51f0b719e898898713152d64413a21e42c54d13194494851131d48a88f9170f744c9d98a598d31560878ba27a8fa9244c50c5989f11744c858928a9a8612525e599c687810229c8b89f5145d18a1d51f644c30c333425a5c4a491530caf0af11313d45c8f98623e44cc508998a9c8668c54558124425e4b45b9ca2bc1ee166204a333c23c5995e3145ba2610f4bd3f11348c4dc54d2542c13e4f55319a8f8315133bc30c5388f96681aa21de0b744d4b11349c205550f552454ca28a2a928f826d272269b88f9131cc1661c62ac408833944489392a206358b884592a5251f17449cc50812744bc4bc878ba4cc43d2724624e2d67795d47c2ac9b92740c04ba3e458a29662e8c545cb28ca9e812e73a8a22e538a296e14547c9f1273bc5789f9231462bc778890af1de47d49077a4e1cc26c9d95e28c9538c47c4cd4905d4f4ab454c1)
(br 140
(br 96
(k 9 14 0x2fd034dcae8db27cbd84f9ca2bc4cc4cc9f27a7784dc71a4e1c68f893a0626627cef4ec3bc25c2cc719023bc29ce54ec1d69b89ba664550339c31443c1ace70e31ece50e522c0ee39ce322a47cef0ab0c523e9ba060f638cdb51c0e32bc4e89f49cae91f18b13b38c8f9de40cc317b0e33146d91f04f55d18a544e52cc2763d4e313312ec591f14b4dcef04dc71a7a598892ca1261de99b161ce1025c8933144ed1f5252f14b2663dc2744cd4526ea183a96628a28a7596f0759ee4bcab15d2e42748b47c1663289d16a2543a9434f413e47c2ca758b91dd5d09f2045f87b89f17e9784f8b62ba2045583acb313e2acb917e739473151712712e45c2fd0312f0f54cc51c4b8b71d447c5986b1ce93a2a0b2a3e32854a2a2d42ca2c9ea16e27c4b8bf1d49d0db06b1371dca496653ca18bf05c9662dc54a3e44c25caf3dc3bc4dcf50519ea2dd3324e4ec25c2e4f71de3d428c7b8971522d88b47c43c3d4bf12712e7784592a7381de8aa6625c26c1d4b349caf38c3dc5248f9171522ac17cb71dc4ec89851a4e4f9030758be2dc4f8ab39c3acbf31553)
(k 9 20 0x19e5a8bf4540b47a93a17e1d415e6785198a13a5f8a226c1ee628e715e13a25cbf3ac2742157d085085274e50e7574a2852d2d434c30c32d409352ce5025ccf2ba388c50c511472a0613a1c4ef1230c54dd0d10a5caa20a90c52748a9d60779a640c739720e52745c8b53ad5103944f8ef34c59aa22a47d089aa22e4cf1ea04513a12e3a8434a72155118a09d4b44916a1e4c309b0f71533ac438e50eb1ce5487596a1d64d8853143ac5a9a615334c428e518a5c833cb51727a83bd150a710e44c5193a3149e986c090202d99e6788b1ee1273dd531ce06539ceb2cc27ca31271d65398a20619e2d52714619e5393a2ac0ca1ca2cc5121a0ca4098a5c85c89713a5782153d13a21a2747518a5f86789d18a0bf45c818ef2e4d30a715317d2047298a15e718718ba18a3947513a1c617e4bcc5434c30b32763ac698af0c50e3174bf05398a618be86d0ba1c830c408af2d53d1151860b45f93ab88778a713e2bc2745a85a9726782e5150b52743a97e16a1d43949d0ba61845c23ce50819ca4e89d9b6b282883493a1682c8855f427c728731d42741f4428a24098ac08818b312f0a74ec8984e8b321a28cc33143bcab12522a578274c334c57448d0d2fc08140d151032140ca619ca17e868818e510310a7398a13a27a8a9de5c82bce508536c2fd0d11f3bcb554491))
(k 5 8 0x45421436afa18540d6508557486889a4643d030ef45448c62a4a1855f4b321a39551))))))
(br 115
(br 128
(k 9 15 0x4548f8998db45c3ad030ab9d69389e8f510d1b68aa4628a7a8e543c43d4b0bf40c6648190d4541c66d9030bf45d3308b47c938598db09eae27a88c9ca4352330c464a293d0c31993ad1505b9d6246578c349c4bc2dd27424c70b308f47c4d8ab0b3274524e309ca4642449d0b1152728f8858c308f40c4ea2e5f8194229864549c92310a8686181dd1f1094bd49044a929388f9230b30ee3949312338d39026caf48c13671a4e0af38c618ab4bd3d31c1861c68491552450c818939c642d3d26e2ba30d1f0858b59169e90921a91823c59091186394394f5174ae90d10a9c99e5a849ce310321633c4284290919e275230ba598a709b2ac2cc8587195e0654549112726c24457a1a1272550911704349d452fc24e5790927642cb710d10345cc7116a49235946527255447c40d3b08194e274598bf12a22d1751443440c9187922e3b8af07913b21a2e96615b19cc70792551514b0ba598650fa434478771369389d9032868b82cd3d0ee43523394c33640ca2d51f03b9669788b9b61664bc6d90b0bf08d2cc274db45d4510b15638d2724609390330c38caf43c858ca86516a127174e548c29c728a18b32bc29c951652d51706da5e42ca289392a2d50907311725cae89f87348cf54f41caa289d0c312612614e9da8a28a6d8358618ba12e53893395490db12f14514340d3b22e206538ca1121863e855a4e72aca1492ba0e6a99661868b8919ca7aa320b338c1a4229492bc524910ab12331c41d0309da92598a49b66183994914649c51c6d95e4a86183592302b8e62753b1565985993e7aa2a608464819390ab2a6394395194cc4e48b30c2d42d461a46276186869230c72468c96616a858ab1390c3464b749c0b340c9f91f4644642ccb749c43493a7218649c81859a3e25d2f05b93949c9b9072664bd470b307747d0b01cd374642dcbf13a43453a460bf13b47c7705ba7693886a464bd153acc5)
(br 96
(k 9 18 0x26e27a9196638c8589f0b326621e7195e24e48893a5a21e39428c4f8af15693829227c8149c62922275250e322e42d45059a0645c19453a1e11543c8b89147c1ca9ea862921668a9c62068398618a45420ca18a347c53922524be86513a1154ec36c9108345d6509122aa284507190e2fa2e49119a6286192a09d146998e31173dca19ea2662469d88b12328c29d0304898a6d93eb188a8598a493f2a628c44a7645d3312522a8184489336c36ce343c3ac1ee2dc558913ac3e887075a5e5c98a224156999261d6156998c329c29c29d3d04994e2ac6d98a11e29cf745c314758a315e30c23c629264f5233940af2a4e304e98663877a4627c7288a93740c30cdb1270b92767181ace322a40caf07195e4ec629b61167a828c9d1ca25440c9310329cc370430c26e57a0615e6d8cd545474641ea5489506512aae8a18aea4a464839b61252764dc99851a3e719de292b884488f94724632812a71a3e42c8ba7a1c62544e94746447c459172164cc7b95511923ea3a8a0a993f58d1f15527a8b92311951cf50a48f551c3bc652e29290604ba4a4b50b12a4cc49c8384b8bf47c8b88f88148c1a46da8e4e8928928a597e49c9d3dc3dc4950b0ab1668f8d62464945994e292224d9059a7648ca3a324f82664e93d2cc11e4986b14e1464e98623e0be21cb314e24aa7a1616624a7790736c292a38525474f4a293f08598e28c654b347c998caa3248ce343c25a5a9190651b29288d0720db1949691924a45d6524509)
(br 168
(k 8 17 0x24a13f59459a460eb48c7790d276c28e504e98622a394ada0650c8a8e330c21a3bcc347d3b09d2fc274a3840ceb394c50619030c32cc5b8c517e4e8729d621a40c314e52e5230778c32bab181729190a488122c290a122628950e24543dd2551ccd4641ca1665c81ca5992251cc512a22a7787b9b6335194bc8582546195e122538ab08591f3344096e1251ccb307113a514bf09ba4642c4950d12321e9787790d47c9e96a8485f8a39723142d4c30ef3342dc4f83297213e6281ac9f2d4578a22064245a881a5a4642cc8198a36c3350d0628b533457a2a4885ca1e7488682fd0d42c40c58d0d086a4aa3881a7205d2cc629ca91841c728af48c3bc4aa129789f89185fa16868b193930c59a3e081a4a27a7290d30c394af43cd9)
(k 9 20 0x146275190be1f47a8eb13d0c351c3d51924a4b4464a90a32c65c90619aaa8668eb06387a5c93e0f73ac61844a461866c9ca27a28e5c861a763d466a1e1120d927c8785aa7a2ce18ea48ef51c72a4a216998518a916e3ac20cc314709d30cef13b05aa769e9668f89695526e1332d53d1ca8b8494891ca2752307318e2a5194242124544e98e33c40cc512518a4b49b15506751cc313d21e206929727487a8cf01f4c31664e84d90931d1919a18631ce90e94f41527587d123334c504f45ba46669170b74cc8f85ba1229222e39466a7a4341151530c5252d3641c633c20ccd13e1ad190929864645a88c966212638a39090ca5f93a31420c86843483166a2828ccd4544b49f04aa7a15e8aa1e6c8918328c520c20d15041a2a8c84e8c54942cc2750919a2d50f092a123145793e74848c48ccd0b330cd90cd3147a92516a9c8e2b880eb454bf0b45a83ac2d31418a0c50e64e91510a618cd46418a97925434a2830cc52ea3349291725e435495f418a668c311f3641b261a1a274e90cd0328e5246619b24948d17d11a9c85a89298a2741029983953b28e92892a466c866a6e0e530d451032e4206a38e504098a928818b31d69b8455472743dc204eb13a1ee6d85d45c17e4e8c319a2e472a468c830cc520e43c31475830cc54ed190ba968578b94e5810a28731b2328e517e84849d2d13a42c14e2cd230db10223d7d28a2767196629c3ac59851274c509d2fc1f4cd0ba8c80a25983294e2742ea322fc858b519a86891858c45ce54649d90b11948c8698a5c83347598a274390b28ca29c48ce30b5065594a297e39448c1c99e8488690f04585130c93a8a246728cd06525a6282e90a04bcc32cc4ea1e55455859923394394af17e3342ccc50850e52536431424e2bcd90d930c6516a4253964491))))
(br 109
(br 133
(k 8 18 0x2a424c2d071a4e10f2fd2513d2ccd111521a38843c2750d3a49e92d24441c1a2ab92d2dc598344eb2fc5aaa21374b4c109fa2627e18e40d232ae4cc0bf30d2f43c44ca3a06206aa9c655c598c749c49d2d4f431c594bf12e27ca3897a1e9b89eaa20878911ea54a7aa2899a860bf51c9b9454344bc89897a7a48c4bc4f85faaa7a8aba4e8a9e215d123266618ab84e9ea89899a2e9e845c275134f5454042744bd010c74f42ae3ba4a080ace49549226a28322a48ee495651131134f44f4bf4b449c919c60e249416667902202a29ea09744c6390f24d09)
(br 139
(k 9 18 0x22a49ca283aa5a0ea344a2a7a03a9e2a393d22a3046906921229e609ee10d0f691a020ea2445a8999e20ea5f89c83aae26289998218a2ac53caf40415e998932de27a5389e8ef2862c6938e53dc28a48899ae23447890333c49c60a2a26648c579374047b5dc1ca4549118e27a5d48aa022e24050d26e212b189ba1e4e46888a9e22aa1a227ab899e212464c51e21394ec898e52ea2ea8484e9ea80880862a1a304688baade31cf715515527a2ce728f55bca1a661ea30480a2a3a81ca8c8464c1404928ea272404cf0a4a02344891092744041944e885244609033143043d5014557d4bc1828a86894e093a124e8d15f421a3b88693a5fca193b24615e9c8e5404514274a2a12204868e9145464c508f1024053d0c114922a3448c8b5182a38c50aa9823448ca7a286394a482bd2318e9e939404524464939e20f52746888987340478ade998ea618274224214a74f4679a2212488275093048a84cd4904e96613a5b84ccbf2bc618c14f44ed3909d1868a84e9494350109e9492024949d3a428a9c9e246851cab0ca29cc51562fc618315372d429e22885604c518614f604b520425e49cc51ee60860a1e12238815e61a8e13351c931ee43cd1464314478af1433043143dd3d31c304ab13d2742ac7105b434c089e8f714e33c304931ea40a1208f28a2ac7b8cf34462a7206288a214a90c52445a84891524a2fc9d3a434c424ab0d32dc44c5b98e2fc1225590d2325782bcc713b4dca28c51472ac50cf70c524cc140421a0ea8c93929c16a8c99e24e33c9d08d0da304428f528a4350105fa1a405153c565)
(br 145
(k 9 18 0x898ef24e8a93d2742a4cf14e30c206a898a24e29c6189698a27a679220d2304186a38e327c7282547298213b1d5512bc31c618af60431454457a8e049ce32bc629ca609635943a8cf14ea39431335cc454c08a75449d8c55c40f73149115e42831c538bf3148a9330870e267a061522ca1d5813d51927219e25a2248109d0d2488514f718a38cc114f54424430c53d510b72053b092952574c159429e4b4719821ee2248112d21a4e4912a2ab8a28e30aba4a9989d94f2e6276c0a8e27651453cc159444d3910709144c86a5a0b549453d3b0c54e5511dc2743342a49d2ca224711251434e5510f7304af09d02752f33c811127aa1213d33c33c4f48f59433d471374cc4dc479ee27a5942a51338c2742142fd035144e4950cf0a7594a2a5a2ca3a88691321e15638c8695e21a29d2d0cf40d2554429cb188681d49295e7190351c594f709f1654bccf464d1051caf40c9393921a45427a60a260af24e8c91512f18e86847a727183d47193b4649690d0c1454ef07787785995e9e92d44c8190d2744e48a90d12f22a4349d43c3bc51c7a89f95e8c939059ace87853a06679e21e207530d030c339442843cc34ec89840caf1ee7a87a8a3a2630c7293a20e16e2fc3d4c359c30d552862cd3904cceb2760da6185f8c33d42293a254aea2a14744c9d8c33142fa9da1227e075286b29151ca578595374ec24440c791a429c5948998a4ec851ea8c84ec9d43501)
(br 157
(k 9 18 0xc313d43c67867a722aa43c4ea1e322678ef42431d031ee21e425072a21074247ba1a0c5435390a2aa24f4618a893d44cd11333c52d1470cf44c7b93327a13a60827c5944f8718ab51c38d5541cc113314713e60a262a618e1073dcc127c41cc32050908190274a4a10f1814949c8c109d405131ee41d150b328653c578e327e29c44c87a6e20229c719372dc18e4fc87887a6e898a78a7ace50c8794740ccf087a667785944793f31426e488d118218aa891527c3485b84b94e6188194b2c680a0e8c813e629de50c9b8579c640c27cc18f741c8791507b88c88c98a48ac61072455521ec893908390d58ca39550892ca9c90f344748868778a199e8c9153c52703144888a93e60a32062a321c6638b744c4649e9de3dc60ae20c71333a51320e4dd0f0898c546483833ce943c594c15443948388ca1e1829287ba1aa4848821a67ae24e8890a759444c8398a21e9e8a7aa221e7b84cc89ae258c2cd0f305090912a29c8898465131ee4949f2aa4e44f47ba1e434d109f23206b1c64fa2a2262d49127204793a9e85ba6615e67a1e788878c310f42450c60a2a31430d0d0b316e1653449c9152bc628628e5305134052f)
(k 9 18 0x27a07144d150cd038cc320e4dcd143c4b44f4b284fa5a68a2613a59442a2aa8815e24a5984e97e8792d34486a921d22a24544b4c51c689849ce951449d3d04f4d143d4921a4889e8a89074948998210322a50cc318b11e2ccb284eaaa898cc81249d4f4f511554431c215152ca2448788a98613a7aa8a0c31ca31d451ee868a593328aa4a020ab28a061ace2fd65166879272aa3d4d11014342ca899524553905781c6578932fc274b530c38c359369e9370e30bf274af15613a25442b2a1522bd550591225a834ca393a7aa7a08f0b734463a7a305010b55451305f8932a21a280a2629d45145048a8a89a1a1de2ae9382fd553d430c7195e2aa758428608aa96a4989e8931d42d4f50aa9ea55c9d0a913ab284b89e8bcaaa9f94321a27a2d5472bd134540b71d53d19e969e227a1ca5752521e0ca2d417e9393a54444c9698a1ee8692219e29617e9987aade4e886849a2662886862a4a7b8abaa2b8854d3324e41c4b51308f266878be859a1e41c931470a99de5cc83a9250ca293d12543cf730444c54c28a4e90d44c6292e27a3d4a48e6292a5939405090b30bca1e16aa393344c40451a0e226678a71333bc43ccd0e522a7b818e538ab41c17e7190112641c851333ac314314a90f12a25aa260c11d6498b518a2124d9273dd6501c6b898a4885b0c507518a48849cc5394b31a21d61c6618c516ab282acc51868088088f18e16c1de7b9332ac1ca7b96619a30ce3304405375242da454788c721a8794f0f717338ca7aa62c6525430a7099a1e31e59d6338d2710107312a719151015942a4cf0750ca2a49291516a388b344c44ca8a6e1ee4dc809d657851c7b8c724c3aca39710e544c24cc131421e44c93aa631c6890d26e3c4cf14b1de53a5a0ea0ea1ee8a88927c729013d519)))))
(br 133
(br 103
(k 9 21 0x4fc22a6c96614f494a4a122121b296a2e22a7890304e9865d4d1048a3e49c8333461a063d44a8489a231d3d0915142a51521a10330c5a8b921aa884e8911251d5490a493d2441ea3a9028487890d10d2044a89e9492a4e90bf07b97e22c4d95624e55c7b8a30969a222cb720cd958c09b2cc8102923aa6e4fc8125e848b915122a524979d214b25e9293725a488518d91ea2964b48fa92172869a2117494495090a591524549115364364a4a1a2122127aa5a1ea494a49a2b883d52d26e53c12a96927434a29e22124546044b4a29254245c826cc3364810e90e93025c5251c6292495090d94b491103544151494bf17224a638928f516f30cd921a68849c5ca5a1454356722a78ac64f80e32d4a28c0a3e2e27aa122a4812a225a494a89b21b2152848c30e326e5a9221152444097223e24a9683652530c9d8b912a25a16e12d2cd53364f50b95442cc30ca30bf5945482e88531c17e4e8ea2553d3440f55fc40c8a88b061aca9191f08b3d53f0d124e16a7a8ce1662662d5030bf3449d4f4a89e28782752515328a4dc559b24f44945b93d25a1b2488b55440f52dc619b22d460459204244525092a40c52440ba489b29290d1091229e82cc5d52424a6caa27489191324e16630c5bc9d9530c750c49d373644482cd0f4f436481aa292804f174871272444d8a91371f4d90d620449c7a87aa6e4f4b70a316f29263986968618618c744d0d344e5031ce53644ec2065a9373d41ea91a269e831c214b50e340ca28879512ae4fcf113f25d3d1b29791f12f063887966848f54dc4bc8785a8d34dd175240c710acc9371653c53d17547c348729b2515270d913726c49cc343501)
(br 97
(k 9 19 0x14928a4f4305152ce4fca48e51824248bade14e41c8098e05b84f9566886893a3956f047a9241c364c121263a4a1b28a847cc7047d8b31cd14f40732969290f0852ca1cd2d3448a972109202b391313d47c394f51172fc83a8a22e40427c6391744c4fc68a7a789a61ea2fc1653445c8c14954905bcd147c83aa224a749150639a2968a186891741cf10c7404eb041ca1a760b393a5fa5a5245451f3ac24a759a213e13e789b227649d0143459c2e478829cb918e16615d43d8b4042e4bf0a713a48c5945fa4e2ccf1127202a2ace9e817ea88c59d23643654559d250771a2122514a5859d2d4fc9197e51c26cc743428a5fc11e5f90d57d2711751c23c25a4897e9fab61490489b2544b8a8a9286886c951091344bf43451462c2465ca1e68a7a08b514a8a028fa0609fa4e55ca493b0e544d3d027e4fa922aa63a123451f036452d49404788d149c3444595147d0d04f8b321a7894945417e6c88fae221e31d3d20228684878a2a9186c84f90f524574a498e15750c4bd4917151c9e8aaa766889389793b3450d494e3)
(k 9 17 0x1ca6c8c12aa2a63a427cd90899e2638638a9982545090b9081424e509ea123c45ca2e6984085f94505f93a969e221241c4fc8ba8e6081a69d93e74820509394eb0788b913d47c9d84fa262261ca5ca4a28e43c9299a6990d3440938f53952521e102869b24f41ea41c9e8b92052d10d1021ca6c9d22664ec26c5ca5a2a2898f513b4f4d13dc15d27e1eab2a464ec9984cd091eaa29a649c7589da1a8089391503a98e12531d0922a2ccc11095445c81d4c716614731d0d3c44944f5130479ca93889a1a688344638b31ea9e85992748c49d0d404e303a84790625e638e51227b88393e47c80b0a56c9e84f99a2444941dd094dc4785b8e53d45c86687341c1d447d0112218e728638c527c2e48f44cd303b8d127a1f44bcf51726988f8f54049388998e0d93dc939ca5983d496884a920b75142450d1514b4a49b27b9012fc1cc8086693e45c26c8091f31c34cb340c2fc2fc848b90893049688a9e25249f05f9072924dd2d1494545252505caa25c50d51c524e5047c9f3d44a8751ca0755fc2757104faa22fd47494d1063a3e2ba5150d404eb00a740cf11a2395271274dc918688bf47d3d08fa12a487889399a40468a1a2c68a88185c93e36427d091472fd2538cab)))
(br 103
(br 139
(k 9 17 0x3942bc9108d51c808ef0cd2662bc9f24e1d213e8c9013dc05b43c56c8b2c64055313e08d4f43652507aa028c846ab67b8968a187aa5e8788793e28a2ad3901d51923e848ef5c4454f14ccb305b05b91a8782da5e2664047b95650c358778f604689f43cb31ee41820c3a4ef1665591610148cb2887a5e49a7628e1ee4f82bce516651c2dc598b915e9c9a215e18e13e7b8409ca58c9cb0255808d2cc730c51a4f715eb882a4d11ca18ab89360af2ac5989712d1b224c27259a8a26c26cb91191b21023d9567b9220579362963dc5a9569c8b321a1268c87ba8a80a2621a48d732c654c9296659c28ebd85389195e40431c4e9569d8808af22d071011722763644ed3d2cc2c63d94e07b5ecbf0af41c21e638f51ca4da8616331d5b13b17e2768385c936136788ab0af56d3310116546450d2552c2742748b1393c468845a4e7784e4c724e4044ba266183e8749862328489b10f3341860e24e472a266c9250408ea8c8be92511a74ae227a464b909d05596a2264e8af4642a6b887310a968878ab25a4646297227a9c9090bf1712cc579b215e4242ccab2723a48c8b51721652322149c8b9514c56449111509e9b247c44d3b22a91891a32232a282bd0702548d2ac3d89f44c4da6e8089c88525a5d4a29153c4d30c522a1863d42049e8f508144c66b0213d2059104f97e1165585390227a728a914506b5f489966489b21690f23a85a89f24a1663d4618e513a4085f8b343d810710ea2d47285398a1535c4be93a28a314b32451904e8a192f36457ac60af13b4f54943c3d5471ca1ea1ea2ea5a10a27a638af12a1b22bc750ab3953914521e28e13a3aaca0be94e619ca8c9a211924e5f42fd532442cc730bf27a1cc34c7288b11f58cab1632d4514b330c48c4f52f3d444c8395e25e0ce559271152bcc740420e9c91f12d5147a84fc969272fc5d4cd101255193c503)
(br 145
(br 85
(k 9 17 0x9c840d1f0fa44c31d073445490d05493621a5787d12272844cf7091075364788899a29c84dcf52128089c8ae9ee41c779061a24e4365091d227a809caa983a93d071254748778e524447c7b8ef0c744d71103165315011a440c788172688ce17241c779e220c3c4338fa2cd390459035442147a9e20b90fa688419073c58908b13aa98388d11b23aa8e1e2424748d124424444c819a27289ea024685788ca6e6994714649d1325a1c692844c66a7e8f87286891f2bc23e57a8e27263872a028389fa1a19a364808b9a324950308ca6e26e808a88e91513148088f44c3d48c92520259880a0e7b8899152325449694b28e2269d8b90d149cef27c36468844cc721a344818ce23249c5c8819ea788a88f10f5344206788579a23aa721de2043685ca062725c4b3081aca689220f53446c8e921a1723452516d42447c578f52ca344c6a320f54642e50313941cf127c0a32062ccf53442a51903ea26465510d33a441d093941a27a89f8b68b69a27aa720e54f527212435014bc59c71881878a1aa385388c93e1a271881a8e8f82e468a7a5b4344f52b6495390d11c624e40d1939451c2cd3d05aa06364518af4bc18e9ca3e8084bc9f9a607734c4786751c5192744c15e4944592759c5189d1391e2465030d154c27268a021254e4c70a7435070c713a49c40c23d2523e3d4d1172146788e93bcc3)
(br 69
(k 8 16 0x58c9c84f4d11ca87868a024942cca2a121722bc55cb340c5446ca1a16a688b51c67a9270bf334548c70449a25789b0692124b4c51192725c93e0b91b22bd510e32447889ca0229e47ca290d0a8a1236438cd14945151927c34c2bd0320234b121e243441ce527e1467b82bc8f88f3c48ca0615e1467a8b913668843cf121a24a434d11ca1ea2bc93a327184f8e50af31c2d4e320643501594464464b31394042fc8f892851a7a24a8f85bab6598938a2927272494b350d0f1391a6314688bf1524345ca0e1a62b64785f90749d0309ca1219a9293d1a21e24e4b908f93e28e579271ca8c815cf5404e354c2cc8f95709e96617eada4e2b6a3816a418d147c27a4948710127a3396626c434939012fd0f09fa1250c9e8e5139344788638939a23951907a96a21e59a0228a869c613d19351d1925a494749393bc5148684d84d8be2fc274c512a518778811d213a6890d0852fcb907712a434af41cc3)
(br 77
(k 8 16 0x7b89b9523bc0da8c9722269c8b8863ace50c750912cc41832881395133640ee24cf71ea1226c8b28e54b444caf344464f10728b9aba9c87ba7a465010af1ee1b2598a94244548c8788b28e5464af0af4243c4850578e5465570f13d4809c61461ca404c71192bd0d0d90f10848c34e50131c778f525a1ca54896a1a8383c56727e0b94f44bd252866886c88a9e2405790d12a218e494d91433c44e5011f418e548b91ca74896893097afa6c8808ea1ca515572cc24aa8828d474b4545454350f)
(k 9 18 0x8c9071262cc2ccf70e527e8787a8bc9720d2ad94f40c31c778e51a24043950924e71847cc721e21ea18be9de4943bd5b0bca3e819862e23948a8b920e4b47a8548e54944944950323220683b0a15d4951312d0a91462ccb2a3223e9cada12539496a9e0f54f4494c28f14e4868879035144e48182bcf131c4090d59441c1e2578b918a2a5391675c43c5470b311e48aa61b224a3a8851254b434451d0d5942cc779ea978848818c51b24885b90212240c2bc364b344c7a9a272841cd115e1f50716749c8f8789de31539103204868434838a33c54712f0ef51c28d030c747d710519393bc719ca61ab622640c40c166ad9ee3bc9ba721864f8c2ac610624c438d318e30c0fa619461a25b89c95e29640d513942b68190d1a630c4e4a590d44d0f5ac30c2ca62ab626e8c8b295329e4dca59a24541a20ea40c9b9ca598b74f486a022d828c8395e3145a85a9062e453d03053d0320c1a2839461c6698878398d318e7190315d650719e215e489011a431c404930e31cc4345a8c540c344468c72de4349b9460731465a8c51724f89b8c70c72e4518b734c1c4574d11134fc29d030f53bc72827c7293a8681c4c721e3bc8f901206434b530c3b09995e26e698a1a1e28c3d48d046b128986c919272778638a18c70e68798618627a7794f14f27d032cc34c868e308f2cc2cca315216638c8096e27a578314ef1ee41c434599462e48193e1512042bc5c9224047189c93d2325bcd11153c45749f9035144b433485435890d31c62444f9011a42b6578c514e47c698f70a717281828cc721a898789261a2394344c721a1e2a390138d650af22621a8790315721a718ef0d11c64348094e1a243c41d0323e5183c93d2ccc316d3b))))
(br 113
(k 8 13 0xa8852cb327e3bc4fc77aa2434244939ca8789d0c73349d82a53b44c13a8995e15343c9993b55c26661a3e3d5714642145ca1e9289ca4e24a8f82156d165545130e518ea28a49452ca40c72881a3e9e90d10f18e2bc1225795213b39527464d107a8a59665a83451321e57843d190b544ce50c314b49c16d1331c27a8984a8f54542ad2740d0111528a344549564ec8a8ef2024fc41d2715b0d687a7a22a8682bc7d0b90912a4651a62743447504fa3eba89392a13a3bcb509f3d455d3f464f1)
(k 9 17 0x55852c911563945c8f5464464b79451362b6a985a9724ed0f27215e1a2428d92724252714b13b464938b91ea7791515347c4341b2a18a19ca2766384da1a5388a9333648cafe5bd3d2024353b1360a75cc7a95762c50d4b09ea8626d672cc2cc54cd114352c8697e133051a66a989da4e146879a22024a82c64cd3b21e6893e21e165464d150c1a28790131d0702da4e28c22a41c84afa54c5a85a972999de6188c826e9d9091b23d45c5492cd0f10931c544409ca47c4646689d4647a9991b25f57117147c2329d8c9a5a365512722a23d5153bc1caa88c741c28e1ea4ec9f2ca8c8c727213e8a9e26984e53315e4fc4b81ac598ab186728578c724e4f9ea3949b94521a2ca394c70f69c89734439449c9c9a2808a89470c33948110d1562726384ba66b885582fcab1152749b9461cc9f8970689564dcaf244214578ef0558af394d90710f5204102728c7365710e52444ec7a92d4fcd309ba1a0fa0af344a31722d84f9a61a2434639861b23d45b4454c732e2dc365374ecb305a892ab63d4b3093434688598b716a518d30b915e2ccc31ac2bc28c619ca26e4b4b30b324c344518934347b0c70b898e6c93f21a594102428af1b26885c9ea4da1e898c888991f2a254c6390f4f4194a890f04896672a4a43428a488712921ea8f84f47145486ae211f13e394c321e18622655a7a28a47cb322a1868690228a524bc87aa7227616643c7b1562d28fa7a11f58ca89650af1272cce50c30d687a4a23e51cbca1a68823cb51491868680ba5f4b33644b8bf51430c93883a1e6388a8899152f23d55f0c3a3e28a868a2a2a5242cd3d5ccab08a986a5a0207aa72494274274b343c49491344409720b29262acb90d30578b54e49e9567a8cd13d43c21e50d3d29e9384a9452024e50d3c503))))
(br 139
(br 91
(k 8 16 0x3b1230b1a3e4553b30c24c9b1012ac28e4e49b09cad63995b09b20c1368091618230472a46c4889a4e80891ac6b2880aa615344c8125e5582346895344d4b06911320255a761361ca55a667b89389f1721568989693354c27d4b055a0227c4f4938b626d232cc54c4b88b2720e5226a988d0609ee4195626c27c305532cc9780b6608d92cd3313b09d21e22a6088a9e29989e9161a2579867789e823e7b9724f4d118212625eb291f2768c83a9e23648083588b18223e80859a7620e55a1230c2028395e06b0fa1014e48502acd11669c92d194345253642024689f2242044f49ca02272494d91d423e359ee08d4044f93a899a61ca07b897953314e5464c122a212a38a2aaa21213e3049d18a51c13e4bc9d3a48aae20854b46988c95528a9984f875454f11334e4eb)
(k 9 21 0x14e47d630d94e4aa93d1234045549ca2a0f53640bf4647527404ea32a39562cc4cc6c91527c2144649d12e31ca7204204e91152e424aa98479252caa98e52745388f8a72ac2fe4ea8a8c8a9a2a28a17e928598a74f4d90e91ca5c8574d94e49113d23e1566c915043d3d31c5c82e9565398211943c729552720c5ace122394ab27e4eca722614e59a7a24c4643953d56c10f29c57ace44c8395551c14e11eada4a06b62c59a7a6c83a83a9563649ca3e6882d4bf91e56c8f8226578b314eb982fd732be9e91f2ac49c9d0c58ab4f45991f5144f48391f2b6638b99335242e6a497f27a554ad82354527413aaa97f5f44f4c717f17347cadaa68a849c72a8a54c49d4729648c41c56d7d04e97ea984ea8a998a993d28a9da328088c89695551c9c82ce8c95b5947a868aaa122a2a02364f140c05249b232a194e1364b49d9061ad0f08093e8985c8a71568f88f855af68383584e9132ac8f889a7629caf09d09b1165c88a88b3c44054b2fcd30811a23c42e4608608f113d3447529c3049e8d347c22c464345332aa434928aba7a06b4cd091cc2bd27096a667893a12f3c49ca2a1021735f491314ef10920e1262b6baa3204e94e8c9ca14e9c8a490710d24a3d41ac86a0e3a4a751c2aa4b4751a22e47484ea324e42742ac5c9a24645248c982b2a3e14e0ee778869660868ee848b91c4435070b8a324098a1222aa434f1454eb))
(br 113
(k 8 14 0x22c8785551511f16644caaa7254cb51dd711162044a9274649ea7e1c4812122ba4aa7a808aea321b29f9390ca95d4f4a29193c44fc51d5d4ec232788c107128a6c88ca124e42de9e9194057131c5747893f23e2baa38f546460ae21434f50f2aa2e292878a727789c88790a2024a84ed3913947c29d0f59416e9ea8a15343c5782bd515c4978ef15341d2509289da8a24eb2a8e2ca80a326883452f18e424544ef0458b74e5010d915e0c73653d43c3ac52cae98e4fc52cef0af10e23c5b93f1de93a32728365252a24fc788788bf12f5c48786ca12a28b8a3222a544365451714651f05792a3353b12525e514d112f4050d)
(k 9 18 0x27608324c9c87547c43cb184f90f5744f468a726c89393a23225501068a8a86845426c3050736478841d3d4048c88783c5151d48089d44cc7024a33945364968928ea13a9ea261362728f94e28644c47ca9a72809191451254cca1853a721b296a0e6886389b0ee126479ca698978ab11634e2ac4d85c97e9e93b29c27226cbf4cc2fd2759c0789365384d9b243429d0159d0f099ace13e2bc404c7080ace8794e1265f96608f5ec0f69ea5e2ac9da8e1162bc638a756c364172594a28d93453913913952d0f10f15e21a539220ee4649f09d18a3648b0639b23048c89d06ca723a8a70a724424428c9f14ea39562322ca9ca028f89291f21e28c22cbf1472bc29c979330a310f29c4649f26c2bd7316762c43d6b11f56c24cad91f13d51c8b65413ec582e58b28a8f9472f6146adabe075404404c513a558b395b21e9da0e8182e6a394e14e4648aa4e4bc59c8c89fa1a1a2a197e0b928c5f84690e10d1d46289f1dc434434d110d4045cd0329c304808d12322e4c747ceb0910af3044f47a9e2028c439ea4553d0754b49990d3c449c1d53d2964fc8a88191551c3953b1151ca7aa324e832a574b890d455192723a51f0f117e3d47284e8ea2b87288388193a12251d1f46423e68a720b54b4e90f51664ccf1028cf151c50cb92aa43c7483b8b91e2489394549302a2a384eae2be8a8a1a8c83348c8a33d4f12721034948c8789ea554d129c3a43a551314ef))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro c c0 c1 hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [c0, c1, hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, false), (136, true), (100, true), (138, false), (122, false), (114, false), (98, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, false), (136, false), (100, false), (148, false), (88, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1.result
