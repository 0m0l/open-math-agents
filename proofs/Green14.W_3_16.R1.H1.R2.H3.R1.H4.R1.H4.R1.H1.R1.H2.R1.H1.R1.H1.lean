import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (2, 3, false)
on 3 partial colourings.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1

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
theorem closed0 : ClosedState 0 238 (0x20000000000000000000000000000008c000000000000000000000000001, 0x18e0010000000000000000000000000000) :=
(br 122
(br 137
(br 144
(br 88
(k 9 18 0x27a25280894a8a504564a983faae46cf30c12023cd4321e1531e450d2914b2e48d9ca0d62cc67a56135404549661e65190f10f32d3b0ea2ae2767981ccf354428d010c15546b15326e43caa9d62a65551b0318518d616661a7646ce505b8fe25d2b0cb1ca0933948916d2d21caac8f221e4ecb90c1172aa859a5608f2242364492e1463c83c97224cf30e50933046a9170794d5011011013049b8f31aa46c95952d089384589b9575442a251a4e79879a860711aa44529172aa84ba56252404a9045a4632d0f12322e4a493844929544889cac58ae27c404404aba524d48894109b8d522255ca894127c554755ac2524d46b394152478e513e3553b0e546c27c4a4b34ad330eb09515222c8ba0246c4a4a086aae24d85e89f172404404a955426c6185ba52116889234ac4a449d4b13d55c23d410a5a2ea19e611e5645c91126a1860d65189b07124c88a527295e12d1ac7583c9661412864d4a2b3226a4441e58924aa88949ee24a6246aa5a19e354968cd5c40e67583f9961ac499824f84acd509f3044a51155419e9d8609da24a6255143c3b4ac93513b1454d424c8f304305370b50f2948499aa8080fe3ca7a2bc54c9da2a28a12a9e9821264ec4ed59404504aa8b324a304a9911126a889da367982fa949251262a64a4a2b124d95926a2aa888518b34ec24d1b3955f)
(k 9 16 0x598b709a9863b46a8c717a3c82dcbd22430c8a81fcbd3b45b835895aa64dc4dc9b33c33c5ea8a22a2764498e1da6aab21111e64988899e3dc3dd530bd19e9185b89b5645d5154e42cc4584acbd0bd4e46a8c71d42f42f4eb12626c2568d90222c3d0af1552f41ac458eb2cc8309b1663ac5788b2764f8618b308133c6a9e6948798a3040a524484b91f4f414a44a660cd1029488da66081474cb0b3a526a92617e2362c8499aa20c32d2b13e2f4f7043ca32f44989b1662d45f9da5483a80d2618e22f446b6216e9c84b81acc31fc2943f9462cd1f04b88f30c30ca5106256222359660e62cc9f0a0abe45cac852a3a4a4544564794449b0b32bccf07286a94127c9b04dd552a24da3a4ac8d828c811ac26c564d523a504a992325641852892902599ee5c824ca11662bc234b916a2a45e83f88b92914346c6a926998518a09122cc0febaa7224c444e547c0e65a85a99609e9aa4a49b2bc498a289c929234b308d17a16a638d618e4b84b8529365c99e31214aac895a8213e5e84ed391366a85487513e57c46c8316d4ac72a527b8c491d0a88a897a3aa528a9a21aa8a9692322e47515211906b2dd1522424c9a911112bc8a9ace57ca194b2a6498751123f8354932220729a88a912b789d91d11517aa0935222a88499351523545b88917a9e86183a87f12e26a4996e2e45044996a16e24ca90930aa2a4b347c282358cb0b347423a8d926354f705992e2bc2cc4093e2d25084d440a1e224b8af210e22427cd512625c9b84f87123d5908316627c46cb6926549da6085b83c9860fe5a88d0b53b494861861a520f26386394a13930c52cc74d4a104dd5929463945159474949a21355cc768948c728a4b952055284284b735446427c448349662a4ed0a198e26e448349528e81d4b30a124cd530501))
(br 128
(br 114
(k 7 16 0x12f097932ac93b0b515a6585f0cb59c969391191ac2354b1361d4459269484dcb10c49625348f11a15a31c5f8514cb2d41264d9621622d5594a45d09d09b4dc47847a5a5282b4c71822c4464910b15145142c52919422c51a6e2525645293a9a80fe4d95326e9c95f1394644e4a5a6a266a88a989d26e1362cd290b34d42755149d11)
(k 9 18 0xa294b2a25049d8d522a4e42dd1f1051aa9380e69696e2a48a93914547c44527304514968a916e94825479276244cf09793625a949860d60c124c439d65ac28a759152725b8414eb23a5484a54352c474414a92222725287f32c5148c91625e1369c94326e5044e488888aea5152722a29a9685a94525a2a52954cc709785489d4a54513d43c1321acb74b4265150eb1164ec2b2a2939282599370a29669484ca5a2a224e458a91412dc4553b47c4a4968fa105294ac89316e4b54354c22c2bc639d61264a41524993a1526399612d2a4a30498c750c3f91111a3589488b1294b49d96e18e08b2dc731292a45148d14311a4e8a19aa59ace6880b34ec459aa0c12841b4679226385295216d1523688d1a294a721595449d05893a3541c456a525649c85bc9db0e10624d632a42a4a11390b32c427c9cafe2fe5483bab254c0d2548b12be545273054507913a232568a314a04f8ca8c99926e54c0f2b6a525885695296a6a13730c4f8cf252186458d10c331c1165b89705a93e26c62cb73446a8cf09a962658b598e26e43c6749518e618608c72a47d06b08888b3049d15b0d66383b85149d1ac9481acb731cc309f1cc2662654518e65ace12a16e6384e929135252639860c71cc9f0d518e4d8a928415127a4eca0935252be93a11a0a9274b111926430d2951427c39aa633c2dc4d4c108a84ea6abe9860f72758b0e60b13044ccc35141cd5319e2485b854a522941d4cf31c1529488893a19e63863a4e2b84e939139304d52cd2b0196588b313e2349d18649c33d870ed22c5349e92715260a8a24e18249d190932a57509ba3215a234508b11273b449c9151432c639290cb24ca95a41fc9389b1524a4b50a09195d44a42c45a89124c2d44eab230413a58a32a28a93dd17))
(br 136
(k 8 16 0x33476895aa219a5452923e1552d42dc9909ba5658c599360f2638d159c4a4e50b35442cc1aca10b92953533c19e688c72a69e8a88518c71669a83048b2dd1f4e427a4e8ed1ca5455707f0cb4ac598544949ca1666884a5514ac3951723459c59c65a5619623ce5166af87295b1960c6598ac82e5675449b820cc355c0c65985997220c65abe958a0a2e8c82ce95ad22522565caa218e2e494a721962a24e4b358c162a7894a960adad2a593a544e54d533065a6e52c9a8275351ca5051f272252a882cc35a56166658e527227251a6612932c4a4799512566689589a99a488a896a09d4cca89821362cce52c41825452b3b44ac4a84d55112b4e4b312b3446391709b16652ca69ca67a4e0ed30416e60953122498b113a4ac4e49589ca6a1225899a27257cb508c88b4ad510bf16a2c42d5293951b)
(br 140
(k 9 17 0x13a454c112d09f0cb58c1e50f2c466858cb128260491143163172a28589ee09d5b449a5a56cc10679223dd394d447424d351ee122588ed0b14a4a909b0b48ed1ee54a6a3349c89122a265712a2059a6a488b39820c14d5392e25448a97a1e633c4ccc109912a266589861321d65887997a1ee458fa2be55cb58c317a5c87b8ed2a43dc9b0991411626684a98619e488c717a13e1364093517a5c8589822a45045882c4b7544769d6b385445789918e678be8cf282544265332524e8a89da14526433c408bd2e4949ee09f24465182354770e625c3548b1355a43c894a2a4b44d49494515f30433cd51324e9621da3dca92cd2b1350b1a8260850d330c155d691430cd504f71650a92d624c58856d2b304a1a66256162cca5258c19e32cb10ad2fc2046597a25632cc10bd2e4f75145a40b32c535252a297118228aab8668c12e22a54d4b51716526a23a4d48a9824a42b2ab92d0a950c1522fd2917aa287b9722449c8204a94d58108da522049c9590bf0f72f4a9122b885e929544e5)
(br 148
(k 9 18 0x45c284b30b361408913a3696e639510eb18e28c284b34d42c6a08a291b604494790b1a8296859aa21469a90207f48cbd028d512243f8a89360892055909f48c9a9ca2361caa595907293a3b449979172a28a2a660ed5142256d4b40c71322b5451354b5910bd15a7284c8b70eb2f4274c712613a15a49996388638bd196334895c431c5188b13618e4389f0c70c746c4d8b524c27c9199a28a2b49a92b20428cbd284a909d09d09d19ab6a6a04eaa64549996640832c9f2a404c99a354b75c422a33c57ccb27427ccd16a4cc810cd1669a8204cb2a52b051491925204205591264e8a2a6a0ad0ad4cc8126a26a4f99a13e5a85f8cb2a517093a2a2faa88b52f41162a44b96608f16c3588b17210248ccd28c2b248d4308f57cc3035ab646c459262aa19a19e50d5f186be8afab217e578186af8ca334579264d8274c311627c9985e94624d35394b104192713ea285159957c49d4f25a30aa589389b5042bc2c451899966728bd0852d426e4da2a4ac4f88d10a2d472a8a28a668958cd0b921430aa19caa883f89b454815f454832c8dabe0c25049b16d16a9c850c4e89b11a2d22cc993948e8598a14e44e4b56cc1364e84e95e184184b304c9664284d96abe826d1b1062cc508972a4930968409caa19390eb0e522c658a349c54a460fe26c3cc3347523604da2a3a85789924d674e446c8304d8bca36a9ac611659cad89b27c47c498a90fe8e83dc0ea4c87d1269c99a1514ec26d1b4540fa4c88110a3552d041a3654ae21671ac3cd5b1ee10a12e8a9661fd2b2dc214514971392d4234e5042a8a2a25a8b3a5a4e4728d61ca1ca0712c427cb3275510959ee4cc7296a2a22a6aba5a4084c952415590b19062da2a49f1454ac2044ac59aa23545b52d12b5a49d0b91421d53909d1620972cd2b152728bd4d4d1)
(k 9 16 0xa124617a3dd531513945b82845987f33ca080ce598af33c999229a8a9af247d3512b544ab94b26609d24c76ad21334d52d15345427c2a6a29ee55c9985b8814b44cc4cc9d13d24c31c59a3e26a76ad24546911f0b74b49989592d5442f495a4e2a68a84e8d516e31d6922425aa988e92d50c9387ba564c86387f0b312d1669588f12e30ced1352664b40d6599da4e88e9ee5c851535054a6a8f88f9124f44cc474e51510c71d53527a54c9311d05996e5ea2a9c9820811fc234cf11d24c4d49293a25a1255a4a69622a64d42c52d20aac91d13520a1628d91d22ac48f20a9a9a58897a4a4ec4ed150914148e91225e14a968bd2ca1e64b54d072962244244cf0b1275350cf474b90498f73045e83542ccc14d49d15125a5284cc7bace4091d31254c8292d50c1645e51d4542666392b1ac5c479a3e4485e5710812a67991512d58c4f499a564144b51d2643ac59c2cd2d0b326d2b1512442564e8959229a84dac60cf49cf311f474b9504548a893505b8fe18e2dc2669aa36142359260892e46389328c1acb347c2bc488a11462a63545c96632c126598a331c4ac244b31965e8a992b2d42e43a8bd1325146b33c48c59c9d9aa4d40994b4a32aea989aa8a4dc4d51b3dc16e8e95107f2f5154e4d1))))))
(br 135
(br 101
(k 9 18 0x11524a5445453520a13b464465352c44142c4548c14d48aa0229e4d44cd4922e2a29e86690549c16693a9618b5442d4599ca97893a460408f22c44cc9f2cc265554ad11058a32414464a192f4d44bd151512324d452a4a08d4cc8c85b5694d4a88ad892ad2a5a222022b28c8a19355c52d13926222e7584853d1514b48ca761622a27ca861214ec4ed592322768b9114044d89d1522f45289f18624c29258b26a1a8e08d4ec304bd2228a82345491953c2f47318645c9da664784784f5215b44f44ea862624b4929112049aa46b78414a91622642c49a89309e97a90a925442c42c4990b14d418c618934150107f2424d466a3216a2a4618a897614e5e85986b0388aa1ac7f2c4f90a696627c2427c96a414264c311a0fa1fcbd04c9a22b24051707f3e445859a4e5445248ba3216624c918a8a86909624784888c97a0cd16a7c8910d222c244a689312a8c84888b4d4b11591164c8e629206b2342a4664bca6a126a48ad2c50112d20a4c8589354649d09923229246533119184126998fe182a88414a1a92232305331211a426299952151624f92c4133464ac9052a25893a2b23442442d4853e42c5191192b44c99e40a8a1111311673e4ad17a1265a82f89709312c24c7f1061264793b2a53314705e8c6b189e93524caf91909356c51d510e63164ac24d674cca705240e653a621a247ac611e61853a56a8845c8f50c59c14359c8c91e1fc30c8b14e31a8e16f50c9aa462964bcaf8a493d59ca187ca8e498a19192a2ad81f24988f1dc30c4993159c24c98a2e4ad332c41f2286588e611a444528b14cc4848312148c2c48b90527a147266b391727aa48989434d451d2124cbb46c09888d9225492634424c415393042cd114cc44515049a360f21c450d213e4489112ec0a9296498ad3e409b24d051a41222d4934443a85a845a4213a5493914329a4d52d2944d42951125e1d52b404c7)
(br 89
(br 149
(k 8 14 0xd64d4ac8f2264cf152151464889622668081ad1126a2644048c9512c4c11251694d48a87c8b1544d14d46889d0e61829984d4b89a28f8204a72f4404999860e65d8544810813e42753527267aa62421a28086083997a0ca4c94e0c11ac6893a13a5d824473073274998464c11dc30c6891a17a30c122329823e9620991947685892148c2c55933c464254f90bd484484ed0b9a9229267860ae24ccb10a4aa297902a284d4790994e430c9d8795648c8544791828885e8cf1112ed2115113d29c2741e4cf1ac544ed13956d2f08893a39419c79102232444912c4b9080a6a20419e9e84da0211a8f84a86b2dc23533444097304488d21d44088d08d2a4ed067b16176af8afab60ee9994a6382554527a5445887904ed2d28a8c8a113228a809112744f429c951da274254bb0f212e1f44a88b132589820772c44b5312d2548ac867aa22a25d88893b4f48091f4842843c89087922c4f8994e4d5)
(br 145
(k 7 9 0x5cc4f5533e4a34e49883b54f48423c8f8cf50d3b0c4a9e33d8b1066084697222c4c4ed27a909113540f2469431cc4e9762224b42b25c8d54e44e4f907ca8a98ab62629e9355148f91109a949514c111f4e424d4314f4854b)
(k 9 18 0x2722745a83984b93950c4785f2f54311a3989f14a5d8a70acade4e51f0aca724585888b06d14a0da45873151182319492ed7f05c9aa2c44682955127ca4a9e9d85a93b23eb182955322e5245648d03b94a938aca32ad83054313a2c414a63a0217b26ccf058a86478a1a3e22d4b029e9ab323c94513525e57c939ca5a5112625649794d0934e44bd6d012d674d55f3040f29c9520a530c4e47ca9e49d4312718b08d30cb91353541954956754d51058a4e2a44992f0d608d54c8b8c59274bc5dc93abe316a186aa32272414a912d5b0809492a2979311494649a93923e53d3b14313554450d2d24a153545110d506a8f218e54891172cca7203193a4f85f1aa24c24c588ee0f25c9825da661362e69d8a489d94b28626ccf052ccf2e46b14324c4eca708c9aa2b25c89d2ed5113520a4ed4f09c8b55cc4d84d9435ec29c29c6b28626a67a7629629653896a76a78a788d12650cbb4f4464a985d9595144ea2a1055148c93d09d4949c88c9722c69783449d2725153b1513545444192f54c4f467936ad8a98a295356ca18a293911e2746a9530a90d51b5214ec2b236848477222a991d13a5da3e798a48a8a222a2494d11494549681266089da2eb78889a24784e92f29213aa1b160bd22c61cd11190815255125a1a24049d08f13a2427684c97a0ca5888f8ed204c151427a2a2a594e1da3588893a1daad85449d25a56cb117624228628a9da6a8f97227612653d3d1213b42764f4a594e242498bb5cc2a25da8626a26a9d9672968f888917232ad9aa1511dc5b85453926a4b43049ea9e4991508a8ee4045bab626a22a9d911135292928a8a5a5381dcc11392e4a4901127444bb54ceb)))
(br 143
(k 9 22 0xd51722864d55316b23651cad84d52b2b651c8313526a21c498732a28d92d28a112a3a4226a80846d3529a7caa62a60f954d2b50c8e8a306aa623e52311b0c728a242a9b420e6a185447728c8ea762a61824149d8cf0c12f53505c99e46cf905e90663a665d85bca291614d26a638a6a8a9583e4b394624d3305bc485875acc193b31ca3a86286242a98999352a6b59230c71554841724452154c484485433e51b15322c11b2556309554c3584ead62225641fcb91e426a46559286438204ad142668a1a42959061022643e415a458e220c4ac9a8fe265531452341cc408f950c8c83e4e50a5484b90f913b0832ec2648b54c8c8595195149d13512d1265444cd193e44f48308329651d210b591625c4848308321c20d711329589091950d1b0508a515a2b25c9394d4484808a50713e543232638be20211b54ca5859cf94cd5113b0b7a76a986b296a182747f22c4ec99899ace8c91e61829c20c20cb708f30d1b14616c28d5b54c4ed7b0d609513ca98355590872a4a8a422f417c8d86b3e4bb0870909462a22b651aa69d85389628a4182dd5310625cada3616e498b58d6242514a7860911152a995b0a98e61944e8b93e4bb1dc3162d217a345512729d89daaa13d29c9aac610661a3653c26a9092d1062645489085da6a4f4f9040854a6a9098218249c9ea22a98a9919162264464c323c2f4415352422a2a98995148b3cc13a29c4c9821623343044e8b127a5d9521aa5189a9860b13045191626a5e861895a6a28d6717129614514650d3b1aaac96b0aca7653ca1a6a18b28a5389723622c61a8e9087988e9521464753509a94e91943344eb)
(br 149
(k 9 17 0x588cd1da31c56c5555315348457d6701f5532ce318b627d2d1422742f55126246c7314f0e69982f87c90e4ec18d230bd1cca70952424f41f53b15927a4cca714c4ec998731ac2744443998e4d9760768bd16e6095109d284294790631ac545310af8c648c2e47c91154c33c9389b2853d0f90ed27a91a425d8cd20c3441cc918aba7a2223e48087d54c48cb115359c54cac93b2469097658c8b0cf0438a99f267abe1f2284408da2864c5490cf2e413a22e44481081116395492c42bea88810815144e9f22e47f11b22a2e4990950c131c2549d17217a2946091b095274284b94f40f9274bb142438a991111133c3b5232be9086799a4184d8589162ec608399422ce998728f90e5135254b3a022046087288d1022654510127a5448b18b14550cb3a324e8a88810f94847297229a304305111721365084cd11234c71acc30769155545085c81f4509732dc59caa9314d48c94e39829c731764d84eca717635859cbb18c0c64bc6b27654d4305d89e94ed989a8c64185393d13d2ec2dd1548c59c2225892a11620c5ccb1514a983fa362e45145c88306b4548130ceb)
(k 9 20 0x19a3445e824d2327c3ad3b2662a622c4f94712617a8a9e631c3cc4c4cf0ed31c758a31764d8a689f1170c746c9b1864cd671331151d624ca324631c25a6794b0c728c9b13d46c1f2639763b83ad4f2364181da908a89a2759331e624c8d8c71310f90b15144e8b933c172639192422c51b15715333c4e90134417251cd116e2ec51c5da92759361da2a251c4a840ab2589052a220451c632662422ce589da8d86b013aceb5835af6236a59f22762668da2e28e4f4999012f61213e491a96728b385894513a2e45150145c45c810449f2394172368e50e52d44aa424e5530988b3a5a4e4f90b11f27289905aada908c64d85a8318b514712c9d9625e846c359333e43b5010568b69da388b905b2949b0ed304c730c0b1126405210b28ed46c9996b2f67c88da2e202a587c92113345c6b14911729a2953331cc31d60ca254408619ca2a412a5d8990409862e4cf0ec1765885d8cd16a15a524c33e44c8a918c2020da9e9863cd1707c986294c726c5f0a885ecbb22e9989b24a1869c9232b619e798a35645249a9d626a2326799a46c34480880a2e4e45ec8b8ad98e54c918f31462f63cc9b3e53d0bb0bb5bc19e618f31363ad470cf11d2a45187c9369e82eca11524988d89b16e28c758214a130c1265d8c307f27cc13b42ec63a0290906a18398a992658c2046aa9622c474354bb2c622c9794626c5242a49d94613b2ed3312626c11a21c4f8d654c54d3b1760d14bc989362a66a9e61a24b45e9d6ad827aa995b3ac4183455326c0a90a926d3d56c770b519a2a4631492ce26c56cd116e45810e31ace3e42ce7c8c12f4bb46c54c4f4355211235247c86a97a5d94b08b0b92462dc29a6a234549190a913e5d85c8a91a22f42a45b92d54ca305e91630617a9093e419d60479193049a8908b7354eb24c2545185da2224d330bd08b4645b8b917626a105515312326082dd2526a47451d2d11e28a2dd31344f353ca7)))))
(br 128
(br 121
(br 106
(k 7 15 0x9a91f1324ac94927232a284fd1d2d21669389a92745c45c4ca8a24e45d193042ac5d92b099465390a3166688564b127c7914e214468a51562bc1e427cb1129214a10b12fc5d829c558a121c29c9f13d2725547511f24c1741751928e0feac8930b350cb130521)
(k 9 20 0x9084d4b723a4841252f0a34eca91292824d51f54ca3896a6e136b195709b8f2a894b28a25254c5a9374e44853b1532524dd3f3e42523ad1f07523e20cab09d4ec4796628a0e64dd3f1452745a85487910a908a989b28a8aa2e09f1cc93890854899162a2a3e0e68b8b30b10b109a94ea98b71cd2b05b9192c43a8369322a44fd051454d49d04c85f8e616e5d92a0359429583992b0d63b93e0d25488883e9270e65b85ba6a2648b4dc20a4dc5889f17e90821c8b08b2c4358458da116475214ac27d1704397e5488b84185749c56c2dd5347cb32acc109ba662a62da45a3e1564a4a295726e2224e822cb113a2aca993725445422d2126c5648e929222368399371dd2b0b116a22c4dc4648b304545115241195143c92a9a81ac9c85aa4224250a561dc4d8bf11e4ec46495a6e0da2323c850a725442dcb5045a5a4ea3e7c89485709d16a8f8959562b22743b88d14a4d52f11e5986092101c5212d4116398ab3044eab22b211e1749b11a8a846533444484a50c14d51730c15e1862ec5a92a11658a4225a23e9087311f16a4786189b14e2d5370b151447ca293715a2d52f3e42c450c5a91e4f82154311e11e4d4a2a3e5984845a8908b54e5290c34dd2b33c2ac174b5152156112a89824a413741452ab24d415695b1213f2352903cab22a4c48c4a5258a4224213e294b50b32425885998206b4ccab45c16a959330478f2939690792140ea559822751111d09d08f0d65a8cf49ca193508f156548544b529c2744c88b11126a438971266085589d14a14613a244ab10e295351525f84e8ab2865449a8a2899234b313f2b629e4dcab09908b5d5530992b22c5450b51322a52912b62cb747cd1))
(br 117
(k 9 20 0x3b42acd127e26650cc70d128c27e4e8a4a5215b2dcc71565988a82f9662222224a4bf18ead82dcbf53c9b94354c32c474b329e4dd350d11750b322c61d2912928e9f9522525085496e27e20aba9622a615282853ced23a558a2962156a38a196e12a9a98290890830d21121182454951523444da6e2862cc2886612c5b95357ca688e98626a4382251d1d418644891454c70909494ec4857129a265450638639525b4688b14844c8b54a42dc9d13709513a6182dcc331c2a44e93b50c2be9d8c71321ccb31591325049aa8a28a94a321762a29982d4608cb59c3058b14226a464468b72cc9d04593a6186089c96e2d44e4a50bb21c6198e4a5114ac29c4c8b30b323c4e858a6e1661da4d4a92ac13a9a87315b152418a313f4cc514548b32542a42cc9996221c52a425f8538b34ac0f230535060a6a50c9509525228a459514acc309d052aa29b92725211a624545712425585189ba3a4cd350a310e16a4ba8668820c9aae611d2a4930449da44459cada3249c909561269484d4ab1d4a18608ad14250cc31272862a4a531d1f)
(br 139
(br 101
(k 8 15 0x49cc589092713531d7330624261829464cb518213e1d44989090e9f8beaae10e24d4b31c16a7b94b1212da9f9694a42ec234ad16a21c414c11860a94a49f9321f221c48447b2658a8a16915239490afa504292768b151431ca525293a8608f13e21c39a8a2426186195612726aa294b0a94845593f2cc2a49aade9d8294938bea964e820d272ac948395430b33dd450b328a8a856d4525252cc34ac3944c8a29822be939561dc244830ab27c50c8f14a238ac8ed27411d350b515a252588488b115a4f823cb149c274c31545a44f9352b2514949190930a525c59c9f09331d430b11564648f1c4286534588ad5145148512214a908a491d2aa5f4a2a2a4684789318e0f962c2924c4ab11abe89627411a25a8a11a48458a6a0ad24d292a533)
(k 9 15 0x2b69384548358ca282745a8d60d61ccc70e527a2a4831aa0f720cc14cc19e4188a8e64d86791f0e526d5309109149c4e8a91452d4638514f73045156924ea284693a4d45aca58b5ab65f8a592b156548444d114550cb50b185a93a5588c9266384f8732426a82a54b14516950c54a56232558a2a6a09d4ac244ab49cc14cc504ac826c46a92514444992b295a2a598266a289994530449d150d5484b34ec08fb264ecbf0ee0eeb383f877152535370bf1ad3304fa320c624c3549f4cc28a9991a18e548998adabe625530a493a13e99a4e5984ec9f0c724c4389d8d6a189b1270a2a4e9e89e8c14cc2cd671330ab305591111112b258a2a28628a9a8b32a628aac8a53dd2b2ec5b42324d4468b1514a99ca09b26aa2aae1322c41c42c4e52ea2bc4ecc14843053509b0e52b6304304bb514930c7295431290c15645289b05a8b350d451594ac9aa96222564a49451592224693b45420c4b8a515923c50c5643e4a522450c528e52c45642c543304294ac932286b68fe0890fe2d45da86499111492b29a850ca4982292394990609caa28609624ec4d52146425223c23cab39436858a8a1628a8a10992748d4ccc3))
(br 123
(k 8 15 0x2b6121414ab082a325f85595347c8e92911f52c5044855311a4645049d1762426a8474bb22c23e598a916e4748c8689069489491d1664d854860a3a4a4b317422c59ab2266a388fa6a13226c549292d46a8a9854ac65d86a94a1321668e8d52dcab4ac1825380a690aa60e68f839ac618c27ca32865d9334ec5bc3954527649c524264e5048aa24b51d2ac13339519133514515632964ec3952b2729485f4b32768a82d4548a550c4a52b12b2ac1524ac598892ac468599292c533484cb)
(k 9 16 0x464638750a92c4514a8841952558559aa15423c544ab13a1a2399392341cc31cc589ca8ab994b2a60a954c418b74b423420c2d5512da2dd534843046391911a0be54a6604598eb188c8a2ac654c5b9562321825b8d111a398909394a42ac26aa28a29566082dd453453b05ba8a544565212726a966958ad84685a8be5594b24c52c9d89daa631ca31531354ec514a992b13b13b305210b14543054325ad082dc7362c4b4a89154742549095317321c831261213542a4c70e627429a398d52c4534a52760955ac5acc71f21f288854a9a558888d515646a665d828c142b7ad65146b041aa65d8ad9660e5132a284c9354e4515511214553b1351452ea8a82c54558c4555109aa9a54c255512862a6514b74b4294234ab4e44e4ac8b14a45143e5514852b08d25a4842567c92150d4b0ac9394d44d47115928a28a5593b464254a29375441f29a8ba94d1e4564891355b44caa613a26a7291a9998624252c274951622d447cc59a23586093e9989b0999111a24a8c111d4848305057547c26d111064855314b2924d42d6638d547429463867a962c46a93d5043549a91154d415cd2125618e7c855a3a5f8d525654c63a221aa256355110ab31d7d2422a4ab28a27c4449d1aa9a85489d29533105256a189aa52598304304459aa2565f4ab2a64a44796650c51a762f618c9b85598e29e5451f0b12cc4f88f84a4b32fc2cc8f9aa4dd3b1512522a24dd3b25a5184ed370bf4a46a85598eb184445ad1f13e0ee59a66a9859859a7620d43115111145354a196218e23a6a9534852b2ec2caa1847a6620a5984ac21ce55f49a88ca764149d1490e552c4cd2128a4ac9a8998a91334844c52b0e52921629592115259afa26656c95a7655851ce527e28e908ed2224d52903f890906998a314958c0cc9f0ab1d44145594a1354cd5b09f4ac438524ed50cc732d27)))))
(br 130
(br 141
(k 9 18 0x13d2ec2eca89564646b2aa2aa4d4734cc2ec8b0488e67589f9362a29793525227ec9aaa51c99835a324f49301fcbb1cc2e65d8c62e64986693612268aa62922ec5593309124c17a544688fe798334a90bb2845891122e08e2aa6384e4c3284f90f73449b03349b0f94e4931763cc6b0931531762987c8d126c1f2344a73cc444c31dd5b0c11a22f48f1190f92ac23cc315126c6087b9a219a545110731362a2554891ee9087689b4e42c4508c10bd54426c54951484bb0aa9332a219aa4a422329a8999f22922a455933344a74dc0fe2f4468a622c4382c43e4a113a5d83b95a0f92b48f30c3581dc1dd3f05f4cc152908f9224bb24c2320b730458a422667c976398334f90f92f46889986b31c444a892954c126a8a42126a39561a22a44643f8549225a458d334d44dc9d94515151d210949521562f5350ab49c2f47c88b5444d41fcbb1cc1f4c354c2665d8549212dd3f3cd1f0ad09096e1622425b9a21f26189126c15a618a91823445e91e13675824d3f0f90912a49b2ed4304cc5d8f32a5291222526684cccd122a88668d14446084d84e84e9622a5350a922c24cc72a228a5ea3231a514a382a5290a951d690a705595a4d491175514244cd544f911d1761e62ecb10afaa2608799432a426d4748414e5485484391a294bb0bd24488850ca93e4244930f9265392fc26654911182264344334f91d42725494313a3381d5470c14e43e4a75542862427b9521562f5291211822a42a49329d1d071152152408990cd2c44cc9c98256829458a42162085484932a44851108c92a10e9083495245cc12eccb)
(br 121
(k 9 18 0x8ea7e2f6186449371512525f89494e2f6b9a421829c894850cb11f2a8a321373e42c4a1a4224204a962908a950c28e588cd1767c89b9a24d89c93d1623b82aca991ea7813ea897623c4e57329e2742749495328a484cf0c14f4b349c29c9d8e624ca58ab0ec3e44c519222ad81825094e2ec530bf17c2fc56d451dc54c2a54923c14e1dd5b65c4948c8d60ab53c5fb16484444465490a70c1284528a30c11425b5511522ac54c55aea14e176c586b27d2109d2c6544f927e9b85d85daf64fc4fa86998548bd2223442a4f90cd0b72522a54504e8735a499a6a0cd4a5434fc4fc2a62ac9102b533504cd3e49a860860a7e28c489a22ea458949661593454554407713a5987c91e2dd3b0b70b73442a4bd16616e608a8859a8a679162a65142753510a166359562a62f44753f1513e4bb49c1825d53b25e4c454c5e4c14d4112aca6e1595ed4717b2a6a082ed294fc5ec2cd5350c2f212a8c9822a654a8a16b2a6459330c12ed5506091207111aa996b286c584ed7f2e650c2ac334b1142bd8a9b163164596b15c24c4289b953224464610b13e4354795d454c9d8bb4cd514851f)
(k 9 20 0x98a2e1f25444c4a92424a55508ca8a484609ee1191f24a46095a2ad270514ab45c53d270a29510aa234ab0912a51f08b93b19d5b58c49488851563276286aaa2e4849f0c10f72a4304c72528e8558f71822a5390a91352d6484a99660ee2a537286060a42284950509825e8c7151244232a893a286544f90908ab304a6952286a2a3e1371cc444bf0a90eeb3849ab60e6a18578d60e6514a186089d2224f9668b85f9452324849496654c2fca30a8966166adafe939670b396699854d2750c49d371371827b89094e28a684464a2a660a11593046d26654d210a29356855123a8fa765d89e8908ad1352dc2ec5e89f8bb3e459a864751f11917611eaa8bf15126a28a8c8588a107f304bb1351513e490aaa8f91d4cc9c9861330bb5442a52928e2ae5cca795513b28ea193e90850d190814c417676a422620ceaa89d0989552b4c114513a5d860a3a99a2e24e554a39512424752f054a429c827454a320aca665544dc9da725485da869089c9320559529089513926a52cb30a1a425e8515192828b982344f732c222232a28998a2a32608a0a966582b65151927a608609525983a8cb1122c432ced4844cc554cd296176a29214dc13954c8e8a9a622869f98226a4e42ecc705d9669fa2222254d290b3464266266a29960c12cc8cab68b8508509da2f24cca908917a2ed2901e5512eca79550bb4cc32d472c52149ceb)))
(br 136
(br 141
(br 101
(k 7 16 0x6086087292a4984d93214b2e6bc93d26e56c0c6a48fa25295a8e56ca68a4a6657c949511292a25352b1634d45453d59c2448a88a9a29895608c93a6097609b1e44acaa9310bb4e4910d14844c94a2be3e44c87d0998fe3583995123c9883c84a4d11224988713230c9b09d1769396a08a936989511492564d47c83aacea383f88b1822d44c8f955412a9585455526223cf922e4887c83e92a2668b9352ec524a896d484b1)
(br 143
(k 8 16 0xbf24c5cd212a612654c6d1530c74f42852120c9994d15303e5514cc59ca988b07caa21a2a6ae6398a993324d9f1060cd12a638669532a27c85b9a20fe5aac61761b354d2b0834e48c90e0a897e41a4e55820c4649329c2e45a98e2ac999d62429f95528e10e729212a65f89a92a14e458959562d427e204bf2e42fc3052112a5b82fc9d1622dc484933344e493935344f30c12d233472855a720e64e840935049ada5089c972468274478831727c822c730732045aa420f24aaa22a251c31d4d1762e51904647717e5884a9820ee5c853477284142b490612a4ac992dcc3)
(k 9 18 0x91254234d111607f4e44591d0f9244ab0933942422aa688ea2447293609b3e445c950a71ac255350b714e4cc5a8c117672815e4993622c358f31351292da4d9272ac1264d96e68ab62ce1862b630c63a7a1e6244b126c998bb1dc13133443868a7a4d9060c62447291e13d1734cc7991e2dc638588275191da2da468728531fc8f30c22e558d626a0e66883e49a845aceb18f31671ccab29c12a9088b8a8a424f445cb91dcbb09e96a2dc668bb023c7f2d2b68b52424e48c95130c4549e9511cc30c8a8bb31c9b4dc1861161f55b266588c713a03b133354a106a9564653104388b30422ccd1f42be9982dcb38e6a98f328e7594e08b9863b83b9174f4bb05449d14e66850a424c445d3d057a42aa9062be5a9271720be608a69511ccab1331e6758559060b92ac871161562ce7592e0e62ac3cc4a9d618c49c832dc344af18e1215cc9e976358394398589694549c8588a514e2dcb53442aa2c4d12e427a2a28a8d64a43ac3e94e16aa399a0d66385093d2ec4849c8338bb2842847d0a14c4c326d2b0f922a4bc9c89a9155244fc5552f4f4272525154c4524a8a6624e1271f479b165441fd351151640fe688770f92524fc489ca1494551709d1825448b5541a2aaa7a0ab52420d3f13f2a6af8910a4abe8b8f926a98898a66ad8b495b29628eaa8aaa7e27e242aaaa2122988a38639534e45553557c60d275fc4cca39392925451907f1e60e65385891623c4c88b89f9e64d8639561472c48a8b913261a6e22a0aa9495cd150b551c9489f91509b4a5831734f4931391492aa49857c9b4c5530b122a7589c91d1ca24d330949ca474c359cbf)))
(br 121
(k 9 17 0x1350d10a791a464bf5e457d3102ad5f1fc27d3528429e464bf62c0ab334e51a247829647aa62a6af8485511dc4856d0558fe2349f0bb4649fa6e0f92c426e589a207d22ccf0e52bc53cb915322a176949661824542ed331dc252599060b1344678bb28e4da4e16e4649388a93327e2529391953c11e4581dce527e5da6e9189884d86189f136464b11332ed3716609493126c5dab630447a2a13154c94894ab64d44a4c5a662b62665589b1769b85253352c4d4af9374fcbf45c2661428a859a7a26a4a93a26652c0fe22c6b11526d571294fca384847f4dc1ac3e96a5884cca713362c4f429d470a707f2853354c27abe98b57c408fe0fea889c96e8a84653304a8e61f4b111930c14e3e9569b89e8b112a4e98209f29c1824e8a72ccb90c115f26a2dca713d09c899304a716e3f85ca8e4a426649cb50ab266728b32c4d11150b94a41fc4e8fa0812745789f2842dc22a484a58d60fa3b835a66c586885590227c26c77284b117d11554c94a626685784d9622d41624fca794229c5aa5213612126d292325984f8b31291a45455b23262cb9127093916c584e48b30d3726267a561512ea4fc909f21f226aa8b32242545891274a4ac850a721f22425f8a88a899e5c8544cf2d4156b481e52116aa891515117e72962085116245511ca254bb0bb0e52943345f93a9a8e21d618649c8b2561161a24852722e24e2fcf92ac49c544ab2ec272484ab0952ec61a6a3f828c6b1d64ac4583e4bf2ac4e45098622e48455972186598938909562e4d104e9221f24a4b11420f92fcb92ec8d1351755442fce52728c8728bf1695449382ad2725658ca899a24e5a8518508cd4a45ca721664ad150398ab54c958b91754dd212dd1f)
(br 117
(k 9 20 0x8f306a78c19312525544c499ae65f8a894b28c2eca394f0ee23d530a39a24e432c9f56c2aa2aa489620b1354528a891a5d8aa93a598a7334608609aa25c3442646b59c5093e5c89396a0d5172539062526585c95e12a12a6a8b93164a4bb09d16a2945d98e05d9aa7693d22a182418336a893e13e418d12e457d3307331d7304654f28e32ab3a6610693899a42c982c44faa22661a23591a0c10c11aced27a2c427ca72dc4f49c91508aa524e48d15f56c235511514cc9a899a4e1628c8960d9a52358bb26c0ed3046b094abe5d85da2a1821322c4b90609622be4e9aa4a53318cb309395f29e5d9150ee0731a28a84da962a257d3929c22c454b356c18d4708d06327c578b38fe1dd3354c2745884b84694716e50a521392cc9097222a4c95330d2b12109097e32d270a128e958938fe14f48413922ca74acb712b465230a326a4a42c46392b0b14d42acb9132162688e226a242a8894a5626a638fe12a4ac4ac8b0b9252598669151754e4c71a213f20c4e4b325628d2714734e272b894d2529a91a1392cc4ccc74651f1530aa9361364f88d2325988a88a93a4f49493332c1826597f2ec2e457c8c9821822ed271271754ccb5099aa62929ea2a9584f5592aa52c3051947d17)
(k 9 17 0x3b449ccf244a38939ca24e94893a6e23a9093911d296135474599192ac2349105991a3e48c859a6a9c859935232728a98ac83889533d5107c8fea6863872a9a46855a325d87293913e18e17e3b89f06a93e5985f92147cbb05896647c2f88f85997e27c6b2ac2627293923c2ac5f86b0bf12a234bb0b328c8317911e13e2429b92912cb584e52117b4d47283587291e11e2929b8fa4f95613a304528a4922638558912fa9884696665a4e25e0ee4648f95b2ec26ab19861862fc558b36343045d86b11e4f89b9962320c1464bf08c9861fd3713547ce545d330588c31ac2c4af1960ab1769b85eca1055ab24ca7a2aa1625995f525150ab1365a85049aa660c34cc558fe22a2cd5730407730c578668b12ac65a661864d9ca0508d6618af0ee2cd4b0cb02c4608ed0a12746b15114913a32ccd06b484588fe55a6654c0a1485331152424cc632ec18b22a668509da316679312ac2e4bb20c077304b10608cf1aabaaa219e9083586a94b5449d099a425d82eaa9a928a966938938355215ccb18b595312a9e82e53d2b29983b96218b2c654c832722a622ab984a5632a29c8e60a131c1727caa221aa2358531062a29089549c3e49c9694d43351916d12a12a8c94e9995618e0908bea989389399ab19564582ac9513213a2e45d8d12344fc9c94b2a614f3052124e2a6b18948d52c4b72cc0ab1c43faa22425c83f9194a41335641fd395448bada13a2c4274b91321f48d26a2421722653f2dcc347d2b047ccd1663e53913a1374e44089d3944a4498949623b445d3d48430c9584f8b11666588f99a18650a2a0e5454598538b328c5d829cbb26e9085d8c34fc24c90a9625217e4dc8faf64596e24215b1ca5f9211375cca797629e5548f09ca524542ed732cc2cc274e512945c4a53f24265a4e2564fc2664e85da7e4a4609ca1322e53946523))))
(br 138
(br 104
(k 8 13 0x1d615628e6589346c2ac498a347c2a2959472fc8112694840841a8e5e855a3a8d8a30999022faa989995151c518933ac7f14123a22e4742ac40a529589793124c3ad470750ab0ea2051d11d2642625249312b15154c49a8e94a364d9230eb25231246c2ac4797a2c44c84c8cb5a42665f8cb4a5470eb18b1d6a3a820eb0994cd412622a646d515ac4a4418b3146484bc8418b3146a4a469383e93913915325649c0d68dab64dd292824d894a761324a5231391294eca311b27217e4ad2903352b4a4992822a64ad3b2acb7)
(br 96
(k 8 14 0x3ccab26e1392ec4e4ab4ac4dccb2362561568d85095654d211492b29882592b56cf302552b11e9898623e13a5f4e527255a561e6a993713946d5109895b3cc3ccbb196a09231fc2462464ec990b33cc5da8208f3b432c599231e6a0a921021e42f4a0912a882ccb117a3b53149c262958909e648cbc9510ab15508f9e60b691af259848d3b03496679ab22ed410ab1413cc9b8a9a564491b0bd14e0e6598ac8992844989b93e31d392dc27c514b30f32467284c840a461029d8729213cc63a820b32ac615371d40ab394995941e6ac8b329226e484798a4966a089d89d1453cc1763989f18632d652362ad2b2c4186a3897a662fa4bd1b1650ab564f308f2ce4ccd08990f318eac8b2a929d815697a6629279a820cb23c1eeb292711f5654514946d232f519)
(k 9 19 0x1e64cc32d2331e47d4125a282b2855a72102ac91b040a4e11e25259a4646d492ce0a09669191b4fc23e799592922b619a9d8cb48c18691a7e1ca5251b5c45c4618cb0812f4668914ac3345d8c716616e2b2b885d07f0f325648cb74e43c85b9394a49397a18e1371fc23eac8b32dc9497a2d25d5271a43dc0feac9452aa49c564892f4bc9510f24089985da760ab2f52b18648ced28450417a32c5a525246b88ed09f17653d412245a4768f2554a287288f94f1330d2959560f3256558e212b224b394f1755b42dd5554c1e68f92b24a3c8afa8aac86245d92b1e63945d1411244ad250bb13622eafab2a484887915322e27c4a8e51fc48476aa21e64ac9b91b26c2b44d98909149c2364ac7f11b49c790a089b204a38939da24854c9db2a1272f472895595515245b80d2558fe2560692ad1726c204b75653113219a554618bf0e22be558bb4acad8a49d64ec6592326649c9f09324e20465a7e17e33c4989b0af93eac93719648d17099861902be85452556426c9317d49c49d23061902484b72cc0bb23461a8e11b51c32d2b1fc51c8da4e1ee2429389fa36be895ab248cbd09992b1ac2b42e88d06b2241ac810bf1c55509b08124c57c794c42ac59d1b23c1e49396672a520f309d292918bb2cc2ec62c3e8a093b2441e4b3524292568711544cd672f4099a3e478b33cc2ac9f09f4dc3cd451769086186191b0c32745589125448cbb13e2526684f99617d24428a4b839a52618949962ecb30811962445984b895123166488990cb1c47314732a5a4ab2f52b464b1)))
(br 124
(br 140
(k 9 15 0x121166958a18baa424acc305c890a8661a5a26a2b6a09590ab4749d85ad8b4ac2c4ac9769981749d8812cc2ed430bd05589d10258966266668a397695a4e32c0e550c9098628a49cb31431431da9f876a424b4cb1562f4588a095a6596723e0e515a65a862c6474b30cb23e59c90976998504e51291662c45da8a266b48514e555c5644089999e3b48fa5a1562cd274ad171310668b34cc5da8a19a9382fd2912924c32d470bf2ec5951f3944cca3a42918428e512d1624e8bd04e8b91469992f5442c497a4e2662a2c1858aeaa285e85ea3e0f22f45c9332c521094a3e2e4a289b1665d82e4544a093a0815d54549c56c30d2b1769984dc9d12f4a4a2a5a0b92241e4a29472c52133c2ec4a48f9472769689111f4842ea8faa25f9e612613a2e20fe9895159cc31962f432c1565eaa22e44d8c74bc29294945262252a884997623e25ea89220913949684089154429d4551cbf1450539564884cc9124c245472e22669899a17251c548a88ed57d211471750cb2b451c2a97a174912660bf244a385f9e62ed4509d28a5d4a903993a1e52d04992324432d470659222b53318d1d4cd13315f51c22c97947545212c51b)
(k 9 16 0x79a3e9092912b2b68d8910f313d2aa9099a28a7283f8256558c32c4598cb4cc4ac4693d2ec30c24240afa2fa65a522664ac2cccb3b55f14b0b11767989599e4a47685ec948933cc678989762b64b49e8cf4ac76a8a2622ed3f09497e52c76a4214d32c256408930932fd2912d0c34c430c5556d4a55b46c9b04ace54a4b493f12b1960bf2ed31166a291f13f4f446ca5a3a23e3129e88f9621622aa40a5227a2ed311da9688f8b313132d330bb0bb4f44f96719613327c8ea6e23e988ba91b23e4cd55484a914515b026cbf4a4988cc9314f4aca8a9f898879a66475750ed054afa3b5295a424c17e9494b514998988a2b02b3823d311daba89499a8d89285c9714a49993d13d28430c499622faa0867849a524f4ab891a362d6565334c4e50aa962196768cf13f1ca5d86585fc5fa7e5d8a991e0f32c45d8a9514294b94f4514aaa367991d32a6043957133a614a08ab9670cb57d450cb5b42ecb4a3611b2d2ceaaa948ac8b5aaa52d1f4854304c53304aa564195623c46d4317e2460fe27a41a8626c4c52b143484bb0ad97648c4ac4099e28a485330a2a6648d292cd27))
(k 8 16 0xa2a324d4c10c15049485799e131232b187326c2525c8d62624a4514b1a32292262968a917228228a12228a4596267a3217f4d4a18b1514559570ea2e51917549cc10b11a2215294ac126a18469351824b454a5605ca8a608a946420c464468961023048c8b6ad85141cc912c4468a922d2311d1369096609b2ac948932860b14c42ad290489364997e17e90a3624e2fc9891b2ce1662fc46cc115717e20c8da421ad43054a864d89688c9435151f0bf4ec304464244608b91494c494962a292d4acbb0711551769089a840a529889484a5452ec2765d8ce28a4a499a56126334ad2c42a4910b1264244a28549ca0b126c25cb312920d2b34424e988999522629a89d94316290893943504c11452ae4a45f4c59451754c53311e2522525484ca8a2c543464cb))))))))
(br 124
(br 97
(br 140
(br 102
(k 7 12 0x1332860af4cd1b24c4ed3d20a515510828a1a7a308715045145148308317c9b89d91e9981ad2b28e48c86a2228a4893a06b1569585590628a51c2b51b26c4ec8f051c9b49c8b92b28a1368da86678484639122ea56846c934149a81a49110d28c9508d922484bf0ad12a4145444a941264b70829352444c9568f824c8b0a391e19245a8a0ad414771051d41ac8f8774d4b1)
(k 9 19 0x46d2721a1462fc4aaca099aca42ab229a46c2fd1d0999568191f24643d8b2fa10a5c84aa1a17e214b3a360652c4b395917e2041443092a4eaca27648c4ac4e88d9569388e91b4cc214474752e424e4ea1aba9220795642062b68dad65648693713a236499228280872e49b2ec33c5c8988b2a560ba0d63a49515f5344c90554426c299761322fd470a195123c2accb0ee102154b34ccb10b1166498328554049110114308125483021d1b26641ace23c5984a849d51564999011ac25459aea24a5f84c9514f41c44ca0a17d5ec498828e64d4b29230be965246ba891b621a88098b01944b23d5f534245250598ca4c9624ea8a12a2bc9293528a076a4a4288292a514bd16d13707946d31071514564552c41764293528a5ca420a311b22408e976408c95944495a09511e448989da5e85184d90e1462ac892e4850a6aea1742ed4526a5889916d27631c64486a6a1464ed811575944ed250c726e224154b1135435590b116628c6397214d0e6808a6aa21651c49296212a86a8a4e8518990a3935116224ad132638b10b12044946389523c2b29b8638d24e8154b10b14c45944a97a26a1a49d46c2769aa523ca5a2da2a2409810810fe348448a893b33c911430910f22253312b5b41753b404204930828489461e4cf08124c48cbb4c42b288848c23ab228c5f9021845d415a809251e4495111a4495450a8ada5147106905b8d6a289e8f20d2828a32644d445ca19595948f88702396623d0513b28c47ca297e1594cd23244594829592249d08f0a3264448638a32445944dd6b2461d444a3e2ecbd09d13d28c31ca291b1465d89b95e13a23c274b715e999922b24ec3f93111f21c13b18c9d2fc2664e94611f11f28c4eaa25644891213d1ac21cac93a2665197609b2ed212e4e5))
(br 91
(k 9 16 0x13723ea689097215b47c52c498d61ed1f1763b93d17129a4dd2b4cc52c2c48f86690623e4ca5629a176959360d928e4d8aaa569b8bf46c1ac4ac7703ba664f43f8459b29b89590613a49cb30bb2562e41451b2de8f88d89693a5f9e61430f3485834dc4e8bb17e56c99a4e27e4841ac4e87b0c72ed330c713aa59290b350d1f0a197e25249d1f13623a92a368289589909e9329b84c97e2662649ca3e9188f82d51f1b28e93128a23e9693909b1470fe9582652b47c4ac8faa64a44acbb11f17619a418b31361dd5b12b12b1326c8a88a123a7684589b51c94a9648d2705a895a5a4fd1f28a2ecf304c97e1dc1325f8bb4acad82ecb513a1326cace1422ed0510547c1326c88f93a1b24499a8da1a25a1764aca395f26e1064ad6b25223ab1895ab623e4ad5349c2a60a1112a689931d1f039a3e5988f9454ad3308fa5a4344e8ac96323a9b94514323e27527039a6e4a52112912b274a29374ccf340409e9122044726c1ed7314b06ca3a4b5435fc0f2194908cd2a660c3351b2aea190611125212aa695f1452646b12e17227a3c8950b9484669060830fe25d974cc29a57c6b2524da5614d286358359712529582746b1ec20c5652b22c52c958a6306a98498831161ecb347d0f)
(br 77
(br 129
(k 7 12 0x4044452b15328e4dd2124a2568e84f4bf27e0d62f23b4808fe4f537080a424752b15906ca8a9292b56c43d4757c90a2e28e8892b23626e43c8d9213641424852b26e4488d95b24c4fc4ad0f2362229b93a2222568d895a1e768959472b64745ccada2e80ada15f46ca9895a6e29212d58caca6e88898a8e14759d1d11d4fc54ca294743d51)
(br 141
(k 8 15 0x56d250c8ab64a47696f24e52d3121a24e33d370a39d22be98833a4e05a96298a2e22e2be98a4a26294816d52d6f33c5bcd928e0ce76a6e19e3b49490d24a65833c668a398e52c4aa1a4a490831a0a15b2ec589210934a51750d970cf045d27524a082a696a4e9887689685d91631c5151749cb38774355b067abe3b5371470a1514a08cb13959cad8ea594b38b125236476a6214133ca3a6e1474dd495b457c2ed670bb18c6382c55b45c51461cbb96f24d290c73b419ab892151d436ec204364b108b54451c5a89d1169497e13133c26267ada08110e67a862ca0da2ec6725a50ced13104a97633d0d17e50d510bb14b33c588a5a2e21a16259d171fc67c6711728a438bf56c2da8b9434a4434a192751d2b)
(k 9 16 0x10f25a22e94845a624949f880a1a2529b8404564c71024a44b5374742cc51c8f17e2ec8f17651c1d4cf17ebd87f1750a32749693131d0d14521a9f814618c8f0fe2ed0d54c11e808948da20ca382d501475210c728a1413949c849d5b5149f9761ca1629c93f0932b29e99e2722725a94524e12672a520c72527293f19e14a3ca4212912131c7904e4c724e529ca1594e49113a24e252729212d41b458c550a53944ea8a80a2e0809ca33ca890d10d3653113902951728e63ada2e44c46513a9e85ed3d2e62c65cd9b063b36bf867ad654ca3a4e15357c33c62d3d51ca6a5a87a861560ed2e4748b319e8885a9422be65cd9202514a68fe3221167690156c254bb19e8683a51121c1fd4324214539426249ce533c2daada5a4e428a72893a5a1769ca7a17523a5a9450ab29650ce50a6a8a4ea024a5170ac8fe22227a3f93a0be0fe4a8cd43450d5308893a13a2b223aa61fc1fc2f9020be8697617629a768408fe5c8162408a15142ce969452741764aa1a2e4cf0814a50f10d2a62fd474ac50c8e92b1534444ad4711109492122cb59432a6cd880a569b857d394341b233d2b1374153f05a85aa8a8093f15f4b423d2115b2744dca297b17b50ca993f2de0e55ed5b12128a5da7a1624852945c23a2da9089d25aa190d43cf3)))
(br 147
(br 95
(k 7 12 0x8f26e8ea8e90880a3e14956d174ec22e2ea8fa76a98a391f286a59162d49094506b45c5c9374ac23ea994726e8883b52b04747ca3a1a21a50c9e93748c2d4a28b192b0866c906a991e21c3c88b0da0e2b484796a8f89aa5207b364888b151d1b236a495325222e9890127a4349b8b5886a9622e8da8607728e56d1b2d61ec5594b08722d1f11720247c4e8274a516a2ac4ca1a08346d434ac7f)
(k 9 19 0x1762e64786688f2e64481622b48f12c4384e92131c1d84195108f2b51b65c14a18ead88f20c1426389d11723d7d25209d2ec47a8a9e843d3b28c2b6564a2a2e434494829011514348f09091e11e8782755945c5fd3f4f46b08b0a13644ec9695114216245a020d91655cd111511392223b573484918cba36112868cba024781dd052b44153d4dc0a14dd011452362e4508872ec869330cd090956a285590214145c669112744843b88ba6250c88aa62625c8545113a42ed1b0488ce08e578238fe0bb3a57f0ab334364774348305588145c5c91d0b914227511057a229b82bd4b1763343f8ad97f19a4184e9161dd0d058a8a204508988a12e452d0d43c6b4ac12a0a322c8915c272298a11022b86d17531c8914d4cc4954923c14331c8923654c871391122948312918e9e84048f10656821c5d90643420c8b4ac5cc5b5370294894dd05175276638b910546c11695a1a3b8298a588090d1dc494729652eaa996b28625aad9121332763b852cad912638d615611e808359160c74048d8ee568a98cb9435acad90610531d3d08306b4352b11c2866387707754c1163ba6e4344dca9863877224284836a40ca50c434895cc8f1332862963b841a36cb82ec52906162458358872ac4ea560d606b31d011161dcad10f0a5a1e639374f47111b2b212a09d435590b920d2b16b296478ac882a6621e95912256a18aca7a2b4112998ad95a15aa18ba96552c4352b4047f47c4dc58899a022762769b94b2f648d3d08ba7aad84051f11f4cc91880a6e5689d84f5015ac4155b14927a4ccb5899ab616b4ccadafac888f92523aa583b9170ab404b51332024ed7b21a13d1ec45a46b9845c8f09d4f49d8b58d6a184049107920c1dc6790a02c4672446b10a5585888693733c8b0868ce0ce4193a10122caf4acb3))
(br 154
(k 9 17 0x40c9985553347c91816687a8632232287a3e4dc91a7a0b146c9991f14243ccb0b34850f4ec9f90d10d4e51f01dd6f47d3311d40c4853719627691ae613b47c50d292664948e9232062868d9372b423a0a54752d44447503086a5a40d6327621a59d4510d23eac84a8cb1722b422cb30ad08b284598d610e2549e8cd20d0f09696347c9491123a5f443d4526e21e86a029589b86ca364eca190d2023cc9588693b48c46d4708711b2ac2750509d12279890a768f97e26e12a12a80a561061dd4511b2562accb12323e4042750d2225f8a89214f421e589412025684a88897e2ac20c5f94a15656a3a17e1e68f855d0348c9988fa1e5184c50311d46d2511f20a40c4752b0a54349185c88312b47c65a1eac8fe24615a46d3711b50c4cc404ad13f4c48e9591394ed1f11b067a36879960ab4dc998f308348c2ed431392761b2798a193b43c2de54d3b4849186383a8ee99a3e21e65ae613320a8f8a18bb11f2869d8bd906878ada064dc65887a469e84351f23a1454b43394346c23aaf94726e2cd03067a1aac84dd1d23e13a86a0208719eb1899a8a28a9483a9294c44345cab227a5b4ac93157c176a99454ed0f4ac46c9b9010a52862628d96313a13a9f92d0a54e51f06b09d1fcad91b126819232fc710bb08784e95e418b50832ac514b1041a1e568359721622b4774ac1dd370b11562b42b48792228ccb09584ea7a25c56a1e598275032fc63)
(br 63
(k 9 15 0x5714a2b45183649984c53320c3583b8832b29ca2e0d646d0311b4352b11b09c9e628a4851b45c46d0323c24213295a2e24256ca58a2a4a4744752b40c4dc3652b2b651d1b2fc0d6ac93143c52c9e887a8e49499887a564dc46d0d32c11e8b90f08b91e4852121a4949491d1ac5d91b2242ec474ad2368f8998a592106b5145d8c389d20d1708f43d3d13d2466587289d10f17c8691b1630ce4843c8e515a1d28d85293a418589969582c45a8e51294e412c9c91f27aa592145c46d0d2fd4311b11b40c8890d2520ee9184349b898a36266358ee31645a3e0d6a188313715a2528799621e4cc4cccb28620a26e86a362368191222208f976a1a1e56c52c5594332c47c879e62b29b83168f8cb4452312140d3d0670674c40ce4f4b695558d1106740c47c33a3a06721ed8a1a13a44447d5328a14a9b84195613a5150d5642ce8692115955c20d2323e47447d1b28ea184e88796a2b45588ea3e4dc2944ea1a80a560b113a4a51b098a369b89ca2223690852d0d16328e959532861e68284e56346d1f155137484a291b48c5b44aca29314844acada461728e86c93146d032fd51)
(k 9 17 0x15523a4151f11b20a47c88a6e2424c48e9454042464796711b1dd0d0829232224a4a2a6ead84dc91a221574dd2120a47458c2ad3309d4151f1112466586591f0bb276a988f972196a2a1e9e8434f310127a2b20f62aca5126828b2a224744dc9da7221e86a3e2424dd0310f0bd4dc56443cbd47c5d93b48c1629193332d731230a0a0a5642953b2c64751f2620bd4c48892d2421b28e84e9551268da062424448e93b404bf0cd11d0a213a51448a1a23a5151b10ecd8918b293347d5910d08746c6712310d46c8fa5a2ea2ca35848cb35141ad370b11dc2444b9721628d89193a8185686b13a04e8be1ac8b1534ccb315920c2cc5286725c0d65890e878122aca224749494511f46cbf0ad13a514728c90a290625c8682ec912ac2cc9d295014ac46c869372461762cd2b04b90d10e9f88296612e958b6a368f82826395347c5693127a4a4a291d11f4ac4b50d4041ac2c4569961ca274b990625c2e69c92123ca28509766384192610613aa28d60d6438970a58964793b09732d3d0d913b4842453915a274b313d1d21064b89c96646c43a56049a8a4e86c9225fa2e11217331d1f11f2b4224cb0cb0d62b4b30cb11d14b48cb308f1968b97b17b28a9d83598e23ea9813c8314621cbb4f433cac84190e25c25ccb15910e3584e8972a659a56878679012664dc20d1b06c96a2b42b44e8b11b211d254a2aca408bf27a1621624a84b9012d44e825d2b10699ab209d20cbb09d15a404c945c0d6b984ecb34f45d85146b4ac2c44a9961664184389891d19a4195a8784b53b08f32ca318d43)))))))
(br 102
(br 121
(k 9 20 0x544af24ea791e2ac2aa8785ed0f50c8b9360a2a3a818aa87bb1613694a2e5f88890f10f2be8d89f252ad9472a64fc97857a2e222939361362368185ca1e41828a4f9531724d8b70b725241a8605589b45c2ad532524748d9ee5fa620b926c21e4e48b936948a197e096a529785ba1ea78ad91723622e4a49f93527253cbf04da2ea19ee86823cb916a2b44448b08291e0b511a4789d1728890d28c11e5883ba2211e8699e23622e588f7252558a8858a4e33c27a81a422be8292923a1ee8682a45c99e4fd1b0b113e8b93608b49c4d83993f09b22d1b21a5b81ec434ab2521568d9233dca38889231125547ba7a5fa6e09b12d5b45fa225142fcafa3a46c4b4afa2e1111114ccab19e51d2705a9b256449c9d2dc45c46c0feb295b2ac56d453642bd510b151c2ac588771069985c84da2e51454d1b3dc1728899e4a53111713926c90867a3aa1827c27cf70f72fd171b21064a5232421722a48b9371b246c94a3aaa82dc4f91213626a26caf1522d4cf0a796e2a4458cf0ee3164b84e8bf12e3989f06b1722fcab15126a578a894f17b50c545750a54e4968a8a7e0b71cca1a8a4d9ee86a561722b415a55895962388a884f48f1512b4419563f8479350ab28c8d2860d60d62553b05ca225583592d46c41a4e15a21a3b83ba760ca5585310654817c958530d61729a88d2ac28ca92864b89f86b2360ab4142ad5315327e8682250d20abd893a36a084fcab0e61563591b0ad1121ad410e46145057527a4849c8a98baa7e2724591b25ab2893aa2328bd88697b53c9498b0ab10693893a369596e11e0e25689396211e5c85c91a11e5499e1691513dcab04ca562a2264ab4342ad3912d2868b84fd054845b42349326216ab1a361374e49f91b11b275112fd1f)
(br 129
(k 9 18 0x13b51c8894e11b4d4f709093b21e45c9191e11d53c5891725a4849b058a1e25a8893509b45d5b0b9135444a990f0a92222aca8a5a1515544793b48c4ec54d4f1569087290f514a714304c871514979535442acd117145ca082b5174b4475212225fa7a10f236ad820ca509b236ad95225e51c8d88d87b20a5493b13f2ac276b6ab61523f94e13615646cbf0a748491aa22fe4ec48d5b4d429c12f26d8b11e51491aa211e26c5c52321e54a9e18e126358a9ab64ec364588cf46c20c4994e23a46c828a28b145c9b50d3114f28e46c20a514ada6626c8d93b23c13a5c87b94726c8d84d98e1352e4a350c1164e89b2762ce514a1848a624ecb911d26a514ab15b27e51d1b29c13f2acf724631c1567b8c90ab24d4515f46cbf4641fc538b10a746c4f8a395e0a894e3dc18d472e421c214a713256ca38a3a9aa2825e7b857a8e31a364d85485f8ad27414e4c8f70a721caf84f99e5c84e8678f762caf0539362bc2bcf746c8315714d46446446557564908ac96d2ca888a899757c1ee0f75151912c5287b9020d9215210d92660955445f45a8e55646b445670f746c1ee17e48aa21d423a7baca1362327b8fe222214a702047f0e2a89351526785655128a4d4d9052a3a464a2a662a24853d4c42324d4f7266749569582644697e2945884f91e1d22b415ca92221fca716915127a9095e08e4842c57f414a684ca7a14746d2d12d4bc51d2122ec18908a754c51c9e8d94442fec191727c24228aa691b222588a491136413ea395914a204469ee259361ee2d46383a8c9132538f612227c2c4e516d48c4b53120a2be2623a89f48448453a7614729c544b11328c94611929c29c908a09ca9e89a8a8a222b2445332c41364f91b1674ac569b20e54649e8a525a1d29a8969354acf72ad37)
(br 101
(k 9 15 0x9a88288e9568c841a862d42328d95a112264468499412625488c9172ac23a43c930932a45196a9485688c90f4a47f11124609328e8da3227e48ca1a1a12648c9993127650d2f039a6695846898a369493d11b15a2629493d43ca71430a3a3250c2b5310734ad1b0ab26e46c489452520ee4fa2e25a2624d52908f46c8c84a452a5a9e84c91b2560e69ea8a879620ad50c45ca92320912b451a8256a620964789111b1562f887a42548408b515a2a88289991b2ac8688f1630e621c52cab286638e2498254122b19562a41945595a8c8a51322322b25588e53814a8b8a1a0a5f829d1d2724acab23410e558a312929c9b8489161260e60e621c2792622d632868d88c8b3a1e479622722862a9871391e44cce513348c9584353952c25258a1e1ca26e99aa22569084a56322c7f47c46c9995f15f1cc4e4a2824d451452953150c2b45649a8932ac0fe12a4993514525c12c8f2ad3308d95a2654313528a58a3211b1192ad332964ec4654313345c54498a3a2661cc8ea6e1261529984995a50d1f41426a8d8184914ac1365593250c2fca504195654852cab24c18c5449a9432521323a9264acb5434f7)
(br 141
(k 9 15 0x16e988b188714e22e2a453a623a52b0998d6099abe0e6a4ace544a70a712b4ccf746458ca987bae61514ac8343410653853a1a232238b18af0f69984d4a71262984cd2b12635ab60951cc28a256a88e653a6e0934649b91e2a605954d2a663906126688a712d2b5630d115a15a8cb1a15a21ab98d14e4534a4853aa61632dc831852324b5334ad1f11f12914c3984e51f20c232484935442428f839922538244468e643421ab391f2924c4831266c80e24888b11f2347309595f49cad827ac6418b19267b97e23208314e9892d2c6a386c86cadaa985b853ada49854ca754451cf74342429f8418b1926a3a32b382722be98886aaa524d92fc8cae608791e86886886a8e272145144aa84710e969b2262949060d925e4e453a1a4a44348791727ea294905399e23c8b9291294642a6678b122e3b894aa298926ad87b8830f711129cd90d956c6780a6ad886aa26c85450d33c20529086ada49c94a8ea98a888688791725e3199e21e29d2914521a4bc5b5173dc63d5b58d2b0910ab16e6c83a94e1222726496333c294f74dc43c4842a5453241e4930319225688c90f0c945cb1063242a38498c914a15343c90a8e538948930d951c51d5327e45cbf09314a4a4294a72d43dc534d92824a4a38afa5628aa986d16a48454d0f2dc17267833d4514714ab8aca05333d5b0754a4c750c9b)
(k 8 16 0x204cf20c16e282b19062da2b2a88e6136979353dc528b70b729c9a9271512fcf70a733d5316326a9482dc4bc244831951ccb5ac64d4f74645145d4a2ab214e0d68e85f1064c496ad61629aa6648443426a41aa62a63988c89490d20c9793b12754d630b5a3a99a3e0834cca789989fa9a53c7303fb162660be6c90626698a4e13317c4348314e4b5630388b90b720d1f17e26c53aa68887b858d1f1cc2047b8b18e64d86b1271391cd7308c8950e2316938d62b53345c47c8c94315b27654c4593925a5384f8adaa629d0f0a743411f2245388f916ad87b20c4c48f9192521ec49d0d2fd23)))))
(br 92
(br 129
(k 9 19 0x13628c29499ab24d45a821d3d3941062b24d8b3344c088ca82a286491917e27a8891b5441ac51a8e28e4f44ea5a544544e50989464289114748519090a7a9a8215211252748d02f48554417a989473944e91b1fc1fc464c90519214643d97a1463193b06b0f6468485512ac3cc51a6a9984c4bd1461eca90a50d11462654713d4449b29c17ea28a29660a728c5149b1669688892524448c1fcab12d24a4d8b33944f49683a95e0e2a8947484b109d94f0968c59372ceac93b4ac6b2ac2564b82b238a3a554a09252444848d2cc2948c8a92465389692513b4848e9461454649088d94a1365149692145c156245455ac2ac5191b4ec1569882452b544514a8a428e81b4e51452445489d11a24a908b512b24a1529094aac8959571321cc51a465f810a8c842a4a23248ca393aa28a891914526c51a5a14a5a9a214e25a22e9891b20c51850c564831654c4e509f51519085474c93dc494a08652220bd545311454d43a84945989b5149d11b5d4495691370e9514a90c09364444d48893a4c44ad5111d21ea18529529684b5112625a9da04e94525a2845452113e959061ec0d62d42354525a1572be35a4253c23a4649092d1192bc4693b1ad6709128454a56558a8898a6a2ce4b44e88f4645494e27613a242438438a8ad63592d2b64191b50c1ee4641c55111d2144ac9d5144652d08d4845a8a92cccf)
(br 121
(k 9 18 0x8c945095a9a3a9221b411e2a2a1a3228a9e8a2a3647c4d50f24a43447d1127454442ad228647c5d8a893728c53a420bb14e8c84d91f28c25657a2e728488a894509ea4a90872a1e2428d94e24e50c28ca28b28e528a0ea5992209751492a428c812e51457a564dc51aa20e230a1a2a4f71251452b2909472a2394b12f449c14d21427475464296358a34344349a96aa880d69794e21c4c90a2042948311a4949784693a10a14e2452b12e2741849589713a59a3213a91853a362d4106a189b0b34ad173dc0ee59962a29a208548424e4cc7509892221ca19330e6488971767ba8a4d42ea2bc6d484514a9464484b50a694526c514a712147c2a52b46c242888b54741ee2345489d08d4ac3dc6b51416a7b9690d68d84691b5450d1452864d44e8a924247c5aa1e6784c41369888f4649291f091544a593f117474e516a0f72449489911a0bd0e248899464494594a1a3208a4793a232548b523aa287b8ba89d26424848a4a2d454a1a14a46445c8fa4a1ee54847c6d5d45aa421352748d921444bf)
(br 93
(k 9 16 0x5289e91925a474989252422a28896606b2cd171172a22e688867a3210655a3e21e53828d1921e0c62324394e0ea484438a2a1a13a2d5112fc48428aa19312425fa2e11a5983dc9f90e32a9691747c13145cbf24243c8f85fa3294a462462424cd1f11f53c09d49c908a312227d1950c47ca713d2325988c842aa24851d0b305513aa8842a5a29d0f4ec8692723a13a8c93f51451486aa21664642bd0d4b42cc4d88713a878879471192cd210b32428883b85f0fe998329350815149088890a10e2ac40a5a41848858a86b18e524e1caa19691314b5171192629182ad2d47c2a248a3a4842d51108d1568697e0aa49424a8c93a48445c4e8a2a324288b90f5a413a3a84e8aa1362049090a10a528989111c52d09d11121493887a4622290888a3e4741d5195442944649d136729929584845144393610e7b8419d20c658a861360d63f8908e920c3384d96721c20c998a392f18c20ca2aa62ac5f4ac1569987b9061cd1f0b28c64cc3992323e20c771211d2444a704e8569ca5a54125a06d4b43f8e52c4204b50468b1514515192441ca588a54c4465212a21222d5112fd1b)
(k 9 23 0x58c1cab19453dc8324228a4b47305a85fa8a7b87b9061ee2d52725a86890a220504f74646b14e26a1a288a3e9981ee5fa1a10693933242a982a5450851332a52d0399ee47c999221365a8589ca8b89989a95e21c93818c9112b48418cb50854b4a70a719e2f8989212668f88f0e923e484830488e620c2447f11f2a4bf05f9193dc539ca1212945b94d16533ca98294b15442a5291da1da2fc59ca993718c3a4948f72424187684acbf3dc2c4c919e3988b88baca54414a8b9ee16e94a86a2851cc722e0bf14d530a99220c758d2d12d50c548b518c50d4505b8bf3dc949061ee72a4e1d248420cbf2a22864844847333c4ac45cbf3dc2fd294749b46c918478a191d22210aa89371ca2d921063a3e4dc4cc56c871dc9389697e3d8b99434eca30bd04eca343c9d0e54a44ed1f0a329c4f52109d93a588a59ee25a23e544aca4e1592f42690a488488c28693d24a4a491845c948a53449d23aa28e51174b4514728a890a19e4ea322a4204b53dc33c52c4ed3d1ad0f1451da43c21476aa213a9e92912d28a2d4489ee748222428af152679194841228b91112e11a2450f242394969629588b8e512249c10a2454527a1452144b49d45c5a9352aa689250b1a32918aaa422328f82753525a2f47494d43c035aa27b97a8e88783593a45cc70c74441629a92d24a22e98820c4ca568c9211512624851d222204cf4ccb3))))
(br 87
(br 147
(k 8 15 0x418d916a15679845c9b2a615f22e5acbb0868f72ec88aa6484830cf4c46c93d1754349086c9ee21c83088a6617abe90d1acab13115679a5612b2a64da6e2363cc8f09a8a8a322568893a266948489112525d87b91923c04c9b22d4cf4ac4acbd2968684e88ca6e0635643dd5324614a80a1a22e4dd33252689661622cc3dd23095a1a46c8308b8b9a468693b1234a41522446c9068d9762b6518b98958529ee11146cbb2421ac8310d18c9d8a32acbf)
(k 9 19 0x2aa59d1b26e4ac26e1054dd5126a2ad2109b8f72fd1b40c9189ca2e27a4ac94881a6e48c40c90a36548598918ad8a728e81a6e14740c2f5212664789b956246948819671474dd1b46411686855d0d1cc5d8294b320c9082453954c4b4ba82cd5144421a9f88f4652312352c48d3b04ac9d1768c901151445330869664d81b22fd0d4ac2fd192ac1ca4b51920205509b4ac553dc9497328e9c8ac829d6916aa392f29696a1a21a33d3f27627a465230a72320b14648f4cc4948ca0a7981364d42a9474dc558cf4441365449b93a26e24c9995612217a9989ba5a47a320c944496aa61514dd2303a5372aa26e478832fc2fd530ed2cc404b5137136648cf4850353c1374cd1705f9ee2ec22e19e86956b188ba661762fc26655a2e485530a50a50b533c5ea1a5988b9194a52b08b15126a598bb2222a286a461523641334448baa63984652d09694e2fca91365445189143422e5f89b10d2f48f056d1727e1229597e4cc6c8b7176559e626e0e69a82f5372a44b490a320bf2a49a92b0bf1ee8c8b511933c6895626e344648908911da2d4ab26d030ad04993619c5587b0d613641ab62b68c84e49b09b2d4998910932ac419a20a71b24dae625a26c22d3909b2a44cc85135244136489335442a2a695314a908358a72d52b0cf0aa91726c45ac648c2444d8bd40c99a6e0b51262449b0f33242428c97a4785e84849b0d94d4b115a12a1eca90a89ee5284d8bb1ee26aa892209126cb52fd1b4c40ae26e8ba662ac2fc1a255afa4a41ccb34ac262948b327645c4a52b3cc2cd232061760d94c4949472a25f85fa4a12116a7b96514e19e4d8538cf51c948d92662665da5624215526c5fac64cc9a9234dd1b1511522e64ac16a9b92b58ca88f727e4d859a9624c33c16ab1a5624cab1460bf46c54895aa228e9c94f2ec2fc544910bf29e9c8a93cc4fd234351d))
(br 82
(br 142
(k 9 16 0x17617627e908d94f4484809d2328388811a2928689011e6286205031332a2204b34ac1669e96717e136a189e97632c484e905b8bf3dc538bb4ac2ec8b94313b2cc2fd031433cd011cd174cd8b22e6596649c23e659273445f85397629e2f449cb311f22e5f9e624218b53d3311f2b29f888aae52c31636501262a8a560912625f89b17a17e59a064ec12b404404bf1649282ca7a11732cb389b29e27a688bf24a598e9514ab0f3048a665993f25a0ee5a85585b9665e8c903d83f9364ac539e652c9d85994650cbf07b8afa668294314347c889961e691a6e24a40c498aa95132c1312ed17206a183b8bd1962ac51c7b9369b84c4f726e51cbf076aa22a258c9a9372967b93328e14ea1a568d846c4447981c4ab32c5e899544911430bb2442241fd511372860aa8f9227987687332c4c4a94e40cb4042cc2fcf31967b87994e4885f9daa28a28791270892ecbf0bf32c2fca89361262ccf71512465196a0ee28a418a7039a5626c5499642a1a26620628c48cbb2365f937087a661524ec5ba3e11f26e9990149c24c49cbb1da47c9da4613d2a446a0659843c8b90112659903236a183f94329e1664c42cd0124ca3824ced46c5d9360a924c2344f4a91125d8a1936136224ed07726a26d0132cc7)
(br 147
(k 8 17 0x28c43d430254bd2425584c4ab12b434bf28641863a662b63dc9b10522e4b49a925272ad91120a6c9010a0a5648413e45c45c834ac829a221a45c9186252b20a4e97e7b86c92b4ec09e9311ed0131c0f2276b198e6c854cd902723ba023d98e4ec274ab4149288291751422e414d92f533045cbf4ac275332c4b304f48f98e27a494a1a8a27cb3057d11088aa65594509897a4b43aa1a1532f50f040a622ac86a2e2d62f54320c4348b8a89452f4b34ac1dc6394328c0bd4344f44e90d45c88906918495530cc93924228c1e4e52ccc71515144147491124a4ea665d84145051726c1ee50417686aa21768f97e3446c85d97a2dc83041a8691a360b15142044596e1835148f9662229b85991f2ac2dd1b19209d26c514b315646cbb08f08f2cc4186ca8a2661668b95623e8d8bb2f4f3)
(br 157
(k 9 16 0xee19631c5588d9762b8485012065f82b90f2cc0b34e50f24aaf840cbf196ba82cd5315931ca28aaa3699a8a2141ccc712e274515230809667988790128c28c28cbf1668188791f07345cbb09d0b313332d050b340c4dd230bd0b132c28a399762750f54420a8f9561562862862ec7332d1b04892323621cbf18e32c588658bf2ec23e5f93a17643c2450110f204b34d47108518e3944d5210428a332c598c71012ec57055085272a1a4a2062868d917256ba8a8890b42364baa7a21e46c23c50c7299631c484bf15c20695aea1662ec5d4cb49545027aa29963cd212061d29b874a362722b681a4a4ad5f1512de1969a88f98e5148d88291b495332343245587708931c224bb25608fa1e4b4c70bb48431d2313d45c9596616228c28cf310522e2428191e2ac4391b12123648c7b10513945c8d9765f820259a2e47c2cca18b793311247a1e2023dcab12d0bb47c8b98e22e9b821a361332c45148f9432ed2332ca9)
(br 162
(k 9 17 0xab1161e69088d8c71664d8cb1d21ee9893d09884f9522622a45397a272468c748c3cc98a6a50c4d84289b1522cc588d90bf2d41cc539921b263a421432f4588c909107315f244498a09367b8a9125274bf06c93663a3681840cbf16a2dc598ab08731c5d8a19968089782752b51c0ee234cb0bf2960e632d434dc1cc5993a0fe5b8b53cc58cab08332c648bb07f2f52b3dc24c5f851cbd1e64143cd2f2ec2141fc5397a2dc4e86249d2fc2749b0931e65a9ee053a565e9da8d83b4cb1763cd2343452c26c56cb30b150c5383452d2d5030a73cc31c53a464ac31c539921622dc63a361433cc958b31065d822cb30b329c22c7f0850a92a295846c8350c599765e84e5011214f47484f5330bb50c4351b414544bd097a0229c9932d0f07b8aa9e62ec9b2024342b681a6e21a2ec55873266958cb046a5612b2ec83091095a025499610527a9894156c2cc65a6e1012ec7b82a5015542a5210a93b4bf09892b242808b5139236404bb1ee3b44049d26d6d0d10c715b2cc9b106166478798818ed26c559332369b81fc41a061cc5547b1562b65d91b2fc0961cc8d13665abe2024f49995b0418ed0e65f89340c2feb293d2669584996546c2023b49b2464ccc70d911b26ccb8b59234ac4e4651552423b455d3d24a5f97627a10e20ced087404998418873dc5a446842a7a404730728912ec4c4b509b2a4931211222a42a4712c4cb1211521da4888d0732041c46893e18e2d44e93627a3444d90a1222144e8d920cb350d17)
(k 9 18 0x2a855888b4a3cc909b20bf40c9088d8c71568890f39429e2ba0a2222acb505592331c52d1b20aba88f83fa1a23643c8697a2069a88d8bd21e2368688091b1034d487b2a3a8909030bd17e9592f2463168f86c90d26a8d90f3cc17e9093321a31654c5653347d055442ac86887a960fe99832c545731cc20c5daa60bb1fd3346c46c2b25397a10d1fcc91662ec272316908959223f97e17e9a89aa9e79abe0e61662ec12665a2e17691859a066382ed232060e695aa60cb45c91a6e22e5444e52b10a4b50d08f0cb2fc5385f97622e2c65f9060fe5ea36a189588d90640c82933099a7a1fd0317646c798772fc4cccb25607f2fc598bd1963648312b2062065598917c17c5d8cb09f4ad4362c1565f87704787714620cbf3cc17e79976246658b9a6619647c87863a469e8b9a36bb8638828ab32c2f46508d8912ec4348307b1562043f8a31845897e0a320cd91234f56311f0ab40c82863a1e1434b50d0d948d4f2a43cc5f8799a231c1e64cd110ab1e695925242af82ecf343446c63a1e12b43c918d924247c998978bf46cbd0f30f347d052dc1b21d51b0f343482856d0315b46c46d1731c364549512ac1e67b91721e21a958498751e68d81d48798e46c46cf30a31e686850cb51ca8b83a8e51263ccab1058b0ab24214115b45cf746c518819b20ea12122e81a0263aea20646c28d0d21e2864851720c106073444d91433dd1b1462cc46c5a8c714665827a54c46d2b1fcbf11b21a29cc91461564948d9b243cf357c9b)))))
(br 77
(br 142
(k 9 16 0x9b8933dc4342ac2fc2d4cb3dd630870f724e515632ec2a42b4515273645a8939a25985a8e695867a1e16a808ed0c72ec29d0f11720443ca8a1a27e9489fa6e4accb1661472ed2750c2fc2da28a9c92726e8692560c52ca29492a251c3647b951252aa8af849a96534a8a620bf34416aa899631c648bb13926254a1a12b2a4e958c2d4398d10731766489092b14e4185489895a2accf03ba1a1962a2a5a62498548688b51526c97eb985f8a39264ac415670339268b824ca90a94a4688569025e4a894712c3643649888b9dab296f0c716a2dd292a220aa38c612651c638bb15a1265a88b992c1a868d8a28769520d92acd115a04a8752acd128e5a85a8f72a23b4a3a361021b28d9922962ce4052f28e15a0c2808a310151c24d3d0932fd431430ad4942d5313b4c740c4fc5a85f85a9564842fd451662a50127a14f2a5290b50b31d4d911b2b42d49585a97e24ca8868a7a06b4ad011ee5b89491b2ec10e53c5992b2a45691b33cf3)
(br 152
(k 9 19 0xb10c721a4a4930479625184099e8793f26e21a4bc8b82fa9f8adb0e4f51719b22e8788793ea28a8a5209f43cc71174dd4310f21a28a6888baa628a5b8678b54a42c47b97e16216a324808e622e8c89388b9ca5449090244422d0f0c90f72ce4f85a96e8688c91721e9497619e21ea288692d45c2c52932c3dc36421a48aea599210fe19e3dc831ca51445c908850fea98b514522e948b194e1ee3995695856d2f15b1d4544aaa7e25e5589fa521670754ac24cbf2ec2ac444bf1622dc499b22b6678b3a52176a8aa6ad8ad1522ac5f9510ab2226c9290bf2dc2acf712b2a626e8b96226e6784893733cb10cf2a4568c716a2dc33c658b75bc3dc659672ec4bca994e3184bd8f06ca9a2ac94ace15b3a45f98e05f98eb6a2e17ea9926b18558d914e3dc0fc484632a65d8768831b23dcb70afaa645cb105492f22e54c6333c2ec5f8769622d41425b9b20c95355109128a678e605fa5e31c9fada25e878a98ab0c65b84e4cf1da8b890a322b633d5124d730af8c62ce958c70bf54c59ca99265049482fda11da56c3b45895b33c395291928ba868d83a8b31221625584bc395112320ea909050e51228b9622b25497e22e05d24c888ed2fc344750f627c5596a23624212656d174048886ca8e0652a53d1022024f4ab09093e2aced31c4dcb894d23615a3b4c710145cc940c10f2364fc9313e5d8408932cc404ab12243d4527226e9082ea3621e9695911b204929111630f724a2528d91951445c88a72232a892d08d9ee12639a421175148c9212a4bf2c43945894221e21e5d9113642c425a8c91b33cad0a12dc0794b44095a2fc4448d840a5a1e4b10878ea9c86c9420812cc514cf156489a22024441cc90a3245c8789b91723c25e9588b92f176ad85d97e4851b0790bb2450d324f3)
(k 8 17 0x5ac33caf8a62ac2041d267aa651c3582ed8b2f657d0d32617657c8b9475cc21a678f7286b18c61512fc21aa6899282145345173dc21ab5ab654c2748697610227c27c5d49543418b50d6b5142055333c2444948115219e468b510a5596619229a50c7493a514102434e910d2fca1aa617e558648b7284831470c92522dc5151716529a514c760c61c1622ecbf05da1aad867a5629aa6286b1821ccf17651ccf1a23645a867ada31c5ba8628633c868a1976a9854d2b2a2345450a199e9b8c6176151324e908ba864a47b85d9d25f87b94241a3628c50c5a85b5432365885a9114dc4dca19920c95144e9292365d850cb71429582446c8b5162275452522ecb311923623216b20a46d790a292122d8b09f285372c42852b0b10b49212a2564b14642c50f50c2042849d25246cbb145145143544204ac93a4a51908f4044f50f151444b333cf3)))
(br 72
(br 142
(k 9 17 0x29c40c4997e3cc2d424cd11b25982ccd116a196549022a20a725632840a329f8409161027b97609527c2cc990b33446482567b93e5d85e9961a2538464a72fc19cb51cc2562567b9664eca180ae1cccf1192f4658e52cd330658bd4cca3051a329182b84e4d116a1665499e1cc5684f8b32f447c515012fc344813cd370bf0a722c2869584397e5d85e87b8bb2fc830bf16a17e5d92616a24c4c8d1131112548bd17e272569968d8538232a28d93dc538a29a2958a884f96629c5a87b88b2a4bb1262a25183dcbd02597a5985e8b52ec2fc9c9a2798548bf14e8d8a28599a2272548730950a31cca38752f418c3f88113217e3996a65a1a1ca12616a2a47b2861ca9d9661263586c9162725142cc5a8418b358c9fa6624e5f89f93929e515232ec23e5a9450a79da51d390bb43c4fc9993948c47ce532c2fc2eccb1268d81e4b32368198e27620ca593729e1b25145a88c94b10e5ea5619e5389a9512b225e4988109311133c991ca0ca5483d92a1352a2679392b440c6884accf49cb512706c8aab188b1ca6386c86103dd2b5446b14b1d4bd2cca493f12b49c72895a8a52c2051b1372620e69f9e61b24050311f2069cad61ee25649d2513f0f740d051ca255591190f3404545034d44e48d89ca0626493127444bf1510e516b47d1928a44440421aa8a3ea5852cf74dc1267b93346c9d88d93313346476a2e0ad16a2a4f716347d2b32cab)
(br 152
(br 114
(k 7 11 0x17e588b50bf32c1e6a28cb3242c4598b5194b79962d432cc917a19e598648b12fc589e61fc48cbf1161664f8ca9b9194650333c8f91133cb324614664843c8f8f753ccb0599625f91e09399e8882fcad4642065fa2e12b464cb1332f4ab055a6628c22e8091f32cc70ad18ccf2be4ec8132c26a658a71ee558958b13242acbd0cb31c3dc498818ab2c447ca72fd1b)
(k 9 20 0x2568b9561332cd1121a23625647cf714345c9193332c16a7b8f30959551fc2d53512b4350f10d1c41768685d97e93886a462365351f0ab16a435011370bf46c46d5515643d03017e3fa3e798bb2060f34dca98bf49c86a0a0bd4cc4cd0317607512a55824cab28623d650cb5bc40d371034154d0c916718d4ad65137694ed0f717a86a32a885992319e1cc1ac7127c4b88f14e17a418599261068d8678539a253ccb17ea182369794b43c798ab0b31d2106a6a064144ac8d88daea3cc2ea1a236389234d419221e48c8b9762c61ccbd4ac1265a9a225e4acab046cf320a588ab17a5f8fe1161169589fa1a07733d1b14f4cc51c99a465488285448b996588638bf51c3242be45cb132c4b84795627c194b31a27b89f9332a23dc4a8654e92c4829761625e83dcf30f346c43c9591b50c20d030ab0e22362e8e94cc414bd33d1909997650c16b33cb31763245e85e97e9588ba4608333c3dcb31922ecf349d450f311b2fc266419964ac4cc730b510f59448c9daaa415510435752aa5147f16ab685988b9232b446c43d5121a5152b17520ab982ad51344a783a8b5075544a28655b4630930a71962cced12b0a746c91a8a1a232828d0d1d41da8ba4a17e82a8613e2c446c19c7717e4fcb50b543450c5fa0a54827c8085f9623b43b4ab5142c44f8ab2d42fc3aaca236928638f317682a4e9c89b839a562565d851429c55a368191f15543c2f50d54412a5b51721e434329520852722ca9287ba8a2663cd7545c3dd2310d43c2ec2ecbf46d430648bb4345150310315a2c52323e34a878ba9a5445350a98c61561252ac2acad2fc4d4f720ca185da661175149a96622e2f5230cf13e2ac5d9e6222434a349cd9))
(k 9 20 0x8f8d62b2418cf1620674348f97e079344464929350712a28899e1a286a9a116435452822b2928a28d146454c8b9022b29a9ee19e1ee86a0217a0ce55a3e19e43c45d4d1192f413a8c8a29a24e451481414465250cf4d44d5114cc4352309c8a2a32414869ee2221629191956c8f97e0cf06b20a728494e51d4664a29b24e5330359568088b31cb308289ba6a31c4153924a598bf135434559462a610d4d447d6b10d444bf0c68d813aa29192cc5588f98e26a11f332638f25145144f87723e4e88290123ea8a6610d2cc8ca460f720d1b11f23223692846d195145188da8648c2350d2fc266286266ac8d63184f87714c3a45e8ab0f215643906272514544833dc28a4090d13a598928b311b5148697e959761371664787b93e24a4648f90117a28c28c8ca6e46cd108f2a42f4ad06b1194dc8d9621665a84782f8478b11ac8b10626e5189b94320a1435155126a43c4ad1111940454d1f2cc22d1b33c08297a50519272b58a88d10bd464808b1564404b526a444ab09d0a323ca792b28664859882a3623e3588f8ee524a290111f4644648fa9e0812cd432ecf3)))
(k 8 15 0x3d89f2864ac20aac8a186b23447ca983197e4a8728a91025144a9061e650d5122247c3a51b20c47c770d61d2494888a291750c45d2308ca468d8889512024197e4e84e93e5d81525f9761d2918a104a9e68f91608d97e2368f88faa6418958aca3e20cf32ac1e68f854cf323ca303992a1965a8808b51325384acbb1a220c6597a2a42ec928648b199695a360a72544c91b0d9176408a92fc2b45a85a8a911b12150ca72ec4ac6590623649850ccb28c50c958bb0a916a5f9e69483b85f84091147cbb0b512628c50d6327648ccb23640cc70968b532c4186888196a5386c91a16a4a8544ad2fc4acbd0830834aca92ad1d))))))))
(br 121
(br 134
(br 128
(br 97
(k 7 16 0x492745b91512a314b344c5f8a32ea4153913a272a28529124549109094a388529292d452ca28598952d42cd390b525a4e46d11713917e9592f2445645ba2a4c814c478518ee9c89b11214d234ac92948454490a062224d45296a2a24e8aca2a5085a4a293a12d2544ac891752744d48d159265150b7142254468a5484c9)
(k 9 18 0x33d3916e32446a562a97320a064a5a95a8e25a25a4d8bb50c2a495a520c94bc96941064a569aa2a0cf4ad3f0b71211aa324a10bb1212d25449c8f25282ec519928a89090a29a3145b8bf14313f2fd0526a5049481249518d25a2fca5324a91150a13245b85298a242428bf1212544849a89094a414a92bc2fc22e888529691aa9598a1aa8a9512453104f8be88f9264d4cf04296e5f952344a889905983c98a2644fcd1544910a90a89224a4449aa0f2888b71292ea244751511552a29f9325aa3a13610516e22ca917920a4c88f86889d4ac90ab223e0be9584c9a218a45862976488264bf0a9484c92945645a86289924417e4285f9225284b8bf13f414a90990992a4d1475450828ee06b28e4c94e23c3d85990523423e59926099166ac93610a151294910889324e88904e8925497e23a4ac4acbf2bc4ac8a92d09c91513a4c97e2845496e1325642dc8897e294b50a50ea0995444749594a14a9697e17e5485f85fa3e52cab0a295b2b2958aca3e28cb30b3484d105289f97e8f9432eceb05a8b54e4908ea4f85a93a1364c88d09a966234a314a09228a459521392d45152d0a5484514a92dc16628cb50a51429091535426caf03b94228a4c8a515112d42c3592b2d464c50952050936294549354e4a884d95f4ac2a5432bccf09713a2425485b9462942569095e24212a54a9609d2dd450af454c907b052a963f86307b13524c3185a935624858b70b72a4291362b215e648468921921925286a9122c8690c91e4345390a5126488aa1d68286489c94a14a489514c4bf0a89ee0f22642340e49f13229423cb31162eaa69229c84f8b316a13e52848a72a28488d5173265151454b422c369921ee0ba26452a724b4a931513))
(br 104
(br 133
(k 9 16 0x9097e16b2d4a19362a24c44fc98a425285f029cb51468e91f1cc47c5fac61212942fc1f42249b2d51d5641354748c94115123aac97e3242fcb524410a2f4649224747285396a2b2444b494aa7825a888931025a89109697e528969520bf28cc90992f4282908aba5a52ca796e8982fc56c9f14a9684cad213e252518528992fc2d46a95f1329689f8b523248aa20a35444fd4f29656cab13116a5e84fcbf2a42245f85494a909d627e4d456c294bd11a3544c9220c65a97e2965185a93124a4a4519ee0813dc5aa261351d45e88d0d516a494811e55112911a5482955928213e26d3f23a282898a3a8619298a421361514ac94ab252c51864a4213e899ca5c84a49916a0d626c2044ad110815449a9212e49f09f0c594f1524183993e22d2b11b27e8f8a194b08353d1313f29e3b82ae95ab22828989fa9e1725053126cb70a30969464c8a912b0b60d64c8770fe0fe418a91465b8488829412642649d1525582655125a4d48883fab24c4a52fccd)
(br 123
(k 8 13 0x16627229c948599524d8ac85e4b32a4a50244bf146528a109129cc90a51525b85b85b93226c2953923214a64a8a272262bc96514d085295894c5510a69928c9210958e620c274992c626d4125213628a989190a2a3228aa0848a729584d8a3a56a8895a52252a5a9e1191ad450e21cd2b15118ca582644f8e21cabe89592518d431520722524089d19e1aa4f842871102274a526c1ac2a2428792720e6908a94acb7564b914d28a2dd3728629a95899262a88a9a5a145565350b316e2e4528b5848a6a518bc86ab1a548a99329c8a68a89535652104497a2d45484c966145204b909132410a5c8a92dc28c5b89b16b4ac735042e4544909364e49694b4a513075139132414a09292fc9a84c8ac94a54840840a561454ac9c889a524c844c7f2945051b07f12622d1f2dc50427d292d4cd)
(k 9 16 0xc916e2f44889792b13126e5f8915145144da9e17b2b63d92b2362ac17cbb8d6111484979361031ec26c630d65197204d932ac8d509b4445148d07910a5e8a5a6a2a44449a96a7584d8b5152485592e42fd630b90b92fd4f1391874842a52d0b72d5130a916a7588785ca2608b4b47d04c9662a4468ab3ac3249b2744e42dd132424c44dceb1fc2b25f8758a8a425c963087972a784852b1cc2425c9364744e48ea5e1ca3ad3129c13226c4b4a32dc5085c93e2d45489d15666a520bf33452cad85a8814b51315b4fc3352f0cd13944d4f26214f44ceb0a51d653926122598a30b746d13066ab2398cf83da265c89a87f11a2a4eb1591595bcb487591956c2754512d1d6b28da2323ac3ad435dc3356305c946334538458cd1725b89095621e488a894a2a21fc468a897e50c8c8933ad8b1515144494f17e16e519431526686692225e28cb904586b2dc5f88792d2cc1ad4344c2a25f91915144c4b4a3152334eb264544272a799a2722e55925a4845449ca8a0a326a166498b74e49689ca2229a90a260a897e4848891a26a29c558fe132549d62b25442e54f28a2dd195d42fc2acb704e4912cc548cd08d2fc16a9c866a7e5b8eb24c16e9c9432565447f061d4f26e50d3929c50ca7a1e8ea3e09c8a92cd130a52625e80f6baa72544b50274a5116598549922d5450b30b32945f03596a29c73027cb508b2cc7d0a916a46ca547415b44c1e5512525983c81fc5d2a53123a29c9b090ab20f22755108d5140794ac40ab2ba85ac5652b4846b13928a27c4ad2113546c2144e8a094325c9b44c5a44d9452721369084c8d614526c3d89d29d2f2e4cf)))
(br 100
(br 152
(k 9 18 0x2545290b4b42162dc57a5abc82224aa5a3a8464bb1193dc9105283b9791164885fa8e9c98a15b314a38629aa4b4b290b1b42942ea4d84d9462bc564a507944d2d122b4824a4aca7053aca5f8628bb2264d8b9245452522d21aa1349a8a78bf295790a50d54b4245750a52ea4bd450a33dd6509b16913615e9cb463460d29c9220d21e43887717e528488a26289fa525482bc52aca1acb294e2fc5b8c315b2bc2bcb93144645649798a43c4bca70cf50c2bd4b6342ea52c89ab624c538bf5e42fcbb04d919256538751262b22b29598a4bca58bf176a385f89111625c294a715b28c29cbb0972dc45c898aba56579ee11343c9fa527284789b02a4cf09433c7f5942a42fd0b24c15e1365499e0e526c9313428c528af0a32e4488579263a854a5231a2bc958498bf55c2dd451227b99a09b57ca586256951c7b94d15f14d05da86c68b4a56a38f71352107f04da9e29e5f86aa5648826c8997e5184bc910952fc2a618c9129cbb09b2364ac898879865b88997a17648424ca719a30c4e51328411e728908911b423cbd2bd15)
(k 9 24 0x50d030418910e67b8bf28e95895a7e14226c14253b422fc2ec4da8297847d391391ee4a4a10519021ee48a820f28885086a8790448fa26ce5484a08a093a282232c0922ac97224a4b4888b92425281061ec9d17ea082562fca522a30a422725044c89714a26c915144e450c62a5a2ec2fd1509517e8f8a48c69154e49489d08aa722748193f5044ac18a48a724a46d11527e43c45491272728408bb13a4ac28c4ea8296ab21372326292b0c556c4651f09d18a5f8504b74554505fa2a0a18daaca3e4a52130c56c478771412925f89ca6e47c42c8fa2213926c56d0b2224d52909747c959370b72e447cc313a2fc4883993728c4acaf12b2a440d43504b88c09421422d292a5222a2161128a91f495210bf0892dc4d8a11521429a844a861364d5294e55908f9461464d8949521529588894a1211ee15294a565788f8518a913a26d4114142c42d111214542a440a525fada17216e4c8910b927411f5dd412a452949272a281ee5b90b0b74a57104d8bf154116b996e2d21323684d946515471472a414615245a3e495890b90b71162745f93222a5182e95240a821462e4910af2922a4a108599e4e442d2923e88a9e6688782644e8d55c52d040a6a55d150a10bf244458508a79574547b8cf13611a1225e8a116f11b45450ccf1b57112b22c0da50a525785f87712926c26cb728c284629292a5390bf1360bf2745189706d13a1165191219a454950a7a2a4d96e1465e82aa448da5786a89519a5485189d15e4884acf707b9229c972a08514f728608b54d1f19e1574a49b15f28a8a84e4a99ee2da3952914347ca2915234172a095728a50d0b07b8c24a4a948456c24c2752d4a44b4cf062abe8d822d4f47c57d21052a5a4d50b44513))
(br 92
(br 144
(k 8 15 0x1591192a2989aa5141526aab2295471594448e8ac8529511255045654d47c89051d552a22fa9894e3a85b87286910227c8911a17e6aa522a217ea183b8e22365484fd2f2a246c9b081464bb1430812262ea978899534dc50caf27e26e8d9362a64dc770548ee8f8810ea1366a8a528aa88a38a3af6a188e91a47c5452909b2a52b01471e58d564d5464cf046a8a2fc514515412f4988a69412a26a855d2b2261022beb5a6e8e92912b0429028e850c5452b33c26c892942142152b2f45445287104ac8faa22562690a1c4812ac1dc4097610216e5fa5208126c4f8a194e2ac26cbb355593dc1564189f04713f17c9b09b23c4a49894e1aa8c877010a5e8e653867936073334b708899a26c9f02f99a51c1ccd513655a5615750ca58afa8214a4493125689857ca1826c814fd1d2a651c1aa4d88f08517652889564205290368a32dc54842956a0826d3f17751d112fd0b)
(k 9 17 0x2ca494cd195395690668494cd504a59594fc504f7604878215810c508126d691692a4a1159059a9e4dc9f85aa562fd4b04d97e7282d4314eb10a4082049927ccd0b507297e4081ca42aae668394bf28cf7089a9e87aa217a18aa886a94e0a72045f90b1d42b2a8976081544f718aa28cf515130bd0bd5146b08128c474295453dc312544bd1aaba85f852a8a44c2f5591464a569214368790bd2262361e4c50bb10f33c53a5e28c2ecbf1ee5485b9350b71461ee9294514113e62862a6a1575044299e4089284092553c95a526683a8a88604f728aa0959204b294d0409ee2365b85b94e0812dc2049f3151d03dc852fca6947294e54c42744d50315f14551d1b1512ea16e728f223e5184885e91d5444ac29e9591f2f40e695a8a274548959caa085451d4c4395293dc1ca87a5e8c83145e8a705191e29e5646691228247c5392225247ca1262a384e2341e419a4194228c0f26a95923c11e5497a2822f42a4d52244d43143d9aa1462fca397a23e0f6314d5156ac9221ee1225d86d15251c629290e22848d12c2a25a85d946184988e51525284d8c51322342aa3a8bd0a55448908f9465396e9c8618ac99e1025f8618790358a720429d1f1352ec4648193a55c5a97e20651875a26a884ac16a1ac9f16e2cd1315e628a319e2ec5f82d4cf1e5391510a8a568589d0bf52c9491f0a8a560af5444898a12e8f84f8a793142c8fb020ee4ea7e27e27e9589b0f6678989492a213a7588f9228d81ec3a839932244c523e4d53933511))
(br 136
(k 9 16 0x139057ab23941d489a726289c90b3342548291319a29ca391f0c527219a8597e0fe256ad84acc551c5649d136618d22362062fc8d98a8c846c9d044c9fa5a8584e93f47c9c97e27e9484d8a4a1623e2fd512d413651857a262a25a99e29626c58ca585a93f272ac986122a785a9591571592d52d2962448da262b244c10491294c503baa222e15e6793617e5b8a891b47c1ccb711e4e43b89222c52c9c851d2b23e5b8b61132dc4d8fe2442363d92b1364e4b504e4594ac9f31412b51c4da5a256a080be95ab253d3f12b2b28f85953f4a50b3349910b19a29c4e81d4bf0bf274a508591f2fc5442fd0b2d42a25aa520bf1365a89f08313947c4d8959292968596e19e5799a4c8f214b4a42542e64ac45a72898a512b2bc2554f0af0a7244429294c4c515920a46cbb12318629e9c8629394c446c26d4f44ccf11f07122667a4204d8a7a26578b533c3f89d0b51568f8ac8a7a921024d8a493216a948958c309b2bd393142b295a160cf29477334a1)
(k 9 17 0x89844c75902c081749c9426685b97e1d63145b84da262fc52c3289b18a20c2048291211231441a726684b8a78cd51c8992316e57a8227e10553c52ceb21eb48bf05110266a6203e88944c51c5643c916a3a565397a14750cbb0504bd44d0b0eb11235454d1347c214474a70898fa51c5b89b05ba72529ee092092a39762824151f2fc44c2fceb4a42ec5984d8b347426d4509896634887a261294ac8995e6782e91f11323e3884491f4e46799a19e31a2a2224a188aa722a5132f45d8898898b53545243a9762dc949360a89aa2ed312bc25606b29c29cac912a38a89492ec8597a4a4eb0a192b2269495108947c28e4d92912b5444699e1368a98628626c5a85295e669429089105109b1a44e4bd17526a408629aa18a94833c5baae5a44c50f0914e51d1051054745ea8a1022fc4d8fa12f2b69c85f9222728191b25a4845b95e2b226e829452422425d8bf3ac2b210aa889105ba8233d4505fab217e5193a6189592f12b5449189153c12b24461aa24e45044d9452a216e9c842986628729392a51d048cbf1464a48293a3545149c8a90bf2444e50504897e2a541314eb26519))))))
(br 128
(br 148
(k 9 16 0xa289e9374e43dc3c93f2d21922b4851452264fca59829592d085042a26578ab176256618324a13544dcaa945127354b111f0af16e958508b744cc1484484444c509fa8a484b50ad0e44985648e96a2bc629aa0b51269f855d3f44450d212ec274b71394d41574ac5b8ad4744acaf24e53c49c2854f2ae14555d2b1432b68ba262729b89589a9213aca73049f3ac874844149b26a1263049a95e2dc30424c62a6a8983492118a418b512115e2724d97623c12649c9b0fa2bc26d4726a44ccf0418a74d4a38a398a2b45145690a09b515313241ec5b8872fca90a923a16a1e49692113a139354a10932a49b11318a5b88ca6a1115a44d4888aba2e9c92d14349c4ec4ad5911324d212bc2d42d4c50c54e49a8629521061195148b15624c49c9f2726085f85f952909d62421e42844ad7b304968828b74e488860a6a099564b530cb311f03eab2087484931212dd1d27211e4754f049a3a4d45b8555142dc43a7623e2f82d5211cc1cc146a993b14553cada3e16a5648e89d0970d639af22762dd43166182274548b506b16e27c549055144b82cd6d4847d44c58cac93712d47420d690aca3a909390f72722d44e92d07d4848ea264d83252d155053d114b4b51824847d0aa9212149c842aca4d42c4b55b426490ab247424c23ea391a23e9a849932325453acd1)
(br 106
(k 9 16 0x9584f88aa2e4d90b11747c2c52112111725660859a2a5784599209aa064bcaf04fa2a9590b23ea7811664a425284e4c116a2668f852860a9a2be2bcc920a26e47cb9a6a9089f92b0c62564fa2a0734ac8f9229d84e46d10a0ee2ecc921417e6493a2d49c84e96216a4c94a0a54ac8a91f0a5484871690a485fa7298a2e2768f89aa2a26491232a28908908d1048551344ab47c216478312689562ed1f53ca192b15e0bb1929082d52112142d2b082a424f82ea2a13e4ac5da2e4d89092b095a2a2b22c45aa424d84ad151f41e5350cf1765289aa3e59a4e0349222768a88a982545491791e40b2488b50920f20f648848982124254690c128a15e24932122345510e445ab20bb2446281fcd117e29c5996a0bf2444b87714e2ccc112c2fc68826c791662a2a496a2a2448a488907d16a2cc1dc9f564349693045d1512861312fd0b03b93629ca78a897e9786886897e998a894926a8f88b24c22407b544d11665a8990bf0b32646884c96aa28a28b98b21e56924252a3a02fd735642b499192a285785988b49cc10b518a13e8b88f85aa8668827d171a2608958a51a24585a88d1323041549314a59a722b61669d855c834ac4d8628b31b42cc9a94f1dc1429aae218226c26cb3192a9a2a0fa09f1e4b114626a5f8b30b52845644995e1664585084fab22b25f8b30aba964998214a28c14c8c95e26cc948513)
(br 85
(k 9 16 0x5389891911c4594e4dd0308747c26a4148e847ceb29c8b48447d1711909124e2bd2b1064f89a82c49149c49c7113528a8c87d15107d49c25c8d1370e21f519474b312126a04714717c57d371b503035a5626c9513756c22c0be45a564d48ba3e13547ca994b0970ce0ce35a5e11f464ad88d45c1ac5151f4ac48419c6b26c3069b92b23e93966618908b32a417c22ca9a4245c5389f1525d847d2115223e49cb312a5b82729a945292488a50991843ac489352740959668cad651c47449a2e0b32c55903a9829a8da16630521052922122274b10b72249092a20a14120a248961193ac4c51d174474a507f12221d350958fe20cb72a4bf0a50b34ac5451f2b225a20aa98fa13647c3ea6e097a3e2cc5f94a2c48285b94720a8c8828ac94a90a8a2a611aa288c945414910a2a560d628a4d4b3244a78ac83590e5a81ad2b26e398174469222a2484751525f8b7105075166358b516e53c9b8831f449c3e85a8932565993614e1522d45396628a2a4bf2951d12d09d4d4a28474bf0bf4d42fd4547c2fc8311f2d44d85a91e11f116a296224e4d4978a286d47c4196628e4dc7d3acd1)
(br 155
(br 78
(k 7 12 0x534b12b2059962959532dc54d0511924e9a81126193508b14f40c958893ad1924e6484f8c95149a83993e5c4a996e13e5484f8b52cc26cd144c2826493545c26a6889587b96627c4d43652d3451311f1354152709aab28b94a2561769389b18613530c2cc992d44d41ad1327d11)
(k 9 18 0x11f24e2b24b4528a095349c255131274443dd712cc1928f92714a444d10829472c45f8598cf17e52826c8532412aba88b30d210c325a2b2758a50914c42e258a428184851309b4c4b183d8a1a960fe4d9860c5232619168b82952b12b2c49086796a0ee4644d97623a0c54ad1330426c4f8c345c13ea288ca663149f17e30d2b0618ee14a26d2b12b27d2d13554c4d499895a5aa485a864aea27c609051590c13244f51920a5889aa3a1b252a422562ec4da2e14a33c5f8bb4fc9508c94e1925f89f1212766185f94a26c48461a5645c88a060912946489f13504d8ba1d51d0d9272444a52d457ca193b09b2865a9622dc3652b34422214e4f98a264688cf19214a27c4888b9365d8988c52262263ad192c41dc959860c2aae1d6539214ac68853a3e4fcb722c730bf16e0772a4538cf0a111a2264589d9822d4b311e08d2a4bb1f40ee598be11317613244cb31f4690a70345052cc888a92645a8a311d2fc5d8688a714228c5493f16a2eccf060a9a256a2888a4e589221621169f9350bf146159414b70b12342353548447c40ca31212a4c913f2924c8518b113916f174b31972425ba261162ec5189594e11a2645a9668e9d629a51411f524b892b2cc3151711740c9915118a4d45b89084598293942242518588ba98a0c9485270b52dc2dc62a5a0772dcc12860c15945aa6a4a9862b8588a285f5452c44688991913145c5d4a2afaa68ba27e24e68875a428288f953256485470bf19e2422a45f91a22e6185a84c98a4fa3a0c127c5a84895a2a427c6917924215a30d492a215a6c91a9a83052107d2a41f4d10730fa4f86291904598a899392429596e14612b49c9b12b2066182452753c0fa4f8b513228c4d85a9228985a8d112227e6ca3a888315851a22723c89d8b71161169695212d2a48904798607744cb714626c5d8ad364116548d90bf4e52108b08b1e4488b507b2a49929465))
(br 162
(k 9 20 0x1862c422c6295213b44c9393927a8992d24250c5f93b54c8c82955347c49d492cc4649992d2428182fca914e648ad8b10b327a2fc2d4c988b2c5591262342a4c906c89130ca545c49c9d89d82cd532951f0bf13e9991734429a1712b2228951a42483e95224cb10a94d42cc2cc5f89f0bf2dc49cbb0b330d354143ac4fcb71864c81dc9109110a1a2388b22c416444c8fae21ec588612a41b2b88a926a34885905264a512723e12a2fc9f9522861f43b91f4ac49c22c53a562564d489952a7853d2b22a818899ee17e44cd1023cc35ed173249d09a88ea0620668a862062062651d1161054749f1331628c88e9a2a78a188ca164fc97a4228626d1713114a2dc4d8ba87b96e2aeac92f31426cc9052a623145b97e13e264ac89d9623249888e9212725289091d4bca704aaae61a5625614a8b8529a21862fc8b8538a53455903b861a562b25f94a34429cc116a9a84ac4594a30cb747c2425886092b29e1829a93e1824aca789f22c25622c358932dc4d8358a52564c84c99227c588b517e6882c4bf1a23051744c730489b22a42fc678d21521262dc693146882a4c50d12dc618908d22fc2d45481448b4d427c692fa9c89d9391c4144ad0c51a2a682a4458d24749129427223ca92f229a5288f8569b223e44c538bf0bf1a57905298a0d22ec911822e654a729a893a920d23651d2343649089102fd1f2ec678c12a43049f0a714a2fcd14143445246905d27612c49a321824e44904d97d28e248a51265484f8d11525b96214919e4f85917d1dc21429cc1254458459521862d42a4bf272414a5141152294315031a2a38688bf24c3145486192a12a2a55313e23e2948291924e1f43651d344b726465)
(k 9 14 0x23230c97a063024bc8982aa2a22a3e888922295351331134d517050d3d22a5551715226a444b323253d2708caea4d444c8893554444452ad20c94f43244389f0c52224cab20a1325354552b05fa264544fd1f0d12cc1d68f93325a2663ad190a723e8a8b3064a5a20c5f8968c92b22fcf71591928aa269a84555945c484a1abe544ac8c2a968993323e2424b4d113b23e53c689160c31a28f85351320a909662668b91eb78818c51132a42fd1717e57d130bf4ec2fd172cc2944b4eb2d453d270eb0b105325a444b349cd111f0b311f414a1a4e0b315a314548b626d1333c34447c3dd212a48a9173242fc5984d88b25a49d1313d50c22d1f30c47c13e958b32aa50c2cc244bb0bb21d1f49c40c9a94324e4cc2cc8a89691695893a167589a88b17e11620d2b1352b616a8f9660bf56d0330c1115d4a896920a9389a85b96627d1514116214664851a6a166618418439b252a5a8993a28627a2fd3110b2c45f8a106294e5289f1572dd314ac16233c5ba628f84cc45a5645c485432066189f885a562624b51f1314554f1211332865384cd1525e22a9597e14e256998d127e40d110a729e859d627212b284419823446786894a05327c4d96a28c4ac4d89da6a5446897e14309f4ac98aae1fc27cf70f757c4851f2dd131cd53))))))
(br 130
(br 137
(k 9 15 0xd95645289caa21b2a09310938d954c6094504d97e23e56cb746cd108b1462942366685b8b1364609a20acaa65e92ac2818293a163142652922a4f84c5711823648c8a9a524e4a912913d05724e6c915087a4aad9310d1057205290d91151b24d9292b66789393944424e4c4a2916454ada3ea99662522b22045f8ac9a213694840853c5709147c678d1564b311f5ac274a894a11f2cc5f89b2b688aa6bd81c53729ec0952454a09510a94e415e54a6228a4e51913914f4a4a10792744994513d5a43ac57a525985151511618a8da322529c8598af2a442cbd09d13b15f56d151290e64644e86b31453d0b26e4f9821432bc6284a94a15e5188a9422dc4dc29e8793a13a9397522a2a2a28a2a324e4b30af13928a599526c82b2a899e24c9e867a360b746cd921617e949a29a8126294b14c42fc2fc2fc932c44c8c30810af2b4618bf0af2ccc10a90c315e56a6a948578a916624c4e8bf19333c454859828c867893893a525891b14f26e8fa221022c410e27d450b326c2cc7d4a42c42cccf4dc4651b344e5)
(br 143
(k 9 14 0x305692b2264549a22cc3c8609121ca4caa21455445641acab4d454d410a69569f9b21532cd112321dc88862a6a394bb15327e688cf11e28c870b8872a524089f82a5293945590e10e1162dc5593b514a88733442cc4985653f364728a90e5464354a48548d54fc9b89d8ab126a29a248a3a0a29661625e8e51112a2a4824c55ab26885896908b514a9232489214c43942fc194d118a548448b3132689222749a8e55442f454d2717e0bb2a53b05fa6658849ca908b2244cd3b344105454842b2a28ba91d5c454422cb34fc514538a291e2cd530d10b3173514aa95910499899a4e909b20d136462899444a51730892e69b844aa60d9484588909822a68884ea324a890a921592424aa7e15149ca286c9491822e86091125212227a2e9b21564ba7e4d4284464ab484b315313f153225591620fe0feac9824642b250cd91594654915914922454cb11492852103faa24849894a1b29a97a2221294c4889621662b4c113125250c8c8c10c12dd65112729861512c430c558b714a458a11822fc28c116518ee2ac5f95217e11628c499529a82fc588a1152908549169f849a6aa9a4e24ebd8a8a4212e1cd1b2ac1545055128c56c6b04997e5143591b1dc0d64c9492b22f84397e0d64b8a92ad3f03891e28c1acad22c4cc0932ac5f0931dc4b88d84a4732ac6b056a8245a7e4d4b734430c568a909d2525186188b1524781dca324c4dca28275412a45156906b4a4b70ad1462a4bf394cd)
(br 155
(k 9 17 0x54b3228a5042c4cd34434451475ae226c4d54113b13530d030b71369f9b21814fc26d2728a3953902f4a71866c854a8a4ec344cd5244fc14e335593442a24fcbd13f2cc49c49d3f344664bc97511b6053508114a4d44cc6895119a30d590bd4e503365250bd09c9b2549450ba9825142dc4d83b93e2ac5acb893d302304b3364305314fc2cc60860a7e262488992927289f84d8b3364a48cf3451d0c30c333c184284999d6474a711e448acaa25e8294f72724fcbf09883b9865294513b2fc2725f8ba912759621120fa17ab9a3a07f176b99d614a08923d7330c0ee30d1d1572a293829c771762dc599d6cb84949c976c29b20d91dc588ab0a1133112539d61472a24697e12a28429c771863989f3042f21626c89287f0e20fe22485152ac94a4a4d107708f2c4294b70e52a21623b8b728c2c4a11272ac1dca91822fccd0b10c33645d88da72272565470b11b24f8678549762aa24e4c55f2925885497e17e2ed1d3dc2fab69594a49b48423c949351035644d45b8c118a1034e4914c440c315312424d81ca1fc4858523d51094ada469351332dc2424c4b126c59440c9f3145f99a1b218a9882dcab0f615698a6626d4f045b0a484272b996626a23d4f27e1621866c8a89761cab2861a663b8558b33445949f82c44c8fea889f9214a49b49d111712924e41ca818b5a7254440c40d5b1769991b24490862858a42544484d11033944e5492364d89089aa065254511d4ec0912a2c296623c242678909a23149b49c22c3b8909661822cc558b10b11821024c97e8189996e1829a9d60b11b2a48b305b962305210c50d916288862ab28193530d19)
(k 9 16 0xf2599430d12362844448f33429e52453c9b334b115915140c9d0d114727e5649aaa22cd290a98d10bb5cc23c89284286939621122925897e908334598bf2b290a720eb29c2a65893f26a18a153314a740c292478771565ea9e13e14e2243985791e344a7aa626a4e868a52a185657d27650c53c978b995149cadaa612f29e7593b27eb789794f4a4b33642849c853d3326a8a8a384596e27288899a2a58829c8da063949a8265392cc4d51108b0e54fc9aa526088189d89a892a0650ceb23a17a5794e18624a4a4979d629e8e89790f50c4d5271272bcb308da061663154914122246c951164d9b20e51661ca8e9361273645591b0ab3948894a17e609a29e833c688cd18a50c2f472a4e588939524442bc61a42129344a48e520613e6284fca493e16235468a4224e728a9a06a185150b1034549790f222ad88599a54d292423540f2589a2252354bb0bb56c4a4c52a49b1450bd139494549291ca5884549c922474579824445cca9a42152244d129c27626a94a1e252ad95328628a454948a99821826293510f2a45cd214bc4545146aae653d3f0bb2863549e8a19ee1ee559451214e45489aa529396616222a39440cc14cc4a4d1152266908a99252924a4908d11529789fa221434842ac349822a44fd2942cbf4c410353caf24e3acad8c314314f5245152109f28e8595b14340c8d93629e4bc9d9271dc9a828675a6614550ca4a3a266989472e62621ca8ea5e09f16f28a48a664bd5b13313339490850d7d4bd3b06093a204478ab40c8d94e2b63aca4921286514b784e4ad8eb26a97a9e1aa242979452529d89891d3dc5642a2a1a4208f4855f09d58c3054f121345272cc23a2a2a2a062621d640d4f08195629e7595e29e8e8ad9869984cc90b465ec2bea294329e81a761ca3449a9392429783ad5b27651d1b2fd19))))
(br 136
(br 155
(br 147
(k 8 13 0x90956156484484a323c5daa61a214c1d85d8cf17c5949c8d6458458908f62424d46b1291b2558bb27c22c5da7e16b0ab55cafa6605b982628b122c16e2845291617255aa29581a48c8953149082e44ea321624a99e13e192958458810b127d511a24847f0810aa93e9089f9832a64849507f344d905449f4fc729761593941fc5dac62a69093f4a49b03584a8589ca6184d93e628a304ea665d8a593e1fcc5266119314c30e52ec5185ca42a88588b59461165b8bb47c1fc0f24fc9f2ec9a84a9860954844d84d9a2519b23b89a8b10898b1136a898a2961462b8a59351ac4844fd835ac4d9b21365448c846551564485292ec464c58aca52136b594b33c2d6555391562d44e57347c0c1314af8ac9b2358cf4acb3)
(br 137
(k 7 11 0x14aa5adab78b6ad658c8ca2e2d618ab9a562aaa98948cf23e1361664c8a13148c9ca1713942e2729362d61b24594b45c19ea5a6a54c058aa24f8ab96e2cc6b14b33d2b4b4a588b166166a885a9366c867ade4a412b555511515b42de11e5aabe9e9622a68fa420c34847293515f2425b84d8b5986958959512fd1b)
(k 9 18 0x266266494aa93e2cd5917e166a5a5645c2326c8a7965040ab26caa21b2b684f46b31418aacaaa8191b0408ac93ea895f4fc10a1e427cb74945555f2da908ac858a064fc8bac617e28d35099abe12262919072a662948d93925a5f89c92d096947565031b246c9b02c46ca2e48848a6a1a25b84f84a94e2dc244b30a52fcc504a9b228c4e4968d927e5885899e51c9b5d424458ca7a6a2dd4b0bf14629ea5848a725ca620a15644a85a8d92729e850a5624a5f8819592e2182a489c8a339422d2b4644f47291a0b12da252968d9594394488cc9172924ad6d4e422eb193f25a4a4b511b12d2c681a324d921133077095a66ac9ca4fc599212dc40c2cd3d0b304acb52cd711251395c48b10327e40ab21190baac93916a23e519ca25690aa216a14a3b8a34d42c45957309caea25a3946c98a4a49b09c98a4b4bf16e29a51cb891746436460a6a08b4e45993552d3130c27a27a5c891182538bb04f94e1725d93f18b4ad3309112d5642564aa6616622d4b27a6285a8598b5314908d11352325c99e1a24f41dd4b146272598aa85548d57c5544f96e2cc4da4214b46c90a6a1664d427c9b4fcd94741dc2541dc4d8fa9593101fc9f1163585591e2065189596e2fc23c23d3d1591ac98881a8e4d8cf57c8f8908818fe27c1fd2b16e055a0647a9e2565f89588f12113a5094926c3956312147d5105891a47c4ad511510c33946083b8ab0c323c4f8a32354d05ca0619e8d9172424a49b08f0a530c62cab08512a508ac97e24240d7908b47d3d04c9364a46784d9b296ada0ab0d64845187f47c2dc5184f93a33c7729e2fd3505944fd7f27c7302549f4cd2b23622c7308b53c258ee29e3d8cf0b104c9ca4d4b730c0ee618be09940c40c9f1ca0e62e5390994b41dd1b16e4d8b988ba7a53cc29531035244d8458913945c83b89b27c8f0a516a244bf314cd)))
(br 137
(k 9 17 0x858939d656d351274ac49d1713d55c4d4e5093a6aa8845d3d0bf25a9a9511cab7831412a9ea96b788ba3e25aa792723c4d4959211cc1352a29384d5274ac4b56f274909020b33641323652d3143ac3fa4e2b624e4ac9a94f364810b709aaf693a3e04f94f22c5a81dcd128c28cbf0c52624d902858988a892136411e6c8fe2be11e142aba4253d0b04da5a6291f1cc3445052b29a47c9e875a6a1b22b69e89b1355bc2fd0b1a29693aa9856d3523e30e958a9a2e21609cab69aa9e27a8ba9619e26d63059a5617e8baae2be062a6a3654f23e54d395440d60cf53cb30a61663b9534d44d86093523e68820d0b16633c345654ac8ba4e2e60c142c5888595708127c58aa2a093915f4d44d56f0609669e857d2733c8fa425c8598d112b1550aa49a6a3942d4c5135365391395a44d46cac6059a6a4ad395454f12b15b1713154b45c14d3143453d0e5555392a2ab818a4d94b2328b8a591939454cb69a21caa78598eb1161022754b2a69aa5a2aa4ac9e89aade54c4f51f48454cb489aa5a2da9c89a8bd91642c4e49b58c53caaaae26a988aaa9693a5224e17e23e2d46c94b25445a6a16347c4d55b34426a5fade2b626ac789a8d954ca8abe05b94117e8f89b162a994b48457c2d55b15b36426ccf0cf5449493d4ad1b)
(br 143
(k 9 16 0x28e4ac19aba96312727495095a4e484d1093a564588aa2e12b49c535212a227a9f8d913f2d49c9a218aa495116b4844948113d4d5991332c64849fa2e5c8728ac9221633445990f2425c82ac8d09095629e5fa6a106628a092121e8584cc9f9a25447292114f4acb70b72424599a0b35445552b12b2dcb28879331212b2a8ada0c54fd310bf2621f5352c6618264264d1172558b70bb1dc3142acc117241895883156618908d128c18258852a4228c4a9661a21a2558b318647a4ea98335531594fc16e0734fcbf3348e82ed5330c23a9f9632424592a042c6b26a55a7e0d625c3d97222c3355311e29cd108b2a672861841a6a3144cd191768bade27e4843449aa4e2d24fc9c9272a227e959213ac365310d91351a29c8a9a422729f859aa25c85f9ca1a24e4939511394ac5b52105bab64ac519ca66a5203b98648428e959d645895856caa9495d4998b4aa64fd3124214e2d451c9093f234a489a9471fc859193ac950b50b53356311914a0974c4c324216e20c4acc317e669ca186186728588b74ac11e22cc312b2accd49c1d6a69550730bf3ad350cd58c156a69550ab335273451b)
(br 149
(br 141
(k 7 17 0x15b2d62d68e85d55b17545433d9126c2446c95e32299a62262c58b2972149454484d914954499a3a0d12c44ccbf24222ceb57c57c554a9a2a30c7582dc45abe2ac619b20953ac43ab617e94b0e26a4f45a8b4a3a15f4c4c591d27ab296d5fc2bc0d655ada06b3345c8c526c09b2c494a623144c5332fc4d430eadada52cc30af3ad170a68cd2be5256527e54ca88a8a96938c6857d8b2da758b296b2d22ca20d7549d47)
(br 148
(k 8 15 0x2a22a29c827d574cca99470ab872b2e62ca59530bf56c52d7f30c4543153345c2aa2d4c351c4556d27aab85f96562c62d5329656c65d172fe18a2cac899d4fccd5644fc26a3144daae8a9472969885a56d2f64e4ac89b057ada19aa891905f2dc4e49b55ca98455575fc22d470b10b3274bf0b72a29f84f55715761cbf94e758998e50cd27e5455910b26c538b31330cd394aa9622665f82bc9f17e2622841064f8fa2fccd0bf2cd150564af1725883e8a13345fa720b92cc22ca752d4f)
(k 9 15 0xcd2b216e7584aa4e2c4564b6ad20e50fa244c329e34429ace93d334648f222a5543353d26454519020c6c99a5b8eb1570b751ca884f8bf4542fd5b1911fc9b08b14f26ca70554b11745a98615e15e938668509d60fe939360fe32249c831366193a13111527275ab65989c86c84a85fa628a93924204da5a305571573ad3d2a25385093113157c27c4c4578bf53cc508d45d3309b17530ea795742c7354c4c4334a10a1115334a11864d92713d4c4b108c8fa4e8939311513350b13129c26c858608cd29e30ca110b2fc1fc2fcb12723653109113653aa60c11868a8ad93a364539662d21514cd5924e0d68c8cb83587f5442fc35a8e11a19a9391913e53d332c4ac95155c7f13649d492a657c17d4729e17b51c9997e8a8ab84398249c1ac51c55cb28d657d5926266a1606b65ca783345a92a19a4c4d11162f826c6b2ccd90d103ea3a608989b253b165581dd270b114e9c92113129e5acc0a661b252ca109f36493aea2629c89d1592d427d5113d48599035a06133136a984cccd1cc49c6b2964f98a0eb52c9f83ca722b20f25254b54454d2109c96d2a64c55f2ae9e96609f33c4082753d2cc564a715142c1d49e9394c44f4929652c44c4ac8b112142d5504c99a19a4e48d15126a40859a9619a5889f91713f53c3052721cc55f454413ea885acb28d6cb8cf09b42d2714b51c9e827ab2aae27a8594f075abe364abaa2818345652f606b49d4b165151474a6a9e27ab591728e998a488e959544545271574cc0d6af8a10eb2cd3d09b51d2162cb9)))
(k 9 19 0x2a69f92909fa969884c4d1242a3a1613f52c9e95328e8d89889eaa68b8b7875aa645c9fa4a1574c49a91b0988eb46d3f0a9a2e92947075a7e242a3a46b98a986189398b0d945cab13f2be26a1d69f89fa2e9e89ea465c84e53d24e13f3645395648d3113d22e09f2ec98a4ea9ae6598b992324e51d1911726651cba8b127e1d626a538af52c564c30eb2664fcbf1411172fccd10327e25a8b89504a9352fc45d590a5933236c58a1344cd043d551332364fca13443b88192a236479350cd45ceb14b094ab29f9232cd3d09b27e40c59ac61333ac22e5c9352fc45cc31232cd190a710f05d162a48c945c9c89f9a222e819368d825d3f2fe1a245c7714ea985a4d113f3952904da724d426c594cd40c8b9721ca1692be3351b28e42c8793614726d0323c4cc5a44883053f5945a51746c46c9f9021ca45cab0811a29482044fc8d9333943949525a12a60962c88b29722661228da725f82e56d2329184d93926a1369489f90b54c45cab27c48c3648aa2e2ac315532cd3156c0d14a45ca1e47426d2d0d14fc2ac688b92924fd330b918a2a29fa460591665c93311e19a30214a18ac2949544b948c3ad531330b3474ab04caa696a060b74cc2cd2727e16e2668589984da169f88a94711e2cd27081a669eaa630226a6689a866a06525750cd21427c6c92207927cc10aaa4e315392e41b22a68a9662d2688334c109b24e554b1395294c44d449cb895b26a176a986293543cb31330d95d4668a999949c36569093aa6969a20938bb54c6289889d2c4a8ab213ab485f99209d26d6f15324e42cb791e1a2334ab0b119a21e4da52728648ab09e98b282a8817e5185352d0b1752ca2a2ad95f4cc9f97217b17e1066295f4cc9693f54c4b49f90b26d0349426a3142de9a97e172bd87291e52533092a922b27293543c395230ac9ca93875875a661b21b2999511334e4629720834cc62cbf2ad034654f)))))
(br 138
(br 137
(k 9 16 0x2bc7308f0e65199218a2a298a7219220ca112d141564564913022b2b8885a621469c9b211e18a4a45b0d912e1dceb0d919e4d83b94208f2c46a88115b4a47ba6259857c27a5b9068d84098618a598234b30ee21c39a7642cc107717a3049f09715a1aa5189c9422ea18a8c88c9821531b28d93b2b215aa2a6211f5ec23ec4aa61ad4125428a4089d1aa4a47b2de2346a8b793a29e56d291455aca986b08d1aa54c9489d12e9d9825982be53d192a65442cd2914227635893a620d654d393049f4d44641361ccc94c44e854c97a6257d1b09899a1361292c519262628589aa262354262bf9534a49c9824f84195328a131514d91532369c88da321066a97a1220d54e41ad293042441dcc10b11224e89d9452642c4609aa8c84089b28a6c9669589d850a565644e555015eb7aa23253b24e4c49c95528247825c4d9621624a89893e2cc5a8d90b513e15f27c730b323e4b8933054508ca76304204304b355c6489d9426a84a4c10810a1564d51592f4504890bd1825b82254113b4a41e53128a4f45ed392c44f53517d09b5644f53511f2dc1e48110b304d904d9621463dc8f97e10226cb7095304578578a31d65e992a9a422b64f44c454cc92043142bcc92744f4aaa362369c854d3d2724d49da4208116231413e599829d85882a64d9622f64998a1822b2a89329c849a6216230c28c9b15b2bc2bd2b3242b5354a4e5)
(br 143
(k 7 11 0x1591ee23c8d8d50b319216e324cd5041662f4618e5305390b318622e6496215a5989316e29255982122508505272c487a621861514eceb0c3224608ac99a11e334618eb32521060a422f44d4b33641354c4959224ec4d4909d630d19)
(br 149
(k 8 17 0x4c89f0832c460839a5255d3b28a3589d14f0e6a993e33c62c1b24c49f1cc970952fccd0a28e6538304731b2464910b51622fc3052121c0fa9484894f4c411a394c14742c41acd949c4a490887284ab0649ca25451464898a521026a8989562d8a7a3212a27cd91212844c4908a29b2354254c91cc9b12121625e988989214744c54726a0b14ec6494726a4e812f62d592ac3651d192cc88c9212722641cc26ca732442cd913aa289f94746c0c920caf28a26c8e9aa8189391926217e29c3145f95e23248451c51d650ab5646aa622525249caaa1aa6293613126cb32c44a455815729c73245310a721c1cccd0559294744a5311ac5788e88e8fa2346a872a5223a4c906232938988af0ab4744e857a52599820bf20c538b710e10657927324f7)
(k 9 19 0x1863540d2354a98794c491848a725882ec49cab4c46193b304136559531354f4d910f28a5bcab8f70f749c91a3211b27e4bc9d9474c44c93504d8bb4c47593b324474988cd2762c464a7a2420304b154c791aa9888d90b10322e46cb152451c9d9032360e630c66a2e6488b8b34a44fc908a993f28e98858a5292afe2168c97e19a42c81858a92206a88a705248127e3952525e4d892a7212526c599b210b45d2910b45c72a361e4932b25f88ba8a2cc5e93504797e2063949b324216588bf1662f4ab1912b216226c5399227c7b9021922cc5e8af3542fc4f8c91b2948be936216558810a731413e4d8bd23c54cb30ac8f25f96218a42d4126a053a3654cbf11e26cc90c935491039481936136a98d52c4354b310b2f49a88d8d53240c926d174a4a14c417e16229d1b1532cc2c46502c97e558d52442553d10e10329caf1866086193105f9229a85146aa762768789aa3648ca3a068cab60a99caa08bd2061829c8b30c51664d45e9b212221629d5309f51440c42c4ccc154cbe94506935440d392c452460828d0f395290e516640c5e9350b3354a10b321628a42d03364514514538af15326d031aa4a44a4e512923c2445797a64a621ca292818b4885aa609b1ca4fc8111e648a49561926aa622a60c54ecc928e5053902c4cd3945093f4a440c2625e941136a98949664fcd94941aa5145646ca52205490e5262b88758af4d449c7293e28a2bcbd0cf0f656c4ec9995b274c586a9d613aa28ab03dd4524457a6226d034654f))))
(br 114
(br 140
(k 9 17 0x4ac55850cc526c8f8948989565f85144d96309f4ccb915ead817e948c95155727a252a79432b6448bd09d1d42747f059927275510bf182498578b90b94c44c49c95213e5445c9321021529a8930b3264c10ac860a6aa291d05ea8ab292246cc50b303e8c117259a524d45f8ac98a18218a598bf47411e274af17211e4a4a33244dc4084949123c4acb92365e9ee0a315a2f44785e9024c8274af32428ac993b272548afa3667a26192192a89450a2ab24084097a47444c44d454d4314538b70d11365985b8873042c68f98694844c59a520992f69e94e2f6a393304da7a060a7a2057d56c9798a0a7b1250d3d47cb90c5192564618bd17b51c8f0a3a7a29c4d91346d0f0b90a3850d651434f44e8a398a205592e4304af13d18a619321562e44384e95e30d350af053ab214e9e8bf06b1667b97230cbd0c315e2e44385c94660c1065c9ee15e0a34ccb90a71729884e94517262ab26484aca78bf17a514f727a0ab4ad330329326289a89d90210a1e4a898a15626cf72e51d40c2663e94309b20426d1323612a26c2b51351444c226608c951491095a3a47c44cc521c09f515132369d86284d8438a796ec5a560831366292b56c4a428d3314f5149091e07b9365b86311e1ac26c9f176a188d92147c29e20545136485132e50b)
(br 142
(k 8 17 0x8906b12eaba065a440d3314618a89a62206a0889a4209f3150f143256859720ac9526292112654444c53ca93dc31489854a3e878408a92240b920513264075125204b91121724c99a14544c5c98a85a520753142fc6290229c910c515646c62c94a2e0992cd0f131206a1845cf74ac21e94a3e3162dc16e959062525385394153c16ea0a3e85847c8597229e2245645d0bf24c614a19024ad291294c42fd1b44c12927c5f8c344d373041468f85ca262a29984d8ac83f902898b74a447ca593d13646c9304fa5243d1712b05594e2e53d40c44c5148996646c5290333c26c9484f8a51360fe204a7126a19130b916e2051f09eb165244a47d24a5591b42cd1)
(k 9 17 0x55417e4da86286162c1855c9b162b78136a1962358534b11fc09b50caba52162a292629aa288f1434a45c9620c12c5371451829e8316949623f894926a885884dcb15bc6889b9422529399e2a624e4794308b4dc4dd2b12b2e42c49b0689364ad2907d14a2fc50caf1729d9ee8985eca196f2d64dcaa8b694316b49c9a8aaaf6a9a268f82349a8af89333c4d92944c5ba362a622c47c830ee23e4782e51f29c4d85c89b28659894850a3629447c8f14e26c515430b12e53d11f13d23e4486499e15120457c8f2362e4545292c51343c29c3345283e97222c5b85c94e9588f050d4d2823249495f4ac9b05c8a74ad5512712b2e5490b919a1725bc52a7617223d2747c33c688a11922f45349e9452e4172a198289a1604a4b1564b8a864ac56573143252a68a1a965bc2864dabe0bf3455b023c94ab21125a4545590c54a481246589350252ac8ba46cb114548c9aa721024c4908a88a31365894d0810b1485590c52529a9721722042e44da5215f26c2cd2b2c4d10578913144ac4896247c2c4a1089252518508af33c28a9493a64a261364a44a4a189b292618a10519622dc9a9493341865892918a2f53112226225230cb11314d42b694aa22f44a54915926a9097226a4c42c444ab22faa481c4b92262dc1ec5393694826cb1234d105894330c224af93115153c9a9462dc53c9894529cc943c2a2102564c5159535310ada624cd3513150433c2b6618b91421225789d3144bca726664826d5f123544a188d3450308994512b286ac9624d444cb497a14326c89860460495ab24097219aa8a525244884789594f2865c89150420c2dc93866a9e4d8a08a31415641f54912b48454428d21224b909b14e48851a2664856429ead94611e559132e450c8992b28e1432e54f26c324aa95949c29c89a761410a32e4811292ac4a4588792dc2ac8d334d142d25)))
(br 140
(br 129
(k 9 17 0x46cab9470b128e9b8ab17e28240a6226e3544eab24d887095895ad213a998ab2bc9b864a8aa780b111646d451452ac40b224d4534204c90c14d4f72b29892229e2cc4e8bf14e2448d94526e9d89a8b10c50992fc2fc6c85f93a314b151413a55d45146648ab059862a5aac853959246159514bf053a8a408a32c42fc539564d44cc4d9929b811ead89b0fe588930b10fe1664989b31485847a666a9d627651c5f4a284da8e9588b8afa664ac9a97e1624ac9e8bf46c5142b64ccb15045053d17d4ec24436462992a683153d242a384c89689d2c460ab21b2315354dcc3055d2b62c3654f15717d53d330990912f4568ab0d93442fca904898a2a4688d92054510b0933041e4cf09915e628859592a4d547451c2d6909aa0d951c9097a17536490a8216353ca3a462a2ac821559159122122369212c41f4274ac93251c4504b962348428b106d15a0d6428429b22a54120436429c4846b08f3dc5f85f9323148515918a20c5f8558bf214911525e8204b11526aa8a10624442c9b18625c244a7242648484812fa091085544bd13aac8acaca14151415e908912a2ac890857d2156491a7658890959354544544baa864e428d210fa314c94941d42423a94729c2a44899e157484d91434f44e86c9663153513524618a33c514a7564518428790a728cb314f3dc54454499941157514f714f0f7565750f721cafa560754c435826d0b50cbf474b9)
(br 133
(k 8 16 0x24246c3552b121514515170f71564cc8d9221ee46d350524a89ee5ad2b2661334ac87a9e29e8f943029c873042649b29e4cc26ca935422ea18b595729e9591f5151d05197e26a438a49229d85a55b29a6895628cbda6a8f8bba425acb789dabe4ccab826a484c127d43092aa24d4a2a9e45ceb1351b20bf4d428cd52a42049a8ac8b150c9f0f705f9222867ba8a2145497a26a3645655707917e2b27b87b8d647d5114f1ee54853cf72b226c5488717ea2a5609b23ea28a2a865a4b184fa1e13e20c47a662665fa2e2760ee51cb796b47c5d44ecaca4a35455d3515945c27c40a8aa189293b147514aba56909722ae28645d2d28a0b955c56c6aa5a53cafa5628a13ea7a6a1170b92ae5bc9f50c478d50b928a95857d452de0e64789e9572e53b48513)
(br 135
(k 8 15 0x1652144b49509e9310fa588bd1666a8979474948e82c5452ca2b254a5258a8a47430c9395959492b222b25189d847ab24a860858a4a31446c9503c9725ea7a15956c56cc512a24aa1a5ea483053b14550ca786ca7a0813ac1e4b9122598b287593a3548d92a25a51859a5e2b24a4a18c51290b328667ade29e6c85eca79829ea269a85bc3554d50c50c50d514ec365351430a194e9da7a27616255d3d1b25451308f1aaa389a85253b2de5ad4d17b51d1f48427a28a5da862c65bc17d570bb50cb308716620c4fa522b62cc8f0c34cd17)
(k 9 14 0xa289b135192be9294c44c5590b595f1432cd4512b2ac94a4e0b34ac9489b1452fc3048f8bb093982958a297e26cab4745345349c9414744855905986b11ebe817a95afa558bf0810924d84d8be2fa5d8ad92b2be92a8a5c84dc595291aa102978ad859ade9da5a1aa9c8a88bf1262dd1b053cb933c1665c89f3143543ad290eb3146ca5a09f50c5bc7b244b356c4988b53d45056d43514514ada9e2b6969ee19e2deb58969d628a7b9634dc56caf82755b1dc57c7ba8a22d1b4d45d44e48d98a1373152d15f4944dca79575144e5352726294f2ae236564a7a5a1b219ea7827c4da9e1fcc55155b1310c92740d6c583fa626c95b1270974c44d99e4a8b111627446c9907327c5498ab281572cd5b2d233d4525e4dd2909b8b9a8a3165154d1454a5572f628a16e3148b2ae0bf4dca88aba8a398ac95705ba9a93966b598a2ccac8629574dc55cac97223aa885caca16694a9e28a53d5b3dd2b2ae514919b20c1a8a6ca822869a95912553457c9a84ed5f2c44d42be5896e28c6b0a316e3fa7a28650cb91522825e90213e504af9432c450cc916f14357c2e55753450d353dc57cab92626e5bc9d89d94513b4d4a6827c7350d5f125544cf4844dc2a450d391723643152d5941d65989b09d2bc26c4e9722d61ac2cc4dade24cb14f427c18aa295729a96ab61592e44098b11e2864acad8204bf26c4ac2c55b2ae4f45c96616645a8a2b62feabade7b8608b31527b8d955cb495b16d1574f52d26e50c2aeb694349d2945d13))))
(br 129
(k 9 15 0x5fcbf15e3dc5393916631412e5c8b314e1665591b30429c17253a861aa2945594506b24c8d97e172599a21212cc26cb9059aa23446094e16631429c59972304a0a9e1512ccab2366c85f93f14e1b2a793314f42c50c50d0b18a26c50c850d918a29ca189b5cc28c42891136a78a18a189b2945cc810b314a28c294a714326d4f5f426c54899a162caa184298a0ee0ee4d8970d91cc3394ac597225e2169fa3698834543081143344a71511514c433cd12cc27e4d8a794e29e26caca8a18a29e5c87b9362a2a196614f2a25995646cd90a190b34446d312fd2507919a0cf2e4858cf0a93dcac972ab85c8544b942d5f11b2a23dc978ab2252116518a488a7867abea089915111a4d42a4a70b526a29c5f84087d26253cab42c3dcd52361026298227a0811ac26c5597e17e6a8a742c5985988b33cd104b8e62cc618359360cf2169f92151414e42d8b2ac51414ec587355cf709098b1862ac5997226d5f13f46c1ac15925c6b2e43dd4505ca965ccaf8ee46c0e6a294327653a5e31619ea287b9452cc514a70cd2ad4f3652b)
(br 133
(k 9 18 0x11f4fc5a54f2421060fa9089b07d2ac4a5314ac0ca25240a423551312128653c8fa920594845551f262a0827c9e9552922be27e2155513f50d2b48445c9099a256256a194f1215ec8f81595fd2b4853f2924d5510948f74ac8995224420443ca916e0f626c548549065284289b26a5185e8a922647c9712127c1352f495aa2488409171522aa9099a9897222e4fc5152b2a24c8a692112b1f444c9598a0a94854314547c2dc628bf14547c505135a4172628a19120b9225211432828993d5642be958bf12150ca791f5442ae1f44589713e50c62a5653c8fa9214509f12e5ca56538b684f9652d22d2ac862916286314a29029593d0a197e2868b92b47d2904f82429593e3a9722fc27e62a520951ee5393d17e6a8a789e85fa9e9591f2ad313041524d48b92150c07308111c3b839a9ea293e090877040aae7b890936398609591573dc669064f97213f28a4188b0cd2b29483988b26c4a45ca425b82aeac8a529ec595695822c27e41952668871468f81512aaab96e9589589597a5c8a2a6a45d133641210b5524a895f62ca78a793f4c41ccbe936958a717e47c30e3c847cd94fc4ac1cc4891f09b2d53f13f2fd5104ac9f1ac44c8311f2ac2acbf14e608a0a425c92b23e44cb509b2b45c8bf27e22c2ca9f88b2c66685a95212b54429c4f96a608b69132569085f82051f2d4aaa5a948a182e53f47c4d89692144d6f0c0a921431821468f9122442fc609721224c8518f2a8896a520a550c899792aa4c5213541dc26d3f46cd1)
(k 9 17 0xb94f42e5315cc55c55c2ad5928a6c94116d4a52b1390b3364a092947c544544544b30b3204d926235415a6ca36145364365311454e4a90d90912cc4f8a794b09746ccf2e457c9895114b0f755ca7a5233c4a44a54b07b97a15a458a95144dc67a5a14157d1b3641b2ab855cf7544b482ccf7514949729586689493d1293dcc12620c13153913713525250c1dd372ccd909c9b24a4989728b84984ac9e8bf55c5493716660846d372a20b35bca933c1723042e49485c95295aae2de2aebca7626a55c2fc45abe2cc254c14dcf709e8b328aaf94309e966a58be9510b7166a284dade27a9482dd4522d570b945c262af8ee07716e518b30811664d8518b32a537365211370aca52316a591b24244816a9c9514a45c48fa5a4846a91b24c4845989b9224b4548b909b46c2cc3592b2d4cf1714e45b959514515572a252c0ca598b74b4166ab8aca6e9081225988b5144dade28a26e9690211a25c4c8a31362a250ca594f24cac8814a44d49089089b256a89452e42dd1b364d144c47c6c84e427d3517a5caa22a4b88ac93d0d944cc10a8a6a46c5e84ccb9204544d52e29882e44096627d290a18d95bc50c4c46ca26a88a5a521aa2e41665c8f222c2cc948a53648da7a908364a19668b8a18b90f23042e426d4313d2cc8d822cb314b50d4533c3054f1434cc14e12e5989b2e44d48da266c852c2052f27653d1309b29d290cf09a9aa514a70b92dc26aa894928c5648b13b4a51f3450f))))))))))
(br 123
(br 137
(br 101
(br 134
(k 7 11 0x9591d0ea2721fc9105489b404c504995225c9314a28ca289734414a22d370a952c770548ee1524ba56648688910d11e4204a9132126748a091d0ea808204e523a4ad292d423a45535099544913a4549310a514d29655d2b12b26449a02141264468ac9524d4d1157256949661222a49c8810a54c4405211290912f44c8a509b28a8b84c8528ee28d41344244528990912a45049d324bf)
(k 9 18 0xa78455354c44b48aa5626a68860a7212b47468a82122474475710b5a56a08e51154d5190598b10951351cca31523b83997e1fc4ec2f464a3a3e89b4845342722728c8969395351721623298aae52ca18a692d27a2a44891527211645d014ec4f48c852a724c4a19ca1da9b81ccc95048f13529a2664dca693d24e8c89a9014b4928ed0b897d26e9a93b45426e959d22323348a92d5049d0504e94741662c4914642f48c9922625688c9154e446501055cb346422c244b116a2f425aa094d0cf4d4b33a44d5390814c422c5051d0b1464c90b11662949aa029582944acc117e6489b16a1353a4509660e622cb10a51669c8588b3405210991623249c91515953421c324974ec26a598b129a8c9a217a17aac8a513217a294c924a5344651d262404e50a116a4f495ab2132a0858992286325350afab2a68ad26212224c60845a6a9ca02494768204c11928e8988ad2863245e8648ad1364089d09107355ca196f2cd1945d450a59162fe25622c908c6a098301988b11918d352ceaf828a8ca6a45457d2124c1d29a95115148422c54490926b3a3a11d242729191a207f136b393723258d2b5342f2242b392e18c34459d3522c47a768d85e88b17e12623c5e88b2c42f45f8989a25181750126a25c4086723a1d4b307292e28c394930e508f2f428cd118c2845689e2421264d4ad146458608ab95a2865a9270a1afe15aababe12ea5a2e438a913906497a22c404a9166a79170a9202152609ca1162a45e8c2a2e448474a91621529897e1ca2da5342c545404d11f415a6888b1ca1ca5499a15729e28a9d8a92424596308b59c22c7f0972cd2b1711ca202549210e51322b4d10ad2042b51d26d29))
(br 89
(br 77
(k 8 15 0xe91514649082fc514cf0a925a5c9014ac5ad3713922a256a2840a6e13a809a22861624f8a909f2e5210959723a49c85192b22a4ca1aa08244b14644ca8a2a47484ea022329c852d6f4b44e4988468a54050d0ac9395152112b13e232489212725ca2e1521263b4ad08527c5f88116a2dc10295867a1a6c83a97216e16ea288c8ba24c408a2a5668a5218a18a868869b21b22647309f17e4084c862a1a4a4b709916e19c9c83a881364295312e41b232848a8a15a948429720ee5447333d1d)
(br 149
(br 145
(k 6 9 0x76856cb684aac627d454649c8b71cc14a5b91611620cbf0bf1162f82f8b627d571752ae1b24e5630caaaebd8a28ee32e45a32116908628cb89f4649a8e64f41cd155ad37)
(k 9 16 0x418730af0eeb392e398e2264a892e4d48d08d09911aa89060ba242768810d94d4c51351723b81dd7549d5309715321a4884b9532e4330244772645c84c8e62bc2b254d4f25c17a4b8b11592a24cace17a1b24b92a3181ccac8ba0e69a8b91573b454c810b38e61da54c650ed2e4409572449f0d110d5c42e56710d0854046c92154c0f22455327c1994a03888127c364609192542348c9323984f8ee0e618a4f83994a0ee5c90a0734dc464811190d92323991509f405450812e427c39a1a4883389a8fa2824655922e4bad61020a91dc7d0772e4cd84a88d1cc1dc8c8a891911a2551d08ba8a4b8a28a292e1dc1cd0d0774dd350770971cc3c87d5342744a85e92ea0ad61320cc1521994a23455cb720c09d1cca288c8ed2e425c4e906b38234b38e69b8a797b30e0ee25c5645b8e60e69aacecd83649d1592645145c92e8b8c60fa4a42e4274730733054513517f4a42752d2026c85296a12e53461d2948417d5754c2b08b8c62dabf8939351172455b0b923a12e949350990974a45b825cb711a1daa89721da2dc9d18c398628b70634642e431aa240ace046491194514468e626a4e8b71020994749489493123276972b3b362322dd570a693d09917a2345345ea32a2a3a2022e5170970e617248a821da4e82845e8e62753511d0cf1322825e88ca2ea290229a5649088ba8a544a088eaae86ad611d52cab8768748d91414651d5ac2045acbd1da2343148ca3aac8a8a5216b3a46c8749592324a4c14d5371ac29659cabb4e28a8b9290869b217e8084d50d344434bd14d4845b4ab9674a55311729a26a3983394a2720e54646cab24c85f91a2a6264295410e9534b717127a2ea435353445049093921a2846884851d3a41cc2bd37464bd5ac8b))
(br 61
(k 8 13 0x4f440468a821b29a94b4049d4b423c274d94f4484465174e498ade06ca2e25a4eade328a691713528255c9992d27473232a092d2a2454989210914d48e90213913909d464c11193a45504cb0a4f44d5191ac234305353444d53111d0914642465051934427c8ca4240a6e23219e4f901068a2a3a41cc40a32132809223b41b24981cd192542fc399328e82028ca2e202465350991b24051d1f4484474e92024f45f845d01344a55143642f42f4e96146280f29aa965044c8a926e26e469a213952c26a80a2e1352f4af9593644b49909c88d52c54a3a296a097e1514d4908d90991d28e94153d0d08a9321ca8c8305192144e8a1189296468a90c113e9885f8992022841947298226e534a59a20d120c9094b23aa78a68e54647d0d11cd29)
(k 9 16 0x8b89693a16c22c5044ea021328aaa61ac245012323955920249c9cb06458aba9a1169a8465171193952309ea02455530911ad450e929e1dc808969411632e21b29ca6a68a1a1395048c8e50d648cb90b391e1224f8b792e55c4344f8a095123c9489492ea985786c92e1724f84086529e0c14d47711723c9118c404365511293044d4cf08095a4689488129a689261821821d23284d47736480b0a1da2dcb90b726a24d3d0812b4272a0848a6a126948488930a69264ea02688d618a24c4e424d450e52f44049a91d36410115d530beab89892523a48afe458948911163948ea46a5849d2308ca4624ea9a2e25215a244ed1172948e83653715154d5910207d4a4b717115b39490872aa6919162522fc930d612648c8e90105715322c4b89f12655c35a52a5b1623a5044d412e6ca3a31831a0254c26a6084b9b226a72a522024348e92626a475230d91514343951905b97e8081f4d94a42f44055310646424cbf48440490848a8228a94840893464d122c4dc23a9a94d11d1a2ac84689923a8089a8ab9ca2e2688ad4a54b1ac04fa82c188b4949393302b2729162e5192a69186b09d2a62a65450122a46419e809195153556d7b1412723a427a2fc8f4049b8b904c9353444b8e91721326ca1a4840ee1223e88510225d451728c87682468ca8a49db70911a21b23aa1a14a1265f8a096e31501062922202a288c9b21b28684c9011454d4869a23391617d068932a2a82234464bd0814dc484ed185048a82234d143449c9b92d2421a24e868a1a2323b4b95344642be68a1a1192f450d0d145234730d12322349d03a50d244aa9021b20eec293d15a19e2f5194dd351ac2324f45b9391ac2969a8bd135304205211212e53704597a0e66086091a2e42024589727a6285e88b1822e5191a1544484b751431418a459b2116404bf0c51ad0d4756b))))
(br 81
(br 133
(k 8 12 0x1210aea782ba4e17a4793b02d84e1721725b8cf0fe3588311eb38298438fa0a621cb908726c1ca464bd162242434c90bd2448f07510d2e44d97e318908d113315939541192276ac8a79412f42f54d484b916f4d42aaa789dab26a823a5e94d4d4908a6a4e4c50d1dc55490a6a242a0a2a48c505271151222b4a6a6222a5549892115a968344c90fa20c568b94a4122939292424b42449392d5542945c8913250d06494d48417a90aae45420c8688f544e554c2c4908868478b90fa9488ca425e93108c91e20c464b91122b4484a532412292839529151282968a1a6214a3252124e868a883956524a4c4b94642a62c4730fa245153449f)
(br 157
(k 8 17 0x15a40c26ab38acabe2dea88ee0545151dd752869b83446308d59c2f53516e17a3b8d626a1352024e4a88ee2dc3b09a9aa3da9e094aa29a8d12062a27283545c477286b79531010b91ad6711e9c8649010a616e2e46b1671523b85b87717354d1f1752b29b83b83b9ca2628eabe90857c4e8d654c54c4e8ee11a4783a5514dd156dc5d4a19392f62864e5292de11518d532fc1723b8970ad1923983b9224a44b97a2c53517e0ae4782b8772a409c8d16e13a4a47b07d0af59c4dd030e52065c8771ac3245481cd5f2de54cbf16217a3444c88d162324af1531ca59cb90b91512425e8a923c54ca79672dc630bc26e3886882b4c917a9a8ee0bd1dc6311e072ade29a8611e4684048f1721dc3d9522dc1d24a4bd08aa5268838972252274b71ac9f)
(k 9 18 0x7284555111a0af4341f51510e9a89893949c80aa62d84f8e516a2dc6888189f05e9a2324774345040ee64a6a0ee689aa48c1dc2450d1dc5288c8e94dc9497a0ee438cf0439526484a435a6a4f4b704dcc91a255c6b0d1364af5ec26e2025050d13529455d230d94a43eaf65f8f62a626656c15e94a6e26e918f6c5872886a82050a1a4a452887545350d50fa54c2fd290af4dc2464194a04e4f8874844a4a993755c29a3552d21a13908120296aa62746aa6a2a6544ab9395044347b56c49c242948a6a5aa9849d5348c2443e8a523a1ed3762c8b08b08e9b223a7492123254cbd02a8f66a88e83d94a15a2f4550570f6489920ae3248f0c907716227c5e9160772f4588cf1f4578b70ec398b906c97a464728a0a1a22c24e23a6c8528731c4bd1352c48c8b91dc5b045a0226e3d85ca320ee12245a1a0fa22d1d2fc1372425e8af9a226e4085b93a9a8b913517215e0ea5ca423444dc485432ae86a822423949a90d16a26e0fe5c8ad16e26e8c97a8e8d6b5818ca69430b5083564434ed13728640b3622d29020c86aaa1a248894a02bda82282434505215ac3641aa5c8bf484818e54749b)))
(br 77
(k 9 16 0x5c8d10389a20893346c8ea2348e9261291ca45c9323a2e4990932526a85a8ab8b52646a8c5119122394b1174354908d93b40fe528b52521329092d2525c85c9a24e44742e5312a4d50d111d2e4ad09491513110250c399a2af85c8da264b10949620908f26a9291725a95e15a1cc5485a91e2d69b84552912658854a1a2e426228a949722826887295222e589021d25299a1310a28e887132127504504a9174a29d22e48c83aa62264549da0b15144c4b921a858908cd2942c45c8a09d22828c89b94b474810b90b91ac514811454c42e4d51014340da22c5488647a2e6293e08b5c411c5882987327ccd1011422e4d511d1623546312922a4748c9022364a4d905088135427c2051d29a5c91b11b1aa45a4219a3549504089c8da24227d290811aa319721724c8949420752045151d2624e4d9202868a084a54525a4552b09f04c9724a52b4344e495a420b54a49c84fa42ac84a48693e0e64f52b10d22d0b12119a1244654516aa68a090d404d12dc07721a27cb90e4564a90a91744749314111724c364ac872af64852909f0691722344cab28e88a8935ac1a2bd850a422445d06d1522428b9da5783b45052505493e8684f92d15a9483549495127d212e48109089593943420cd113127cb9152528548a19392e2534808a7a3a908a29270911529c854a5a28690a2e23a7285c88d07f2a42a4a51029598a09f122a2890a0209150445d594948a8175192024854d14527272845d4522a48472a1612b39418c8114505d1fc9f4a4b133c2722528e9014840ea505551294e44890108d1412e51d43424c22cb10b1564529ca0adb06a093711d2860fe49abe81852d0d26221a9b9551712522dc5c4634744c4a7a161322e4938b5a6e4c5414ac4a4162949021a220498a1a28a4a49d0d12026a8a283daae3985287296226440919152478554750a53941cc9108120cb945cbf)
(br 73
(k 9 16 0x13a0a609d17c0ca34463252bf8d635445c1c46b23d4b0c91ca1ca8c8988832a44a4c10833545ec4e854a1a354d11ec15217d530bfaa64848c9a22524cc6c886a724a4909a22be535194d452d1d59c504a89212ce81a360650d115d7f17f35457d4f0e51a20fa23455c711aa2b4c917c1d8648d64581b46089a91523a2a4ad334324a504cc488d64e8c108699a304532bc11e1dd0b1165883d86b2d41224848b0f6304d50468d614c0fe298868d6a585b0668af14c8b054a1a0a610529266858578c120cd127c0d66488b1aa09d304204cd0cd1828d92107d354950224c95fca784e4c91422748d08b364224cd43417c3d88b10d334a912108d1294846b05fc5352d0d27c0fa8585f0afa1a59c8fa960ec3251b01da3641aa60408f62f88b11946c22c8c91511546c6b153045aa63e94511a868a291b16b17ca9835a163988c88a9354a446d5309f434cd344b71430cd0ea9a917023529135434af0ee2641d44c94a3d84653514b4744d43d91914b286504a9abe3a8990e54a51b0b515a2944749121a85854d1b2dc20429e2a6ab8be578990992dc4e81c4c915a404404771ca47cb122cbf0ad08f0d62bd4b1522d419a52ca90a58be076a795e3d823d530ee1525a94307296a1ac57abe0a1a3247454d2957cad46ccf)
(k 8 15 0x106629522420ae14d571312424ad6712b152364434434d923241a9e1061326c88e364a295132646a8a39ace95864a4219a938d607d2a41cc9912a294d12dc252bf83990d1ac4ad450728d63283589f15212114c8c8fa5b84c88e1dcbd09f1ca1dc4b9620b70fe668770d121c2f8912b42242f51915a47852cb783f92154c479522964888c891274464b10912b4bf0cf09993e3d85f5332bc10d1aa578f62b64f9535ec2bc6b06313e95822ea986316cbf02425f92d57d5315318c4c88711e25c3da3607d3a4488c92324f97a11e529011325f88c9922728d92d06293e9084f88c9225e95225626a8c89d89f4c45148ca5a1223944fa4a2764ad212c45444c49114a21cad1390b3a36434a98e524420c4f92b2769084854114b4d5372bc0ad2fd1d2a645ca089b89f4ed570a2afe11b484af1a23649722d03))))))
(br 129
(br 102
(k 9 18 0xc590d0ea1231cc994aca9a1a1d48da164c89d27c46a6a1314ad23075294a705290d5c5192822568e92326442d5311d46cbf099992564a0839a6a13a3589692526a4fabe0e6a682e45451b2a65390e13e4782a4c90549924088d0bf9374ac9f05d1921923a89593e20a4686294a5384947313e23247962458494628ad20c4354311e6781924751b20c1ad3316a5788d89dace53c9b8cf0a7906578f614f05aa1686886aa628a434732862a650c8ca365389a88da2a48c968b390d4748289891b46427a8e8c91d214e8ca8a5f84652d24628a4c50521a4792624a454494525153445450d01d4a515e68a8225a5481d440931504b9092a0a6c813e9592f1228692526220424aa094a534e90868a393e6c8a947414521a4b55928e4dc9911b24c51c28ea28a3a6e4f96204893e9b84f96214527d3112682a324d842c4693524a4dd591310a7826ab251d312928e9722844c82e5312c4304a91590a090613e2049b13516712b434929024c44f49a87f11a458a92fc1fc4d94e8e93712526e829b20995448d852a4a5344353527a4c44d52d1511532051509b8bf29e9a91a74842c24d1d10d4d48d94e51c4749b1590af51c5382e959162478a7a6a9b83044cab22b24984c8d913f2d6ab8c5a662d6a7a3a2360ea9ba6a5f8be947039282136a3ab20ea282544394c117426d472628e8539472c43643a8b14d52b464ab)
(br 142
(br 149
(k 9 16 0x5f818ca7364394c90a933c364bd16a29a2fc2bcc919e2f521054a02091544990a68c697a4889b364b308096617a1225fad658c4c88b29e599b2122294c90c921c23217a24622c991191b258d4d242629661665f8e617e0d92024c8b1a9a6286c95a4188c84c9013149b5142944b8871521064f8730cf1161ccaf062a022fc9b35414d59c60a425242fcd9083136a3a360c52942a4b316327c5782bc9f11a358a08398629668c93226c2825456315e1663988c93619e3552105799e98b2a11a242629192f420c872765c8729510b31722b25250b04b9660feb39521724d8428c10855642c8895452102fce51451ca4892d2e44b4a905c9021022a29f941394c126a17aa3a32091172ac86715912e3e807f26cb92049a89094a5f8a90b312267a6216614a5f85f95217e6a8b50712322a4c14042a48c88305e96635862d7f304464b381cc6b4349888c966106549720a89025c94e11a0962c640922122ac8204b91cc9a93b2fc0e65994a05990aac85c8ad3b4548b514a51c9b364ab)
(k 9 17 0x1dc9884c8912922a4a89412726a8c50b902e4bd544d916a27a90931202242544809313244fc4649b02649b4fcb908b52c9d91b3144ec5585c86c9565e83d88b10662a9e11926255855b16099a3252cab276b391b304a7022c4da8a8c8a907308126cd914b0a29b2628a953c21a4f4d92f42a4808a78988e217a8c9b226cab03944658b53c913044842a29c891a429e89ea9214b0ab5cd5149453c5452550453c544a79569884fc9b08129eb5923464b90b18a28e626d3f04b982a782ac8c93d4fc4d97224a1729e90128aa58234b90f628aa583645c92e2a4304a72ad3359cb30579162ae1252aea8859abe9989888114a9f9562721b29f95726c2ac435512622e4d90d92ac3658b10d55c434b54fc324809213543145458b216a28234ab0c595657c832969993b53c262a5898a1a296af9450850a8a321169c94520249491052cb34344d8ab28a156c59b21265aa7e3163169faaebf91b04988b0e6272b1b362bec589ead60d94c50b0b8a624e45dc9f97227ac58d528aa58464a5a8a262c58a59aa8b8b58b1a1621641a9e29e126b5820c6a945316bb8c58e60c5a322e4735ac57956156a5a660d69d84d9492a24ed1b59cbf))
(br 92
(k 9 15 0x9d28642c504b51525445184184d91727c204aca5614a9c85642050b5045e9ca1ca20d231451174e4564a8aaa216a084888ba729889c9312b442c91a5615a2aa5049109b4ad4f0958bf42ca1a7676a4a1022f45049f106234146a099290828c50d472f428692a8228e22e2cca397a1662561065f90223c59d475054504892b2cd230216bea8a28ab294724628aa09066480ab3948150428c8b992988a72f58b16648c959311432ae5d5373949089589597a26ea0a4a25651c4c4a39ca9684c92d27a494348929622f4c504f8e52ac2f4a390a25c6481149920c10a31455951264588bd2441a24193a22e59a8aaca3217a51c2fc464ab1192cd41021420ca52fd4111a4d836551272768a089c92512151d371414b4a989091942c1062bc5989b50415641a8e95828c4da822f290a5ea7890855a561ca2d6908a196b1392ac1aa55936958a19572428ca8228e4dc5053f4b44b49f8a5a4a09f89733c830c61cc354ab4ad0b0b31a14ac57c9b095a4255895a7e97ab21472ac20c768b333c33c494ab50433cc94c50d)
(k 9 18 0x1d29094624255a6e13748496a9ed18538ab4ac29c9bab611e13e40464a42a18808c512150c4549091b29c4dc2588a8d649448456cd522c8d97e1014dcab090956958a384d4914ac5453b0929828284d49d852a5651c3a89d9929b89c90119211e9b83a9363164192b08f106529aa90828ead8afaf69b9432d613a2ad2b13762d19055864a7690aa623214756d1525a48423c5f9561924657b12d50ca5839841b6618c2fc9a89b2ad2b17b2964ac53a5e86a9e31a2722451908325e0b5435414ac9dac657819e4195b0b34dd1525648c2fc2ccc549420ac5a328ca6e9a94d1da1374650511542c3052b1531668b89aa4a22a5a85885496620ccf2ac3242fc4192b2ac67859d1524d1b0751da3242cd4d1564150d0630932cc8d88b84b4b1504245050b1121414a92fc2aced0ed3645a8909472165348b88112f04b4148d94721645cb13149b05893e2424ec958a3136398649211213b45a86492233d1b0631462464ec752a624c13658a0a46c7687b23c20a628d119e3b448454992868465370b12a25f92b12b4d45a8cf1365595e24a404494e905391626c4f81949f2a42a49b96690880a5a2a6162908e913b4048d880a1a5f8869053442c4688809523a45596a0b3314a98b51566c84789089a92f434b32a646c2568691b50ccf096a5645c858a6a360bf54c5350d484c9295310102a08932fcb112a364568a10c52d417e829a22b24042742fc8d0e54e4d1072a72588808808fe42c6293214e24224285849a462d49a97e314e90811668b8a715a2ac484b5404678bd09f49420c4689b3b44850536443414e45883484c92941014aca194e2fcada7625e4149a8959923a44350b22e48c0bf1a42ace90bf4e4b10b12d4464204e93145088c9b2136688144a508b2c4c94c452413e768bf15617e26cb13a46a8cf17a14a6c8d12329284c4a18c52944c53525e26c8c91540422d3b2440e529cbd19e1565a8c921d45))))
(br 133
(br 101
(k 9 15 0x20455a621ca928a88519d20ab454a88a94c44551943411e98a9e21a1a22a53104aa2a748454b115214696a321154c52908d97649c95a424d8304484464912c458cc909ea8649a6260c19298a66a28b18e921c4ac93a7621a2a25153105d92b4c49d859d3b46c394ab040a86a2a4226221a9099213b24e2ad2112151449d0d3a4a504eca32a4484d1ace55ca3122514e90a332453cc103b946d9831b26282454545192620731464883994a64825c832a42ac3e93113146c94982b18c58485932a28692928a2321fd5729e0754fc869451291ca435672a2b189ea364989492b14f2442b22523e8a930464afa2523985494a27a8d88c8c12523a5454cd1d09aa3259cad95529e4f49889f89f92649ca3873434958474e911939430529049aae26293848a365488d9191574a4829a22324d44d49f9d2156938ab8b54a50d58c26a2b44a4931521a258a3228a8285a84197e16a49a1aa18a284c4ab3168c89e88ca2e4ac9692527445ce916746c3442ace51432625485888d4ad294cccd)
(br 149
(k 9 20 0x28a5c8cf13ea28a2a1a274e91a211a48874949232ab8534b93642e4d50d91022dc2e4d10ad16e668a297e9486686884c99a5c84f8b8a6262823268aae5b82cea293e6c8e6162091162c683489d2d4a2897155365590a91452e44a4a72042e46a9da318464cd1ca14a14125a4c99a33c484c514f2625ba1a0c5434730732744a4868679294842c42b4992ca8ca8a2626a95127e316a286e1524382592e09f51416d571fc55ca8a1a21a9894114d4656328e298b185656307c631454b459cb592948427c1b45a86a9520f8bf12e2ae3f8860ea10d2046c8a89a2485290a293127ca7863534515171ccb950c9b0ab8988e653d0d09f16e29c5fa4217e94aa60a755c988871452529fa464cc252464831452fa5643345f48c8d94755703b49f2e48304755759d3f17d53c7324e29e5f82425c93129c9384710e14c2944848697222a22a3a47333493906a989b0ac9722523a45b8e6524565191452326c82e4335195f4464c12920beaae39a52262c394e17233413e5c90d1cd411191512820b28c8c613c26c672fc2a41454c50d17d4a4b9131252145474e91ca1ca8a98228a3345b8474e517260a3213e262474a912a19a868a53645444d410c8116e94854a8207e0bf4347f3658720d632ac0e65c8870869723b81dd212945352702e4489191cc5293129c5448713114a2f84549114918c5a8430aca9a13e18c219d2a288a94514c770e91314348a85a9454a41cd1926d630535454348a92d04c567295210a530eab8b6a4e10d5442e44d4a4aae7288e93145430472a9a2921023251903f15a204e9262a2ac6418409210908b11524d8a706327c1624d8e60e648a624ec05f55c4396d15158c9096720c5382f86314714c9b06314e4f827c86a8a4b4205211ccb950c21c398b188714e27c464770e65c8a09212949894748cbb)
(br 95
(k 9 17 0x54ca0a8a8cac651d75061d5358d1b16360c163163475750dc4645f4cc9289280dd773341262364199ab185d5632368eb4602f4ab4cd771ac06eba91b0951a221a8e84cd1721a488868ba91b4c49e99a4982593328d8b05d451a3a2ecc998318c58ca390612946c8b9264d89286b2a64c428a9293123699a760a31d28a874a7a27a82849ca349426ab18a34644652356c21a17ccd15614149c5dd5309b1224853f15951c83055891119262434d920c3d8419172ec2e426c364834c49a855a3a0834d4cd18d631170a7434132324968e94342b4aaa524f44fd193344d41dd311a25284d56311646c8b9474743448b94b26c9308b1470b924a3b831a1a22d271634c44d55b2a651afe12743423aa58d1a4e20c22ab18499b25453f116bf9211211a32c6bf93b22a5182625553f5fc5fc20cb94855312727a2ce9882a53121a28d1d064aa6908c7983465750a35ac306938834944f459c9fa621468c851a4a242498558355212a6af92920d3353c09d96359c4843250d13b2f46328c9f9172e44fc4846322e5148319a1192528b8a89312528684e88311922e489a2484930a310d24c20c49a7e45ca50b11725142442ecaaa7e10233463081514205314344c49507527e18c338869066884fd312a42e42ed312423351726d43)
(k 9 19 0x25262c4a4988ac89889120c39a32b184189688ea4239b069f8a311d27aa291d2523a4909262324195529223a928524931a29881cc6b2c609f1cc832ad33121086868a6241a36a9824d6352c4c4688358a34f428d254ec5c44388d8871d2a98232669065593b13b28d5b01a294921163242a290628a98a7e16a484630cd1a2a588d886a4e2329f9411312825249e91958d5b0b1845a4ead94619a55c4754b24c9b12905ba5216e90a1a4941ca1da51c8c9722d45d9361cc2628c8948e54742793508f49c8358c1a24fc34466a524d85b88f20c9306311621c24226c45a4e2429d91e20ca31212762fe988535274a48aaa62620e52ac8c9722953301d4488ad1929388aa765185c90624c4c4bb1dc14a9082ed213a43a4988a305c531354a29294cd1d12126258ca58989214750d17d34619aa9a2a1ca514ba820d1d07d1722a52958c334932621752ac1ca5590619a49a668c85c4a30a656c4d88b0d120d2529d4f0908a78c655c96aa60c14649310e16a2324a4653341ca2048689f2e4bb0498b65285188c8484892324089493e2f4324d12e41a2609261212be544bb262344a50a2a324344a99a398464cd04a54526a8cac61cc434344b910d1728cab221a49490a9e19a076972c593e9885c90e09346491068946528262232a7a420c6729172e44888688692229472a8a5d9060731221193350d24c9d81cd672e428c3984f99a21c831ac12d24229e868e510d2324f8a7aa65c8a52765191e1d23642ec868a91a21a2096868bb10d2422eccf27c1a2588d50d52ec634c421a485314fc4841712c531252a2a2e28a0bb434812422a413136496a1a29a4c521125252a293e2424b4a2947086a52484988a2a32ac8869da31858d0d2322fe9095525a9f84849f45c2b29494525a484e52e439408672ace1253449f0a516e0b54a441452a4a4fa1a25252c27d5712946d170e5131414252b19554344c52d4fccd26d43))))
(br 101
(br 134
(k 8 15 0x2023a4b313624c514344504e511f4049c966166b194a23e4a418d6333417e498c91051014bc8b8c908b9523253113122e5f94a0c62ec5e84c88111a4d82728b9065282446328c294a690525259a4e0991591d25297e2d4cd50c24c1dd270b30cd2ce54854a022a249ac614a64a3a2ae51c2f81dc3888e91a28a4d94a4c4334989563982ace516a0bd19e2583a551272464ab514514a889b18c2ac5084194a325311292d61d21065495666ac60831192028e96b58d2709a84da2e1069896329429a418b59761fd2708125266a860a928a0e274839a42474404a8931272485272946923a938a53a44c8a928224e9c8d11022b2515190e925c2ac54a6248966958688c91522ac2442866493105aa8274a8a1454bca09471069094a0bd23c458319362ac244559061a23a4a549c0e6b98b99262622a5632a28e8294bf119244508409520994645484c8da558b53351b)
(k 9 16 0x28a9894726e488518518559374c4914ec2769b85e81f5214acab13b3a41224dc733242cd294744bc8e93607303184a9451cd352d65652b126b199a16624e9dab61062a29595b28e4d42cea386491d4ac1a21dc46a8a9a8a39ca0c9474bd58c1dcb39268d83252128228a4a48d8931210c95143a4a5252a182951b0c951494a6698815690a6612ea1a762362ac4e490831a8a2324885d89b20c484a51452521a29292121d43020d192ac94a660e912b5149c922454909292cd271250ad1622ac2a44a4ad16299a321268a99a49c8313621c9d94b0c611962c7308c91f4cc93098abe2624f5332968d84ccc12324854509312b4cd291452ae2321d4b3a6652c949668ea2e0b150c5189301fd33286908991a22c47d0c11cc05da42318a349c49d1b26c10224d431212c45591d4c41ca15298842a8a689390729422a44dd1d13b2ec4749294546d212940ad2a5310a49528c854a6a2324582c555133032a5246c932b4d10999522662521025493124cad0a92ac508a5943232232232559294cc5ed3711918cc1394cd41445c98859cb18ada4e59829426a8e9224c4b34cc24e8e893a2ea5890895a6210516298a660a5aea4cd7d14f48496a3a5485191d12214a72a7655829e548b34744d8ac88750c95843a764c52905d44d8a52ae8b893a2abe893a524e8b99270b326a0912cd2b042a5645a3a12949c598d150c22e2642343ba3a48a661ca22d3b04ac8312650d1709c89926a8b88520a5985655126a05913aac8499928b89908b49cd109927247ce51170e92cd1d14d0d24e4648e9484a551501))
(br 93
(br 141
(k 8 15 0x1924341414345e9d212b454c90a122a9ca8a4a4106314a516e29a4d84bd7326e24d1d286908a28428a112b17e64a1a2a53110d242515191314e4748c92322a25154108b0eea6a1a08b4e44ad3154c2e46488b0c922a4088692a494435195243241dc1dc1dc67a62b189308313129c8faa68aa6a2a41acbd24426e90893922276284a51364750512109b2a624d312d421a26c26d4550c3246b0ee05c88318c20c8e8ee26239ac613620d434ac244504489922c445458ae226226258a9228a064a2a989226088ea52182244588919162a5392fc2a65f93d48517)
(k 9 17 0x4548e89a88ea42242529270a312252429c48ae654c5ccaf454a1a6e14a454bf0910439461cd01051a4e13949d01172a4828d15474a1a3e1532fc146908a91ca2429a88aaa69b8b9ace0bf48543073146484a1a3e8283994345c17a3989f10607307727c41aa62bc9108349c51c31427c5399213e748e68e83993626a0648e65387747424443a4e2bc1cc9b09125254c8358c2f42453128a26c9383a4632d68e96628a2329a9292ac2ad1d22a50c3b826c3ba8a1229c8e6b18a1a762da49c4e4262be91d5144c51558c28aa193955422ab19394ec5156718c5142e44648e982b588ea82172989290a288e972b18a2a863196625a2fc49d1554d1713914d2824a450420d472948e8b9894a864d8a98af225210bd46418c9382ae52aa618d3109d5144c473121474c90b886aa2a50429420caf24e9c992544910274730ee20ca5041a8e938649220b74851d0b599e18c9b3a42444e49091a192262a996b09f3b4750a199e45c504b32522a64190213e3244848d1452442cc5390231896898a8a2a6a88a68813a49c8a192f484a50409061632a64297e27c538a88e655972868254abb1214aa293121a25e25e5291d1212a223a4895721a14a18a192a8a3a23a869195156b5cc2dc528535631634e4ab20c27c418868c514123e4848309698a9d917294106b19732da5ad2754c324b386a89aace12a7490d1352b2988a296e3256312710ea98c60a72765784f94a0a92945792720c2dc8b8a2863564948a526d4305791a07327d1d09b2c40f2262548679d28688b94d1cc4e94a59a029580c51353a51d24e9b92545498829c3a451453a422429ba3a4a5151252e498a562921228aab60b94943953113d485431410d526e9c8e91724c494a3e15e15909d122a29212e45785fa4e8b91d46523))
(br 141
(k 8 15 0x8f817a3994e0fe1cc9097e23c1ac9359c24c8b13718c49d5312b1632f423d5312608f54ce545424e9590602fd3725e39ae61472bc9302fcb95155314523abb820d7309115e5f8b9a32988354a711d2f42a4cd23e23c2723f91909aa8a748a9041a566c97eb185f86689a97e41a4e8684d47315f28a28a525332960e6a9857d7324cbf11e0bf4ac36458cc149c3b4514a49025c817e3052b1fc478a995eb39061274c45fab68b8b387712f0b59374744dd410ab4bc2ac83097a562dc634343348ea0ab9851c4bd2b2ce688a09ca4148e9414dcc79732b62fc59c8314d0a6a62514b88e94742641cd2f5052b0a71063ba1ab1893828ed18c686860c31a0a4c56750c086b0664c8e92151c98ace5cc2c682a8649818c8e93922a4a5632d656c514bf24209c8a91213a4a512c198630af5f4152679213b54306689150c9085fa8a57c730e92423444f4988e92fc9345c9b)
(br 149
(br 145
(k 5 11 0x2c45f56b5149892525a232b69722942e4af45c4851d)
(br 89
(k 9 17 0x5f44a5590ab8b54a4a9a622522c5450628aa96e544c14749387691d24419e2acac9294c4244aca4e475350365290b396d4a5450ed4b4588bd0814a4a08b5a9aa292d2728c97224a4b4af09b157464204465295149c92d14a9886c845a8a2329288ca8254c9893525a9382952725a25a2ac8c94962c3057d064563464a48b1a82a286c9454a51d0e913128aa48d11534e494a2a8b8304ab13a26aac8b105d26aa0818a6c9391cc1c44e48d1163142ad2745c9094a13a22e9393611522e0e64d96211618a39921295312522bc12c1a41824889b116b59561373042a4be8b515911a1f4c12ac5d05645a9222a4ab4d4156a296e1b2264558a908b33ca50629160d92945ac991cc2fc939562dc5714524294a3a8083148124e234768464aaa2e54cbe868a9a0c527d311512f47694124429a2a989262135404a10bd14533ce9081262688988d1282484a92944a4364c7ab229425c468a519e9a867a5e2b226ac7a4e26a24250494a9ea985a8a094a56494a62578528c51212a494822ca933c544a28cf4642a4e90911d25e867822c852a45a84c8813141255645ad192444087d2f42f43149b2dcd947410618a489da1564088d12d2720ea689322a24e43654d15e4843c82990a5e8a2931159364262768a54e5170e90914e42b25e9b2464205310810ea90a5e0c6ab2515211213a48c85acd911951490aa22d62d690a822da22eac9410b753531474234484bd13216a768b70b5205292e50d)
(k 9 16 0x14747428a2a22193623a4c44d85797ea38a3a4e8685c8cd1828c8204bda8e8a86c893a024588e84da6249d171412b20b9464cd0b9544588d504693e2ae8b9820a29175649d8a8a3a358a8a2a5e87490104d88d5450d0d945cbf08c85c941544515570a2a3aac94d25e8693b2dc730ed029cc11d20e64199a2bc93a2a22e8f893a420b72e4172668b71d248453cd90d91726790607f2e453cb726a2a4bf0bf49d0d0bf14a80aa611a19a0b908e9026c9363550d12a22a5e88688123e1b28e84088a97a8c86c92a5f84a8d940427c4a881094a6a464a289b2fd171cc26c0fa5f85f8ed4c44c49ca2a22a7485f88e8b85fa022322626691d1725384c87d0409724d8a71aa0da6783549b2d4244bd0cf1b22fc4895e13217426c8126a66a1a3188e86c876959141204505531414d4bf1aa33d5129e5144083f9455049c848a9a2b26c8a0aa65ca1a14d61c8ca3e0a999a74876982475151272921825253528245414a989274e42e46c81313947f59cbf08133d4545c8358c2fc1525fa3a0fa8c85d58f27255c0fe33c4b1572fc464af20c4644644097e39855c5fa3a335350a11314652745c0e64a839a2e8f8608a61820464bd1cc4097226a474af45c4649c90149c6b0a529d33)))
(k 8 19 0x1daada622e40811ed3749c26ead9460c12cd1d11f11626e24ea28a319aad8b94640bf2ac9a81ecad8ab51426a5291d49d1f13f0475272ac91464948af07b11d2ad2114524e25249d4323e143172a288c880a8a8e88ca4eb584654509d4045cab6080a3a56d4523e4c4948f60a92e455c215592b61015acada8a8c85d454a3a2e5311350b92a4a511d17e939568b88085454524458c1f433d51464ab25253c07b504589392ad19152314a99229885f0a891d2d6488e60a8a324e451455a2e0770ab5651f54c9149c364a889c8214d11ca16e6c89d47d450e5272989250559b28e8398628ab1b23447b484a505ec4851d1eca5a6e11d52d292a657a0a59a660774dc5f91f2f69d89b))))))))
(br 128
(br 137
(br 106
(k 9 17 0x862422b9392bc5687f0c127c858c71272dc08f5ed330a14aca184d427d331ed5b116578ad40c2b4c70af2fc5b9062322724848b0bf1210ee2fc8b05b26a31d5b08b4345513921eb984e48b41422cad0bf26a29a9090d4c41a20aa8188b2bc4e8464af27c528b503b90553c9996e24222c689352fc7b07707731c568bf42c930bf08f4542c45f8c71352069d85793524e2351516c2bc2bcbf4844d4b51352742722fc4844f95e2d89116a2754b1630552d42fc7913a10320c20cd1142578f60b70ae24caf14a0ae428870932444e9160731621f4529314850b28c2645089d88b304528b515b08d13922c2bcac9829d87e22e4ecad94109d9628c845ab21a2305290a50c14ec45858a32c48aa13a2329c822c7312660854d3b4550515b13b0953045aa7a1625fa6209916c22ca293929422c688faa5823e3987511a11a1d4af07d26a46493119274c10d215e1dca10b5059344a50a51da24c991ec2948a95a1422643c89d09c9160ae3e86707d20c57ab60af20ccf0630830b62656b4cc26a608ab8e656c9f4acb3159132064ad242845b3225628445a06a28265452440912c45548913224c6d0b3344224488b711a314154a114a1a44ca1a18a286688444af16a0aa4985a96e2950d0888b54346d1e5390938c951442d2b1454a49d0af034aea22c8508b344588514b11b42842529e89ba1a2b29c8aa22eb98b9a3a3ca4217b4bc28a67a565042dc4bd3d2724c4a0aa61262dcd11390af262a0897aa6869214549b)
(br 99
(br 82
(k 9 16 0x2a88e90a90832485139484484d9044539132474b513127a5642e9b25a424e6c881a42428f2cc89a864a8a5bc26ab7a1e55c152658989361352d47907f4ad3916f10a27a50c795a443c1b2628794e48b15923a4d4c4a42c389e9412560d910aa0952324564215712654513328a9eb3228a21a414ac95512b4f4855a4365111454d42cd4d27418a25e878429452649385a8339a22a53906c8ea8e9360fe60ca989324e459330b515213631443ca926aa288f90e6584ccd90935150b58c14149ca90a924c958732cc51a661d626d0304cc672a4851272442a49d04299205f26c7589316654819ca913a4c83988b2454501d41f88726c62843a6a8190b1166c8658b78cb0a226c4f8f212b364d113512b2445b89a96a1e4548ce0c51b29a84f8f245a720f242c42d4d03c9b2ac8a6aa629a22c65a2e1160f2a694329e9a88e844ab21e4474859353641dc5f9922aa42ba8f230c4485c4c33241e461ad20f25a4ad0428ea9880b244ad2c489894d10a664c48aa1329c830cc948426467826d2f224b50890c35a44c93a09932c9889896621e4d95210e24c54c5c5112824d8b389b42c49c2dd0b0b72424d9460751325b85512b3144d9166ca5a0b311630d2703ca6a388958fe0612840fc6926c4ac968d2882a8a4b422c2b6618fe9c888af293822ca992d49d892641594e5271260b6979121962b24d83fa9a1969aa862b226619c9342ce5)
(br 100
(k 8 17 0x13506092b4d4a10459469391909342c1d49089526c2249f06190b1543044723218c4d93a13111d2628a83c91525420c8aa8a2e24bc4a9b214f5d44193a4d8a7a6a13e358a2a8223d1924e12e27d3512722c4dc59d4324e54c6314124e54ca692f25a4d9d6053d351544d8754b426d1528c50c22c22c9f13675a1625a0da8a88a8c113a4a822c60af6a281d52d59422a1d57b10e9a9865689884d9465f8758428eb24c0f26783493a12a968a1126132879361269a84a9465484c8484998aba163e92625a112359460c11ac1125189313296895a421321d51506b15722c9d30c28643424d4f4b44b485a560995c4a692928a978a286b4dc25e4ca1e2b621a85a4e23a9093610b26c56cc18d613e9984589b4a426c9906b18c26c4f8991cc1dc97898ace0e68a93326a484933acb7)
(br 136
(k 8 15 0x17508eaea4f49a94d29a42c8c96d20aac88ca7a2ea5353530424c5b89f14220a27c9d5a40c55349126a72a660a5982ac854d754d4b29411755541469a9b22ea0ea9896a13a3056949c58c4cc958eb1361d25a82d49b58d7506c9364d460a960d92744c84d922c0860ad28186293503684d8ea3949904d9423c849899244b309aa564f89a9590931734d491091185564869321226183aa625a830ca128c26c26c991161827596e9c80d2498c32cc214116618869364e96e1a25185988596e1554744356d364990991862522a9312d52d)
(br 46
(k 9 17 0x93284439822fc284b711228a548ad0d10f25683c96a252508895b4a685549a94d1b290844b022a8448fa1b228c3c9223a8b68519222da948948fa535650970b7215590751222a54114d13925a54d8912959425ab388b5041d450a2e1455048c9330974a50b0a2a9a13628ce52824545b44a5452d57d04cd630d922c8a8459674b449c915049789c8ad45d6b0969151a41644d89504292aa68a921aa284d9651f4b709e9b2085164364950d94343046d122a282286d4e44e445c670f25a8ba8c145426cc48c32324bc8589714672ab24c8458b309933c30c2cc8c89b1464c8619332b57d09513631440cad21c1d65a8ad27c5484d89f1662165685189b2a426cb689592142c628a921c61ad60912b433c9508728c4f8b51529a8428488d12d42d4950b51d42b2599320ea1dc9b09b27c458bf146122549260fa1d4534eb1570c1534c30c616a2a456a521a22249b095a5a0ee7593d22a4c96e8e84cd7527a0871264d8368ba9523c83c8a924426a568c522d391391526c8ba8aa16e2a48505513513210e54854a2e3388b054ad62dc245352b5450a795b19ca9a2a0772841dc858cb1d6438990658eb21c3a95a0ee32ca911916724c489660a11ccb70ad08b2848c8b730cc1091136232304c303f95a4c88c9260d64f8a339505)
(k 9 17 0xa294243879364a29150592d4314670b33942d4729861665f8598d9304364a30590851e43e9424c8690b527c0d241832c8e95a1223a8b521c1d44386925c15a658349d64f82847528c1a4a90518ad1d428c1d48312e6184e4488d91d256814c5699630ca107528c5490e1ca6a085152948508c523a2a4c117e0a14a41129490b3043145aa7223ab2860a9a2523154106c9661b25084f8a34e41969c96a13d285294d4750214b34a412a9a89b13927c4e8ea28c510b316a22c2d50b23216a2968591904326c304a1624b9855c9b2166c8184b51421fc8c88b30c1d4bf14610e3ac4d9524c84883b93a31432ca907727a13d1ac4f54b29e32d352842ce4bcb346426654a1621e4bc0ce878912a49b0509824f83a9461165fa0a4986285a8d914d2aa53cc11d42a5450b39d626c630a289f145274aa98209b274c5034a42508ad15212d474b54a43642d4949122a54108b2b21f45184592930c0ce498968abab6a083ca9a4a49b0c311626d1d1292ca5640be4e92d152a0849933474eb1271570be28a3b91d0fa96851a668593213a08b0e66c850a722569489c9d63aa6a0d61541263446b2d642c598a313922c7d0a10c11164c8e613d284254c110d2645698621a4e49b414b7)))))
(br 134
(br 97
(k 9 17 0x15f1fc1dcb724e25249c46ada2964e5394155b2be06323c3baa627294a4e2be878af87f50c474949435bc16a728a1a728b85ad4529a2deaa94307756d2f09c9435bcd48cf4dc9b07716616f1dc1dca8ad61271dd5b1ec59ccb2860a507b2d4908ee0ee728af13aa5857c7707749c26a3ba960ee3291614345c938a19451894e4a0ab65bc504a18b2a8a5352f08d2862a22d63fade0ce1fd4b4dc50c9493757c9b65c1326c815c9125a1323f9212942cc1ad5b0fe4e84848b1222524e84894a5083b95b0d615b2649b0630ea3f96a19e2424188aab615b5ec458d65785ed5b2722bc4b9210951fc8a81dd5b2525a96e95822cc912202a8eea888b2847284493a2a256c2248b0ad90622d2b11711717d4b2bc1dc6489726c1fc4589d21e484b704687b1dc6581d9ca28a0b2a893a0c29094a2224e4ac9350af9d27687294a12f5649b94528247499117072a72545110ea3b4a091d26cb55cc4e45a83b8528c22bc3f86d2644585649925a4449a93a1329484b4991a413a518518da484c909c9372964b49915e28c264890c91324a8518af23422c9d364272528528ba24c8882353709957d51244bf)
(br 95
(k 8 14 0x8b122548214a92bc518365112744e45a8ac882aea1c84e446a226c85493917425eb685d4b4505151513b420a76a8a4c81444c9d64ac28d0b08525a3a8e51960ea0b51d472a7248496882899272a88f612213a2d4991ca13a394a91961994a14a2de5784d473136294a332417d7b05f55c17ccb2725cc5f0c95149b4bc5b43aaa65445ac25e4d9355ed4f14f42c4e49a82aa5a4a54b14b0c50e6ab89c9224584a9350b52445283a9511e4444c94c49305149d16a1164c89508b2a4eb12613a16618c9311629e859360a8932a293909d2a49092d294b7)
(k 9 19 0x4d49588883b8a292626c8e9320ea9a84c9da5a89792b2341dc9f09312725e13a959312cc1dd730ca26ca514b1056142352b0995cc4d9520792b24745292927c2245149c92d22a4c8a291a14a24c26c7523a5a96e13656c4b4930751361368896a578858a516a2bca904b8ea6584e8910ba2524684d88d0f2272489262a42a4a516e2b24146c8792dc2e9051593948a8d614b3949c90544424482836a8a4545713a2222dc7513925a4a493105294992ccd10e51b228c4a88d07d0859463982bca31ecb500ea4da223b49a95e24ca11430fa658658a32942bc4849b1965484aca90770f65083a83b88512f26e3d9421da5484c92f2864983b91a1b24a9362d432c958a111d26c4c94a1b22a44291126a2345a89c94a68966678938518d91292824d44d47d2744d4274752bc5b4994b429a4d95502aa525d4af48429a2649d51426a5b83b8a315e97a2a08b1969a843ccf26c5795214d31a5148b8992a44e85509d0aa9694a6485b827c529111925782996e4583acaf16e5cc8303646513525aa79431034bc8b95e29e1221a45327c254b724c27c0d67596e2bd2b09909f29424c48822c47a8a5295265825c5711a11aad86c96e2b64f8cf2cc27419e5283c8cf3241746493e20a4a44b9da10f4c44f9265484f91123a1263a8ed2d42342843493e24c3b4a914d324af05a88b1ca4b4990994e424c7909314a5489709303a926889b25985a89713a1e46484c89d22c264d90850f213a22c692ccb726cc5)))
(br 148
(br 114
(k 8 14 0x5985490e568b30cb27c4787b1060cb2b4588b322c1f4a30c11622b4690650f603f93eab87b314658d117e4d8ba1520ae578a30ad1822a46288317e438a295926c3904b9620b52643930c43c1aca690f1ec1ed330cb0858be2782d57d1ec1122782795a4643dace1824c44c8ea11932c4da1e479662345889d15228c658c509d30c5f8ae0a7ae25345f14f1315350f15f29e4e4a2afa2fa43d5b0bf18a4585346926a16a30c58a8a16a3e93159c650608ad32c5988c8a91552345a95e2624d858822c5553cc515f15f1fc5f54318a28a8c9862621626288b2fd5724c22c5a8a31593441f45a84c8ac91a1265a95e25c4c49f3042fc2b2629272aa4c49690b55c5344d8a32624b4650b34ac30c4f8b34ccb114d27511)
(k 9 16 0xcb17e2ca9c85b857a9aa695e5148d08516e448629426485f8c916e0a6a69629086193a1422bc618bf0932dc284658af15b30c85a5660850824cb10e93252105b8af0ca2fd2130496a6a17e2ae57862a72044942658bf0a14e424caf304304ad0c32751703c8c104998a10e568cb1191f52d4d4475691710a115a1924e8608cb2c424cb54d429e59d7f2d249d99136a28968c1136a9832cc10c15151709690a0a12bc5898a26a3c8a78329d628a9584399624c4498219e304b54849f0a31053ac4844e5052bc4e4305210974647d0c12424145faa626c4158909b45c28c6589b2b426d3109f0fe20c15c859161313249b4aca908528a18a21e58caba8a4e8a2a7228a5a861939061a5a5f85f86d3042fc33c736145152b15a02f9266296f0992fcad8cf26d530ed0469da26d5316233c3d8932a409d5152b0998b54acc11454e45692d59c28a629430c1464444aca4e1452d4314c14e44e4a945c25646456a8a17e284548ad1e45fc9c8733044e4b50b11522b52d4d41364aca119e3141e4b109a92e2d4498a11334ac1ac9f3042d4a91892ae5fa425982c63e89311aa286515e0b7152a28ad1322243a982049a8a608da08b264514c10c92b4414a915e4280e4548995143a9654e45143a96a1594d4564548c9162a286096a9083582a87d214474b696a16e24c4f8499822a45aa8a0fa9a83293513656a5a0c94d45a95905483e9662d45f89b24c2a4c90359264c8ad5144d511274d1))
(br 78
(br 162
(k 9 18 0x24c24d7f4d44d4b709323245c688e55a41a44d54d01f53507d454693055913512425ca91d213514d12eb889da82214a909383447110ece94d1655901cd41214d91d252853460ab25a42dcd90ac8871b29a94a26a5891a25e25eac88ca2e21652865a9a07714a658549b21666285297e30d4113e11630c4ec2c895a82598a92dc9914111627c22d0b2765687718a49c4682b46b0a69d63b96e20c4acc309515a5fa6a16e1064f8932a424c5481cd2b29e4589593ea9826cc30c34cd170ad9161cc1164193e15a3587b09f0d62b49308d30c2a49b40c2fc4186b1360d6568359266885685053345c344a09520c129a3b97506910e2343eafe49d3510b266959966482c45f8e516e132164c32941522c4cb0a92fc6182ccc111632c394c346416e609b29a80714cc4689b30ce518247c5f89eaa6182464618599b22fd3524d050c9135186a989a8da26a4582fc56a6a54813eac8b33045f86098613e1f422ca13244c8659d2958968568bf4d46188d40c5c44ad5945ced)
(k 9 17 0x535512221fca523209f445590a3324768a59572a2aaa062d6544c14448c9863b4648b71ec2d60d69e96695872946282344eb4cc0d628c4587b13e2063f91f544b1a6a2d639411627d35564a097b1354ad2716b0ab8895c52f0d14ec544ed0a30a55c4b3a9a06b444458c31363b52b12b16b1ac8f87b4d52d0caa822a29a84d4a092a5b859a0a8a89a89b92b25e2da9e893a6ad58a88748771524d8d10874d52d2b25e4b49510ad4d43ad2d24c9593b4544b44b4eb21e52c5712b1991d25289b15ab489a96930c20c439b29689694d43c8b83f8772f616687a5e0b31511dc41a6a50d2756c504116a085996928675868a9a16676a5a25a9b826cbf1861d6534b30599d6ada5e25a9db0605ba8212721d352224591547c05f8c928cd116e2a43449f0874d52d1551164b42dd350d128d2742d5314d1921a2a0861a0a0aca0614a728264a53445b8c94f52f12f032c9911a9e86c94a3253345c504b49750b714a26ea0a9a3952b0aaa8227a8ba4e2ea2a24dc4ad3d13d4bc5455540c0ee4a95e72a561caa7917534689410d916a9e9054cc54527444314ba90508292672a32222544304c92ea1a43146190f30218aa58b68c314f2ea3489118123452a6612a939b20c0a665d4d91ca8ca6a27612a2069d8d13244f43248c9554bcb10e541453ca9951192305350d12a62dc9aa828aafa27a25a64839442ad28288b88b9923954d1335643451922a26629414a565335d41866ca5a2ea4b5190d95441666c8e52a2878658c12b2345150a690f1eccc8a6aa230427d151152b4c94d426a9989aa5a7680a6a6a5b4d110b54c4d51928c4d8c34b44b55122e39417153d3529a232534e50e55649e86194d45d334456f))
(br 155
(br 50
(k 7 14 0xd128c5f8b5828d05394c30911364f8618f61a21868183649513e4d8a929433c9b26ce530c4784d97e16a3047b0629622945a93e18654ca31a288861861a0627ced08d0cf162103244c317e0d6469469a8264af09915e4d460d1130c30ca30c527c40c6194a4582fc3d93b1365192b0998fe22c5ed3530cb70d10993042341eca51da5f818c8b1525b8548d11354856b0b754ceb)
(k 9 16 0xb30b34647b14b1ac2cc6148c98a1365f88898230d3904551f2cc4549699e16688aa61860ba136174c356427c164c31193051115922230c8d0c32662fca540c2d66186188b294294cf0c51192cc464c313688845845a3214a4da2e7282fc5149d962aca421663060f69987f40c45ca9061a7a4c4ac854a8a909da0a315227c8ba4264860c6b090916888c922e40c9595e29427cb526c4c4819352564ecbf04f8d126c608cf0d12fc7b1212dc2544d52107f40c689d61212066483189b11f1ecd113e27626c3596e0b13445a93533ca306307916e2424593b60c26c9f08d13e13e6289b16e0b759d2b1ac23cbf0a884e4c50992dc46ad618d2b0bf2d63d88895914a2dcd114d2d623a3190528275a6632e1d64ecbf0f61322942647b3451f11712d54c4f535099464132a2848a326899e598e6082a7a608d90762fc1dc17e39a7622c5b0a51521164689d9226882d82d97e32423e4589d9666894612a2644886793528c448599ca45c6b18b1662fc2f659a7628d0304d43441dca5544bf28c6789a9212dc2446089c8732fc3053d16e132314a50a51322a4d12cc7b11709511245c81ae639415f2a2282bd91624e2f69a8f62dc7765c1ec40d3b14c2a6a88475212dc9384a8c92b29aa7a0b61fc4889a8529ca3d97e61818a2dc1b2b59162343bb2e122998678d6598bf07f1350fe1665b9162bcc34ac2bc9a92109a831a065197e2f65b8458891352dc478bf1465485f8a30a347c3e9433441ad2b04c97e2c44d4c105494a4d4d112b2dc2a24891a599533ac57))
(br 162
(k 9 18 0x13e09927cb50b519626ccf1920c51224587709aa422428b99634427cb519e5884584f92b2840d64f9263441264f92e6085889b11a324262589260d2324a52fc2349f10a458a51422fc5348593613c27c5913218c4ec9a8ee08b09918ab394f42c3f9330ee9582644d88b24c529a25b8348508b712233c5d0971225882a9050d2468488629b23a4678b508b1544294a22e54c679322661224d8bf27a5a4ed069039264628630f608d1ac9f09906b3045096e12e4f4ed14a0d60d660a0a0d12dc25c4a87b174508910d24149a86894a6c84b92113d256609620853448c89b135244cf564b313b052a762fc8b16a16a3049f08b17e76824e8289b09b05949d4127aa982c5210b14b43b4c14ecb313124e4b45349da4210a4ed410b33b4a9022d874f40c319293b0e4849b09b116568678b88ed4f42b5851271392a49b08b0ee90aea061a6649c90aea1922c48b4645d4648ed14a24c9d97e2323244cc1668ca7a1dc9315a3b424cbf30426c2fd33262b1a2e12d232a085496a31455cbf0458a94c4ba845a424cd170bf11624261a768188c82ea9a0ad30c5f8910932a505093139126619621362c45a8ad09b33c5f90b294e523c20a728e91523642345498219e628bf0a09320432657d2d424472898952504b105889709511a569861822349f15220c152568b503049f21cb132c3645497e15a30c4f9169a84f88b1d213522e414cb1a225a678bf2a430c4d48b13e13e22ccb24422c1fc62a061324a8b52422a4688ad364a50749861864c8819b2344294bf18a141216394991a2474b505f0c343cb10909962c4a9022ca9314488d10a52d443cb127c9319917126a40c909d222ced08c9821b22644a82648b3052b13e162305210bf2a422cd12dc65)
(k 9 15 0x4d4cf25a2cc508d912d08a932214469661624f89134426a23419e4c936598c92944c426c3650b3449a86891527c1168f9665b88f8b31363ac95868a165a827c42c9b48413e13696a169584da062864c4959850ae47cb33145bc58859859aa27588316e096a5eb79361d626c7f0b70ae518629262de24c8b08b47cbf02fc8f9622848b09f3ac2544c87588b2344f9660eb1165996e4ac09f14245a42859821861da27aac9052aa0c54e54d4cc4d8ac93946426d311855344ed4f17e4f49694a0af4ec9e91715953496962162095534a51742ae9e9550cb4cc61462a764b45d50b22a648a89331332b2b691725c9993b4f4182a695127a2a94304da9a6182a8c30554ed2d13d4c4ed48453458854a0a18645c678bf15726ca50a542ce511913626630a9c845a9e26c8c9313951109b2420ee25a49c9b2cc26d0b12d2a29d82a44d97522a9099219219214a59a4e4b4ad10b2d4b886d1412a44e5172423944588292d2422a20ea458734c49f26c4b49392153cc512721615a599432764c41dd3d30415226c859514b49c927093152152528c94c449c9ca2e20a4449e92d3942e23b50b0874b4ac9392769097e272206988728ad4b44b53d14d48449c9691712d5c44e49893d13945c4c51139450c3b53d4849b071143484458c54ecc354c8f))))))))
(br 117
(br 129
(k 9 20 0x4643055125e216a4849a9a216af824d112324845390b53c29c9792152c53c5f8a7a7e2a21a2464b311d14e608ac8ed1515ac42ca525e454bf59d3313530c8a8af4ac3b8ab11d0ab464a71361566888c92f2221825592108d2328a82c4468a5274aa9a25984549d256304b511126a256419151432324d992133464908c323c4bc959193157d10b0a186294e27a4da1e2165fa5a4d44b49a8a74cc2ce88a5e0a762c3149b09b3165f9730c51a213e60a869084d4a71332fcad8ad9368aaa609d119264b30c30c3274265152c4234a10c30c3474d91212a430cb50b113b29c5484b4a7264132539261264d85453b23c4e81dd2b13a23cc33141dc15a3593e20c4d9921832765442d533474a793926a4c42c464a5a0994649aa562769088e8588e623a5589d4bc13a9aa2a276474909312b68597ea28254c92b21454ecbe96215f6049e95917555ca2a6a28a28a2fc314c13b428eaa88d1824ec58ab225e5149d99207f2fc598a71169aa42162282a38468b14d430c1fc4d4989465f84d95e64a2a9b826461a5a47429c5484a8bf152598af4ac4d46192b2d447454a4223a2d452c9f88d2fc1112fd2b4e49b854a426882a223aa29324e45d53506c986a6a5645496828a4262a1a11561c4744c895a224d422426c5f9924d44c8c545421545032545215190b4a3a54aea21a12b26a648751328a89a9114649d07512b15f2649b8a593d51c97b520ea42ca19120934645290b18ab3a5a097936889351520f226a96a1a1328c82d52d09126a889196653902fc7910a528a11662ac27c4393514a54a420a92863151d0a18934754d0488934753511d1d45d4254548bf474908a1324314990b344450d0b304c7)
(br 133
(k 9 23 0x34463851c16c55aa60d11cd3362ca709faa6298304a718e28a998d60d6126ad8ee0c129c266b392124ec19062662a66893b2b60a66391e0479213443b9461922dd3f2925048893d21e4d93b26a27e98826c6349c2425d8be28a29a5d52124e29829a4149b48426d271dd530a31822ac60cbb18a418a68284c148429a609752a53304ccc14649082ea5acc1484a28b4a52a98a993521a4c4948a2a666294ea78c58bf936156988c5ace25209b4844fd295fc26c9f87753c530b71921922c486afe59cad89f95b29e545111114a45d431a4e458a4893a6a24e54cb3a1a4ec4349393125254d4b0a914a2a6baa425184fc869290d14b58328e418a78b509d08f26255854a8a54c2acc75d462c3446b64cb5a665f85f84b52912d1165589d09d1dca317551425a4a426420cab14ac197e2ec62a1a306398c70a292964c9347c1065390d0264a751429ca914f4345ba7e0a92ec5a8c118c4a4869a21921453048f13a2423445a8c14a41824e92929c0ca23cc11192744d52920c3450d27c152a285390d4b413617662a9e30426c4f94e18268a42a989085152915f1529082dc9ea524753f26c26c9fa3211e4f435a5a0d62951f31d43)
(br 135
(k 9 15 0x1520c611a418b12a612a619821864c8589a261c6591f29e4bd210b350c2644ecb11922a2a6a5611a9a81dc8a96616696829cc50d92cc314b71863252109096706307721ca692a1b25997695aa61452d44d4b1222688e627641418259aa616f18628aa1a7629ea982ccc118654d054844e48f9211534b4d123c4bc8c8b49350994544d53b3444449aa4e22a444a684ed730b330c4bcc513d50d5126a95850c978aca76286a5a6a1434bc30ca1858ae69a85a4b12b656497a76958588a5192688a4a0aa289e91927623e6648c8b5a2a9aade14d4b44b5110b345450c2cd154d40c6162599761fcada560471a22dc2f9660771665d95b4ad2f54c9d1490548519a20b13446094ea784b966a98a49962928f896859ab654ca7828c60a9e53859861a728fa76166242548599a24d4a9a9614e18222c4e9662ae54c7315b20c13aaf94b2ae54cc34ad29022d2b13527447c2552b12b2cd5112925644986054a4e8289929a4ac53454a6a296949962565b85a5052625349589389aa56a59290a11529098a26a968295353450d)
(br 143
(br 99
(k 8 17 0x64c4653f28a3b89556c5049aae648464c5311e1ac2649a94d0ab10e9c8558a68549272ac4cae6132508939352b56b20c95862a961820a92954d052ab652cab2220d2948388c51d42546292b25e2b65651909318a5b43891152c2b527264b30b5ae614f14a2856b3148c8e628a46412a8c89aa724555b0ada6ab9921090ae6b585655b2569385090d242a59861524bc28ab3a3a2b28c89c89ca32a092712744424ca68ad18629a5289708317e484ab1391923aa6a998484a51420c9166c98754bc49c9ca8e5ad43)
(k 9 17 0x1351374eca394525205c56730cc9861a76a2a5624c324619151211cc9a9435c44d53b13253426a53a7e9b92b0458930c1534b10a7474364a51350a74745290e12b1864e9920e6564995145348f0a516217e1862225f8b53642fcb14d4ab2544a44a53913551428d4b0a350c1dc3c83b9829989b8609561829481dc93286a2a422524cd2b05f90604f2fc999562e643937099a8a499292869f9520d629c26a5f84689daa2524a6956398970991dc2645885298a4644748d0a5274264469da24c13a2893b11a9a86c88d09da6a6089aa3217e4bca695255a8a08d14926458ad65345252f16b50408b2ad7b0ab11a398b59862d53506717e0e6558a73b426a3b8ad29537119076a922922fd5914a9d858a824448f1451492fc51452d594ac2fd3512b485292cc5045453b0e64fc4553514b11d26a5995614d4ed731351352aa5349d4cc2744d4b350c5342e652d1d11924c8a899a5a25e4b4a32ad8b0aca9a126a08ac9412c425449943474234999434d4a38388990b32a42ccd9272528568bf3254509694625a45873149132598aca3a15222c934a4276538bf2a21515ec2fc8b12923c3b94623a998538b150c22c3a93b14a4bca68ac89914aa09291592929a9660b59465f9929b9a21212cc498a31521662a45283c8a3264d10932ec29c20c49b062ec53573093132254b33142ecab17307508b27e5583a96627e4e49689f9664cad61662ac4e48894a0ab2cc9952cbf17306d15b24e3b93528c908b98a6a6a4a9430510ea4a45a89094a2652b14125651c5d4a888d52cbf30d0d))
(br 149
(br 134
(k 7 15 0x4c8c52cc5cc20c9f145594b49c932598aca862b2ba86629a27c5285ba862589494b0c55d5530599a232c631e42eca983ca86b382cc330a754c4f84c8c72dc318bb25426a4748888e93228aa692a618468a68d118a8e88e9861395345494a10a94a420a520c4444c89ca824d4949661472dc468a71762955315f04c95e2d448a8e1323f8a530cbf)
(k 9 17 0x5249d04e92f262be94509d54c4bc5257525a639920954bc325535942be6482ccc7265590c915951454c514b12742cd374ec1cc9c8399665642c545073324272a9afa13a24455d494dc10e274c931d35029a5da5e51d5305284f9922da76860afa5347328e9d82feb889bae659d3b0bb4bc17697a8629a4ecc314d54ca3a8a15f51c51ced04a99254c61a9a09b3247514d14756430c59a5e5298e2da08b1662a4c55343049fa8a94a420772cc4585254319416751429d5727ecd92f1451375cd3b0b314e2642944c92aaf8ba95f0b355d3316725ea18e615210a608aca8a266b4a5225e08b2945a8ad15e9b82541cd974dcb308b28a3284ca52618528a095928a2b24f5570b352c27c5ba9a998325350b30ee5b859a4e6182ea9092d30ca2a860831969988b17e26c61a8e63a3a22a4d4938d3830cc92b650c564a74ec2a44a921162a684ec952b22fd1d14d32a9aa8a2f61212765b85898a2144a899182359662ec731920fe0d645877166618ab88eabe99a6e159515291330963244c99b09103595a6089708a90e4e986132132619660954cc9094327cc74641595f4938d927459c7309893e25227a6155f24e4fcad9661924a8608b559d331332be49d7308a92911616693967274a39860b52ea12a5454d25a27a8a93ac583e8949362be302a893504f93ab684eab249cb32622841668a89f25a0992dc2dd391365384f89c9a23f827ca71592545f8b38b6abe5989aa9e998e6a985b8a10a11d45a83a8950fe10c3993e1425289906096e16e99929153264b315321c27c599061221664c88314d284c331d11))
(k 9 15 0x4143188f023d1153cd10255312aa638a78d145431c458a920aad97e4dcc289b6644a92d26255428a4bc9d91156d150b5a0a9b96650c192a2a6eac956a295931c31cc947413b2b4c94541929d9412c42666395351c18e8e9da11531c345532b622a59a2211d31c514b31524452952420c2cd830b59662b24ec648ed252ada3223a4dc2cd2918ea19530bf0989534b4415750c7474aa96617e31c4a55b20d114fc4cc4e88a97e22a638639965141564557d04fa2aa98aca8a13e94ab617e414948ab53c54c598ba8ee17eaba6e9a827c5b84d88f54c51c831862cd4504fafe2da26c65c9f1a2a182844193e176588b714620a514a953c53c8b4a454c54c4589991ea789b2fe2fe599560b714a428c91590b329e2a9435d4548ba894a7a1428291d26a3c8a98c91861424f8b70c32cc559821062cca991663856423d77414558aa88287b564474b35ac50d290c316647494abe09cb32ba95522aa9828d6b16622d350599769da6e9088298328e4a42cc5dab21665586894728c1dc59986132146619962fe1a32fcc3105306b9855aea30628a1a288ab63068e888a521229a9660ea14696aaea5831d4f16a2dc5d8c984fc8318eb997e4dc28ccb018a3ba0a4d55b14523ac183b9765981dd371961962cd730458fe5f986b5828eb98630a51563f8bb2fc2645b87f0c522c5f0bf1dc2ec3ba6e137222294bf18a30c8f1832cc3141dcc31a2adaa616e5943a8a393213628c4f91d654a98519214a416e4d87f11e27c26ccb186224a7a0a3064a4d150d0d))))))
(br 129
(br 97
(k 9 19 0x5155709b11915545d5b26a11723c22eba93d25e4d8fe13d26d4718b22e1368c8a89192ae4d52114d2be1ca8c88ca425448f56456c4f42c4a695913a8c91e4bc9690d08f4549082d51719229499282534979511922e8a8a1a4b48a84f4ad4641fc459624da8a32e1368b94d2a22b4485354c456c464588ed11a2949091e9da6e26e4841cc9718e0b524252a1a16a438454989451da46431d211fc5f463937444a0862a3a0b513a3f8908e92950d10d09d21aac88689d23498846a8a1fd4726c22aac88b08b045a1e47422d192b4274ad9362844d4b55145147308b09b5649da6e09b2d41a44395a638ac9372bc0ea5a88d0fe22d0d0c103944a91aa3aa208d51c9b11d57c9a84a87f46459c51d5111d57c9a8afa6e998544950fa1323f88d33cab1ad2b05645151d59c8785151909e9568e94b57d331671550ab4f54b28a2ceaba2e13a27a558338731452744d8775cc4d4c74bc4642329e9569d88c91711915f25a9d89ea2ea284653331d5b0358cf4bd0d06b0b391a1228c92f2ac1c48c89931c2be9a8ee25e26a6389d1331cd450970e626a2346b06b4bd0d086835a3aaf90f2ae51457ccf0af91921a679564584e95b2824bc9b4ac0a510d63119514544ed14516a4e48688caa2ac88b91903bb2e888565114ac7698a0d629aad8c1a8221a768ad8ad8d68893615956c8b8ab4d4544528c1ab23b49aa769b96608aa5e4d4ab2322a615699862a624d5171334ac4548891727427aac8aca324b456caca6a222bb888a6226a2824d48aac62229c89a89b4c5171394853709a9194dc909334ec2b452a3a1754744ccada7626aab89a899a3a958aba2a22a1569aa6e1564ad2f0a097526a4e8ba91612623424c9914a47464935276b185893923272a2e16a22c49a42a282ac2ad5f06b31417c3a9360d6b3a5e26e9a89baa62be2964448e8fe4d416a3fa825152b434bf)
(br 142
(k 9 18 0x4c8e61324882547327c1cc1ac24c912b424c9b14a5f82ccb50993145699e09b2fc679520e6264d104a94e6486084d4c122a4845484396a9594f059c87304a70a9122a285652b0a52cc166528875140c129d6753cd10b326c0ed59ca915a2645989b0b3294bf07517510a45453a560b3a5e12a51425ad6294889221b23045481fd6b2b22390e5f8528c10d10912648d09146424c459525984fc3046b4ac548b32d41ac1acb30752d49b62cab01d41b23aa62a18a78471430892d4754bc9689092d12465cb326c24c77024c9b50c559060d617d4f4a78a7a5a4d8775fc9693658ca78770558fa4187312209926c1f43046b2ad7d09b0ee1ac870ab29442c5588709b1acb48358e620c7517d2be18a3a8b1a5e26cb34ac266a783f83aabe55ca7a562964397e0a79222953325e50c2cc304ab14a9589792b21d6731c29e98860c55a9e59c244bf14f26d3f09a9b22a45a94550c2a464a4229e485470af2e62ce2bc4d9562960b51243a857a424d8579561560eaa597e5154f0af14e28c35a8607526c688bf2cd2f02fcd9264264b309913e29cc5192192578428a28bf2443c94a17e22c3184699e11a2bcc913e156528992a42ac4c8750751365996a95a1a0c92bc6285683a8792d4578c91213149b03e9566084d8ad1dc1261f48516a2b41f49914a1264d96622a1566089982a9265784d94618a5286085792a29521173166a288589e9364ac9d96a166244ad2fcd5)
(br 162
(k 8 16 0x3b422e4844a962a698a504638a687307345c869922ac2a45f94325e1521444c8cf0a393626467a161362cc732762162c48b10b1660a94349d97e55a5621611622cc536422d3521617e42aea1d229a214d905d32429c615443a4b51372a426251ca92f296a4212b162265a9099152cc8548855a426c539924e4748598599364ad2f0539922ccac9992723a52143c23c25e4849b1972cc6884d89f9669ea865fc2ea58cb31ca27455ace2760e620c55ace56cbf04e8ab13e3f85597e4cc4ccb30c560c60d5b27618a45a6e8b94a46443c678bf12b17e8589c897a6217e1a226a5f96620ca1a2e2565049d93312b4c4a1a1652814a6285297e95a1a26a8a85893646491)
(k 9 15 0x1cd2b2164b42ad1714f0ab4aca1a42286a98b1862a424b5370a38648734644646b1191ec2b290890a5a5348b4dc17e9095626e56d1713526e08d1514d5372b65189a9592cd1514308d2864d459d1913956c56d372cc958ad851a324ccbf3544dc9ba8e9084ed195344e5410bf14e13b29d374d44d48c94329a1aa9da6626e9788c93b31696896890a9a4d52b09b1560d526c26d2b4bc2ad3501d95b28d3b45428e4d51918b0ab4653319f0ab62ca3a5a12629c9b8688f61a2558165892fd2f031a6e2ac4185589b1166aa56888a38c52225349a81d4c51a214e648ab4bc29ccf06304b26c55a5626a0aa5cd2f2565fa1aa795e17e2a62a68a88aa6e5888a917504868a693514d4345582fc9315663860a16156314cf4444348b9da14e126598ad16a08507b254c90b524c22a648ea16a8898e21a2e2649172fc29a12cc509c98a45c8aaa622e5f96217e5593618207512c9d87b21a6284d4c12ac0ea3b4a11522c4cf04d48b4dc4d9925781e4730ab085aa68b855a422429b97e2165a85f854956868d917108f45c25aa9a9a29a8689ba766283148312b1565382a50d2cc3287310d23c15aa186294ea999e18a2b452d4d2720f254921057242428b5266062a222164a9b227a27a6ca2e2d49c83c92b0bf42d215d413654855a163142cc794b4c729531))))
(br 133
(br 142
(k 9 17 0xb19434d447c51cd12ac2542554509550d2b135156b785a9494a451c47d6316732c95895865acea198e167176c58a8a9e15221d1f11f0d129c7314f26c3164a4cb06b04b10ec597e17e4d9260549762dc8312e27c6384f47305a9a26a85da521768694e1d20ea2dcb50c916aa88a892221a6c8a925a4d859d7519327aa295121a65a8615612a4883e98e0490cb2aca90c94a44ac4a9aa15263ad20a0979264c4824d672a4ac8b75d4b504a89317e17e4d98e10e94a5a2861365f85f92617e31c770ab17e419b210d0e65385b8a54ac1165b8a720c4a8e920c9e8b3a8629c829760b720cab04a88e1dc31e4594e16ec5854a9e4d820ca932c2dc26c43843ace2dd7505b9065297ea2ac69f8a78a790d5145583b85450d23e4182a49b1565f8869961524b5290bf97e63ac616a2962fd2d2a217e28e65a1a2523654f086aa22a46c92d4d4a349c28e418ab0bb14e3041164d8d528d4f13f29e28e2a4a327665810e9f94732ca589b29e4985282ad4725214762cb5a4e4eca30d221c4197e4ac2544a4890948d54fc2ec4f906a78949a231c14a689464ac2245a8a50d231621c958fa0a331c731452a2a799603a8bf96e638a94fc0e2948948ea5f479055d2b1e41d53f0c51522d49f1572ea4fcb743435e53c53a7ea28c9827d292dd2d1451a2a884a8c516a6a936a1a4217629c2acbf0b395245c5597d32c1cd430d13544ac07759ca91126598e1564ac2ea3ba2e0ee1563395215645c730a0ace688b198b0774aca18b399663853cbf1a2156958a73549114517d0955152b0cb50c3045592b29c20c658659520a9484a74a429c959aa1562426589587759cc71f533)
(br 82
(k 9 17 0xa89351cc256458af943545211ca4fc2563985f94696865a6612e2ec1f44392d26c4847f0e904d92e15325d214ac8b93514332c484ba94347c9684ad2d28626cd91cc4849aa9a2ac27c9d122394548909b295890a2e1b20eeac97513f3a458cbf2428f88f94f22e5044fd2d60c4b4908e5152a19061431474b50d29e43c4853512145c4853d0bf09526432ca9077564648e92868f9262c62ac4accb27a29c2ce5597e50c4f42ed2b0aa9594f4cb1672565fa2e53d3351432c58ca6a5614d0cb45c478c72a5750c95448884ac8b9222d429a639b211e1261e4c72a50f1591522d46c812a99aea41432d17286a28514bf286638a8945145254734fc5150d13f0c72a4cc85693d54c12a399450d92ad2b06497e86a5a136136c982fd9362c4fc324a723e0a962cbf54c958256a686490a2d6749890c93555320c12b12d5356712b5fc20c5a52b53c20c95a3ea98a31963982d4bf1594ac4ad4d0d553d330254a792b54c538e60f2868cb0b523c6a83888f09b1cc5193d1966383c89ea5a54a8690a6213556c1dc439960994349b05194532d3312126656c56d1f54c2ad2b02a4651164cd4512122217e98854b1255c28d4743428c51cbf1b24e85d4bf15a364ab20d27)
(k 9 19 0x2824d476a8a958998b5a8a2669597e43431c398419752ac6aa3e27e304b48d94444454b12b5444d48288f18e4446aa1e21a17e27aa3a5650c54c45d43054992414214d55a42a5291751aa5a91113d22222258a5a21a324d94fc4ad51086a5a4a4a9a960c745c2c44f4c74ac94a1e15f05497e27c39afea98cb0bf28ca5835555153534a297553c0f25888f0e93b413e3983ca1a6487698e12a6aa869093698841822d2918e514558ac935222a997e0bb2d6a98c71160c72ad6347c2a41dc1dc63aa62a445a3e20ca317d031ac69484c8a331ca29961aa0a608d20cbb54c58cab4ac4aced2b24ac32d7d1aa4a57f0ed2d210e2fcc716aba85d89896a2c51109d2ea27e5a8e553c17686886a564a4559061562fd5b0195452522745590614f20c5150d2fd83065a921d2958659ca17e26295a1ac98909111210b115a4594914527413272a8220a504a916aba8a2ad60a91622d82d9d20c739575063aea44593015a4792d18eba8bf14c74916ad8ac8ac89d0bf19458cab20c588be9872d257d21086aea318869d295aa61a212d525531490cb4b4c71490a94c4a3a1a1969089089895225286890916a79464d9331410ed2ac8885faa22821368888f11132c630958c698847c55aa62fc65a6a26a434564444bf2ac8305d8bf06317e4d81a4532ac2ac76906a9a8a17618b5d4ab1352fc4d488a9e9985f8544bf1968689f11f31c5049a9a22a4a324527)))
(br 139
(br 101
(k 9 16 0x26c1552946095b15b24490a4e5983452756417c13517db3136499275142e69c8ab92f23e2b69a89ea72a2859d454848e8274434b55d47292128a939861ca15a4654508ca8a2b4b313d18628a9a868a420e66394a18e438529592440c94846193f51494936176514a90c62ec9b15528a5984890611e2cc4f8869452424194a1763442ecc72b64387287293a434c349c2d43389489f18e608c99214fd1d50c2d4136479291869e84989b31c4f4ad4c4454525350c75545f48f0c72aa59d1d063a3a1264489385f5cc7d02b2a19221daada4e1274bc9e89617d450a297e9884749111a1828c8e605f0ca20a4e8989352ad7718e0bf28ab686389d50c5348d18ac58ba83c89f31c2e6b48e927452cad956938515431cc1ca50d4518a24231c5d54549d590e90aa4fd1d29426a2b4515192744f56f08f159274e50e516d2752909d26a23256c6708d3942faada4e5582f84495625c5f8650e6222478da0c15147730d330a926209f1162cc638ab294514638749064345592214520c638bb50d27048a3a2fa4e42c54529473093a864382fd5b1270baa8a6791d0bb4c54326c4e45589490d39456c999822fa8a821c9a9ca4549d15710ea2986958618b791915249c122598c361c30cb79ca14a9f9562de1da48830ca19ca5293a058966274479432443988704587361c4e93f266528394910e52744d4648e522c4d446559304c35153b)
(br 97
(k 9 16 0x5f48a9450e515b54cbf0aca424d45face1562fd7308d13518a1dc4d4bf5145cd6f11532452a3e28a2428c89aa2a9b8a289385a9361191ac8f08f48426d372542ed390a115a2945145d5212721392d46713a4d8324ac9362948f31c28a4d92127203ca7249c23d2126c2945149326a9ea964642728c847a7a9d9661212b6264831390a51d416aac8a526e0f29cafa26287858a424d8ac84982eab24d85894a4789e8ad058ab22b65282f9264d8a2a3ea593b39543031c72a8626e3584eace5d8949450ee1421d4cb98ead94b2762ac08915e24e568a196a358ba86b5555b0a284b50caca962ac9d91e041b2e3b9431352b431c8909d8ee31c31cab4642ec8c94b27672a3e2b623c4488c95924449835a961dc2443b8f60ab514465372545153b2fc23c568498730ee358bf0b613d56c939731292fc7b09d11e12e23d3d11a2fcab0a289d56c5144a98226a9c9214642325cc7311923c4e8939452953b2cd3315918a5a4a188d09b2949a858a520ba8c86091d13d2b254ca4aea252365350ccab24f4e508317e2862886b5143944a54318a286a2935535331330fe21c5144cd350fe5588b15b26d4b0ab17526a6390d2a604c8c95f42448b5d5450b30834d420d450ee608ac8a51324448c9ca13d5d42554522212a52852a1ab4a4e0a531c86841a8a13a4d84d96a28a2ecc105899e26a4184d94a728458e52522625a872a8a35a1e52d3505d51462ab25156514b5f42654104cab29482ad590c54dcb1072962b485891a0e5264434912d24f4ac96d444594b48d1a6a0e55a4508e916a8693b2942d4b291121a9885d4ac9454d45251114518a868a508d13614a569350b1314e55353912715616a4d93212c31c991569389b1746289d5643a8608a115a2bcc9039aa651426d372c426c9e9371592fa93a220b312a558aca8a4dc4e8c91394348d086ab21754dd491635142741acc755d354552b)
(k 9 17 0x1452922629c88e93d15b14958c5fa4e17ea2893850927564a2a724182bc4194b33c6312719ea9850854a621d26085f95e1221ac5f8af4742625485f9a22542fcc72953305515a364ad84d8a49aa14a19e3549b1529c856c9b0ed245450d50a521a354cf43d3109b2c61cd1d0679294c4af09f0cf2d644431d591562749b04f88b33c19c9d2441aa6795e13620c45858ab65284188b15c122868c71362b65588695e35a4e02584fa224e85749c24e2fc8c9822d45649a9a25582ac2fc7b49cc70e61692749885f23c9b8c713aba87327e25611e93ac606749c4e95616a3644e86c9a2256588c505512b274bf27ea294a2520f66a85fa622b649c398b61ac49ca5ab24acaf0ab0d527c18e4ac730993541cc958d52942449b96729a5583a1352ac3149398e18eb48d52324a475475332cc232398958d51560515353049f88b0ada66939564dc49c8f04b2747692211e56c56c4849ca6a3b4a19aa13a2563b4d512b4d57d26e578b39350730734e52b12b49ca194a59a760c626a15e4e96f1214dc274a51aa598638a513b4f45f8598892bc28a394bf15e0732fc9ca621662ac55caf4756707711d2c61ccb315e15a2725fa629b8272b1ace14559d1d0b34ec1aa62a628fa66059a6620c910c50b68bf5148f9374cc2765fa6249ca554c2326c93d0af16727cb30af4c41fc4995a15e3593708c95e2b49ca7647d4313616354c58c1cca506a96227c9b4e4272318ab2bc2445654d0af4f53314d22a266b48b5aae8e8559370ab4e4a189caa69d8a193b10e54c99a1e0a52cc3246326617e27a4d90616a2144e845992364608e60aa13a528c1136488b195321c2cd3b09b1660b358d33475450418b5a6651486ab216b565530951622a6529661062a620c8b2760c6599332fc5ec2cd7f06b2c54313b15e2ac4d8874f5274acbb)))
(br 135
(br 97
(k 9 15 0x26a18eb993b0c754c2b42b4e522c43463a9612916e9d9120954ec638e546431cb389091f0a526a4e9294ec17c4651f22c22d5313352cb313631e266bd9451274f48c93a1cc4796613a2cc94ace0ac9192cc9d14b4a5350a2a6a2fe948599ca28c47a761294d42b4529ca4584a48b276908b98a31668699609da7a2252113a2d64189b13509ca6aa29490cf136a996612f2324e84789a96626c8ca8a136a99ca1da29a4bc9093652c52d350832ecc71051590e553413659a8a9793926a29a9084149b1929892d4354315918a26a2dc2dd3109b564e52420b1182948e50b1324cf2c4952523941ad4b4d40e64aa5e11f22c5249508b23e39a76a284184d48b0a50bb22c831cc20d291360b74a4419caa98a98a29671455651f0911ac22d290589290398b554c9747c22c4c99e12a998925989a85446b1061923b49aab22224d92a2e20d69a81ccc92544ca8a09b1625b4b494d16d1ad454a424425843a220d65b83c94a7284cc3988b1ac22c41a3e0e64cc9706b19cb32742b2a682ed4509758c9ca5e4849484b89a966a5a1a2320ea2953516e19c20c731191064b8949491322a64183c8954cc22ccf2cc116568b50b52ec870488459921d53515916e888ac9454a46b0294cf444444bb0af8d6949360d62ed2f31d2b)
(k 9 16 0x4ac4ac56c95aa631c86a4e20aa282752b1da9d847d4b0a6a8aad868a764849c89929a6a85cd4543429c7309d1591326aa7624e1ccc714d4cd2b0731061065393350c0ee4cc458930f66384bccf2b6868b391e2426a895a864ed312944bc31c2225290d33d3124e4d81aa95a761624cc13e26a9593a31c4acd549c4d543095a8a1594d49d12b3553b21a4884d56b26619208321c8293a0b14d48b25aa2859c99a6aa78418545054cd270a88e621ca792725aa18a28b31aa2a64b418a399aa18a3284592d2a62ba5625a4e80b356496a5647c7307350c51896a669aa7652851428a7493d2b2a994a2be988630a8a6254d2f2524d97614f52c286478c726c26ca1a1a2923952908693650d5b14310618e5186784454b264910af922ada4e18e43418d29097936a2a560ea18e4c91129a998275352de1cd3b1731dc5698e15c3993d14323c26a5988349c4bc534c74ac29a639354cc4449d05aa1a27a49cc71274cc1cc4193324e95ab212124e4b4c709350c958830e628e4148f53c4f42cce50c92b29a8908b323d3b18326626659d2f1330e6b58395330e6b9859d2f58cad823c5696611e20c9f0734bc264c750c4cd2b0b1143484729350bb1352cd2b4ed45294cb))
(br 147
(br 101
(k 8 13 0x515052422ca27c27c3193620a324d14340d15b5210c32427283449b4352910d12f4a4bb96b4fc27c2b49f90e1d4c71150ad9ca484bf95619308f50c56482ab6598598ab5cc1dc458e52f62e690986a288f84389a986bf872a8694a761352768f8828ab48413e5585298e8e8ac9565f4a893b13a9a847d3551444469d35276a49222f61455249a9664843b9860e530d294cc0b32ad1d11f34428a8e8e55ec545351492be4a48298e28623a59a7e1564a4968be9290b35ec4a5333945cd3f0a4a662cc5198e8885994526630c5a44fc9b186948558a313e21cc748468c26d73031936b18599732940d6599731564881325fafe132ad89b2e6284c317350d0d52c186679430b311d4842cd3d17e21cab0afa221625593a1661225585593627c2cc4594a21ca198e11523e4e84e90e2ad3b0b313533c564a2951474618750bf26430c67a8e2c630cab4352b)
(br 97
(k 9 17 0x2d45f45d0ab23e9a8a4af61824f4b9a425980ba5a97b1492cc255214dc7713716647c2428f9374d48b13712147d530b305fa6a8f855a421472fd7b09a8ca3b88faa67285f4c70c54649d847883136414e503b48e97d14263a924a8414a291e4a42d64d9292962ecc748418e18eb988711e90aa6173224284598648c611e51cc72a60ce5b84e8e51fc9b435430c108d25259a824bca39112522ea90a922922b62ecc71dc4a447ca198e25225290a6ed68418a4a3e232598bf0909663b89b91f22599059a92c788a92117e26e3baf611f31c31cb317b1212cc2acc74dca292a1111061dcb30894855303b8bf27a5986394547d351191354f41dd731452fc56c5fb2e20a4785557b2925645244ca822fa949534dc2649090550c5249a93b47ce54cc0995b4b2a3e4645451d0bb1221941ac4c8fe16533c96859a3a4642948ea42458729369b82cc96a764f45154126a0c94d49da2a1328893a132222988a985f88722d1f2420994448c92139447c8a92128413c5f84d85f9063382391622246966558a096b2be2822d6a2874a7a2b2a58aca862fa2c645a928e85051f54c1564188f8d6a383a4455592642d4870b352c1fc439568888e8c914a9098e2222fc324564d94d49c94317b17e0cf5d45f916a38ac8889512645d55f286a589a8cf151264e914b2a254d214352b)
(k 9 19 0x10d08712126c21d110c6a98bf0d610e1222bccf18221a5f8ad91f19e1164aaa608504731ccf0bf47c43ac64f44752120c0c711152c6b1060665f9220d11ac4f8bf2bc47c47cbf295330679222723a8434cf2941324a8a9132294cf0c6868295b331c47d6b0cf3551d15f14a5ac23aba88f97e52c5892226cab1951b34742649c89695121a67ad608b13e67a6a26a36456c4fa1a2d66a8488ae26e678d598eaf89a8b68cf57cac8c60a52544d84a9222c45f956888678558cf474af867b5628a8c8588a547d41135098a22524355211294d4af14515e958ab0a8ad62a288949082a22222a4ab22b268888a560ea12aa88c747418e27cac9454acaa8a291156c31d1f4d49113513547c4d54b07b484484ab11126aad812c771069594a9984f888a66162a081568f89f4ac2ac3aab69a8cf11f0b62ad0508313e4345053313344456c55a0a528ad936a99661214144ad1d25e4a4a9a8608f18a26a524d511d514529530529aa8f92908fa6a0cf4548fab22942ad1d11d35413e9b95e959669d85985989f13717313e59a7653c2fc832bc8f818e5f89f1ca99899a3e0f64dc9d8d513a434b30c711f39486ac620ca509a98e292598ac8545371aa47c2cc9ba8a9aa7617e47d3f21a48827c639224fc2742753518e2bc949112cc47c47ce529486ab61664442c488a3e11f614a529e0b3294bf17323e4dd3b54c2444ecaf14aa188f90e26c1f431c5b853c4493a2c65ccc721c83033106999430d507493a4c49c89c9aaaf8a986a95321c99b4e434a18c606aa223185157310d54c1366498e4194333c23a2bcb58d623a4344446c8a1182ac85fa724f490906558318438a51dca1a7609d2349d84f99e3542226a9620b60cc2b8830511dc3549f294b34acbb)))
(br 97
(k 9 16 0x4644652d0cf4e4544a18b352c4a45982343f95a1664e51950d490b9a8686852c44a869086085b85b97e50c45490a322b44e5492cc1665b8ee26a242a2890a924582b894a8a29426a22d450992dc5153719422c5993a72a7608b15a15167d734ec394bf0b352c96aa60b9a72242b488c89cae68aab218e9688aa7629a176ad82ed8f5cc9780ad734eca38a8862afe5d43b56d54c60454cb6afe1daba9690c95cc336b9a7245a8a18a4b421aacaa2474166948b68c123545097166a1a9611d31c9089d11d2ac9493b3b49a98f19b594b88b98b6a9a9d951090916a38b9b6618aa58b4a860d6ada8ac38c5822d1d514ac84ca5e4a44d4a8aa64eca58458458e52d6a68598a2916558c3a7616e639294e44bc5589d145434a9a2ab1a5614d4d45444d56f26e515671352322b6a294963c2b69a8830ca1dc44aa60e60a22654513508d1acab15328a4ba5612b5141dca2ada0e62d55314d0bf256a9aa20ab2765f89715a1dd351514dc2b5431a727225625c9ca8a4dcb70a0911276a488ea562769aa325982d63d8bb1dc59d2b27250c4d4ad11220a53453453495841aaa58d6b65c534bb12b50cb71592822b2a4882ab68c98e14d5148c8525452e29784e9052c42a246448a8aa083154d444515351120f628d3b39533)
(k 9 18 0xc50a92ec958cb2a209ba7635463a2a5153512d1632ac52ccb058d4d4acb312b1ca25a27e54cb3242628b894d5b431ccb12d242559514cc9a848439956234d912626a979766385d95234472a661ca0952ad2b56c139505331334d44d49cac6162336959215341cc1ccab0e52ec95a5e14d256b1ab65984b4731751d2419631561b23a4b4a56ba8599064bc4987492f20a5da66a98548c50b34cd4b0bb0b34ac4d49350c324274c516314117b415331334ac5988b2a416699aa214f15a978d12ca5644850550c50c395332429a996a284a85584fd4507354d3326e0d14cc9d11e10a2664e8b5354b30c522c4fc9a92b11650c4ccb3054c8b0d92cc730b32745498a394bb12b13f2a4908a29333442cc51916146729969d94a0e618e1cccb2a60ab4aca98e52ec26422cc54ec8713f1454d42de5153509f956414a698e28a15658d3f05651959ca88e607312a55a6a4ecb30b18488e63d8548732ac3553b3453309d8c710e5da8652c18ed9863ac614a9d84c9aa4a458d0d15105fa7e5156329616a454b18465452a29dae62c69682558b151514a694b2c634ea7a665580e61f8c95ac468b725233c1cc5288b1520e61d241ac6558295454ecbb16b28627e20c5492d2ac874ac27ea5896859a56b18264c70d1414a68752a215212231c59ca912cab0d116618e9a8e699896a524342cc345450a331c5490d50c1a29982cd454fd3b32d1d)))))))))
(br 130
(br 137
(br 114
(k 9 16 0x99881272988c72364989ca2a42c24c6689b84591e594594811691524f84cc9389b23d394c4b113956411e11e6090d4e55106592612640a62668bd09b2fc28626d3908b2fc9b14633c9884f99a40962126a88408ad2620bd1664ccad29e588438a91465fa6a0569020d29c96244833d3156408919a26cb116632c639265644093203d91e15a5f8c724c2a45f849869262569960932b4c308912623caf0ad0479265796660a52152102cc8549621324342648126aa886390d2362658905999e31c9b93d28a1669987f11218e49ab228a4349a833d315646391b5a427c2c48126a152438af0f61024d8be945236458b308126d450cd46c999350651369886693317c5145490e2965784c8fa4981262e8992a460ab2949a22b204993a618bd06b33424c8f544454c70bd20423c2fc8125226e102948a1a364e57104cd452b24dca193933d312a44a44553528a15e2cc6392615a8d9590988872b43e891204d10910a290e244618669125689915225257831c932ccc14641669385f85899a3442c49d18246d290bf15b2c428d370af166166638478af30c1629b95728c6b1291421664e8d117e3d847a360a5274608a132d3314d14b136b4899ab253ca8848a324a431c0e4b14e4cf1332d22da1969aa9a24e9895513354449d2947d11)
(br 135
(k 8 15 0x26a09c98a63a8a454454c72a6272ac93d1395a44ea6a2720c34e533139455033042a660aa219a09d1948aa6a0eb2ccac83acb313d32ca7a6a1353ac9f30429e3e95310e1312b4cd13654830cc113126c53c4f4c115a9a98e26286a521254d42749d8d394f05993a53d6f4d447ab246c2844d8b71355650d0bd2b231c4d84f55125e4d4b354c2842f4598a94344784c8c554c23cc10ad8c119c4580ee4995222d1b31d3914f0b329ea989c936039966a7a6a1662724d8c131c54c2f5714f5293642dc19e24d5314a0cf356a995b26cb3145145272639312a40732cd532f418e4e4a90cf0d919e4d8912cc4e44e96e868a193918e454a293b1514c41aca2a66819d212211631c2b2929664d4d928a1822a53108daa2588a89351328a826c5d11b2043d8548cd1366584d9162be4cd3506b1365b84d51515222ca34a4d1)
(br 86
(k 9 18 0x1e4668811151a42cc54c8d9391265484e89ca8a13e8a8548548fe19624c9f11666a6a9480fea293124c6149d11a9993d153262768638f220644ad21162742745a5332364985e91254844aa20a946c4c48f18e9c821c2be6593e2cc57a6a166498478bd30c32c6198e9498210209f2c44e458a8622a988589229a84e93214314346c9c8914d498952099a6ab89392cc1829a89aa2a4e4a897a08149c768245450eb304578609862624d4cd4cc26649a728b83ac3593d274266498a89823349c9352c44d4545452361362653745446ca799e81a32023c932bcc10489623b4358932cc11a1ac5489d09156cb333c2945e9462dc56c24d4526e23428a2446526e9a89ca5219e11e4a48d54c23d1730c46c4a4514cf0cf4e55322e2dc9b0cf1024549a8b71660f25188b09b274c73a45a40cd5a47954422a638d562416e9e95218e126548b493e9886695110a22c60866a3612612e334b74541b46697d16e2f824c752bc2da669154d44544990e9489794308b136818a1a2e4d417c3584da3623645ace0ba24c28c9f0d52bc458cb4c424c24c910ea2c4b3464d1)
(br 142
(k 8 13 0x2b25149d94f13955c3654b1393041523b86b364eb24c488608d6598a513e9981dcc14544dc94894a8a4f455d310b3a52a8866866aea454674d92a21b232cc109f10b24c3d86c83d99e5984984696635ace999a228a1d2364498a527a1b22a4c14e417e608ac84c902314b30bf1524982ccd929424d6306c96624c3595e99a2e052ace638a895e06caa2126949a25b86897a8d858ca5a823a448945236544988a891b28a0af2445e8a89322a53936468a1a1a226c2a2a2860a3215263a661690b34f4c119a454a8860a626288a859952678464638a5145204296638a526cb314613d58c639522a250ca292f4342a51b36503)
(br 79
(k 9 17 0xbaae21715d4c109a8afa825341ed4f5c5690c12824c4688e91335d48ca8a0f62cc24c9490b3443455b17526a534888c132c1ec59a2eb1832d6322e1171a2b48c10359261ec60ab622e75ae25148695355c29e22234571143222b38b8aae1969ba66434a9aa22162ae948b8a6a2522523445b49aa22514a884a4d10ee98ae299a961694c4464cd022d372224d49d98a26e98aa21532a2928a88c14c4ed11933c304a68465375445489ba824c4a29554cd030cd0cd151344286868cd2a56308b30426d451635ec1a2464cd077304a2a2e0e91da2745495110b196b4ac65153515b0e9544514ed2164a44a4d109d1da3144c50b28a86afe938345412b24c43051906598226e26e60865a768c860a4e18231c29e598358cb2c4304a14d5291372ea07b276afa6a262a989d95e264d15fc09b2dc498bd15e688c70b140c24ca9982ab81acb309d95b2cd350c524c5b8cf1360fa6585b98e74a2a19a1294d4b1029a88a2e2f4b11454d463a6605988f196a78579362252923245c18e60860a8a4a440cd54cc93135126182658d519a1625e89d96e18263a2a045ae23487114a4cc94a82548369422642a4455352c42a9110a789b2cc4d4e908f464910579422644a44d8a52a44d4b13341ec23c930c756c24c8b09a9669d8cb304c50af0912cc464a30b30b145c6393609b434cb33d39)
(br 72
(k 9 20 0x332224b489993522aac8b115226646c4bc8d94524aa99691591824948a96940c60535175434434a0860a6aa884352f26e16927535444d90a94c415e6c9150c55a45886296611626cc7135444315310b99864355115126a4c4c13a4146664c70a104998a33d531b51b1161fcad8c722a4cc678c5162464bd03398e548464cf16219e4985e8599526c8588af1522fc2fc8c96624d3345c294598678c71aa46ca928a4546142bd330c5454678da17e464305592f5030548ca33c5f88d8e62de5985f83296633d450a114a1666c8a30a31664588c83a98228d5b0a333c53d1531d3515b03149a9435bda10a7a6ac08acaa2166888ab9a5264d9435391a20aca6ea88a092f4949a94b0e95141a21a2498ed162305410c73a45051910d44457ca1a4a2b61a2a88579da33c2fd1f050a1a49a6a8d8ab8868d152d310314d91312a274919059a824c4a29a29782051911b3a5372b20c753c46d452b65643a5514d5150528c331c33a282609111d29a863a325986394623631ca90d92f40cab588923226e3545b04718e354b394f56c514578c117b4dc6a8f626e354304c71122fceb40c2826c8cd17e2324e8af0890ee6085fa8a8b815e498f60f651863a1617a35844a3668a6612620654c50c54a2e18e8d88da6a2de1424995118a868c2951322435593642a424cc309333c18e4998a2c423c434b99861666794a74846c930932845898212626a8da3218a1265986294233c4349b18554428d19445395c455c8d95b04ccd52bc3b83145f17e17e6887746c930c533c24cc715105e8a29263b8c51332fc4d4cf1ec24c458bd18e8c823c7b0304771ec9d18e11629e62a1aad8998a2a2a33cd109892647c9ca96598162989164cd0b13515b13518e4350b0bf1ed2715309d4d51508b4e4a30d91510c7364931da1a267833d17206545390bf16633c68a2a19e34424cc717e20658ab61522c50b26d63)
(k 8 19 0x1324e8cd0638668c340d4122a2a29a89a89aaa694866a1a0bf6046385d49918ab688194a889b22524d46682a9b260858a620364c522c22ccd2941b25e854c9a9b2529462224c824cb310e1e45e88f3043045b8498fe24c659171321ec45935304618b73149485999e14a1742dc8d3643045e91250865849a3614a46d410891b22848b0a11e44f53104998a21cc12a41573345993d444369290cd14a4d4599621625091513716323663953052ae25983157140c2942cca14d42224c8a1434d905798a33450840ca9926989823a853ca11292cc49c8b04998218e2cc3b8892844d84c95e1b252a2e22e32c2cca516e11b2949308731c2c49b2a427a554a89734bc26d4b27650cad863b2e2ca4bca89432b6c397f026cd931c588444d5314a283d99ea7860c6cab24445886c94a9ba0607d1423141f4b315e6c8cf14a1b254829e50b02224ac8a94a50d19d39)))))))
(br 129
(br 95
(k 9 19 0x6c8a08d94846091126226e7593111e22a5788886d26c49962162628338af3a4464ac9112642c4890c526215eac9821d6514988af2a4484a54e4464a498a4fd2526a1d69789fa6226285850d3106b49475898a161564dd194cc2a29b888a664bc56c4dcab4d5152361b213a46c8690b26674a8a22e1368a84d8a8a5e4988c93722c24d1b049a8612622d3f2364ed0b58c46c525150e949422a7488b982988749521313a51111111b43421d25111454d95544ec2f452935494558a79314448c8608d931c6a88ca1a2768d8b191b5144c446d1926e8aa724884889e9251354e43351521646cc129226419a499310b113a156499221266084dca29d62144e848931304348872042368a9334d519085a3228ca9085098a2a1028c922232578454c32768d88d94a7495a2a228a4ed19286434365492424c44e4998688558af3053d10d4c4931190a72a2608a18a327e85846454a8a31c8d89ca1a15128c548b350cd90ab28a28a2ad194cd6b14f03453d1b29f8559194cd8b10b50c3648ca8a26653c8598e0a91328589f9b286ab20a3266112549453449e94a8e86083453d081464a713a27a4e4a89492c41268c93144426e888811a23049c8890c12364dd19454e5)
(br 89
(k 9 18 0xb1115266688389da4f42f4d908a96222e4d4d924209110a9988e9b28c9861352a29889f84fa668c99e24a4642668c9253ac30c92ab223233d4514514546492a9e4e82a48ea7a13d4d454a624941514e4eb13330c53d1d048a3a2ce618eb4fc4fd174644e4689362c64945454911752c2b272a322a2568aca3a2a56725e9989891907308e99823a4a4f43449b13e9f88a9252420d92a51d11d2344d83651d4654f62c3448a92113f4c48b84744753f1ca33d670eb53d19514ab1391550759822755959c8789c89997b272b391752c24a4753d29209d3ad1957c1254ccc31193ac232315334c55b1311674f459c9ca4a1863144ea329d84744ea925544752511d58c98a5e19e2b69d818275a72295330d91824551d13a58c4c50f1215154f31c464294d1136131344588ed244242a599e1454649293aa185784753922a504c10eb44433d2109d27624c2b447539062a9e27453d3b2bd3309350c2bccf075a72ada326a8ad8628cf544314a885ccc323a6c8989da9f876829d4f26aa89432b6878618ed14e306a78c519e97a1a1b231c27cc50628a5a662a28a8889da14f2c65dc638964ed5b4c49101ed4f3b43153b13a2729e87691926a8a85b42755f2b23da665788c8c71a2a2845d450588d698936182364454358af890ab2998b11212953913929c4cc66d39554ad88a8b12b4eb09cae62221b2544315151dc1dcad91a0914446c92126d971394f4444e513524a568358e515a4e5191192c628aad8bda760434e5591551594e4568e51194446b049490ab2628aec18314a8a723945689c8e54645ccaf8e65ed3330d37)
(br 83
(k 8 14 0xaf08b04892626655a6221c49498827ca3a428591114f13a4dd193ac5641228c88ca62236a8ace50c54a3a608a9898a8a2bc4351d33c28c728102a79168e83f94a0d91ca528872ac5144c49f1214349b86c8b22b4eb2f44c47290f28a4d88888c9a247450827c992622ca11e4fa2213e928a489ba627290f2c44cc464b12425482b298a1613323a51cab13a46d1908b2a44c493073126a19820d14548d852a4a0ba1164ed3726a26a3acab13114f2ac93464ad33413e9888893542ca399a43d4f04f99a9d87493124227a6c94a12253caf11b0488a94c49f0b11d4204a984093e2748d87e0e64c93609b99a4cc9d93e3d89084d8994348ca3a43d210812848e8752622a44884c5392c44c8c123275825e90a1a21a2454908791d22286a9e0e67493d13f46443c8f098a1aad84e5190a947498a8613d4751b24cc5)
(k 9 20 0xe515a668508889620910a34e4d90d94f4122458e52c49994a2b4c318213a6385893e12615e98b06929d6514a998b2320c518e7590f24c0e54658b15a27c9c9569994708a98b4c48c862d31484156609d68581b2858c5494315191474844cd534ec13328ccd0934c428ceb0a32420d64995e2428da8614660c679470af50c8d84cd5f2862aceb5cc0a519e266668a3a165589353c6384cc2590f28642d4f3ac1192ad332861ac296a191b1d64995eb386688c93e027c9142c3d8a94c466a9e0bd18e98887131334a304998228c628c73ad5b1860c5152668a50a78d11474ecb10a52f4a309d31c1ac28c8b06b11b51c9108b4849995e0d628c7306295e3d8444b11da24252451d1909113e6c959334162305194c44e46c94a558294454912bc305550ab2b42b48c98e28ceb0eb0d91211d4488488fe24244aa21b20ee1cc910ea484c51392222a2ac91a1627288b93111a568888e51114e456959464c34dc8f0ad0a491923666854ccd13a46d432c46a82953131c2bc2a4544a1aa62bc464c74c44851d31445c21a8da722728c92530c2362922b68891758c8c88cab2484c31d6186186768a94c46a8af05284f84fa2a58890952988908b11226198a0465152c4295514c46c9a211b51c4c8bca2215a2f63943ad4752444a2a2a40259624449f0b1225474644e84c488844a322649f0a9244c51215641d4be892ab224458caca2212113e3f8a88b617d47364cd4dc28e5786685589899aa384955356c334932c41532ea12255a6258a1611933427d253646a8a989b99a09f4848c8b110d24c7495e19a5289d1312724dc8792f09b93e90952628979213562c60aa979262743acbda6e26224a9bab609f2ac5691d10cc753c9b))))
(br 133
(br 161
(k 9 19 0x6c82c4a787313ea28a50a923d3109128c28a909960d58f21522ec568d10a95d490a7e242a58525215444649121e988e526c2dc344629362b421cbf0fe19c9b09b14c4b8b72a44a49f09f93318a488a929c31473068887242538b713e6085484d9b217e6085faa204da7e2fca9182908e52ec4a4868bf136518909510bd394609968e8538a299628c39423ca323a908914ec4644a48c8e62428688ca3616224a5684fcad16298828a4f96239453a4210d27c4644a4d121a9f88c9ca5b93614e242a994628a1694fc3994e28c8ba3e1021360fe8e9a22a424c9115a0c65197e1194cc8b92111746c2c699853a366884d5292367290d32ccd03054f09f4642f48c9121824c84f9624f4730909b22a4334b11210d9434bb09110d0bb2a53f0bb54c3398a4d854c4fa425183152112117a2322749f29c29d0d1ac0c10a6538a31369090d23c46c8685ea7e21ca989089090e2a46311e12a204244a926c544a32fceb)
(br 153
(k 8 13 0x3345588f62c08c7b13123a126488d61221ac478ab3ac236c597608ea4a52498b1623a4f4245310732623accd1ac4a48d8a9b4627a19a688e9292c592624a3a4989192eca702f48f28c23c9309291e1ca4744c48f0e5294a314643c4894e27c3b8e6175474669261310c1494a73ad8b07484c58b34490851952ba97e122232475750bd23c3ac770549223acbf05494e394cd14d4f1310549a23a448525294102a784f94f4845c4c70ab8d672894a6a2ae8b831d3128a50490892a525544949095753d67334cb)
(k 9 17 0x24e0fe22ccd1272ec29e1629fa62063afe9f94b4a48d8a790d49c9b14f1dc13693893a3a24e6689889b43c8d89e9494eccb13128a4ec49c9123c47414a122668be3163ba3e23e4fd4f11e0464cd28a9f90d53c8b91b26c7312713129c5f85f9d617e4f42fd310cf0993342c4bf53c9b053c769622ec9b13123c2ecbf09119a24a538bf2ac1b24d9d6c589385599a1562b43b88f21e7584c5272524d849d4d2ea14748487a4a21e2fceb53c5d85f8cd17612126ceb09b2ac12126d3153d7f14c0b126c9f1822ac13e5554f21e2eca71cc3942ac26255a4e2623448b2441165645d53514ccd14a8faa61360e546414e94ab215b4d486a8a11951caaa426684fa7e8a863aea136b495111928e32d450588cb26c304bf484879174c415b5143168ca7e26a4fd2933427e51d8b4c51f15b3ac2526684856d0cd5643354547c2944c48f99aa788f0454911d2988489310d147ccd2fc0a2a9e9894e14e9e9d62a214f4fd2128246c948e911b2a29e936a9845415298a42a386084397e9f95747446456828a4a4cd2929fa3e4f44341523453f0d12fd1f11921a4d83954f0d147c5fa7a8e86688c8244cd514688e947d351170588bb17e4d82fd6924417ea7a8a2b663a7e23c26d0f0549535a443c5f99a52ca88baa8a8f88a91f32d3158c931470c726a2a254c4da4228ead97e0e9262434bf27a93898890854d7f4ecbf1dc10d49cbf1ca4847591e098aa68a921296538688d505699a538cf06a94e14e6883a9369085322c3b93510f2a44f8e52c43449891e0d9232488a70d92944c45308f1dc21d1d1ca5e89a8baa2a24ea888ea425fa9e13521a6691d1154ec43494a4e25243ce514712549c2945894f4c4508a90a88e5292bf9294ed2132c49c8e8748d12324889d1530ee4d4d906c93154c9489aa1e07754d4b3343345d843c572952112913b484e547ca3)))
(br 141
(br 97
(k 9 15 0x2944d5211624d4bb272909111d252852932cb82228693565cb70d9544589763048893516e3953d0b74643a46095a31c90a3218ead8531392925e91714a4892122445d3d0bd119524ad0c1394272544314395192456324e485111170d94f4868e50933049091950c8f05da320ce395110b6aca8b84c89550c36444a42091314a185099e3b426e5d9b2868a482446707d2ec18e9c9268685090d1b443495088926728a9a861d28bab64d81dcbd13b484728b71511120ee628b70bb112132a29270ed9702c5970bb44477156299430bb26a31ca18a09ca9e81fc639353a49495a17610d2ac9108f126569434644d5654654518a224bb01d98e1b286ac627a8788c8893941827295a14562c5143b0ca2322988691243c728fa27ea18be8f8474304ad254484888e945c12e9a8589562842b4ed14a5e874a1a2324d452921119444e532c1229a8a521a3a417a9c84d4bd0ee489b222a1434e4d945c1266c92a0951d426d1d484434435394444e444911394bf)
(br 117
(k 8 15 0x56c18a31c5f88f56d3d0d94341391dcb706ca929b892a6ab98544508b12f53d21a464a713711d4844a84e86c9228697e272464cb1cc3185486091918e23d5b04e4c529c63a1a25e59caf94721a5cccb24c3644e44e45fa420a923cd94dc494152aaa425386c86ca6ea485f8ad18e1561262fc9b9529ca3211e4644b8af926494cb08b9353045454111d36488a7a9985f97f0ad06615a4d826c6b4fc16e4fc9e94e2fc7360c2f4b38bb8d62fc4b1391391cd3b13505e8bf2726c8b12522726094e25c57aa616e3184ed6732d43)
(k 9 16 0x2c69983991d066a6624c4d4475511494657359c4cd5b29c15e2324984649358c435531192723999a126126b993326e2a51d1492a22e6b195328e9d97e17351426a434a4ac615a9999a8f89b85fa1a27a3a43144849497e1a29eace49433d3712126e26e2fcd11cc1b2688a917e0932dca3ace21a2a4c513d45d43474242515934853f2728696359c29d5309ca1a504aa85fa92b9858d2928e4344653950c28a09158c97a3249863a521454654356c0e658d831431ac1cc8899e0e62a48894e51d370d9494cd26c56c8f8ad86314717d16e9f8688bf15ea9874a2ea193693859c54543121152318254732fd3b07317e9989309d89d8e624cbf0ee47d630bf0a9a1a2f47291750c39450d0d26a9b8a1a3e938908398a6951152909375cc9c82f47350c484bf09aaa21351cce90e94e44dc7490d26c50c8fa422a25fa8a1369394a0e648486818a398a948460a6e24c3043052113624c4884389b282548a49d2a18748488a916e26652a6e1371cc9b1263b8498812423a4528a18a52a4bf474bb02a54526a2a26891111f276495210549d24e41cd3b58c2ce908b39d2a194a1431292a4d12725442a52109b282748c10e9126438a393d13d344a894a8e89c90f06351443ca29171cc638a19472a290812c558688e6b391718e2922b4971371dc3945487329c29c3b8974653310d119514878ad0979334656d0549ca31c4a50f15a8f91d24ccd08b852ad2a18c70d14349a94549ccb)))
(br 117
(br 135
(k 8 13 0x9a88b935364609210d90d94d4669392521512cc364a7484314c154c284588ac9290c3524d90b35444a45648ba7260826d5315352c8ba2214e2a6a78cb4d53d06aa421660b3494545492724bcd90a894e2cc4da42a986ca6aa18a888b11108b91e2ccb15bc22e478479666088b95135426c9aa52988538ed2a229e94849448a4a1668eaa22a290a865242b6a3a521432cd350b71662ec544bd19a9c9b21763153118714b2a6948d91292744a5312a50d)
(k 9 19 0x9094a618730c724c465331151390a93642726c9221866082a5392b68c86195a9b91e27a504a29490bb2e28c8568504c12eca913327e4f4a29b20b14c51511911918a8e8ada32274a4a66454ad09b554928608731b24553d0c12621828c8bd1aa2a662a7204ea66262ad9824546c92527c1aa9989d22a4840ee60a8a5dace0c54c4929151534e490afe11d4cc1828cad223a434d922a52c9085883045f18e23ced13d3644d48ca660c12329e8d95bc8aa7226a24a2728c9824549f5cc2322d69cade296358aa8ad56c1cc364772ec0ee304c503b98a548731592b68c95f4cd372cc2842a45884b0ea1522c4bb15a3c8a291919c4e4ab94522c266a29112744c44e4a28a2ab68c89c81d48f4cc474a2a962753d08b1760ee9c88f4dcc132c176518609191533642ac9091e0c71522dc771562f5330c726c4845d8869b22a45e93528d37058a8e56c23c3b90d26a2f4a30c71561dd3353c1622dc2dd0d10d3149b036450976176589363341d45d98a30c60a422f5430a904ecbb13ea194b2d60b128d73484484c318e13a30d3504f98e99813e3d8c35cc86a2e6586c9351521622ec2c4c10609764cca90c147424aa9a8e9089089baa663822d21222244286a89533650d2fc1dc458458771b2aa83b93e21a4449c91723c5442a43c9b21b29e89c91d4a41e515088aaa2b49d04586756c569392c4430910b11b29c86ca3a222ad8ae2b61429489e9372c41dcad89b0c127c9c9b226a8a8d60ea0c149490a722b48e85543bae62aaada2e0b14c445d1927c9aa660a50a52842949113a2422a428511234770be077294588508ce4d86a9531534349883ba3250c2849b27cbb2cd27))
(br 101
(k 9 18 0xb1a2a1ca518a2986186232444989ca1a28e89898e0989525448c93718e728a89192b45ec54567474cd4cc294598c316b0a519d3352c14a2da4c49da66728c348430c30d33242166484a504f335431110e9152868c11860a94d4d111d4841522749496630ce50a325218a2ed0d12139428a4a5210a90e92ed0d18c10e318a092127c688a30d14357b09091e27cb350c49450c5da422428f82ecc12722862cd19242728589a29d81394dc9f13a6686092927c3ba42274bd95210a598bd0cd31c13e4d43c88f11258ccd3444e4908fa1666185289d0a51ec3f88f0485371fc2751908f47c4a489334224c33953349c50c52c8f93127a728598c3098acaa189eade3b5390c313931427c4397609d5f4a5a7a18276a4e45450c28a98861a3244459a4e4555b1430a524e5989c9195145f49c8a526e514ac9869d8728428499ca3a43a4a193727a5487913a528ba85148f1566085693a1827288e92e618ba85484ea324dc4993e26250c515190734dcc10499568e847c619312861562f9262249b8ac93a7299a99a2e18223e908e902623c9763149b43427a47d4521a6888b93a12918ab18e5063a52126628909312c49b0598a8a429388fa8a23e29c629632869889890d18e2748e9265288688893a23e7284998250ccd0c116226aa2847a4213d4a49d21a61a9628a2a2242a289d29439529039ac628ccd094a7a61a7627a2224c56f0c35143444e94a24e6392908f11f3941a2608e54a458cc7111274cd4cd0f)
(br 97
(k 9 19 0x135454b31832fc5d89aab611956c9e84a46b2a65f85d9530e54849aa6e9384f45685297e8b8a99174dc8f16f262878a88558beb989d1661dc948aa97e2b5350a4a6a8c8508b313a4a4c51192423222fc569214d4629da1635445d8c526a1768c81564497690ab221e5282fc2b48f0ee5e96b0e9294598a992a17343d211ca1d29aa4e1664546384a8c726a9f894a421762c4e52dd1f0b324225224c434728be2525b83597e1221ccb313d25d3f13b0bd17e3582550d27e4d82649b394394a991e02750d19ca988f19e4d9669382fd2717626ca589491f4849fa5e2322645094b1d21766c89f98209b176ac8ac8d923c3a4a549c2f49e8b31769c85da428b89e847a620b32845889b48422e4e95304d9668688697a6ca1ea1812a2ed2118e16e23ce515b1113949a89ba425f94349c17e5cc90a6e50c8784c4b11d256852c52c98ace50c9da1e9e84888f2868c96622212211ab693915a57c4449ca3247848859d4b2224ed3d26256c2b662a6e26a568559451674ecaca32598bd9531272924c45651926a558a2a765f8588608962cc5d84997ea1a2e03b4ec262544a49195acb331604e97e489560ee0beb997650c1dc3148c8b762c49c1769e92a2ce8b84647f2f46b01d92a274499ca0b71ac8b8932b421ec592715a4645593b0e51ac8f1512e209328a8c9caad839487a7a2445c472a322b4b369c5b41b22649e96e1595ac3a4bb2b6b692731c1b29e93a26a2e616232860a7a274bb2b6a289d872a8a1625da32176a98a88254bb4644651d0bb4f4ab05c4d91d24891d1ca5fb220ee2a25e85ea922869f86092731c304524b114908f444993956508b9d217a6c91929217a9f83b87511e9089b89d3948947d33)
(k 9 17 0x2bd3d1672b28c95b0772222948c9210ada32608b5abe50c4e4a909c8913145691928627caf4c4152465315144f4272628d94dc3144e53d52c13ea5a861268c88ca7627a55a3a04c8f64ec559b2156a885ad3b5045d4ad9451375ad191194ecb688a8c1314549222dd3113b2622c429a264d154488872a420ea0672a4628549a2489b2528488294d922a544608ac9512451d09d87b1710e255922988e68f8a188e94a5142a45294918216c31c910d61223d8a4a7698a1e1ca19e19e23427c954844786793a11e8b95e1595045649894345c4648ba2214546433d595ec910678ab2fa4892928a9a89b8ad83c9511dc17a3453723e1112c46891e258ab0ab53c29e345252624f922a98b984848791e5ec7294f14626254c9f52c3942aa4e55308f3945b0d14ed5b08f9b23d8274d90cf23cab295270812321b29089f9d22724c4889662628fac61311b28fa7e07745c9a8d52a66088c91d5444e84c51713117a4d4c111f4fc4ea8a2623050f11f0444a88ad4dcb30548a62f6598a347c2ac5197ea9859a2e939220ee6ca3e4f49c8bf1174c447d211394449281128b9b28e84ea1e0bf26a0f29089d28ca1854cbf17c4e49b8a32a25145147b13a13a7283293e59a4e5284844e84853727cb326a54c1372cd1d0d68b8304d506aa2e2acbf25217e1cc4fa6e988a72bc56c17e988a2a3215e9e8909194dcb30b11b23585fa862a62e626e15e90afe1b2928ac891464b309ba4a4f427e59a3224a52ab615b2449b81523e9565789290e294bf1170949592bc52966a1a4e2622629ea1e2624f4a70749823648c86289e9b226a7482a2a2ae656c274b34cca50c552424422ca914a544728539828e8518a514314a3990e8fa7626cbb))))))))
(br 129
(br 140
(br 155
(br 83
(k 8 14 0x4c41228aaa2524a29925698a488489921ec4f8458c12ac4caca4f428c27abe95e5e81ec4589e93d594a32e4bd2e2172488b893622a6684d8b899a2e44eca313b5141d25189b594c951c1324ac9b0992aca18c92b625a116244b1151091314c90b34f53b0e50429ca27c315252e4bd564048a765189e94522c27a55d713ac4ad592c42b25c97a27622cac9929182acb90ea18a2e4b11920c9162458589566685895e08b24228caf2f42c4959d69a82fcab12b564649630589161ec2c44c93d26c51cb893527a5599a09e9364c845992578325711564cc5c55b4c511)
(br 108
(k 8 17 0x55972156204ad9474d428c4e81fcada5651d3530c5d54d09b29a27c3a84d94609112a1d44f99a13e5c95618644c814442e4358730b928c45851a2609123c5189c97e2ccc32f415724495a6a2865f89f1569a89aafa3f89aa9a26a8b8a6a7617d19a2eb062c62042cc61851a769a89b56c4acad89aac64e51107f09130c5189f1311dd23088a724ad3313113e14d1826191e11e11e3f88111627cab146a396219a077334a32260c651c14489b064449b0358ad9465f85c4bf29a3f89b3ac136338950ee0ee2047f0434bf5d4a330cc9)
(k 9 16 0xaca6632426440835992a093b29a1920cd1ca9e94d265230754d415619a324af1662ca3249598644d331332e51109b11129a61a8e28e3042ac890fe1861570af56ca48d61fc56ceb28c4d84d8a351cc909d1d626c899aa10234430c5689f15e3ad230cd2462fc910eb09b2bc2fcc306b15f2a255d3b1d61361dd5b0eb1fca3324a3823cab0912cc98982a081d49f1460c91fc950a31564ea6a8a8908ba90224aac8122bea9a2b6a2a764852b29e19a245450ea28a9d857a9a6482449515e2e4669491028883ac9294523c535311669183349885146730c9b1461361364a95e0912f4354b928a172484c319a1226091ea3861a6a15a0b31dc3048f56c4e46b1111232b47f06b0c323d474f41ac2763584f8adabe40afa12227c7f0488af12aa087f13e2821023594664819a3595628c5d4b30a3166ada6a11e11e518eb1669184d84795e27c2624d88d91e55847946a3a2a2b222a45cac9021d6648ada2216650430c4a9455652b09f16630d230958d6a3a6658817a898af1ac44c6694d0b906c534668960cd12d1103589656caf26c13b22c9f3064cc730990992e4c708996226c22ca904ed5b22caf2fc19213e2bd1126c4c8c109913e548bd1ec2b248cbf15e15e6489b3ac0ee2f4458670ca0ce409220f61224795e2e40cea38c90b14449b09108b122588bf0b12f49913a6181868885ea2a358a693b069c774ed2b11139422c3da462221dc3dac60912c4204e927c4453956c1ac5655b4f44e41ed710e556475896a5645d332ccc5)))
(br 141
(k 7 15 0xc9524a6ace09ca824d55f2fcbb8a0936a2888ac6216594b894d4c55b04d8a099aaf93b50c5349893528a5052b0cd17a0b130c5789699aad85c88b4ec4ed430c314526c57a56a384d451d2b13550c4d4a751428e535674ec17e9dad212242c45541061ab6a284da224ed314fc5343f8932b65440c5515352a20af4acbc8e95042b53b57c10656d3550d13)
(br 134
(k 9 15 0x26a0bd29c53d7b14529e29e98a1611ebf84dae6444b922253a625049a8c315e1469cab6a38b317e14d3643149b09893629d470a69414c429d3556c484668af23a6784c9d619a54420ca928a4844749b04197a5c46aa5a29e55d3542d4306899a18a3245e8888ab3353109910b28e444a711d53c474b30cf50d591d225a454c18d92a25f8628d94e442c42c57842ca753c758c356c2444c55b50c5e4bf4d53f058d5756c5993f0b8963126ac93126a5143349329c2e48f42c2e4b31310cf13266ab62bc32462cc197e14e5e8489662bc8b1d6a7a4628a5d45d4a70c559cac84a8af33c74866888ad630ca0813266a9e91ab61572f48533ccd17a2445c8ba9b28e88e9aa1b22754d0c514e2045c891167365110cd505510c919e2ac3a85397a3544ca2a13e18a1326694e31c264408a92fc1024d48893f2fc2fc9a94d244ab1670a7474bd06699e106af8bd13209b57c204992fc62c57c9b05f2646b04fabe3989695127e5049a9565ca160a70a727c9b17a15f26cb90b91365584d8c71062f4558444cd1211e4b953c26c8a83490617a0ea6692129c0da67956578628ab17a2e4c351d2b)
(br 106
(k 9 16 0x21d2b0c10fa5f8c51660c511d24267a5619e26427cc512b2744cc932cc51c1823a89d18aa789323c2ac4584cc5593a2c42ac9318aa791d2fcaf087514a39434b4ab94127e4549293924229eac862a8a0a398a8e95b4ac9b04789998211e6390f1921dc3048353c6284d8629061461464da16a189e89f9260a91829e89516227d3309cad6a1824c5895a1629c89f56cb304cab213a4a8b12b626d2b3ac56c7587b1064ac5581b4b125624228a58a8e4d890853d510f2286969464ad0b07d13613628d430ad23cbf12116207928c9eab62422c4430c22b63a96610650c5999e5c86287f07f2c445c8889c9454d4152304b113a9dab60ad2c4629260ad902444c50fe15a4986293ab289683d83da72ad85489aa5a5153b09d4ac9099e05c93e6288919e19e518478b14ec20c28c550608f64088793a1d4588ad2cc1593145896617227d5b1462d84f8b34ac15e3d9261062cc4985f55f27c4e4baaae306a79d69986085c54f27258c5ac9cab6266b3a824ac13a39823d2d13a21ca314f2bc4f82cc9f1ed3b13b13328d5745513)
(br 99
(k 9 17 0xa0aae52442d4324a6092a334892650b085932628bd13a2828aab2132266b392613153455d251254844acb293329e968a0a2a6485052b25a4f4a786c8c127a27496a668884cd4f2569183ac45d5b55caf90f05199244d3b0bf0bf56d7f13923a10b2fc0912fcc91ac478b34ec2cd1159c4552315b08a8fe56cb39b20c94549a94129a4e84c89b09b27cc512125a454cf14d2824ecb393142c55cb3a669589189584ea762ea9189ca7aad82055b17a6284186049f4ac478a31662ad3311304389648c55a566788990f24d4f69ca384288899a1522f4c508117a444d9050ccd2a44448e9b219a226b1a6a4958126613d61c61c6d16336539088a6a4949d0ab93a2f51513515a12627cd90994e454842ccd0a94e4214d94743642a485a3a40813a4ca564e515061272226152a19b2454c95d43243ca4213e5d413256d331564986b22a27656c4f8ab36423d0b1751724e982be850c2e4999131d6a794921e51d35048d5b53ca1861a2642c5597a226a6851c9d14725a5c8c51132444cca398227a2e455ac64e51114f14f4d49c94316729ea48ada9a2664e44cd15186af9472c664859d2d0c12869996324612d59c99a56146a389591317e2cc4d84d9262ad4f475991411133243250b1324f413a9a859cbf93a33c5c992cc829ea0a5625656d630ad1522fe4e84d92b42c42cb908333cc904d9b2a684284093a3149e932ba842c910d921651d411633451d0810b909333cc9074a6a6294d0cf4752d0364b920c898c32f545)
(br 162
(br 100
(k 7 12 0x15a2744557f1133145e82751319526c3b962458ad10b26c49923594a0935274274654eb2765897e09d2a45e9ca0992044393b19a5384e84ac2444e9232fc3b913204b130c29c3348333c1324eca7099a561d622d1307726c26ca72c42c4cf04893e5e89993b256618e62ce2a266921035906898b103f90613a538b12fc2fcc304fa2629c588c331453c42d412ca2168e862a2e1322c54726cb9)
(k 9 16 0x12a2625486c8bf2e417e56922262748a3a4212112b44cb91a213b216b186c972394bf504544a88cf2048783953319e6884093e9d872a2e0a7545470bf0ab0c51a2274810ba9d872a2e172a39221862e45f95b48c2264ac4e9862e42e48a9a224628e2a45ca5666842d6309d4ac9c97ea0932091334156488a92fc618c50651412ac9e93206b166a0972072895314568bf0e52ac5c932a885c93d166166678bf344172628a914e1726c8d10911b22a44c856893132998498a7314bf09925481474264314a9156132152678d92b46884c986a682162582053b2452b13b19a30d0f10f45c3144fc9689d2e413a358c511e276a199a4f895a4631267474a8e2621a2664b195a0caacea88ada7e1364fd0b061ad627eaca66958458cf4e426c95a8ea087d15226c24c65242668d10cd0cd26cab0d92cc4a81949b1662424584a8e66282552130d4d0568912725f845a262564b49b28e1513642fc9d2e41225599e21e12a4e9471474ac25491095a7648d4930c13626248ac65d42055125a62aca262256758930cf2764e4b30cf43c18a48862a2633c8b0bf9222cc22d2b28e256878afa266184e91314e66a6a58823ca913e1b25586796206b20455859cd921c344a74742c42c4cf2cc2a4166588ab2447d14f13323cb98564bf0ad29d670d90972c453a56055922264bf0a921c8309c962214b30810e24b5212e433c3945d0911ca9d8968e54d42cc7b0731ca4f48b0b31ca33c4b9028985682fc9112e44c4ccd92c40d91acbf0359332fcb12ac3643145c8e50950d644ccf244102628b125cb330cbd))
(br 92
(k 9 18 0x3945884c90b162ac8859023245d495a461ca59409b42d43266162485415645942424f89b2ca0b2a86a79468599225691a4a25627a9f85052b594345310aca4a12b545654cd1106296213353ca8a222f42b22a2b28a342c629920c93ac9996545d2d04f8b59b23586ca7a1b22cc558ab94f0b356455a669586c9361574ac989411234f4998e51fc0831524283a9565f8408bf21c3b8970c51432d2544cd27c2bea18bf1434b491946858544831562cccf47425a4e48b923162b2827e40a4a24a648b2aea58ca3a821652f53d14128e2564b4a3aca0baa7251c429a29e8c51512723154944451c58ca3a6209f44c5398a29e17553c9c93d2929993f11358cb30baa6253c1d4eb50d3509587d2fc1ad131112ea1d47297eb58baa824e4a4899a7e27e5043e94f4ac27253a8eb3859c6b4f4544baa6227a5244955119e5982fd0b27a05dd6b192a893959c8993d594192afaea21667a862662d6a184da7a5241a5693151d6642425e8acaca21e4e51109d2c442ca382a2b2a669d939246728728564e54cc909395040ce8889c96228264864ab2ba84285e8ac99272ada13f4c495820c4394616221c5e94e33c3345191315f3ac29c419131ac9f50c14f44c5e9064f4618b131444c44d5b0e54f4364a324259a6a0a70cd16628c9915699862967146a38ac8a890e19251a161472467286918613255a7a13d28e60853943334264c52720c550d511d44d41e53918a2a4cf07511320420444c754d4629b28e8ac8216314813045d4204c12b23caae1b29f828cd94cc2823255727e4e8a095926a5a49f85ea7a4cce50b12663253915726a57c1e5591434f5214957d)
(k 9 16 0x26626627a8891d59c47439488849a3a9997e13324c67833493474a0a9e106266474af84cd1d25a8897e858494cf23a02546b262668928e526c3051d5650b141266b58544cf216a68358d90c319a2c5330cd18219a418bf136858598cd10667a229585954111d4f427e9e9668b83ad57095474bb96309a9d623a67abe1b28b88e9330b118633d3d22a1820ac90e6089547428e9e99a2f4a759c4e44fcb326c2229989f8254eb26a998cf23a59841a16276a384d4eb1110e94d4cd0cd0fa8e8bd29c334a3936a783f84d4cd17a538999150c151c5389b14726a6696223a151444cd1520c1244b10669624d8bd42c15e07f1acc32c47283e8b393266866a422a4cf4ac2cc558c90f622e4fc9185348aab29588f30c11cb38648599322c4af28610e254748b14ad3b14714730c9b0c126627aa88264c345462858959136649d61b2394c097509150d354cca08222728c34cc588c1256ac827d3558ca682c53b2822229e94d55c56440864a664455144c4545385594729a4442b25246b2c52b141095ab24ca660b14cc88a7a0c9182a18b122622650d794d4cd2757d))))))))
(br 134
(br 108
(br 142
(k 8 15 0xbf18628a648a28752e45489794b4bd590c5514444388b94d4a6848a922ea58c8d97150c524a691b2d25d53159417e9791313953c3144da4a48d831811592626046882e55f445654fc17514f58d2f08b48c57d3f2cc2ac6294e0a753c9face46c2ac2a53f13f24aaf9350ab53c2ac9f96746c4d5232fc56426cb5a9e55453d5f2ae89af22420b91562d5591454852b1460b924219a5493609f2e48312113651a860792e429e9593628c770ab11a24a444911722d450c990a1a964d4af9461454ac24d3127e4d97e858bd84c49b236a18a78d12424c4bf898a86538419450a73ac2964f8a71564d89098695a8e12520411b244a7030d2b2fcab09b28a599320a31325f88914e27ccd05149929a214b3042966264668ea234144132c19225398a09a946264bf25627c2449a8cf2cc154a708144cbd0a708528c4d8318bd27c678228852ac1ac9091323444c670a31d426c19cab1465f828c5997a26d432e551)
(k 9 16 0x2d427cc517e3b45583a850ca317e0e220c4795627c0ae9a9665e82cc9314e8892217a12229cbf0a3136549925152b26e4e49891b07548c978958a88ea306aa8a8ac62b225653d251561563a93e0ea98a2204ac9f5655f0ea0e927d4f14512b53c20d5f2353512125e6781e55917e0e651ca712f2cc51c979562724d42fd3158c4d49194612e20c978959562165192153cbd2e41da9793f2a229a4889ca6a48ca38c90b31352fca385e98a18a8887693614664a6212f2565989b91e25e4ac9b076935306978932465fac60712aca157d350ada6e88a560ba93f4544c5654ad2f15144497a564c44ad3527e25e8a92213217e2cc9127e9189b874a56a384c992256256534a393687ab2618ac9710c62b22be31971324324cf06b17e5589f8b49470a897e56c9b94f48c8d92f514565492644d4b89692ca5544c9511d4244325250bf48c52c136a78558c34dd510acaa29f84da8e9589b895ab2908aca5e2c62e22ad2b12b5a417e30d2b545350b88a24d46485593518a2d47519e98a226684c4669592a22fc2355f1392ac4085f8c511ab8a6a15f4ac5f8b316a4849189a8bf2466189aa9a768a383ca9a0b31e45f9152a29a88aa721754d485a4a0a70a750c9ba8e90822cba853906a78b892b2fc2fd3748cbd0ac9472e25a4a6a565248a9392644fc9a82a22354b2e44c8cd1862d41fcbf09929d2b14748454453a46889d61da122ac89899217ab8864a721661924accf12f1d453ca897a1162a6618a78a7aa259a1e0d62cc3fa6e1514ac2b24e8a1494544e957d350b91920c6618cf0930ea2726789b2cc24cb54444e4888bc9390598ce8a9435643355126513))
(br 133
(k 9 16 0x12513146cab896a8e4fc2229687489b4fc1a23a8cf4c448418a3a8908cd2ac648cf0b92f53112108328e888668418a32e4c91312f52d59c4d55729c1229885c8baa8e9185c531066a628892113119a48523131242a285e91d16b48491a8e538518ab19ea08b89470a5a628e898a420c94954126c33425424ccd4748a8888a8a929189b1d29fa9e12d484a8890a820ea5340c95d4a8a42a7a620a092d0feaf93619e26d3112d224324354648ea2f45054f14123a67a425c85e8b90a79463ac8f12105297a24cb8a625384b49098e2425393668824aaf9722f4e950c5242a43a85c97a32531286096a8228a74a862962b22b2514c950c8e8eb4849fabe1d20831d62e5231154d5410a8a4a4d51d03257152d3117114b0f25d51d4845d47488ea4aa286491d2a234488855a629f8b8864a4217a28c4c89b1268e8a2abea1a9e19252ca08495414748d8b4911054956126488a51922e25ea962e22f42f4b9152a1a622c644464a7e27e136264c90ea1493245c53152c5145c53128258d434b5672fc1326483443c94a14a50854922152244908b893664a6217e344564b4922324344a905f95229418a4d8f2282116678bd324a8a428e85a4bd3a45042b2538c716a29e4fcbf444988a8a422625484c8a386b2ac4f9d20a92fc538988a920cc9334ac9451324449897e09913a5f87953c12e528a94847483a8be0ee0794854f13209eb193e0bf2423343729c0751fc19a3595127d5f0632649884f9d24d84c95f2423a44b83a95f26c5e8e629e12d4449a99a2c6748b4a8a19a51d3104099a1ac7495f56428a9f84ca825641fd5f2fcab2e52b)
(br 118
(k 8 16 0x122a29510a08d6544af8631ac1acbd1562b223c418a71e49114323a4bca303a96a234bf4e44e81d4618ab19e2a22243ca562b23144497a909422a24c84ad410eb1392564755914a04d9d6a391644c4bca0867a8e1568e95e28e4ad1b4842fc3ac5d2265054510f27216a3551d102505492a42728e92b24615250861945226b8831a4d89524426d4517e15f2bd151250b95145494d2754114d25e1368989504898a3c8a317e17a8aa62041a9e0c64d95e1aa15e62a3a152a2826d4144c1465f9869099210a242544bf0a928a2a24e8b52e431c910b919231c9b14f115324af0909512f497a262e626c5984892f44c48cbf0339224e44e4b511513f2d5592422a24d5454acc33a45445283a94d1326283149b29eb489c9aa2566380ea1aa20c518a557cb94e4678ba8d52fc790992144ac25e9c8ad8a74ac8d93627227c4898a5a81726184c8619725faa22a24d92f2744745641e55118a9593948511)
(k 9 20 0x4c91108893e151264529a25c84cae20ea44453d352d422225a4c4755b44c890a864d41ec4689926ab88909526484d89919a222a89352ac29e58c5283c9d6a88344eb0c6a1898a6a1d62e4a90b9242242648419a22a4af2f45644e4ac83097ab88908484475595449c93525e56c30c5648351cbd13915112b5654757c1d4512e40a7106a395b1474e4bd05e52129224d47144a9132057a9a9885d496a6213629457857a9a30d2151c14e0ea4da8e265390e52e22a42f52d169564c0aca648394235471a422cc914a13730d2b06b2e448ccd2362569faa24e4978b49514b412a334b594f4ac4ad1314f48c96ab609124609f4accd5449c92f474254ac8ac99a47495866a9ea3932149244a3861aa220448c30d2b13f4742f2a899a2929785aa5a4c82964f8d63345446692d264b914425a4c88992f2422fd3911319a4e44b569242a884b4cd25e2cc2721ac9b2b6898b6a425c844d3925a2fc909923aa226285491328607f3242a52b0c9314a1a620c953d4905ca6a9c83f8a9246688a4939096a9e9a89691b57c48c7f27e8883353f2864d41fc04294a95a425c943504a484d5111e427e889352840b9565232a65349aa621422e539090a82448898474712bc2b28e97208544c29521504d154415e27e25662a224c8890c50cd50453992192a48388c54c419a44d310d1504a9054496a56418ab089a5a3586484ca8227e4ac23c7112b1fd113342ad2f2e5650c514f2a49a82546695106295e909061063582bd5126a1514848d1525585285f0a7a422429892d19a2a4af18645a5622234429cb9186256a7ab614a30c8f11b0638528632bd2b20c51a86a399e0a88f25e8af0bd48c1225e862866a6a24c5195e2561dcc309ca6a5f86185397e2425785eca35049b32422451d3903f897936a09320eb1fcbd09795e51498992688a88264af3240995655f4bc063324af9222345a8a108d2ad353a515))))
(br 136
(br 133
(k 9 17 0x1ca92a9624a4f93f26211b4c44c4b926a23628e4c44d97226275a7a26292849475a664fc5542d4a98c95c45585597233d31033cb94c420d5907521e7585c9650752d51d4f56729c0b523caa8538479462ac51c9b2e41722750f28e668538c11568ea7a2fe1468785384f956324eb15514e314648cf1565291d0b92a6668ab94b26d250ab0ab0c915628d8b29c2ac830ab26c0c15d44d956364b94c54f0ac8558b3922b88b89920b5192b8aaa266182266a9ae2a7a621671925554b15353c4742acb8a9e99a4a15153ca59552b60eb5553f13f23a4cc8dace0752d4334995c53d2fc0913042c421cc106c8439828e97e2958b0a093f1ac3589526438ab22b22b25f8b22826c8a11594c427a5f9d21d20b23a498ab226d7d334ab1590990c121c21ccf29c1e4988c58d624a28e6293133457ce90cd21c9f18b14e0d64c97e12d13f2fd4118b564a38ac8b689fab2c594f2c6af97d26c182be8a7a8251c9f93114f14f5f55903eafa565630510fa3165446b041b32ac84297eaf8b295928e58c5aa5a5597210e27a1674c563131504a48a4aae51c9b0438af92d26caba3a136564cd0ab4c42be4da8e3598e17e25c1722fcab4743149b3543342fcd51362949889d22d2b)
(br 98
(br 137
(k 8 14 0x4e4a695326e0c755c2e48ea962bea983d9394bc1869ca6e9e81163285330c3d85c92e13722c9f18eb98a588b08b4dc1624588354cbf0192aa97eaf97318559c1ed370d94f51b0678bd96b1b2598f60f6354a99261333545c95356c33ca585cab622c6393716d4f0af0662fc22cb30972e4509062bc53c9f0b32fc27c6a916b58530830b313e4cc5f88b5ac730b330c2cc5556b27c4b9671552bc59ccf2e48d83fa6e30c2ccc71ad2b15929a2be8d95729e06d2e44b4d5236ad8648e91721789b8619721724bc9b8f646c638d60b606d16a9693156c2f8408e6a989092b2622628b8aba7a2725452f0bf57c53434872a72364554b912b4f5371fc2ce9689ca364f4ab8a988153c4b5210a9a5a8b8a7a5e22e46d3124c9b)
(k 9 16 0xbd93613726d5b0d526ea586a9371ec4dd470831b322c4da560b22c4359364f44f4994dc5d54904d93e928258c2858a7a27a9f95b24659a5612d26412c2c53357c26428e7495b57c244b126c67a9e06b4f4a49210990e957c57c6b4ac4d94f20cb909d14f2425c89b9225284d84bd2b46ca988f2922725f4b308b3061dc0cead9360ee1624d8fe1365c5474dc2e42e4458678ee9582757d26c5f82452554c1325349127a136a384d8b109b264e514d08b2642fc7f13695a6eac98624a18624a4b4729369b8928e52fc22c6b14e9b89b10609f2748118e14920cb94ac18e1b52b0835244a8418b29e89b8538ee20c2e4a49360ea20d3d09f18e2bc4d83b98695ac60bf13e45c5ca9213e4ac5245c936136a688b9869b8878539069e88d8b933c2e49e8d91d56d09192122c4fc1d45249f4dc2452f26c26c730d9a6e31c4da5609f4dca38f628e18e6c926a799a13d29c52c132608b51b29e8812cc5f89e9aa09929d1b0264cd27c2fc2bc8346c30c4f9022922645c89f26c2e426caf17e6a8428af9b225e488234b93044bc990a8972409661473546c87f14e4585289f1492c64b49b03b264c74ad1d0c709b8c11a42fc9b86694a6c88104fa6e74850992b883a83a97e53cad88b54c53c13652da54dc56d5326aa68b393d14d1b23aa361825c81723244f8b6ab64d8af09b23c13eb99169b8b595b2cc9e84d8af072a725884894a2366497e8b83349a8852e45885c9223244fd1b33d31))
(br 154
(k 8 14 0x43cb191d1d227a1b28e88d4944f42ad154c40cf2e43a418d3117d0c6669563ad4f236538a5852ccf4fc27a5594e46d7f1252620b34cd4f1aa46d5b0a59572a69882ad312b6a788da9224aa88ad9492a69982e65ca3a56c4754f4f4bf0544a30cd22c559b20ab0ab334bf0ab30d1509d11a454b327a51c58c3a83657317e9883643354b2ad4f29d3715516b2cc475572b62ae98898a1e0b34755f0599552e46a95b3ac2ae67866aa218e2e4748d54f446c6aa2a56d630d51553ac8da8e2c69b84ea9233498a2a262648b909519aa38e90bf14e4c4a39620c74c4599b21720f2254b30cd20ccf53d2b0c90b9192bc8508e926622e6189b8d52ccb1179133186588fe1923546391b2a629ead9262664bc5f46aabe1721aa2e4648f6a78af94f4ac57d1b33c1062564e9552e53d05cafa30c5f85c9660b352cc70af8cf2e463a9e2bea9857c9346c5c53736513)
(br 77
(br 189
(k 8 14 0x9583f94729ea68a99374942a29b93956c4ad2b55c6b2aa2a28793a474274b507f1371ad3907f48443c90a8e9e89289ea5e0d63ac1fcc328e56d2b0a499a9b8958cd53c4ac3fa3a8a818e9c91d4f4930bf2561562045f8fe24c226499aa256ad889a6e172a383c89591d2d48a98e7689e88eac648458cada562ae4bca995528e56ca782a93d0ce89aea19a44cb1a6e26e29aba93d03fa56b19132744bc9593d13d1e4296554d1274a994f2b64dd2511321e09618c618ab4ac2ad7106b2e29785553725457c8794719254c41a421722cd1d544d9)
(k 9 18 0x4841accd07f4e462d2d0b160c25a19a959624748da8e09ca9e5653d226ad8968b124c13a56d5914704328e6689353c13231d3d4744ac54d2f3ad1506b0fa2cc9b9472b617274818c55a5608d2e42ccab47452d4f12b58d3d08eaea53c9fa4a15352cb18aaa36899b20912d45089c92b2265f85c8d547454c664b90b94dc8d9b229217255459a3a23a928eb31ced0872e44f89511d264d90bf2942e4ab15e07525a494b92c42b227cb9226748a10909726a85f8578d6162898a10b12e444ce93240752e45289923a2acd91261726a9661da4e42a6ac92529244cb11532724f4929b22364988993a618454e923a1d29692f2b608e97235a4a4dc26e9691e23623c74a261069e813a74b165f54f0959623942c52527a274a1335510989923a44dccd04e9a20b91664ea5a5449093909d3a4544a14f4236539260553444e83a8da09eabe3c86a8da9684dc3aa8e6681d539484488a488da8e2a6989ca588a381ada71490f26686394927d3713113728446c9b9629c82fcada627485f88d8f2284ad9371d29e89ba9e2e2564186349591225582c4689565c539050a6e354c909c94f2b6b3835b1617eaa8b357d2b4541226189d1d22846a8c71392e4ed1551511475349b9555d49c8aaa422eaa7821c3a8828984a8a68ab104b8a621390674ad754f41729885ca3653c899061721d63352b12144c8dabe256344648aa94a53c2cd130d14c51d3656d))
(br 70
(k 9 18 0x8a99a09c97253853a1e0c74e4484b921e30cb30b914e8e82cd3912f59c8b97e13a2e46a91b56d3d0454bf27a27cab06c8ee1da5f89ca7a618a713d2cc5ccaa8b32b65354f13d166554b94dc21c6a8b909d0af5c4618b215929214e2e53d69c6b04554914955c3353d62ca79470a7a3a22a9eace55831d1504e98e9e8ac857a2a3b4ab0eb1d4a10c11b214258a9a06b23a2e4ab09d534b308a9215c46c8b95552b0a69622b29e8a68e9274ad89e9b20d94f4aa9da8989e8478489d25f83345994f0cd3a4a4872a2616629d2f2757d15904c986c1822d83166a78c1a2606b2fc3b4b30ed13a2646c98614e4ac4f47b2bd710c30b35b411695a26a6a6e06730c498bf0af4742568e94e8d8608eb1926a84e88d8318b360d850c3166a488e887484409720454b3474365394f411e4f4cd1862fcaca6e1ca29e4f85fa3a9286c84ccb314e26e5fab229457852d252e4b18b38e9166a78358591720d66ca3a95956a882b22cd3921e0ab27e5f85c8d68e88e8ee17e418a7a4223a1d62bc31d1d2cc508e94cc29e2e466a6647a7a1920d61ec5597229e668a8a3a92829e478454bf1ca6695617e4587696631628cad88b16657a6e0d61824383fa2a2b26c90607d59d1d1622940d66c8b12e4ab02e4cd1d4af06b22c2987703588b5648e93309999a1da8e956266a797e17210623a3988b3b4528b115e5982844e89e9725544b09d15e318d53ad2b12f0b91aa545331331da9b85c9594f44dcd944d5f)
(k 8 20 0x11d1aa14b33c559660b31021663b972c59530b31392fc2651d05924210a6c85293a5ca7a10a2444e8c913d0ee6182e54f2fc1d423cb11b266a6e1161724184e93e162618364b90b930cb3091099966618418873345f9560a12e43585c85c94a598648b90d68e81acaf3342845984a8d66199e9584cccd16213a5c89f1661da24c17299aca4e4394b130c54c8d9921721622ccc3153172519b20a7a4a29e0d6afb0a5c92f23667a26031c834745d413a5c906668418ee15527ceb4ac156ac91e56c4cc7591d15510622c55a56256928454cd4dc474e52365f82c5211ca3344f85c99e27a28cb544c2ac5083991e3ac898d50418d919a9588f042a3a538eb09c9b233d132e4474759922e64dc1569b91e27243d3d0438ab1ac298774acc318b2569e9552b64e4204aa972525670b2a562e5572a62cea5895a4a48c0590d695b169789ea361391caac8ac9729b85189c94a2c5130cd3a4bf5447f))))))
(br 138
(br 116
(k 9 15 0x4889e8fe3145082ccc544c4ac31d2f10215e4891726c3350b02bc9d4ad5104898a2fc14624cad30c44c5593b186608619421062b45f89314228ccd0c305998631460ac62be8984acc35643154f0bf14e17e418a8a262b22b241a566691a9a815106b305353348d06089f0c131c4e91a254912620418ad4ac30c244cd2fc2b5130ab29d35205650af8ac9454ecb30b31561568589d98a988a30931564acaf06703f9562cc912fc22e98849848ab25149597e44c9b02853509b57c2be9a95924651c672769591e26c3baa25f89896356c4dd472260ab544a2a56246928469350ab4ad3b24426c26c670671b454462935135276a48be895a763692228a59a720491fc1fc91aa203baa248a6a10e9d8339821b44b4a32b4c32c42bc9d8978a895a11ea382b5132562cc2b4bf2340ad256afa264dc4dcbf08d2cd3514529257c9b30c4ec26d3131c06330c4ed131492048d1371862ac9889d98e17e4ed534d4859827689584184195e28d310a712b10e10e5f8990af57c8329e11a9b8538f62622625392666856c8da6a26e3587b1068981ad3509791a54446d5f44c3f8c507b1469b8498af132262568a32fcc3097aa625e275450e631c5151b26226226246c8113a8584e55325e4fd1726cc9)
(br 108
(k 8 14 0x33a3a51c31c33a5e25ea9866a6e23a5048993712f4ad631371e41dab8959102137524b10989211d4c908e982958c128a90851a264dc568768c9182484a491d4e48d5b451cac8a3a425242269794750423c5649c9490b14f56d23454d256247591e564358830cd23a27a7597e1863ac418bf4ac4844ad5911b51c48537137236a093615950525033a825148d95944c1d658d371372c6959250a0aea5651315928e3c84945554130c8ea363fabe0cd1d69b93d09b8934c54f0c31421266383c9464dd1309d8539561d6a795b4c423698a260a34c45389108d2b5372fc26e5088308351420d1b4ac0a130c44c9131c25e489134dc244eb061ac644d452cd350ba91b24a4d828d2518e13120c4da362ea494ab2fc524a293109b31d2b42c27c5d4648c15249089909f2f431c9e889a8a09f2052506393295ab217a27c4985ea6a565310b30c128a958a2a7a4c44c51b474c5)
(br 104
(k 8 15 0x2fa4ec4aceb0eb4f4a28cd0af0bf2ac518b347413a578b117e2a65184e96689828d230ab51c204b31929b82aca089333417e9b92b14e7582a255a564c51d141075902a884855f24d131fc524a496229e4c858a72b88aab121492c56513750425655a3a1392ad310ad113474a38908a3a72524d50a391b4f4990794c493095a8e4c48104f51d28e29e49a72162988514b126215e8eaa20672641325984c962a89315057d12f0a09952a29b850ada17e489d607f0c675a5628289889a8a14e8e89b95107522e40a626493626213109b32424475a92b394e17d29c2ad311aa26247a9e23a2364ec9fa6253c4ed492465f8989490bf29e64864a763352511d11d2ac9d9314ad0b)
(k 9 17 0x5526a3b42722a9aa1712a25e85eafa5649a84d513354790ab1da09b27ca39aa5785783f85595e958224aca56a882aa1e21e26ca99131391aa3a851c754dc7909b1d62a26684493b44c9f066a6a1463ac8d849aa625e4d8f20bd2ca3c85788da925d53554409b1e4a8aa6ac82569a8f213eac98a14f5a418a4d8cf122a4a160bd4d4388cf2921755a4c514f156ac85ea163485645f8ab26c17abe84dab262a72989622641aa5252b26e4d4354899371ec292638a4a6e54d3b046a563344ad1d2ac2b226a998b52bc4bc8e90e26e48857a760d524c53d352a60d64d5591594ed13089a6a11a5988f26e61a721da314564bd0baa9231c2e6a9ab22928da6a988488bf2924842b2524ab4750b05f89b966a483355126e388564545391c5130bf19a85a82608588ad90b5642b6a299a13614626d673ac13642ceb53c3348d94e18a14685a760cd1864d4a309787f27c6b335412b4509210a30c31fc4f9620c65784f98a4d88d89d99a15b2349a8359351fceb0758d64d87589b09b1ac9a95e1362bcc52fc2bc4d94e9b8628629d65545084d9454e4136aa85798a1d6508a4ab21495d4ac945544c30668af0bf24442cc1524334a2aa2418ac83345e8e624a3f866a6e215510f23045784389b355214ac4d42a65148d95b4d4b39554e42da9793605ea72a793725e474c5137236274a291d5444d42849c9465453b1552365ecb383892f0af09d28d5515359d5111d28a2c93550513024d4f42c5f835851851a164ec7597e408a88adaa6898418c32c64fd2b0a892b514102a792b29d7d0628a9a16b88a98bf45c9b0b8840a2e4d87b146136758518eb4d41d65eaa214e27d3b4dc15a6188309329c958b89368d84d8cd0ad27c4989113528451851a1614626cbf135304c74c4c9))))
(br 142
(br 137
(k 9 15 0x6384ac9890611a599721924c8294b305c992a89a213d2cca92360d61ec53c598599d61ec3582a49a98263a662be8d926272262355330ac93d4c44c53514a5c8294b928aa88a893211b0f626c49a625484c51b10213120c4e49b2e4c91690c14e4ac84093d354a291b05292e1024f89b2e457ca79575e421446cc15442ce8d8aa9aa514c9484c50a0867952af96709b15aa882f259cb495255d210bcad2648578c9182ac9aa1521525e4aca42544488995144b42a49a841a8653cc12ae1fc4d9721512e42e52f2ae325313b42be5f8c31360ad17e3e8911321324d966a28ca19e0b333c46cc3194a504b9662b814a6296646c4d8bf1cc2825991b19e548528599322fc2cc9b17a2a48d88d96a408a304296626c29460c9b0a519c26cb30bf2b5511572d214a2f49aaa22ea908f2136b18c108346cb916b2ce56521262306ab9691e44ed3928a13615414a2a89b50c468a906b13633aea15a1025998205492660c9b58c59d1b31cd9)
(br 149
(br 108
(k 8 17 0x12f5ac122428b556426ced06b16626cc305aab25ac9f99a0fe2cc4d94a17a296a08558ac97a989491754846245fd6b0bd1312aca4aca286a085e821479495595441dcb183ca9e0e2598c333c29463d512b23b45450b2caaf86185689b14e5f8c58bf0bf59c989561860d61fca395629c1acb34bc57c57c851e42cc2d4ab0ea9081d4790d630c5999ecc9721662ce2eab28fe2b25946b16533c998999822be59d0b14b17527aac949052d675d4a7a8230e30485a42d389e84d855a7a595670730ab1865355f4cc2b2b3ac615f4cd4f13d4bd9905c8831862952151cc718113f18156481041a8622c4d9a2302b48ac8aca7eb8822d6727e51d410459435d521173169204bf19e3245e8c314a1365c82056929d670a51692e6538b931426d4308117230c2e49f554484264408e20991c44d8814bc214bf2cd515142ce5f93f1160c64d84d5311311ccab0bf13633cc30c314e5a4a095151d1b)
(k 9 18 0x8325a1daa28b30c522c31422cb319e6a831ced19e5586797d2bc2aca3a361662ac4d85ea8e0acace428a39435d420cb333c29c214790a8abe5d49b1672ad0b10b1666a85589f14a4184192e2ac214b333c18c1cc7f152538102669564d8ed4c41aa234428c315f26d213146245688111a355492e415e26c6395230c458639564482141ac389596255115a0bd42cbf16a394669222642ac4f51b04c9722624f821c59d211ac564a717e12e2247d0a727a245312ac5f48b42c2a4bf9310ab1869e95113213d2ad4911a10e4c44c5512925c9da13e2e498899314c1062a620834c4cf0b3a42244a28a28a73b415e27c830ee2fc538c5062abe4d97235551059c8331426c6b14529c31ccf0c530d470a49060bf57c504988cd242419720e618a5f91615f5049892131c2fcd542c1cc2e52118e2bc484eb0cf18e988a7186999920b911a1aa578c720c46c8b15211a0d6a8956159544a193d05ca8e4d843952538a384699e3a84b8af14e14e54a6604b20c55851cab29c29d331fc0af0c750c831166793322453c4d85390e1fc26c6b09b26216a3597e19a4849698e16a3984d9aa17d14d5641f5491745f4a3a620b229c4d87d2942fca09592924095614e2fc8b42cd1))
(br 146
(k 8 13 0x3c899951216266728cd4c42f4c513617a5f8a70bd33c76a62524910599513b467a822720e214ea18bf0b317e469da13950c8909f31429c504bf42cc105c93114546ca718250446c544ed1822628584d8429daa09332fce517e5945188594520c17e85aa24cc2fcc50cd33c2765189b29d433241592ac245455448d89ea8614b0c92fcac85fa66b395704d9722b2558aca62a784384d97e2ea6385f9062b2544a750d0b029c9154485841a8614e5a99e6884bc9f93646c6284189f23626cb395927a4188d8a321c1a2ca9364ecb904397220c52842c9b28c6098ea181465650b20c3b88b1491a217240936262558c753c17225e558e229e62842a7a26c5189885298e10aa88f259829cb914318e4fc9b0859164fc26c488ab14f42d5151459c4d89a95650d1b063a96544a32fcd9)
(br 152
(k 8 14 0x85842cc153c6c86086ca6a598a8868a160e21224d90b3658b09e99e24c9988597e2164d9521469796b4e4b5ace598599561591cd0b035ace51c519360a32f445ca50a5a7a42cab2fc6296b1b25e90b0ab0911468597e1da4d8cf53c53c2ce5e95928c27cb30bf146b589b50c19e2aca704da2e33c9da8622e27a9d8a599e53c1c4ab13659afa1222ce364a31da0c51520d642c852f44fc3f956538538388d62ac549660ea4bc8b93608345c5d4ac8b58b2a16a897a0ed45c45d0b26d4308307953c122388a92cccf62cb90a309321655ca58859bb2964bd6314359c9b0ee0930ea126529b213d2a4cf1da13d314a7a66598498a1aca1269986098a4ec50c5dc5aa9658c9da165f98e04d94e136628930a714b26d0b2e6216c5a7e10b26c4193f13d594a8a864bc29457822d6b0a52acbe8608d924c4ecc929c50c5acd916b42cb285ad95544bf0a71b2324ed59d1b)
(k 9 15 0x2ea3c8c50c209b17e638ab0a714d50ca3a362ea598a1829c8346c558bf166578518418cf50c4d81e54f0a51364ed430a559ca70833145d4a88a72cc46d412e52113206b2ac4a8b30b32a42ccb90b931627651d1b29c17ec48b350c50c598b90b93141263a8b531c50c599aa9c8a18b3857a8617e549da0d618ea1a16a09820d650c1892d690831d67504bf0bf28246c2a451c1cca5504c70a3545430bf5641ad4942c17224c234a52cccf0c594f04489952490ace4e4ab16650c4bc2a4a19212a2b3a3612151c918a51662a2a1972539a215614e1cc27e4d956b38214a90c31c462855936598428cf15129caca8631219950d510529a2ac842a4211a6084da825c8b38c512f26c26c62ccc9af5046084d8d613641a86638554a39492a2538c30908c52a2539368d8ba8b92ca55421cb50568fe2aa544ad0e6b391a0ca4c8194ab2a44fc9b5149a84c98a0873044d8d131c62ca8826d6327e54545276a188b89fad658c9d92f09327e4ed6728250d1b2fcd9)))))
(br 118
(br 144
(k 9 15 0x329310ab1334dcaf063a8657ceb14f0533543a4651124dc1549b44c1434b49ba262e69a8b9a623ac44c2bd3553c50d0b5fc55a9e30c9894516210652814aa197a4d4588b53642daa78b69d650cac85aa621d64f982060a7a7584f95e28a53c832a42a4748b126d3903a8834f454ca2a620c74c475a8615e30c4da6e1354c42bc75a7a50c1d53713653a8e0c513713e5e8d50599aa608136a38c128a548b331ceb09b18a9885499e25c4f8a72f42ccd50a7314638514e92fc31c4187498a57c9b2943545f8cf14d27d1305992e25412e7494a14a2c4c51372362aca108118e4d98695827d1319e25a4ec4594e112618831360c34b4314a914217a28458aa2a285398218a2d45987592b304d50c331d0f0d529e20c2fceb0518af2fc2bd4f4c43542a4c717e958578b394661830d370b11cc45ca693718e988af13146c4acd526c126a2826d531463985049ab2e9b85348946c46ccf075a9e1373148907326d83093135284d514d24a4dd3344cc9)
(k 9 17 0x2b25893b13b22e9885caea262a889d9d208b66432448ce946c5141624093517a565310f20b22e26282aa6a116649d2a88d62c44ed6728a53c53c4da6226a64820cb929e43845cb956448ca311727653ce94e491056856a82a28af1462fc0a55444d9414ac4f8a898a18a488a894215e649d2428122649d25243a43254926a27c5997221e16742d2b12227c68432aa4aa2162c49992f2162545711495642e4e93254527413a5f8a72b2151564544545352668993b3a45645e885956555310eb27644c448b90a7a9274b1a2be2b22565caa212b2e50b50429c44c4d49d91a748a1a821d68585f9430eb17285a621315c48798ab48759a90ab1d65c8c304fa2e2ad591514c4a7a726085444525e29c5048102cc41a463acac953544989391c456c2fc919592664ec9c8e229d7b0b91862a275859d5144c2a24ad1313946d5f12f4c47f0a09724ec989131460fe28c27d452f45049d9d62be2049b09b525430a4959282544b90b91462748d8b344c33cad9132a61669d8ab53c15444d531532749b9d60832aad2a629a85652b0e92ce4183a48350c2a22625e8c950ca318e1452e42e52b26253c2b4c926c2b44d8a89552565c97e859b208342c4f8c512526c9c89caa227427c24c4f9474c44c52b21e588629412242c49915204faf25a485a6208711ea085051327c4c97213e6a4a912b21e26289ab20bf45c9b8a9a1e2628d8c34e4c11251822a426c0f2a897230d491394dc89817289a8615928a44d5f494a785484ea4a172a1af20d526c9594f2921aaa192559d4104fa5624c51895aa250c18ab891726ca7a626488b84188103d93a4d8c11321e421cb506290626ca90b52ac4d4929465c89889d84da628b94f2bc26cc312b21e3241414ac6b06b24c4093e29a324a893617a518959864c5133a52d))
(k 9 15 0x5886085ca4617254c8da6a9c83345c9452b258a92053cbd2e4c514d0b89592a2458a695930cc511726ca18a98b4a369a96202ccb148cc528699a621512e4282409390558fe2049989b2a213a23c3ca16ac857a46588898224b13348d3442e4418a78a0936518a705f91315e09d2fcc313126c5c53956cc5022d452c43145397226c14353c95972172a2a160b122d375443345788333c2e444d511061729c9314ccc905590615127a5c8528c15342e446aaa13e50c959026c8a709e94a51c6398a1821722fca51028585283149f54444d332164f429ca7a8e9a84f8c515110f13e6cb5613d3642fd231394d59709f60c36441a8e15112b44c834cc2629e9350a551427d4f29c1729589e94e53c20cbf42cbd11309b26a538a29351374cc5454d314236528a29722629aa16648a088794e1860c344ca288ab8898a922f551097aa22049b015491545352c43249a9451564ec256b88bd26a2acb10631564e95f2869984d9431210fe28657c815044ac1fc5994a1229c89f4d430d4d0a489ca6a3389a9222be4089f21e5885447f26a256618418a344c4ac5394a16613e528a350cbd3645346489594f29a9a89aab214a3246187b26ab884bd13262564bd061895a8ab89310a508b29cbd14d17aa7a4612d302b28abae2484295391751b255c9cab2226c193d45c116b283d88f15322ca2ab62b65c4bdb061929993d4ecc504ad4512b2fc6494a0c914e4ad4f0a89924acbf12b27c2942fcc917aa28a7895ab2558558c94ecb91410a715126c2fc8354c62cab0c914aa2864a36668b38535450b11365ca9e17a2945888b922192a797e17e27cab4c50b494e9)))))))
(br 118
(br 134
(br 144
(k 9 19 0x31c5b8bf49c3553926e29a4e52b21648c898bb0428bd28a3146a9d61362f42fa261f42264d85ea56529160b33ac0810beb99d64184092625c16e25c5f9062cca54fc59c9b875a8623a224a505589b5152b12b44d1b041a362ec5f88d94317e8e85da9e49c19e4a51d44caf04197a2264f8a39562363a8ac84598627c898a1913236879120f628e1065e8b312727ceb15607951d0b53c50c13f3aca70eb20d4f1162e65791b2ec20c4f89388b15e5d93725e1d687887a2621e8d93609485490a7583ca9e294619131895154d0a99d62521564a48516a6189f94a1533ac33ca51e442d135644fcc6a620f2226948ac9d64c4a283c94aa8a56508938639391762fc564c53ad190732261f424a204bb1662149b09b0e225426c8b095234c30b32dc2ec2147d11b26c579521360b21545d4810974fc2551b30c26c3c9762725784d93e5a82fc558b314e2a44b89f0b7166262538a94ac5648a8951495d454a9e2b220c45549246449d604f92a75a4e0259167589f15249d4512317646caf0a921e8997a6c8618388929851e55132a14a14230a5288104294aa1a56256938bf152a282f4528a95147d0a55b41769389599624e1e54325e1528d893a164d8af84da4ea789395e2864dc27d4104dadaa885ea8a0bd4ac8321e89853c852ce2dc458af0a518615267a8a254949392928e9d22be32c2a45b85b8bf24d131292ec2623c94624e12742c4dd1311322449d492623c842d4b2a643c2a685a562165d8939964589894529a44d1b26c4742524d8c691550498a264bc535271312ec28c2ed4f2269195e1361165183a94205528c950a1089aea518da17e22c5d48a925224af30cc9)
(br 138
(k 7 13 0x7588d976ac89b42c5f8af1469893a4a4504bd1412fc2f53113524446c9a89b2bd1305ea26a281e44884895e98a4e12a2fc2fcaf11328c44ca12526199209292252581272132226495590598fa565292841d69a92b26e4e44d4bf15e51489ae21572ce4295925e33a8d8cea2622642c5f89b1429288da72989b20cb2cc5b8a392f26c2dc4d95151444c91055a5648c8d89191b2d42555130c192898c32bce9)
(br 108
(k 9 17 0x4f88d09285085092a95ab22862852f30ca784bd6348c8e8a891d24629e9488b13615912552cc31369592f44c166252619454ac13e2bcbb0b3474514c31194452309106b2e4a8a162162b295a629f827c4c88b2cc4d85c97621e3a45f8a325e61a722562cc6b52c519131228991f14e13e9585646a5515d53f2f41125e8a592b27cb5010a59a56a585ea265b82552b14b47cc31592ec5645352b04eab29a8a48618955443ca960b72f51343c44d4508b0a89722ea5e853a7e2a457a969c8888a584dd475445d8a5a564085e8954c44ac4758108142c20445a4624614e48c4c90642d512629f8889514e4bf3ac27c664b492a4a412b664c6ab20912754509b524949196442bd390b4b2229e26d4923240826c9590216aac84c8b912a5f8408c344c2744a8b91222646304795628644ca31322bcbd0e90d63ac28cac9061d64793ea884185e84292a5f8910832843ac5191e12a4d83c8830832545188f27c2f42552b44d3108313e2a630c9b041aa68584a8bf2ac53ca30990b512a4e84193e7589ba4612a4ad13445270a68d6262458ab12630c192988a6a96296888a6aea222aa898a6a26a5d498a324a8938bb14e24c55819cab1366186195e1528e9d20bb6448c85da224c426cc34bc26a989712a626a30c4d9535444c52f0c30552e51144d1b)
(k 9 16 0x628a6a169f84755506323a28c8992b5652717909555474a3627e17e93a928884885f92913aac92929218a1025f9321962fc7949c4ac4ac950f22fd3f0619132442449946d11091095a622624d91b44c2cc958489460c52445ea26a584f8bd1e45f97203f8bb2945ca4e24e32c8591327448d0f0619228d9d20d64454b13119e898bf2e427e7584aa3649c99093af217e26cb91323c88da8212726213291972a482cc5185993629653c8117e5ca520bd0478c661a4e1222f51b0a543ce92d5510284e909a9d2a084fceb2829488d9221d68cad254819e9293a081624a68618a69254bc46d132445f8854c43254913208528424ab4b02236b894907118614a285230bd264186529222e5510a5236a08a0951184132428b91b412f2cc5c91b33c4c859a26176938bf0b32ac9d12321e2a28d8a892330c898544c32929396a7485085c8979362cc5f8eb226a0874a9254a8a1a524a9884aceb19646d511d20a50eb17628c959aa5ca221960c32e4599722f46189952c6b0ba2361365d897996648648579112ec31c538eb0eb50c4184d89f4ac27cbd2e4790759272e46494611b154958a506532c494b93a45344bd3528624e32297aea3a51924424413e2e42e4b32454b0b94bc24e0f27583ca568893211149c9784ca3e5183acb92565f83691228245c112a0a36544939d25a83ad410a09d21e51b2a539))))
(br 144
(k 9 18 0xa7a8a09329e2dc4b982315310a91aa1d25588b4ac4f41d28ea9e2fc49ccb23e12a11b4f45f95231d4311d27c1822a51d1569590e1172a216ab397652ca18c757c3654d15645c9f14318ea385897e18e9389391b28a65863840a4e24e6a8ab1532e2a2a561964aca18c728aac87484f8b79272047928a262a88a953c0a713ea19833243652b16a07d1aa53c4f88150c6295211b204559d28e9361421022c42c42c5694c47925624a2c48906a8f2ac820c91a5653c4091b13d276a1841a3e5484c5430419762ad2b0a347c26c5f0bd23cd909e9532365d85d9562dc50c6594f14329c44820d454acbd0811526284fc4790a1e45497e7494a1561533042a420d6714f31459cbd4f4a7028ca112648c478b11b220c64a9e988a7a321532ec53cb718a31c9b0a708108126cbb0a32dc2343255327c46c354832a4152538a323c4f44497a1762944798ea184585191e14a2545488b11e0b123c204a3325530a931c4744c54712554cab2fc50c6394747ceb14d1812fe3254311919298851a7613612b5d49687317a3049f07313d26c5f82a49b2041123993d0630ea4d84097e51992a98284c90b892b54c3054f12b49c5648d27c0e64589f1925b84c4c92fc1924f8a9475450508a91065b8bf0509362a52b35513)
(br 140
(k 7 14 0x489721723ad3f2921134d49f84fd1d22643c812a24c427a54a36b48bf3546588e98a13e544409921329d828c954c45e84d89f2625886a92b44c27c2049898e14644cbd13a5c85c4c71721729d9132a52d09d11e2ac958b708f2f45f85fa3a23a6388d94926c10eb393525627e4ad751622fc28c9297a2a4b914f22e4ad133644fc7585f98e4ac4d84e92b44d15)
(k 9 16 0x17a17208b1712f52b12274a8a13e24e9584d9531222829586393a2928ba8a0c75144e898a2eb499210654c1e4438bf3ac4d48b8ac9414ad1311318e45cb91131722fc2f54f4c4c105ca5613e5d82ad2b2045f89891314928640a2e17e2eaa4893a8263847d4111e4acb482ad271d65f8544a344c20c4791317e98840875aeaa497a6c85ca563ac57cb92262569d84297a24e54a821463ac9d84f97244cb112b5443ac9e92b09f2e42e495a260bf524a295925664895aa26082e26089556426d4908f25646c638f214931c5f84197a4f40c72049b4acb912b09531c5e89303997a518a712b1724f9929884183051f11f5048913544c9885c8a28b90a32ac4c97a226548c72fc2829291326c4c42c4b915622c4a8ac8b129426c59c4d96e89a566ca5a14623610aa2a822564883e8d512b31c9e996256418bf0a297e54a8244cc10a493532551060a825c831c4fad218e4ec8b9922b4528518c12e4305510c124427c4a96a9884f84d8bf4ac2ce4d84389b2fc2fca1a3e63810aa097e524a912b44cd90ac84fad22a4c10c146c27c27d2b0852a44591b36412722d2b020d1f4fca19131414ac4d84fd810b9305492a5453a51d01e42fc4da9258844cc15653102fcbd54c9f8c712b12b254898a304fab2a78758c7146568758c72fd31058d311534ac9b524c909891e1229586384aa624d85e88144cd90c913632c2045fa2e44c54c49d4526228a4d84ad4544c9f3a5150558a30932944397e1724784c99626254c9e9361314fc9293e44c1fc4f82ac6289d1aa4a93622a156254914c454c6a91613349cc70e90e920487151083364a517d05fa661169198e3551d06c93648c9983598e2acb905f89693ea98d52662e5134ad11))))
(br 134
(k 9 19 0xcd20c4c4a32a60be97a5052108f4b49491914d1322d45b8bd1ac59420d590d12f4a750c2a29482e54117a909270b90b517a68a5a05ca22688a8a522f53144c4b42fd353641e46c93e35531027cbd25a2fcd1544a494114b22610a66a521b216e4f93209f344a1091464244638b717e8885ea42b884986889695b54ca709892113127c4c93634431a861152422225392754d4f14303a94e2dea18bd59c2f4a1a9e518a7a4612e14e4985388b28c55a3e13131c4444c8d91225185183f85f26c26c8b54c11628c4c8ea242a18c62861ed232fc11147d8b05489083a9a253c4c9724fa8641a8e0c71d4504bd13f18e2425f85f9065451113e11331c5a9322844542e52d19a1512e5214a42fc265512444844f91b122548538bf24624c2fc9a82fcb944466a360d65185394f27c50ca08919114fc8a959146c48919532862cea09591952be5352151cd10bd0bd092a525649a91128cbf11e25c4d84444e97e1225493224c0a32e44a88f50c3b89b19a4f83a91117a2fcb504f93608b1d44c9212525f8a897a5b9b2aa824e4b44a93629d591191b2b3829a9f945564a1a3e1b20c624e4c49b0bd29c7914347c53c232bfa8647d3f05cace47d2d4844842e51114a24e106a393f2acbf2ec13e688cd18a28619a8c8948bd344a7083063018d430bd13235a96b388b15151c9394614a2a4338a18d62dc458ab4fc1069fa465f85f8ee14609f6544c8318b728c46a8624c9b06c85f8cd1b2918c71762ad3f24e52c19a9f9262a25189f8a70a7544a5897146a1a3e0f259c23428cbd1222242f45f9a25a43452913224254a96152a295744d1d)
(br 136
(k 8 17 0xa715b15353c14d1311b1ac29c9f1131dc2e4831312a646cbf0d527e46d1f11f2a62fc49d1322d3508f09e92953c5c94e0810952ce9eaa620c12aa7a6648cbf0a887728e22ca307760c3063064aa9e4fc8347c14e9993e0c92dc4f84f97214f27cc104792a5fa269085884197213e2c4988a32d4878c917224a6089b23c23c60906a7856c9b2ac2d44b42a6a7a7a87887a622a653c91a8e47429e98822d3154ca491927c2d427c8791d1062628d8f2159494591321464cd190a318320c99972b394e07728c918ab47c13153454d2d2524d49f2e2475130a38aa8a613a64aa61473249384ea9654ca30834cc51c47cc5aaa91820c459492ac22ca316a8e864a265f9a22aa4c4358a98aa8c912d50417235a6a17552d312422965c53359c2aeaaa4e8984c49b25a0beab9270898ab176a997e08e9a25549493d52c908d61131562445d8b526c508a624239823aa5ace49afe12152c9f9470e62ea3352347cc7)
(br 138
(k 8 13 0x15b0b5162518c515612728e5184a4a34844f88c98e0794946386493d34425231d5b4c55313145c9b08b9364182d4d117a2b24a52107913e5884f4224b113311b1e5311321628c9a21494c4bd0ba8589a22a879485670a30d526aa99292320d12525197aad94e1464cc5889991b4c40634c55313128d7f04da6226251ab617a4c4bfa9e2de46c6393b2468c836481081324244538ab2f42ac4d9532b663a4a5f8b888c9aa4a41923449ea82ab9552de9992731c28c2626498e55431cad09b0993449f0b707727a5189f2f55313d1675044f8a09591531e4a891d12927cb712928457c3c962908b58a9ace2d6a7813ab58d553d714d513)
(br 142
(k 9 16 0x46cd12321aa0d52b268a7a5144c468a3611b345254cc52ca313f16f0fe28d670294d131c514a893f3246c8439672a416e648a94849b09096e264608bd0d12d4518d60689364859511a096235291464f8a485ea7e17a20456567252608990d1464464909312a41024187327ca750c46413f3444fcbd1cc484c9152688a52d49098e27e5b9362421a24a49f92126c9f0a728d4314b1dc49850c9492d13148450d1b09ea7eab94729c4d8a320d7f09fa3623631c324558c74c462d194cc5184948351491826c9fa3618c26c4389911a0912b46b31c51a862be46416e594a8a869f93124a9497e05a946324608bb3541aa9f94b48c4fc730835bc4fc519472ac22c41a5231614cc70b52465bca28c725264c930c70e62525384a9062ec4b8a350d1f02a460a86908a0919242b39571a2252182aba2e0518eea58a1abe4cca29571366a8ab8515574649493114525a2a41acc1252a585046b1824c4b88a0a6a1928ba661822a52131d13)
(k 9 16 0xd12522ac9f0b731c2de4cd7524a46ca897e13a628d512d09f12d31c26c5894d48543126bf84c85ca524d45449120c25a45c9f28a0952c5216345348b8950ab13a9f957364274b118e9a8a6aa226a4088b8c72ca172a6a5a175334969320b93446389693a6a847d17514ad1312425442a4c10a94a43a8a285ca4222e3555911749481123083136a1a9a28aa0853d592862869085597e14320d674d447c0d54849b50c484bf14917e9a89f2c4bb0999236544cd1323e132a795716750c31c13642a42242a49172e45242e2baa7e15231d452ae46ca886a95f08b53c53caf982182a8a429e8a2850498a8a63aca28a2de2e2215592769084e9a218eab91749427eb585f8c757c345570a356c50c9f0cca8613ea49512aeb888f8a2a26ac83446654328ab391f5952d0a1a7645c4fcac84fccd53c35521236b89574d4c90534ada3e5189e8d18d126a51a9e0b1102324192a293e908438a713e6884381d48327d3504e93e13e6893518d4311f24d0f)))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 0 238 (0x20000000000000000000000000800200c000000000000000000000000001, 0x808080800e0090000000000000000000000000000) :=
(br 91
(br 171
(br 150
(k 8 15 0x4644c88c9a224244ca914317653cf91234c422c44cb113e2326886897689890a3e2fc47cac97a1165153d54c28aa1a6a1530bb44d3b33628ac595b3bc3bc286a294e2fc50d1f29e7c8e6322464545530d944c8893111f232ac8a288995b3d48c9310bb1168fa42242444ac8a1a762867289da6a14342c889353bc50d531351dea7ac24089a8608ed0ef2651916226a6487aaa61de888a6a621765143bc599860d6669313e49d08e9711ca22690a763e49a85d93d54c514b893513d54d1f13b17f4d49ea322d6a7a521762520773163e9765ac35a26246ad84a55b33454c949d626d0d)
(br 114
(k 8 15 0x11f061a0a10b2a67892916952c52c589f28e88ea2a0876145c8c34653d11d11f15b0ee5848ca1626d4509b50d2111f27a29e858c314f186a18b9ad623247494829d4f21d4b4d456c45a460ef14e4182cd2919e4a57b2465ac8682fc831461e22e4b35dd5b16c0a54a45c93d28a1263150d53c8b077a9635853d2928a3c4b5ac628652c2eea595f5ecb58adb1ec584d4c5a3e17b4a54b30c4a49e8bd92650c3584f52920a5355b19e4da62093172a78a308b23216f53c56c5b4f4bf96614e3584989f0a71ad4316128a2cc7715b06b2cc334932fc5bc2325c89d18a4c49491d14a4595b10b06b18a4f98623a4c4933bd3b)
(br 96
(k 8 14 0x13d23e23e948789532621368891908109b3c45c8b891f5151d3444f48c82cd3b186bf88b1ea4649e840926538bb08d23a3ac5148b2cd4f1310d927a8c853a2a06b4ec759662a63acbf50c22c27245a9e514474bb262216b18cd0b330d1f4d42ec42c22c872e42e53b18626c234474690a293632a8623a2b62ed4544c44c9a85151318626d4323e17647c8a8b94c44ed532043349d91d0a58d622c5da2626d294841111ac9f28a23e4448c9161865148a8fa22a6683b45d89e96230d4513127447d533d427c618a70f51554449884d46b2269484d4d921629d2122c3b97215344c9093126cef064a8618a18a8285c9694a48aa620b952c8281f48b176898a599a29a20a8e9530ee4d853c930ee75a721d6654a28b94d50d)
(k 9 16 0x50c172909863ad3525228626a8f8f524644c9d0909432324588e921135464ef2b69d8225211a21727c93511554c1de458d11f29487c9e29e8555211594d49e90d05ca1a8f84750d54c3443bd3d2c226d294e41b28989a8d953c53d3112111d3b49890b50c286988455434d43ac5148b48c9d0a29a229e22aa1a6a2629095b4ec45447489a7226a8c89ca4248c4e489a522522428c9534ec4d44d5290cd4344a486a2a4e4435214c47961c4f426c9ea9e23ea98b888faa6a2898a8648c28647c50cef42cb5a6a035a3a7783bca29294f44d55929c4a4bf2a61a2ada76b1a464748a8b52524841a25a8ef4ec3c48f8ef4d43e53112913b2864b9311310e68989a8fe2c2829b20f94c490846498a42242a9a764289e8810814a49a92113110a3ad0d086a864eca992911f4d49e96a10a2aa90890b0a34450c8f93d54c3150d26a5c84849a88697a3b82d86b06b4ec7596618642c5d89b3bc4a4868b927d151e40f523244d3b2164c44d90a2161ac9709b16c434eb51428a4a4ef1352f44f42ed1f54c2464c51d3442a62e51f2624a4f912360c5644d8789d686842842a1a4546ca0a1711b2778811532f4474d11614c44c4919294351306b2862c256c2b6689ea0930ed132629d80e69d95350c8fa1626d211542f43bc8511d20a6889489190a7c93504c4792e44c83c9133450d13b2622269e8898ef5144d49894547c54c9193b1a228a5885c992a1a4213b2329089eaa62262e53911f4d49884ed215842b27792126247c47d354a4d922c61494827a469669a8888f523244c810989de4f88c935252868bd87aa6a4c4a292928648cf909ea3e4a55327551))))
(br 143
(br 203
(k 6 10 0x58c2e424abdac646d5127217246c46c45ac62cc9490d5341de998c3554414773d42fcb919ab597b2163e45c4b5a364188e8a60bd22d1308987705c9f233a3659a9e0f111d44c4d4565212e41ac598c3172868d322d43)
(br 187
(k 8 15 0x1f28d84151b5c4771711f28583b94d2cc8683baf62422b2a88aaa224a5395ec968989de1ea2e43d4ef53448414a9490529a778a6a1aa285653128a11b4c43153921a53d4d0b919a94966ad8bd95b2aa0f956cbda7221a53c77a9ab583947c9164344a45d92d0868b6a2ab65ad2315124217e1762952111d1a22fc484ad4a44a4f151462430694a8a42cbda9e2de25a5440fe7aade8d8c2b160b92f4a2ab2151564968cd42c1dc529769eaa62a6b4919534908b8af629a9c8a99212724654518529aad9652a22a2394bda2a04b0a6598731452324e45c890a36242788ee5e89083b9215ccad83b83ba42a98532f669a7627a5143bd4d13111b614a29291e21de688a2ae25ed3b1f225228a5448a9294ec03b1dd1b05342c598ddaf69eaa6b1839435868ab62f6668869535ac3e466a3621a5d8418bb15156ca51dd33)
(k 9 17 0x14d022d8362d5950c26a9d83c5515c43229a9855145ca7660d690c35657313b4cc07746c14a3b9765ed7331260c4f48588313d22d8b15905c8533447a8bf166b4845ae61165cc8350d531432661ea9c9311131ea534988e60c1aa6399735145153b56c5145154d18b1455e4176565135cc1dd3b179276b4aa6276998988564948e69c85947307354d4515344c2a639889af25cd4d14529a9dab6c78ad8a9a8a0bb514ad8c35c44f4316a9a8ab28a2ad227abd808b44d532ed7317b0a8916c59691592a6858ac8b356d431650bb54d3311d242464544ac9e21e2b28788e62b629d291a52f62e2c8845ae61e2b2aa69dafe13508b53414e6085ea7a4544d4d35653b12317f08eb229e97308e9a27a8a54ed512660b12cc3bca693b1cd5b15111115c2985c9450d925a8e8e60fe6682f4688f91cc599ea1ea41aa628654c7789d96661ade1261fc7285d8298bb236538a354c418434a288e23a2c47d10615320cf50f91191e45bca32e6146419721ea2984e4bd44c8b09993b25aa9ab60b895356c5b09604b29c1f91646cb30a5172434b2945236336a98b88a2aa656c4352362c46c29a8da261e29d88e97623652ae63ba9e18624620c13544d4f0ef4c56b2aa63cc1835afe458b3053a522cd7b0b2b16a285985fc8eaa21514d54f06b5953b25a14f4ed3908b0c2a76a89652f60bd26a9dab29e830a458ac9de9d92351422d555bc0812365387662c29830c474bb0bb4d44853b0b61d81d9de13b1cc5321c1212ec3b17e14c618fe1350729214a54546c8309a98b07c9ea9e88327613d21c5329c8b03b10617114c3057b2d25448b1768989d91b2cd530a71062ec5646b4cda7)))
(br 119
(br 138
(k 7 12 0x50a863644454f25a2d82ee919729e84a54f4e448d4306b4cd5b2a60f554c3d5430a19b28e8a198612d30d332ec1b2668a193d54c4cd29262514334ac93d2a228c508508d6444b9090a864b4c342c54cad89c9112664c4364a111d4b42850d53c9b)
(br 94
(k 6 11 0xac888a364f49da364c47c83647ca364ec732948681268ea3618286a262361829e9ea0d910a399721123245483e9823e42246894a2e545)
(k 9 16 0x1a2529594b4564c312d2844b49495344c4b4548859a225a34a3a2a64c44c45653310b50c9e8c5474d91551ca514b9096a9e4944753d15b09b53ca5a622e5110bb0d94c43053928a2a2588518731269e839860a367689d3d415c50c91b0e1ac28a27696afe58c93061d434b4a993b42c06b58d3b69c26c1ad4b12629a52c3d553252ad824c7348c0d68595b26227a5d87a88e99a49a76bb88eab64a49e8891533b462a5a2b629e5d8934444f4304ed11b2ec499ea13153cad94b28685846d232be226a98ad92d0b94c49a90b53c2045ca86262a59b2cc85c93115329e96a662788d85da8648c9488987a93d56c44c24c7350c1cd230a353d2d12d186998598a310e1b22ec7711b0c91b24651324c2e5110bb024cbb56d1b15b1ac2ed433d44f05da8658c3e4c397714328a564bba7a22694843a46ad9530f52263354f1450f93348c8b91b299846c187c9211622a52914f30429e94a0a252688828c127298889858a7a16298a420e54c5192a29d83b4c113d21a182a7854ac2948989331314f45d9f20c3304990c34642245d9a296834462a3a1512e452a76276618305292164f5314445444449d0f90bb2255b12627a1824f53113124aa896211b3042c521232769ea1112429e83153d1eaa882953d2a29889ea722524e44c5514944f42cc62aa29a854cf526a26c2648894a1ea4d5310f533454c98943475710ed27a27644c7a8874d450d21296335613646507d14625262873077344484439b204190a252459a22b21168e9b2044a7a4844ec8b364bb2942b62e28889ea36988ad90d4cca983e52d21a4c54526c25223a6c90a15948c3b491a76458a10d927229e458a5a6a4844d4aa8d68889d8d911a1b2ac8a7a9611658845a42598a79460d953c9b2e448c2cc408bb0b91cc3649d28a9d8af88e8bf53c4f55b46c4ec8d89d8b34f492aa611b12d4b3d4a7)))
(br 137
(k 9 18 0xcf2d613627a5daa60d6af98311c4ecbf0afa8a4d4a884d5ab0735ed3b2c610d13b6ac6b2a626a24c474498ca3d48b17a33d4b5fc5acc18bb53c11b57d3b2a660c4845ed5356c276ad961172a892d1154ec78898a8a2b68dabe4342c29d8bca8a1b2455352720eb2cc50a7aa98ee2a65f943135060a424a4a8a761160d69dad658422c22a9d9763ad5f2b62424d49493b0fe3ac4f45cd2507311511629a5a1211dd350a3116239291365daa6bf8869290772ec1dcd10f154c4ec4e553145434bdab6a7b6e1660b34f4194af9732ca9a86c8989211e25853d2b60ca94965094a6a68b1e049916328bd2cabda9609d2ec5848b1e2918a68a68adac24548117a5ec2e42e5152ca4b5350d925a4e8909e2a186c875a522e446c5d9a2a78988b29424b48a859477302a78595312724a49314f2a22369892d08b50ca597a86b2e1624744c565252176a782f5431792a22f51d1254540e69c8b29a29692954c2722528e9a219e9d9315ec54c9c8458d1564988a9a5248c56d3b2cc4e4b283653914f4658326216553ca993b4a45145152928654c53c94a724c4650a9966a88679450b93647697a09553c75850a7612aa983f9668aa6a2d62d64586c84d9353b48aaa62a6af84da5213625aa1ab606ca864595b48c2e6a29692c255454d5f46c564515512a625a4555b1169da4229e252a988aa6a5142b633c4e4a89761368aaa630d2d12d50c26a4b55108b4842ed3108b50c5445655b4e4bd43587)
(br 95
(k 9 18 0x86a72554b2aee9e89ea622ee56d1114516694911515292965458f11d2ccb7a3621a4c494ab21d69a84d54b5ac2369283ac7f14e5bd3d13630ead98b54c4949a91925216556d1b58c2e456cf515b4f4242ada629d84ed5b296918688529ca2e44449b4cc3d4988989a227a4c459a6a27a908d1a3228a2765148c8b0a628e84c53b4a4928598c34d54b13b0eeb580d614e3197b0ee2cd354ec7cac62b24a43953b2f62521e29da42ad810b4ed7925a2764a55518a9e8aa9253d5530bd4343449888e9452aa4eca99ca2a6276728bd4f458d3514b435335fc4ec4346309b16542c4842f5872727593b54c3ac2a65adb718cbd93b5bc5ec91b2e1ea4b425a75a3a25a24d352464ecb350c4ec75898841af68582e47897a2367aaa60772a64d4988a9a525eca70a310626d0b0f52c4d1051a7617b4ec9309320c24c8892d26c24d4b09346ce50858ee5eca98b2a527c84cc544eb1dc2d94b099a5a4d876ae62965ec934340b63d49323612614a8d8f51fc44496854a6a758304589269d849849a2254c9b2cd4f)
(br 89
(k 9 17 0xa686c8789450bd1b28d92d5352109ea364c511125272ac823675a424c52915127251466a9a2749c91928aa589ca5a1729e898a527c824a5ea968687a80cc773ad531310b9145204948f1484a9890a7a9d84eca714d13614e8e89e9192429dade1534ecad8a990d3ad7f0a75ec1869a8afa624b42c2a598b1d61729c97b21a4b51d65c3ac2c51919a1d67a9311862a6c589daf626a5643ad5320a8a89d97b58c4844eceb2f64347c95f2a658d5b0f50d94944352d22a4db0ea185389d85b049a7a5449c9450ee13116d3b24a4357756c58d8b48c19e9894513150c54450cf514b465350909d69681e2515774c475ab61ca4844b49088ca8a232c394e232b7878a6a9d8a1aa62f6242a58c389ca96a995b4942967883b8a74e452c9cb2e4ec2e57b4f428a50c3ad353b4a992d2b633d0d0a7092aa69c9192961ea9d85c4cd13b484a5a620d7aee5c424d214e4b7a7a0cd19e3ba1a13957c6445ea9a4344f54b26acba362a227656d8727a5bccb83453d24a4c456cf90d948486aee91ae61771464d93b10d16c3441026c88aa224b42344f26c1e4670ad9b228c8a8c520c4b436466a3627477096ab6c185e83c9b24585e236131364364bd2941828d88b0d9344f505ea6a2626084aa3617a869d61b21d68899a3f8758759021ca8e89b0989ca274cd094ae28d82a52914b4650d1291b226cf924c3644d4691722a62229d8f91623d48b0589722582589aa7620a8d8fa2962e65c85c93d4ec2e4f515314b1f41dcb920a8da3a0d91e43645888d8b92769e92922ca508893e2521e44b4a354c4448d12d2c4eb29d4f)
(br 83
(k 9 17 0x17b2be2164c45153b13665ca50d11592042769eaa665c21c498bd3c452c4da1a8e89d8bd25a18251478a421e218290aa62422f50d3ac42c26d310bd0e62426c92d4741261166ca3a4393b10d0bd2763652112154ceb61c26a26aac845535474d90ac93d1d66caa61d65e83953d24209f485194ecb904150d29441442d4317246c9194b4c44b48713158c4ccb08f12524349b172988c3aa648ca584f8b931e54d4509197243ab22522962522326093e9091b0bd1214349eaa67581dc62931286db85c8e54653b0e51f24e4a284c53b48457d1b1b754c4854b3d55b0a303ca229e8f10d922243a3a4c41b2989ea0ee4d88e88e9ea1425152511d50d5312911d1eaa9af66888884b49b1ea6892a1ea24aa98b12964f84a5532a44147a93107a9b2464948f11994c422c83286ac869c8b52c2e46c8f11a25453d4d44644a49d9352ca9884a44653b25a439252861829882153d17a5c88c93d26d1d045a7a20c4d94a27a7a9ca17b4f425a3653126c4d496898a7a5148294a27a12a21cbb3d42c4459727c8ac83c8a32f4a58688bd4145646907320a28ca108aab2136828ee0f94c48e98124c5652d4354f)
(k 8 15 0x48423ad65ecbf866a1654c0b91e4399161ac85b1609f5ac27d4b2a625a4848b30c5fc8703c54b48c22d0b53c1292f65157f21a54c18f4b47a95f11d1b13c4949e933162a69110a2b329997b4c44c4b8a36889652b242cd113d2ca514665332f672846d4d434434908aa9ea33292aa63b82c42c482b2e989451973349f17b13d0d94c424c8884f4d9345995c44b48884f54c0c54144f2524cd0d11120a4f46c9531944c44f49493313d2aa5d89e21a328b88aaa62414d91427ca9e0ad92d2ca9890d10d54c9ea9e485150a68d7a3a54c7a88ea7ab783185d9250bb4b5531531a245afe1ea4b4728f90c67aaa622c56ce54947cafe4349c84148aa724348cb5e10b27cad845afe5ed3161c1ca9893d0bb3ac99a9e1d61724f90d12d2723c43c46c91643422c4b49f3e4650409b213e7a92d2ca3951513311d5ac5ad215ed9750c9b))))))))
(br 171
(br 83
(br 117
(k 8 14 0x13924654c22c4153110513a9a95350c56d3b0d3a32a790d4d4a189da3a252918454b494509d28a5fa6a116a4843a868f86c8bd18a2b26a94517e29258a62c389a9534f41a25984d4d51b25d8525192c442cbd0b13141dcbf27a9685885cc988b34d48cab2246a488cb0654c5ccb92e53518a8183c535614464d10d52ccaf8a1aa65253d1350948ae5f84dab217e8ca1a22282aa213d50c41523081a865251925220650cbf14b1da4a50d0a2a522229892d276ad82ccbd9352924f52910d4b413e9a90d4654f12914504aa7abd88b4d410e3b86b1164f4d116640c2a50d47cc1)
(br 122
(k 7 12 0xc11de1ac27a259cac5877a9ea583044f9de13ea7a7602a8ef68cbfa763982745ca5e594a29630870b91ac27c8c8e69d82a52f23248c1ac8752d5b11d04fa9e9a88d15211a54ca2a3e29e47d19135246246a791938c2c44f91f29e1aa259de458464469aa18b12c2b97a57c3bcaf92d1165285289089093513d54d1f354870c5ab20ef4153b0ada76908aa90e4f97614548438d4920654c9b)
(br 92
(k 9 15 0xf921a1f298843a6a09091f4e58b13615f62c869354c4242779310b316f50d191434e53b22c29e9c94308748c274518bf4d44748fa4212922d3112111d4e42c29a89a83d9de9cab20e63149aa622524d8f215928aa19552b61f2a7a764bd8708aa9221d7d2b2166a995f4f453d3111d262a18858b9943564518bf4d447c98a4626a42cada5e1152c45f92f0474d928a7788a93550d3d4ed630aca6a2b29884c4b13bc98ad65cd3556447c870872fd4f15950c23e4c53518a91821d35286908465211452aa474ef4ec23aa795311d1f29d8325434845651f15526247d354f456c525194bd510b18a5a7626c5cd2f1ac15c9797e08c8f62ecbf1166a8214d1094a6a6a90e14329e9a88714313b52c6b25e4f83d89f10213e9a91113621d2130420452c28c979329a9211354c40753053513525e4c868a7aac8f9135132116408988f60f2ac97a102564b103d9de2428589b29414a132ac90a27c58a520971ec5190d29e2c24589b324e5)
(k 9 18 0x2464149795f09f53c13e4b54f3bc22d430b18f62ec27d4f4d43647898a14921a20ab99034bc4bd5912d444a19360ef3954b12911a42c6286a8b0a6227a2746a8bf242968ada5277a762b631487027471a0a1ca88871935454454d51513e422a9a9231394bc7ca1a1aa3e4f14c49118b1232424f421667a3e4bca50a553c4a49793627a9d89191f29e16229e9191f2b22fc732944a49b5449787c8a52324e93b61c27a2c4f92629681361eca52964bc48b16252a793b39426c27c5ac9b2eca598232256425252a7a2fc4352f0ef4ed6304bc94a7a11642d1f18a5290ea289a8a583156b62c4b14f2ec1ad631151cc1664983993e2c4678499aa4589490d0f6bd85db165ac3590b5444c4948949b24583548b6ac514a99294b453c53cbd3942fc21652c5753c9092f304564a192f58c7d1191213bca781cd3d26253c344d52453b11f286116c596b2960e620c3c54342c0e642c9f16620c3d94b53c1ecbb1630afa864bca5b1623e1b2a191653c4b050d511ca9e94f0f607c8e6a186a96677a7652853d832964bc554608365630bb54460a863953d0b9a9626aa192f27a6288c83c8ee5f84a48b0f1152bd89aaa60ee54c4590b176688789293e44142953d39422c60a068f90e28627233d5925a48427d2915319e9e92f26d1d))))
(br 59
(br 95
(k 8 14 0xbbaca5ccbb5645ad1d26a0574d4869d62b6b185dab278a224b44e4b5a3a23a9eaee4d54f05ad1d15d1308d1529c8f929238c5250d2ec4b4eb089890aa24b4bb1d6a28a782ba3e38d3548c1de2722429e8ae89aa61312744c49c92326a628909312464d4e352c2c21aa628628ef5144d4f117b454931a318a53c59877aee1de152588ae5d84b4d51210c5465450ef0572ed6156d3b03e9621f214a2755111a2e69a8829525d8908a4a467189d82b1ac464c51130f92424f4a98a4a5a1c69a97656c3589a9033ad1f21c15334449aa20f67290d09d22a2aa5c8b88f9354294f156c3c48298a1764544c4c513543489ae62960d62ed8b0a8ae2ad91338d2f)
(br 89
(k 7 14 0x36453c6ca5e53c9da7a242898898d93c4869262f64eca7a2a17d28a4354d10d4bc3446c9f21622e4758c535419ab093b17288ab61e21ca53cac92d25e9e889a2ae19394541753d2b62945f44b1d62b6a591105dab22624fa9e25e89b1609b4bc2c44bcbb11d3649684087f4551319ea9898862a9a21a4852327a4b44f5530f5242136868bb09b4642e2adac6316a5a5e4d4e3054d7b58c898eb1451e22f69c866a1a2b63ad2d27a246719535dd1f)
(k 9 18 0x1fc2e658d2f38ca58eb0e33bc53d0b10b4ec2622625442e54926c75a5e16529a98a9e2623153b246ad8136a886b2c4868b91c61512c44e8ad1826884c515272668498398b61263d84c57b38c7597a8983bc8ca2622647d1d06a9a2979c653c38c6aa261aa4449c93547cb905d0b12648893624223e2c447c9d3447194a0719aa4d4b92a4162409350b92942e49f1265689793121a4d43e438cb13945487295a1112e45893a15323e58a5a668988294d547c4549a89aa9e5c90d09b1392e45285499a434e30909ca09a26d0d44cc90e309f53c15c3ac8b10542c394a490e8f93b0870a94bca990d26cc509e8c590d2a638d511532a43fa26314858a59de1168f88f8c53acbd28c5644844c50528aad93d10b2b6435492a62724849893d15b0469820b95ed5148454a7628a2a2a6939434454544d14bc4bc545211154e46c8484a14f55344c484484a4b162b278889aa61a252490a8a2260a9484c58a2a92bb97b4c42b25cc2e4f95dc1775249095362d0b4f42e6439534d41ad0d47c0d14f48c9724bc35421a5252f244544a50d104b4349b26a9885e921246524f50989a20f62a24fa1a2a2152a69534844348d1364651338c62ca290d27a23aa984fa2611354c4f89b4b49a89e8b5a624d49691353c27c2b889889a8a4082c5511825c89e9191134c49d2a69d9de5d84c427a5c8a91ec544730734d4498b198b1622e48b10e2a22b2485392a65144752d10b4f421d352ed1f1362c61363344c56309b3d55b098ab662d732f642c5da5e18b3949ea964eccf)))
(br 75
(k 9 19 0x9e8a1822d293bd3b09f1de2923e4364ef21a45a6218650c2cd3b4d44a4f11354549787785c89d116276778e34c4a98bd93b1de9a92909d4bc166978948e354d1358c1864593116607b2743589e82f98645845a623bc59ac68f84d4868d11f25988b1de634454988a99452529d88c9112624a45aa3e2b69787c886a521f2588949a24441625987b13e9899a0f627c33c6b3c5632422a87685ea8a1a22b221640d534f47790d0a9a7aa4830d4527a22d2112116b40c59a628f84747ca7a08b4758317d414b896509f116ac8a9a16a182425f91d166a182624996f2a65f8cf0ef46459afe0ef2525f8b356c2cc6893117a23a57c4f85f89f15c3595b485134ec2f6206b58bf47c28a8faa627c59868d3b3bd350bf0a98c9345134bd510c92522325347794d152988c30935152923a26267894a4242c3bd3d0c31294c47784397e9aa9623a3365953108b136af84daa62428585653113e8c871877a164553550c22c24d3d28a4c43d8a2ab623a0d630d4542ca1885965116186c8885af69aa3e0bf3bc2fc6b0359622742fc932cc0ae7789f166ad89889ea424645bc324930934652915345415d5b44d3b13b0f642c54c54c7b44d2f39426a05b2049314b2767789d8b126a3d97e25e4d83f83d83d8fe5f86187b38c4a49b0bf47d5310b0470f68984a5133bc9f076a2621c20c2327188ca262388d30c38c9b22c4bc4bd2908ea7a4c40fc3589325e2f8a195b12c4a471986a58358a188c9132863597f5bcad84b4ec0cc8984713b0fc258c323e458978b126250c9b2ccc1)
(br 89
(k 0 0 0x0)
(br 43
(k 9 16 0x988a98909161064aa86274314315530fe1ec758718a142d1f09aa161fd031312a61167a98b186316438b922c3d91d2b2a987697230c4f50342c344a88830d67589cab68f9460618a95c4bd83fa424590d07f0be3142c294851a42618618bd20d5344c04e9825089112a458bd14b2d4484555292624f4b13bc54c18629a2612a4382c51317c3044a889952778778e627435817c27a261862a2275133bc7b05445f44ca30950b1172254469de38c1ac44c7a8870d62545c9c63bca91131de2260fe588be13b3bc718d6509165d82f8ef022c868be2a2779763951310638c930eb0989d642ca5b2e21c52cad90b10e9084a4e50b91527a890b0a3444a48a8544d1252358a59434843050d04a4c517a4588697629b2e8989185d85c9ca1ca2f4831a28993153c226262628f509888e53cb913530c8b2b6286072a26cb91653d4b14332e2623d54f15129e898a7844ca111c359110472a63e8889724597626a859c60c1116908f90c31774a54b05ca424a513094a260459c6a598698824296a863989892926a4b44187315b44c8594b116a78909a328644cad84a4b0a26226ad84d440a42a189aa62226ac87aa223581d8b08d649a767793e075a6a0eb1acad93b07f54d5115126a4eca98c53949694611130c20c6283d8fe4c88192623e26a819465a8498bb3bc21c2a27792226426228a779222068e9260bb3041ea5daa21cc618e51531ec7f2c41fc438234bb3044191f0408469766081e48120d7b05c9468181ec871067285d8833bc1ed2d2a41d6398819461fc418930c50a31c45487f0ec4c4978d62964ecef0498763bcbb274bf)
(k 9 17 0x4f8a984b4d10f10c92b223a4240c9b0969364f84589f1ac2724b49b17d43018a8ea324da9e1ea24c2863f890ab609d4f46a926818629762e650c54450c969354f4a487d18a5daa65f8a192325215b4bc91b1e1763d4554bf14609e61a6a29623248491a86292a79160c35ec48c8b0c3464e50518892720b13d49e8a311c2ec7d17f285212524bd530908b91a2a194f05c8d119a314475249f38c4f49688c90523a5d85d83b2fc38c28c38c9530c3589688b286286a99760d517c9314527a23a324aca864d89e83e94314a14a3faa65fa421161fc18a5f9261ec3589087f30c2fc314a30bf1fd5312d26ce51192522521ad2106b2ec484e3072a5238cd114318aa98688bb53c9f44c1720d112a9e890a5aa9822d215c4475490a1aa67c845a6a5d8609512a49a8ad30e1f2a897658c26a5d9532744187a87a8be44c8b1ca17e4988e99ebd85f8d52a681862c8190b17c2e48312d14d5c442c5da7a40c9aaa65186096b0a315a13a4a971090a6aa991610b484811190d54d50312921640c54c4e9767c82b44e8b91194a48b27a40ce530d1f))))))
(br 83
(br 195
(br 117
(k 8 15 0x1212922fc98890ab248462916116a8845a92252bd8a49668f9534ec31e2522c54925a8f94512954c46423427d0b484a99034ed5b17b48c1214ed311594b55f1532062fc20a4449a97a17e4c8930bf234544a2b062b88c860a62af89a88c8b7a6ad395f13523296ab20b3116a489daa640cb10a9a6a4ec9484d9194b44450513b1714c4b105cc574d58327d4f12d26209f232b482c56915c54c8c90d545590bd2628289897e0ad1cc5cc688ae1a2258b316217a6a822d35162354b917e0d90d63b49f09f1d422c570458ae5e8a996260a4224218245868858a324f8908d154c5850321d43)
(br 122
(k 7 13 0x27248c4395f0bd90e5449687ca724d55917e5d82fcbb12d4f057d4910e918464af96228a82a9e12321c3bd6b0b157d5b46c08756c36476a369c88d92151453d3554c2fc2fc8aaaa2e623d192620a91a6a48bca322fa98ab62b223d491768c8bf0bb234454d31514d43b46ca0aa78b49392421ca485450698ae0d6438b331eb78ac89c9f234456d21090a6a34c3b0672ccd547d3b06caa62b624d5f2624d8c591b1194ed2f)
(br 92
(k 9 17 0x53c1432a69c8a195f4c51d1191b29d88ea4a13953c9daaa12947c464bd514b10b1a6a24aa9846d390b1a162925da6aa78a181dda32f68fa762d61aa9da6223e4ec4ed8f2a6525292fc464524e30859514c44749b28aa182f6a1a325153b4bc4a42951d0ada8a4bc4bd4314954c4bc3645ea864451d12c20623a85a8646c50d2f14354c5155b23e3981b28e90b50cad90e26226250ca4a2a3425a4ada3e4742b68c95308b57d454ed2106aa524e47c90b153067aa64d88e90d24a9c8f905da4a8a919068a728f8818d922a98840ca9881a429291f42c2163c87690b23e3648711f2ec5fa6aa18a28545432725248694526a458548ef26ab1821d432b65da461154c49493134e8192330a3e486821d734d44c529222a896f08e9de17b1e44399b4d46989b4e454d4953c136545431492422ece32169784554f15215b4c4d313128a8594316f15b5f46a8e50ceade9a85991f2fea2827d450994d54315f4c5194ed59)
(br 142
(k 9 15 0x524a982ed452c68f807747cbf11b4c53b1de38c7d02c68d8fa778e30a29294ed1f12c20a2fd3b2a63bcaf92f16338c731032f654c679360b122c22c7308d2ec40d0b1534ec22c3993b33c22cb118a6bc7325e2629d89d93e2b22fc97ac626a22c9d99e090896c593b48c7d0e322a42c678679b22c24bd0326d4305711b0c515c588f22b221a828c61b2688608c51624ec9f09f2ec3bc54d650c12f613e5d90b5645181ec5db4e5f9830a89b282817a45b165ec5950b1764ed5f1f43b430440a0a26250d5912d57c9b53c418932f64f95f2f4d941442d210e323e588bf1cc53d1b09f1431ccbb05f9352be4c54f23e3d857d4315f53c09cbf12c9781e4bd13111650cb12361ecc183198f2fc97ac62e650d3b12f10553c4c4978cf50c9b294162719b22144852d1263e481a860a91ca34481a4aa78788e50bb38c8da5e4ec26a52481a865bcb9896ad62869d8859731734eca1a9e1a271a320d1216a192310b0f648d4f3bc51422cbd8bb206a796b0a2a0a2fcb7a762323c5431431514ecd547c87)
(k 8 15 0x414908828588e64ec50cbf1514bc4549d8a8a0aa4871973544cf93b56c4ecbf25e1761513e4b4a164ed4329457c57d2f26d3107b18a22c870c50488e624210b4847317ea1882a769884c90e2b64d854485a864ecb9a5eb682944bc5293517ea18a187cb222c55116552425ea19369898358c26438c9791f0731b212d4304b1432be56d230d147c58d2f29419ea195b26c2953b4c443ab215911111142c54523276be827d0509f2a240cb12b2b285f9594d4564828458b121625a5d93e3165f94a26a17d4ec85a0a20a42ca510b28c58abe1055a4728b28b157c5cca490325aac9369883b88b21d4f04591521626c53d1f414136b9a5e31e50c9797e2b64bd211250bd38c48cef1234c42c42ecbd50c54c9793625a3bc930bf53c26c5453129eb98a792f59404b242c7ab6116a194f47ca50969de0ee3bc45a3e1f242878a4a438908c54ed45)))))
(br 211
(br 119
(k 9 19 0x968d825916c593d0c5916b1a4621c3160f662c5da3a3d51f2c6a98439360c90b92c46b0a51729e849a3607b14658417a51ad623a4c47a9620d6b1896c585c90b08f92d564a49450c954cbb0f52a68d93113d2b2af89eac6398358a99ea0b15551d11d1f44a90d0b9159172588c94c45181ac98abe9e8608f54149b4cc17957c57d932f616657d634f41622fc23ac8adea49050f548417223cc281d98ab78b1b460acade7a860972358b191b2cc15d931215ed3d6bc5843761ad6f5645244f58f58cd196b17957d19068d3d58c5455f2b25ad31023c9312e9e9050e611e5543997a21c484c911a18c4b86491624c23c7b4f468cbda62298474989ea4a43e42943c89d364588c11210c11e4b911d2453d2cc2529e87a9661668e87a9622fc82864a4212643858a62a483986c98a0bf2648c959242242648b12e42c4398934c46b5fc5142a6c79932feb48544a9b4656413cb30d6b689e83985354c3769e9055445a52105987b0ec29ab211614c87088a7a474c28ac8b120aa48499ea35ade0d62ed6b47d3b16b15f1910f521c2319124c21c3d92a0f5554555530932cc524a998a2c698a7a8d88b09312d131525931314449b0a307311d14a3d846149222989268584b49893362c1ed0b40c2845bd7910504d4a99722caf2172414c515f4c4530bb2a22a68d9660930e622d7f68cc996b4ed4f)
(br 113
(k 7 15 0x54ab246415146c2950b53c99822d4f0a558cbd98b52c52cb90a4b1697a6213d14912d4b07f54d8b0e610e27c46a9ea884395302353d350a796b1fd310b4a9e858979490d117a0fe59a7a292868a894926a4bd3111117a3648d58c2a29994b4651d097a3a4342f64bd8f1515ad3109884624d4f26c12d36498952394468262c589646c9188d9534bd2104396352c4ccbb0609162ed4f4d452d190e526cf5)
(br 143
(k 8 13 0x8d8b952462872a8a54469ade68d3b2062cc5c42cc4ed6f5a4b283553b564312b49551aa4cd5103d4bb4cd6b5ec13d5444f4998964b51d13d3d4594bc9692daa283248b3461162986297b21634c730f618a13cb34ec5148583d88b4ec4742ecf50ec4190e1e23122e454a4214a9489a89eaa25ac9489ea228e8a293d2a217e1a668a6aac85488d0bb34cf50531692cd3b67d53032462cbd22cc18a62365ac5d8c48b10eb4d421c7f2d6162699161d8871d628c69b165acc58b122c398d31261d8c1a1664c3da062363ac5648b10321c8313b2cd4f)
(k 9 17 0x17b4ec1ad6310626c0a61ad3b1a310e1cc4da3a3183ac5c8d626d0309d8a620c4daa61ea8d881a96629d617a688c909f10b40cb91032fc79068903474ac8b913643829259a962364d90b2c42a69c94926a26d0511d11e0a5474b34ec52859a362ed530b32e44d446cc09664b4eb11d1514445bcaf9664b4499161162a67583157f4ed030d111640c9b4f407d4747589b40c5e4a58a48e52764793e2066284d53b13b474c99831353ac8196323659a3228aa59051393ac8c8b2a3a5e8c09422b296882a9213e2cc4889b24c5c82d68c8b5a727588b13681a1a176206758b789a93eb7834ca154c4ed5f0a9232b587d6ec3b0eb04f8fe34c3b13d18c45aaa06991e11ebf84faaa9d882a362067594b14c2a68d88b20c232a893513b26aaf88c9390934d4d922a236276afa7a1d620a9a93e599eaa7852c1d6418b15ac9f19b2cc645a309b16668d93049a96216d18b8a7ab1827d6b40c1034f48294b14c56429294b125c45f4c51634d452c49abe2924d53b2cc5ac83136bf810612635afe26c4f17f18c1263588308353c4da065f92f4c411616b2e45ad311ea2d675875a1a8195f0418f62ec499030a64f84f90326c52c272a5a3248c465032363d457d3127a59a9ecb8444a9a5225254d3d25a0bd2929e84d88ea1625a758f554c988414d114b434469110bb3d410b5c5694c49f0a498a62411a7a8d11f2a896626213e494969d613d54427cc522c0ec870c62a22a24582e48b13e62a9634c564828870c64349e93681a9e4bd8b))))
(br 117
(k 8 17 0x13921aa593d25a4d491abe2722de458599820ce1ac909510af8d6b992d27c2584693513e484bd8ae12327c08e4f85e8b124222a22c9f15c2422e48293e264588d613e22a8e9661664b44b57dab206a184944191a2c486a064a48d92d18368c4145891624c5ad432be2b89a9661624e42c52926a0f24d4a889c8eeac88892a1232544d49ca322c4c1169222968305114149f53c11d23249573111232434b28aca42ad82cc4fa924852952c96852d314d58f)
(br 122
(k 7 11 0x8d93d57c63d391233bd4b2661331231dead976266242afa363982b65997b2be1cc4b4bc23623638d2f67c5f0ada462b699877a36b18a484855b4bc41456d2f097a724faaa2725247d09d1c69884bc77ab624d1b26c2cc1dcbb0599624151b0458459de2595b16b2be8d9031762b83988b27d4f)
(k 9 17 0x9492526a4641dec5894ac6a58afa464e457c4cd5b4f4206928b18734d491a8607b2464f45717e2c44cc4649290d57c57d391152be2cd351dc4449482329a9232223c92952c0f25e8d92520f2888728c15255927d4f0c5af6316c78bd90d26c1cd0313d23259a5e01cca550ca599e16305f62c6a8b112c85a961cc4d94a049a524449b0949362b28293e52d3363c50c27c3c55b21a3bc9b18162c4851b246162a585294358d5f0588b8a7a2c4f920a2969a94a3b94910d24c564b4896a222d24450513521aa58222608c526c3e9ca4f886a0615d4f10b26631e8896507350c5654f1434d44d42ec354c1564445051624f8a5878a86678a5845ac613ea78cf48c454b284da0a5244150d1f20e62ca455634d43e4888ef26a9e8b157c9114b14329e2b9231231f24d46c97357c29e9aa2229e2964d4cf40c1111e54b08c9111e41e49b0e6ac8588d64849f1592525ac12d4b26a12952cafac614b2fc22cb148d8f2e40555495f55104157b5252104d84d9922e5490e54f56909b1720c926ca891b1dc4349f4e459ab605f49f126ad8b2ae6b490309b081936b495110d24c21a39ab612d7b50c122868a197317d4b4bd310e318f2d627d5507b5441cd5f08b17346c5d82724ccef62c4b48c262b9812d6338d4b04f839916b5867a9642c5d821a2592d0e6af90362d431050ae2c6458bb2966bc0f25d98320a52c4593e0962ec8d9661168184f85247d13e4348d8ee40c3983c9032e42c45f87d15c7b0d521a38c3644c46aabe27c7d04f8fa3642b8d21160b346d5f17e42c9111b21639926a7852d432e69784f4b1ab22e63bc86aa25248d84bc9f17b33c4bc9311621a81a861595ac85a9e19e53d5f26d1d)))))
(br 75
(br 203
(k 9 18 0x26da31d619e19e5e91640c5989a83ad354849f16510b09b33c7789e9669894356c222599494a415c19eb5ade56d130cf0898eb0275153ad355bc8183985e95922c5984d5313ac4d5035a42cc4d93d26ab1a86af85f9190b925246cada7a3bc1de94a4a38c898778af91d2264a4334ef4f41664a53d2fc928e34842f692892a0610657c9f50c2525982cc718588bd3bc495495dc67b2209497e56d91216242718719dec786191319e1161865995b1293ac5acbf1dec78494bf1292ccc584a44b29aadaeebd842ce30ef5dc7593e15b27cc78ef226af823aa49c657c4e8bd4353102d442c9497e27c71b1e57c67ac63645084193e12a3296d38ca195f0b31c627d6f18f1665f9862623d4669de12115c6c9292ca0c32cd5f09327c1acbd99e89863ca1b322be899d69aa9602e4eb5ed032e611b1b2a586ca8612c316819d65987714305bd7b5cc8d9661dc5ecb989d40c9b07591b524868930963161515ec9b1d617e3984d9663b8a893ead8ad96f2f626a4f89a9662365441ed7b3942f4b9a1a89a5e03991642c8999e3ac1065e9862cd1f09b2862061a22c65e8cd3bc544e305747ca3103015cb940c868a91ac858c30f62b64d8a49351a23d45e90318c15cb189b3bcbf0e310605cab22c4e32161dead8778b1544a18e62166193e0570ee4bcbf46d33)
(k 9 16 0xa8a621514c41728e95f0934453d52c334434eb4a44444951b1b24a55302e4d927aad8ed2529784c55b2de4a53b094a7623a4a49893b13123a49aa22a41269da321822063593b0f6998858a2a062921ac49a5e4a44653b1290eb27697966276a9ab61522a6a88a9a76b997e11121aad83d9195241dc59a3622c858a9a3a90aa24a48c8949ca9e90d18910518b4753d0c34a549121061a423f91910d2a422d7b13e98868a6642d4b38c434ad9252425142a456d594c4cf1dc318a497e40c15b2fd2513343553058ab6598ad8a88a92422cc770c640d2f26c3d4948928729994a48ca8a1623544e8589c61161ed7b21a2524f90b4c416298835a5212124c4a56f262598a88b34741ec24ca8a522f290849a622521263596f2cc274732fd3b0a49da4744750513b44486915145495530b11323544f4cd0b12f51b3bc2b211a9e9160cd4f42fd1d42c3351b1511292428598b1dea28aa898a8a1194c4524b353417e2cd450b34c4524eb4a55b07891b14654c770a514654c6183b97e2a629a160d6458b3049b2212cef053129189544499630935541daa989659af69d84ec1fc7b5442f460ada46c21a3e4710fe2a24696d1491f2435190a921a1ecbf1dc1ad034cd1f))
(br 67
(br 195
(k 9 19 0x92842c778f554d1b03d4484d90d9345390629395452d1551ea31433cd90c32853554d130c59468f894847d293ac2f68f91925aac8f5077a46072a5251a3ea691309b176292246908ee226a98929a217654d291f227c2a69689f3bd4511905da362fcf50ef0b93d45eccd09333ca28bb47c1de91a262265644a4ef54d3956c394948f52323e40e33bd4d0ef3e52d20611e3127191b0ef54c48c46c8a877a5a5eccd12d565291812a2828a992320a20a668bb5154909f15b3bc8f8bd91f2fc818d311f524a33bc818f956c498ad9a62b64f99b16c13ebd91625217228ce31263e4819362a623e7c913153524bb0b89292fc3e4bb46d390bb1630bb5ec319531ea2a28197e0f628c5f9de06ca3e3446297689a6aa78b185d84b5131ea5f889aaa525530a2a2640ca49362c654c5f81a25daa6464858ee71a5e2f605daa6b99ea04fade2fcf5216a784848c8c52fd5b09316f1267295b0e554c54856cbf48423ca307733c17e548772ec23a0d62b63b8fa5d9a28982ec8999e23c26a5d85d95546c1a220a9a976a28344bb162788ee1355147889a8f13441e5210f13e4554a7a362422a27c85ca6a0f65487603b5ece52fc22c22d211f26182423bb4663ca347d3b08316f22a42c6311617e3222fc8292f5245eccf08b2b66995223238c46535075a6a26c719b24f832471a9225e4d4d954c1868c83545149b1724f84daa67a84da2618627ce30cf5fc30c30ce312634c8f09312a0fe38d531525f80b927c4738c186238d326c8b08b47d2105d8b90eb20c9f22656c8f8a985d9051c64f91923c13e8589695b54c8292f26c20cd301e44726ccf01627aab6a990b23e5f9a217e11e12d54cbf136a8811c9b33c8591f1167c854ca78ad91e4f91f067049a162d849a761925846b15b26c464eb2fc67a0613e2d611f4d4c309cad65f8d61720794844852d27c47c969f2242928931352fd0b038d2327c8584853530c8b3bd43)
(br 119
(k 8 14 0x2d69493922d4f03d86b4a55b07b54c272668215295154b0948b5344444a489ca3e23e9e9722522168e98a14b394cd28c0cd28a3f90b1264f54f2b64d856d1f2c642c8d89b29e9684a44992d53c2c456d4f2f69e849a4658c4a48daa6698a5945053cb95252910b4f4b182e488a52ad826d391114a5530a48f69192d2fc31456c548548f62743984c8d618a2c4948aa95a2944e9260b61da3d86b42cbf11e14f0d64587b27c8fa7613d071a4262ca89194e54b14b28a28ab5a5258c9682992d0568a68589491913d4846b05aa7a5149c9292324851f4ecc3)
(k 9 17 0x52d5b12340c4a5530a4ab6978264b91512b42e625ec59f2358ada169d9632f652c2b2858bb54c8f0d32a612d3447ca16aa8a895b394324c54f434ca9869ab613b1724e51d2b648492aa24bc3b4a93d409940d7918a2e468c8594b5fc25eadb168c84a48c823d3d1533d5211393e41a23b9491f20815249f4bd5b26c4e494862a8a13d55462a3a4b42161a67a9a212d3d4929ca27a46c949f247840ca313e418474ac93d26d1909c97652c9d8a98969530f91a29491e21668d554f44457b11540c12d2eca92161a2a88e549442c204818e51f4474934641dcc52fd4f14923225e8e83d5492325486894b5ec6442a2304774bc3d51b2f627c27c8b09f48d211492425147a8518bf29e9eaa6292216a291d11130c4bcf503152f525191491290c547452aca54c7a8a12469e9ca7189094d0b6a727c8e516f172a484847751451503048472aa246c66a7a2a22de30472a7a8e86290b4b43344451d5340b640d0b0a92425d87311646c2a4cf15130d4554c314474618cd246a49395ac334146a992d1166882d9f21492a452446d393e42167c8954f4bb10b07722ce5206a782e5491534f4a28cf186b181dca92162164988f0bb2165cc1d85322c3c48585f15148418a2f95b394479462422a2a98c521623242cf930c2ed7b0a91210e52f6484f10e55147717b54cbf4ed1f)))
(br 119
(k 8 15 0x246988ada9e17a3154b0d54e417c3993915b53cb925a2462b6a795323e1ecd305197a3048304b2961cc8b056c7328c8f0a7a7228a544b594b0e358c1b2ad87f0f624d4f4c431452a5a4f824c39921544162314244bd24cd32169d83354f0a291b4c49092527254cb111b2e4649362a64849e8a89111455242e5590b94e423a4b5592d6ac90d2362b2ada623c813a5890d4c49512d28cc187a9451554745c88e98a9ea9e0b94e43d55314d4c447452a8a8f87a91114547c3d452a362624853d0a54b44e4968a8a0a4851d4ecbb020c889c624285838d234f54b14b56c5842046a88c931274934ec435530c52b6126588888528b147492898ab65d8ad8589312ed1515115128a988a293a4ed0b53cbf)
(br 113
(k 8 17 0x4cc8c872899a7a2f6598d147d5321a484a48244b314627d4b4740a49668ea9623a545634bc09f2ec5c8a5825953244b31468e8a94e41335649e94d2aa524a9a3a4d84cd250e506ca7a1b24cd1f54c4e497a1a8e94a15b4bc5b54b2a624a24aa4a6647c52468921121394aca7a66848c232544b34bcb1a922969e8a584da7a050966a589f14626c5b5494bd210d9272a985484f8bf3942b6a889f54d333d41394347895209798246ca913e908488f10829a2528a49723249092f544324294f1314484a492f26c4850b11d27a4cd19514162a489795b26c26c56c415512c626d492cc5242924888b19a2945249b13a8295210524a4448a91d0b13d5492f40bf20a564a948cb289f082952b685caa20a956c58c7b116bd84bc9f46418a3045c82e992999367287a8b909329aad8c923242c52ca90a8a5e4d8ada462f627c91ad6908a68ada460f128ab1a5e0b32446685e94a27d4b43531)
(br 143
(k 9 16 0x1ac6285f9e29d890a1617e6a90d0cd46c9313b3ac294498399d63f8ad88d866a42354869260932f48f06b2e4d304993123a2e41ca54c91152588eb2fc678f619a13113d13a5c94542c2a47b09c94a759332fc679060f519e499162421aa5654510d5345154f12d52423d390c51214445155346c4448b0f11aa53c475392922c69e8acaa6bd84848889cab24b55b3ac3c49089eaa6242415490f14649ca765982e8699514444448293211134c969023240d65c88b0b942c75b3213d54c75842d31272a793362c3ac22cbd3c42a225a4ed530ccc594a17256c54c52a763ac7b15b11d42c759260f94f4544f11514c43ad2d13d2769087594f2769c9aa518544f92724b45457b2924342b27aa727c8eb29e484a4891a5a292a6ab613156cbdad6151564a4896a3aa9854cd115b5248689e95353c0fea98d348485a8a0730d11527aaa65245288e9721ea4745c9f24353312118208b61c4848e905304a908b42c42c9d05f87d54c6a89e9e2a88484498568d8a498a242524d34ecbb)
(br 95
(k 8 16 0x35a76589255448a8b29761a31669d85d94a32488a7a56426252c6b58c484585490f152c9283c4c59636453142c54485ad62164ed5310b2962ca9d898a0a2a24c48685c90d52ca9a3a29254cb2a22998358bb07a97651485926544a492d1ea5d8c50b2a8a2e54b0f11729795312c4bc4bc4b33448c528a99724bc668e618a4c41589e9a61668c88c8d33d53b12d12f4949c9452a60a54bca9a7a4eceb56c56c52cb18eb4f452d2f0bc869aaa4c45986498a9ea7614b5446295b1d6928a5a1ab98a2872a2a1494f4a590b1532069993b47447452a5a12d2a27c9112724cc8c856881454f51151934f462a4618a5ec8c86298742c314a4aa229672a4a28a12d28a7c8b5a16cc97b0d55c452c9d9ca28a42ccc849ac281a622a223a5d9154354f)
(br 89
(k 9 17 0x1192729e875939086a3a989215444f4272758cf545251711f21114f55309eaa6465912c620a86a3621aaf829462a6218a4653d4ec46c5d93b2724352f0bb01225d8a54c45c85da4aa88c58914f55f25e58d231191762363d44e519149494b10988fe5188da0a17a4b4cc83e4919766897b0b109d24ce507f126a483c54931423a46cbb54d3d0f913d1e21f28d8fe4b4a495313d29256427aacaa65d9b2a786a8a54644e8c11221c4468d513b0f51724e84e9361366085e922a896213a13a688d605b0911ac28aa789ea364d9623ac7f0a7ab26683c46a87aa365892629e5442a4494a29492e45284e9ea9185253124a4349da5e046a7226d210f541414a6a8934f497a36136136a8a5a5d88d88288691146caca622729e89ca4a22296826d1b1723d52f10d54c9d99e08f13a3c53119a4bc7589c8a7a3654892a5a1d63d4488cd4f4244668979d63885452f27229292897a5a484a98a78a98f92229ca364d85e911464d905ca625149d89892513b4649792d5241aa98a0a2624445c93b39449496aa619a4150d3155b)
(k 8 15 0x24a4448a8a98a9123222689ea1521725e92d12d54ca313d28a23648c968d513d234f513324c5c9f21262ecd310b1a6728548d34342e415c3d8548a2a32999620f634c8ca2a19a498989193641ea4a8a30a92c4869761051cc698bb3149f29a88888a7a22a7a88aa9254c54d2d15304fa5a5450329213e72a4a2223d51904647aaa29083d4b93444e8909e27a933232484aa9632724b4f94bc4544bc4bc62a9a988eb19a54d0d1392625248c90d3224f482a8a19a14a5c8988a53142742745c96211e8a8c532423a5892d133464d30750953644ccc51314142725c85c8d149456ca2a625893e19a3e48c93d24c2626888e8b294525a989f2494bb0ad915564629054354f052ae22222c52114d394b294f069962057cb1534a7a624bcaa9764644c4b93e433c4bcbb4351b26c146508c1111314868564889822e43e53d53c27a4992146c83)))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 0 238 (0x20000000000000000000000001000200c000000000000000000000000001, 0x80e0090000000000000000000000000000) :=
(br 139
(br 137
(br 144
(k 8 15 0x4dc2da509553240f2ad972564648b956cab92313f25a4d49e8a52fc48c57d3d5bc9b97615b2ec7892617e2daa694b0cbab69a8554bf246126a5a7a1769ba5226e26e15e0c922cad89c9ca58ada468ab9de0aaaae9493f1e2498458bb2dd1f02dd3d25a27c3256d54c2a69e93953426d4126a49c17b555412525b423e9c929534968608a116e2aa969754f5570b69365ad3738c5a457d3714d2c29f89ba521829e9da0af5049c9370c597647c618d70d72dc3bc5c8b72cd3d07792616aaf96d4b4584af9414d4d9)
(br 150
(k 8 17 0xb130c628bd1a2262608b28a5ab22969ba3207198a594b11829c84e9922a64dc2d69ba522521c661ade24c4a4bb13f282ad84d8bf3b42ec26c5d9c627ead8930c13b45b5a45844a4b088cade9e8948ef16e52c932dc3589318627a5f85b0f61824589b38c4f491976131464948b12daad8b495917a464ed14b1de2dc2d87795e21c2e6a58be26c4a427ce313656c8307b162504b297e62aae1320b12a6acab618a12a3449d1374653d0a113214a2b64c8f61064d852c7b1365883d9262b62fcbb4a412a11e5eab208f2c5193b4b515f15316e4653d0b0a960b72c2344b6aae4989b18756c5d8a5aa69489596127a2524d9193b4eb1190c32d44d45d8ef1ae5283148b2744642c4bb23c18a458731352644e87889d25413a4a90607b2f48f03c91e4d4529765785a89913a176528b124c4f49b8628f156c27a629354a4b30c51661323b81ac9d1f457c5945d95b48c9315b10e38c5d94a0d622c832dcd9)
(k 9 16 0x169304304ba99a05d1352d4b336458415b4a45f98a5bc2fc4581ad971164f9da3652b3c4464629294dc49456c4dd0126c1d65a49b3345a85a48f93d30447ccd09b0eb24c3c51f1232ed7b15923e5a96e059a7a4dc8f835a4a2ecb73642b67884d93227a5c8c906048b2b61ad3d15f2ecd93142ecb7847ccd176868a5a6e0d65a82cc2d46b274d90409b21b24eac208b2ca6c8bb2e5354fc0eb4c45d89e9313145955f0c126c47d234fc4f52b0f14a55714b1350c54c44acf156c8f849a52728b68ab9312b2629191292ca1729f8abad654c564b7a6e9e81729e8d61fc4982bd3d1b2b78b2ada1652dc4f4c54a480a962de34a5f454cc5173615572824fc3153716d58c4ac948ef2da24d4b4344a49e8bb2621fca58eb2dc2dc9565c16e9496a2ea1c6b2848a028c830d650aa26e58ccd11f5d478ada1822d4ef0ef1c64a4e508b19a0b13945d8cd55c2846684d9ca3f8ab84a49f09f5bc7f30430424c4f8529662c84589f5c41867192a27a38cbd16323c910b91421f448834a1a254b53154d13f0d92daa5a6a17609f2e4c50718b916f4acc517b26cf10b117a25278b1212b35c5ec5e8fe16e4a8f20e35bc8f9291727782f4c55b42d49fa6a16538c3bc8f96213214a588c94a423c7885d9c64a4c53942543e84a47326e3c42dce3564264719721c69a982aaa721ea4d44c4ed27218655c2569c8e51e22be1fc9b13938cc51a212338cbb1693b44d44d4951a26caca1ca0bb38cb5841936345392964d52905aa824fc275350a099ab48d91551554a53940527)))
(br 102
(br 113
(k 8 17 0x13914127a56c86aae27a1dc4f85c9292d24ba664849285c8b105ca3e1f45089992123cab1291ea949624e42ac990b12942acc909f2e49b11b1ca5f84c4b11722fc630ab19211b4f48d1c426c2eaa4a364b49c966b68b6826d6d13a3049c9562fc5985b4ab13e2cd1509b4847f0509722941f4c10a50f50a55b4a130c434bf16309c92d5b55726e5985cd572d298a6a09294a166588b611e2525985657b08b595250814cc8085c84093a29426c9111610a1b48f07115c10a609392ca3fa621571ac55c7f4acab1730b6a62a3a469382924dae61369b84e4a509b1225887f2cc49853426d334dc96843a464f88d8a52fcc5)
(br 143
(k 7 14 0x5a53327445a6e394b1a9a2724f4a4aae1725249ea2a282a98728ad95e90890a5227e5ec4fc9ca7a56c9c93f4549987c899aa6989561565348aac63162e6bd91616928e5057b2669596e1574fc4ad4d02ad6d5bca39635cc27eb49312da5355b29210d5a494aca16d5bc5bd5b5044fcb1a6e9a899899a5627248c4e57322cc509313917c0ca16924cb98973445f2ac1332c6688812ac6b0aca66266a9a5628e5f8b992b1dcd3)
(br 107
(k 9 17 0x5b47c89c89ea5a4c49290d5944349e8c0a6ea085ca5626e595690b99474c42caa38d94dc364bd98b4945947ca562de11e558b94f44944fd372621753652b17b3169ea82af82ad3309babe1a657d6f2c49488a8f527a808c698a26a3145a5155ac4544947a9292c449cc1a0231a5d4c513327e18a8da7ab284d8d301f4b13d4949012ac5d5370d31dc5d49a81ad1b4557358d4916f06d102a3851c9b116628908d318a3f896a521694dc9891b17549d010204c516e34caf84097e4d8eb0af8ee18c4f4734ac27a5895699849cab13d156af9010b315698855a4a27a9b9b2a98a484e56d0329f23d431549644315374cca385a47a9024d52913124c26651c67d8b2529593736446c4dc3d5334c4b69494044e4648f9049cf54cc80a92156498c50524b11f2998752ca958b693126e6caea4845ac2d459a6e54c1b24a94908f1567ca6640c36457cb9aee9f87c877236c6826cab2462eaaf8af96e14a6983488d162628588c54dc314b54e45b45b55f4853d5342661ac3b93616f23c5ca2a1369e9211294b47a96227a8aada13646c1f23249b292afa0213d2acd90af1922e44ccf91154a4a48aa2362364689ea424fd8908a93648471055099aea0f2b4abe40c908fe0ab17e9992529a40c2e455a2a4857b0b926e454498baa6258d351331814a49684ac86b02a098b12358c9b9350772529e85589b12924c5c8b107f295312dc58c5c89909f4a4968d93155b)
(br 149
(k 9 18 0xb91022b634d3346c5c87f2c42c5471152ae9483c87f13922a39868a7a1622682c5694a42c4612842a62668d8558fe98850a524dd010949022662fa4a57b0b9252b284ccf92ac1cd5b4c44393a0fe2625b53328e4a50d0751322925888099202f0fe8aa72139404b6a6e10e4e8a493722a948fa13a20256c49c7f65c1fd3d07f4541fcb12cc25c3f88b3642523f8b313e0fe2b8af09489f26c4cc9c8fe49c5b15b21cc50c3296454628618eb16e5988d97b26c364938c315b234274c50af34c5715313d4549c8c3a6e18a56d0d1fc25c26cd309915e1024f94214261857d5316e1629b8ac89f1623649d09f2e47d09d0b95b50d0b91862942e4d3315331dc26630cc510d5ecad899abe2be1025b894a6a2526281d50105f0c64e87f18a4da621570c31362ad332743f852a02122628ad96613a5cada5f846c5a5332dc62834d9713eb589987c8d921a4e5752d2af85d55f55c2acaf8d318a5942c42ac9b8b12dc698c521a968e50c51732deba92d27a614b28629ca9c85589f2522dcbe95f455591692924cc2cc5ba367a86c89893a315350d910d2525b85984a898a6a434b72742365b9292c4eb0728fe19227c948d117221a5f8b327423655a021862ccd90b32522fcc50ab22a1562cd1b0635bc595370b33d4728594751ea394d118a29294962b6852d8b2023642dc5593a1565c91b11b1152e54749c6b)
(k 9 18 0xa982bea9a621721dca1098abe8d826280abe8686615f0e65887f13a16c2c4af23c0d680846d5f2c44e8868b6d78408730d643446c7702d95e4789d1724b85655f2926282d86b4a4524999f246c969572d2454a48729921625ca621335fc27b161620814cc7f14921c579420370fecba1a27a22a809250ba96245496a62479562365342be54d3108f1534c58b15346d1511536431446857cab2364fc315534e45a9352469e89ea4a1368687588a93f0b54f49b25216d2469e92523427e52c9f09f57c9193d21a5b89186ca621b2969492526281dc8aa623d49ea6aad966156162618b30b30b331414a30cb308d1665592d1a6b6a7a1211fc2349a9661ccd10c32be7a82c56b13e52c1ac58c8d8a52dc4789711b34c7305dd5b1a64f8f60732dc8b0b696234c3f89c94914b2923659709f56c5653d3142dc524c5404c307f04898aad88d1012c45b96d26a09f56cd90a54f4b31dc4c43a81334e4e5116272b1899a364844852d5b40e55b4ba9a51ea99a62588b68b6a664e8a1272504395312c654ca394906053362d652c4524a6a0216a2853d01ad590a12723fb2e26698858ada949a616a3247a83586d08f1413d4605314ccb10b71842b24e4ba89ca1a808ea2624e44e45650d404a49211fc2dc4cca0a1a5649d18b2ca4354716d2b29eabe0b1292248811223045649f9392e44e45c9492641ca9992d4a4c526d3704b5734f48685b84d98a57c57c9ea029b88aa4a1534944cd8b0c54dc80ab62ae45462d3d11554c54c1728ab16a389c98a4a4404b293513a4a43fa6e1754f49a92d0bd9368a8948fe2d222aab9752dc62ab62b612669826cc91725655f18a172192a08af97b54c6196e99a622a648426d3f1494cc5c8afa3627a4c4a4a521332753726a7a84f5152023142669e8a9a624e89a9722722e64c44cd5b24490a362b646c96a522024a41ad334344cc1729993640c8d97510d5a45954b091315375b4bf)))))
(br 172
(br 117
(k 7 15 0xd623217c52d6d14b57c939661629993f0d661ca582ac5b86726d5f232adb2e16616e6c8bb2663b83044f9362f46191924e4184fc3049f93620c8cab649d7f0cba4e20d472662668c8948be6184f8ee25c598af09f0bd1fca08508b32c44b8af57c2745991517a1dc2745c8b10d66c84a8b9304b70a396f3049e9292664545c9369588c8d90b52e6364d123c2c51f)
(br 122
(k 8 17 0x5b9312662b62828c93f1de2564c47193726d7501829b8af9654c49b0bf465330ad93614226c8ca665d858a52728959810999364648faea5a89992b27a262728b555c1ca305331663bd4b13731a13712557cbaa8e2b69f9622b61625ba3e0e5504a494738c16e9b96d3b457d331832f65b5294844ac5f82ac3b9622844789492b11e3f9862e42e4e31762fd7b26c17257c719363184d8e223e26c5f89f8692822464c92956c21c9e8954acb709d1422e56d11f29216292861a561622f65f89d17a988b78b13329e8a0955131524908a0a4607955c4c4954f4c13bd15)
(br 97
(k 9 17 0x58c0eeb192162c2663b8d61394dc9983b8d64f51f13754c25a9b9533bc1ec3f89f30e71855cb31c62fca984f52d2521c68a88a89ca7a4b438cbb252a99213bc1c62fc9ba32998778a48abae6534a393938c99a4e5582ac939c61c625a779275cc38cbb13947c2da9e89e9764653722c3bc4e85f8ef1fc9983693703ba6eb19332ec1a677894a8e4cc1ac5dac62eca3a729ea329694d2da9984cc3f2e6b783f8728c14cd032429b8830d32064cc7c97ec589984653362cb989713315308555c5296312a275ab2ace326c5cc4e45cd271271734e55303057349d472427182e693a8e5bc9493d2a61575044c54727a8a9213bc9f81e53127a99af61a611e2fca3ae62cc17160d371834cd190478bf16e1773157307734c525190b72cd37106cb818a404266479621dd191475cc6987c97e1a65ba6ec58948b13bd4b0aaade5d48a8baa064844fc9292129627e27e505691374cc4954b125485972dc0e34545b176304b19752d24fd311314a404a8f298a2a8090d2424949b5ec52c3653f1373c44f4a596d2ca998b693305d2fd150b298f4cd2d13d2662665f85fa7e52d7b31440c1ca5dcc0aca9984c8b10b11765a8248f1314435694b51905ed474c48f92127a16a9b89e92922a13a718c54b44854b3bd5b14b0d91c614d52c869e2a383591956c5556f16555c1622d53d15738c2c52923e36452cc54e42f6296c796f594b896907189d5957d2da16e5ecc781ad4b62c62d57535330aba7a2ca6286296f56c09d4658b2b6314b7a661424dc4ccbf0c12ace3127095314d94b44e44a44f57d55c4e52d26233e49d5518d12955d490732f6ad827a69ade55ca48cfaa69982fc2845590626d7b1732d4968aaad2595474552b)
(k 9 16 0x5d42ecd914d21a4f4b2a720bf3147196339427a62a7e1de3142a64f97a13a584bb0952ac27ce304e9de2c2af97e8a83c81e4c12cc1422fa4aa6e45426e4fc9f34cbb0f913a5f8408d10409824289513a3143044cc9d2fcb70d1115304508952ac1cd8b31a0da968e51caba98b0a15dd334dc22c204b713a60856ce526618a3043ca5a18a2ad3954c4cc968c538c28e17e5d969266a9a2a1ca2d28a93f4a4b126c26c1e5750854b44e82ecef1662dc3bcb118a6c84d92d12d2c4488852fc2fc2fcb11334a42fce3394a51291560912f42ccc510d1569591916e4a8779820c11b2274969de4647909c9152446097e23e4644a52b0ef2acb107912b2c42c4c512a13a2ac928f91825f9365788a84d878b2e0d626c4084a9562c5331930ee5cd53055ac254d474ac479290464ab0ab4c4c10a52f42c4c509b2cc2ac91976718718a49312568a929296131304578439a25542ac94936156698bb18aa39de9384cc4cc850b349c629b21b24e86c96a1b2c6827c608b155421c5898a3644cc6c94a13d6144f4d121a2fcb54e45242744d86989f1acb71322ac06d3bc4d95634c3643696e1de4ac9f21c27c9587b07956c5597a0ef2f44785e8ee3144cc779a60ef34c4893658825cb713a2440ea4095526cbf45404898a58a9a29a4389c8b555438c1b4b1232b28bf04ea968685891f2828a9e228252434c524ad94b3bd5509b1a692857c1e55b2c4928e32da36537484b9))))
(br 117
(k 9 17 0xab3444a4b50952dc4b4bb05babe1fc4384f90616c4f4ab3040c116e9e92723258876b2e2744649a89ea62494d912709b55d1513525a4c41fc78962296868a593e2be0f24b458a322963f8ab93d2dc2f09e92926a2e45b94965d2116d1362528c92523c0f29292113a4542e53d1dd5b0c4ab64f455c2ea98ab6af9275fcb30a497a3245349d09d51c166c5931364768768c305c85a8f23249d20c5987709d4a41dc62c9f15e25c5b8c592a07f4a42dd5b2ccd952c13a17d2922a4386485997a12e2541aca10c126c5996e1b21b25b85993a61a7a2522e4688c11fcb30e617c2f45991621c51c2cd4b30c5784646b25c1752046b12a5b84c4c112e6446893609b2dc26d5f04596e252598d69e9629589289aab652460845424d472ca1474d42bc8d364434959daba92a0913b42ac21cb73642543648d14a9a8528fe4644549b0bd11e49a7a16e2f69584ad5349c4c42ea959211eaa6abe256b68958bd262aa813e7a88f1569389b52457c5589b1232dd3d05aa928c9626b8555812d2524b29572b65d42e53113d13d14d282554b106ca9a55d39234504aa857a6a90ada2d616227a9caae2dea695b4651f)
(br 122
(k 9 15 0x988aaa925046354d04e97e9a9824f41029988f9333e45551b2921013443b4d749c49d8905f91f1ae99a3214727e9894923209b4cd570994f44654b05596212a2cce3155275273057502c4c32545e85f4c32822f4aa93262424412292abe25460d27236778ab0ab1deba8e327a6089e9312da6187793d1225da922aa504a48c10399552c4bd2e41574c48d9255249e8a4a7e27a4c8a3ad21495b44c55f4ccbf16913327e2f6aa97e28529454132266a591530c578b294b3045e8bb13124e4540d6ad9294fc4fc4ca822be9b87c89889b92b57cb6ad213694a661334ac94a965881369984da7e27e7ca6227e3e4aa915296a0860a6a22a52c9a93f26694848a325f9ca2a61371e53526651c9e9c62528a98607930c5f8b53e408d284939f25e8454a117a4082bd5527a27a4dd6d1251375b49e9751a42845544a8aa8e2284b48c226e5a9f212926e57c9e8e25d4792c42aa4fc2c5374a45551f3441233bc46835cef1e42bd2713617a4f96216d22a2bcba88b2c4950af8ef2c4b55245d413e57d4955438d270559de9e850a6a6085581cc459421825589b38c38c458d611a1863c8b50c32145297615e1e4b12e521)
(br 107
(k 9 18 0x8a8809313647c94904dd35364869310bd24c4c49ca3e454651310c14048f864a2a14a6c82dd5b116578ee16a272324c512d1842947f0ea2024985a9da1828a9362de2aa8a9470ab4cc3c51f14916d4e4ed0c8a9a54c989b2958498b509b2b62b6bd8528d346cc309f92323c56d2914d27e54c1cc41989136ada36578ba93927e598364c515e4545997233218d5bd1b1375d425426cc509518a57cd90b9595390b91b44e43651b40c4cc8504a9562e661a2a192294628a14b56d0aa8b9aa62ac5ca7211e14a488930bd14a5585d51b2724a9b21612445b87918228446cc90a12e51513313346c6ca5a98a7a18a254b28bdaaa12236869a5a2725a8c11893025b48d9b216f23c5551b4542c64fd5b17346c59858d5b2363584892505b13d34d151153041b44a96a4db0622a2d4ab06b15b1532be9585ba3623615e2de60abe0b546c7f26c3303d87896f26c8faa615326d5f06b2369f8b795f16f54c4e47f4ac1363f89e92d22a3b8af12b27c49a666985c8f11291ec9f89ea364cc49a4622a4e46c8c115b2da788b623e464ad84da9207d2d52714d5b4988255314f4ab6444048a9331e22ad2b155405272b60ee4ad1f1652aa136a48a4a8215695a4a2665bd190d32a69e84d8a12921365049294958c58d194dc2567895527a2aa25651d494542bd2d1b24656d034d151152451b25a2aa6089b9b226e55a62ba9621822da7882bc48ada5ec5b5331822d53913340c16d4cc851821e456cb54b43c49c90146c5ed3f14725657c9f82acb956d151352ea14a23c1e49b0f924539175214236ad9692aa57cb092945410a9984998296a625f89b95509b4fc47c4daa626e266bdab613d2663b49b11656d5f0ef1625c89a94905097a25a136579922e42ea2845cab611ea98a52c53d1375542bcaa9372a61426988b47d6d12549d21)
(br 147
(k 8 17 0x1610b3464aa88aa6229213a30c55a6628e324a49551568a89aa0217a768294b71862ace34ac38c8a9de22a0b957cb58afa660b61acab0b2a661dcaaaa62cd2b11e2561165957324624a394609567188a8b1a922a6949de29205f51d5f32e8d8ab51c6b06b4cc71a562660fa314e34640c126c4587f0d655871a369889990122a2564e8f12363b88a857850956a39313bc38c17a488b52665591e13f454b35d422a1233bd8b166a4862d73495832c415565c8318b2ac2845a8688fa3045f11606b17cb71012bc4f82acb118a5a45c84b4ab3b46189f2527782846c8998d93152b2e640477169252478b352c51c0ab51d732965acef14b2cd21)
(br 144
(k 0 0 0x0)
(br 152
(br 95
(k 8 14 0x12d57c07f07f5549b4e44889caf64b55309696d54d331391393048a89c9225a45a52d12b27257a8e12a4d97312a8a8a50791824889d2061472752d0bb12647caf0c117f3165b4e50c94b53355c1ca7c82b64ccaaad272949024a922be3ca2a25a2be8aa72588b2842aae5c826c408952c4136869262ca558b9305910c90f22e260838c8d8b95542e5654e4139594b0b4a6349112d096aca4d5572f61fc4893a1575542e57b0b95b41cd6116d4e4325714553d11b0c54fc32458a6618a9689685a49b4cc9d0c94542542aa3f9629c85e8c513a0b60ea99992578a393f25a155394c907f2669c94a2ca2ac4989d09d4347198204d8d34cd690c94544fc38d155245048aa361ca2c5191f228e5253924575)
(k 9 17 0x4d85997a3444ac4d89d304498c90d90c52cc6494a05e8e64895602d9364f8691f25b8244bd0f913e314d916e26c6095e2722b62929ba6651c4e51f062a72808608c91028a89b8c5364c303c8c51a696869826c99a928d8bd8a0a6655cb91494a51514d2922aa9c8b2955454c108f27e15b26cf908a9369c89f9554a434c9c88f2944a4af394454b28a51726c89595726656c689472320ab14d26caaa7256c51d2d27e408d30d127c4b8b72b61a2559194cc1864a9b29b84cd69232099ad29ba5a3648a93a1ca244555011494542be8a9655a40c5a729b94126c9588aa92998d91153bd1b03988b1dc4dc6291526c32426cc51de3651b1374646891e18a0da4d8a52ae1368d85ec9b2323153309c9195348d92271aea5889996504dae648848abe4fc3bc71a8e1c6ab8598e31de1de62aa61661925783e5332842bc479621622543244a9f216e214d11391f2509361f22be3bc792952d0e31714b44b4ab2a640c9f91b0a118a2aa588a992a2ad392522e4c1057c736642c45eaf60b154c4a94709b172af8a99221725b5574e415e958ab12b09b1cc2ac912544791f0bd2e62ace33251508c8c516e2e58b0528be2e4b30489662543147794a25d77077abe0ab55ca995f2442e45292e3982f4bb0950ca488b718a1de272af92d2945c89d08a9de2949a8b71e41de4a9625781c6ad9474644d47f0831665b82e895314c33653d))
(k 7 12 0x8f96146c718aa8d64645a46c9169b81fc4884e96a9b9361b21c64795629246438d3523e4b80c51dc465291ad5b12940426a4047709c86cb2e3b98a12ab084d4d91352cc2cd290bb88f2523598a8ca6e3bd4b0ef13f47c7190e17347c6455b1de16a56c9b27eaa865d3f4944e52d4dc1b49c8aaa82272949251374b4999c61374b51904d8e35cc8f8ab1a63bc272aa8b6a5a504a4a6e29a8caea25204895b314772329b8ef52cb1))))))))))
(br 147
(br 155
(br 79
(br 153
(k 8 15 0xc586b0cdab230c2c4d126c4045599a1365d8ba820a538c53347f314478409825893606b11e589560c1564bb39408f26c5d87d394d16143954b07d09b282ab9612d252c504b09755ac2f2a8abe19a16b1dc4db3a09526ca5af2ac8af8ab35d2116529a5ac0e55dccc8afb2653cb19361855356b5640d6bb98b292a58aca427c83443144c4bc9a2cd83e99b484bb8538629ca1b24c4bc9621b290ad64d83db4605b26c3d9772ec1362423db362f25d97714ca585e8cd09b3441363e87b484518b483ba0a5d94b62d5318b1860cf5d49b07914d5aca599d18b5fcaf8d624a1dc358bf93620261861aca50829ab5aea2d652c772fe06694b5347765c28ca514e628af99f035ad664d7535d2b)
(br 128
(k 7 11 0xa48a98fa29433c9b0cd155614aa97612253860a3aa9852ca74b4b30b509b3642446c99e16a1226c9760b333c5dad29f866855855a5a508588cd1392d4618fa12a66a3a364ba82b8a74b44e98a16a2ea3f89515127452c2d956294b34ac2925445452d296669593e42642d5491755448285a9572a2a587c93a2a252cd90bc92a1ae518d94b535)
(br 148
(k 7 16 0x8f13512144c3949a93f58c6b05b1211ad4b0688564b13945fd2126c518614909355acb318b2845287d1ae334628b76ac8b16b0b354c7792116b1acab02c4899824d8c598a3d85249a9661ac77a963f8668b91ea9d8314598d1564a58aca924d45acab8b92b252c3ea425385a93f06b52c5393b159296a48b5a420b31fd3533c344898365051a22c41ecb318b44d5313b2d63453527e3162d6bf9352aa90858921524bb)
(k 9 19 0x4a8acaa63bccc94b14b4fc66c66a6a1a24d505085176172609590fa9085389ab3248454c90aae3c81dc7f0b90793d46b0fa2643c8d626c2643c8fe524cd1a60ce0e5244b325a3d4aa9820fe6b89584ac5353f20a32e9a92227622d5716311952c52d2b2d452ca31ac26c14d44d7f4ac4d4a99491dea5895aaa2947f3143145a53503f84c8d628cc526a958f92742442e41f4d714a2441f4f51594b4b10c51ca4d50529c58c182408fe19b242bf9594ac2563e935125256aca960911e53b0af8d61663f8ac9351363395620a52c9d8488b90fa3589b29cd917312b62c9d8138a69771fcc58959494654b13b1ec2945891926c564a59052425399e0fa5e43d452a724641cacc83ca6a8986c9694fca483c8c1172908898afae62429d8e527e5257f0c51351de464911132e4a49461b2464898b9292484b105dcc2aa66292110557c7293f564bb5440d69584c9ca162a486b9f24d42e48283b8564772ec458ae30a4ac1b45ab56292264b4a6a35652c458b54fc27eac9132ec6b3141dc1946b1352ec256524c51764d8d71563f84784acc50c54fc7c8d627e5d93a2ea52c0e51ad4b1621224ad593148294e0771fc47832ea5a6a4ac55855a7e3589f8669f24d8a708e9a2414bb3640aeb98531132ec3d83da964d4958334489720ae3d4b10572d444cbb1ac1f43f8528ac972138bb26c162698c50b91ec5649b20a5399eb28a885d9752b29f94b06095652caca921765a45e86b44c4d8508aa8508d6116628d70c116a3649b2c44a8a4835aa25654b15907f22c22d1908b26d134ac2a6a5826c7f12b1ac1e4bb292ac85d9790bd1513058541430c953bc5241f4d918b5a4ac8a88ceab25086186515911e1a63e936bc83f8a494e5a4d7484ed))))
(br 90
(k 8 21 0x12129c478182539ca3e49b11346c29cbb07b17a344155511ca4b4ab0c630c69851a7626634c7b0bd2425d91e16e8981ecab35c2ac3147b0489563f8478c612a5d86b87a92a2dca329c5d414e628d31862ece50ab23c394630a111e29cd109991e364f926d530f92661fc69812a7a8b91ac364d707f26ca30c119e6182f41b8d635cab0a315612a3e4b28d61fc2c49b29d2b14b0950570d64795618c23c5dc55ae64acc30558d1242479762dc254809291763449b4fc1ac0d65588f47c6184c9363141568f8572ec564968478ab5d4a58aca427684785887f26c2f415c90aee564bb01f946a583094b0b115cab544ef04784d8d612a3f9b22ec2ac2ac8d8ae4651f03f94a1825589598680854c558ae94818ca515653823c52c7f2366188f97a1324d81ed1f2942f4bb0bd29d7708f0f654439452d4927e24a90aee1f210a8e94e25a5352933cb3)
(br 156
(k 9 19 0x2ea564ef0c316690859a7e5ea02a485ea0a1665891315333447c950a723e33cd103fb0a54ce511f19e19a589f23bc54c76a422a617a2c45c9210d66782e4b118a2aa808cf2425988c9861f22a62f4679662e6908909ca53ad627e3bc2dc6894e14e5eaa6524344cf0bd28c7c9211dec58b998638d9b22c3042be4595548430c38cb714e4a8c288b13354c909ca1422c4f90914fc2eab19733bc1f24848b33c0fe909331ca1de688a71852cccc82c4b337e1775e53317729d531013e43e49099e35660c405994fd6b0a98953440fe66899962728769de0b160c599f219e828948d919e90b164d823cbc97354c9f813a6634e29d6309514622cb7159068aa6b296d26620a5d4c28d91052dccbac60b754ca496d2c62a6a89410b75649f9655cdab11e6686d20a2545d48297a3947c8d39661dea48b9a42153594b18beae6458364cd20a28cb762c1667c8368f912ac289997a1461fcd11532023b48b1333941ea778b309b54d210909a253c4da7eb58a489fa023b49084da663655f2ac3e45258d0f91decf85acc1a7e52460c80880a9258ad20cd4fcd946c2b255da31772cc2f4589de2ca5a4344b99555642aaac9662261ca588a30d92cd830778da14ac28951ca8283b8c186cb0a554a89c62b238d332f5530b49851b2ac848a0a44d3f04d8b95f42f28eb0a31657d551555a43947a9555b5210aaa422e42f4911652aa58a925d825a2d25baeaa99412b22eaaf83b56b1335b419eb5b0a61d4d0cd157564769755f4544ac8a8abeaa8634c2ab20d6c598718b2a6ba95f06299e57d730b996e30c6c8e316b33d135952b)
(br 145
(k 7 11 0x17530a166788d919a344364f930a5345e5752ca7192903fb0a23c2cc3e9562ed510a10b12ac564b31763065d5575241763ba667282ac679221b25da7e0b32c2ab859a822da1ae335850d75d45caa216b4a5551572aa2da57caaaa223a555491f42ec7195556521)
(br 178
(k 8 14 0x4b4ac9510c11874d5691353340cd5ccb1173565850cd25a2b218a8c8cd4acc396b2be9581accd614a9ad206194629c55a566c86c9e24a860822c5c99a2965d4c14ac78a921823c42aa4ac478bb1364aad23653f17508b5a421412a4da5a1724e85188f1362e4cd082956136334b73055301f4d954c5a4cd1731533652d6142e666a920bb22c4789b4fc1f52b3443c42443689d2b2c185a5592ae9684fcb1364544ac8ac9b24b4a308f0f11c65095106b3654b04585e5694fc6b0b90a347c7712d4c425a4a9ae1ea4799a7c86149118d163564a5a92226cf9570608b16143342c55952455c3f956db84594b1569a82f8ab15526c478d315f20a5381fda708f15cc30bb098a664d94b1165baa619e226628668c519e13a4d85b956358718c530c565550359362ac99942958528ab4fce5)
(br 167
(k 8 20 0x2a64ac4ad6b29646ca732e3bc998b998338c3f88f1ae16b2c45195327e306899761832a65e8bb1de3d852d292a2598829751da29254cbb1351a24ad0109b1762cd8312b1ae23c7c84149b29c5d87b4cd5f12912b28c2cc8b16922630e254719461223347f1ae09936450446aa2162949662b8c196b26662c4a54b0bb28c8f18326c2a65dabed385c9590e31b216623c5cce315c545333342a22b8d39c625699aea1992922a29a8ae3069fa961224cc4cc852023647692a15327e364428ae82880847aa2334564d90d74cd5f0b991e4d49583f9c63bca32ac2ec4b5012d20d96147c93527e2a671af217a768728a095f4ac9f8ac9f2a885d89aa969485a58b2960c5564a8a5617a344a31532ed332dc22c2a25398b16b26d2b1512565989597a344544a59750b360d4911d29a4b492859b0a7c8598b59162ec95a6a0b31162ec8f4fccf)
(k 9 17 0x5d93623226cb30c616623c1227198522c2cc5da7e33847946166166528990f90b3524670b326c1663398628c7f0b32024cc719362544783143328cb10d92ec334c917a14954428d1f266464554909c66188f8554b31fc998779461c65d94a3b82ec564999623142ec6b26c1e4304810c521431471936136214bb0bb1464a8ee16626cab0619c60e31565886b17c1dc5198a3b41ea58a52458518ab0719624d89e0d92cc22cc30778f958c4cd6b26c544ab059916a58ce0d60d676859a3e0c3484bb0e5314314d9092855b0aa99494cc8f0f512b30c23ca50a31625d8a891f14a12a30ce30a54a4b30e50bb344608f92561625985554930c9b04c9a21a2598a50c323cab1fc270a592b11e2648b04c4f50d6588d712b30ca3095aae2b2a587a8d125638c23c718fea986892b4fcab0284e330c162b49ea1ea488489465d87188f12a284284770c30fa4c82c4cd344334719012445452b2cc570b30b32a22ac46c359b21564aca31fc1fced07d14926c688f52ec1fc4785d8a31dc3445a58554d3357c162458c307f23214a8d86b0a54ac15c3f92122cb308b0f523cbb0598d622c5acb6a565185dd5115f524ab92926ccf)))))))
(br 145
(k 8 15 0x5e8d108b1492ac5d9ca478a39f204693b0fea4a2a5984fd4f14e4855514f1291667297b4c41575d531058a62b2898866ab2b687aaaa2843c887394564cd12a296584ac94f2ae59a92292688a492d3e455c30555484e311b1562925e88aac2554988b0a423e4d71511f22927287c9660b12f44eca59661e23e4951a20b717b56565394e30bd1f26ba322c229e55419ea8ac219eb28b29169f9290af38c4fcd101c65d8b355d390e34c49f9ca898558c1a521567682ad831da28c430a796160c948a331415153c571466c81569fa9215615d4f4544e4544a48a8aaa9d894a6225a4c54f29c28253cd92722c68a9512523f85cca58a3584bd8b0b162964ec4848b2e42ea30a5456d52420ac2a322c64b5312b2282b0956a38a584588f2c4528a592129cb9890a8e0b163cbb88f14e9d8c7821cd953cbb97b0bd916a38a4a7657852d592c253cab38cef)
(br 105
(k 9 20 0x94b0a1422e4aa9ea2d2b98aaa722b25a8b99631215242ea9ca7e2d4106c295916aa997a1322c42bcf1252464e508b0cd524524a308d1169082d4909569f88d8ee1462e623cab1211dc2e65596aa99a213e0b561c9d1872d657ca39e21e27685a9392e4535190b58be558cb906bf90e4ccc311633c3b44e96e2025785b8ed0b733c5f1970b917ca313e1824042facb965314771690c12dc628b916a53a961822a6629150b090e28ca896a27e5ccaf860aa61da464a3072afa5a855575122664969155849d0a71472bc314529860ee1463597a304f116522a4e45a972165284438a326247cab56406921ca114a4c4454b909c9462d4998fa14e27c27c7d1552d42443e87714eb29010992aa232b6a5aa584549995f5ac9f899aa64d89687906d06d26d692720c126c4e84e8ee9984d87728c0ee3e83ea3e4c4594c5244274a993e0d610e4d96a0d146c4e4b91e218b244459310fa284ab29d750a109b5544f8aa93a47c5548f94e0ee29d530a726247cab16522a5cab25882d24e95323647c4e4b91dc31430c6093a16a2657d0a32e42bd1b20c21c5c89996916a28cb71ac3045c9360813444d91f06d0fa1645090e22c4f956668588f11821e223e9c94214e20ca51912042669c9722fa22ab0840aa610e5596a0ab0ee508509e25549f4852b1350588ab27c27ccd4ac2e42a23392d2c48585899a19a809f215627cbd11513e828256768b50b529ca11293040fa5397210258a426b82ad1f2523943b52122a1da28c94876a5a1569091516920a17a314a31593045645d91f24428c22cab2525892169c5d1290ed1314a44a4c529c29d15058ad2276ac8912425d93e31a28e414910b948428c9591f162554acaa24a5391192aa296236aa9da162b18bb0ed564256538bb54c2965652b3140fa4b5530b952c2e5212b2a3840853a8e2ed611211555241f4b112b292aca2a31654d1f2d4ef)
(br 85
(br 119
(k 9 16 0x1822f46c89085398221d1f1212cc256909ae2423583648f0d93445c8b31420f66b9292c44546c8b116a11e5e86c9a2518948bb13f2cc528d117a828b93b45d8e313929c1755aca31ac6c847d0567c36494b221422e4871572e623eb59474844a455c23d6b2969094f13e23e4a48a88faa22329c83fa9e828cb87f17651b361d820445972232478d11391ca454951291b25d4a3a962e66143b48faea438baac22d62ae38cbeae65852114417c214769155d45d8a713e2ae28c6b10e1da544b69610d113553ce328e4a54b4b45249a89aa962ae2a229ea9a722a62a6a393522aa4ae61c615ca38a4aa627d4d1530f554427ea894753c5f54d15129a9589ca62147534a8a32b5838c29e51aa61ac5442e54d2c48e84e14717c3f85cd472725886e28e5389c8a316a29c8a90e22a176a893eb18969291532928a8454b130423aa7aa20912c5391494842e45e8d11494549493eb68fa17225423e3f88305923c5527e3949109f2e438caf14e0ea174a52f4438479611514645252907f13a4a4a39362e68f8488af13a4e43f9c60ae27d2b09d14217d2d4b10fe38c8730c136524504e31475cc95a2a0eaa692d0a3a9e29e9491f2328288a97d2d4c1058a8e10e6c84d88738c415290b52942d4b934559)
(br 143
(k 8 16 0x4f0f122c789391465e85e96a2cc2545e96e17a5c85a9a2305750d11161861a25a8c15d4870bd1a21f21f25e92a22aa48b315310e9f88a82dcbd28c2d4d14ad590a9ae638c4fc6b1630574fc1c5530bd1fcb309fa2a2d44086192a0f1272ba97a9583594d06b5643c4b93e42325a939344b11472722a62a638ca5139345351514fc4e44d4f927e1f24fc8518b2524fc7c8d6b48545352722521356255316eb49660b91345ec7188f23654cb49a22d29f814c9517238c5a4d14d40815d49513f20c4fc8511b1ac534b93e427e11e58b4e22a8d8b729a59a82668a785d4c10b33648a9510b32155305a54f122598d10b33643646b4fd050baaa62d25d5571532825345cad62a63d4688b495912955c5ad4722c9f85056d2d2958ba27e5057312b05caeaab9292da2f25b4a38ba9593055316b4cc54cbc8a99295b5350aca4aa484d5732929faf61851eab59472e62e6305572929c85052b05caea305732d521)
(br 107
(k 7 16 0x2c4f91252cc4d4951ea0f92c5190a71e227c911662045e8a30da588368b14b42924fcb119225651a2a12a29c358bd27e4284a96aba84aca30b52c445b221ea28e4a56127e5cc4fd2b48427e958598cba56484989b24a4a48958998814844a4b31f2588b08c1a9e11aa489f2a64cd010d91624054702f94a2c64f9292428599a14e28ea7898aa609aac25989f40454d2524246505)
(br 113
(k 9 18 0x1a21365883d8b24844a8be5fc15c668e50ce22c8f05711e55cb31312dc1ca8c847a924c41ca8c866a924c4b30a506b3444c5974ac3445987d2621624789a82ba620be9599a2921f5215ec310c395954cba92b1535b411952d6d5345243953116d2b295aae14934463ce558c5b45b54714954c478688b31493949aac60a54ad591212b2292b1afed383e92512556480859a922565082c6a0859ab29290123c5647294946409117ccd15323c394b14c57b174162728950831426884ac4f12b12b2e4d112a3e46b03f8714c48b0959193944a852d2b232688fa1f212d3e46692a262728a594722c8f5942642caa98d1173394a4a621a280868a320d118b5955714a95a7208f2f4524999ca1a21421f498876bd84a84a89e31e589f21791f4508334a5af698a6a13a4b4b4a62614a499a1caac8969250c93943690e1ca408478d12c44c443a6a1627c8578f5162146ba97a0bd3d46892aa9823c15d313344a892866a626888517210e7c8588a12625e91610e1391f46689897226895131344172438cd28425a335310cd21ca54ac26c0959223f89291a2b8b18c7af652c273344a8b72cd4f)
(k 9 15 0x1311971492a63f8a4b060a5344a74042a629c9f9b29283f89f8ae14eaf85393e8a8a4a322022543d4a11530e52944889f4c41fc2845c9160e54c49f13154cb111909f21c464b11f41f45e8ba9a2272988e54140b6688cd0a99053445ec950d119a30419c969627286893e98866854d313447c9424fc9b0989a23947c8a110e2965389892a418668519621fccd1762a65a8a99b216a4e5493444642d48a9ea4c49f97a0c92b23f83f99a2f4564bb39426658892a1624a6c84cccd4043648590e7c91e0ae60c09f0dc7f0ae344b10b119a9483f925364162608d11b2254a72cd4f17d29210e4544aad651ccd0439a22554b1221025c8be04326658868a42172a594e2663045e86888752c2caa59720be52c17d650fe2544f99acb9213049f8bf93f30c4fc991192f426cc9043982324a714a21651c999a22d62c44084e56b334394c90a70a70b94856b2f4334648950a714b20cbd65c51c8090b3440be6494ac58fa0ba06d0d11fc6b27c2c41fccd53c564858998870fe42d4f1152026684fa42418608cd0b13449082e8d61a29c8be1825ac688459622723452107f0be5294e5084547513612a4e87f0d117a3055912d12aa584e8570c11923f8b70a4a2a2749b09b1162544fa0212a27c3f915364cd1330fa42c3f9621a207e15d970b91a21ca6089517c344bf96e2664f8d60551ea1821f49b0fe5888a9721a24a8a529d310cd2a23648a84f89fa2a4040fe8a8b116b2b2808aecb88a8a89b2404a72cd2b)))))
(br 65
(br 137
(k 9 21 0x38c18ab29691912ca718cf2fa57c24ad7ab295842d533442a6969ca25a77892af62a29085fcab93e57d510c35945a50b4acc28969662cabd8274c119225a7191f3bc4b4b29a22567292153452ca99854a42bc5c8991ae23e264b310e26c6188d8bd2dc2f4b50bd27c27c5b8614bf9162d457c9517f27ca988d8d9102a798a0c9544c68d95541fc679972cd2b0aaa1654c8f8ed19e17a2e4e31929084d91f11b314768e33bc3bc2e57916668a821b20af52cef1662f6688a08ed15542d2b0c125aa6832468a9ab28aa8cd1534b49f12923e38c679ca9887781c6bd9caab8bda565cc1993c46c8cf4ac47859a36344948ef5ac5aca69294840ae21c618b738c304969b225634501173236c1aa69c8315651650b3136b484f84aaca76b2e32e594d906b4041667591b60c2b25944ad4f2e453cbd93a2c25f48f136678aa85657b2e6458eb29a5951f0b50b72f630d6116123c584595750d9554b91790bd58430d690e5594f113118f27c5954f54d0b4fc2aa54457d612743045455f2e457d732520599b22566793a47c2750b10b0d9304b917b1ca4b45ad514a54f15f46c1b260d1b1d62d28f90119e2aa13ab0a169f85557b38c2ca5a52912936480894a162022e42d45c9653566c8a7a164a57d0c50b33651b0a7a522e44a99e2aa5cc19d690ccae6b29c6a5898842da95e462885aca5445a52910b5b442d010b4b0a2f6b996b47c46c5b90116616c4590b60c1725189596e2bce318316e38c2ea51a1627d4f54d35)
(br 102
(k 8 17 0x9889892a12a99868a8e33c3f84e98229e07f495511531d68a87ca0246cb31f4988a51420d65a8b30a52c2628c899e166608a88544b32944c8be95330c648af1824e8349462bcd908113e8a93305049f1a50b0a133c4e8458b71312744d8af14c18a42c9f304b906b0b751c57a36958395310cf2cd290571462d4578cf0571a253c679292cc53c679ea19e8086791b21c8f0b706c84a98a4085048142d530eb23c54c578459664e8618b296e8d92947c13e9a86c9661667c84791f48427c7c9492420d9485252e44fc90a5246cd707711e26c9083b94228c1ca4395e344e3)
(br 144
(k 7 13 0x304509c6c5973554abaf64fc9989498b1e2b58bdae6458bdb365ac85aa62165aa3e17b47c47ceb21626cd70c3296296949de1ae3bd6115303251f54d7317b16a2cd610bd15e718bd8e316635cb91332a65cc9f4942dc4f8a50d95845e8a98c386c8fa3058b23e166aa97219e2e49c9421ea2845c8c118612a284af1574e4539c60fe3b430c5989533c4e4a50cf2e4584579b21f22e4bd3c52b)
(br 165
(k 9 15 0xa88a499e6445549a85aa368086caf61252326c852a0233c9f0a71512f4524989ca2cc21c364a89723c494a6a13e2f4578a89662dc85a7e1662e4578b73e54f04cc94a924d47c93f166a7afe0c54cc544d928e14e769665299e5f44644f95e2fa254c32a632454c264872fa254c50a710e6093a2022026196516e3b4a38af0b32a62d4a388729d1b05a8c1314314a70ba96a6782664f982768b098d2a24d4b295513509f5945958d5cc27d6d12526a5545a98d2ca359b25c8a384f90e28e6785a94729c186ac96d14e76819ec58aab0e5fd510c551c4a9b218614a51a6678a5624a18f2bc5b9f20a13e56529e52454c5654f2f44c44c5531534cce5169125594a98b9a9e5fc554950a32d245a6a1651895a58f2da33629ec79535d56532e63c55d7d28e15eb6817cb769ca78808b75a58b0d135e3658705d15153d7f4ac4ac294e50e530c33c394912bc4e85789599e2dcf108128c4d47c82fa566caf67184e8bd8913944a52d0c53045a82d48717a28c314a894a2cc9485e8c911a2544f85390e579b216a18654c949822365e9da12b2d4b0a8e29e14e53cc117a5ec21ca338cef)
(k 9 16 0x1d642c9588096a10211e3a87f16d122294c554c1e421cc313e2668c8c927416a958629661225286193616a23e4895e29e4ac8f8aaa2a5ba3623e23e33c990c5256256678d219e22a95a9219e19e859f2464f10a38a988b236579730b70bd19e5797353d690c316e54c54caf5ec42c2dd2b13610e57aae1362dc294c34cce30b704b55353c988a9a3e5e86893e2cc47c524f109f2e442ce34d4464b582e4e323e23eb59161ae4d8a88b525a859f2284f116a2dc465612a6132294c51391da18a3b4bd2325c81ac9897b2f4ab94719e7181dcbd0cf2dc8116520216a4e939344254c94ac23c4e85e8a103714e4c8871a2719de0a79c647cbd1ae1151dc2448b11f3c45aa9220254cb307f12a3325d4c3a3e2e442ce30b335d3511f09b2d6b98648b735c62cb59664b4f909914a2f4ef60ca309d09d0da5c8729862dc1429587593e26c538539de1d68f96a1de2947287299e48830ce52f65ac4f8ef2bc4ac1b4c51661b25e8859f228e166a9b0e5242d45e9de1a21de5289b1fc2e4488a11322a638cbd292132779da0913145e85e9f23bc68a325184545e8b5204204d908f30c6885983bd7d2d49d0b51661de618619b23445eac20d24f8d1155304554a14ac1429597a2569281a5152cc8c8a98bd47cb91310c12d6294ef1665848f9194a45ec26cf906096e72826cc33bc28cbd0bdae64584b5a332666d6953ca48618be97566d532f64e4a397f4ac2dc6194742ce31e420430c7710e186478b70608c312b2cc9d11e13a77afa0d925a4552b1471b27784acd92cc0f642c75a9e3bc8f5841d65e8b706299e3645e82b94617a5a84f9829584552b2cc23d193c430c5e85299e2dc578528bd0bda6654ca396e30d2b0ef26ce325559)))))
(br 45
(br 195
(k 9 17 0x13229435ca30b32f46285994229e5ec8596e1de5d8778bb10e28c1fcb71732264ac4554f0a3176858eea989594b29e42c2ec5cc770bb53d530eb2d66b93e18a28ea981a24c8ae598b595322647caf020a7a8ae3bc43aa60e553c43a265d81ea53d532ec2cd971ae4f8a78a59666791e1595ac5acb689caca524910b12a2908b290a1315ac9a94f2e6296b696536429e4acb12428a8aa965166242b588f13b16b4fc42d4f35cac827d2b3bc5ac5954f44c44c7792b52d7d06b86b0cd44d0b1131666788a97619a122a898a08f1592449f0912bc468a53656107790b1dc44daf0ef30651c89ae61b25948a947216a783ba56a99720d63444f877b2e23e4643f89f2965985984c9de27d7f1311534d49ca2627227c530528b319433cf50874644f8d123c2f6598ef0b32a639477a2642d4f14f27e524909ae948b28859412e6c89491692ca958a48909151caa0af6159634645212b2909731ca2e6a98564e55844ad555ec1e4959b22b2a882dc4398d1b2c8a5a2823e454d2d0d94ad6552c1fc3d8aa9731dc4acef0ef1731223b9760912ec2ed771322944391e9c8395550ba9295ecc8ab22424ad5115517b644acad23462d25d59154c2565447711e2f65a51f2b29c81dcb319e149564bb0772dc554ac9492a2518518bb10e33c8f5cd3b02febd9165787285185095e2e861857acabf8ef21c2bc5ecef19c5b8b2867af64785cd7b2a69ca8e1f207b23ca38a58ce21d7b3362a65780ae5791618a2bc870fe958a68b696525aa599e29628cb70b742c1ec5a42dc43ab228c4e5135ecbb53ce3)
(br 185
(k 9 15 0xa889fa2a4f84f99e51c3944fc8f9b254413e254bb45476875a8e1510a49767793e51c8f8baa9e3faa605ba3eba8e51b22925d84d98f4fcb0af6176314525512ca51c5e85447f07f51c2c4324a49768a8254968a7a2a2b9b206d2925d89914a26ced05717627c4398aa991e062afa2562a6778cb8cf27d155d49f8a9a422fa6c83b49f0cf1da959491972ca6b87798353c364a4a322ca47d535442a6588bb1da0ed5f49a9221629084d5513642faa899a9c88a88a99a3643ad5117522a9fac215927c9a9651131591e4244b10ed2a651ca34e447ca8a4219e31485090aa216628c54c9f1e44853f10a8a8a0877a8e4d448442a7e6cb325c8c88528c7962528cf2ca23c310d90e5594b70a114a2c45d0629654b4254cd242544a352c116678c78cf52c54cb713530659a9e19124239553135292a795128e5d85852d4ec3bc599491514ec4b4a493651c3bd4f0ab8cfb320f2d58ab9ca244a89764ed5314f22d391352825242b2a7a7211aa3915051b1e4e41a29c90e32ea387c99e17a2cd2103c9666689096eba86189b15908754ca589aa9e5958f0c351c4645887f33c2ec5647f141254b73957b38c3945989094a33c3acb717a18a95833c8718611e5c89693625a2cc7d07d25a6b85e92a5193f0b117a13e6184fcb107f3949b06b162598a32442326188c96e2e42dcbd0cf27c1c67c946428598a78aa966588588b928c44c9f0c51365b84851319e51c4845291338cc30b909f314d70b325644cbd22cf1)
(k 9 16 0x5308f3bc1ec3d43d5830f64789f1511fd1308988f0813bcbb1694cc9b03149f14699a561862dd1f13911f364136a78b294f44c3b44d8af4ac5acd7504256b58aaaae4f9ae3d414d4f1362a635ca7a2616226c958aaaea29eac8a7a2676afa11e27244c545752446ca325c868cef0a316b186778d61ae3bd4f13129213e3342c4d11dea78d72424d86184595e8f87294f14f2f65ad392a289a521ae2664649b04d98a35c2c4a303b9465e8af01fca126ccf4ac28ca795327e27e61a2611e294154af0f68f9e21762ca2ea544a34acb71fcbb322959460ee3d85191623c3225258f16e4daa60a316eba88f4ec4ad3954cba85da264e42d2a9a6231ad38b754ccba822a6a48908a34ac2d25da660ee0c528c3d8af11e3bc8faea9daf60275241ed132ae65d8319125603daea9daf6bf8256578ae63c3f87b0af33c1de1383f26c2d23c8952dc0ef26d8f0ae23c678b728d4f08f8ee4c4aa8a895709c8ee54477ad228c5d4a4aaa9d85253b1debd88b5dce31610c33bc3061fcb34a4067a9ea8966484779721512ccf102b92b0f5256a89012cc2cc12259ac216661843946778bd8b33c597059b2e07f149544b30a60ae57a9e29e5184f8d64785b8af0cd1b25c92929e1b24a413e6c972404b309596678afe06b2cc1722987716619a584789291ac9f06b23c0c33c5990f15d42fe4faa223c7f04a8ae21c7889093542ca30950ee3c4af09fa9e11e24294af667a262fa1742424d5130ba9462bd2b04647d5d4b084aab272af61cabb983059aee4644a85e8fe33c438aa9211595242ccef23c0ee438bb9661fcc312d0ee254a88af0baaf612a598ae21ca365c166b6857ab20254c32bc264b31dc2cc5291e1fd910b311d2bc3f8578b322d7b0cd1864382543f8625bafe17b22c15c458528fe598768528fe678b70ed306254a353c33c15e679162562547c9461ca618aa94f2dd6538d4b)))
(br 25
(br 185
(br 120
(k 7 17 0x14e2dc554b35d43e4a30b31f2ac85ea4225a554b119e1468f8955d447c65ced56447d210baa922ea9d9512422429f89dab28a8a8a9614ea3a561460f64d46c48b5d47585eab2a78588d90cf52c4ac52cb30b31ca5898a0a3a96958b130c30d2149447c47c28d7b0b333c538f652435852a9646c4849b38c18a2cc8fa562f4478a48bda8e52ce508f0b52cc8f8d73e519045a424fc54c3159727c50454ccbaa2958a88e339513)
(br 113
(k 8 16 0x1533e4728ab8a9963505910a318f2ec54c58d4926ac884daaecd854d692b258d3b0c7aca8d81772cc771ac3f95310e0ee23d650b32425b8a714632e59451876a593b1fcbb19c2b87707b0ae478c328e166678b70bb21c1fc438570ee1762a83d93b274a329631e54cab87a82f982a3936bd8ab8aa8beac6cd818c3b87f2dc4785d90e1ecbbaa62c667c305554ec4ec5d921306a389da369c82ed350871392ec564e5136a98aca8e06896e09c6793623c18c7f0cf1ec25a689351de26a3d946cd8a0a3652d4f)
(br 141
(k 7 11 0x7783696947c6b91626cb70b70be47c26c6b11321ccf0f91ec0c622c8f99e47865c6791f5d4162a9961292c888f91941441433d790cf4544155153c2025a59152c1ac6785e92a334b52cc3bc9f9532a22caa495513947c465051392821169a9511392f415cef44cbb)
(k 9 16 0x3c93e2564c88a8b194b27e5a9b222ac188c8991f22ec27cbb9b2a8895a8e5a54f5d490a3e14f3b58331a27e4b4d9075aea8a8304ed0c53568a93e14b29d510bb51c10e2dd1f11f51c47c72b1a1367685d89b13e176a3a2abd8518538f63bc2ec5f1ae13e1fcb32d5530bb0899765455f13f5aca3859a961ea51c6692d1b233d3b0a305312217a7a97614227c2eca307d13e72af60f6a586287b0a89ea5d9661460a627cbb26d530a71ac07f18a8f8a711f2ec35c8facaa98cf0c55f44844e47f23235d5109f24276916478a7877053a767783b87794e1de6ca6a2ca2dc539510cd2623149f1592d52b1410a0a56a894f2f62a29f8bca6a27e6c96612a5441669a8fe2828c9ca199256b28baa02544f90d118a1663ad4f0b319a588c90c92ec29cc10bb13228c528b112b3056507ca9e2ca958ab9ca2565996e07f2c45b8b30ab9ca5d83bcbb16660af6166132628589a25a8478ef0ee1b21e4a727d530c31ca3442845aa563144f8b289f1362d45d8d616e3b85b8a598a5389f91e1a213e6c86c99a2ec364c51352a26789aa2a2564d47a91924ac8867af65986291528e77ac24e8a494719a18a6755119d4844ad1503ea563acd70c50f213e8a8b10791164e4ed0d713e4e435c5306ba5676aa22624ac8991f1472623ac3d9aed58345751da26aa893a12b2dc4d87b176132778b30bb27c90982a9829c4e4ba93e3e56524205da6a89889a9e1222d460a561827a87aa32a885989593130427c989ae28277a2a256504988baa725ec455850c109f2d5493b425622ced33d7d0ed1210c447492935364504a98a4a624d43bd474543446caca14b22695aa20b352c5d53119d22a1b2454b31aea08908d922a9a93e0bb1d621c28c79454428988a8a6a4e8778a5a6a6ca9e11f4749a82452b1de7688998248539664b9))))
(br 175
(k 9 16 0x2e4a485ca421f247ac23c41dc29d0b0678a722c7585e8f614e5d8458ee1d83e46691e298299ae23216a2fa4e8f13e4a489894946c5c892896a02a983f84e8bb4c48c8b93449b0b5a2a159364bb23633ca586b91b232a8966a78408d10ed2a27592129c2e54722c0d635c8b18c29c2f46084e96e758fe0f1284cf0c51dc1311ae3c92129c232332314c10cd35cb913115529c9d17f3c46b05c88b35c630ee4f84885b9ae14e22cf10d71e23b8a38a70d71dcb90570ee1fc9d28c16e284aa93a1332dc4e8408a7305530669022c2ac98a22a988c15644c4a319a4844c46b2aa314b909998233cf12364d83f830a529552d63faa22b24842e4b118a54c614d929c614b59552fe2368ab1a09529c3fa022f6544cf2cd2b11930615160c22c4ac7f404b311b2bc4f85b8a618c60c7b04fa824d85b8b309d27c5058311e4fc6b15327e1ca2f48f2fe282a78a78b94d4bb03d8b353c53c9b0d609b4fc8f33c22c1dc9b42d13)
(k 9 18 0x63c3b0d91721b2cb8cf07f3069486c95129cb30595611555f55701fcb530c4585846b06b314458ba9da4049f08b2c251c6294ebf84055708eb1e539460eb1b246d5109d0b0afea8b4e55cb31310a316632253ad235ebaaa62c22cc1dcb91e233ca3af69583d8531292925991e2622a2305491ca4849a83b8a71462cc2f458d351ca3e412cb353c169494b0955644a49215fd8f03f8b72fe29c59a9e95955262598a7092966bf87c97a344728b6a6a0b35249aa9e48429c5b4b34ac5d0809254d40a353d8f4ad651892faa981fc1dd7510e518e518223c678159862cc57af6718a78b92c23448c88c96117f4ac16253a9ea885a54f0fe584a48f52329484594f12b28c4acc33b42d45ed2b51c166538479862bca788719128cbd9c677817a3d84596e3f88f062901119256588a897a4f84f96a1da4a4b29632dc4fc8f1ac57827c3055165c15d010a9a0263c6c89aa523f96614f63c6186b07b58ccf08b04c9a253cb70f623c67a1611e1a2484a996e0d6678af38d13)))
(br 175
(k 9 15 0x14c2828a8d94c4404ac8bda62aa84a931202a49251511f28c83d9f254c5d84f29c338631830633068a8c12325984883b166458244e508b14e7c8588cf2cc2c4539762988d8c186cab25d8bda6614e85842c5d9225ec599163b8988aca920f1564e50989622ea4a9f22a68284a8cf3349b53c11b2164cc6789e4d804e4c4272663c9722741e4b318a3c57f1ac4c4598588c9075aaa3c83248d136b58759a228e4a868a964586082344d9723c8b318a2fa5d48d99e1192cd6b0eb0aa2744c4b93446b29c192314304b329c22cb70c62164d9331dd2b0578a716e458908649f20d6959362562c49088f2322164848b2e42a66c8c18b111629cb92025988c92109509564490a5612ac19e26b84586b8b30ce5b84591b2bc4789b06711b08b2745c89091e2983393609130413668935364728a8a423b97616653c0c69f91e29e23c9b33c2424aca793127c27c8f04ad7f2624f88f26c1ca5d8bd1dc23ccf1ae8586b9210b34fc2f4689764d427ccf1ad13)
(k 9 14 0x1629f93565c42c3e4b92522f478a6aa787c890a2629ccf0a8a2657858551252316338a893514f294a715e51cef1ec59426a5c82e57d1e2608d10f12f49f4ac0eb4ac8090b18a3b85c818a5ca5618a2e47727c6b12b0ce1dcef085a264648f0b289f16513e3b8d61ec478ef5ccc305318b3bc358bda269694f2262263bd690ef63444ca7af636853c9f1de29e538898d6488898a748429e5390128e33c358a78ee44d7310b29e1515cccf1de484314a723c18d2ca4f8d60ed684a88cf2d253853a0214ea3a56458458bd18f15112b33c8b05d21c4795e2f65944396e04b1de4789088f0ce18a234528ee458b710e6184694e11e0a763c30e255af33cc1916a782c41dd6530c0ba6190e359c61b229c1d6588d914e2b8b495733c31e459c6306404404b118a20253cc692133c1e40f2bc93a53c809b2c8853c7183d99ebc9015ec46c29d011e20ae122808618ce544e30af14a2644a9b22a225422c479c6678ba0588a61c653cc122c19e38c2711a29c8f0cf1ec8ca5223214e27e5a46b0f6629211d614e14e3c898919256359b20d91827794f4a429c95a020af1b28c901252254cf27cb3)))))))))
(br 143
(br 138
(br 119
(k 8 13 0x262ad87a92b28e2b69f93d56448d630aba8248d592ae9c9ea558ab8b98f551d631591935ac5a5574ac156504f5262adb16246262c593a2b24c44d42ad3d474504b905ca822eccd9693d4b98d3a560aca82558559ea5549596aa9823a2bcab4f45ccc32b62aa15e8e88e8872ac20c438b730d2b11d186b184fcab2b64acd7054d5b16c9e85ad570c328254458ab654cab06b4fc4f4555590579569ca567aade18654c5b8578bb1862ac304971532dd5715358ce31410b14fc5553d13154d1b)
(k 9 21 0x5e4b730453830cbb0792dca10a988d2f6a48a4aa22dc1a4712c4097504730ad96e2e65883d5412ac4ac58aaabd9721a654c9a96a16e16e9d8554b754c27a5248d08e9c629e3ac98a361c5550eb1ae3f853d6923648c7905596e3057b0832aa4745a4b998662a5616f30c46cb70b72a6bda7e0d92e6668c32ac8e86b2624ec4ec9d4fc524a0a362ae718538b71c646c790bf12228417e578b71e455ad20d94fcf105b1e22fc5588e9c65da6a4a812e2dd552fc1ea34d4723c53ca70bf55c23c338b91ae15714ea88aa96e17b15c399a6a98698d714e2a65ba420b929c504a9a8e35c5ba6a1d858d1b2ae27629e8d88d8fe34d492f626a35c5255b2aa5c84c9490aba9256cb91d67889989aab61e29da421512e62f669aee55ca786996ea98ee11e0b747453cd7262558698589560d6244bf2e45cd531530d69d854d310774ec12262848aa2a789d93317153cbf0d33d51b0d32a62ac5b9769f85f84191a0fe6186195e1725cc3b8a728c20c15c6b14719c3f8a72ac28c1ccaf18615528c2bca72fcc512e1462a64b8a71724f44f4ab1692fd3502c47325c5784b93228c35cab16954cd30aaa3a2aa5c8a7aa65ba565e86b89091a2a20bf63c53c9f93b15c8d13525d1b14f0d74aca08fe31426a8d85ca7e5b856d1b17b1235ad2b2761729fb4e55c5ac234f51354c45b84ad5756426a5b91b53cb1890a7615e58c564c35242dc4ed7b25ce303f19e26a3ac570b90bf3ac57aa20bd2349714e1d63f85888d35c2e4c50b926a5b9e227607f30cb18b755c5385b89eaf64d54f0c512e5aaa65982aa4fc3b09faca3593a1ec2ec51c538d369c4b85f84190e17e4baf655c282a79552dc2ea95acaa982ed532760bf146bd8bb1574ccb18ee176598578a10c32cc1fca34ac2545d48317e15e918909765b8b2854c5b0f6bd92e7184c84ca3a162a49e21861ea588588f52fc1069999a11a4d49146ce5))
(br 141
(br 155
(k 8 16 0xa8ade0f560c77ab65ac15144c98ae22ea5b49e89e9551cd7716d2d2a08aa9350c59753d55116d504544a0aeead8186b4aaa1cc9fad62a2a386b931525a7066aa214d2921769f9131dc8c9ca1ca458cf96906ba7a44c8b0914fd3559444c2cc2fcd71862b8cf16e51c2a2b295b334232a896928255490aee1191debb8b4a8eb1a1a2aa4f4166bb9211773bcd707730a478ab3349e8bf24235c554a0866a9a598ef5b4554a694919a98822ce51f24fc779213d42daa688696f545134e40732dcb1b2a67cc58ef1ae0529de1cc3d9ae4fc5c88c9861867aaee1712c65d4b34ec1fc3d8b744cb5)
(br 75
(k 8 19 0x1411055a45a4828c115b3354d15b276aa9530f11ca56c9faaa5dcb187893f54c1b53b1315244fd4d5a43c4304d74cc54c2547ca66668a68a6ad227eaa93d0b95042e4db868aeea99494844ec95885ab6334eb6443d42dab59554ac9993b2b654c5250516ea894709999a19a3c4950f94ac1b4c68911132ee3b9533943e4958e51d645aca0b70e242d3b1771ae7785b9863ac4d4cd09912b2a23bcf92527a87795116e4a5130ba8d73bc95a321de1de9e92928e4cc9a8c8aa6b196a1493345a49993f4145f9210cd13358d8106b95b18554d332aa51c5453f5dc2e656d3f1972dca9a2631e51c4cd773ad0d)
(br 105
(k 7 12 0x9c82fd5b2622b67792135c4f417a1dc7795e30a4f52135d770af1ae6681325e92135c578bb986334b70bd2daa381dcc327a186b495129a15b2dc4e5472344149e92126651d771fc538fe20c5711e1dc19a3996e1216457728e2a25aaa6594f50828bf4fc35c4f4ef177485510b72eea6949029c732dc5a8af11e35c3daa651d3b)
(k 9 22 0xa79630a52566b9161722f45b8a11323ac52aee3b8162bb8ee3388b0b71fc464458a891a4d422cef1770da3047f0b127a484b719a0fe5a9ae1514fcb1b2e5984590e1666785991e08b2dc629b72ec61ca781de4a89114f1329e89aa42334b317213d30c30cbd28430c53c3f87e5285bd3d29e539ae14a29c3bc9085e9532cd3d053a7a4989e9862aa56ca993d23213d3bcb32545046199abb844d3f2a63342e67789535c4994f21c27e18a30c4993d5d46688715b484485515dc8c95e2a61214fc9eaee18f6a5131534c45bd2b13d2629989f9410952624cd7519a4f54f0f517553d5b1810b532e27edb98f2ca8998b13f4c45955b1b70d94f54f1390d94fc56ca9a42bbae65b9060eb484c389e96909550415e75a42ba8cd51c4ac13917ab49ea53c0be95ada58d4707a90e3589e8b120a338668f510e478b308c9513d42cceb1754c4a70a727a778a786892a484438a50952bc20cb986b16658ccd0cd4c4b713519a4844850d12114a4a89c8a99b2484bd0d909e91a4649108d12a66a5610d53c26a42c91163365531734843352b22c2d254458a9e4d53f09e9b22c4909de29e42c779191ea5a9ae558c394f0a788587ca6a9f89a9cac390e0fea98b331e29e27e29c21d3561c598ae04fcf91ca43b0e338ad96b2a62762caa794110b4fc42d2107590ea4b0e63c7714f14f69db714f65c26aad85955127a7a821c3fa26a98a9a762a6988868988fe4cc9e8b293d2d54f04399f56cb78a9a9e4ed552dc1216045ba7e27e9d96d2a62a63ad4f16d08353d2b51c1dca982d4c51531fd3510d09114f434254733153f06192a2ad2b0f118211a232489621624c8b52cc2d42723245c94923221ab492212242aa25e82d47f14a2c52135cbf))))
(br 144
(br 90
(k 7 11 0xa88ef56c4f50b0a50b74352b5557317e1a62fd2530c294d15640ab495591595348593d26a6689a85b9355ccc38a8885aa64a4971a627a4d45b9531a69ba760d72a25f85d8bf2dc2ec5b90b55c42c1ec8590e55c7789496e418a8a6e1de42c5c9530f64ba261514ac35858a522e429c5b9762d62ec9d8a8aa69b89c8b72a22a29e8d32acf5)
(br 134
(k 7 11 0xa15b42853f5452b5642847713f2dcc30ac99a578c914e33c5e8a09732dd590a9a6e9288d18d294b916d14e324324bd14a3c442cb935c30aab94d0c355424c344649462b657a8219e2dc970c154c16e8586783596e4b8b99162ed3f0b74dd130ad91a2a29983054142c24c1dd0b4fceb)
(br 156
(k 7 12 0x2aeaa94d295572b6554284f51cab691a2da4f4acb121575b49e85b8759593642dd731aeaaaf60f52f4345591ca28e4593b34c28444cb11590e344c5592a14738c418d3156578aa9ae08b10e235552e444ce50b6861942ab8baab211a24d553d4ef0d0aae44c44c71aaa2d64cc2ac5c8f156d6d28e02bcbf4a469ab638c2fcf14ed35)
(br 57
(k 8 16 0x11a6c8718a491a6086c8a315e4a823c69077364b116d1f21a6a48d954c494505591e49293b544495490ab4fc4fc71a6a2ea5245256d0794d45b55954c3d4a117e23452a6a34458a5225611355c9d9c6292688d3156a6ad21c61169494d24a4acab8ab93b4d41ea94a7e17e30456cb595612a58821cab5bc25c8f505870494972c422cab0ab24a3ac7a91a092aa212eba8aa3bc9a9465c8b69532b62b69a85fa7a55cac9e219a11e54cf51c63443444ecb12fc55cef0d134c4eca986097e34c7713b1a65384ecaca5238cb71290bf54cd74145ac172859351a6788b589aab64f438d2b5bc1de3455b27a2b295a520bf1a626ab6b4e56435d7754d550ada762ec458bb88b2b65b96b1251794d45d4f50f5565531351569f8b5b2e3364ec3d4524bf54d6d0f51564ec529de0d154c29c4b8a156c4f57734d37)
(k 9 16 0x2f4ab8718ac9723b85c96e15e718b91dc498ab04195e5b823caf51c0eea8b167a8504ac8c3aa24fd5744c2dc54c2e5491dc2dc92ab29d819eb687733424a2aa38cb95649eaee2b616238c558b911a24caf3d4292126718a49661ea334528b9545772b22dc5cc71a8e9d92e0570b35dc9704b97ea384b956758789570f126aad8aa8812e42e43d45cadea88589510b31460f6529022da55aa66b85dcbf22620a3bcaf0a315e0b138c498f1172bb8ee0ee2e4cf0b10b12e4558f50ab1352fc478479a657a8e2ee16d5049a8bba0a668bb8608b92bc259ea30e51c4a55113d54d3b15b26a19aa89d62b655ca9a264b8898af0fa1e2528565552265c8a099a1eabb854d251514d4504a3b0a9d96e1b20f92946c93f292558a49821627885888b2e4d70cf15b29c1fcd718155c2f4668669f20b9234c11b2b68788d91a22aa5c8c11563350b0c11a214a2acb93bc334608b934c14d4a5690f5226aa9412dd910c49b84ece30d14a44a53509aada7883e83fa6aa989484f4a0ada468ef2ac30c528931a212e518cf14e334558bb1828585592934c1627a855cef10eac8eb14e35c12a1ac61c7d21c3bcd70d72cc21c8f0ee2d8558578d71592ac5711e15738c788eecd84f48f0a315e718a70f50c1555291e22da1827a8439d635c53956418458950fe26a4685085191a2b6478b68f52ac5287a94ea8838c304559eab5850a7629456cd73bd3704ecad9553d49594226e688564812c414eac9560ee788608b14a4d369c2b244c5710633c3d4418719531dd7708351c51d730f50f5125565472ac3242ac4a857942608cf0ab2ec8707719a698648c11620e32bc5e8930fa24aaca76156528304e30e3564285293d456cab9592a619233c8744c4a4eb25c2ac9a8a99a63c4d75ec5d)))))
(br 156
(br 155
(k 8 13 0x14a3e456c668ad98644ce521a524b5846982a4a321863f8d61ec5d8ac8cd22658d510bb173434c50d72b258cb72cc0fe528b52ac11e6281ccab2dcad823d5b34d3f05b88e8c328c6b0f60bd2543d43b9460772ecc30952dd5908f2b607b146ba9862ecb10731ae2dc519561ea23a30cbb1971631aec298d5ad3d3bc5cc2d6b998616b30d3d16b2de6b88e87c93f565230ef0d18d76153d1cab18614aa9de3365ad7329227e918365ab336b1aea21a544cd0cd18619a6282cd6b1fc5b8d360c21ab5a2627a14619ac2913292728519591ea2c4ef0b99461862949515144c66a1a2322ea779a211a3bcf962c8b)
(br 120
(k 8 13 0x13d25422d550c18a50a529e47575255351751b24ac9ea7e18a2aa1aebaa5627e9e91d022ca360cb19754d42e428ca52dc5549aa92598588578912fc555490a31d62ea8e93b11d1d65b44897e9a85ba26292564b89554f416253a565e899306235570af2dc1468e85aa826b84c859ad6bb8698bf16a2ea2d55118aac82454111a2b66ba263125045fa8e26a5542bcb72321d444c6b98a4aa1a2aa2d42c4488870bb2544fcbf4745442fd354ec1325b8a11626b9f22760a360cbaa3a0a553c21c52a765f8ab82b8875442c4c544ce5)
(br 134
(k 8 13 0x2ea4a8ac96e16e5d83bc678f23ac618d72545caea4182dc5d92a172508a516c142ba9562b8d716e0f2a386b8b5a3a3ac8308339453c5ad1d1ae30c5b0b92ac51c314570d75d4539225185c8a31ae698c488318655d350b751c5d5592da1855dc618b754430c2e577315730711752dc2d24987f4d4ab17734c0ea5a89516e2e651c314771ae2e65b8ab265413340aeab861906172b989fb1e33c116b996e898256d38c48f963d4f12b29c35d3318f4fc5a45cd4f0c54fd7706b2e6d28c50af1462ac5515c6b83ba320ab15c958fe25653aae2e605553d2b2dc2d6bd8b58bb53c9f95951cbf)
(k 9 18 0x7293f1a222c69829cf53bc21d870b50d316e6886b8acaae2d6545872f60b755d7317553d2b04f4515ec1d47a8a516aa88234cd2a2c482948d0feb69f216a1827a8aba3a77895821d5b27e27ea792b61c634ba8649b21b47782fc912f45a84d495334d70ef0b207f334439164ac0ae7795e10e34477982ab83e8609ea2fc28caf087254364a51ae2564fc4fc951166696eb79562322b651cac9573bc16ea68b5a9e0d15ccb2aae9585d48e9de524345655ec22c3442453f17a2ca958ea0ef21c3bca716e7a83a8bf4d43bc524b109144c4749a946628688688da2645996acc86287a8d127a554554bd2da958aaa9208b1654aca30d12fc66a6a2aa2441d46d0790a7234489ea2564f4c50992d4a4851a6a77ade5c8728618f505c9ea77aaa5c49f877a6a29a1593bd551555b4b89651553952b15512b26aab9631574fc2c4e51550e526aab8d761cb3055cad895a9a555231325b87a9de4d4d10c696633426a669a21ea4d4ef0c118a334688b70b320c558da2f259451c689ea2f2a694f30a0a528c898b1554e55a5290ac9510cd4d57b30e1de2ca558b991619a9a83d4ab0ab5ec7f1514ad5708b15e2fc2562c52b2929195e1ec6188308328c16cb30912fd5717b4ecc50b915e292488ef19c0cd5ac5d866a561862fd8b15514a28cb284897e4f5311511733bd59226ab83bd5529a9d9631dc14672851c53d1d5ec55c61a562ecc50a11563f9490b13e44ad191a20bf16351cb9af617e9d92b4d44ec518bd8a32c6a39de4383f85f8438bf4ac4184192a24cc117512317e9d9ca09514a30d2b1de276598f217e2e25bc9da563584d47292a5d89e8a310e254ab2dce3))))
(br 153
(k 9 15 0x2b6055102498832ac56c2ec7593b0b921a3c55b69c2e4434729e2bb89e55c4b93716e0b64d469a7617abb97ead92e69c17cbb16d10d56c56c7aaa29b8a88d316e11e4b95616e4dc0f67195620c4baae1771066288287f5445444f4c54dc5b8d313b2d255d3529c2b63986c9066baa62a22b254c2fca7a1a29e3c53555c5d42549ea6a6b86b9775ec2f4ad8bb1ca3449d97734c156a88bb4dc4dcc50d305a90614120ccd13d1ac2c6359a25584986b8bd2ac4b97e0bf54c78a761265d96e9f8304689511515257709fa6e1b25c83e53754454c9a99a3c55b0c59631375dc57ab653ce50b91371ac718bbaa6b5812e34d531a2395770e32dc2fc9e9593c412a789ae9d8398d90f948c364d11e21b23c45b26a1e26984ed053941e24dce52fcbb1351e27589b83594f56c5ec7b0b914e7582b9570f629223214e35aa224c3d8c51a6bb8b72fc414bb434770b71fd752dc55d595445457b2da1863ad351a619e2dcb797b1a64b84fcb72de11a21a5baae2aeb5b2e0fe2dca70b70d36446450d35c2c49e9593c412a2fc5d4a315e25cd72b233c4fcb78d72dd410951e21563443caea15953c2f5512c42dca314929e63cbf4652b)
(br 159
(br 120
(k 8 13 0xf906caaa595352163146c9592aaba9490ed2ca19ebca3a4a86b8699912e69d8a7ab23ac1ca69869a822b2858599595451d0d3594b116e4d46292b07742c5da9e12634c31469b224d53b1351a6126a8843a16244aba3a2aa16e8e8b510e2443e46295e4ed5904a86b42c4385e90b4d4eb2fc5ec4ac55cf91665c8ab8b30b72542e57b1b225625caf47423ab992216e12a9a8c50b72cc6992b35c2ca9a97716242ceb4f42cc9d8628b60b716635d7b22c2cceb08716e5d817a4196e4f42dcbf42d13)
(br 168
(k 8 17 0x1b25dcb29690c2a9eab81dd0d3ac9b8b7854cb92f45bcf91ca5243e43656f0d92cccd03c8b92d4a49691561b12a67c8b9292489571d65f85c8af11d35cbb88e89110b53c5a99a077234859d6869375d45fc244cd1d6294504b56150d34a65433614218a5dc915a50d17254ca0aea0c3a1abf8bf10d53d6529a1725a4a995b3d456d3756425636653d735bca99374f42d6ac95b0ab94943494a9e2ae7a848a760ab334618a9a762d65dcca840a766b85e9eab48598c315617aa785ea766ca0a2ca2ae5ed5315369c172a985cb122b64c8678b759453c5e4bf5650d06648761c6bade4dd13)
(br 114
(k 7 12 0x4acc950454c9111ebd84c85f9f25a9570ab992868b294d16a9485d877ab69b8a684195754ca4820d532925a8bd9574a442c910bb4dda504785bd3b2745350d5e4d4886a922f2262ada6e12254cf95d425c21c1ad6f2744988590628e5bc8f16529a2de24ccd0cd34c3242b658b225f87a8bf60c2bca7857b0a82a5217656d370b317e2dc3354f17611d4acaf0b730c42d1343569)
(k 9 16 0x14212a398829021222fc4b89a8c544c4aa1a1420b6434b72144d442857a0a558b595b0b5b4aaca6e21a82b3630cb744d0d5cc42c831a65645652916216617645a6e10e558da075b2a9a8f51534c4ac9292aa1d62b241a9a4ead225642ca98ac89a88ea1ab48b4a6e2e46d05b84397226a5250d1262ac474b11b57b06b94f16947461a1a2a6564ab0599da15954c5faae5c96f0b49775ad3716c4dc2469e9de29a8684c9690993153509592e4345f8ab34c2e50b2444ec21d0b3ac5ec3e4ab0b711d29e7c93b4d42e62645c9562de9595b1234ecef08311e16e358931566985253b3147582dd0d11e54c54c970eb2ac34c558bf2e50b2d5750b70b725626abdaae2b2698a087c96e0f26996a17b34c910b50b9af64592b31455d0b0b72825c95b116252bd84e8b72ac95aae2ae628498ab93a1722649b98a488ab8869562fd0b12b09326a2e4388b12ac20d0b12926e3596a0da2824f5590ab2d4d36042ee2b65b839a6a42d5311e08d13a24cb711d42cab0d124a17e345354a417e2525b9a26984e8c532e34d370418bf42c2dc8b10b16e9a88e850a1695824cb726a558508598e2488958b708b2cc4acc31260bf2dd0b3145645789bac65dcd343569086ad20ada1ab48b7a829a886aea7599a0af61c558534a79565a4d710b1de16aba92e1161725586b2d22d24196e0b70cd13a9a91610a2d85b97642c25c29e4596e3147790b5d411eb18b19ae55aa624a4d45a54d1af4f5290ab12a27a92821c9d3148283ac9d4d464427a4b8832e6a985cd5353c91aea1562dca98ac92e5a8a991e2b22c482a5229a4d456d41123564b966465c35cab0b54d4918b74dcd9))))
(k 7 14 0x554eb1ae4752b2520b9a3a4b87593a14f274994d49b8aa8e52a623a554f94ec166b5b2e1353e4931490b94ec36453d472bc5247c8aa97258853c8b21a3e4d70b132e8e85e9492322c4eb0b91f239453cb49494d4929532824dc9597eba85a46145aa82869652524dc9dab22a62e44d45797a2a62f4aaae21d617aab8459ae9584ba922aa4745c85c9ae0ea589f29e82e4ac85da6e8692905eb0a9e93b12939513)))))))
(br 155
(br 129
(br 107
(k 9 16 0x26d5127a17a3f88293d46425a4c89f0992953514734c2c6c292d16312d14a13647ada17e46a7a30a0ce9e9de06d29c29d4717e27a4b89f34c51c9ca320a4922246aba0a17a9292d24209f4849c89129427d6554416d4b4989362be3584d8a7a4aa885a925464464b69812a295a66588414c28c92328285250523c52aa21624e419cc34f4b48bf244284588994b42fc4fd491726684c88293e6085f89b14e1364ec8f06b27619a4d93e5a98a1a64644588d8bf53c2fc669510bf46451d3d05d5774b53326c09b1ec5fabe46c4b4d326aad84e46698a9885aa768082e4971362cc2c4b68a541415126c4141dac64847f27646c5848c89b2c62caab94e4cc95b3614e56c3146693646448c5a89f4ec60c3f8b295329ca391634a2be9e8a899a2beba94709b4ccc1a9e0b31ac18c9b14722c4149f58c27d6d61446c66919404236ba8cd08d8c313627d5118a57d051754ac2146294d2ea8c8aa8b693690817aaf963544aa8a8a42595251f4d9)
(br 102
(k 9 15 0x6b09b27c4785989f4044053d0c551c2922e46198a2fd3312b0c51ec2cc6b0c526c558fe09f314136618c523c26c5f0811ac1fcb33644cc3f80ca728fe5989887d0fe3984087d1660fe508a611a09b2424b49f1cc14646a8e2a23f91e0fe2046b2c42341364f8c33642946189d1fc0911a44fab232e6081ac9f081186599b213ea481f4c0ab65c828d2d12d27c8d93262827c9892d31426c4b4b357c69a0227a06b5dc4f921292a883e91a0d628c4f95b1726281acad8a33144841ac9f26c46abe03f0f630c908d627cd309593e34c525312423f96216209b2c451ab2304a785b2924c49f92d26c56d2b1cc56c7b27c5245c84fb362a2ad94b5dcc51772fc52418a4f965564c303da9e07b53c9593e2fd5f0c50c530c26c6888d2c44e8a48b917e30c8f0d907b1b226c9f2956d4cc7716d0a315116d234ab23c3142560c34ad973144ed351ac3f93e05cab628c9d93e22c4783644f98a618ee15b3145588d0c50791f2a89622628085889f36418662a6a29e0dc16c9f2423f96609f2c4559a6055a66a8851a6a0e2808d309906893a558fe122264c52fc57)
(br 97
(k 9 16 0xb684b5872daadb4e2fe56cab96a0c54f42341f93627a3b9350c1b4e34e3f89aa0213a629470d910d51c8f4644f4a88c549428e5a8772d296ac606c98a5d41dc6ca96b1856cd92764e8929da4848093e5851b2ca55452d251251aca389295117d24a5d51956c51d2d15b4ec908bf2dabb93318327e4cc65c779190929da4844e8ad98a2c83bd5b0cbab62b8e611923c4ac771369988c89b305a70ef2a24cc3f0968d2a4a24a5f83b8bf65c6b4a490146417e1fc6b4cd4b027e4eaca2853316a4e44050d26c5449684dada34c5c4d1a321da77ab6bb8a8847a665545b597059a32ad9223592d1b23b8ada564ec4d88b314256628d31de22c4785c88f26c4ac7f3b44ac19d9725a464998ab2744ac99a024f815cef1361de1824d8ce1824b89693324226c8f51d5914b1393b44e46cb2e3162c6cb91b59432e629354041b23bc8cab22fc4d54b1355d48086c88c8d95645f8519194b49c98aad81648f136a382c2bb95719b2eab69362ae8c82751906b2fc60a961973145f4c98bf5b55b4cd31)
(k 8 15 0x5dc4f85b09f1ec1dca30772cca38468d3155256318b30d9314a702c5193249a89c89c97a3244e48c96227251827c64a725398a14b4e4d30519922c45597e20a5940774fc9f11629cc51a62029a98224a5949a9b226613e4a8ab14625a628d15643c89d159266728d912d116394c12c42cc588589ca274314a38ed16260a0a058ada998ed03f314bf26c29c5f92d2d228c244c90bf26c314ef0b11922f414e4a98a6c85f9a618a9a94a9886c84855129c48d3d0a73b4544908d956c27cad8a72d416a53a8e14e0a3aa2628a894e1994f43e89f2ea6c93928c175365250d94f49c9621511b2b2a9614626c2ad3317729cbf53c5941e45884d9466c84f9822725fa622661a69c892848a726286286285952b6349113d55c315335444f4628ab3045444acef09f314ed1252725884b89b05555f26c812da3bc628779a22ac27c1cc8f12e29cbd36409b5452514755521564b9))))
(br 141
(br 119
(k 8 13 0xa88b92446084a96a29612a5591d364254c50a7a967188e8f560c5d80ed65d752b65453f1550aaa7e8eb06057d7553cb914d3d48ea562a2a496213a15626c910fe15f2443f858ab65d85896a23a6297e09b1fc4a88e93b0b135c14ac2aee488851790b71726b8bb91e2cc2c4c52d44e89c8911723d4c125a0b30b955462a3a09b2dc214ab06b0fe599ae1ae2cd3b3653d0a505c8e35540ee529b258438d494742945889eab6162a88ad9da6b814aaa9764f4718ed3d521)
(br 89
(k 8 15 0x2924d4aa93d16927630d510a49e25447f13d0573046d098ab6728489353345e444d512d2525210c526a4f44ec898cd544d90ad95f18a4888e8d7226b48ed14927e3e4aa87f544524a893f2ee9e85454127e4f44fc8eae21367c9b2a785e4a4aea4fc4fcb911d4843e4315491b26685247f35d2312d0a0a32524c698a0c14045fad22ec678264b4a262e46b88099aa88a4a4204ca26b49752a22265c8a8a32484ed43444c6345ad3d2b6368ba8a516330c3b51d16b44c4aca49ae3f88299a2be30a6688c95f414a88868bd2e23e4a4b1a1512dac68c5294434a891930a1775349e98a5c45ad4927eba9220c328253d2b0c52be9f8f936419aad88eabe90a721131fc26d2119a1865049d890aee3e5510bb19e14e6c95b4d44745dcc3172334c509d98635c4d513464b5)
(br 149
(k 8 15 0x16b19a5586194719e4d8508d725c594a70b114a5f851cd70e626c619721625045f8a69652e40e65b8ad9751dc678bf0d72accd0b952d4f04aaea4849e8a8855a722da588869f2364cd05fa1a2ac13662ada5546b9212e4334d3986c08459ae2d63994b29c16a3f98606b534a495625c5549b04598626ccf0cf14b3154f03e4d9594554a7ade584b496e0cd12162c7314f5d45d49b57d1d05c94e26c5885896e0b526c275550c11720965e89b29c6b15616f26cc30588cd62ca5921139162aa8fa04b0b11cca718619a4849c93613655855a9e1625b9421212c42f53d0b1254669ae7a82b8770c657c57c730c325c358cf06329e57c57c6b3165ccb71972be1fcb78cf26d13)
(k 9 16 0x5e8d323c2c43453d0479a69086b891414a70bd1a62d49e8b715144c9717515112a86949149484474d11f24d89e8c30f51ae829131623e51909e94e5bc14e3da8e13129c718d725d3505e85ea9ea495b11d2dcb288c89c98a364950b292214e6ca6a0b70c553d971a62928c8b2a6a728588a68b129e5b856c912fcf912323a4ed211330d11b24645d88c97a34d710b129e554f90d31b256d210cd242a8aee29e0b129c2b86315b2a26984d986d38688f911e6c826ca8b4e5d8d3a4214e2fc244b1176176908589050cd60c90a6613629cd957c2744b84b8c197230d330b11724d85894e26621a4d9760c697aa49350cd3e4911512b69084d89091e6c99edb8ee18a6298a728f938c8982da3b8da4d835c1f8ed5b47f10d2dc35c7189e886a0a4d9130b93447ca320cd3e41dc48a1aa8848a6a1f21c69a9b21361365b9352c2908898a494f2ea44c9ea322922cab48a393d2928c9551b433417a48a9212286aa236428eb285bc732ca6c8b795128eb4a6a2a25dcb489b1752de5ccb71512d2a396113b5252168c1495b48c9ca5c49c8f9077434394b690d0cd3e443457d4927a276a38dac68304a72269a82ec558a728e9a8f93642920ee868a72447caa2db9162262dc6986997e12e55825cd717e09735cd3044c972fc98abe33c16a898d74d4628bb08e9312264b96e398af8c19ae2dc5a4908bd12225c2dcd71ac8b0cf266404588619162be5f8c50c52d25d830c90931284998484b497622ca50c52664c853d33274b70c30b72ecd91dc3d48994f0d30b135c61aee1865dcc50c307326244cc51a667819e898e634c5587aaeeaf91e1b21b21f2808d61564c47a898832a9e60cb713a99844cb720a4f4504afa4213357da52ec5d47282c57517344d6910d244394b51b26282425b8d9122cb8398bc8c560c828bca4244d5f33c25c6789e8b11dc6b93134c1228693316a4855126d3f))))
(br 137
(br 144
(k 8 15 0xed296bc85b826d6f564b08ac8b131aa095515925a13f1dc958b3554d957c52c959c64a452c3049685d92d36423d6f0bb2e49fabe16e4e49b4f4a11723245888d1b22de6787285caaa2aa7a8ae172364b4b422d25b86c9361420f2768b485bab26085b9b21da38c9b19233d750caaf256426c26d55364564529761ea336ac9421626486b9720e63d45c99eafaa214219e30a5bc3e93e3f8948ed1293045891a252bc8304af8cf1fd5904fa524d8ab9550cf13e4da7216226cc91510b12345289b3656d14b16f296678a59552a6b582aa5c8c327c5b8a138c1023655f15f60c5457317954c4a4b52ed35)
(br 120
(k 8 17 0x9c8b6aa257c2dc2ecb34b42ec5955109f31466d5f15126d3f0c50bd1552c42cc4589b0b527ced12d13e59aa22549e8bd11613e518c331413e62a5235829a2dadfa32264aaaa236429a554ab93e9482c49f4e4314a8a7a2aeaf8fe2321234f5512aa18612a9dada2a2afade1425541ac3387f14a628c117e25c52c5bc8b30ce34ac13e8c8b10c11762f426c598bb30c3045d8aaa523eaa257c0b21c4509795444a52d1295a42da4da7225a8c98a728564c50ac8519720fe528ab902628959da1822fc995450d)
(k 9 19 0x26c27d192da6882e45baa630aa88cf2cc4642ed5115111d614aa850aca6285444db0a9485355154c52c3b8949662d4cf3945bc2945a8e554419c5bc3f8ae27a5b82dc6b1cab28a585caca5549f3143945a4c29712de62860ada9484647d0d62dc614c51665bd01062aaa2dc6156d08b594d909f15130c1224f98a2fc61cb738c30c5197309f12a1fd6f13667a5609f5445b91d09111613e3f82346b11e2a63f88b4a454cbb1511292cd8309f19b4ac8eade6285b89f060a621669598a8084a49b12b3145b99e868404b51b233c2dc2dc6293536431557135072a3a4d4c52beb49760cf4d45981669a8d6cb85a46b2dd4b05716e57d510cf17f19e61cab97126433cac9710c295719e2a2c38d6b2867a7a6285b8a898616e33cb30d90b74f427d651ac5945a47331417f594ab8d927a35936cb818a4f84893636445aa2b78398cd9513025a41cc971ac598d91165cd5f4ad3f04caa22de1ac4a4a89764f85896d33c0f63383587eaf84f84caa218260d5f07333c7706b30a2cc408ac97a5889d2e2434a9aa2136768a89c62562cc4d9b207357c4f97638861840495324274990c933c264b50cf5a417e4c8bb0a31324088b4a4294518d71666ca6a0bb55c1f45f8b309b33c61a5625668827cbb09f1b25e8c309d2cd710678bf16a3e8a59869a85bc59a566ba3225619c1326783d8ce5987293f23c4ec5984ac731ac5d8508368ce1425d9360bb19ce327c13e588a51661627185a49f57c5d91613e09f57c9a93f5bcd70c916226435ca10458651ac65ce327c4a48f0c92a62cc4f8479625184589d1466c8ae62832e4fa1a21a59838d3b1169a84343b85322d530d91369f827e358d11364f8d909f28c17aa993527e3b86c90d22cbb09f1460ab8e62ae519736ac6b0e30508ee254594a31ac57cb365c57ccf0a31ab1cc9b17f2ea5a45657322d2b2dd2d)))
(br 145
(k 9 18 0x1566c8bb94f1e45f83b8779161de39a3a3d46b819ea78bb2e4bb82b65c8f909f4ac9d9462562565c9491f2589e2a8833d5708b364cd1590ab17e2ec2e48f4fcab93b19ab788e8cd3942be29e4355b3362a22a25daee62c772d62ac1aec583350d1ae05b53ce50b13e55b0ab5ac2925c5592ec9f0dd9769fa6615615b2ec9f8ee2e61bb2ec773946b8d90c5956baa663349f04fab6ab89f9e22cc3648b1de17622c9993b19aa8ac61754142ea5296f4f415527c4348f15522c544852da16eba97225482ab208b0a51725daee0608fe958b705d96e3b8e308d5b46986c8e33bc731494ed1d0c110d1052cc9eaa211e2348b08f08d2cd5f0b32dc6999a0589deaa85dabe1de3047d03f87357c7794211e284768bb34c4a450839929554b73d414e95853ab61422041cc7d12a4f84f4b106c947254508a893e958fe16d1de5591e11e9d856c9e96229c7b35d21059829d1d11d2cd8b12c4fc475212e462cf50e3053b168e829d8b3d47305c5311ea1714c4484b91cd5b15b0c2ab65c9662d85c8778294f94c55b0c54747b059b1638c3143142c4629663d8b756c5f99a05ba421ea61423d3d3bd5b35c5245c9630d914e38d1d09118227c524909da38cf50b9163474b30b111a34c5b8d93343b4598778f9242588b19b26b8b18d74fcab0a899a132334730cd2aac58284e319e2dc518a73167a8b684f95b16d57d9f35d2b11d2425243942e52167c2be34c5baee4fcf50f527e47459ac6292565312ed39)
(br 149
(br 144
(k 8 15 0x31628427c4f58109f294949ae14a9c8618ed4345446caaa0a735cb9060aaa598f2508b72c5551ca16e4287792a6185095526c25c5386caaa1cc30c9b2d44b427c5aa4a554a504d8d316e1fcc34340b9494172928e2a88949a633a5b8c5ada12a8699aac85b84684f8a726c5ba663bc5b42d26b96116299abe182186ac84a9622d4ed18b21a678778b738c2542555514e2944d83596a29214e6c8b935c614b34f51d0ac93e0c10611cca70bd38c61aaa13e688950b10b51822c46b26c554590ab1361491e4b113e4a49c8d11f4554b6899a522be9c86793604fade6184f8e60e65389b62c3e84a47f0a99da4a4731c633c2a23f9622da19e698458773bc554e330c1ccb70b119e4dab25089c9491f24a41e4408950fa2da949626b9ea2921292cc9f05093ed78538e61425a8718b31621c63b4a113e0f2a88a7252ce84a4b50b729c4589f35d3b)
(br 156
(k 8 15 0x1ca0ad98aa6862abe4a59f14d52c2546289b18b1f452ca11aeb299a16f32eb28c50d72b65ad854f453461d6b2beba86147513e5944d826c750b1314b29160ea0ea489321b25284c96a2d62545ba9a5a58b27e19b16d4cd8b52ca98abae60e51b36359734e2aacf97356c3bc33a9f89f96ecdade6183983f9650b361472aa21ca2fc3947734c254458e30c309f28c770c32cc30cbf31457c14aaf8ee33c4f89526c52cb995b2de0991fc1f49b65c26c39abe13630c952dccd564294334b518a5542c46baea21a61457cbaa9a5bc5bd5515b0792faba96f35c29427cc50771ae588629c666b3e31619a5986698a146aa8669ae6c82c48b12226cef53c26c5385c9c614e0954045c8a895927a2f4a70b933c66d4b62c6b0b2b1617a316608d119e57d75099182aa8fa0678b91ac3bb166681acd311a2ac77830ccf1de458b70fe2024d92919f0c13bc2dcc338c0e6af88d1a62dca72843169e8ed35cf5)
(br 120
(k 7 11 0x5f8a887697e09f5b4b135c0e6618a55446c9690c555d7517511627ca49629d89682e56f5d51d13b12d35c265332542769682e53b16aa891d27e9e84d430cd323253d1d11d2e54b16f0c28fa9993d16a16a19e8685e9462aa5883993e5c85bd1d30a554b695118aa7827c5c98a9d85f85a92e1dc4d8a3116146868ad93f1cc04593f3146b52c9f30d59)
(br 150
(k 9 17 0x69cab97305c551099464b6a66c58b9ab631638c4a9823363bca8ade0e65bc679475fc1562c4458771c45a4d313e1b24d8b316931427c3593e254698e61325f8b30d32ac3148b0b30a33144581ccc52a24f8ee09f12ace861873314868b32dc2c26286283bb166c8c10a12c467936ac80fc16e3993e51c6785f0b13049b1652fc5986284c9461022c4b715b1823e49b0b736465cb30b333c7716f28e45a9e66854cb688b0c528c3caea0fa588458a896d364cd0a718a3653d35c3243646687186694a4f88b31427cac8c95540e6528a3284314529661a62d45088b13e2cc669f20a12943247d232314b10d31460e327cb78a109f2dc731551423143b9162ccc316f0c351c9e9ae9d8629011612da5a4a797e09f5a4d919f2c4aa9650c09550c15c4c32c253d4b07d18b3641a22c47d1828c88c8d935c35d690b72ccaaaea18a0fa3141826293e3166c8a74cc678b79c614a254629da1b2315651662ca3b5555651d)
(k 9 15 0x3593e23206b34c7caca5a51962c2961f58b5441cab28a893e0ce5a98a618a88b901acc35d4b51ca5087285946b2a2c586994257c2ca3b87331434ca68609364f99a09f30c608e50d113e6745a494a1a2a2524e50b904d8ee1cc9f0d610d1dc729462fcc53356d1192a204fa3209519c9b1a63583eaa218626c2c4608fa33c7716d06b544a762c5342e55104dabe1caa896d5649e84fa52509ea3163144344f99a19a7185946c9723341dce528c29cab04949f1ca21a5b8c13349b10d2ca5f854d252da534334b7232162a88a3aca0d954cb2abebaa9e2b253434c8c8e52dac596921a2322645c98a1a6434394c53345d45b48c8c562cd905b84fadac590d09b0e6629828e89e84f99a36413e8c8d30cd57c57cd90d95b427d515d414929ab595123aba8cc9492a29e9826b82b66299a2ea2b60d656d653349b0aa9332dd7d2965d59730c26c30c4d93e2ca5c89e98635b2e1a626ccf5fc2ca61ade302614778b49a6b586690d09f21a4d93d2aaaf8a68f909f03147733597062ab2a890216229a669b23bd4f1512d26042c55504f4b52d210127cb2aea50955564554778cf53cf505d49b2c4a79ae0394c51ad650c503998a53d594cc564ed1814f426c77835aca4cc1ac6babe6c8358c51de30227a5557557cb4ade0c526ccf4753f)))))
(br 79
(br 77
(k 9 17 0x18a27e1b23049690258898a9218a0674c4b10b1474619ca0ea1025ba1a1b2494608b51ea1029886953f16ac286d29223a0c14fcb6a62524e50911a67c86987c8a1614664c11b2614bcabe0ee699514fc4fc528509ca2d5710989623045a8699ea2e4d12a616aa48f20bb3144749885b8c51b2afa7e13f4c4d116d54ca48619f24aab20f93047c8baaf8551a62b634c2c4c11723c85c92d1a6314750a48c52c45c8ca1ca34c3c8b61821722b658abe18a92858a5a18a528608c52b6698ee25a162948d90774fca48f95442646c99f1f2524d713f12d21a2e44358b14d2caadaae16205b4a4c5194b70c125a0b93050d1ca0e52c45ca92b699a19a2529f83c9192a24a46693f3046c88c8d93444e4a8a9216e464a88a496229e948cd09497629d59395050770bcabe8e8618a121a5b83e8c3142544a50928a55645a97225a3042c4d307d2dccd056d5f182bb8d335c17555ca10bb23c2c47d14e35c1f42eca134cf50b119a162688a515616260858a3a2526188e94e1826b8428bb364304b95b521)
(k 9 15 0x31431559232314668b94341dc5655f1ea9f8e61ea464d7242b588c85acc53942dc2e2aca327c88c89d46466ad6504a69514341c65ba424fcc31ac32ea785b8911cc262564732e4284f50b916e16e0ee629511cccd05188f544d708f1ea2943d4d734c2b26296d10d4646b86b9ea618d70ca3985cac62442424349f9ae6682e4908e63b818a435971cc6ba621622e5190f90774349093f1051ca0ee868f9242cb9862a22348c8c33d46b56c464628d314e3442924896230431452d192e462c5dd4f4742c42840dcc529e3045c8ee38c3587f3347b0f521a4843d4399a21ca4844883ea3a5e88c9723341fcc308d35c35cd308d0911723445a8f54646685a9a630c8f2ac3d43d56d11d2945c81fc2985c8f538c5246b55c38c484a50e32427a8b908c3d44c4d317247808ce30e31ac7a9860fa2046c86b12112a54ca48e530c1f54f0589ca344a99494c4474929221a6142305512327a8629723bab227218a2842348f30c538d109138c1ca7194a242544f5414bb))
(br 159
(k 8 18 0xd91953349892111e35cb08bf027aaf936d3b2e136a8853c4c5572821425a90d26c2ca5f96311e72ab23588f14235c98865d310e55e46baea2ea869050d94849b57c1ca3e49b09b35c26c6b14f5655166c5c425c5588f0d3ae2564a0936cb95305949b4c42d5590cd0c996e988d709b3d47357d5b09891d21a2fc9b1791366bad61ea56423a4d8c32a25b87a835a3a20a98abe5d85b82525b8cf3348285b97e15b19a5b9ca4d865cb705fa1a2d49b177136b598614a2b24f49b2ecc509b156094ab64d8c32ee4786b8bf1360d64b86babeb5826cb117619a8682e458ad62ed651dcd3)
(k 9 16 0x1ca26211e2c6989f2ac85ba0a2a235d211195240fa394564f94643e52162c26c26cd111d3945c5311211ca539760b726c5d8474b718a2c426c7a8a52ec16e66ab60cf3349b2dc5f84798a14a2b298976b89ca2e2474bd01ad1d2dc27298ab61e25c8ad99a7c8988bb52456c4d8ad8adaeeac8a895b62d210618f619eb586181f9513e44c4b8abe1312c45c99e18a2e434c6288e98272b0a1f21862c4e552423c3ea424d88e8a88e552447414672986b882a261b4e90976db8ee2be30ca786795f26c5f9832422622ec6314d0519362ec7717e52d1d12135c26c2b84cabe14a6799a868868b912d35c296bb8ee23a7283b8c525a0baa8e4d84d969175524698949490a71ec5daee5f866b0a868698e51ae1ca56496a8e435651bb2b6a7ada12227a3d45cab258c3345a829ca108123cf54844d823c4d9393341f4509ea3142d4b297e142539ca1566b85dccd09b35d0d08699a136594d71723d4f95444b4988e509b2ec5e94b0909362b25d90d5441862e559176ad86b85eab2558ad9a65b8688bc89eac609eb693111e4d8bf00f6c299aa78b28c0a0a988989ea1023024a9ae1ae558c094f262c9ab60d94f45f898a0a2b64a8e52425d818a2f286a3a3d4b688297f4c49b09b2ec21a1a2988951f24844c4f526c2624d976398c090517e17921a4db062ed4f0c19f2136908bd35d9b57d53))))))))
(br 163
(br 149
(br 134
(k 9 16 0x11617e4b4a89292bda90910c935ca30ab1365282dd691692a27c929334334b291b2665c8244c315619a4b8618ab2e41726196e16e17c7195e14620cc315e484b9061a424b89096e1865f8c292512d654cd1643c49094e26c0a320c2dccd136968464af2065397b53c52caaa52ac8b49511ca55c969331332a217a304d70631ae5f89997230d750bf1862d23162fd41544abab21460fe5584b4a31565f8af10b35c4cc970ab5045a4c125266817ccd0a30632fc558cb8ce6187195e1333349714ea5ada101101305993121e42fcb90b7564544919552422b2b4a521222d4544c31593c49085f9827685c84594a2342e4d109930422c1727891a5e94e7584a8b4a9626617eb49592061595d53f3345a5990629192fcac862a96c68334a58c32ea999590c54fce5061a1610628c408952dc55822cb70a52ac578c327430c579422d26289b0b7246314558a30bd0d12145797e14a2bd59296538b2864aea314c14b531)
(br 90
(k 8 14 0x508b92761722bca713606b3c4c30254a71729d8ab14ea4aea4f4909ae1564ec4ecd73043946ba5212953ccd09d0971365c8608c594b62cc130c9d8cd1ac555290ab0b9554a706095612a3946893a3c43c4a7077aaa344b92523e81ac5e98626c5c8810d14a4a113b12930c7888119a2e4c55640a335caaa6a29c29c9b0ac92a5b9293ac2e4778588f929c3449b1f229d1b0991363584186b27427453972aa89984aa2a558ac8b78d6ce8564790c11a4948a5a323e85643f89b54c2c49d1593e4c48a7a361a2949421022ac9491935cf5)
(br 145
(k 8 13 0x21caf16e14e6b8bf0d91210a75548726214e6b85f8fe3182e4454f512135ca790e1ea3f9312ac3345285c85b8fa25a988c61d64382594231440c454909023c45592935c2b25c858a9e4c43f9de0d74a4558f10ed0ef35cb90cd29e2f66b8eb62c9886b8cd172508be5184ec509722427a86747d13b554c58ba955142758609573d4a709d94e628aba6219a1de909c62ea5448199f19aa79160f562c2ea6258b2ca7592914e468609ea5b4ac89496eaa8c59593343d4468cd1f25088a9550a8b1675a9e14f2e453ccd3141c6969574c483)
(br 178
(k 8 15 0x688aa9ea0a75542e4a15b41a275b1631465c6b62cb48b4a62142a782dd314b42da2fa962620ab4b4a58e5292c58fa172364a498a6684b4d109d12d262454951a2668989ca5f8d70af92d53cca83e52d22ac58a78a79566b88d8a59491a2c58b90b935ceb0668ab25a648791b23e4454b905fa5a314e34c57513f1821551ae759b20c55850315546c0c94c46c9460952ac4c5891a2ab88d9d696a7a12a12a3e8f90a58fa728c59a22820d34b5531155cd310b11f22dc52c6925a508668a112a25a3e8b48c11b2989031161b26895623252c52ca12e41165c83492a628c585ba624cc2fcc50d10ab395190bf18aa894b38c1a23949d2064fca58e355559)
(k 9 18 0x15126a5248c98712d28445475ada2e217124aa89d62b252d75075ab222a66adac58ac96d2821de29d8b3d42c45e87798614e75864860ab25faaa0a518678a7616225c3d433896aa655858896956538998a712e718a5a529887193114e26252861a7617e6698a12e1a6a9858a520c325cf11152fc2da96949282464ab0a495625d5f35c146a8851a5a2ac438a88fe15f3945a451a5a4d8578eb1221fd1b15f25a99854494a2a282282b484d9623e52d0d757ccd062955454624b68ce955181314b7ad29689694154418aa8abeac82c23c55f28c2d6af9164b46c96e2e42e4a31e214681866a363ac2be5b8a34cc62ccf085a2a61c9992d2be5390616e4c45c8c516221c6b89985c8c520ca98b129c57ca091a106608a992d16c9b0718eb4b40ef17c3ca5a5184d88d08d17233e8594617258a2a09b3ad1b18b2be9997e0b4aa650458a5a35c78949169544818524d70fe8d85a5532be2c5152ad7553c4842d27ab3a14214b142668bec584586cada6b88aa6210640c2be669514cc5553f0579ae2aa35d8b4844c4af9552de8a82fced2420f26c875304b90a11ae0ea364678b14c46283f8d71154c45889898255b3218b2e45a44f4a1266b78c504b96f1f412a75aaa62c5bcc50c45ccb78b90c9172aaa2a4e8ac96919d3169093b26231415e7aaaa7186287d14217e25c1862f55518a21d591641862c9ae186468544bd1165045888d3ac35c31559304f1062ad222aaa85f93107597e1364baaa2ac3bd8723258856cb4962a582d28a9de0f12d25548b52c4f429555484314989ca618554bf27ac4a520b14a442c58aaa61caf821c8a97e35cf12060cd17e5d5690ab57d3353d7b)))))
(br 133
(k 9 17 0x52c156618ae2dc4fc870b5266a9a7e5ec4fcb9060a9698875a6614e9d8758cfab2a98a60bf1565c8539d624a4cc4ccaca6222a9e90622a66a9e262a5a7e16e2629fa665ac9d8868c62b25a8871ac57c558a71352664b49089f8f14ec4944b53d2d26697ed182629f84fc6b33421ceb13353cbf0a740d9711b081898b1e262a9a66464a093d53c1d668a5a4849b12d24229e53830c4394f2fc484a718c4b49094f30e17e4c55554d8b14f20609b0d13ad0d1723c43acc385854b4c4584d340ca72f61361d653aa61312ac96a7e23603ca62a9a5a5ec2f492a2a1534c53f0b91253ac9da425fab62664f462cbba424c42d47c90d4b44cd4f18b15510d4855329e68c0bf434951752f49e886a423e52d09ea42bd89e13d65ca7834d2d62c4842fcb4921435a30b913d4844850d5ec2fc4d92d30e2664848312ea98c612d2ea8d8758b12e4868cd24227ab084da9e8181068da7a1569096116d2628691908326ca79166b814610e5599a29461a5a1868d9210634ec27a90af653ce3015cb495698840d3127e4857b13127a484d717b4ec1ae5593b2d445423c23d2111621d7b2325c89f8518c30c352d2d2422426ba1a11526a13a92aea5bcb495153cef)
(br 129
(k 7 12 0x4c49d94e54c26d1b0a71d630c66a1a2624ed7f0b919a4ec8f1190bd1646285791a2664d826d1b21a4c426d332ac20c9d8ab12d2a24d4eb13b61ca753c06297222ca721a2ad235cc2c2cb9465ca469e8b0a6226c4ed19131204a985a58525a0d34f5230b6a7a4189e92e27aa48698834051b0af09514e2e57514f28c48d05242869ae1394c49d90d1534b48c921086a62172b094f024d6156c869ae3125dd3b48cef)
(br 141
(k 8 16 0x1ea3943d49e89faaa4645d0554f54fc628eb2325a90d0b73469184d9162ec8f30e0bd23c4595612368caf94e1a33349e90611e4045d8c50fe5f82fcb7086ada4d88698aa9a9e1ea136a7b2e04a96e48c1169194e61c2dcbf12d57d4f62c53c7585f8d312d5b49aaa62a64784b56d0aa9ca3e48689e2be9093616e3022fcf54fd5b05f8b126a4fcf514948416e34cbd1235244853f05aa829aa7a2922a258a32054d4f314bf15625c91854cc54cc4e4ed12d24653853a42869ae0f529e9193524225cbf89193b09122cb48cd06325c5449da4261da309192126a438c392e4342eca889b53c20cb763c62cbf90d11656d4b0af2fce3)
(k 9 20 0x2dcb2898af611e4948c890972584988c62622d4969252caa98929190b94c4bd0b4a92584b2a7e0b715e2962ed8f2a698829d8f2a6063234973ad0d096825a4db4ac5896a762ec4357b1e21310af1ed7b0e54ec5dad25f854d2d15162c26d7b0d117a2a686ad25585f92d1764ec5a4b115617ebd8f94643c4614bd8ab4355f53c4fc53cc585a57b5d50d14f4d426c9f9f21255ed2108698b26c55b460ab4b4a78a09d65a55335c2fc14e5f8baa7610d5e54b09b14e2dcab63c4d4468a49315a4a082b28c9561592fc832962d2a78ce1365baf615114e52ca084d96ec58868539eabf82dd7b53d5304a93112548468866a1a3192e718c38a8a761e24549996307b17621cbf055a66454968f929d8f053a5a4583ad331f24b48a90625a12527abd8c52622f6544908c618a86820c869d69f97eb981724a53922abd8af27653c484a58ab29d5b13d133434698bd84aa422785584b50d1562797a0b95ecf912121a29e2f65e9d62767c8c60813ac418869569f9ae2a22729d89da6627265c24c434ab0f62f83145b1562ec8f08c9ca43af614e5ec4ed512963c58f0315734e44e46cb1629ca791616e3152d05d9ea909c613b36429d3b18a6c95b12a15eac8bf14627a6b86b96a968988f552c4ec5581ecd91162aca08b54b4c10b527e2447a9ca1ea1ae9e93b2b230e364c58a30a315ebd8ab4c5390a7a7635c5c89da7ea889489286ba9253c6c8b92ac1566b85058b2527aaf68a8aa85858b2b628456cc5858a96aa9ea2ee2c23d9ae4ed213bd23)))))
(br 171
(br 145
(k 9 19 0x770b30ac9663b95521a958959ae0ae2da50872af2252aa8d72822fa554b0a7e17686a260bf4e49490d2c2226aa93310d53c19a99a9257c7a8948599551ae9c94f296959311fc4544a4d729e38cad85f8a70b7aaa14e9484855538d6d04a4cd15c539662da5d45b59f35d2b0b6a66504949214341b2af8555291ae9c94144c2745f85989597e56c17e5992b106a78ae17e256598ee07f33e9590535c2cc4f85553f1dc0feaaa56252728728bf13e438608774344fcd744c2924850d20a4a49c8baa765388985553b4ace35448d0988e538c38cb317258478871a1a13121a71a660e32b699929256166a5886a921b2988829314e4a70558f12824a4e511d40c7c90e16a3b42c5331b24a4d74641668c8b9a1a14f07728c4c4731164f83995e2cc5fa561e24fc3f8931762fd13072a622ca8985c93104093e5945890e9590d38c38c1dc4583b95e13e4183997e9593f045a56598519591b23b92909f38c4c4831591724a4b312d22d2b53c2725845fa5681827d4f17e2bc8e85dce34c5490aca5a4fc5796d12b2444fd1d12d4c42ccb94342ec7882c4418b327c38caf1462fd2b02c4e31429c8c91322044e84ad293c49f9ca1e226427cb92523250d44c5714913125a86898845a9e4ec8ea56292b994e206099a5286ab626256d492764fc1fcba83f9462bc5f8a74acd731403b9b29f92916125290a262fc538559ae13b5555b05e4aaa26908f91212cce30c98eb3065953f1eaa7815e72ae23e496868ac24a5310719ca2cc68a320ee19a266314d70bb4c489ab6242bd8948e352c2ccab27e2522fc538772667589494f16645a1a27e4e44544e95114e13e948aa9622a8b999e162718908a896221a2a25999e25a3d49d9c61ae2cd1562456ca88a5a4219e38c629552529d867a7e2c2276aca2a40844d5514b276b08aa84ca26718ab08b2525983f9ae6c8b297327252d314acb7)
(br 137
(br 144
(k 8 16 0x252aa8a9a9a5444a44b5530b712e7889697e17e2cd550e35cc54c64abe2de2166b98516a554599729ea1abdb2e554b9861d0b6ac498ed10b36430a85b0616124c5550b5e430a5ca7a16e2fc2fd7b2165d878ab69f84f46c90b54c4f4b92b621aaa8768d92aa42c9e9e238d4109e99a1722d23bc42c7757d7905716e27daf1691261c611a42c77ade1a249af20a15b55916d2c23e92e16e5447797e16d61c5f85f9875442fcef0f1172af9662c22c24f4b91e212e94856cb72fcd74ec13d294588c11293945c8b52aa85872872ada5547a91a172162af8b307727c2c46189f1722b9de14a32a868b093d0fa284b51ea2d242d552dd4b)
(br 150
(k 9 16 0x14b051a968597310608317a8593e07e1c64faa20e328c5889913a2cc2ccf146420c5cc588e327c9b0b314a2c4bf09f9e2126869830bd42c27d53176af87892914f38c4649f14630c4198a26c29a41a1632438cbf4ac4645c50b18b4acd10284d142c5fc9598a2fd5306c9e2106859614fc870930858ee17c438e30cd1a24984f966a58498e6056d2b52d6121a54c4345d898aa6b9835a522967186602b146718959b24a438cc515b26c10e0fd8735e08628c5f18f2a63bd4b42c4989f92910105f42c4fa1a27e7884aca338c6b20c21c38d2b12b28c498ad9292a64349b15b3acbf2dc28c6082d9760852f41322fc7139442d0d54422c3ac9d92b57c2cc56d2b2a6a58498399d65f89f92b13f1ac42c8b09936412a669464196e30a2620e60e64a8a113e5eaa62a659827d4b17354d0d05f8e62968684c93e3642fd3915b2caa78518b30832dc57b2e95841886abe2fc4349d1e29f98a14215e42c5d8d92541e4831690d2142649292140c127ca122c2bc2ccd924c2be3989317e2cc314c315e1066c9321761a24f90b1864e9de2b89589f062a7e5450d16f0b71cd531714a4d7)
(k 9 14 0x2ea3641acc12325bd2b2162d22650d544545591615545a4649595f43653d0c9182394aa93d1653653110d27a21ab28afac22e65f54d0afaa2ac8aaa625c8a899a2d4768931831da42cc1176868e51753651d05ca7a42c98aa69f89f8af97e9d97230a4ecd9544a6831485a7eaca561554ac5ba9627ea085e8951b21660c52ccb912a2a2aca569e88e94d1ca8c9e21822f616652c7294d4acf12a63bc68885a1a94813e2b9de1ca2bcc53bc8695311d31438c7730443871a3223a5b8958b9aa60d94acb921a2e6808344b71ca9487292b38c330b71de475871011c65443bd870358e33142cc5cc3fa56a88475733bc570b346413e344b91ca25678872851a5626ce321c3944d89f0c50fe3bc358c39662ba521874acd716c5946c93d4ac6c9e22563f83152b5bc5bc6293154c4990d12b16e262a9a0209f3145784f9ca2a6a889b0a896e77872a3271821c21cc5394344b72e21552b653cb7434304554b73bc6ba52418719de1fca888691d31424c4ca522aa3bc6288d0fe958ae1e2c78869ae26c12b38c951a24384d89fab652c7583f89b4acb72fd39)))
(br 149
(br 75
(k 9 19 0x13b0a33348aab24d42d49a99a3985e92219a5286693b2bc334679362a226c8593530c2a29489083bd7d38c94ab27a8f1052a762e43d4870b72bc13e858a30e22bccd07730c3d5351330c35249e936d785b8713ac484689292662768a94b1e213675ada0c315cad8bf08d4f4a597b5b429d5f15f5444747f11d2da2f69e95169c52d1914b14b276ad89d9c65b86205b3ac3ac5c8f1252358c30468ae578334af38c1e47f27c17e564759e229ca984693513b464e305887f335291742763585f13d2a22b8a705f19a3f89b2d4b30b91c60b94749494b1f426c14e8eac24a47197e172b781fd1d13b2fcb79862422423e83ea2a7a8be817abe9728a8a5ac24a41c4f13ad550ba9514cca585d4a8a66758998eb2bc266a895505faa242c76aea3343353f0b94842bd4b19e8e85441acb719e9f94d06b26c75ab2868608579335b418254ca4ada9089eaa20d69d8668aa8baa6a2ea57d335b45d49991d67c5842fab7ada4a4254f14f44d49995127ec085387f3d416a27cb94ec2502aa588e61ac0cc7f57c3b4872521724a4b7a2a5f8648d909d8ab42c2ad1d2a62a261a4212a4f87a93b1e45b44853b6440955d4a8a66cf8648b921c1b26187928c2427697e22a5245b4d93347d0af886b3e21c4faa20c9234324551b221a26ca48f24657515e22ceb35c36410d5d55f16d2beb4860a32998e51531535a4ac813653aa65c9550b113a555290b71de71a2a11513d1e5611ca818594b096e1364cc26d6157c779294fd31)
(br 107
(k 9 16 0x4583996e5bc68d3307e10c5ac7707594e27a4c84696607e4d88b06292a5acc898b0b93345d5312424f8d605c9913645890b334b3146304364cd1622625c89696d54c78aea2da102b08b721a3c45ca421651e2538730fe2dc1e5534f4330a71311464f88b16e1152044c5390c33c41fcb513921c5844a8f127c331514357302ca4faea35853a4242d870594b106b454b909f4342bd2917531430a4fa1622a1f47f0af05ca2a4b49f1911e25888696e21a21a668b90af2c4314f10969155bc99946ba83f8b1266136858ed0af4a44ec9f4859b0870ed27c5b8b78f12c467cb798ab9843a7a2d84c52d09995e21cc888b04a9b22c52d3342c53f0ed12d36421cb10ed16136458ab622ab78a894e42c2543648d2160e64d8a70850cd26c4fc8d1ac254b70b717d335d41ac57c4a8e621c1cd391e210a968af12d22c6153f4f44e42e53d2924b4a88a527e909562b60f11acb10b710eb7857c3b9621625ba660f24547f081133434254f127a62859a520e611a518254f10f23f8b93b4bf)
(br 91
(br 95
(k 7 11 0x598b907330c4ecb2a9e3140fe4e4a9966668b2a1a2cac589f88c93962c2e5150c509930d2d1391c659866a1aac8a78850ef0853946893620c26c26d0d2543f8998cd07330c2c4a993640a621022425c8ab12143459899a7e8e82664e83b93228d0d0a313a454810772cc1ac3050d26c4385bc538a317c2d877254eb)
(k 9 21 0x1721cc364eb1365393304d87d29c62955053afe7593f08685ca72484a71d62cc779162785393b2663b83c8c30eb28c1d8af096a585f0a3272438584eb21a5bc29d5310e2de54c98867a1a4d82e41729c916538be89c972142b7899aa60d6262564774344cc69cb78d64093614e1ac19a869313ac1623ba7e5547357ca7828c72a9e2cc358948f5071a5a988b0a3a6185989f0d914e3044f8d60ee5d4a310e75a9619851843440afa454c889a94d5d46c96525a668668c4a522e54b0358e6408b513e1c6508c530c4a8a30a321c314a5136172314af0b92964b54f21a18a25a408629722962050d0c5a524346b06b08130cb33355904099a28c5083489c92d53c1fc73294204214a11166187c95e19a146678c10a356c28ca727a4d8266b2a1a3149e9152a64aa6225227a908668af0d1394565510e33053927e7a84b56113327eac85caa6266a593d1554844cc1ad3f4342e4a98a321a3164c55927a39a3a4188a9550e33045f44b4813222cc2e461d2921a35894a6266854ca899ab98a689cb5e13f61461569129584c523229e38ca9a5a17238c9496618a4b472896a7e868c88c4ad21a2b297b2fe9889690d5cd5915b10d2b638cb096f29e968869ca5442e49f851a6a13e98a2a051a3a5659b1614c4a7a6625ab9aea1ea29a454b313b4b48e8474cd43453555484366b996525a1cd3d09c9724b453c6299a29e7a91d06792920caf0ed3ad4b16c26c27a8e89c9ea3589c93f25a53c870d10d117a9e8b321a4c4458af0d1255591750e322a3648327a0be3594627223a7288725a2bd4b0b91663d52108689b18b05f21a968d68591509d4c4262689b20d9454b3334ab))
(br 43
(k 9 17 0x2fc598f503b8bf62c1868a8b52525988ea1a554106c58a79392cc949553d5510bf0e69884a54f2da3d49e828d154c45b498a9613d36555053aaa0d65197e14b29c4cc9d1c640494a1a059a9e6688711d1f4619551421ca4544fa620cd4e4f51fd3509d02bcb34844858b394c58b323a3d4b299a6192d0f52acb495f2e61665fab20f2334564cf2428682643f97e27d550bd0c32841628a9661722744caaa9eaa22d51d1ea2e4364969d62bc2744c97e32e61ca88a59ca4885090e18752c4752d2541c64c8ab1862cc4cc9d15133c2ccd93341812cc55aa22848aa7a9a8e21660f553c0fa7a92214e0b63b95e5e84f45897a4a44e9d61692727583f8fa53c2448706b4ec2c4af2fc3ac1acaa97a6c8488ab09f10d29c38c8b0912c4bd08b1565783b93a2426884d46b1561f44f9b25c820ceb1160d65183995e6483ac9f1421425584f4512023acb315e13e22a38cb3162156578fa166204bf3348d0b514e2e4c3851a5a0cd2d23583ea5a53cab04f46b4744f4cd57c48420c6499a27a538669562b22b25593b30ca101acb533416527d3f0a3534335352e50d0b918614e9daaa8589c8aca9229aa58534a59864746b14b53c17a9c8c32967a85588b2bc29620c3d4ab30c5386194b2bca115f17e106a78f514b1066182bcb9475550831692fc2fcab04e93f1cc45abe17ea584e86c95e3252d4c4ef0ac8e64ec4ed3d0a704593e6187715921c8e8b2a9ea58a98875cc1864754b11d4f40d661891073254518870872e55913153c2544084a9860731164f97213e5994f33483094916578474b30b906b0ee6693e19a1165c90e045a52668669872e53b0870fa28c4594b262122778b32bc5b11d0399221661fc51986ac848a9e12230d3b09d21c1a44c88711a66858877146274428c912221caf2fcc5)
(br 67
(k 8 13 0xb985c9e2a4833c831c69c89c90b0c929c9689c9c655859519252534a9a960fe2ca40c9b1ca3f8811365f8a691d04a9569e9392344e51909f0b913a3048d09514d5651920c27c618475491654f4ab30e858948b7b1ea58d611517209d4549b09d3b42747f1c6b6840c7c8e52fc4d87f2e6a88718a8a7a1c6a5a6a1a285aaa1865cc13ab98ba8c12ac2e4204ab26c5349cb0e1a2a585894b0feaaada19e19a4688109b2ac20c558e213e53c7a8fe27aaaaa21862e44fca495661c3354f0994ed0b052d892bc408859723d46186692927a454baada4ed3528428c4743946b20c1222b25a9066188b0788e3154358b611511d4fc52d2d27c20ca705a906619021061025c8c329611520c9f93929666b0e0c3564538205534757313b12a334a791d2fcc5)
(br 59
(k 9 16 0x9b28c9d8732c457cc918a6093662c908a31ac578868a32622ea6282c45c8d64da660e69d8b2a160c11b2758b318a2bc71a964f86c86297222ca98ad9e238cc308b1663acb98a588b30c4e49b0a59e2186b08b9aa638c9f0538e3202a5a1a0fe262b983f9c6434cf0608d91624f82c4c110d26c9d94e2fa2e4cf0f12624345c97a13665c69ccf2cd5f0cc2cc17a5186b0fe315a711507f0cd14662b2e0b93344ec78a2aad83f95b2c418a86a022622e4358811e22724050d1d6146a5a661722f50b27c69ce30af0812443f87187195e4589f1911724d99e2d8598af02e4cd4cc1e47189d25453866a161591cc1cccd09998a0767195e3aca30b3186335211590b33344044e9d61b2618a71c6484330c112d4cc4e8a71b22ca75886a0238c57a964f84c426cc52964f84f94f1d65e8668eb2cc3acc90b930c2846689513a22c398a593e28ce30fc29426c27c3495e2626187292d52c186389663c82e49f0e3294314b308b30ccd06295e30c9510d10230c30ca1484cf20c14a1d6538e320c2e47316228c598234a757c38caf8660e63f8598a330cbf)
(k 9 16 0xeb0790d118a4a84fa423244f27a0821f47594615e2424d89ca6223a4c4ac97211a759161720fa2e44b1ea2bd4b0be0564c14644684697a758c51de13609b4841cd3d21a52d1d04558b2e426d0d4c42fe5bcb92425853b0bd1827a834452cac9824f88d08d13e5e9d6af8d604f85511a758ef52c5188b09f26c39847475aaa18229675a1a21a1a27593611a598bf95506891a59a76af8a581a2304eb1ac458734641cc608fe2be304ef0af982344678c926d310cc3163990d09e9222c44aa620b11022144aa621f48693607f4c4a50d10988e622cc10b11de23416260936182a588b62c136608be7a8598458b14c45ca9e0a50fa5e8b90268d11fcc109ea624d8b3474ab09507e13117c2145c88126c468409d61d69d875a3a3580cceb07eaf84355f09b2be988a78488c14c48e9563143bc4b1cc3e4588bd15f2942ad1d1fcbf0bf132344608c50c51722bc8d0bf0bf314204758758d92cc9957c1fcaf87315eaf8f91de2347588e95f1fc4b2165e80f25290b53c2fc9b03c97a26caf0a53ac1d65e91d29e29e6291a1f8a584d93922a9e8a5a9e6483989b29e22c1cc4d82149b13a454bf4c4528909ea4744b4a89151211cc5f89b57cab10d0aa1312e49b18a3e426ca7a166785a84693a2321314643047f1de42d4f07f216c58f21314647307d26c3d52127c83)))))))
(br 153
(k 9 17 0x6284a9191828690516d21a17215e28d0d05c99a28cc509f262204c153c83098868906a789f8e52aca9820cb29051465d413cab53d0d2425b95f16d2321d63b92e2a24d427c2dd4b2064d4eb0f52424648304f9562eea5a624ec26c868418fe2ec12c731312ac2f41e4b918a1d6608f6a58a48419ca3e455ab21564c45e8b718a8287c9624f832e3dab662c2745c8f121a26a22a858f2418ee22a5a44742ad1918b52c52d315d42ace510d5450353caf88c90d09b40c9729c25c4c4573161654a4204f10b714b4c50d12ec785b866c9d96e98a7e21a2e49888693d32443529131136a4aa626252c06b1cc98ac29d8f10830d68685db1610d5448c9493ac771492423c45443bb1e4d44c53f08cac281ab60e61ca4d8ab04d8758662ad0d11d3c4a708693b1d65ba7e2f24c411a7594b4344358b1dc2e4558bba1a15d0353cbf07f1361195e46290d2625b84d89896e1ec5f8988fea981fcab1062dc3593e2a24344d54b02fd8b1fd5316e4c45709f10d4042853d10d56c8c93125c16e618262cb93e28cc58d608ca624359b0b765c46498a7656c5b0809424646290d08698a2dc4f5194c463c63c4c4b712d4b20c232524e516e2329a95324216e8697e1a227a909510cd4342853525c7738c67cc18bf12e1824085f9e23461e252a6a161204bd10d1e29089a90d1463e4909720baa62868c196b1d69e94919710d2dd5b0830832ac2fc930b726d4f4fc5d4504af9192a25c89ea7e14616aba92143424c5c95f305030f521a197435310af8971563d45c5313359f04a8811222647c949434558869723d44ec58a32ba84344dada56d2127c2be758ab27a30c434559062424d82ad3d09089f2ac948f52021565fac2c5894a923224f53154cd7)
(k 7 17 0x15617e9d85ac53d3b2a69e867a1a8e8b095b46456c26c77a1a2b69d8b095b2e4c59531569884f56152c54d2108c95b2a69693d12e9d91514b484e309f65c21a5249eab6474a73162324f4d70c3096871a429ea767787783c4a70eb4a420d1d1c6a5a9e2c61564f4aa99b53c1063b8a791d159434b70b925cef4fd0b)))))
(br 167
(br 107
(br 145
(k 8 14 0x868ef12d081a3625a778f11f29e85c8f1256524ed0ef0ef28c2069e971256cf82e50329275a2a11b11b4f4ef2622369692b1f26caea588bd21a5c47c8cf8f92fc434cd0eb52421aa0b06206828ef14e122598d946c758628d940c1b2665030ef2068d8eb2e47c8f14f5510a88a89034f49492d6c427a46d492824b4b51030a09de8d87c9566cac606cb361567589332658c95b2e0b73ad834fc2a246d3f0bb89fa36baa1a17e59458a060a8aee2d8a8a92ad8a4a762767c84f9192ad33)
(k 9 17 0x1721833ac9d87f0c511e22a17d4fd252e4a9862a1aad8a70bf42d032522ac40c5582947592d2541822dd0d26c3ac5197156d0d2f620624d3b08342d5f05b92a146868b916c2f616e9f92a27e4f956ba80b726d5f54c216419721f27885e823d5327e4a9569e87a8329151564d49f15118320c27c8595b1d6af88595616eb492d4342163ad5f27e22a609511791b22e5910a515eb48afa5a81860cb72a24b460caf1727c99a14e2ac26c558b705595b216a98f1276af9f21569f82f55f1564a82d8478b91e27c82da7e4f839840aa68196216a0a32e50312517a5a455aa62eea4840a7e2d2156968f12924a8818bd95f54d311770baaa22eeb49024b41226692d4c50d2fd3315117e15f2fc57d7d4cc4ccb78a71da4553909c99a0d9335152ac2de4ccc50ab364768a74b417e2ad392665882fc2c4b94545a89484a56961ccd05fa66608255333c415f2e53340c2aa589150b122aaf8bf4e44542662fcb71de58a7e0b12ac5fa5ac888a854ced02b9deb58d92ac594768779622b82b9b2558c565c4555f0b717212d57cb10b10b71de5ca2a0ab0b128cef3642be5198aad856c78abe3f81cd5122a2b628c1228a8a8956cf8cf9d6af94e10e56c595152fc1492ad15116858cb8a30cd14626c5384a8a314e26d970cc26c0fc732ac09cadebeb4e2d8b897e99aea9589e8bb96626c2c44f49508d12a07316a4a9de16a8c97a12a2028699a13d22c6696e12212a6c92b162334872ac2de778b316a1da454b726613226cc50b542c2e67781fd531662e629cef364a4829cd940c758464bd16e3bc5588c9665a8859712324fd334f442c2dcc50572cccd02d4ef15614e48a7a3348720c26c2b629cbd2ad051330c516942d5310d63c43480ae22ea1152c45a97a1623fa9217a2dc4d88698a9f82d4831512c48589b40c554595152523144da5615b0c4a9254c7f2c4b32fd1b))
(br 91
(br 145
(k 7 13 0xb62aca58b52363447c868a661464ec9892d0e34cc5a9ca1152d425a5aade4a42d48aaa295833c8d92b2d42d8ab1162cc5da7e2de624c2a5a594c09714ac22c4989f09f20c5583349319e59a7e1311e4438af19a7c820c3e95e13a8982cd3f52c0fa21d1b47447452889b0a14b5bd2b4b41f5151412364fcb93bcd90a892b2f429c9f3ac1562ecb50b552c7888e8af17241466a360c919e27d2d0f12ec949460bf282a89d615629c4f8e34cd0d)
(br 133
(k 8 19 0x15b2262d20f22e410d5a52b3341b49516a9f8bd9463c415926c8a8d94fd8104f99abaafa3c4334565315a419a26d0d1e24a8ac8e528d330205834ccc3aa22668d93d08b1dea5821ab48d923a9f84ad1d24a4a49aaf652d1320c36460d3313f10e3356902c4d9664434e52d238d9b0ef61c0b499a4184f972958a99c627e7782852b61d1513d3c426c3353315930e95aa252c5b09513146c1723352b16921a21a4a93d26d3309b131049a1a1f49b3344393d11d26277a7e08729d4b2ac2964ac2624acc15a53309b0b62d475840a669f8474b513d304504cd46c4d44d50d1f27883e89f9de4d45552b454bf)
(br 141
(k 8 17 0x2cda7059859916528399320ee09e4157726cd90da12b52c3d4b3136b484d96a4cc19c3b895a260ee319331131cc2ccef1762661a25885899e4144b51312b2b6668899764dabe1ea2965783690e06d4b4505390c51c695a2629644c948d114b2266296a18a66862a7aaa91d2ca5c4a98b30b88bd52c9f9311e444cd113f0f254c77a7a15b4ac5999a19a7c87788121cd915f1151512ea9599a4f53320c57c4d88b3ac17c4149b1661b209e17c499361265999a3bc12629c9f89b5e45090e558af93327a5544ccb095554c9d9411331f2b28ba899899a3a4a47f2ca4f4aaae20fe2523483f8e610a3c44e94a0778e6aa90e2624d9335a41ea4a42f4a55543343998a0963e8998779264d96a1014342b68a96612a29c9b3acbf)
(br 137
(k 7 12 0xbb2a24e42bead8c990d27e5a4bb15f21a75a5a4ac4e44a4ad871a5a3655b61c61d510e364d2b1e2256136ada7e22c8306c9d606cab64184199e2b675a562724b4e315b25251893116a580ec59ab609d2cc56c9c94675859b0604094696843a767189315b26cbf)
(br 157
(k 6 12 0x5183984395122ac389338c56cb31debd8730e328c5845d58729cb78c50a31a2998b31265f973053a56af94b)
(br 149
(k 9 15 0xbd9a522ab0afa594282bdad2668645332fc2fc544cd5bc4c55f13f13f25211d31498a666256913159421a2d88317d494365650cd4b4a98ce97eb78ad93325aafab22be21a38cb798b31e9c92d1a34fd751151350ab544cd0c8a5a2b69f97e17d2a266a6657c2b69f8435390c55048c9555bc232544832de9989f9332ac6055f5644b451896a6a504a886ca7e14e7589c88ea5a3ac55ade2622fa558558811628ca6626220c15b4c43321a4d8a3156afaea2a22be162989468e86097218f19e4199a19a55a6614e63cb50b56241592e44757163c1354c4795fc6683e8c098ab78565752ca5c45458162cd90bf15b252599d6a5b4e0c55bc564b793343428ce302d8c498f28d751331594a471ad205f0b651ade146b282a2ba96675a96b29332b609f0ed290b9266d383354b0791465c99b15c4cc9494b12a3358b09a9892e47785c9553656f02a9311b25c8e60d91b25c8cf52c7916a062a665c8d93344a88a9464085a54b1752725042bd2d28c28d33133133474518f52545a48a90e7190615e1332748099a0cea586696a1fc284871b21c61025046c906594a32ac2ea664b90baa66868830b32ad5f65c2be4fcad96f3347582a6418ab322668a71c69682ca96a622529f8cd2a25f8418a72b62e2598ab0fe28c56d7b0a33ac364e352c3341654c4cd10ed68b145445438ca3098a02454adad20e31e44d51536438c69d5b2de365391652dea589a941296a885f95b4fc54c5bcbf11529ceb5d587)
(k 8 15 0x14a1ca1a2a980e653a627c88283194e868204e317254c7c8f2ac86290d28c2624f8e51f23068699a1723153d20c162988428634c49d2325bc948f139441418ca9a622d25448143439468a7e5f9360a31590c517b4c4e51f2464464d109691960d0d26c23471a0acd8bd8668b956c9a85c97a2a64750d2fc5b02bc519c627c3b8b6a585f85f89b03a97e4a85c99a52d0d05f94e5e9d612a2a65955b04f1052044a86c9a23e49b0cd17e41826c4f38c1723ad8f29cab)))))))
(br 83
(br 195
(k 8 19 0x21a75931252394434f103f91952c46906758b115626a296a49e20eb5d47897e0419d6a5ade2962963156540c4c569051a6a156cf8364f10d91822f45184191a2c4234b33ac4387596aa5aa2958958958eb2fc52d034ec1194742fd6914a2aca58b50ab15e6c88c9d695a5a04694612a17a5f8e62cc458ad8bf20c2fcab05c8bf156af9292c456d4b4ad3907909c92b2961669d8eb2555f10e42c474988eb10e42cab139276828364baa624a44e49890b25a558a9a765886c95f20c2442d25949d922d387f16a0fa1deaa90b18a438ba8ef16a4ac9687a8915a49dabe25a4eceb2fd1b052d2b2d48a8469193ac3bd2d2622565c4948b292d4c45653b36523)
(br 187
(k 9 17 0x1310bc95b2a2585034ecc996f15f15328c4649527a23a1722550d0b149457cf52044eca58609d6828ad8e32f45d87f09f4644eda357c40c4150d54414c40a1621a4d881857a0a1724098a1987c8d1232172819b20ee524a985ca060eb0c14351913624a10286a162326c8f20773653d20c10d27c818e531454c4d85c5a310d2e24f8c0aa6ad8a98f92ec6654b57c3050b07b0a9abe3049b14b136628818c142c834c4204614d109691929640a1a18f46485a621360fa434eb08693685a0615326cc594b1767284e8bb1e24a45d4a5a1a1764c4e53143045e875a0613672a0a5fa661735c418a778b317a17a99aa61b23148716d2a24b44c47793b0ef4f5711690ef4e44a92d4354b1624141334c4950e5099aea266cc92a9c855496aa6588830e51713bd4b57d1b13d04c4c540d4b2a227a758f10c129240c2626c886982040a964150d1f223d51464176869492ea4682e503236434c510d3c533099a068a88ea5a15b4c44a4474c285caa29ea3618f30a6c91d4b446d15129172454a33bd23)
(br 203
(k 9 21 0xa8820c631b25c8759292cc9f11a47420d6552c3bc7315f26c1cc314b31364a8296b48b520c3989b21c3242f46291a5185542ccf116a3954b26216657ceb13145452d2d2c41315d472a96262b496342c1a21221ccb127221d2b27a414ab0f12fc18f1ec8585cab24f87c84c55956c4d54b0f92c47590b20a10d56c588dda3a262858eeaf8c78c613e1dc4158f66c18c27422a989721d686abe95852c3045c93e2628e86c9f242c2e53d1e442c95946418082975155191361fc9f11a2627c90b63c9e83ac0fe4f9ea2e58f2c41ea1364a93e4143f2ac63c4355f2162be21ac78ee5fa660ab26a56cc1a9662c62c9b0b129660c9a9d62a22962ac8eafa1d60eb52c831565acb90a315686a562d22fa09a96a5c85f4c13ad4b0b52acb4855a2aba8e52c68581564358f4ccbf40c2d6d39292ca0b59de40c7ca724a4871a710ea5815c7766c262ad92b1665583d99e0b497e9894b0b31de2eab894b17d525390bf4cc0ae3985895695859a0aaf8b595f2060f569c5955f52c15cc490b2ca9e83bd3d2562d6a590b1f243815ca592b5ac27ad3ae25942446c90e17eafaea41a3608e9e214b2ad032de9591b0ef02acb952cc5a063c43141de5996a3642fa8e9712ca81a369e8a483054b4aceb066495a9646cd94c463c2345e8d11dc6285e8d1182232758ab1512ec434c527c1d6c595b40d330c50c5474518eb4b523)
(k 9 17 0x23a08327ceb2629a8e512d2be1724c456ceb1354a43ad650eb5bd4b1392ac57cba85c89114a56c1e45c8a317a75a9617255aa29584b44c49c8b157d9f1d65bd150d92e45295b07f3ad4b0d92ac8a8a5a724b426a56c92a96454b196942c25a2b6a5a56256559632d298a062a25f48a90b161216a599b3265bd3b03b1462e5151392d4789932de262a58a8a062725448a92209b4752d0bd14b4349695f316554989d69585444c4819d6a5898ad225640d1542cbf0a504f9368584b051aa69d84c47307328d2b0989a22f4eb09e9b25d84f90d24c23c62c9309331485a9615e2e44f4c5344958b917a314730d126226ceb0bd2b25d94b10b2963245883d45c97a40852cc53644aca589b216989462a652c75a0a1982f2ac84da0a42c758bb296afb362324d4a884a8550b142c3d55126a2345649b09f1fd8f0d11b220654d314f45448189b26a828932ac3ac858759592044d82052b05526c8594617a52c3245e94631485a621462064ad1926a2342f4c536454ca891913142c285351f23153d20d3305925a2cc509190c90b49de4b45713142c9512b0d154c4c56b2c440c18a2b9662066c8599564ad4b0d915682829b360649229e8eb20c156216419822ec648c5276438c599e26255454d3912b06c95698ae264c9530a54c54ca8a664ed751062924ad4b1512724cd0557c3949d8544ef20a4647ca7252c52d3d131131131474a892210e9683c8914e494ad211d262a9877252262778fe2622be48a5613d3bc4ec7d21a40c2e52b2d420c4e4ab3acbf46c4647786c92d40c24446cc507f2d41fd331b22a236478a3211b3643148daa20ab4f51525a77a3a1822f446cef1e23ac544525152629593325a3441b2a88b922a2764c51b25a819622323c46c8ef13d4b4f913d1462a29988a9d626678857c779034f440d511554acd923523))))
(br 67
(k 9 16 0x24628277a2a1de9697b0f152c9c82ea16a18a6ca4677877a96579531362ec72a3615e0931765a85d88b31424cd948c6784193627a85a7e1de4fc12677a7642c48c8309346c4da061c61c64a8ef1591c61de8997213e1ea0e34acaf304518579922ed551192361194ec9693f2a29185da264784ed690951fc5ed3511542c4d446494af6124474aa90b1392945549d10b245690fe2c8388951265a88d91e5f87295e2d8ab2163bc16d2b0b11a2334334771de518958649de44c7f04e9823245c90625613f44c8183fa56bd91b2fc2323448f08110324cbf2563bc4544a50b12633c83085a563bcab2d425a7793f13e272819b23e8668b9192093244c10e30c1244af0ef1a23246690b5a43444f8fe2166782bc8322623c44ccf2d42569c92d1014d48190b1de519421ca2a627e42ce511689889a3627c16a4182945a92a5f82a95e1065191b0e322d2b0518b607195e2da26159252969492969182d5132fc4ad3f21646cef31587)
(k 9 16 0x4189897e9f898a96276928868172868f6ad8a33163145c8f121a19e8293613e2994b10d11928d5b16c1151625e8a60931768688c9a23958b0f125a54c72ab618a435052fc2bc968f90f956c2a6588b93064d83d97e1252324148f13609b5d53139456c6684e8cc94213e6693630456cbf0d92e4d10baab60af414648c11724d98305cab6a5a1aaf85c85905297e8684345c9360a326c5e8f652c4550b4c41a2434bf17a2e48109917214a4a93d14617a16c3c47b2fcc50d1364834cc17e0a52fc830f64c47b3160c54655f276518af93e9985f9262664354b19e2aa2a213a5c8a31269993b0b926d0b1512cc19a8588b1b23ac495511de26d3f40c56c30a54d5f3643654b15b1d618a46456d31364b32162be99882882ad209b262b99b24cc162cc898ae2af99e2ed1b05198a11b2c44fc869192924b4c50fea884f8930b91ec5f8a88bf4ec8d84797699846d331e29e84cd5f18a54477a2a1661fc2369e92d56c46c9313f2ec999b208697e2f5513ad23)))))
(br 159
(br 107
(br 153
(k 8 19 0x868af9a33265ed753222f69e8929311635044954d17156c5c456c62a1a2ad3157ca094d2a209f3644349a99a2625c4bf10d26a3e4b1a02b088d9ea17e56c5897d495750b160c2d222ab0aee3d4ada4212a2c2a885eabe56c818bd8afab67ca7acb85a4b79310d358c9b2363ac136c1af656cd28cbaa2a48559352f654424d3b0d321a292c892117d34a9e835861a3626cc55dc2c28684d8a14945d4a9a620f13e496a7a5b84946ca423d424a365211ea4056129216e988485352a2358628b72a21026996213126c8695b15626a4b8559a63d49d8eb3349f5fc56c6156b0c527a12e282485852e426cd918505c9b22c5813ad5f1293d4594ba9610cc9622fac8abe2ea5c4bf15f0ab5f53d4c52b)
(br 137
(k 8 16 0x3045a846cb3544434b709591b1cc60cb3095aaa494b285b25a30d5b1de58821a5ba022b64f8971ac12a5889096e4d477a7a11a2dc488adaa24f4930c30ef1024c96e2548309957c1c4778770a52725b96623c20caf08f1e2498544af1663bc5b04092620d2309a88d57c778b508b21c973645441e4ef17a05ab0a11a8688117aa88919de5c81cc969325a422c5a9e22e4b709718616a5b85b9721de2548d364ed09f0530b51ac2b64f8b6b982d8419169e82d97e17a16f4f45f96920c3588b03285a97e4189110e23d7346c2de56c9c8af8d64f83990e2a257c8b4acc5)
(k 9 20 0x9e8b297227a2a24f4d90b9554544aaa2a1322e4ed0ed22aa48c55bc2b65bcd90b94f42345b9da4a4eb1513d457c584be90d0ab4f494ab698a5617b10d3acab033abe2be4fb021dc4b8ab56cdd8868869296ed3102d8af95e262558e62525988a93d1b23c47715c32acd8629563355132223a9eae60b95bc5d5516043d55b0972e64f4aaa6216a4842e51518a122988d59b21b22c4eb57c6b0b49e2172b795b156242948c521d2b2ee58d970eb11d1d69e92616f15b3c4b08584b91e2c89294ac828454615511da2de56d611714a52b4844a4934ec5a45a9210ef4545445b8ef1365890113d5dc27a524698559de2d6959312c44c47584f57913d4e4b52d22c2909da29294886a022b8428398831492564096a2de3685f8af2442448b1366285cc5588e841aeecba7a26c9892b36431e3ac669751b2988a98b12ca7a84187791e2b87586ca6226cb70ef24212a7590ead855898b1e18f4c41a67688eaa216a8a88e98a15163cd95cd9711526a3229892166c584aa8c4ab666d870c7a3a21c98afe0f52c45589584a9514f466d554756f0b505ea7a8e85889b4c456cd95ac2dd3b0c51de2aa0b55cd3d54469817a2cd734f4868aaa62cbaee35a361515cc919552024945455b0b105a8ed18a1de2f4d946cbd8eb4f43150d2024951d0484779512468da7a4945550d292bb82724c95b2927689320224248cb12527a96360c1052ea2c4594bf306b48b48cd256a898a4549e846c86ad260c9e96140414946cc193b15c306808b1a7a2ca588d625a2c454d3b56cb51692b658493056d0157ca89d616616627a5289f2c25c89b07710621c4789b46c3bd5336503)))
(br 91
(br 119
(k 8 15 0x30da756d2b1262ec4ac9891d42c23a4ac2fcc342c2ad234543049e90b44c44c628b12561624755109892d44ced12b4a423a8693b04d9829884e86d1533051311318a2947342d691130a15e42044ed392c41569591d2462c559113216272589a22c22c246d5513d5e42750d027a2624cc52643d48e9f25a895a1a2ec4355b27a2c2768b144c52858858a265c85c8bb186578588358b12e45649e9a28e9770609762c4948b93d41429596124a9da421552469e8b90b918a95895a760f22962943127298820c59ac24e45d41f4474832d49c8cda968d9230bb106a984d89d13525cb944cd9)
(br 137
(k 9 17 0x35ebd8bf87754d0b17b4ac8d84985756c5ec19e3655b15b2c285855459af69e8ee10b5845655115b1b2688a8a5616a9eafe2b61b285ac6a5825624d7f0a88ee6784ad552c252d0b30654c832c6cd82e46c8f16ac6b12124cc183599ebf895a1619e42c9b25c1665a55b15b15c4c46189d12e26d0b10b4845847889b30646c932fc2aa2aa584b8aa213a3c53d5ecb1a460f126c4b8ad9262b60d23045ed5b2ca6c8b48da12636446ccf484770a12465dabe17f169176adb1e0bb2363655f15f4958315f66cb18ad88312121a2ec4e4d913e3ac7716ab9856c830aed78a88832b20b5106b9aa658c498be0be56c4d92e1511dcb195f48c4e42d49b2564841cc599d62b68597edb8498284571164184845716a3584988314c2b63566c8d624c2e4cf25c202ad8ad9b222c6786b1761622644ea16242106274d9246498b283ea462eceb1dc48412690a160f25a8eb2fd870bd89f5a4a88bc96a3645e42844e8d90facc9411212465988597a13a98ac213242c4e8e613613613667a423b42b690a1608342c318b31366c84dac20b29b22cc3687325c6b0bf246759720e61d69c89e8508e69084e55b2be6c85857913d56cb512b5951b04e8972cc2fc9512d27c4b4c513d18a5e862a4a78856c769790ed545211212164d81cd5b12e1368088d9da20224d730c552c25d0b1212fd69090a465d813e768933045e8bf14b42c2f4bb3ac12e18c4c86726c1363c8a612e358808be4e4b543597)
(k 9 19 0x17c9304357748448cd90773ad9713133c21c48435936314bf46c2cd3b05550d27a2f6988988a0ac299842d0d3ac42d3b2fd7f0d38434a0a663d4b1959156cb89893d42c3ac9891b1ead793613d54c3e49d0c1434564b9098a2a668262b48d926c908eb46cb190b2763b830c65ca9a6621675a62262ac8988eb4044c5251ea0eb4c4c096913d4845aa3613142d3b2fd5b0584aa8b95bd5906b3d43149891d11d26623a90afa2b619aac8b124221d410570acb5635a96bf82a2bf8b65ec919d657c5bc30c2d475ab61862de7595b24235ab208d96a3ac6b4749890b2fc5542de116b08b656caa95f0d925c6b15b2cd3b0c3061af6ac8f519e42c0ac98a1590cd3157c9b11b20c214c31a69988e9593644853b05855b364809d63b8434399065a9691b2ac97323a3ac9d86992313b2465089dabe66cb98ee27a56419a365595fc9d98a2ca10626d5b05897d56ccdabe2b6b9a622b65fcb313317c21aac96118557c10eacade56cb98b9a622667597edb89d90b1d64c4558a885597e2aa4a53b1ea4c46b0769151b23157f2622bc7a90613b5fcb30bfa622166253b2bead82e51d2b62bc404f509d4ec758eec382742d9624f44a4c096a17d4a52112915b15b2cc9984e8c917235b027587587d15105c9d65a43ad291b259b023148699a17359419a86ad22cabe8b293d4a44b4a5a8207715e9994b1b21652c45a46caea5f49b1d64f55f0b923613a6caaa988ba857c4da624f51b08d98aa68afafa1663155112115f0ae8daaa1695340ee66abe54490875a96868365512be554554b95bc4f4a59568e85549892e2cc9185f5314a45554b0ee07310626c3bafa5bd5b14b12e2fa594b4a52bf82c43bafaaf821c3e49b15b4a57d1d62fe5556f204246bd875abe136b789895552c364a5860ade3ac6b0772aa1ad5b10e5c8216908e62be12ebd83585b56c9b14b12e618769013ad0d03999a2545ec2557f26c674872ad5965d2b)))
(br 75
(k 9 21 0x1ac30c1acb94ac2423652b1f43bcd10a891b2be1b25ca56418468ef2ccb989593300c4d92ac6b0ef42c2e4cf26c2028d9732162e6a59332fc57cb28958ef15b42c66ad21a6999731330774ac9a8b31debd8959b218f56c2fd0b0ab1922c4b4899a163655f07d33c9b4c405c9a64387795e1deb797b02acaf3bc35abe2cc2cc2e4a10b34355104189d162699869585552b21a4c499a062aa4c4b119e43433d7f086b1ebd86790e958b33060d6818a886252b57c1f88716533d5b0af8ab4acef26c21c5596f2be2b64d85ec832de26cb093d21a6186791e17277821cef21a5fa16ac827c2f4d3166172274af4ac3e48e8b116657c3bc474b32b65785caca23a17e3896a8d82de69895a364cc8311e13a4ccbf30c2fc57c46cbf2c46188716f172679367a84c49a9de0b34c43bd1d40c99ac613616221a4d84d95133c76ad2086936678930b313658a4227a4742e50d26a14295836a628585987311b24c2e4cf1364885896a2624ac172989362ccd903b4912e42852115b25626cf1042cf15d45c9b215127c27c5c9da0a626ccf4345b0b90b90b933d210cf2c413e348679325a85a8b12cc2c43b4b35a42ccd91ad130aaa3a1554742423591aa88b786b34c2fc5555156c234699293d42bc5551d3bc2d26995b4c40d69592512b4ec34c77a628184ad1d2422e69d93146c21c5545550d0508ee1ad3b13b3342fa9d8c34c52b1de8589a8ef16924211e22c2852b0d658859a02a884e82d8498b1484bf0bf2450b10b0a620c4345b11e2423599e2ca15e1dc4791a12b22c712163bc2cc6b36433c3190b2d51361c54446c9888da2a4f4948d93bc1669289b30610d3bd1b5cc5453311d42d77)
(k 8 15 0x12124aa893d075a060eb4344ea024849e85d9deb985c89d8eb5cd230b109b0b65da162a22a28d8b49a642d7f26609316952c908a89764ed7f09348c2e42449894a2664ea16276b984e9732022eceb2fc1a62bc15ead8ee13e6289da160ee618668c308d3d430ceb1a6358ab05b06b0b66185c8d10af33c8307895e3448587724c16c68976898314e523d8712927a484b992512548c40c2ca42909a66989d5a475895af6aa82d5554d444c5550142c242898d323d8712509596a54475895a1616a90b0e3e87284aa565a42769592522648977314bf09d056cf52d4899262841262d4bf216528588732e44ec1268d93b14c419132b62529595e11b34c9b12512b23a44d8713d30e8598611d524929567790e2d22d28d8bb1b226c75885861a262ec16c2bc833bc1f45642daaa1a27586b1de314164358952443bc4752b0c544c2047d2d4bf0ef0619de8991e18abb89b21c67))))
(br 175
(br 107
(br 153
(k 8 16 0xb0a9a908f926a2ad252da2427897525a48464ac20bf42c4da4a868bf903464434bda6213153481a724ec4ec1dd7b2069e812a7c93e5ec9a886a42035ada26d0d0bf13e2c5190f94c442d3d1752ad975040a742d610bf4347a885a7a0f92069e8811774949b13d4c49d841956a98928bba1a21a121435772764946526203599a19a7c93e177434a89414849b17e26a484f50b94f4204818819252e49a84d9f22825d490a1a21a788ee21a40c294c0a4213e55af60ee1024c48693d0bc8f919286b0221a4f4988bf23c9b08690326c2da4d8f548426c790f528c5e8961211ea4f473262758be956a9ab62ea2bc19aa68a6a420cd535390cca9a284b0aeab68ad8ba9815b4c2aa617ea889c84ab325bcb5a7a0c1534c12d2364ba85c8d9534b797d1e2c285c96f4f45343cac23025844f4b08589f22ad9f2daa98b08f95451d19f1022322d4669567a85f86654d2e43357d14d58417a5ca7a1a7605534c52b)
(k 9 18 0x44c09742cb08a494e5c82e5135bd210ada42242b092d40c56cf10908bf1ec4589d9350ed4f44f4b1039ab658c9da5a08b276a89e215527a9092d12d4d49896f3ac5849e84345e8f65fa1689856d2520212d56d3d40d530f12de8a93907f18a364ba8628b31f29e87c97e5243046289a946ba8234b14f42629e8f25c83ac9daea4f5530b90b9314cd0c09da8681f4ed11629c2d4b12ac1e2768c50f25fa720c52e44e4b12164350310b2723656905195636428cf11d6434216a98a71414347888c9da4287886c8a3254771351754e43c485a9a29a558fa09b15e254508a71cc788ab22c0e6858ed1b24f45f8f2968a98b904b9621724f8bf1812ad0b042d492c47f27223a42c9d94e0b1156a49da29a3c49c9512c21165c83bd4125c5589d8f26c85890b08e8baada62c7314aa985c9e211626c3f8952dc55a7a9085446c8b5a925589d9390a8b0a4d4544bd4f45b45b56f5242dea4981272292a8a425c89893b2924e5550b91215245253d3c5154ac1215252b053a5656c4ac60c90a925585452b3c5391392929889587792b1e29c963095972a8895a5a2a21f24ac778d914e24d3925a558b08b91562f62acef256908eb03d9723ad034f415b54422aada425c8969260a356cf14ed23))
(br 91
(br 137
(k 8 15 0x12b1722f45f89eac2434a982ca30ab49754ac56c98aa62d54105a95356c1cca885a96956cd908b5953515126a1694ad412c21da98a9619e2ed3b46c1cc5d87583649e8e65d83ac7360d531a2ad83baa62a64d8498a12f456d2b15307756c8304aa822829a9532d424cbf2ca8d81ccef2ca48c4f8b32740c95055b2b254426553051a8254cc516552d0d4b424aa993b0bd4b4f10959665841623649a9662ed5b0b33b417259a7a27a46c46c9aa960ca9d86c997505790ad9b25442ed3d554192a08ed43521)
(k 9 15 0x4e4988988c54f4314b09f22e42f6a0a1a988869d648d5b090a1a4f4988ef26a1562e486a725389e86693d4c55316615656c5e454d310a9a3a1568684d8ab4c57f4ccbf075ab63bd4b03ac9f15b54ca70d61dc39477859a423c5234ec1b298919066a1a0b34e4f50ee272778a58ef09527252d752a614d26ccd4c55b0ef18f29698b160ee54c4c41da7a9314e4a08a8ac6131434a99413ac9a9661ea7788c9312aa9dae61334c42cceb15b54c4c4ef2765fa360bda62ad9ab3160d61dc53a660a74e4969ab15b1cc2a2c5a36262998962a221a5bd390cd4b43053d4c4605911311312e55913128429d0d4cc4cc9898b46c9b053ade9d83f886a7ac4aaad59310b352c8d94e14e21aa591b2de3584344c4a72b235a662365bc2053321a4d84c89509ca365981e5014341cca71025f9d60d922a484b910d3345bd1d0c54ec29c4050d3ac45486a6223a4847a8baa628d8ac890a3a3141362959127a98a66db8988a98aaa72644b7a762724558b0f552c4549da42090a76ad9312bc162544a594e33456c6b24217a2aa59880a1a62cbf3ad87027d3121a9985057546c46c519313d4282d592d10d4cd1d15927a5bc8db1611b2424346692e1369884dab218a5fc66846d810294f94cd751335a4c3a622627aab662c7304f8d604fa6262c6b115204b90a706b304ac8a319a86826aa59721da8693d2cc17a3586483599a4b87314e8d80bc98a725349984cc9f13318c1f12e12a9e86726ceb0ab2964349984cc831568e8aa886ab23b846d5b0a3284679ea2b633d3107310d266519363acaf65d2b))
(br 83
(k 9 16 0x10d262a58b196b31613d4e54b26a4c42ad15098a46968a590b2725bd3b13b54cef096939242bb8eb5cc2329d8b99852e24855510d52c1de9d9215243d48c90d4d454c5f8b692d26aa59754c51b0f50909725bcac8f14e43653111905dd533d5392924b45dc7781d59f1f25f8a99625243645f9396444d5754c51b0f92924853b08a9592e47589e8869d69683ad4b4c44b51b42d5b1650f51794ec2724b53d4c4f90c2a4a2bc9e90d1ea25a4daa613154ceb131276276b886293124aa983e53b13154ca593e26254ce513b1d63d5211392a286aee2a256c6289caa62a6988bb94b434bf4cc3d45288eb3e46c52d3102e5594742945b4c8a726053109cb3e314a108e8f52724c59f5542727a93162c730b7a7a544968368f53169c90d0ba98167d3117d18a262ac90d1ea9993605d4d92952d2de4543249896f2e490a7627217eac9531b25e8690bf0f25289c9312c40f26084c5331626893e3f862cbd17211b4e5552345444c4ac95521a9c93d26c4cc595314644653b3ac14acc8baaaa524a582ad392964cc544312cfa7222ab794b2e55904d84a9331ccab0a12aa2cc99972149484a5a367a84f5550b7a7aa88b7890936a49331232d2a5a3a2422c44e4998c5166ac94b21a10d11b554791628e83989e92e52c9515928c2e48d94b14b435312bc1fc1fcbd16209f4d4b90b913e4d89c859a7a5548d04697a2e4a108d1552e4c58b321a2962c48c87f2424faa204b26412a3f8a5a6a554ac89c9365444352127c9e8b1304eb65c2a6579492960bf25a455532429d89d9221b21751a6645154ec455212965c89c96562c5d456d4b276b685d4c8aa62eaa894908ab164352114921a31498a968e8454b12962de4ec2847d484f508d08d08d3654b2920d94c5191512962fc364d11fc1a2a4955484eb61d2b)
(k 9 17 0x5e53354c8184b50b266a5afe62c2ed2314b09312142d3b149276918969214f44c5153bc2ec9b0908b18a8a364ed235cc8194b2cc40c4ed311f2484335590f93d49d9514cd61066a66868f113905fa4a46486a664c433e9d8bb0f548499a465c85f8c093b4cc1f29999a1f22645c9393d55305ca624cc668f552c4c50b0909ea4c42c4669210cd2429c89c9213d4b302bcd94c4ef46d5b05f91516f2162bd2126215ea5a560eb2b695a0626217eaa97f12b2cc47813ec0951077484aaa5623c4d42997eada762960b912654d212d258d4115530a3bc5fcc295516695890a76a88a596f2ca54480a6a1b298a26163504898b4a622569a8202bf97e9da361351dc644898eb19a98858aa2788544f1554544a12622428682c55113133c44ced46c404a8ad219f2aa9e8545592842cd3513d4c5154ac2629890d4ac6b075a56418868ee19e44d1b11e2fc15e4852b02d52b44d1b0d94c4405352cc46c9a93d1514ac989dea5824239a5646cb18eb09ea4289a1629629617228286ab25b41ab1ac9b15e3ad1d4ad0365c2d29890b0a98ef2fc5cc90a369d8b091b11b484a5a06bb84d84f95e1f2564a58b92369881425ca9a52c578fa23a26c52d314344c4869d615312512a0934f5215e49892b5fc5dc5dd4b25632ea0953434bf0acb5e4347a845426d7521a959714c44848684da061791ec40c9b21aa989f5dd5b4cc97))))
(k 9 15 0x9294b4b4a49512c656c25238d39139485872f62d44f90e1022e45cd5b05c8b5485511734b53b44c8a81ec4d90e1c6c38b115b4a48734e2ed3927a25c089b0e4397716e96a164ed5305ca723d43142da762260ed3d422643b025b53961c4b87a87a95518a2e457ab22aa8e94e2a61534f5391622a25551335c52410e8eb0e2aa9c86091d2b24e4a71592dc4a4a49ae1555ad4117309f0c91f435ca125c5fa769086192d14a172578618b708730e9c9ea10e63d1352c5c469d5915927ab58aa9591594745acd72daa49350f51a7475534552b11d0f54846bd3b2c60f556d1504ca722722965588b3d48e8b992b4ec4e423a438734ac28447a769094e056ca74ed774b44e4a592b1394844752d14e2b6a6b0e12138c454b91562769589d94a52cb189d94b0aaa2a4f4126ad93b38d393d454445563474b748c2ee5555321a1a729d490871490872d4a994e9587186b15311d27a48c8cb4e539734ec5546bd3b2b64349596e0bf04e97e9aaaa12955461d2b52c5554d17715b29d211295c45ad2b5545dd5312116452c29d5324247a7a16e5dd3b16d09590ec5963276a49ea29621c9d9531352724f49d97e89825496aea2929d89a8baa825252b3062a61b2302a9a3a22a3049c8d95b426c4b4beab631a364835dc2ad6319116a9da7a12e8983249716d2ad2135d1b))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, true), (131, false), (132, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, false), (121, true), (135, true), (139, false), (147, false), (155, false), (163, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, false), (121, true), (135, false), (136, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1.result
